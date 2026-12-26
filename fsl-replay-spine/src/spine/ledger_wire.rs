// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-641, FSpec FR-352: the `filament.progress-ledger/1` form of a progress
//! ledger, the file a request's `ledger` member names and the `ledger` member
//! of a result. One closed object whose entries are in ascending binding
//! order, so writing a read ledger reproduces its bytes.

use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

use crate::shared_wire::LocatedReason;

use super::progress::{
    LedgerBinding, ObservedPosition, ProgressAssertion, ProgressClosure, ProgressCompleteness,
};
use fsl_eval::temporal::{LedgerEntry, ProgressLedger};

/// The ledger document's `format` member.
const LEDGER_FORMAT: &str = fsl_foundation::wire_format::WireFormat::ProgressLedger.as_str();

fn invalid(member: impl Into<String>, reason: impl Into<String>) -> LocatedReason {
    LocatedReason::new(member, reason)
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    format: String,
    entries: Vec<Entry>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    binding: Binding,
    watermark: u64,
    completeness: Completeness,
    scope: Closure,
    execution: Closure,
    covered: Vec<Covered>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Binding {
    package: String,
    clause: String,
    occurrence: u64,
    clock: String,
    profile: String,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Completeness {
    Complete { through: u64 },
    Incomplete,
}

#[derive(Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Closure {
    Closed,
    Open,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Covered {
    identity: String,
    stamp: u64,
    /// FR-993: present on a record-sample entry only, and never `null`.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "present"
    )]
    fingerprint: Option<String>,
}

/// A member that, when written, is a string.
fn present<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<Option<String>, D::Error> {
    String::deserialize(deserializer).map(Some)
}

/// Whether `identity`, a covered entry's ledger identity, names a record
/// sample: its authority is FR-641's `record-sample`.
fn names_a_sample(identity: &str) -> bool {
    let authority = crate::spine::SAMPLE_AUTHORITY;
    identity
        .strip_prefix(&format!("{}:", authority.len()))
        .is_some_and(|rest| rest.starts_with(authority))
}

/// Whether `fingerprint` is FR-993's form: `sha256:` and 64 lowercase
/// hexadecimal digits.
#[ix_trace_rs::string_edge]
fn is_fingerprint(fingerprint: &str) -> bool {
    fingerprint.strip_prefix("sha256:").is_some_and(|digits| {
        digits.len() == 64
            && digits
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
    })
}

impl From<Closure> for ProgressClosure {
    fn from(closure: Closure) -> Self {
        match closure {
            Closure::Closed => Self::Closed,
            Closure::Open => Self::Open,
        }
    }
}

impl From<ProgressClosure> for Closure {
    fn from(closure: ProgressClosure) -> Self {
        match closure {
            ProgressClosure::Closed => Self::Closed,
            ProgressClosure::Open => Self::Open,
        }
    }
}

/// The ledger as its document value.
///
/// # Errors
///
/// A clause identity that has no text spelling; the outer error is the
/// kernel stop spelling a clause under the caller's bounds.
#[implements("FR-641-AC-5")]
pub fn write_ledger(
    ledger: &ProgressLedger,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Result<serde_json::Value, LocatedReason>, filament_exact::Stop> {
    let mut stopped = None;
    let written = write_ledger_within(ledger, bounds, storage, &mut stopped);
    match stopped {
        Some(stop) => Err(stop),
        None => Ok(written),
    }
}

fn write_ledger_within(
    ledger: &ProgressLedger,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    stopped: &mut Option<filament_exact::Stop>,
) -> Result<serde_json::Value, LocatedReason> {
    let entries = ledger
        .entries()
        .map(|(binding, entry): (&LedgerBinding, &LedgerEntry)| {
            let clause =
                match fsl_foundation::node_wire::node_key_to_text(&binding.clause, bounds, storage)
                {
                    Ok(text) => text.as_str().to_owned(),
                    Err(filament_exact::Stop::Semantic(_)) => {
                        return Err(invalid("entries.binding.clause", "has no text spelling"))
                    }
                    Err(stop) => {
                        *stopped = Some(stop);
                        return Err(invalid("entries.binding.clause", "stopped"));
                    }
                };
            Ok(Entry {
                binding: Binding {
                    package: binding.package.clone(),
                    clause,
                    occurrence: binding.occurrence,
                    clock: binding.clock.clone(),
                    profile: binding.profile.clone(),
                },
                watermark: LedgerEntry::watermark(entry),
                completeness: match LedgerEntry::completeness(entry) {
                    ProgressCompleteness::Complete { through } => {
                        Completeness::Complete { through }
                    }
                    ProgressCompleteness::Incomplete => Completeness::Incomplete,
                },
                scope: LedgerEntry::scope(entry).into(),
                execution: LedgerEntry::execution(entry).into(),
                covered: entry
                    .covered()
                    .map(|position| Covered {
                        identity: position.identity.clone(),
                        stamp: position.stamp,
                        fingerprint: position.fingerprint.clone(),
                    })
                    .collect(),
            })
        })
        .collect::<Result<Vec<_>, LocatedReason>>()?;
    serde_json::to_value(Document {
        format: LEDGER_FORMAT.to_owned(),
        entries,
    })
    .map_err(|error| invalid("ledger", error.to_string()))
}

/// Read a ledger document.
///
/// # Errors
///
/// A document that is not a closed `filament.progress-ledger/1` object, whose
/// entries are out of binding order or repeat a binding, or whose `covered`
/// positions are out of order.
/// The outer error is the kernel stop reading a clause identity under the
/// caller's bounds.
#[implements("FR-641-AC-5", "FR-641-AC-11")]
#[ix_trace_rs::string_edge]
pub fn read_ledger(
    bytes: &[u8],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Result<ProgressLedger, LocatedReason>, filament_exact::Stop> {
    let mut stopped = None;
    let read = read_ledger_within(bytes, bounds, storage, &mut stopped);
    match stopped {
        Some(stop) => Err(stop),
        None => Ok(read),
    }
}

fn read_ledger_within(
    bytes: &[u8],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    stopped: &mut Option<filament_exact::Stop>,
) -> Result<ProgressLedger, LocatedReason> {
    // The canonical reader refuses duplicate members before serde sees them.
    filament_canonical::read(bytes, u64::MAX)
        .map_err(|error| invalid("ledger", error.to_string()))?;
    let document: Document =
        serde_json::from_slice(bytes).map_err(|error| invalid("ledger", error.to_string()))?;
    if document.format != LEDGER_FORMAT {
        return Err(invalid("ledger.format", document.format));
    }
    let mut entries: Vec<(LedgerBinding, LedgerEntry)> = Vec::new();
    for (index, entry) in document.entries.into_iter().enumerate() {
        let member = |name: &str| format!("ledger.entries[{index}].{name}");
        let clause = match fsl_foundation::node_wire::node_key_from_text(
            &entry.binding.clause,
            bounds,
            storage,
        ) {
            Ok(clause) => clause,
            Err(filament_exact::Stop::Semantic(_)) => {
                return Err(invalid(member("binding.clause"), "is not a node key"))
            }
            Err(stop) => {
                *stopped = Some(stop);
                return Err(invalid(member("binding.clause"), "stopped"));
            }
        };
        let binding = LedgerBinding {
            package: entry.binding.package,
            clause,
            occurrence: entry.binding.occurrence,
            clock: entry.binding.clock,
            profile: entry.binding.profile,
        };
        if let Some((last, _)) = entries.last() {
            if *last >= binding {
                return Err(invalid(
                    member("binding"),
                    "entries are in ascending binding order with no binding repeated",
                ));
            }
        }
        let mut covered = Vec::with_capacity(entry.covered.len());
        for (at, position) in entry.covered.into_iter().enumerate() {
            // FR-641, FR-993: a record-sample entry carries its fingerprint,
            // and no other entry does.
            let sample = names_a_sample(&position.identity);
            match (&position.fingerprint, sample) {
                (Some(fingerprint), true) if is_fingerprint(fingerprint) => {}
                (None, false) => {}
                (Some(_), true) => {
                    return Err(invalid(
                        member(&format!("covered[{at}].fingerprint")),
                        "is `sha256:` and 64 lowercase hexadecimal digits",
                    ))
                }
                (None, true) => {
                    return Err(invalid(
                        member(&format!("covered[{at}]")),
                        "a record-sample entry carries its fingerprint",
                    ))
                }
                (Some(_), false) => {
                    return Err(invalid(
                        member(&format!("covered[{at}].fingerprint")),
                        "only a record-sample entry carries a fingerprint",
                    ))
                }
            }
            covered.push(ObservedPosition {
                identity: position.identity,
                stamp: position.stamp,
                fingerprint: position.fingerprint,
            });
        }
        // FR-502: membership uses the identity only, so an identity is held
        // once, at one stamp.
        if covered
            .windows(2)
            .any(|pair| pair[0].identity >= pair[1].identity)
        {
            return Err(invalid(
                member("covered"),
                "positions are in identity order, each identity held once",
            ));
        }
        let assertion = ProgressAssertion {
            watermark: entry.watermark,
            completeness: match entry.completeness {
                Completeness::Complete { through } => ProgressCompleteness::Complete { through },
                Completeness::Incomplete => ProgressCompleteness::Incomplete,
            },
            scope: entry.scope.into(),
            execution: entry.execution.into(),
        };
        entries.push((
            binding,
            LedgerEntry::new(assertion, covered.into_iter().collect()),
        ));
    }
    Ok(ProgressLedger::from_entries(entries))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn ledger_covering(covered: &[(&str, u64)]) -> serde_json::Value {
        let binding = LedgerBinding {
            package: "pkg".to_owned(),
            clause: crate::spine::fixture_ids::node_of("pkg", "Clause"),
            occurrence: 0,
            clock: "ms".to_owned(),
            profile: "finite-window".to_owned(),
        };
        let assertion = ProgressAssertion {
            watermark: 5,
            completeness: ProgressCompleteness::Complete { through: 5 },
            scope: ProgressClosure::Open,
            execution: ProgressClosure::Open,
        };
        let entry = LedgerEntry::new(
            assertion,
            covered
                .iter()
                .map(|(identity, stamp)| ObservedPosition {
                    identity: (*identity).to_owned(),
                    stamp: *stamp,
                    fingerprint: None,
                })
                .collect(),
        );
        let bounds = crate::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            crate::route::DEFAULT_BUILDER_BYTES,
        );
        write_ledger(
            &ProgressLedger::from_entries([(binding, entry)]),
            &bounds,
            &storage,
        )
        .expect("within bounds")
        .expect("writes")
    }

    /// FR-502 "membership use the identity only": a ledger file holding one
    /// identity at two stamps, as an older writer could write, is refused at
    /// `covered`; one identity per stamp-distinct position is read.
    #[trace("FR-641-AC-11")]
    #[test]
    fn a_repeated_identity_at_two_stamps_is_refused_when_read() {
        let bytes =
            |covered: &[(&str, u64)]| serde_json::to_vec(&ledger_covering(covered)).expect("bytes");
        let bounds = crate::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            crate::route::DEFAULT_BUILDER_BYTES,
        );
        read_ledger(&bytes(&[("a", 0), ("b", 1)]), &bounds, &storage)
            .expect("within bounds")
            .expect("distinct identities are read");
        let refused = read_ledger(&bytes(&[("a", 0), ("a", 1)]), &bounds, &storage)
            .expect("within bounds")
            .expect_err("one identity at two stamps");
        assert_eq!(refused.at, "ledger.entries[0].covered");
        assert!(
            refused.reason.contains("each identity held once"),
            "{refused}"
        );
    }
}
