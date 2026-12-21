// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-526 "On FR-641's run request": chain a finite-window run result to its
//! direct predecessor through the evidence ledger file a prior run wrote, and
//! refuse a relation that changes nothing (FR-966 "A refused correction
//! through a run").
//!
//! The ledger file (FR-975) holds, for each obligation instance (package,
//! clause, occurrence and trigger), its latest result: the result's
//! `result_identity`, `input_identity`, `correspondence` and `lineage`, and
//! the identities of the results it superseded, so a relation naming an
//! earlier result of the instance is told apart from one naming no result
//! held at all.

use fsl_replay_spine::spine::evidence_ledger::{CorrectionRefusalExt as _, LedgerView as _, EvidenceKeyView as _};
use std::cmp::Ordering;
use std::sync::Arc;

use filament_exact::{length_amount, Bounds, StorageLease};
use fsl_foundation::identity_text::WireLimits;
use ix_trace_rs::implements;
use serde::ser::SerializeSeq;
use serde::{Serialize, Serializer};

use super::{ClauseRunReport, FiniteWindowReportView};
use fsl_replay_spine::spine::evidence_ledger::{
    CorrectionRefusal, EvidenceKey, EvidenceLedgerFile, LedgerResult, RunRelation,
    EVIDENCE_LEDGER_FORMAT, LINEAGE_CEILING,
};
use fsl_replay_spine::spine::{ClauseRunSelection, NativeRunResultError, TraceInput};

/// FR-526: a finite-window result's place in its correction chain.
#[derive(Debug)]
pub struct CorrectionRecord {
    /// The result's identity: its input identity under its relation.
    pub result_identity: String,
    /// The identity of everything the evaluation read (FR-522).
    pub input_identity: String,
    /// The relation to an earlier result.
    pub relation: RunRelation,
    /// 0 for an `Original` result, the predecessor's lineage plus 1
    /// otherwise.
    pub lineage: u64,
    /// The updated ledger, in its file form.
    pub ledger: serde_json::Value,
    _storage: StorageLease,
}

impl PartialEq for CorrectionRecord {
    fn eq(&self, other: &Self) -> bool {
        self.result_identity == other.result_identity
            && self.input_identity == other.input_identity
            && self.relation == other.relation
            && self.lineage == other.lineage
            && self.ledger == other.ledger
    }
}

impl Eq for CorrectionRecord {}

/// Settle the relation of the finite-window result in `report` against
/// `ledger`, looking its predecessor up by the result's whole obligation
/// instance key, and record the result's identities, lineage and updated
/// ledger on it. A report with no finite-window result (the run refused
/// before it evaluated) is left as it is. `admit_late` is whether the
/// request named late observations to admit.
///
/// # Errors
///
/// [`NativeRunResultError::Correction`]: `admission-without-repair` for `admit_late` on an
/// `Original` or `Invalidating` relation, `admitted-not-late` for a name no
/// late observation carries, `no-ledger`, `predecessor-unknown`,
/// `predecessor-not-latest` and `unchanged-input` for the relation, and
/// `lineage` for a lineage past `u64`.
/// If the invocation stops, the actual stop is returned.
#[implements("FR-526-AC-1", "FR-526-AC-3", "FSpec-FR-331-AC-87")]
pub fn settle_correction(
    report: &mut ClauseRunReport,
    relation: RunRelation,
    ledger: Option<EvidenceLedgerFile>,
    admit_late: bool,
    wire: &WireLimits<'_>,
) -> Result<(), NativeRunResultError> {
    let Some(window) = report.finite_window.as_mut() else {
        return Ok(());
    };
    let record = correction(window, &relation, ledger.as_ref(), admit_late, wire)?;
    *window.correction_mut() = Some(record);
    Ok(())
}

#[implements("FR-526-AC-1", "FR-526-AC-2", "FR-526-AC-3", "FSpec-FR-331-AC-87")]
fn correction(
    window: &FiniteWindowReportView,
    relation: &RunRelation,
    ledger: Option<&EvidenceLedgerFile>,
    admit_late: bool,
    wire: &WireLimits<'_>,
) -> Result<Arc<CorrectionRecord>, NativeRunResultError> {
    wire.bounds.poll().map_err(NativeRunResultError::Stopped)?;
    if admit_late && !matches!(relation, RunRelation::Superseding(_)) {
        return Err(CorrectionRefusal::of("admission-without-repair", "admit_late").into());
    }
    if let Some(name) = window.unmatched_admissions().first() {
        return Err(CorrectionRefusal {
            observation: Some(name.clone()),
            ..CorrectionRefusal::of("admitted-not-late", "admit_late")
        }
        .into());
    }
    let input = window.identity();
    let key = window.key();
    let supplied = ledger.is_some();
    let rows = ledger.map_or(&[][..], |ledger| ledger.rows());
    let held = find_entry(rows, key, wire.bounds)?;
    let (lineage, previous) = match relation.predecessor() {
        None => (0, None),
        Some(previous) => {
            if !supplied {
                return Err(CorrectionRefusal::of("no-ledger", "relation").into());
            }
            let entry = held
                .ok()
                .and_then(|index| rows.get(index))
                .ok_or_else(|| CorrectionRefusal::of("predecessor-unknown", "relation"))?;
            wire.bounds.poll().map_err(NativeRunResultError::Stopped)?;
            if entry.result_identity() != previous {
                let mut was_superseded = false;
                for earlier in entry.superseded() {
                    wire.bounds.poll().map_err(NativeRunResultError::Stopped)?;
                    if earlier == previous {
                        was_superseded = true;
                        break;
                    }
                }
                let cause = if was_superseded {
                    "predecessor-not-latest"
                } else {
                    "predecessor-unknown"
                };
                return Err(CorrectionRefusal::of(cause, "relation").into());
            }
            wire.bounds.poll().map_err(NativeRunResultError::Stopped)?;
            if entry.input_identity() == input {
                return Err(CorrectionRefusal::of("unchanged-input", "relation").into());
            }
            // A run result echoes no correspondence (FR-516), so a
            // predecessor written under one is another correspondence.
            if entry.has_correspondence() {
                return Err(CorrectionRefusal::of("correspondence-changed", "relation").into());
            }
            let lineage = entry
                .lineage()
                .checked_add(1)
                .filter(|lineage| *lineage <= LINEAGE_CEILING)
                .ok_or_else(|| CorrectionRefusal::of("lineage", "relation"))?;
            (lineage, Some(entry))
        }
    };
    // SHA-256's textual spelling is seven prefix bytes and two bytes per digest byte.
    let retained = fsl_replay_base::proof_result::shared_storage_bytes::<CorrectionRecord>()
        .checked_add(7 + 2 * 32)
        .and_then(|bytes| bytes.checked_add(input.len()))
        .and_then(|bytes| bytes.checked_add(relation.predecessor().map_or(0, str::len)))
        .ok_or(fsl_replay_base::result::CauseCodecError::PathAdmissionSizeOverflow)?;
    let mut storage = wire
        .storage
        .reserve(length_amount(retained))
        .map_err(NativeRunResultError::Stopped)?;
    let result_identity =
        fsl_eval::temporal::correction_identity(input, relation.kind(), relation.predecessor())
            .map_err(|_| CorrectionRefusal::of("result-identity", "relation"))?
            .0;
    let entry = LedgerResultProjection {
        key,
        result_identity: &result_identity,
        input_identity: input,
        correspondence: None,
        lineage,
        superseded: SupersededProjection { previous },
    };
    let projected = LedgerProjection {
        format: ledger.map_or(EVIDENCE_LEDGER_FORMAT, |ledger| ledger.format_tag()),
        results: LedgerRowsProjection { rows, held, entry },
    };
    let ledger = materialize_ledger(&projected, wire.bounds, &mut storage)?;
    Ok(Arc::new(CorrectionRecord {
        result_identity,
        input_identity: input.to_owned(),
        relation: relation.clone(),
        lineage,
        ledger,
        _storage: storage,
    }))
}

/// [`settle_correction`] for the run of `selection`: a timestamped trace's
/// relation, evidence ledger and admitted late observations (FR-641's
/// temporal selection members). A run over any other trace carries none
/// and is left as it is.
///
/// # Errors
///
/// As [`settle_correction`].
#[implements("FR-526-AC-1", "FR-526-AC-3", "FSpec-FR-331-AC-87")]
pub fn settle_run_correction(
    report: &mut ClauseRunReport,
    selection: &ClauseRunSelection,
    wire: &WireLimits<'_>,
) -> Result<(), NativeRunResultError> {
    let record = run_correction(report, selection, wire)?;
    if let (Some(window), Some(record)) = (report.finite_window.as_mut(), record) {
        *window.correction_mut() = Some(record);
    }
    Ok(())
}

/// Settle a new correction record when the report's window has none.
///
/// # Errors
///
/// As [`settle_correction`].
#[implements("FR-526-AC-1", "FR-526-AC-3", "FSpec-FR-331-AC-87")]
pub(crate) fn run_correction(
    report: &ClauseRunReport,
    selection: &ClauseRunSelection,
    wire: &WireLimits<'_>,
) -> Result<Option<Arc<CorrectionRecord>>, NativeRunResultError> {
    let Some(window) = report.finite_window.as_ref() else {
        return Ok(None);
    };
    if window.correction().is_some() {
        return Ok(None);
    }
    let (ClauseRunSelection::Temporal { trace, .. }
    | ClauseRunSelection::SampledTemporal { trace, .. }) = selection
    else {
        return Ok(None);
    };
    let TraceInput::Timestamped { window: input, .. } = trace else {
        return Ok(None);
    };
    let late = &input.late;
    correction(
        window,
        &late.relation,
        late.evidence_ledger.as_ref(),
        !late.admit_late.is_empty(),
        wire,
    )
    .map(Some)
}

#[implements("FR-526-AC-9", "FR-526-AC-10", "FSpec-FR-331-AC-87")]
fn compare_key(
    left: &EvidenceKey,
    right: &EvidenceKey,
    bounds: &Bounds,
) -> Result<Ordering, NativeRunResultError> {
    for (left, right) in left.labels().into_iter().zip(right.labels()) {
        bounds.poll().map_err(NativeRunResultError::Stopped)?;
        let order = left.cmp(right);
        if order != Ordering::Equal {
            return Ok(order);
        }
    }
    bounds.poll().map_err(NativeRunResultError::Stopped)?;
    let order = left.ordinal().cmp(&right.ordinal());
    if order != Ordering::Equal {
        return Ok(order);
    }
    Ok(match (left.trigger(), right.trigger()) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(left), Some(right)) => {
            bounds.poll().map_err(NativeRunResultError::Stopped)?;
            left.cmp(right)
        }
    })
}

#[implements("FR-526-AC-9", "FR-526-AC-10", "FSpec-FR-331-AC-87")]
fn find_entry(
    rows: &[LedgerResult],
    key: &EvidenceKey,
    bounds: &Bounds,
) -> Result<Result<usize, usize>, NativeRunResultError> {
    let mut start = 0;
    let mut end = rows.len();
    while start < end {
        let middle = start + (end - start) / 2;
        match compare_key(rows[middle].key(), key, bounds)? {
            Ordering::Less => start = middle + 1,
            Ordering::Equal => return Ok(Ok(middle)),
            Ordering::Greater => end = middle,
        }
    }
    Ok(Err(start))
}

#[derive(Serialize)]
struct LedgerProjection<'a> {
    format: &'a str,
    results: LedgerRowsProjection<'a>,
}

struct LedgerRowsProjection<'a> {
    rows: &'a [LedgerResult],
    held: Result<usize, usize>,
    entry: LedgerResultProjection<'a>,
}

#[derive(Serialize)]
struct LedgerResultProjection<'a> {
    key: &'a EvidenceKey,
    result_identity: &'a str,
    input_identity: &'a str,
    correspondence: Option<&'a serde_json::Value>,
    lineage: u64,
    superseded: SupersededProjection<'a>,
}

struct SupersededProjection<'a> {
    previous: Option<&'a LedgerResult>,
}

impl Serialize for SupersededProjection<'_> {
    #[implements("FR-526-AC-3", "FR-975-AC-1")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let length = self
            .previous
            .map_or(Some(0), |previous| previous.superseded().len().checked_add(1))
            .ok_or_else(|| serde::ser::Error::custom("correction lineage size overflow"))?;
        let mut sequence = serializer.serialize_seq(Some(length))?;
        if let Some(previous) = self.previous {
            for earlier in previous.superseded() {
                sequence.serialize_element(earlier)?;
            }
            sequence.serialize_element(previous.result_identity())?;
        }
        sequence.end()
    }
}

impl Serialize for LedgerRowsProjection<'_> {
    #[implements("FR-526-AC-3", "FR-975-AC-1")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let length = if self.held.is_ok() {
            Some(self.rows.len())
        } else {
            self.rows.len().checked_add(1)
        }
        .ok_or_else(|| serde::ser::Error::custom("correction ledger size overflow"))?;
        let insertion = match self.held {
            Ok(index) | Err(index) => index,
        };
        let mut sequence = serializer.serialize_seq(Some(length))?;
        for (index, row) in self.rows.iter().enumerate() {
            if index == insertion {
                sequence.serialize_element(&self.entry)?;
                if self.held.is_ok() {
                    continue;
                }
            }
            sequence.serialize_element(row)?;
        }
        if insertion == self.rows.len() {
            sequence.serialize_element(&self.entry)?;
        }
        sequence.end()
    }
}

#[implements("FSpec-FR-331-AC-87")]
/// Count the borrowed wire representation while retaining its exact owner denial.
fn serialized_work(
    value: &impl Serialize,
    owner: &mut OutputAdmission,
) -> Result<usize, NativeRunResultError> {
    struct Counter<'a> {
        owner: &'a mut OutputAdmission,
        bytes: usize,
        denial: Option<fsl_foundation::budget::OutputAdmissionFailure>,
        overflow: bool,
    }
    impl std::io::Write for Counter<'_> {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            let Some(work) = u64::try_from(bytes.len()).ok() else {
                self.overflow = true;
                return Err(std::io::Error::other("correction work size overflow"));
            };
            if let Err(denial) = self.owner.admit_work(work) {
                self.denial = Some(denial);
                return Err(std::io::Error::other("correction work admission stopped"));
            }
            let Some(next) = self.bytes.checked_add(bytes.len()) else {
                self.overflow = true;
                return Err(std::io::Error::other("correction output size overflow"));
            };
            self.bytes = next;
            Ok(bytes.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let mut counter = Counter {
        owner,
        bytes: 0,
        denial: None,
        overflow: false,
    };
    let result = serde_json::to_writer(&mut counter, value);
    if let Some(denial) = counter.denial {
        return Err(fsl_replay_base::result::CauseCodecError::OutputAdmission(denial).into());
    }
    if counter.overflow {
        return Err(fsl_replay_base::result::CauseCodecError::PathAdmissionSizeOverflow.into());
    }
    result?;
    Ok(counter.bytes)
}

#[implements("FSpec-FR-331-AC-87")]
fn admit_identity_work(
    input: &str,
    relation: &RunRelation,
    owner: &mut OutputAdmission,
) -> Result<(), NativeRunResultError> {
    let preimage = (
        "filament.fsl.finite-window-correction/v1",
        input,
        relation.kind(),
        relation.predecessor(),
    );
    let bytes = serialized_work(&preimage, owner)?;
    let work = u64::try_from(bytes)
        .ok()
        .and_then(|bytes| bytes.checked_add(7 + 2 * 32))
        .ok_or(fsl_replay_base::result::CauseCodecError::PathAdmissionSizeOverflow)?;
    owner
        .admit_work(work)
        .map_err(fsl_replay_base::result::CauseCodecError::OutputAdmission)?;
    Ok(())
}

#[implements("FR-526-AC-3", "FSpec-FR-331-AC-87")]
fn materialize_ledger(
    projected: &LedgerProjection<'_>,
    owner: &mut OutputAdmission,
) -> Result<serde_json::Value, NativeRunResultError> {
    let bytes = serialized_work(projected, owner)?;
    let work =
        u64::try_from(bytes).map_err(|_| fsl_replay_base::result::CauseCodecError::PathAdmissionSizeOverflow)?;
    owner
        .admit_work(work)
        .map_err(fsl_replay_base::result::CauseCodecError::OutputAdmission)?;
    owner
        .admit_output_materialization(bytes)
        .map_err(fsl_replay_base::result::CauseCodecError::OutputAdmission)?;
    Ok(serde_json::to_value(projected)?)
}

#[cfg(test)]
mod retention_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_spine::spine::read_evidence_ledger;
    use ix_trace_rs::trace;

    fn entry(package: &str, lineage: u64) -> serde_json::Value {
        let superseded: Vec<String> = (0..lineage).map(|at| format!("r{at}")).collect();
        serde_json::json!({
            "key": {"package": package, "clause": "Seen",
                "occurrence": {"role": "declaration", "ordinal": 0}, "trigger": null},
            "result_identity": "latest", "input_identity": "input",
            "correspondence": null, "lineage": lineage, "superseded": superseded})
    }

    #[test]
    #[trace("FR-526-AC-3", "FSpec-FR-331-AC-87")]
    fn correction_ledger_materialization_preserves_source_and_cumulative_admission() {
        let source = serde_json::json!({
            "format": EVIDENCE_LEDGER_FORMAT,
            "results": [entry("first", 1), entry("third", 0)]
        });
        let source_bytes = serde_json::to_vec(&source).unwrap();
        let ledger = read_evidence_ledger(&source_bytes).unwrap();
        let previous = &ledger.rows()[0];
        let projection = LedgerProjection {
            format: ledger.format_tag(),
            results: LedgerRowsProjection {
                rows: ledger.rows(),
                held: Ok(0),
                entry: LedgerResultProjection {
                    key: previous.key(),
                    result_identity: "r2",
                    input_identity: "changed-input",
                    correspondence: None,
                    lineage: 2,
                    superseded: SupersededProjection {
                        previous: Some(previous),
                    },
                },
            },
        };
        let bytes = serde_json::to_vec(&projection).unwrap().len();
        let work = u64::try_from(bytes).unwrap() * 4;
        let mut denied = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::try_from(bytes).unwrap(),
        });
        assert!(matches!(
            materialize_ledger(&projection, &mut denied),
            Err(NativeRunResultError::Witness(
                fsl_replay_base::result::CauseCodecError::OutputAdmission(
                    fsl_foundation::budget::OutputAdmissionFailure::Work { limit: 0, .. }
                )
            ))
        ));
        assert_eq!(denied.output_bytes(), 0);
        let mut owner = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
            work_units: work,
            output_bytes: u64::try_from(bytes).unwrap(),
        });
        let written = materialize_ledger(&projection, &mut owner).unwrap();
        assert_eq!(written["results"][0]["result_identity"], "r2");
        assert_eq!(written["results"][0]["input_identity"], "changed-input");
        assert_eq!(
            written["results"][0]["superseded"],
            serde_json::json!(["r0", "latest"])
        );
        assert_eq!(written["results"][1], source["results"][1]);
        read_evidence_ledger(&serde_json::to_vec(&written).unwrap())
            .expect("the funded replacement remains the closed ledger form");
        assert_eq!(owner.output_bytes(), u64::try_from(bytes).unwrap());
        assert!(matches!(
            materialize_ledger(&projection, &mut owner),
            Err(NativeRunResultError::Witness(fsl_replay_base::result::CauseCodecError::OutputAdmission(
                fsl_foundation::budget::OutputAdmissionFailure::OutputBytes { consumed, .. }
            ))) if consumed == u64::try_from(bytes).unwrap()
        ));
        assert_eq!(
            serde_json::to_vec(&serde_json::to_value(&ledger).unwrap()).unwrap(),
            source_bytes
        );
    }

    /// FR-975-AC-1: writing a read ledger the way a run writes its
    /// `evidence_ledger` member reproduces its bytes.
    #[trace("TC-2750", "FR-975-AC-1")]
    #[test]
    fn writing_a_read_ledger_reproduces_its_bytes() {
        let document = serde_json::json!({"format": EVIDENCE_LEDGER_FORMAT,
            "results": [entry("first", 0), entry("second", 2)]});
        let bytes = serde_json::to_vec(&document).unwrap();
        let read = read_evidence_ledger(&bytes).unwrap();
        let written = serde_json::to_value(&read).unwrap();
        assert_eq!(serde_json::to_vec(&written).unwrap(), bytes);
    }

    /// FR-975 "The file form": a missing `trigger` or `correspondence`, a
    /// lineage past the ceiling and a repeated member are not the file form.
    #[trace("TC-2751", "FR-975-AC-4")]
    #[test]
    fn a_missing_nullable_member_or_a_lineage_past_the_ceiling_is_refused() {
        for member in ["trigger", "correspondence"] {
            let mut entry = entry("first", 0);
            match member {
                "trigger" => entry["key"].as_object_mut().unwrap().remove(member),
                _ => entry.as_object_mut().unwrap().remove(member),
            };
            let document =
                serde_json::json!({"format": EVIDENCE_LEDGER_FORMAT, "results": [entry]});
            let refused = read_evidence_ledger(&serde_json::to_vec(&document).unwrap());
            assert!(refused.is_err(), "{member}");
        }
        let mut past = entry("first", 0);
        past["lineage"] = serde_json::json!(LINEAGE_CEILING + 1);
        let document = serde_json::json!({"format": EVIDENCE_LEDGER_FORMAT, "results": [past]});
        let refused = read_evidence_ledger(&serde_json::to_vec(&document).unwrap())
            .expect_err("a lineage past the ceiling");
        assert!(refused.reason.contains("lineage"), "{}", refused.reason);
        let repeated = format!(
            "{{\"format\":\"{EVIDENCE_LEDGER_FORMAT}\",\"format\":\"{EVIDENCE_LEDGER_FORMAT}\",\"results\":[]}}"
        );
        assert!(read_evidence_ledger(repeated.as_bytes()).is_err());
    }
}
