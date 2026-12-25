// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-331 state-search causes. Only the native analyze adapter translates
//! native count fields. Provider documents use canonical decimal strings.
use super::{typed_object, CauseValue, ClaimKind, Defect, InconclusiveCause};
use fsl_foundation::scalar_wire::U64String;
use fsl_replay_base::proof_result::SpillStorageFailure;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::shared_wire::identity_octets;
use ix_trace_rs::implements;
use serde_json::{Map, Value};

#[ix_trace_rs::string_edge]
#[implements("FR-621-AC-34")]
pub(super) fn native_counter(cause: &mut Map<String, Value>, key: &str) -> Result<(), Defect> {
    if let Some(count) = cause.get_mut(key) {
        let number = count
            .as_u64()
            .ok_or_else(|| Defect::invalid(format!("/cause/{key}")))?;
        *count = Value::String(number.to_string());
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FR-621-AC-34", "FSpec-FR-331-AC-76")]
pub(super) fn native_fingerprint(cause: &mut Map<String, Value>) -> Result<(), Defect> {
    native_counter(cause, "fingerprint_key_inputs")?;
    for key in ["bits", "seed", "key_inputs"] {
        if cause.contains_key(key) {
            return Err(Defect::unknown(format!("/cause/{key}")));
        }
        let native = format!("fingerprint_{key}");
        let value = cause
            .remove(&native)
            .ok_or_else(|| Defect::missing(format!("/cause/{native}")))?;
        cause.insert(key.to_owned(), value);
    }
    Ok(())
}

/// Spell a terminal record's cause (FR-286, discriminated by `kind`) as the
/// FR-331 result entry member, discriminated by `type`: the inverse of the
/// native analyze adapter above.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-492-AC-2", "FSpec-FR-331-AC-76")]
pub fn entry_spelling(mut cause: Value) -> Value {
    let Some(members) = cause.as_object_mut() else {
        return cause;
    };
    let Some(kind) = members.remove("kind") else {
        return cause;
    };
    if kind == "fingerprint-collision-bound" {
        for key in ["bits", "seed", "key_inputs"] {
            if let Some(value) = members.remove(&format!("fingerprint_{key}")) {
                let value = match value {
                    Value::Number(number) if key == "key_inputs" => {
                        Value::String(number.to_string())
                    }
                    other => other,
                };
                members.insert(key.to_owned(), value);
            }
        }
    }
    if let Some(segment) = members.get_mut("segment") {
        if let Value::Number(number) = segment {
            *segment = Value::String(number.to_string());
        }
    }
    members.insert("type".to_owned(), kind);
    cause
}

/// These provider counters span the full u64 range, unlike read_count.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
fn counter(value: &Value, pointer: &str) -> Result<u64, Defect> {
    value
        .as_str()
        .and_then(U64String::parse)
        .ok_or_else(|| Defect::invalid(pointer.to_owned()))
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-76")]
pub(super) fn collision(value: &Value) -> Result<InconclusiveCause, Defect> {
    typed_object(
        value,
        "cause",
        &[(
            "fingerprint-collision-bound",
            &["bits", "seed", "key_inputs"],
            &[],
        )],
    )?;
    let bits = match value["bits"].as_u64() {
        Some(64) => 64,
        Some(128) => 128,
        _ => return Err(Defect::invalid("/cause/bits".to_owned())),
    };
    let octets = value["seed"]
        .as_str()
        .filter(|text| text.len() == 64)
        .and_then(identity_octets)
        .ok_or_else(|| Defect::invalid("/cause/seed".to_owned()))?;
    let mut seed = [0; 32];
    for (byte, octet) in seed.iter_mut().zip(octets) {
        *byte = octet;
    }
    Ok(InconclusiveCause::FingerprintCollisionBound {
        fingerprint_bits: bits,
        fingerprint_seed: seed,
        fingerprint_key_inputs: counter(&value["key_inputs"], "/cause/key_inputs")?,
    })
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-77")]
pub(super) fn storage(value: &Value) -> Result<SpillStorageFailure, Defect> {
    typed_object(
        value,
        "cause",
        &[(
            "spill-storage-failed",
            &["store", "operation", "category"],
            &["segment"],
        )],
    )?;
    let label = |name: &str, labels: &[&'static str]| {
        labels
            .iter()
            .copied()
            .find(|label| value[name] == *label)
            .ok_or_else(|| Defect::invalid(format!("/cause/{name}")))
    };
    Ok(SpillStorageFailure {
        store: label("store", &["frontier", "seen-set"])?,
        operation: label(
            "operation",
            &[
                "create", "read", "write", "flush", "verify", "close", "remove",
            ],
        )?,
        category: label(
            "category",
            &["permission-denied", "no-space", "invalid-data", "other"],
        )?,
        segment: value
            .get("segment")
            .map(|value| counter(value, "/cause/segment"))
            .transpose()?,
    })
}

#[implements("FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
pub(super) fn check_kind(cause: &CauseValue, kind: ClaimKind) -> Result<(), Defect> {
    let pointer = match cause {
        CauseValue::Spill(_)
        | CauseValue::Inconclusive(InconclusiveCause::FingerprintCollisionBound { .. }) => {
            "/cause/type"
        }
        CauseValue::Incomplete(_, Some(limit), _) => {
            let spill = ModelCheckLimit::SpillMemoryBytes;
            if limit.setting != Some(spill.setting()) {
                return Ok(());
            }
            if limit.bound.unwrap_or(0) == 0 {
                return Err(Defect::invalid("/cause/value".to_owned()));
            }
            if limit.needed.is_some() {
                return Err(Defect::unsupported(
                    "/cause/required".to_owned(),
                    "statistical prerequisite limits",
                ));
            }
            "/cause/limit"
        }
        _ => return Ok(()),
    };
    if !matches!(
        kind,
        ClaimKind::TemporalSatisfaction
            | ClaimKind::OperationContract
            | ClaimKind::GlobalConformance
    ) {
        return Err(Defect::invalid(pointer.to_owned()));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{read_result_entry, EntryCause, ProviderParty};
    use fsl_replay_base::test_support::prelude::FixtureContext;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
    fn provider_search_counters_require_canonical_u64_and_report_the_member() {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let read = |entry: &serde_json::Value| {
            read_result_entry(entry, 7, ProviderParty::FirstParty, &exec)
                .expect("the fixture read is not stopped")
                .expect("valid search member")
        };
        for (result, member, cause) in [
            (
                "inconclusive",
                "key_inputs",
                json!({
                    "type":"fingerprint-collision-bound","bits":64,"seed":"ab".repeat(32)
                }),
            ),
            (
                "failed",
                "segment",
                json!({
                    "type":"spill-storage-failed","store":"frontier","operation":"write",
                    "category":"no-space"
                }),
            ),
        ] {
            let mut entry = json!({"request_index":7,"kind":"temporal-satisfaction",
                "backend":"en-1","result":result,"cause":cause});
            for valid in ["0", "18446744073709551615"] {
                entry["cause"][member] = json!(valid);
                read(&entry);
            }
            for invalid in [
                json!(""),
                json!("00"),
                json!("+1"),
                json!("18446744073709551616"),
                json!(1),
                json!(null),
            ] {
                entry["cause"][member] = invalid;
                let refusal = read_result_entry(&entry, 7, ProviderParty::FirstParty, &exec)
                    .expect("the fixture read is not stopped")
                    .unwrap_err();
                assert_eq!(refusal.pointer, format!("/cause/{member}"));
                assert_eq!(refusal.cause, EntryCause::InvalidValue);
            }
        }
    }
}
