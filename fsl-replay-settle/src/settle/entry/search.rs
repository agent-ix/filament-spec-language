// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-331 state-search causes. Only the native analyze adapter translates
//! native count fields. Provider documents use canonical decimal strings.
use super::{typed_object, CauseValue, ClaimKind, Defect, InconclusiveCause};
use fsl_foundation::scalar_wire::U64String;
use fsl_replay_base::proof_result::SpillStorageFailure;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::implements;
use serde::Deserialize;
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
    let bad_seed = || Defect::invalid("/cause/seed".to_owned());
    let text = value["seed"]
        .as_str()
        .filter(|text| {
            text.len() == 64 && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        })
        .ok_or_else(bad_seed)?;
    let mut seed = [0; 32];
    for (byte, pair) in seed.iter_mut().zip(text.as_bytes().chunks_exact(2)) {
        *byte = u8::from_str_radix(std::str::from_utf8(pair).map_err(|_| bad_seed())?, 16)
            .map_err(|_| bad_seed())?;
    }
    let inputs = U64String::deserialize(&value["key_inputs"])
        .map_err(|_| Defect::invalid("/cause/key_inputs".to_owned()))?;
    Ok(InconclusiveCause::FingerprintCollisionBound {
        fingerprint_bits: bits,
        fingerprint_seed: seed,
        fingerprint_key_inputs: inputs.0,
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
            .map(U64String::deserialize)
            .transpose()
            .map_err(|_| Defect::invalid("/cause/segment".to_owned()))?
            .map(|value| value.0),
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
            if limit.limit != spill.as_str() && limit.setting != spill.setting() {
                return Ok(());
            }
            if limit.limit != spill.as_str() || limit.setting != spill.setting() {
                return Err(Defect::unsupported(
                    "/cause/limit".to_owned(),
                    &limit.setting,
                ));
            }
            if limit.value == 0 {
                return Err(Defect::invalid("/cause/value".to_owned()));
            }
            if limit.required.is_some() {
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
