// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funded publication of the original recording output field table.

#![expect(
    clippy::result_large_err,
    reason = "FR-895-AC-57 requires allocation-free latched refusals from fsl_engine_protocol::protocol_analysis::recording: actual RecordingRefusal/PrefixRefusal are 272/288 bytes; historical candidate minima with retained pointer/position/output are 160/176, native PrefixBudget 96. Different large-error origins require separate justification."
)]

use super::{recording_output_native, recording_output_text, recording_output_vec};
use crate::protocol_analysis::recording::RecordingRefusal;
use fsl_replay::outcome::RecordingConformanceOutput;
use fsl_replay::{ConformanceGlobalOutput, ConformanceInstanceRecoveryOutput};
use ix_trace_rs::implements;
/// Materialize the existing raw output field table BEFORE native prefix work.
/// Nested owned JSON uses the same admitted cloning walker as contextual reads.
#[implements("FR-621-AC-42", "FR-895-AC-57", "FR-895-AC-58")]
pub(super) fn raw_payload_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    output: &RecordingConformanceOutput,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<serde_json::Value, RecordingRefusal> {
    use serde_json::Value;
    if output.global.is_some()
        || output.instance_recovery.is_some()
        || output.max_messages.is_some()
        || output.projections.is_some()
        || output.replay.is_some()
        || output.prefixes.is_some()
    {
        return Err(RecordingRefusal::fault(
            "recording-raw-payload",
            "raw publication has no native conclusions",
        ));
    }
    let mut admit = |kind, amount| {
        fsl_replay::protocol_analysis::admit_native_protocol_charge(
            system, original, cancel, kind, amount, locus,
        )
        .map_err(recording_output_native)
    };
    let mut text = |value: &str| recording_output_text(value, &mut admit).map(Value::String);
    // All user-sized nested values are already-owned originals. This does not
    // use their JSON as provenance or bypass the existing numeric admission.
    let clone_json = |value: &Value| {
        fsl_replay::clone_recording_read_json(original, cancel, value, locus)
            .map_err(recording_output_native)
    };
    let mut rows = recording_output_vec(output.obligations.len(), &mut |kind, amount| {
        fsl_replay::protocol_analysis::admit_native_protocol_charge(
            system, original, cancel, kind, amount, locus,
        )
        .map_err(recording_output_native)
    })?;
    for row in &output.obligations {
        let mut members = recording_payload_object(system, original, cancel, locus)?;
        recording_payload_member(
            &mut members,
            "obligation",
            clone_json(&row.obligation)?,
            system,
            original,
            cancel,
            locus,
        )?;
        recording_payload_member(
            &mut members,
            "verdict",
            text(&row.verdict)?,
            system,
            original,
            cancel,
            locus,
        )?;
        recording_payload_member(
            &mut members,
            "basis",
            text(&row.basis)?,
            system,
            original,
            cancel,
            locus,
        )?;
        if let Some(cause) = &row.cause {
            recording_payload_member(
                &mut members,
                "cause",
                text(cause)?,
                system,
                original,
                cancel,
                locus,
            )?;
        }
        if let Some(witness) = &row.witness {
            recording_payload_member(
                &mut members,
                "witness",
                clone_json(witness)?,
                system,
                original,
                cancel,
                locus,
            )?;
        }
        if let Some(attempts) = &row.attempt_outcomes {
            let mut array = recording_output_vec(attempts.len(), &mut |kind, amount| {
                fsl_replay::protocol_analysis::admit_native_protocol_charge(
                    system, original, cancel, kind, amount, locus,
                )
                .map_err(recording_output_native)
            })?;
            for attempt in attempts {
                let mut entry = recording_payload_object(system, original, cancel, locus)?;
                let observation = fsl_replay::project_native_protocol_output(
                    system,
                    original,
                    cancel,
                    &attempt.observation,
                    locus,
                )
                .map_err(recording_output_native)?;
                recording_payload_member(
                    &mut entry,
                    "observation",
                    observation,
                    system,
                    original,
                    cancel,
                    locus,
                )?;
                recording_payload_member(
                    &mut entry,
                    "outcome",
                    text(&attempt.outcome)?,
                    system,
                    original,
                    cancel,
                    locus,
                )?;
                array.push(Value::Object(entry));
            }
            recording_payload_member(
                &mut members,
                "attempt_outcomes",
                Value::Array(array),
                system,
                original,
                cancel,
                locus,
            )?;
        }
        for (name, values) in [("violations", &row.violations), ("awaiting", &row.awaiting)] {
            if values.is_empty() {
                continue;
            }
            let mut array = recording_output_vec(values.len(), &mut |kind, amount| {
                fsl_replay::protocol_analysis::admit_native_protocol_charge(
                    system, original, cancel, kind, amount, locus,
                )
                .map_err(recording_output_native)
            })?;
            for value in values {
                array.push(text(value)?);
            }
            recording_payload_member(
                &mut members,
                name,
                Value::Array(array),
                system,
                original,
                cancel,
                locus,
            )?;
        }
        rows.push(Value::Object(members));
    }
    let mut closure = recording_payload_object(system, original, cancel, locus)?;
    recording_payload_member(
        &mut closure,
        "state",
        text(&output.closure.state)?,
        system,
        original,
        cancel,
        locus,
    )?;
    recording_payload_member(
        &mut closure,
        "producer",
        text(&output.closure.producer)?,
        system,
        original,
        cancel,
        locus,
    )?;
    let mut premises = recording_output_vec(output.closure.premises.len(), &mut |kind, amount| {
        fsl_replay::protocol_analysis::admit_native_protocol_charge(
            system, original, cancel, kind, amount, locus,
        )
        .map_err(recording_output_native)
    })?;
    for premise in &output.closure.premises {
        premises.push(clone_json(premise)?);
    }
    recording_payload_member(
        &mut closure,
        "premises",
        Value::Array(premises),
        system,
        original,
        cancel,
        locus,
    )?;
    let mut root = recording_payload_object(system, original, cancel, locus)?;
    recording_payload_member(
        &mut root,
        "obligations",
        Value::Array(rows),
        system,
        original,
        cancel,
        locus,
    )?;
    recording_payload_member(
        &mut root,
        "closure",
        Value::Object(closure),
        system,
        original,
        cancel,
        locus,
    )?;
    let identity = output.recording.as_ref().ok_or_else(|| {
        RecordingRefusal::fault(
            "recording-raw-payload",
            "original recording identity is present",
        )
    })?;
    let mut recording = recording_payload_object(system, original, cancel, locus)?;
    recording_payload_member(
        &mut recording,
        "authority",
        text(&identity.authority)?,
        system,
        original,
        cancel,
        locus,
    )?;
    recording_payload_member(
        &mut recording,
        "identity",
        text(&identity.identity)?,
        system,
        original,
        cancel,
        locus,
    )?;
    recording_payload_member(
        &mut root,
        "recording",
        Value::Object(recording),
        system,
        original,
        cancel,
        locus,
    )?;
    Ok(Value::Object(root))
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn recording_payload_object<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<serde_json::Map<String, serde_json::Value>, RecordingRefusal> {
    fsl_replay::protocol_analysis::admit_native_protocol_charge(
        system,
        original,
        cancel,
        filament_contract_model::NativeJoinChargeKind::Work,
        1,
        locus,
    )
    .map_err(recording_output_native)?;
    Ok(serde_json::Map::new())
}

#[allow(
    clippy::too_many_arguments,
    reason = "The existing output field owner receives original controls directly."
)]
#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn recording_payload_member<M: fsl_eval::simulation::protocol::MemoryModel>(
    object: &mut serde_json::Map<String, serde_json::Value>,
    name: &'static str,
    value: serde_json::Value,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), RecordingRefusal> {
    let key = recording_payload_key(name, system, original, cancel, locus)?;
    object.insert(key, value);
    Ok(())
}

/// Original global field table under the existing certification policy. Only
/// metadata is owned; no rows or native coverage are reconstructed here.
#[implements("FR-990-AC-19", "FR-1052-AC-9", "FR-895-AC-58")]
pub(super) fn global_payload_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    global: &ConformanceGlobalOutput,
    withhold: bool,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<serde_json::Value, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    use serde_json::Value;
    let withheld = withhold && global.label == "proved";
    let mut admit = |kind, amount| {
        fsl_replay::protocol_analysis::admit_native_protocol_charge(
            system, original, cancel, kind, amount, locus,
        )
        .map_err(recording_output_native)
    };
    let mut global_members = recording_payload_object(system, original, cancel, locus)?;
    for (name, value) in [
        (
            "label",
            if withheld {
                "inconclusive"
            } else {
                global.label.as_str()
            },
        ),
        (
            "basis",
            if withheld {
                "unsettled"
            } else {
                global.basis.as_str()
            },
        ),
    ] {
        let value = Value::String(recording_output_text(value, &mut admit)?);
        recording_payload_member(
            &mut global_members,
            name,
            value,
            system,
            original,
            cancel,
            locus,
        )?;
    }
    admit(K::Work, 1)?;
    recording_payload_member(
        &mut global_members,
        "complete",
        Value::Bool(global.complete && !withheld),
        system,
        original,
        cancel,
        locus,
    )?;
    if let Some(cause) = if withheld {
        Some("proof-not-certified")
    } else {
        global.cause.as_deref()
    } {
        let value = Value::String(recording_output_text(cause, &mut admit)?);
        recording_payload_member(
            &mut global_members,
            "cause",
            value,
            system,
            original,
            cancel,
            locus,
        )?;
    }
    Ok(Value::Object(global_members))
}

/// Prepare both Complete supplements before modifying the owned raw payload.
/// The original consumer establishes Complete authority; these bytes do not.
#[implements("FR-990-AC-19", "FR-895-AC-57", "FR-895-AC-58")]
#[allow(
    clippy::too_many_arguments,
    reason = "Original controls and output owners remain explicit."
)]
pub(super) fn complete_payload_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    output: &mut serde_json::Value,
    global: &ConformanceGlobalOutput,
    summaries: &[ConformanceInstanceRecoveryOutput],
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), RecordingRefusal> {
    use fsl_replay::ConformanceRecoveryOutcome;
    use serde_json::Value;
    let root = output.as_object_mut().ok_or_else(|| {
        RecordingRefusal::fault(
            "recording-complete-payload",
            "the original raw payload is an object",
        )
    })?;
    if root.contains_key("global") || root.contains_key("instance_recovery") {
        return Err(RecordingRefusal::fault(
            "recording-complete-payload",
            "raw payload has no native supplements",
        ));
    }
    let mut admit = |kind, amount| {
        fsl_replay::protocol_analysis::admit_native_protocol_charge(
            system, original, cancel, kind, amount, locus,
        )
        .map_err(recording_output_native)
    };
    let global_members = global_payload_funded(global, false, system, original, cancel, locus)?;
    let mut rows = recording_output_vec(summaries.len(), &mut admit)?;
    for summary in summaries {
        let mut members = recording_payload_object(system, original, cancel, locus)?;
        let instance = fsl_replay::project_native_protocol_output(
            system,
            original,
            cancel,
            &summary.instance,
            locus,
        )
        .map_err(recording_output_native)?;
        recording_payload_member(
            &mut members,
            "instance",
            instance,
            system,
            original,
            cancel,
            locus,
        )?;
        let outcome = match summary.outcome {
            ConformanceRecoveryOutcome::Untriggered => "untriggered",
            ConformanceRecoveryOutcome::Pending => "pending",
            ConformanceRecoveryOutcome::Recovered => "recovered",
            ConformanceRecoveryOutcome::PartiallyRecovered => "partially-recovered",
            ConformanceRecoveryOutcome::Unrecovered => "unrecovered",
        };
        let outcome = Value::String(recording_output_text(outcome, &mut admit)?);
        recording_payload_member(
            &mut members,
            "outcome",
            outcome,
            system,
            original,
            cancel,
            locus,
        )?;
        rows.push(Value::Object(members));
    }
    // Finish every fallible admission before adding either native conclusion.
    let global_key = recording_payload_key("global", system, original, cancel, locus)?;
    let summaries_key =
        recording_payload_key("instance_recovery", system, original, cancel, locus)?;
    root.insert(global_key, global_members);
    root.insert(summaries_key, Value::Array(rows));
    Ok(())
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn recording_payload_key<M: fsl_eval::simulation::protocol::MemoryModel>(
    name: &'static str,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<String, RecordingRefusal> {
    let mut admit = |kind, amount| {
        fsl_replay::protocol_analysis::admit_native_protocol_charge(
            system, original, cancel, kind, amount, locus,
        )
        .map_err(recording_output_native)
    };
    // Existing Admission JSON builder's object-node metadata tariff.
    admit(
        filament_contract_model::NativeJoinChargeKind::Storage,
        (4 * std::mem::size_of::<(String, serde_json::Value)>()) as u128,
    )?;
    recording_output_text(name, &mut admit)
}
