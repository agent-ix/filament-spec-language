// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funded publication of the original recording output field table.

#![expect(
    clippy::result_large_err,
    reason = "FR-895-AC-57 requires allocation-free latched refusals from fsl_engine_protocol::protocol_analysis::recording: actual RecordingRefusal/PrefixRefusal are 272/288 bytes; historical candidate minima with retained pointer/position/output are 160/176, native PrefixBudget 96. Different large-error origins require separate justification."
)]

use super::{
    recording_output_native, recording_output_text, recording_output_vec, PublicationFunds,
};
use crate::protocol_analysis::recording::RecordingRefusal;
use fsl_eval::context::EvalContext;
use fsl_replay::outcome::RecordingConformanceOutput;
use fsl_replay::{ConformanceGlobalOutput, ConformanceInstanceRecoveryOutput};
use ix_trace_rs::implements;
use serde_json::{Map, Value};

/// The original native owner a payload is projected through, under the route.
pub(super) struct PayloadOwner<'s, 'm, M: fsl_eval::simulation::protocol::MemoryModel> {
    pub(super) system: &'s fsl_eval::simulation::protocol::ProtocolSystem<'m, M>,
    pub(super) original: &'s fsl_eval::simulation::model::ReferenceBudget,
    pub(super) locus: filament_contract_model::NativeJoinLocus,
}

impl<M: fsl_eval::simulation::protocol::MemoryModel> PayloadOwner<'_, '_, M> {
    /// Clone an already-owned nested value through the admitted read walker.
    pub(super) fn clone_json(
        &self,
        exec: &EvalContext<'_>,
        value: &Value,
    ) -> Result<Value, RecordingRefusal> {
        fsl_replay::clone_recording_read_json(self.original, exec, value, self.locus)
            .map_err(recording_output_native)
    }

    /// Project a fixed-shape native value to its wire JSON.
    pub(super) fn project<T: filament_canonical::FixedShape + ?Sized>(
        &self,
        exec: &EvalContext<'_>,
        value: &T,
    ) -> Result<Value, RecordingRefusal> {
        fsl_replay::project_native_protocol_output(
            self.system,
            self.original,
            exec,
            value,
            self.locus,
        )
        .map_err(recording_output_native)
    }
}

/// Materialize the existing raw output field table BEFORE native prefix work.
/// Nested owned JSON uses the same admitted cloning walker as contextual reads.
#[implements("FR-621-AC-42", "FR-895-AC-57", "FR-895-AC-58")]
pub(super) fn raw_payload_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    output: &RecordingConformanceOutput,
    owner: &PayloadOwner<'_, '_, M>,
    exec: &EvalContext<'_>,
    funds: &mut dyn PublicationFunds,
) -> Result<Value, RecordingRefusal> {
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
    let text = |value: &str, funds: &mut dyn PublicationFunds| {
        recording_output_text(value, funds).map(Value::String)
    };
    let mut rows = recording_output_vec(output.obligations.len(), funds)?;
    for row in &output.obligations {
        let mut members = recording_payload_object(funds)?;
        // All user-sized nested values are already-owned originals. This does
        // not use their JSON as provenance or bypass the numeric admission.
        let obligation = owner.clone_json(exec, &row.obligation)?;
        recording_payload_member(&mut members, "obligation", obligation, funds)?;
        let verdict = text(&row.verdict, funds)?;
        recording_payload_member(&mut members, "verdict", verdict, funds)?;
        let basis = text(&row.basis, funds)?;
        recording_payload_member(&mut members, "basis", basis, funds)?;
        if let Some(cause) = &row.cause {
            let cause = text(cause, funds)?;
            recording_payload_member(&mut members, "cause", cause, funds)?;
        }
        if let Some(witness) = &row.witness {
            let witness = owner.clone_json(exec, witness)?;
            recording_payload_member(&mut members, "witness", witness, funds)?;
        }
        if let Some(attempts) = &row.attempt_outcomes {
            let mut array = recording_output_vec(attempts.len(), funds)?;
            for attempt in attempts {
                let mut entry = recording_payload_object(funds)?;
                let observation = owner.project(exec, &attempt.observation)?;
                recording_payload_member(&mut entry, "observation", observation, funds)?;
                let outcome = text(&attempt.outcome, funds)?;
                recording_payload_member(&mut entry, "outcome", outcome, funds)?;
                array.push(Value::Object(entry));
            }
            recording_payload_member(&mut members, "attempt_outcomes", Value::Array(array), funds)?;
        }
        for (name, values) in [("violations", &row.violations), ("awaiting", &row.awaiting)] {
            if values.is_empty() {
                continue;
            }
            let mut array = recording_output_vec(values.len(), funds)?;
            for value in values {
                array.push(text(value, funds)?);
            }
            recording_payload_member(&mut members, name, Value::Array(array), funds)?;
        }
        rows.push(Value::Object(members));
    }
    let mut closure = recording_payload_object(funds)?;
    let state = text(&output.closure.state, funds)?;
    recording_payload_member(&mut closure, "state", state, funds)?;
    let producer = text(&output.closure.producer, funds)?;
    recording_payload_member(&mut closure, "producer", producer, funds)?;
    let mut premises = recording_output_vec(output.closure.premises.len(), funds)?;
    for premise in &output.closure.premises {
        premises.push(owner.clone_json(exec, premise)?);
    }
    recording_payload_member(&mut closure, "premises", Value::Array(premises), funds)?;
    let mut root = recording_payload_object(funds)?;
    recording_payload_member(&mut root, "obligations", Value::Array(rows), funds)?;
    recording_payload_member(&mut root, "closure", Value::Object(closure), funds)?;
    let identity = output.recording.as_ref().ok_or_else(|| {
        RecordingRefusal::fault(
            "recording-raw-payload",
            "original recording identity is present",
        )
    })?;
    let mut recording = recording_payload_object(funds)?;
    let authority = text(&identity.authority, funds)?;
    recording_payload_member(&mut recording, "authority", authority, funds)?;
    let identity = text(&identity.identity, funds)?;
    recording_payload_member(&mut recording, "identity", identity, funds)?;
    recording_payload_member(&mut root, "recording", Value::Object(recording), funds)?;
    Ok(Value::Object(root))
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn recording_payload_object(
    funds: &mut dyn PublicationFunds,
) -> Result<Map<String, Value>, RecordingRefusal> {
    funds.poll()?;
    Ok(Map::new())
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn recording_payload_member(
    object: &mut Map<String, Value>,
    name: &'static str,
    value: Value,
    funds: &mut dyn PublicationFunds,
) -> Result<(), RecordingRefusal> {
    let key = recording_payload_key(name, funds)?;
    object.insert(key, value);
    Ok(())
}

/// Original global field table under the existing certification policy. Only
/// metadata is owned; no rows or native coverage are reconstructed here.
#[implements("FR-990-AC-19", "FR-1052-AC-9", "FR-895-AC-58")]
pub(super) fn global_payload_funded(
    global: &ConformanceGlobalOutput,
    withhold: bool,
    funds: &mut dyn PublicationFunds,
) -> Result<Value, RecordingRefusal> {
    let withheld = withhold && global.label == "proved";
    let mut global_members = recording_payload_object(funds)?;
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
        let value = Value::String(recording_output_text(value, funds)?);
        recording_payload_member(&mut global_members, name, value, funds)?;
    }
    funds.poll()?;
    recording_payload_member(
        &mut global_members,
        "complete",
        Value::Bool(global.complete && !withheld),
        funds,
    )?;
    if let Some(cause) = if withheld {
        Some("proof-not-certified")
    } else {
        global.cause.as_deref()
    } {
        let value = Value::String(recording_output_text(cause, funds)?);
        recording_payload_member(&mut global_members, "cause", value, funds)?;
    }
    Ok(Value::Object(global_members))
}

/// Prepare both Complete supplements before modifying the owned raw payload.
/// The original consumer establishes Complete authority; these bytes do not.
#[implements("FR-990-AC-19", "FR-895-AC-57", "FR-895-AC-58")]
pub(super) fn complete_payload_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    output: &mut Value,
    global: &ConformanceGlobalOutput,
    summaries: &[ConformanceInstanceRecoveryOutput],
    owner: &PayloadOwner<'_, '_, M>,
    exec: &EvalContext<'_>,
    funds: &mut dyn PublicationFunds,
) -> Result<(), RecordingRefusal> {
    use fsl_replay::ConformanceRecoveryOutcome;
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
    let global_members = global_payload_funded(global, false, funds)?;
    let mut rows = recording_output_vec(summaries.len(), funds)?;
    for summary in summaries {
        let mut members = recording_payload_object(funds)?;
        let instance = owner.project(exec, &summary.instance)?;
        recording_payload_member(&mut members, "instance", instance, funds)?;
        let outcome = match summary.outcome {
            ConformanceRecoveryOutcome::Untriggered => "untriggered",
            ConformanceRecoveryOutcome::Pending => "pending",
            ConformanceRecoveryOutcome::Recovered => "recovered",
            ConformanceRecoveryOutcome::PartiallyRecovered => "partially-recovered",
            ConformanceRecoveryOutcome::Unrecovered => "unrecovered",
        };
        let outcome = Value::String(recording_output_text(outcome, funds)?);
        recording_payload_member(&mut members, "outcome", outcome, funds)?;
        rows.push(Value::Object(members));
    }
    // Finish every fallible admission before adding either native conclusion.
    let global_key = recording_payload_key("global", funds)?;
    let summaries_key = recording_payload_key("instance_recovery", funds)?;
    root.insert(global_key, global_members);
    root.insert(summaries_key, Value::Array(rows));
    Ok(())
}

#[implements("FR-621-AC-42", "FR-895-AC-58")]
fn recording_payload_key(
    name: &'static str,
    funds: &mut dyn PublicationFunds,
) -> Result<String, RecordingRefusal> {
    // The JSON builder's object-node metadata for one member.
    funds.reserve(4 * std::mem::size_of::<(String, Value)>())?;
    recording_output_text(name, funds)
}
