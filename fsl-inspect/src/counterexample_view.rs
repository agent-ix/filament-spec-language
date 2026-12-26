// SPDX-License-Identifier: AGPL-3.0-or-later
//! A projection of the ordered steps already carried by a trace counterexample.

use filament_canonical::{Limits, Node, NodeRef};
use filament_exact::{Bounds, Cancel, StorageBudget, StorageLease};
use fsl_foundation::diagnostic::StageFailure;
use fsl_replay::shared_wire::{IdentityAdmission, StateLocus};
use fsl_replay::CauseCodecError;
use ix_trace_rs::implements;
use serde::Serialize;
use serde_json::{value::RawValue, Value};

use crate::{query::OmittedEntry, EntryBudget, InspectCause, InspectFailure};

pub(crate) const SECTIONS: [(&str, &str); 2] = [("prefix", "step"), ("loop", "loop step")];

#[derive(Debug, Serialize)]
pub(crate) struct TraceCounterexampleView<'a> {
    trace: &'a str,
    prefix: Vec<TraceStep<'a>>,
    #[serde(rename = "loop")]
    loop_steps: Vec<TraceStep<'a>>,
}

#[derive(Debug, Serialize)]
#[serde(untagged)]
pub(crate) enum TraceStep<'a> {
    Observed {
        document: &'a Value,
    },
    Model {
        transition: &'a Value,
        post_state: &'a Value,
        #[serde(skip_serializing_if = "Option::is_none")]
        delay: Option<&'a Value>,
        state_value: Option<StateValue>,
    },
}

#[derive(Debug, Serialize)]
#[serde(transparent)]
pub(crate) struct StateValue {
    pub(crate) raw: Box<RawValue>,
    #[serde(skip)]
    _storage: StorageLease,
}

#[implements("FR-297-AC-11")]
pub(crate) fn trace_counterexample_view<'a>(
    counterexample: Option<&'a Value>,
    budget: &mut EntryBudget,
    cancel: &Cancel,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<TraceCounterexampleView<'a>, InspectFailure<InspectCause>> {
    let counterexample = counterexample.ok_or_else(incompatible)?;
    let trace = counterexample
        .get("trace")
        .and_then(Value::as_str)
        .filter(|trace| matches!(*trace, "model" | "observed"))
        .ok_or_else(incompatible)?;
    let mut read = |section: &str| {
        let steps = counterexample
            .get(section)
            .and_then(Value::as_array)
            .ok_or_else(incompatible)?;
        let mut kept = Vec::new();
        for (position, step) in steps.iter().enumerate() {
            if budget.admit(cancel, || {
                OmittedEntry::named("step", format!("/{section}/{position}"))
            })? {
                let step = if trace == "observed" {
                    let document = step
                        .get("document")
                        .filter(|document| document_identity(document).is_some())
                        .ok_or_else(incompatible)?;
                    TraceStep::Observed { document }
                } else {
                    let transition = step.get("transition").ok_or_else(incompatible)?;
                    let post_state = step.get("post_state").ok_or_else(incompatible)?;
                    TraceStep::Model {
                        transition,
                        post_state,
                        delay: step.get("delay"),
                        state_value: bounded_model_state(post_state, bounds, storage)?,
                    }
                };
                kept.push(step);
            }
        }
        Ok::<_, InspectFailure<InspectCause>>(kept)
    };
    Ok(TraceCounterexampleView {
        trace,
        prefix: read("prefix")?,
        loop_steps: read("loop")?,
    })
}

fn incompatible() -> StageFailure<InspectCause> {
    StageFailure::Refused(InspectCause::IncompatibleSelection {
        selector: String::from("counterexample"),
    })
}

pub(crate) fn document_identity(document: &Value) -> Option<&str> {
    document.get("identity").and_then(Value::as_str)
}

fn bounded_model_state(
    locus: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<StateValue>, InspectFailure<InspectCause>> {
    let encoded = locus
        .get("key")
        .and_then(Value::as_str)
        .ok_or_else(incompatible)?;
    let _key_storage = storage.reserve(filament_exact::length_amount(encoded.len()))?;
    let key = StateLocus::read(locus).map_err(|_| incompatible())?;
    let bytes = key.key().as_bytes();
    let mut reservation = IdentityAdmission::new(bounds, storage)?;
    let parsed =
        filament_canonical::read_with_reservation(bytes, bytes.len() as u64, &mut reservation);
    check_admission(&mut reservation)?;
    let Ok(parsed) = parsed else {
        return Ok(None);
    };
    let Some(semantic) = model_state(parsed.root()) else {
        return Ok(None);
    };
    let mut output = Vec::new();
    let limits = Limits::new(bytes.len() as u64);
    let written = filament_canonical::encode_with_reservation(
        &mut output,
        &semantic,
        limits,
        &mut reservation,
    );
    check_admission(&mut reservation)?;
    if written.is_err() {
        return Ok(None);
    }
    let retained = storage.reserve(filament_exact::length_amount(output.len()))?;
    Ok(String::from_utf8(output)
        .ok()
        .and_then(|text| RawValue::from_string(text).ok())
        .map(|raw| StateValue {
            raw,
            _storage: retained,
        }))
}

fn check_admission(
    reservation: &mut IdentityAdmission<'_>,
) -> Result<(), InspectFailure<InspectCause>> {
    match reservation.stopped() {
        Ok(()) => Ok(()),
        Err(CauseCodecError::Stopped(stop)) => Err(stop.into()),
        Err(_) => Err(incompatible().into()),
    }
}

/// Project only the semantic member of the model simulation state's canonical
/// envelope. Protocol, product and opaque key kinds do not expose this view.
pub(crate) fn model_state(state: NodeRef<'_>) -> Option<NodeRef<'_>> {
    let Node::Object(members) = state.node() else {
        return None;
    };
    if members.len() != 8 || !matches!(state.get("type")?.node(), Node::String("simulation-state"))
    {
        return None;
    }
    for name in [
        "control",
        "queues",
        "roles",
        "observations",
        "bounds",
        "memory",
    ] {
        let map = state.get(name)?;
        if !matches!(map.get("type")?.node(), Node::String("map"))
            || !matches!(map.get("entries")?.node(), Node::Array(entries) if entries.len() == 0)
        {
            return None;
        }
    }
    let semantic = state.get("semantic")?;
    (matches!(semantic.get("type")?.node(), Node::String("map"))
        && matches!(semantic.get("entries")?.node(), Node::Array(_)))
    .then_some(semantic)
}

impl TraceCounterexampleView<'_> {
    pub(crate) fn sections(&self) -> [&[TraceStep<'_>]; 2] {
        [&self.prefix, &self.loop_steps]
    }
}
