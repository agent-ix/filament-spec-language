// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-652 certificate wire values, rendered under the provider bounds.

use crate::model_kernel::{Resources, Stop};
use filament_exact::Rational;
use fsl_replay::{HybridBox, HybridInterval};
use fsl_semantics::check::CheckedHybridModel;
use serde_json::{json, Map, Value};

/// One step of a flowpipe or witness certificate.
#[derive(Debug)]
pub(crate) struct HybridReferenceWireStep {
    pub mode: usize,
    pub time: (Rational, Rational),
    pub bx: HybridBox,
    pub ap: HybridBox,
    pub h: Rational,
    pub from: Option<(usize, usize)>,
}

/// An FSpec FR-331 rational object.
pub(crate) fn rational(value: &Rational, resources: &Resources<'_>) -> Result<Value, Stop> {
    let numerator = value
        .numerator()
        .to_decimal_text(resources.bounds(), resources.storage())?;
    let denominator = value
        .denominator()
        .to_decimal_text(resources.bounds(), resources.storage())?;
    Ok(json!({"numerator": numerator.as_str(), "denominator": denominator.as_str()}))
}

fn end(value: Option<&Rational>, resources: &Resources<'_>) -> Result<Value, Stop> {
    match value {
        Some(value) => rational(value, resources),
        None => Ok(Value::Null),
    }
}

fn interval(value: &HybridInterval, resources: &Resources<'_>) -> Result<Value, Stop> {
    Ok(
        json!({"lower": end(value.lower.as_ref(), resources)?, "upper": end(value.upper.as_ref(), resources)?}),
    )
}

/// `bx` keyed by the model's variable names.
pub(crate) fn box_value(
    model: &CheckedHybridModel,
    bx: &HybridBox,
    resources: &Resources<'_>,
) -> Result<Value, Stop> {
    let mut members = Map::new();
    for (variable, x) in model.variables.iter().zip(bx) {
        members.insert(variable.name.as_str().to_owned(), interval(x, resources)?);
    }
    Ok(Value::Object(members))
}

fn step_value(
    model: &CheckedHybridModel,
    step: &HybridReferenceWireStep,
    resources: &Resources<'_>,
) -> Result<Value, Stop> {
    let mut members = Map::new();
    members.insert("mode".into(), model.modes[step.mode].name.as_str().into());
    members.insert(
        "time".into(),
        json!({
            "lower": rational(&step.time.0, resources)?,
            "upper": rational(&step.time.1, resources)?,
        }),
    );
    members.insert("box".into(), box_value(model, &step.bx, resources)?);
    members.insert("apriori".into(), box_value(model, &step.ap, resources)?);
    members.insert("step".into(), rational(&step.h, resources)?);
    if let Some((dwell, transition)) = step.from {
        members.insert(
            "from".into(),
            json!({"dwell": dwell, "transition": transition}),
        );
    }
    Ok(Value::Object(members))
}

/// A `flowpipe` certificate.
pub(crate) fn flowpipe(
    model: &CheckedHybridModel,
    steps: &[HybridReferenceWireStep],
    resources: &Resources<'_>,
) -> Result<Value, Stop> {
    let steps = steps
        .iter()
        .map(|step| step_value(model, step, resources))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(json!({"type": "flowpipe", "steps": steps}))
}

/// A `validated-witness` certificate: one list of steps per trace state.
pub(crate) fn witness(
    model: &CheckedHybridModel,
    dwells: &[Vec<HybridReferenceWireStep>],
    resources: &Resources<'_>,
) -> Result<Value, Stop> {
    let dwells = dwells
        .iter()
        .map(|steps| {
            steps
                .iter()
                .map(|step| step_value(model, step, resources))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(json!({"type": "validated-witness", "dwells": dwells}))
}

/// An `inductive-enclosure` certificate, one box per mode.
pub(crate) fn inductive(
    model: &CheckedHybridModel,
    boxes: &[HybridBox],
    resources: &Resources<'_>,
) -> Result<Value, Stop> {
    let mut members = Map::new();
    for (mode, bx) in model.modes.iter().zip(boxes) {
        members.insert(
            mode.name.as_str().to_owned(),
            box_value(model, bx, resources)?,
        );
    }
    Ok(json!({"type": "inductive-enclosure", "boxes": members}))
}
