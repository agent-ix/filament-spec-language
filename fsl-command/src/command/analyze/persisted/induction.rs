// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reproduce a stored induction assignment against the independently selected declaration.

use super::{assignment_value, AnalyzeReadError};
use filament_exact::{Cancel, Value};
use fsl_analyze::value_check::ValueCounterexample;
use fsl_foundation::budget::BudgetStop;
use fsl_replay::value_check::{InductionObligation, ParameterDomain, ValueTarget};
use fsl_replay::{CanonicalAssignment, WitnessValue};
use fsl_semantics::value::enumeration::mint_variant_id;
use ix_trace_rs::implements;

/// FR-120 writes an enum's declaration as canonical {node, package} text.
/// The witness reader needs the structural node text instead. Only replace
/// the name after matching the checked domain's exact spelling and case.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
pub(super) fn resolve_enum_names(
    obligation: &InductionObligation,
    counterexample: &mut serde_json::Value,
) -> Result<(), AnalyzeReadError> {
    let Some(entries) = counterexample
        .get_mut("values")
        .and_then(|v| v.as_array_mut())
    else {
        // The assignment reader diagnoses malformed envelopes.
        return Ok(());
    };
    let invalid = || AnalyzeReadError::Context("/items/counterexample/value");
    for entry in entries {
        let Some(value) = entry.get_mut("value").filter(|v| v["type"] == "enum") else {
            continue;
        };
        let filament_exact::ValueType::Enum(shape) = obligation.domain() else {
            return Err(invalid());
        };
        let member = value["member"].as_str().ok_or_else(invalid)?;
        let variant = shape
            .variants()
            .find(|v| v.case() == member)
            .ok_or_else(invalid)?;
        let name = fsl_eval::simulation::model::run_declaration_name(variant.owner())
            .ok_or_else(invalid)?;
        if value["name"] != name {
            return Err(invalid());
        }
        value["name"] = fsl_foundation::node_wire::node_key_to_text(variant.owner())
            .map_err(|_| invalid())?
            .into();
    }
    Ok(())
}

#[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
pub(super) fn replay(
    target: &ValueTarget<'_>,
    obligation: &InductionObligation,
    assignments: Vec<CanonicalAssignment>,
    cancel: &Cancel,
    remaining: &mut u64,
) -> Result<ValueCounterexample, AnalyzeReadError> {
    let parameters = match assignments.len() {
        1 => obligation.base_parameters(),
        2 => obligation.step_parameters(),
        _ => return Err(AnalyzeReadError::Context("/items/counterexample/values")),
    };
    // The wire reader already rejected duplicate keys. Resolve by declaration
    // identity so reversed wire order never reverses the induction step.
    let mut ordered = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let node = parameter.node();
        let assignment = assignments
            .iter()
            .find(|entry| entry.parameter == node)
            .ok_or(AnalyzeReadError::Context("/items/counterexample/parameter"))?;
        ordered.push((node, role_value(parameter.domain(), &assignment.value)?));
    }
    let (result, cases, exhausted) = target
        .replay_induction(&ordered, cancel, *remaining)
        .map_err(AnalyzeReadError::Evaluation)?;
    *remaining = remaining
        .checked_sub(cases)
        .ok_or(AnalyzeReadError::ReplayLimit)?;
    let reproduced = match result {
        Err(BudgetStop::Cancelled(cause)) => return Err(AnalyzeReadError::Cancelled(cause)),
        Err(_) => return Err(AnalyzeReadError::ReplayLimit),
        Ok(_) if exhausted => return Err(AnalyzeReadError::ReplayLimit),
        Ok(None) => return Err(AnalyzeReadError::Context("/items/counterexample/replay")),
        Ok(Some(found)) => found,
    };
    Ok(ValueCounterexample {
        claim: target.claim().clone(),
        parameters: ordered.into_iter().map(|(node, _)| node).collect(),
        reproduced,
    })
}

/// Recover the checked member, including its rank, from the selected base or
/// step parameter. A member name alone cannot identify its enum.
#[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
fn role_value(domain: &ParameterDomain, value: &WitnessValue) -> Result<Value, AnalyzeReadError> {
    let WitnessValue::Enum {
        declaration,
        member,
    } = value
    else {
        return assignment_value(value);
    };
    let invalid = || AnalyzeReadError::Context("/items/counterexample/value");
    let ParameterDomain::Values(members) = domain else {
        return Err(invalid());
    };
    let variant = mint_variant_id(declaration.clone(), member).map_err(|_| invalid())?;
    members
        .iter()
        .find(|value| matches!(value, Value::Enum(found) if found.variant() == &variant))
        .cloned()
        .ok_or_else(invalid)
}
