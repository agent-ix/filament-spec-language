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
/// step parameter. The wire graph already resolved the declaration in this
/// package. A member name alone cannot identify its enum.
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
