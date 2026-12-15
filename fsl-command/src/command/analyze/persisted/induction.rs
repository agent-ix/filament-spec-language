// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reproduce a stored induction assignment against the independently selected declaration.

use super::{assignment_value, AnalyzeReadError};
use filament_exact::Cancel;
use fsl_analyze::value_check::ValueCounterexample;
use fsl_foundation::budget::BudgetStop;
use fsl_replay::value_check::{InductionObligation, ValueTarget};
use fsl_replay::CanonicalAssignment;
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
        ordered.push((node, assignment_value(&assignment.value)?));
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
