// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole original-source envelopes shared by Origin and chain numerators.

use super::*;

#[allow(
    clippy::too_many_arguments,
    reason = "Borrow existing source, claim and original candidate owners."
)]
#[implements("FR-204-AC-44", "FR-204-AC-45", "FR-924-AC-10", "FSpec-FR-725-AC-15")]
pub(super) fn original(
    source: &mut kernel::Source,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    grid: &kernel::Grid,
    limits: &ExactProbLimits,
    document_limits: ProbabilityDocumentLimits,
    candidate: &mut CandidateBudget<'_>,
    exec: &mut EvalContext<'_>,
    cancel: &Cancel,
    objective: UnboundedObjective,
    accounting: &mut accounting::Capture,
) -> Result<LongRunResult, Failure> {
    if !source.dead.is_empty() {
        candidate.reserve(exec, source.product.states.len())?;
        let mut needed = vec![false; source.product.states.len()];
        for state in &source.dead {
            needed[state.index()] = true;
        }
        refine_source_locks(
            source,
            timed,
            claim,
            grid,
            &needed,
            limits,
            document_limits.storage_bytes,
            candidate,
            exec,
            cancel,
        )?;
        if !source.dead.is_empty() {
            return Err(Failure::Unavailable);
        }
    }
    let accepting = source
        .accepting_components(&*exec, cancel)
        .map_err(|error| match error {
            crate::exact_probabilistic::FairProductError::Product(error) => {
                Failure::Numerical(error)
            }
            _ => Failure::Unavailable,
        })?;
    complete_source_locks(
        source,
        &accepting,
        timed,
        claim,
        grid,
        limits,
        document_limits.storage_bytes,
        candidate,
        exec,
        cancel,
    )?;
    candidate.reserve(exec, source.product.states.len())?;
    let mut target = vec![false; source.product.states.len()];
    for component in &accepting {
        for state in component {
            target[*state] = true;
        }
    }
    for (state, _) in &source.product.decided {
        target[state.index()] = true;
    }
    let mut domain = Graph::new(&source.product)?
        .almost_sure_reach_with_work(&target, &mut || {
            crate::exact_probabilistic::charge_refinement_work(&*exec, cancel)
        })?;
    if domain.iter().any(|covered| !*covered) {
        for covered in &mut domain {
            *covered = !*covered;
        }
        if !refine_source_locks(
            source,
            timed,
            claim,
            grid,
            &domain,
            limits,
            document_limits.storage_bytes,
            candidate,
            exec,
            cancel,
        )? {
            return Err(Failure::Unavailable);
        }
        // The uncovered mask never includes a previously accepted core.
        for (state, _) in &source.product.decided {
            target[state.index()] = true;
        }
        if Graph::new(&source.product)?
            .almost_sure_reach_with_work(&target, &mut || {
                crate::exact_probabilistic::charge_refinement_work(&*exec, cancel)
            })?
            .iter()
            .any(|covered| !*covered)
        {
            return Err(Failure::Unavailable);
        }
    }
    candidate.reserve(
        exec,
        source
            .product
            .states
            .len()
            .saturating_mul(std::mem::size_of::<bool>()),
    )?;
    let predicate = source
        .product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    Ok(decide_general_delay_long_run_mdp(
        &source.product,
        &predicate,
        &accepting,
        objective,
        accounting::solver(accounting, limits),
        cancel,
        exec,
    )?)
}
