// SPDX-License-Identifier: AGPL-3.0-or-later
//! Candidate rows for the shared General initial-envelope document.

use super::*;
use crate::analyze::exact::candidate::{ranks, rational_bytes, sort, CandidateBudget};
use crate::exact_probabilistic::{LongRunResult, ProbProduct, ProbStateId};
use crate::exact_probabilistic::ItemExec;
use filament_exact::{Outcome, Rational, RationalArithmetic};
use fsl_replay::{
    FairnessRecord, GeneralLongRunDocument, LongRunOptimization, LongRunPolicyChoice,
    LongRunPolicyRow, LongRunProbabilityComponent, LongRunProbabilityDocument,
    ProbabilityLimitReading,
};
use ix_trace_rs::implements;

/// Authenticated claim identity and original timed document metadata.
pub(super) struct Subject<'a> {
    pub(super) identity: fsl_package_base::ObligationIdentity,
    pub(super) claim: fsl_replay::ClaimRef<'a>,
    pub(super) unit: filament_exact::NodeKey,
    pub(super) scale: u64,
    pub(super) residual_choice: bool,
}

fn arithmetic_error(failure: crate::exact_probabilistic::Fail) -> ProbabilityDocumentError {
    match failure {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(stop) => ProbabilityDocumentError::Kernel(stop),
    }
}

fn bounded_subtract(
    left: &Rational,
    right: &Rational,
    exec: &ItemExec<'_>,
) -> Result<Rational, ProbabilityDocumentError> {
    match filament_exact::evaluate_rational_arithmetic(
        RationalArithmetic::Subtract(left, right),
        None,
        exec.bounds(),
        exec.storage(),
    ) {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => match exec.fail(stop) {
            crate::exact_probabilistic::Fail::Stopped(record) => {
                Err(ProbabilityDocumentError::Stopped(record))
            }
            crate::exact_probabilistic::Fail::Kernel(stop) => {
                Err(ProbabilityDocumentError::Kernel(stop))
            }
        },
    }
}

fn bounded_compare(
    left: &Rational,
    right: &Rational,
    exec: &ItemExec<'_>,
) -> Result<std::cmp::Ordering, ProbabilityDocumentError> {
    crate::analyze::exact::arithmetic::compare(exec, left, right).map_err(|failure| match failure {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(stop) => ProbabilityDocumentError::Kernel(stop),
    })
}

fn selected_action(
    product: &ProbProduct,
    state: ProbStateId,
    policy: &[Option<usize>],
    exec: &ItemExec<'_>,
) -> Result<crate::exact_probabilistic::ProductAction, ProbabilityDocumentError> {
    crate::exact_probabilistic::policy_action(product, state, policy, exec)
        .map_err(|error| match error {
            crate::exact_probabilistic::WitnessError::Stopped(stopped) => {
                ProbabilityDocumentError::Stopped(stopped.0)
            }
            _ => ProbabilityDocumentError::Malformed,
        })?
        .ok_or(ProbabilityDocumentError::Malformed)
}

fn key(
    product: &ProbProduct,
    state: ProbStateId,
) -> Result<&ProbabilityProductKey, ProbabilityDocumentError> {
    product
        .states
        .get(state.index())
        .and_then(|state| state.certificate_state.as_ref())
        .ok_or(ProbabilityDocumentError::Malformed)
}

pub(super) fn value_row(
    product: &ProbProduct,
    state: ProbStateId,
    value: &Rational,
    candidate: &mut CandidateBudget<'_>,
    exec: &ItemExec<'_>,
) -> Result<ExactProbabilityValue, ProbabilityDocumentError> {
    let key = key(product, state)?;
    candidate.reserve(
        &exec.ctx(),
        std::mem::size_of::<ExactProbabilityValue>()
            .saturating_add(key.as_bytes().len())
            .saturating_add(rational_bytes(value)),
    )?;
    Ok(ExactProbabilityValue {
        state: key.clone(),
        value: crate::analyze::exact::arithmetic::owned_copy(exec, value)
            .map_err(arithmetic_error)?,
    })
}

/// Source and numerical owners supply candidate data only. The independent
/// original-subject checker must still authenticate every row and recipe.
#[implements("FR-920-AC-11", "FR-204-AC-45", "FR-924-AC-10", "FSpec-FR-725-AC-20")]
pub(super) fn document(
    subject: Subject<'_>,
    parts: &[(&ProbProduct, &LongRunResult)],
    fairness: Vec<FairnessRecord>,
    candidate: &mut CandidateBudget<'_>,
    exec: &ItemExec<'_>,
    mut action: impl FnMut(
        usize,
        ProbStateId,
        &crate::exact_probabilistic::ProductAction,
        &mut CandidateBudget<'_>,
        &fsl_eval::context::EvalContext<'_>,
    ) -> Result<fsl_replay::ProductAction, ProbabilityDocumentError>,
) -> Result<GeneralLongRunDocument, ProbabilityDocumentError> {
    let Subject {
        identity,
        claim,
        unit,
        scale,
        residual_choice,
    } = subject;
    let ProbForm::LongRunFraction { bound, .. } = &claim.form() else {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    };
    let mut values = Vec::new();
    let mut predicate_states = Vec::new();
    let mut components = Vec::new();
    let mut ranking = Vec::new();
    let mut policy = Vec::new();
    for (part, (product, solution)) in parts.iter().enumerate() {
        if solution.values.len() != product.states.len()
            || solution.components.len() != solution.gain_bias.len()
        {
            return Err(ProbabilityDocumentError::Malformed);
        }
        candidate.reserve(
            &exec.ctx(),
            product.states.len().saturating_mul(
                std::mem::size_of::<ExactProbabilityValue>()
                    + std::mem::size_of::<ProbabilityProductKey>()
                    + std::mem::size_of::<bool>(),
            ),
        )?;
        let mut committed = vec![false; product.states.len()];
        for state in product.ids() {
            let ExtRational::Finite(value) = &solution.values[state.index()] else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            let row = value_row(product, state, value, candidate, exec)?;
            if product
                .labels
                .get(state.index())
                .and_then(|labels| labels.first())
                == Some(&true)
            {
                candidate.reserve(&exec.ctx(), row.state.as_bytes().len())?;
                predicate_states.push(row.state.clone());
            }
            values.push(row);
        }
        let selected = solution
            .component_policy
            .as_deref()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        for (component, pair) in solution.components.iter().zip(&solution.gain_bias) {
            if bounded_compare(&component.rho, &pair.gain, exec)? != std::cmp::Ordering::Equal
                || component.states.len() != pair.bias.len()
            {
                return Err(ProbabilityDocumentError::Malformed);
            }
            let mut bias = Vec::new();
            let mut core = Vec::new();
            let mut commits = true;
            for state in &component.states {
                let Some(ExtRational::Finite(value)) = solution.values.get(state.index()) else {
                    commits = false;
                    break;
                };
                if bounded_compare(value, &component.rho, exec)? != std::cmp::Ordering::Equal {
                    commits = false;
                    break;
                }
            }
            for (state, value) in &pair.bias {
                bias.push(value_row(product, *state, value, candidate, exec)?);
            }
            sort(&mut bias, |row| &row.state, candidate.cancel)?;
            let anchor = crate::analyze::exact::arithmetic::owned_copy(
                exec,
                &bias
                    .first()
                    .ok_or(ProbabilityDocumentError::Malformed)?
                    .value,
            )
            .map_err(arithmetic_error)?;
            for row in &mut bias {
                candidate.reserve(
                    &exec.ctx(),
                    rational_bytes(&row.value).saturating_add(rational_bytes(&anchor)),
                )?;
                row.value = bounded_subtract(&row.value, &anchor, exec)?;
            }
            for state in &component.states {
                let slot = committed
                    .get_mut(state.index())
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                *slot = commits;
                let choice = selected_action(product, *state, selected, exec)?;
                let state_key = key(product, *state)?;
                candidate.reserve(
                    &exec.ctx(),
                    std::mem::size_of::<LongRunPolicyRow>() + state_key.as_bytes().len(),
                )?;
                core.push(LongRunPolicyRow {
                    state: state_key.clone(),
                    choice: LongRunPolicyChoice::Deterministic(action(
                        part,
                        *state,
                        &choice,
                        candidate,
                        &exec.ctx(),
                    )?),
                });
            }
            sort(&mut core, |row| &row.state, candidate.cancel)?;
            candidate.reserve(
                &exec.ctx(),
                std::mem::size_of::<LongRunProbabilityComponent>()
                    .saturating_add(rational_bytes(&component.rho))
                    .saturating_add(rational_bytes(&pair.gain))
                    .saturating_add(bias.len().saturating_mul(std::mem::size_of::<ExactProbabilityValue>()))
                    .saturating_add(core.len().saturating_mul(std::mem::size_of::<LongRunPolicyRow>())),
            )?;
            components.push(LongRunProbabilityComponent {
                zero_weight: None,
                value: crate::analyze::exact::arithmetic::owned_copy(exec, &component.rho)
                    .map_err(arithmetic_error)?,
                gain: crate::analyze::exact::arithmetic::owned_copy(exec, &pair.gain)
                    .map_err(arithmetic_error)?,
                bias,
                policy: Some(core),
            });
        }
        let selected = solution
            .policy
            .as_deref()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        // The original rank owner is shared with the reset family. It proves
        // proper selected routing through positive-support distance, without
        // requiring every random outcome to decrease at each step.
        let ranks = ranks(product, selected, &committed, candidate, exec)?;
        for state in product.ids() {
            if committed[state.index()] || product.decided.iter().any(|(at, _)| *at == state) {
                continue;
            }
            let choice = selected_action(product, state, selected, exec)?;
            let state_key = key(product, state)?;
            candidate.reserve(
                &exec.ctx(),
                std::mem::size_of::<LongRunPolicyRow>()
                    + std::mem::size_of::<(ProbabilityProductKey, u64)>()
                    + 2 * state_key.as_bytes().len(),
            )?;
            ranking.push((
                state_key.clone(),
                ranks[state.index()].ok_or(ProbabilityDocumentError::Malformed)?,
            ));
            policy.push(LongRunPolicyRow {
                state: state_key.clone(),
                choice: LongRunPolicyChoice::Deterministic(action(
                    part,
                    state,
                    &choice,
                    candidate,
                    &exec.ctx(),
                )?),
            });
        }
    }
    sort(&mut values, |row| &row.state, candidate.cancel)?;
    sort(&mut predicate_states, |row| row, candidate.cancel)?;
    sort(&mut ranking, |row| &row.0, candidate.cancel)?;
    sort(&mut policy, |row| &row.state, candidate.cancel)?;
    sort(&mut components, |row| &row.bias[0].state, candidate.cancel)?;
    Ok(GeneralLongRunDocument {
        certificate: LongRunProbabilityDocument {
            identity,
            optimization: match (&claim.scheduler(), bound) {
                (ProbScheduler::Every, Bound::AtLeast(_)) => LongRunOptimization::Minimum,
                (ProbScheduler::Every, Bound::AtMost(_)) => LongRunOptimization::Maximum,
                (ProbScheduler::Workload(_), _) if !residual_choice => {
                    LongRunOptimization::Workload
                }
                (ProbScheduler::Workload(_), Bound::AtLeast(_)) => {
                    LongRunOptimization::WorkloadMinimum
                }
                (ProbScheduler::Workload(_), Bound::AtMost(_)) => {
                    LongRunOptimization::WorkloadMaximum
                }
            },
            fairness,
            predicate_states,
            values,
            components,
        },
        unit,
        scale,
        reading: match bound {
            Bound::AtLeast(_) => ProbabilityLimitReading::Liminf,
            Bound::AtMost(_) => ProbabilityLimitReading::Limsup,
        },
        ranking,
        policy,
        conditional: None,
    })
}
