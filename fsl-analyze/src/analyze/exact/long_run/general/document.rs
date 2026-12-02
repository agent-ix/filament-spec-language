// SPDX-License-Identifier: AGPL-3.0-or-later
//! Candidate rows for the shared General initial-envelope document.

use super::*;
use crate::analyze::exact::candidate::{ranks, rational_bytes, sort, CandidateBudget};
use crate::exact_probabilistic::{policy_action, LongRunResult, ProbProduct, ProbStateId};
use fsl_replay::{
    FairnessRecord, GeneralLongRunDocument, LongRunOptimization, LongRunPolicyChoice,
    LongRunPolicyRow, LongRunProbabilityComponent, LongRunProbabilityDocument,
    ProbabilityLimitReading,
};
use ix_trace_rs::implements;

/// Authenticated claim identity and original timed document metadata.
pub(super) struct Subject<'a> {
    pub(super) identity: fsl_package::ObligationIdentity,
    pub(super) claim: &'a fsl_semantics::check::CheckedProbabilisticClaim,
    pub(super) unit: filament_exact::NodeKey,
    pub(super) scale: u64,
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

fn value_row(
    product: &ProbProduct,
    state: ProbStateId,
    value: &Rational,
    candidate: &mut CandidateBudget<'_>,
) -> Result<ExactProbabilityValue, ProbabilityDocumentError> {
    let key = key(product, state)?;
    candidate.reserve(
        std::mem::size_of::<ExactProbabilityValue>()
            .saturating_add(key.as_bytes().len())
            .saturating_add(rational_bytes(value)),
    )?;
    let mut admission = candidate.admission();
    filament_exact::IntegerDecimalBudget::work(
        &mut admission,
        u64::try_from(key.as_bytes().len()).unwrap_or(u64::MAX),
    )
    .map_err(|_| admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied))?;
    Ok(ExactProbabilityValue {
        state: key.clone(),
        value: value.clone(),
    })
}

/// Source and numerical owners supply candidate data only. The independent
/// original-subject checker must still authenticate every row and recipe.
#[implements("FR-920-AC-11", "FR-204-AC-45", "FR-924-AC-10")]
pub(super) fn document(
    subject: Subject<'_>,
    parts: &[(&ProbProduct, &LongRunResult)],
    fairness: Vec<FairnessRecord>,
    candidate: &mut CandidateBudget<'_>,
    mut action: impl FnMut(
        usize,
        ProbStateId,
        &crate::exact_probabilistic::ProductAction,
        &mut CandidateBudget<'_>,
    ) -> Result<fsl_replay::ProductAction, ProbabilityDocumentError>,
) -> Result<GeneralLongRunDocument, ProbabilityDocumentError> {
    let Subject {
        identity,
        claim,
        unit,
        scale,
    } = subject;
    let ProbForm::LongRunFraction { bound, .. } = &claim.form else {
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
        candidate.reserve(product.states.len().saturating_mul(
            std::mem::size_of::<ExactProbabilityValue>()
                + std::mem::size_of::<ProbabilityProductKey>()
                + std::mem::size_of::<bool>(),
        ))?;
        let mut committed = vec![false; product.states.len()];
        for state in product.ids() {
            let ExtRational::Finite(value) = &solution.values[state.index()] else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            let row = value_row(product, state, value, candidate)?;
            if product
                .labels
                .get(state.index())
                .and_then(|labels| labels.first())
                == Some(&true)
            {
                candidate.reserve(row.state.as_bytes().len())?;
                predicate_states.push(row.state.clone());
            }
            values.push(row);
        }
        let selected = solution
            .component_policy
            .as_deref()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        for (component, pair) in solution.components.iter().zip(&solution.gain_bias) {
            if component.rho != pair.gain || component.states.len() != pair.bias.len() {
                return Err(ProbabilityDocumentError::Malformed);
            }
            let mut bias = Vec::new();
            let mut core = Vec::new();
            let commits = component.states.iter().all(|state| {
                solution.values.get(state.index())
                    == Some(&ExtRational::Finite(component.rho.clone()))
            });
            for (state, value) in &pair.bias {
                bias.push(value_row(product, *state, value, candidate)?);
            }
            sort(
                &mut bias,
                |row| &row.state,
                &mut candidate.meter,
                candidate.cancel,
            )?;
            let anchor = bias
                .first()
                .ok_or(ProbabilityDocumentError::Malformed)?
                .value
                .clone();
            for row in &mut bias {
                row.value = row.value.sub(&anchor);
            }
            for state in &component.states {
                let slot = committed
                    .get_mut(state.index())
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                *slot = commits;
                let choice = policy_action(product, *state, selected)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let state_key = key(product, *state)?;
                candidate.reserve(
                    std::mem::size_of::<LongRunPolicyRow>() + state_key.as_bytes().len(),
                )?;
                core.push(LongRunPolicyRow {
                    state: state_key.clone(),
                    choice: LongRunPolicyChoice::Deterministic(action(
                        part, *state, &choice, candidate,
                    )?),
                });
            }
            sort(
                &mut core,
                |row| &row.state,
                &mut candidate.meter,
                candidate.cancel,
            )?;
            components.push(LongRunProbabilityComponent {
                value: component.rho.clone(),
                gain: pair.gain.clone(),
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
        let ranks = ranks(product, selected, &committed, candidate)?;
        for state in product.ids() {
            if committed[state.index()] || product.decided.iter().any(|(at, _)| *at == state) {
                continue;
            }
            let choice = policy_action(product, state, selected)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let state_key = key(product, state)?;
            candidate.reserve(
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
                    part, state, &choice, candidate,
                )?),
            });
        }
    }
    sort(
        &mut values,
        |row| &row.state,
        &mut candidate.meter,
        candidate.cancel,
    )?;
    sort(
        &mut predicate_states,
        |row| row,
        &mut candidate.meter,
        candidate.cancel,
    )?;
    sort(
        &mut ranking,
        |row| &row.0,
        &mut candidate.meter,
        candidate.cancel,
    )?;
    sort(
        &mut policy,
        |row| &row.state,
        &mut candidate.meter,
        candidate.cancel,
    )?;
    sort(
        &mut components,
        |row| &row.bias[0].state,
        &mut candidate.meter,
        candidate.cancel,
    )?;
    Ok(GeneralLongRunDocument {
        certificate: LongRunProbabilityDocument {
            identity,
            optimization: match (&claim.scheduler, bound) {
                (ProbScheduler::Every, Bound::AtLeast(_)) => LongRunOptimization::Minimum,
                (ProbScheduler::Every, Bound::AtMost(_)) => LongRunOptimization::Maximum,
                (ProbScheduler::Workload(_), _)
                    if parts.iter().all(|(product, _)| {
                        product.kind == crate::exact_probabilistic::ProductKind::Dtmc
                    }) =>
                {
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
