// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete source-keyed evidence and scoped endpoint realization.

use super::super::candidate::ranks;
use super::*;
use crate::exact_probabilistic::{policy_action, ProbStateId};
use ix_trace_rs::implements;

#[allow(clippy::too_many_arguments)]
#[implements("FR-920-AC-6", "FR-920-AC-7", "FR-920-AC-8")]
#[implements("FR-920-AC-10")]
pub(super) fn document(
    item: fsl_package_base::ObligationIdentity,
    bound: &Bound,
    source: &Source,
    parts: &[Part],
    system: &ModelSystem<'_>,
    unit: filament_exact::NodeKey,
    candidate: &mut CandidateBudget<'_>,
    exec: &ItemExec<'_>,
) -> Result<ResetLongRunDocument, BuildError> {
    let mut values = Vec::new();
    let mut predicate_states = Vec::new();
    let mut components = Vec::new();
    let mut ranking = Vec::new();
    let mut policy = Vec::new();
    let mut anchors = Vec::new();
    for part in parts {
        let product = &part.expanded.product;
        if product.states.len() != part.solution.values.len() {
            return Err(ProbabilityDocumentError::Malformed.into());
        }
        for state in product.ids() {
            candidate.poll(&exec.ctx())?;
            let ExtRational::Finite(value) = &part.solution.values[state.index()] else {
                return Err(ProbabilityDocumentError::Malformed.into());
            };
            let row = ExactProbabilityValue {
                state: wire_key(&product.states[state.index()])?.clone(),
                value: super::arithmetic::owned_copy(exec, value).map_err(arithmetic_error)?,
            };
            candidate.retain_row(&exec.ctx(), &row)?;
            if product.labels[state.index()][0] {
                predicate_states.push(row.state.clone());
            }
            values.push(row);
        }
        let selected = part
            .solution
            .component_policy
            .as_ref()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let mut committed = vec![false; product.states.len()];
        for (component, pair) in part
            .solution
            .components
            .iter()
            .zip(&part.solution.gain_bias)
        {
            let mut bias = pair
                .bias
                .iter()
                .map(|(state, value)| {
                    Ok(ExactProbabilityValue {
                        state: wire_key(&product.states[state.index()])?.clone(),
                        value: super::arithmetic::owned_copy(exec, value)
                            .map_err(arithmetic_error)?,
                    })
                })
                .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
            sort(&mut bias, |row| &row.state, candidate.cancel)?;
            let first = bias
                .first()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let first_state = first.state.clone();
            let first_value = super::arithmetic::owned_copy(exec, &first.value)
                .map_err(arithmetic_error)?;
            for row in &mut bias {
                let difference = super::arithmetic::sub(exec, &row.value, &first_value)
                    .map_err(arithmetic_error)?;
                row.value =
                    super::arithmetic::owned_copy(exec, &difference).map_err(arithmetic_error)?;
                candidate.retain_row(&exec.ctx(), row)?;
            }
            let scope = ResetLongRunScope::Component(first_state);
            let commits = component.states.iter().all(|state| {
                matches!(&part.solution.values[state.index()], ExtRational::Finite(value) if *value == component.rho)
            });
            let mut component_policy = Vec::new();
            for state in &component.states {
                candidate.poll(&exec.ctx())?;
                committed[state.index()] = commits;
                let choice = policy_action(product, *state, selected, exec)
                    .map_err(witness_error)?
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let row = LongRunPolicyRow {
                    state: wire_key(&product.states[state.index()])?.clone(),
                    choice: LongRunPolicyChoice::Deterministic(action(
                        system,
                        &part.expanded,
                        *state,
                        &choice,
                    )?),
                };
                anchor(
                    &part.expanded,
                    *state,
                    &choice,
                    &row,
                    scope.clone(),
                    source.scale,
                    &mut anchors,
                    exec,
                )?;
                component_policy.push(row);
            }
            sort(&mut component_policy, |row| &row.state, candidate.cancel)?;
            components.push(LongRunProbabilityComponent {
                zero_weight: None,
                value: super::arithmetic::owned_copy(exec, &component.rho)
                    .map_err(arithmetic_error)?,
                gain: super::arithmetic::owned_copy(exec, &component.rho)
                    .map_err(arithmetic_error)?,
                bias,
                policy: Some(component_policy),
            });
        }
        let selected = part
            .solution
            .policy
            .as_ref()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let ranks = ranks(product, selected, &committed, candidate, exec)?;
        for state in product.ids() {
            if committed[state.index()]
                || product
                    .decided
                    .iter()
                    .any(|(terminal, _)| *terminal == state)
            {
                continue;
            }
            candidate.poll(&exec.ctx())?;
            let choice = policy_action(product, state, selected, exec)
                .map_err(witness_error)?
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let row = LongRunPolicyRow {
                state: wire_key(&product.states[state.index()])?.clone(),
                choice: LongRunPolicyChoice::Deterministic(action(
                    system,
                    &part.expanded,
                    state,
                    &choice,
                )?),
            };
            anchor(
                &part.expanded,
                state,
                &choice,
                &row,
                ResetLongRunScope::Quotient,
                source.scale,
                &mut anchors,
                exec,
            )?;
            ranking.push((
                row.state.clone(),
                ranks[state.index()].ok_or(ProbabilityDocumentError::Malformed)?,
            ));
            policy.push(row);
        }
    }
    sort(&mut values, |row| &row.state, candidate.cancel)?;
    sort(&mut predicate_states, |row| row, candidate.cancel)?;
    sort(&mut ranking, |row| &row.0, candidate.cancel)?;
    sort(&mut policy, |row| &row.state, candidate.cancel)?;
    sort(&mut components, |row| &row.bias[0].state, candidate.cancel)?;
    // One deterministic selection per scoped R means the state order also
    // establishes the action-byte tie order required by the wire.
    anchors.sort_by(|left, right| {
        left.scope
            .cmp(&right.scope)
            .then_with(|| left.state.cmp(&right.state))
    });
    Ok(ResetLongRunDocument {
        certificate: LongRunProbabilityDocument {
            identity: item,
            optimization: match bound {
                Bound::AtLeast(_) => LongRunOptimization::Minimum,
                Bound::AtMost(_) => LongRunOptimization::Maximum,
            },
            fairness: Vec::new(),
            predicate_states,
            values,
            components,
        },
        unit,
        scale: source.scale,
        projection: if source.full_resets {
            fsl_replay::ResetLongRunProjection::Reset
        } else {
            fsl_replay::ResetLongRunProjection::ObservedReset
        },
        ranking,
        policy,
        realization: if anchors.is_empty() {
            ResetLongRunRealization::Fixed
        } else {
            ResetLongRunRealization::Epsilon(anchors)
        },
    })
}

#[implements("FR-196-AC-25")]
fn action(
    system: &ModelSystem<'_>,
    expanded: &Expanded,
    state: ProbStateId,
    choice: &ProductAction,
) -> Result<fsl_replay::ProductAction, ProbabilityDocumentError> {
    match choice {
        ProductAction::Identity(_) => full_schedule(
            system,
            expanded
                .identities
                .get(&state)
                .ok_or(ProbabilityDocumentError::Malformed)?,
        )
        .map(fsl_replay::ProductAction::Identity),
        ProductAction::PostState(target) => Ok(fsl_replay::ProductAction::PostState(
            wire_key(target)?.clone(),
        )),
        _ => Err(ProbabilityDocumentError::Malformed),
    }
}

fn witness_error(error: crate::exact_probabilistic::WitnessError) -> ProbabilityDocumentError {
    match error {
        crate::exact_probabilistic::WitnessError::Stopped(stop) => {
            ProbabilityDocumentError::Stopped(stop.0)
        }
        _ => ProbabilityDocumentError::Malformed,
    }
}

fn arithmetic_error(error: crate::exact_probabilistic::Fail) -> ProbabilityDocumentError {
    match error {
        crate::exact_probabilistic::Fail::Stopped(stop) => ProbabilityDocumentError::Stopped(stop),
        crate::exact_probabilistic::Fail::Kernel(stop) => ProbabilityDocumentError::Kernel(stop),
    }
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-920-AC-8")]
fn anchor(
    expanded: &Expanded,
    state: ProbStateId,
    choice: &ProductAction,
    row: &LongRunPolicyRow,
    scope: ResetLongRunScope,
    scale: u64,
    anchors: &mut Vec<ResetLongRunAnchor>,
    exec: &ItemExec<'_>,
) -> Result<(), BuildError> {
    let ProductAction::PostState(target) = choice else {
        return Ok(());
    };
    let target = wire_key(target)?;
    let endpoint = expanded.endpoints.iter().find_map(|(id, endpoint)| {
        (endpoint.root == state
            && wire_key(&expanded.product.states[id.index()]).ok() == Some(target))
        .then_some(endpoint)
    });
    let Some(endpoint) = endpoint else {
        return Ok(());
    };
    let open = match endpoint.side {
        EndpointSide::Lower => !endpoint.interval.lower_closed,
        EndpointSide::Upper => !endpoint.interval.upper_closed,
        EndpointSide::Point => false,
    };
    if open {
        let LongRunPolicyChoice::Deterministic(choice) = &row.choice else {
            return Err(ProbabilityDocumentError::Malformed.into());
        };
        anchors.push(ResetLongRunAnchor {
            scope,
            state: row.state.clone(),
            choice: choice.clone(),
            anchor: {
                let interior = endpoint.interval.interior(exec)?;
                let scale = super::arithmetic::from_integer(exec, &Integer::from(scale))
                    .map_err(arithmetic_error)?;
                let value =
                    super::arithmetic::mul(exec, &interior, &scale).map_err(arithmetic_error)?;
                super::arithmetic::owned_copy(exec, &value).map_err(arithmetic_error)?
            },
        });
    }
    Ok(())
}
