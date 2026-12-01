// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete source-keyed evidence and scoped endpoint realization.

use super::*;
use crate::exact_probabilistic::{action_steps, policy_action, ProbProduct, ProbStateId};
use ix_trace_rs::implements;
use std::collections::VecDeque;

#[allow(clippy::too_many_arguments)]
#[implements("FR-920-AC-6", "FR-920-AC-7", "FR-920-AC-8")]
#[implements("FR-920-AC-10")]
pub(super) fn document(
    item: fsl_package::ObligationIdentity,
    bound: &Bound,
    source: &Source,
    parts: &[Part],
    system: &ModelSystem<'_>,
    unit: filament_exact::NodeKey,
    candidate: &mut CandidateBudget<'_>,
) -> Result<ResetLongRunDocument, ProbabilityDocumentError> {
    let mut values = Vec::new();
    let mut predicate_states = Vec::new();
    let mut components = Vec::new();
    let mut ranking = Vec::new();
    let mut policy = Vec::new();
    let mut anchors = Vec::new();
    for part in parts {
        let product = &part.expanded.product;
        if product.states.len() != part.solution.values.len() {
            return Err(ProbabilityDocumentError::Malformed);
        }
        for state in product.ids() {
            tick(candidate)?;
            let ExtRational::Finite(value) = &part.solution.values[state.index()] else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            let row = ExactProbabilityValue {
                state: wire_key(&product.states[state.index()])?.clone(),
                value: value.clone(),
            };
            candidate.retain_row(&row)?;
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
                        value: value.clone(),
                    })
                })
                .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
            sort(
                &mut bias,
                |row| &row.state,
                &mut candidate.meter,
                candidate.cancel,
            )?;
            let first = bias
                .first()
                .ok_or(ProbabilityDocumentError::Malformed)?
                .clone();
            for row in &mut bias {
                row.value = row.value.sub(&first.value);
                candidate.retain_row(row)?;
            }
            let scope = ResetLongRunScope::Component(first.state);
            let commits = component.states.iter().all(|state| {
                matches!(&part.solution.values[state.index()], ExtRational::Finite(value) if *value == component.rho)
            });
            let mut component_policy = Vec::new();
            for state in &component.states {
                tick(candidate)?;
                committed[state.index()] = commits;
                let choice = policy_action(product, *state, selected)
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
                )?;
                component_policy.push(row);
            }
            sort(
                &mut component_policy,
                |row| &row.state,
                &mut candidate.meter,
                candidate.cancel,
            )?;
            components.push(LongRunProbabilityComponent {
                value: component.rho.clone(),
                gain: component.rho.clone(),
                bias,
                policy: Some(component_policy),
            });
        }
        let selected = part
            .solution
            .policy
            .as_ref()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let ranks = ranks(product, selected, &committed, candidate)?;
        for state in product.ids() {
            if committed[state.index()]
                || product
                    .decided
                    .iter()
                    .any(|(terminal, _)| *terminal == state)
            {
                continue;
            }
            tick(candidate)?;
            let choice = policy_action(product, state, selected)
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
            )?;
            ranking.push((
                row.state.clone(),
                ranks[state.index()].ok_or(ProbabilityDocumentError::Malformed)?,
            ));
            policy.push(row);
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
) -> Result<(), ProbabilityDocumentError> {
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
            return Err(ProbabilityDocumentError::Malformed);
        };
        anchors.push(ResetLongRunAnchor {
            scope,
            state: row.state.clone(),
            choice: choice.clone(),
            anchor: endpoint
                .interval
                .interior()
                .mul(&Rational::from_integer(Integer::from(scale))),
        });
    }
    Ok(())
}

/// Shortest positive-support paths under the selected continuation. A lower
/// rank successor at each remaining state proves almost-sure arrival in a
/// finite graph, without requiring every random successor to decrease.
#[implements("FR-921-AC-27")]
fn ranks(
    product: &ProbProduct,
    policy: &[Option<usize>],
    committed: &[bool],
    candidate: &mut CandidateBudget<'_>,
) -> Result<Vec<Option<u64>>, ProbabilityDocumentError> {
    let count = product.states.len();
    let mut reverse = vec![Vec::new(); count];
    let mut rank: Vec<Option<u64>> = vec![None; count];
    let mut queue = VecDeque::new();
    for state in product.ids() {
        tick(candidate)?;
        if committed[state.index()]
            || product
                .decided
                .iter()
                .any(|(terminal, _)| *terminal == state)
        {
            rank[state.index()] = Some(0);
            queue.push_back(state.index());
            continue;
        }
        let choice =
            policy_action(product, state, policy).ok_or(ProbabilityDocumentError::Malformed)?;
        for step in
            action_steps(product, state, &choice).ok_or(ProbabilityDocumentError::Malformed)?
        {
            tick(candidate)?;
            if step.probability > zero() {
                reverse[step.to.index()].push(state.index());
            }
        }
    }
    while let Some(next) = queue.pop_front() {
        tick(candidate)?;
        let following = rank[next]
            .ok_or(ProbabilityDocumentError::Malformed)?
            .checked_add(1)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        for previous in &reverse[next] {
            if rank[*previous].is_none() {
                rank[*previous] = Some(following);
                queue.push_back(*previous);
            }
        }
    }
    if rank.iter().any(Option::is_none) {
        return Err(ProbabilityDocumentError::Malformed);
    }
    Ok(rank)
}

fn tick(candidate: &mut CandidateBudget<'_>) -> Result<(), ProbabilityDocumentError> {
    let mut admission = candidate.admission();
    filament_exact::IntegerDecimalBudget::work(&mut admission, 1)
        .map_err(|_| admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied))
}
