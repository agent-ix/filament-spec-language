// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;

#[implements("FR-199-AC-6")]
pub(super) fn route_positive_attainer(
    graph: &Graph<'_>,
    component: &[usize],
    proof: &[Option<usize>],
    selected: &mut [Option<usize>],
    weight: FractionWeight<'_>,
    item: &ItemExec<'_>,
) -> Result<(), UnboundedError> {
    let classes = policy_bottom_components(graph, component, proof, item)?;
    for class in classes {
        let mut positive = false;
        for state in &class {
            let action = proof[*state].ok_or(UnboundedError::MissingAction)?;
            for edge in &graph.choices[*state][action].edges {
                charge_refinement_work(item)?;
                positive |= !weight.at(edge, item)?.is_zero();
            }
        }
        if positive {
            // The proof policy need only attain in one positive class. The
            // actual scheduler must reach an attaining class from every state.
            return route_within_component(graph, component, &class, selected, item);
        }
    }
    Err(UnboundedError::InvalidState)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-199-AC-6")]
pub(super) fn zero_weight_graph<'a>(
    graph: &Graph<'a>,
    component: &[usize],
    internal: &[Vec<usize>],
    weight: FractionWeight<'_>,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<Graph<'a>, UnboundedError> {
    let inline = graph
        .product
        .states
        .len()
        .checked_mul(std::mem::size_of::<Vec<Choice<'_>>>())
        .and_then(|bytes| u64::try_from(bytes).ok());
    if inline.is_none_or(|bytes| bytes > limits.document.storage_bytes) {
        return Err(UnboundedError::MaxWorkingBytes);
    }
    let mut choices = vec![Vec::new(); graph.product.states.len()];
    let mut retained = inline.unwrap_or(0);
    for (local, state) in component.iter().copied().enumerate() {
        for action in &internal[local] {
            charge_refinement_work(item)?;
            let choice = &graph.choices[state][*action];
            let mut all_zero = true;
            for edge in &choice.edges {
                charge_refinement_work(item)?;
                all_zero &= weight.at(edge, item)?.is_zero();
            }
            if all_zero {
                let bytes = std::mem::size_of::<Choice<'_>>().saturating_add(
                    choice
                        .edges
                        .len()
                        .saturating_mul(std::mem::size_of::<&ProbEdge>()),
                );
                retained = retained
                    .checked_add(u64::try_from(bytes).unwrap_or(u64::MAX))
                    .ok_or(UnboundedError::MaxWorkingBytes)?;
                if retained > limits.document.storage_bytes {
                    return Err(UnboundedError::MaxWorkingBytes);
                }
                choices[state].push(choice.clone());
            }
        }
    }
    Ok(Graph {
        product: graph.product,
        choices,
    })
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-199-AC-6")]
pub(super) fn zero_pair(
    graph: &Graph<'_>,
    component: &[usize],
    predicate: &[bool],
    weight: FractionWeight<'_>,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<Option<ZeroWeightResult>, UnboundedError> {
    let evidence_bytes = component
        .len()
        .checked_mul(
            std::mem::size_of::<(ProbStateId, Q)>()
                .saturating_add(std::mem::size_of::<(ProbStateId, usize)>())
                .saturating_add(std::mem::size_of::<Vec<usize>>())
                .saturating_add(std::mem::size_of::<usize>()),
        )
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or(UnboundedError::MaxWorkingBytes)?;
    if evidence_bytes > limits.document.storage_bytes {
        return Err(UnboundedError::MaxWorkingBytes);
    }
    let members = component
        .iter()
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    let mut internal = Vec::with_capacity(component.len());
    let mut retained = evidence_bytes;
    for state in component {
        charge_refinement_work(item)?;
        let mut staying = Vec::new();
        for (index, action) in graph.choices[*state].iter().enumerate() {
            let mut closed = true;
            for edge in &action.edges {
                charge_refinement_work(item)?;
                closed &= members.contains(&edge.to.index());
            }
            if closed {
                retained = retained
                    .checked_add(std::mem::size_of::<usize>() as u64)
                    .ok_or(UnboundedError::MaxWorkingBytes)?;
                if retained > limits.document.storage_bytes {
                    return Err(UnboundedError::MaxWorkingBytes);
                }
                staying.push(index);
            }
        }
        internal.push(staying);
    }
    let mut positive = false;
    for (local, state) in component.iter().enumerate() {
        for action in &internal[local] {
            for edge in &graph.choices[*state][*action].edges {
                charge_refinement_work(item)?;
                positive |= !weight.at(edge, item)?.is_zero();
            }
        }
    }
    if !positive {
        return Ok(None);
    }
    let zero = zero_weight_graph(graph, component, &internal, weight, limits, item)?;
    let parts = maximal_end_components_from(&zero, members, item)?;
    let mut bias_union = Vec::new();
    let mut extremum: Option<Q> = None;
    let mut witness = Vec::new();
    for part in parts {
        let (rho, policy, bias, _) = optimize_mec_fraction(
            &zero,
            &part,
            predicate,
            FractionObjective {
                weight: FractionWeight::Positions,
                objective,
            },
            limits,
            item,
        )?;
        let better = match extremum.as_ref() {
            None => true,
            Some(current) => match objective {
                UnboundedObjective::Min => item.lt(&rho, current)?,
                UnboundedObjective::Max => item.gt(&rho, current)?,
            },
        };
        if better {
            witness.clear();
            for state in &part {
                let selected = policy[*state].ok_or(UnboundedError::MissingAction)?;
                let edge = zero.choices[*state][selected]
                    .edges
                    .first()
                    .ok_or(UnboundedError::MissingAction)?;
                let mut original = None;
                for (index, choice) in graph.choices[*state].iter().enumerate() {
                    charge_refinement_work(item)?;
                    if choice
                        .edges
                        .first()
                        .is_some_and(|first| same_action(&first.choice, &edge.choice))
                    {
                        original = Some(index);
                        break;
                    }
                }
                witness.push((
                    ProbStateId(*state),
                    original.ok_or(UnboundedError::MissingAction)?,
                ));
            }
            extremum = Some(rho);
        }
        bias_union.extend(
            part.into_iter()
                .zip(bias)
                .map(|(state, value)| (ProbStateId(state), value)),
        );
    }
    Ok(extremum.map(|gain| ZeroWeightResult {
        component: component.iter().copied().map(ProbStateId).collect(),
        gain_bias: GainBias {
            gain,
            bias: bias_union,
        },
        policy: witness,
    }))
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-199-AC-6")]
pub(super) fn enumerate_fraction_policies(
    graph: &Graph<'_>,
    component: &[usize],
    predicate: &[bool],
    fraction: FractionObjective<'_>,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
    internal: &[Vec<usize>],
    unweighted_component: bool,
) -> Result<(Vec<FractionPolicy>, u64), UnboundedError> {
    let FractionObjective { weight, objective } = fraction;
    let limit = limits.max_policy_iterations;
    let max_rational_bits = limits.max_rational_bits;
    let zero = item.zero()?;
    let one = item.one()?;
    let mut indices = vec![0_usize; component.len()];
    let mut candidates = Vec::new();
    let mut candidate_bytes = 0_u64;
    let mut examined = 0_u64;
    'policies: loop {
        charge_refinement_work(item)?;
        examined = examined.saturating_add(1);
        if examined > limit {
            return Err(UnboundedError::MaxPolicyIterations);
        }
        let policy_bytes = graph
            .product
            .states
            .len()
            .checked_mul(std::mem::size_of::<Option<usize>>())
            .and_then(|bytes| u64::try_from(bytes).ok());
        if policy_bytes
            .and_then(|bytes| bytes.checked_add(candidate_bytes))
            .is_none_or(|bytes| bytes > limits.document.storage_bytes)
        {
            return Err(UnboundedError::MaxWorkingBytes);
        }
        let mut policy = vec![None; graph.product.states.len()];
        for (local, state) in component.iter().copied().enumerate() {
            policy[state] = Some(internal[local][indices[local]]);
        }
        // FR-199 assigns one extremal rho to a communicating MEC. A policy
        // with one bottom class and transient states realizes that scalar
        // from every starting state: the MEC's internal choices can route
        // each state almost surely to the selected recurrent sub-MEC. A
        // policy with multiple bottom classes instead has state-dependent
        // values, so it is not itself a candidate scalar; the enumeration
        // also considers the policies that route all states to either
        // extremal class.
        let bottom_components = policy_bottom_components(graph, component, &policy, item)?;
        if bottom_components.len() == 1 {
            let recurrent = &bottom_components[0];
            let stationary = stationary_distribution_with_policy(
                graph,
                recurrent,
                &policy,
                Dense::new(limits),
                item,
            )?;
            if stationary
                .iter()
                .any(|value| value.max_part_bits() > max_rational_bits)
            {
                return Err(UnboundedError::MaxRationalBits);
            }
            let mut numerator = zero.clone();
            let mut denominator = zero.clone();
            let mut rewards = vec![zero.clone(); component.len()];
            let mut weights = vec![zero.clone(); component.len()];
            for (component_local, state) in component.iter().copied().enumerate() {
                charge_refinement_work(item)?;
                let action = policy[state].ok_or(UnboundedError::MissingAction)?;
                let choice = graph.choices[state]
                    .get(action)
                    .ok_or(UnboundedError::MissingAction)?;
                let mut step_weight = zero.clone();
                for edge in &choice.edges {
                    let edge_weight = if unweighted_component {
                        one.clone()
                    } else {
                        weight.at(edge, item)?
                    };
                    let share = item.mul(&edge.probability, &edge_weight)?;
                    step_weight = item.add(&step_weight, &share)?;
                }
                let step_reward = if predicate[state] {
                    step_weight.clone()
                } else {
                    zero.clone()
                };
                if let Some(local) = recurrent.iter().position(|candidate| *candidate == state) {
                    let earned = item.mul(&stationary[local], &step_reward)?;
                    numerator = item.add(&numerator, &earned)?;
                    let spent = item.mul(&stationary[local], &step_weight)?;
                    denominator = item.add(&denominator, &spent)?;
                }
                rewards[component_local] = step_reward;
                weights[component_local] = step_weight;
            }
            if denominator.is_zero() {
                if matches!(weight, FractionWeight::Elapsed)
                    || (matches!(weight, FractionWeight::Reward(_)) && !unweighted_component)
                {
                    if next_fraction_policy(&mut indices, internal) {
                        continue 'policies;
                    }
                    break 'policies;
                }
                // If a recurrent policy has no positive reward weight, use
                // its unweighted stationary occupancy. Keep the same
                // numerator/denominator representation so policy
                // improvement and its bias certificate use one objective.
                numerator = zero.clone();
                denominator = zero.clone();
                for (component_local, state) in component.iter().copied().enumerate() {
                    weights[component_local] = one.clone();
                    rewards[component_local] = if predicate[state] {
                        one.clone()
                    } else {
                        zero.clone()
                    };
                    if let Some(local) = recurrent.iter().position(|candidate| *candidate == state)
                    {
                        let earned = item.mul(&stationary[local], &rewards[component_local])?;
                        numerator = item.add(&numerator, &earned)?;
                        denominator = item.add(&denominator, &stationary[local])?;
                    }
                }
            }
            let rho = item
                .div(&numerator, &denominator)?
                .ok_or(UnboundedError::ZeroWeightComponent)?;
            if numerator.max_part_bits() > max_rational_bits
                || denominator.max_part_bits() > max_rational_bits
                || rho.max_part_bits() > max_rational_bits
            {
                return Err(UnboundedError::MaxRationalBits);
            }
            let candidate = FractionPolicy {
                rho,
                numerator,
                denominator,
                choices: policy,
                recurrent: recurrent.clone(),
                rewards,
                weights,
            };
            let retained =
                fraction_policy_bytes(&candidate).ok_or(UnboundedError::MaxWorkingBytes)?;
            if retained
                .checked_add(candidate_bytes)
                .is_none_or(|bytes| bytes > limits.document.storage_bytes)
            {
                return Err(UnboundedError::MaxWorkingBytes);
            }
            if matches!(weight, FractionWeight::Elapsed) {
                // Ratios are already exact. Keep only the extremal scalar;
                // the sharp bias/policy is reconstructed separately below
                // and is allowed to have several recurrent classes.
                let replace = match candidates.first() {
                    None => true,
                    Some(best) => {
                        let best: &FractionPolicy = best;
                        match objective {
                            UnboundedObjective::Min => item.lt(&candidate.rho, &best.rho)?,
                            UnboundedObjective::Max => item.gt(&candidate.rho, &best.rho)?,
                        }
                    }
                };
                let endpoint = match objective {
                    UnboundedObjective::Min => candidate.rho.is_zero(),
                    UnboundedObjective::Max => is_one(&candidate.rho),
                };
                if replace {
                    candidates.clear();
                    candidate_bytes = retained;
                    candidates.push(candidate);
                }
                // An elapsed Boolean fraction lies in [0, 1]. This
                // positive-denominator policy attains the absolute bound,
                // so later policies cannot improve its exact scalar.
                if endpoint {
                    break 'policies;
                }
            } else {
                candidate_bytes += retained;
                candidates.push(candidate);
            }
        }
        if !next_fraction_policy(&mut indices, internal) {
            break;
        }
    }
    Ok((candidates, examined))
}
