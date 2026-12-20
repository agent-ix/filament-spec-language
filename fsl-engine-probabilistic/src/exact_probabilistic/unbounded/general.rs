// SPDX-License-Identifier: AGPL-3.0-or-later
//! Elapsed optimization inside independently accepting source components.

use super::*;

/// Optimize the accepting subcomponents of each maximal source MEC, then
/// route through the existing disjoint maximal-MEC quotient. The caller has
/// independently established each supplied component's original fairness,
/// actual-observation and elapsed cover. No source lock is inferred here.
#[implements("FR-924-AC-10", "FR-204-AC-44", "FR-204-AC-45")]
pub fn decide_general_delay_long_run_mdp(
    product: &ProbProduct,
    predicate: &[bool],
    accepting: &[Vec<usize>],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<LongRunResult, UnboundedError> {
    if predicate.len() != product.states.len() || product.kind != ProductKind::Mdp {
        return Err(UnboundedError::InvalidState);
    }
    let graph = Graph::with_absorbing_decisions(product, item)?;
    let parents = maximal_end_components_from(&graph, (0..product.states.len()).collect(), item)?;
    let mut seen = vec![false; product.states.len()];
    // This entry accepts independently maximal accepting components. Their
    // disjointness also keeps one unambiguous local core action per row.
    for child in accepting {
        if child.is_empty() {
            return Err(UnboundedError::InvalidState);
        }
        for state in child {
            charge_refinement_work(item)?;
            let entry = seen.get_mut(*state).ok_or(UnboundedError::InvalidState)?;
            if *entry {
                return Err(UnboundedError::InvalidState);
            }
            *entry = true;
        }
        let rebuilt = maximal_end_components_from(&graph, child.iter().copied().collect(), item)?;
        if rebuilt.len() != 1
            || rebuilt[0].len() != child.len()
            || !child.iter().all(|state| rebuilt[0].contains(state))
        {
            return Err(UnboundedError::InvalidState);
        }
    }
    let mut target = seen.clone();
    for (state, _) in &product.decided {
        charge_refinement_work(item)?;
        *target
            .get_mut(state.index())
            .ok_or(UnboundedError::InvalidState)? = true;
    }
    let winning = graph.almost_sure_reach(&target, item)?;
    // No value is assigned to a source with no admissible covered
    // continuation. In particular it is neither a physical lock nor a
    // vacuous activation. A caller must resolve that original domain before
    // requesting a full value vector from this numerical entry.
    if winning.iter().any(|state| !*state) {
        return Err(UnboundedError::InvalidState);
    }
    let mut components = Vec::new();
    let mut gain_bias = Vec::new();
    let mut core_policy = vec![None; product.states.len()];
    let mut parent_policy = vec![None; product.states.len()];
    let mut parent_values = Vec::new();
    let mut exits_only = Vec::new();
    let mut admitted_children = 0_usize;
    for parent in parents {
        let members = parent
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>();
        let mut best: Option<(Q, Vec<usize>, Vec<Option<usize>>)> = None;
        for child in accepting {
            charge_refinement_work(item)?;
            if !child.iter().all(|state| members.contains(state)) {
                continue;
            }
            admitted_children = admitted_children
                .checked_add(1)
                .ok_or(UnboundedError::InvalidState)?;
            let (rho, selected, bias, _) = optimize_mec_fraction(
                &graph,
                child,
                predicate,
                FractionObjective {
                    weight: FractionWeight::Elapsed,
                    objective,
                },
                limits,
                item,
            )?;
            for state in child {
                charge_refinement_work(item)?;
                core_policy[*state] = selected[*state];
            }
            components.push(ComponentValue {
                states: child.iter().copied().map(ProbStateId).collect(),
                rho: rho.clone(),
            });
            gain_bias.push(GainBias {
                gain: rho.clone(),
                bias: child
                    .iter()
                    .copied()
                    .enumerate()
                    .map(|(local, state)| (ProbStateId(state), bias[local].clone()))
                    .collect(),
            });
            let better = match best.as_ref() {
                None => true,
                Some((current, _, _)) => match objective {
                    UnboundedObjective::Min => item.lt(&rho, current)?,
                    UnboundedObjective::Max => item.gt(&rho, current)?,
                },
            };
            if better {
                best = Some((rho, child.clone(), selected));
            }
        }
        let Some((rho, target, selected)) = best else {
            exits_only.push(parent);
            continue;
        };
        for state in &target {
            parent_policy[*state] = selected[*state];
        }
        // Reaching a chosen accepting child is a finite prefix. Its elapsed
        // residence disappears pathwise, without a finite expected-duration
        // premise. Only original internal choices are used for this route.
        route_within_component(&graph, &parent, &target, &mut parent_policy, item)?;
        parent_values.push(ComponentValue {
            states: parent.into_iter().map(ProbStateId).collect(),
            rho,
        });
    }
    if admitted_children != accepting.len() {
        return Err(UnboundedError::InvalidState);
    }
    let (values, policy) = solve_long_run_quotient(
        &graph,
        &parent_values,
        &exits_only,
        &parent_policy,
        objective,
        PolicyBudget::new(limits),
        item,
    )?;
    Ok(LongRunResult {
        components,
        values: values.into_iter().map(ExtRational::Finite).collect(),
        policy: Some(policy),
        component_policy: Some(core_policy),
        gain_bias,
        zero_weight: Vec::new(),
    })
}
