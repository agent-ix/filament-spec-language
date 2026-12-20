// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original source continuation, independent of fairness and held truth.

use super::{unavailable, Budget, Error, SourceGraph};
use crate::ProbabilityProductKey;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(super) struct Continuations<'a> {
    /// Some positive-support path reaches a communicating support with
    /// elapsed and actual observations. The infinite path may have mass zero;
    /// chance exits do not make its starting state a physical time-lock.
    pub(super) can_reach_divergent_observations: BTreeSet<&'a ProbabilityProductKey>,
    /// Raw accounting components excluded from physical staying semantics.
    /// This set is NEVER a physical-lock or payoff-zero certificate.
    #[cfg(test)]
    pub(super) no_observing_stay: Vec<BTreeSet<&'a ProbabilityProductKey>>,
}

/// Positive-support reverse closure under the caller's independently derived
/// edge relation. No value, policy or complement is used to classify a lock.
#[implements("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn predecessors_where(
    graph: &SourceGraph,
    targets: BTreeSet<ProbabilityProductKey>,
    keep: impl Fn(&ProbabilityProductKey, &ProbabilityProductKey) -> bool,
    budget: &mut Budget<'_, '_>,
) -> Result<BTreeSet<ProbabilityProductKey>, Error> {
    let mut borrowed = BTreeSet::new();
    for target in &targets {
        budget.work(1)?;
        let (key, _) = graph.nodes.get_key_value(target).ok_or_else(unavailable)?;
        budget.retain(128)?;
        borrowed.insert(key);
    }
    drop(targets);
    let reached = predecessors_borrowed_where(graph, borrowed, keep, budget)?;
    let mut owned = BTreeSet::new();
    for key in reached {
        // The legacy tree reservation remains unqualified; admit the actual
        // input key octets separately at their original copy position.
        budget.retain(128)?;
        owned.insert(budget.key_copy(key)?);
    }
    Ok(owned)
}

/// The same positive-support traversal over borrowed original keys. Callers
/// needing only membership do not copy complete historical key octets.
#[implements("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn predecessors_borrowed_where<'a>(
    graph: &'a SourceGraph,
    targets: BTreeSet<&'a ProbabilityProductKey>,
    keep: impl Fn(&ProbabilityProductKey, &ProbabilityProductKey) -> bool,
    budget: &mut Budget<'_, '_>,
) -> Result<BTreeSet<&'a ProbabilityProductKey>, Error> {
    let mut reverse = BTreeMap::<&ProbabilityProductKey, Vec<&ProbabilityProductKey>>::new();
    let zero = budget.meter.integer(0)?;
    for (source, node) in &graph.nodes {
        for action in &node.actions {
            for (target, probability) in &action.successors {
                budget.work(1)?;
                if budget.meter.gt(probability, &zero)? && keep(source, target) {
                    if !reverse.contains_key(target) {
                        budget.retain(128)?;
                    }
                    budget.retain(std::mem::size_of::<&ProbabilityProductKey>())?;
                    reverse.entry(target).or_default().push(source);
                }
            }
        }
    }
    let mut reached = targets;
    budget.retain(
        reached
            .len()
            .saturating_mul(std::mem::size_of::<&ProbabilityProductKey>()),
    )?;
    let mut pending = reached.iter().copied().collect::<VecDeque<_>>();
    while let Some(target) = pending.pop_front() {
        budget.work(1)?;
        if let Some(sources) = reverse.get(target) {
            for source in sources {
                budget.work(1)?;
                if !reached.contains(source) {
                    budget.retain(
                        128_usize.saturating_add(std::mem::size_of::<&ProbabilityProductKey>()),
                    )?;
                    reached.insert(*source);
                    pending.push_back(*source);
                }
            }
        }
    }
    Ok(reached)
}

/// Consume only the complete independently reconstructed source graph. No
/// value, P bit, authored fairness constraint or transported policy is read.
/// Missing physical progress is reported separately from proven source locks.
#[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
pub(super) fn classify<'a>(
    graph: &'a SourceGraph,
    budget: &mut Budget<'_, '_>,
) -> Result<Continuations<'a>, Error> {
    let keys = graph.nodes.keys().collect::<Vec<_>>();
    budget.retain(
        keys.len()
            .saturating_mul(256)
            .saturating_add(graph.edges.saturating_mul(32)),
    )?;
    let positions = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (*key, index))
        .collect::<BTreeMap<_, _>>();
    let mut actions = Vec::with_capacity(keys.len());
    let mut reverse = vec![Vec::new(); keys.len()];
    for (source, key) in keys.iter().enumerate() {
        budget.work(1)?;
        let node = graph.nodes.get(*key).ok_or_else(unavailable)?;
        let mut row = Vec::new();
        for action in &node.actions {
            let mut successors = Vec::new();
            for (target, probability) in &action.successors {
                budget.work(1)?;
                if budget.meter.le(probability, &budget.meter.integer(0)?)? {
                    continue;
                }
                let target = *positions.get(target).ok_or_else(unavailable)?;
                successors.push(target);
                reverse[target].push(source);
            }
            if successors.is_empty() {
                return Err(unavailable());
            }
            row.push(successors);
        }
        actions.push(row);
    }
    #[cfg(test)]
    let no_observing_stay = {
        let components =
            crate::probability_certificate::document::long_run::reconstructed_end_components(
                &actions,
                &mut || {
                    crate::probability_certificate::document::timed::charge_work(
                        budget.meter,
                        budget.cancel,
                        1,
                    )
                },
            )?;
        // Numerical closed-stay availability uses MECs. Its complement never
        // defines physical lockhood.
        let mut no_observing_stay = Vec::<BTreeSet<&ProbabilityProductKey>>::new();
        for component in components {
            let mut elapsed = false;
            let mut observed = false;
            for state in &component {
                for (index, successors) in actions[*state].iter().enumerate() {
                    budget.work(
                        successors
                            .len()
                            .saturating_mul(component.len())
                            .saturating_add(1),
                    )?;
                    if successors.iter().all(|target| component.contains(target)) {
                        let source = &graph.nodes[keys[*state]].actions[index];
                        elapsed |= budget
                            .meter
                            .gt(&source.elapsed, &budget.meter.integer(0)?)?;
                        observed |= source.observed;
                    }
                }
            }
            if !elapsed || !observed {
                budget.retain(component.len().saturating_mul(128))?;
                no_observing_stay.push(component.into_iter().map(|state| keys[state]).collect());
            }
        }
        no_observing_stay
    };
    // Physical existence instead uses WHOLE positive-support SCCs, allowing
    // a chance action's other outcomes to leave the component. An infinite
    // return path with mass zero is still an original source continuation.
    let adjacency = actions
        .iter()
        .map(|row| row.iter().flatten().copied().collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let (which, supports, _) =
        crate::probability_certificate::bottom_components(&adjacency, &reverse, &mut |_| {
            crate::probability_certificate::document::timed::charge_work(
                budget.meter,
                budget.cancel,
                1,
            )
        })?;
    let mut reached = BTreeSet::new();
    for (index, support) in supports.into_iter().enumerate() {
        let mut elapsed = false;
        let mut observed = false;
        for state in &support {
            for (action, successors) in actions[*state].iter().enumerate() {
                budget.work(successors.len().saturating_add(1))?;
                if successors.iter().any(|target| which[*target] == index) {
                    let source = &graph.nodes[keys[*state]].actions[action];
                    elapsed |= budget
                        .meter
                        .gt(&source.elapsed, &budget.meter.integer(0)?)?;
                    observed |= source.observed;
                }
            }
        }
        if elapsed && observed {
            reached.extend(support);
        }
    }
    let mut pending = reached.iter().copied().collect::<VecDeque<_>>();
    while let Some(state) = pending.pop_front() {
        budget.work(1)?;
        for source in &reverse[state] {
            budget.work(1)?;
            if reached.insert(*source) {
                pending.push_back(*source);
            }
        }
    }
    budget.retain(reached.len().saturating_mul(128))?;
    Ok(Continuations {
        can_reach_divergent_observations: reached.into_iter().map(|state| keys[state]).collect(),
        #[cfg(test)]
        no_observing_stay,
    })
}
