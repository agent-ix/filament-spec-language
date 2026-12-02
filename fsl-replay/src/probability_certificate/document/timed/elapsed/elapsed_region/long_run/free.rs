// SPDX-License-Identifier: AGPL-3.0-or-later
//! Free accounting prefixes of complete original causal waiting plans.

use super::*;
use ix_trace_rs::implements;

fn ready(node: &SourceNode) -> Option<&ProbabilityProductKey> {
    match &node.control {
        GeneralLongRunControl::Free { ready, .. } => Some(ready),
        _ => None,
    }
}

fn same_context(left: &SourceNode, right: &SourceNode) -> bool {
    ready(left).is_some()
        && ready(left) == ready(right)
        && left.binding == right.binding
        && left.activation == right.activation
        && left.control.held() == right.control.held()
}

/// A finish is authenticated by the original all-proposal law, or by the
/// existing qualified idle observation. It is never inferred from deadness.
#[implements("FR-196-AC-29", "FR-196-AC-30", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn finish(
    graph: &SourceGraph,
    source: &SourceNode,
    action: &SourceAction,
    target: &ProbabilityProductKey,
    timed: &TimedSystem<'_, '_>,
) -> Result<bool, Error> {
    let target_node = graph.nodes.get(target).ok_or_else(unavailable)?;
    let original = ready(source).ok_or_else(unavailable)?;
    match &target_node.control {
        GeneralLongRunControl::Free { .. }
            if same_context(source, target_node) && !action.observed && action.taken.is_none() =>
        {
            Ok(false)
        }
        GeneralLongRunControl::Fire { ready, given, .. }
            if source.tail == DigitalTail::Running
                && target_node.tail == DigitalTail::Running
                && ready == original
                && given.is_empty()
                && !action.observed
                && action.taken.is_none()
                && matches!(&action.choice, ProductAction::PostState(key) if key == target)
                && source.binding == target_node.binding
                && source.activation == target_node.activation
                && source.control.held() == target_node.control.held()
                && source.frame.region == target_node.frame.region
                && source.frame.corner == target_node.frame.corner
                && source.frame.live_slots == target_node.frame.live_slots
                && source.frame.commit == target_node.frame.commit
                && graph.law_cells.contains_key(target)
                && graph
                    .ready_plans
                    .get(original)
                    .is_some_and(|plans| plans.contains(target)) =>
        {
            Ok(true)
        }
        GeneralLongRunControl::Ready { .. }
            if source.tail == DigitalTail::IdleDelayed
                && target_node.tail == DigitalTail::IdleReady
                && action.choice == ProductAction::IdleObserve
                && action.observed
                && action.taken.is_none()
                && source.frame.commit == Some(0)
                && source.frame.region.places().last() == Some(&ClockPlace::Saturated)
                && target_node.frame.commit.is_none()
                && source.binding == target_node.binding =>
        {
            if !timed
                .is_quiescent(&source.frame.state)
                .map_err(reset_long_run::timed_stop)?
            {
                return Err(unavailable());
            }
            Ok(true)
        }
        _ => Err(unavailable()),
    }
}

/// Retain exactly the Free prefixes that can complete a lawful original plan.
/// All actual/committed stages, causal laws and original race inventories stay
/// intact. An unestablished original start remains unavailable, never payoff zero.
#[implements("FR-196-AC-29", "FR-196-AC-30", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn qualify(
    graph: &mut SourceGraph,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<(), Error> {
    let one = Rational::from_integer(Integer::from(1_u64));
    let zero = Rational::from_integer(Integer::from(0_u64));
    let mut targets = BTreeSet::new();
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        let Some(original) = ready(node) else {
            continue;
        };
        let original_node = graph.nodes.get(original).ok_or_else(unavailable)?;
        if !matches!(original_node.control, GeneralLongRunControl::Ready { .. })
            || original_node.binding != node.binding
            || original_node.activation != node.activation
            || original_node.control.held() != node.control.held()
        {
            return Err(unavailable());
        }
        let mut complete = graph.proven_physical_lock(node, timed, scale, budget)?;
        for action in &node.actions {
            budget.work(1)?;
            // Free primitives are deterministic accounting or finish choices.
            // Refuse an unexpected stochastic row rather than pruning support.
            let [(target, probability)] = action.successors.as_slice() else {
                return Err(unavailable());
            };
            if probability != &one {
                return Err(unavailable());
            }
            complete |= finish(graph, node, action, target, timed)?;
        }
        if complete {
            budget.retain(key.as_bytes().len().saturating_add(128))?;
            targets.insert(key.clone());
        }
    }
    let lawful = continuation::predecessors_where(
        graph,
        targets,
        |source, target| {
            graph
                .nodes
                .get(source)
                .zip(graph.nodes.get(target))
                .is_some_and(|(source, target)| same_context(source, target))
        },
        budget,
    )?;
    let mut excluded = BTreeSet::new();
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        if ready(node).is_some() && !lawful.contains(key) {
            budget.retain(key.as_bytes().len().saturating_add(128))?;
            excluded.insert(key.clone());
        }
    }
    // No actual or committed stage may lose its original start/positive draw.
    // Lack of an established finish does not manufacture a terminal Ready.
    for node in graph.nodes.values() {
        if ready(node).is_some() {
            continue;
        }
        for action in &node.actions {
            for (target, probability) in &action.successors {
                budget.work(1)?;
                if probability > &zero && excluded.contains(target) {
                    return Err(unavailable());
                }
            }
        }
    }
    for node in graph.nodes.values_mut() {
        budget.work(node.actions.len())?;
        if ready(node).is_some() {
            node.actions.retain(|action| {
                !action
                    .successors
                    .iter()
                    .any(|(target, _)| excluded.contains(target))
            });
        }
    }
    graph.nodes.retain(|key, _| !excluded.contains(key));
    let mut reached = BTreeSet::new();
    let mut pending = VecDeque::new();
    for (_, key, _) in &graph.roots {
        budget.retain(key.as_bytes().len().saturating_add(128))?;
        pending.push_back(key.clone());
    }
    while let Some(key) = pending.pop_front() {
        budget.work(1)?;
        if reached.contains(&key) {
            continue;
        }
        let node = graph.nodes.get(&key).ok_or_else(unavailable)?;
        budget.retain(key.as_bytes().len().saturating_add(128))?;
        reached.insert(key);
        for action in &node.actions {
            for (target, probability) in &action.successors {
                budget.work(1)?;
                if probability > &zero && !reached.contains(target) {
                    budget.retain(target.as_bytes().len().saturating_add(128))?;
                    pending.push_back(target.clone());
                }
            }
        }
    }
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        if ready(node).is_none() && !reached.contains(key) {
            return Err(unavailable());
        }
    }
    graph.nodes.retain(|key, _| reached.contains(key));
    graph.law_cells.retain(|key, _| reached.contains(key));
    graph.ready_plans.retain(|key, _| reached.contains(key));
    let mut edges = 0_usize;
    for node in graph.nodes.values() {
        for action in &node.actions {
            budget.work(action.successors.len())?;
            edges = edges
                .checked_add(action.successors.len())
                .ok_or(Error::KeySizeOverflow)?;
        }
    }
    graph.edges = edges;
    Ok(())
}
