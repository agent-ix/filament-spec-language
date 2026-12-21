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
    meter: &ProbabilityCheck<'_>,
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
                .is_quiescent(&source.frame.state, &mut meter.ctx_mut())
                .map_err(|stop| timed_stop_error(meter, stop))?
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
#[implements(
    "FR-196-AC-29",
    "FR-196-AC-30",
    "FR-204-AC-44",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16"
)]
pub(super) fn qualify_every(
    graph: &mut SourceGraph,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    scale: u64,
    caps: &[u64],
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    let race = (!matches!(claim.scheduler(), ProbScheduler::Workload(_))).then_some(caps);
    qualify_with(graph, timed, scale, race, budget)
}

/// The qualification without the free-race completeness refusal.
#[cfg(test)]
pub(super) fn qualify(
    graph: &mut SourceGraph,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    qualify_with(graph, timed, scale, None, budget)
}

/// `race` is the source caps of a non-workload claim: under every scheduler a
/// free identity's window may close unfired, so a lawful wait that is dropped
/// although a free racer is legal there, or that ends with no further wait and
/// no proven lock (a strict bound only approached), is a dead corner behind a
/// mandatory earlier proposal. The source is then incomplete and unavailable, never a
/// lock of payoff zero (FR-204-AC-44). Workload delays are fixed, not free.
#[implements("FR-204-AC-44", "FR-921-AC-33")]
fn qualify_with(
    graph: &mut SourceGraph,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    race: Option<&[u64]>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    let one = budget.meter.integer(1)?;
    let zero = budget.meter.integer(0)?;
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
            complete |= finish(graph, node, action, target, timed, budget.meter)?;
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
    if let Some(caps) = race {
        let source = SourceContext::new(timed, caps, scale);
        for key in &excluded {
            budget.work(1)?;
            let node = graph.nodes.get(key).ok_or_else(unavailable)?;
            let Some(original) = ready(node) else {
                continue;
            };
            if node.tail != DigitalTail::Running {
                continue;
            }
            // The same rule as the producer's
            // `refuse_dead_corner_behind_mandatory_proposal`: with a free racer
            // in the original Ready, a dropped wait that ends at a time-lock
            // whose binding bound is strict (time only approaches it) is no
            // lock, so the source is incomplete. The binding bound is read
            // from the node's own point by `time_lock_attained`, not from every
            // clock's invariant.
            let raced = !graph.ready_plans.get(original).is_some_and(Vec::is_empty);
            if raced && node.actions.is_empty() {
                let point = node.frame.physical(timed, scale, budget)?;
                let lock = timed
                    .time_lock_attained(&point, &mut budget.meter.ctx_mut())
                    .map_err(|stop| timed_stop_error(budget.meter, stop))?;
                if lock == Some(false) {
                    return Err(unavailable());
                }
            }
            let original = graph.nodes.get(original).ok_or_else(unavailable)?;
            if plans::free_racer_legal_at(&original.frame, &node.frame, &source, budget)? {
                return Err(unavailable());
            }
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
                if budget.meter.gt(probability, &zero)? && excluded.contains(target) {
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
                if budget.meter.gt(probability, &zero)? && !reached.contains(target) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probability_certificate::ProbabilityBounds;
    use ix_trace_rs::trace;

    #[trace("FR-196-AC-29", "FR-196-AC-30", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn free_prefix_qualification_preserves_no_racer_and_post_race_idle() {
        for mandatory in [false, true] {
            let source = crate::timed_world::document(&["x"], &[("tick", &["phase", "x"])]);
            let guard = if mandatory {
                "self.phase = 0 and self.x = 1 ms"
            } else {
                "false"
            };
            let invariant = if mandatory {
                "time invariant Bound when { self.phase = 0 } { self.x <= 2 ms }"
            } else {
                ""
            };
            let body = format!("{}\
                pre TickReady using v on M::Call::tick {{ {guard} }}\n\
                post Ticked using v on M::Call::tick {{ self.phase = 1 and self.x = 0 ms }}\n\
                {invariant}\n\
                probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
                {{ long_run_fraction holds(true) weighted by delay <= rational(1, 2) }}\n",
                crate::timed_world::DENSE);
            let world =
                crate::timed_world::world(&source, crate::timed_hand_models::PROFILES, &body);
            let system = world.system();
            let original = world
                .package
                .checked()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name() == "Upper")
                .unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.states = 16384;
            limits.edges = 65536;
            limits.storage_bytes = 512_000_000;
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let timed =
                TimedSystem::for_subject(&system, original.subject(), &own_check.ctx()).unwrap();
            let meter = &own_check;
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
            };
            let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
            let mut graph =
                enumerate_stages(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
            let actual = graph
                .nodes
                .iter()
                .filter(|(_, node)| ready(node).is_none())
                .map(|(key, _)| key.clone())
                .collect::<Vec<_>>();
            let inventories = graph.ready_plans.clone();
            let laws = graph.law_cells.keys().cloned().collect::<Vec<_>>();
            let roots = graph.roots.clone();
            let dead = graph
                .nodes
                .iter()
                .filter(|(_, node)| ready(node).is_some() && node.actions.is_empty())
                .map(|(key, _)| key.clone())
                .collect::<Vec<_>>();
            assert_eq!(
                inventories.values().any(|plans| !plans.is_empty()),
                mandatory
            );
            assert_eq!(
                !dead.is_empty(),
                mandatory,
                "only the mandatory race has an expired accounting corner beyond its x=1 window"
            );
            qualify(&mut graph, &timed, grid.scale, &mut budget).unwrap();
            assert_eq!(graph.roots, roots);
            assert!(actual.iter().all(|key| graph.nodes.contains_key(key)));
            assert_eq!(
                graph.ready_plans, inventories,
                "qualification preserves every original race law"
            );
            assert_eq!(graph.law_cells.keys().cloned().collect::<Vec<_>>(), laws);
            assert!(
                dead.iter().all(|key| !graph.nodes.contains_key(key)),
                "expired accounting corners do not survive as physical locks"
            );
            assert!(
                graph
                    .nodes
                    .values()
                    .any(|node| node.tail == DigitalTail::Running
                        && ready(node).is_some()
                        && node
                            .actions
                            .iter()
                            .any(|action| action.choice == ProductAction::EnterIdleTail)),
                "running Free retains its same-Ready lawful idle continuation"
            );
            assert!(
                graph
                    .nodes
                    .values()
                    .any(|node| node.actions.iter().any(|action| action.choice
                        == ProductAction::IdleObserve
                        && action.observed)),
                "the source retains qualified actual idle observations"
            );
            assert!(graph
                .physical_lock_keys(&timed, grid.scale, &mut budget)
                .unwrap()
                .is_empty());
            let continuation = continuation::classify(&graph, &mut budget).unwrap();
            assert!(
                graph
                    .nodes
                    .keys()
                    .all(|key| continuation.can_reach_divergent_observations.contains(key)),
                "both source cases retain an original divergent actual-observation continuation"
            );
        }
    }

    /// The checker reads the producer's rule independently: a lawful wait
    /// that no complete race reaches while a free racer is legal there lies
    /// behind a mandatory earlier proposal, so the free source is incomplete
    /// and unavailable, never a lock of payoff zero (FR-204-AC-44).
    #[trace("FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn a_wait_dropped_behind_a_mandatory_free_proposal_is_not_a_complete_source() {
        for (again, refused) in [(false, false), (true, true)] {
            let operations: &[(&str, &[&str])] = if again {
                &[
                    ("up", &["phase", "x"]),
                    ("down", &["phase", "x"]),
                    ("again", &["x"]),
                ]
            } else {
                &[("up", &["phase", "x"]), ("down", &["phase", "x"])]
            };
            let source = crate::timed_world::document(&["x"], operations);
            let extra = if again {
                "pre Again using v on M::Call::again { self.phase = 0 and self.x = 0 ms }\n\
                 post Repeated using v on M::Call::again { self.x = 0 ms }\n"
            } else {
                ""
            };
            let body = format!(
                "{}\
                pre Up using v on M::Call::up {{ self.phase = 0 and self.x > 1 ms }}\n\
                post Upped using v on M::Call::up {{ self.phase = 1 and self.x = 0 ms }}\n\
                pre Down using v on M::Call::down {{ self.phase = 1 and self.x >= 1 ms }}\n\
                post Downed using v on M::Call::down {{ self.phase = 0 and self.x = 0 ms }}\n\
                time invariant UpTime when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
                time invariant DownTime when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
                {extra}\
                probabilistic Zero using inf on M over (c: M::Call) under every scheduler on origin \
                {{ long_run_fraction holds(c.phase = 0) weighted by delay >= rational(1, 2) }}\n",
                crate::timed_world::DENSE
            );
            let world =
                crate::timed_world::world(&source, crate::timed_hand_models::PROFILES, &body);
            let system = world.system();
            let original = world
                .package
                .checked()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name() == "Zero")
                .unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.states = 16384;
            limits.edges = 65536;
            limits.storage_bytes = 512_000_000;
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let timed =
                TimedSystem::for_subject(&system, original.subject(), &own_check.ctx()).unwrap();
            let meter = &own_check;
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
            };
            let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
            let built = enumerate_every(&timed, original, grid.scale, &grid.caps, &mut budget);
            match (refused, built) {
                (false, Ok(_)) => {}
                (true, Err(Error::Build(issue)))
                    if matches!(*issue, crate::ExactProbBuildIssue::RegionNotBuilt(_)) => {}
                (_, other) => panic!(
                    "again enabled at 0 ms: {again}, expected refusal {refused}, got ok={}",
                    other.is_ok()
                ),
            }
        }
    }

    /// A wait dropped because it ends at a strict bound that time only
    /// approaches is no lock: the checker refuses the source as incomplete
    /// and cannot accept a certificate that reads the dropped wait as a lock
    /// paying 0 (FR-204-AC-44, FR-921-AC-33). The attained bound `x <= 2 ms`
    /// is a genuine lock and still builds.
    #[trace("FR-204-AC-44", "FR-921-AC-33")]
    #[test]
    fn a_wait_dropped_at_a_strict_bound_is_not_a_complete_source() {
        // (bounds, refused): the second case has a strict bound on another clock far
        // above where the closed `x <= 2 ms` ends the wait, which must still build.
        for (strict, clocks, bounds, extra, refused) in [
            (false, &["x"][..], "self.x <= 2 ms", "", false),
            (true, &["x"][..], "self.x < 2 ms", "", true),
            (
                false,
                &["x", "y"][..],
                "self.x <= 2 ms",
                "time invariant Far when { true } { self.y < 5 ms }\n",
                false,
            ),
        ] {
            let source = crate::timed_world::document(clocks, &[("tick", &["phase"])]);
            let body = format!(
                "{}\
                pre Tick using v on M::Call::tick {{ self.phase = 0 and self.x = 1 ms }}\n\
                post Ticked using v on M::Call::tick {{ self.phase = 0 }}\n\
                time invariant Bound when {{ true }} {{ {bounds} }}\n\
                {extra}\
                probabilistic Zero using inf on M over (c: M::Call) under every scheduler on origin \
                {{ long_run_fraction holds(true) weighted by delay <= rational(1, 2) }}\n",
                crate::timed_world::DENSE
            );
            let world =
                crate::timed_world::world(&source, crate::timed_hand_models::PROFILES, &body);
            let system = world.system();
            let original = world
                .package
                .checked()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name() == "Zero")
                .unwrap();
            let cancel = crate::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.states = 16384;
            limits.edges = 65536;
            limits.storage_bytes = 512_000_000;
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let own_check = ProbabilityCheck::start(&own_bounds);
            let timed =
                TimedSystem::for_subject(&system, original.subject(), &own_check.ctx()).unwrap();
            let meter = &own_check;
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter,
                storage: &mut storage,
            };
            let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
            let built = enumerate_every(&timed, original, grid.scale, &grid.caps, &mut budget);
            match (refused, built) {
                (false, Ok(_)) => {}
                (true, Err(Error::Build(issue)))
                    if matches!(*issue, crate::ExactProbBuildIssue::RegionNotBuilt(_)) => {}
                (_, other) => panic!(
                    "strict bound: {strict}, expected refusal {refused}, got ok={}",
                    other.is_ok()
                ),
            }
        }
    }
}
