// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact-zero suffixes of the complete original causal source graph.

use super::*;
use crate::probability_certificate::positive;
use ix_trace_rs::implements;

fn same_context(left: &SourceNode, right: &SourceNode) -> bool {
    left.binding == right.binding
        && left.activation == right.activation
        && left.control.held() == right.control.held()
}

/// Check retained positive support, including automatic whole Given vectors
/// and current argument draws. These rows were independently enumerated by
/// the original source owner before this analysis; no supplied proof is read.
#[implements("FR-196-AC-31", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn support(graph: &SourceGraph, budget: &mut Budget<'_, '_>) -> Result<(), Error> {
    for node in graph.nodes.values() {
        for action in &node.actions {
            if action.successors.is_empty() {
                return Err(unavailable());
            }
            let mut mass = budget.meter.integer(0)?;
            for (target, probability) in &action.successors {
                budget.work(1)?;
                if !positive(probability) || !graph.nodes.contains_key(target) {
                    return Err(unavailable());
                }
                mass = crate::probability_certificate::document::arithmetic(
                    filament_exact::RationalArithmetic::Add(&mass, probability),
                    budget.meter,
                    budget.cancel,
                )?;
                crate::probability_certificate::document::check_scalar(&mass, budget.limits)?;
            }
            if mass != budget.meter.integer(1)? {
                return Err(unavailable());
            }
        }
    }
    Ok(())
}

#[implements("FR-196-AC-31", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn given_fires<'a>(
    graph: &'a SourceGraph,
    budget: &mut Budget<'_, '_>,
) -> Result<BTreeSet<&'a ProbabilityProductKey>, Error> {
    let mut fires = BTreeSet::new();
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        match &node.control {
            GeneralLongRunControl::Ready { .. } => {
                let has_given = node.actions.iter().any(|action| {
                    action.successors.iter().any(|(target, _)| {
                        graph.nodes.get(target).is_some_and(|node| {
                            matches!(node.control, GeneralLongRunControl::Given { .. })
                        })
                    })
                });
                if has_given {
                    let [action] = node.actions.as_slice() else {
                        return Err(unavailable());
                    };
                    if !matches!(action.choice, ProductAction::Identity(_))
                        || action.observed
                        || action.taken.is_some()
                        || !action.elapsed.is_zero()
                        || node.frame.commit.is_some()
                    {
                        return Err(unavailable());
                    }
                    for (target, _) in &action.successors {
                        budget.work(1)?;
                        let given = graph.nodes.get(target).ok_or_else(unavailable)?;
                        let GeneralLongRunControl::Given {
                            ready,
                            given: vector,
                            ..
                        } = &given.control
                        else {
                            return Err(unavailable());
                        };
                        if ready != key
                            || vector.is_empty()
                            || !same_context(node, given)
                            || given.frame.commit.is_some()
                            || node.frame.region != given.frame.region
                            || node.frame.corner != given.frame.corner
                            || node.frame.live_slots != given.frame.live_slots
                        {
                            return Err(unavailable());
                        }
                    }
                } else if node.tail == DigitalTail::Running && !graph.ready_plans.contains_key(key)
                {
                    return Err(unavailable());
                }
            }
            GeneralLongRunControl::Given { ready, given, .. } => {
                let initial = graph.nodes.get(ready).ok_or_else(unavailable)?;
                let bound = given
                    .iter()
                    .map(|(_, delay)| *delay)
                    .min()
                    .ok_or_else(unavailable)?;
                if !matches!(initial.control, GeneralLongRunControl::Ready { .. })
                    || !same_context(node, initial)
                    || node.frame.commit.is_some()
                {
                    return Err(unavailable());
                }
                for action in &node.actions {
                    budget.work(1)?;
                    let ProductAction::PostState(fire) = &action.choice else {
                        return Err(unavailable());
                    };
                    let [(wait, probability)] = action.successors.as_slice() else {
                        return Err(unavailable());
                    };
                    let waiting = graph.nodes.get(wait).ok_or_else(unavailable)?;
                    let target = graph.nodes.get(fire).ok_or_else(unavailable)?;
                    let GeneralLongRunControl::Wait { fire: selected, .. } = &waiting.control
                    else {
                        return Err(unavailable());
                    };
                    let GeneralLongRunControl::Fire {
                        ready: target_ready,
                        given: vector,
                        ..
                    } = &target.control
                    else {
                        return Err(unavailable());
                    };
                    if selected != fire
                        || target_ready != ready
                        || vector != given
                        || probability != &budget.meter.integer(1)?
                        || action.observed
                        || action.taken.is_some()
                        || !action.elapsed.is_zero()
                        || waiting.frame.commit != Some(bound)
                        || target.frame.commit != Some(bound)
                        || !same_context(node, waiting)
                        || !same_context(node, target)
                        || !graph.law_cells.contains_key(fire)
                    {
                        return Err(unavailable());
                    }
                    budget.retain(128)?;
                    fires.insert(fire);
                }
            }
            GeneralLongRunControl::Free { .. }
            | GeneralLongRunControl::Fire { .. }
            | GeneralLongRunControl::Wait { .. }
            | GeneralLongRunControl::Tied { .. }
            | GeneralLongRunControl::Operation { .. } => {}
        }
    }
    Ok(fires)
}

/// Derive only after complete original stage construction and causal Free
/// qualification. Fire's ACTUAL ordinary COMMIT point zero constrains elapsed
/// to zero before lawful-cell closure. An Open/Saturated region, even with
/// corner zero, never supplies this proof. No elapsed-SCC approximation or
/// absence of observations/fairness is used to infer a lock.
#[implements("FR-204-AC-44", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
pub(super) fn derive(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    budget: &mut Budget<'_, '_>,
) -> Result<BTreeSet<ProbabilityProductKey>, Error> {
    if !graph.pending_nodes.is_empty() || graph.roots.is_empty() {
        return Err(unavailable());
    }
    support(graph, budget)?;
    let given = given_fires(graph, budget)?;
    let mut bad = BTreeSet::new();
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        if node.actions.is_empty() && !graph.proven_physical_lock(node, timed, scale, budget)? {
            return Err(unavailable());
        }
        if let GeneralLongRunControl::Fire {
            ready,
            given: vector,
            ..
        } = &node.control
        {
            let original = graph.nodes.get(ready).ok_or_else(unavailable)?;
            let bound = node.frame.commit.ok_or_else(unavailable)?;
            budget.retain(
                node.frame
                    .live_slots
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<ClockPlace>()),
            )?;
            let places = node.frame.region.places();
            if !matches!(original.control, GeneralLongRunControl::Ready { .. })
                || !same_context(node, original)
                || !graph.law_cells.contains_key(key)
                || places.len() != node.frame.live_slots.len().saturating_add(1)
                || node.frame.corner.len() != places.len()
                || if vector.is_empty() {
                    bound != 0
                        || !graph
                            .ready_plans
                            .get(ready)
                            .is_some_and(|plans| plans.contains(key))
                } else {
                    vector.iter().map(|(_, delay)| *delay).min() != Some(bound)
                        || !given.contains(key)
                }
            {
                return Err(unavailable());
            }
            if places.last() != Some(&ClockPlace::Integer(0)) {
                budget.retain(128)?;
                bad.insert(key);
            }
        }
        match &node.control {
            GeneralLongRunControl::Wait { fire, .. } => {
                let target = graph.nodes.get(fire).ok_or_else(unavailable)?;
                if !matches!(target.control, GeneralLongRunControl::Fire { .. })
                    || node.frame.commit != target.frame.commit
                    || !same_context(node, target)
                    || !graph.law_cells.contains_key(fire)
                {
                    return Err(unavailable());
                }
            }
            GeneralLongRunControl::Tied {
                fire, remaining, ..
            } => {
                let target = graph.nodes.get(fire).ok_or_else(unavailable)?;
                let GeneralLongRunControl::Fire { tie, .. } = &target.control else {
                    return Err(unavailable());
                };
                if remaining.is_empty()
                    || remaining.len() >= tie.len()
                    || remaining
                        .iter()
                        .any(|identity| tie.binary_search(identity).is_err())
                    || node.frame.commit != target.frame.commit
                    || node.binding != target.binding
                    || !graph.law_cells.contains_key(fire)
                {
                    return Err(unavailable());
                }
            }
            GeneralLongRunControl::Operation {
                physical_pre,
                identity,
                ..
            } => {
                let pre = graph.nodes.get(physical_pre).ok_or_else(unavailable)?;
                let due = match &pre.control {
                    GeneralLongRunControl::Fire { tie, .. } => tie,
                    GeneralLongRunControl::Tied { remaining, .. } => remaining,
                    _ => return Err(unavailable()),
                };
                let Payload::Operation { continuation, .. } = &node.payload else {
                    return Err(unavailable());
                };
                if due.binary_search(identity).is_err()
                    || node.pending.is_none()
                    || node.frame.commit != pre.frame.commit
                    || !same_context(node, pre)
                    || continuation
                        .as_ref()
                        .is_some_and(|(_, rest)| rest.len().saturating_add(1) != due.len())
                {
                    return Err(unavailable());
                }
            }
            GeneralLongRunControl::Ready { .. }
            | GeneralLongRunControl::Free { .. }
            | GeneralLongRunControl::Given { .. }
            | GeneralLongRunControl::Fire { .. } => {}
        }
        if node
            .actions
            .iter()
            .any(|action| action.choice == ProductAction::IdleObserve)
        {
            if !matches!(node.control, GeneralLongRunControl::Free { .. })
                || node.tail != DigitalTail::IdleDelayed
                || node.frame.commit != Some(0)
                || node.frame.region.places().last() != Some(&ClockPlace::Saturated)
            {
                return Err(unavailable());
            }
            budget.retain(128)?;
            bad.insert(key);
        }
    }
    let positive_suffix =
        continuation::predecessors_borrowed_where(graph, bad, |_, _| true, budget)?;
    let mut locks = BTreeSet::new();
    for key in graph.nodes.keys() {
        budget.work(1)?;
        if !positive_suffix.contains(key) {
            budget.retain(key.as_bytes().len().saturating_add(128))?;
            locks.insert(key.clone());
        }
    }
    Ok(locks)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probability_certificate::ProbabilityBounds;
    use ix_trace_rs::trace;

    fn check_source(
        package: &[u8],
        extra: &str,
        predicate: &str,
        activation: &str,
        check: impl FnOnce(
            &mut SourceGraph,
            &TimedSystem<'_, '_>,
            &CheckedProbabilisticClaim,
            &mut Budget<'_, '_>,
        ),
    ) {
        let body = format!(
            "{}\n{extra}\n\
            probabilistic Upper using inf on M over (c: M::Call) under every scheduler {activation} \
            {{ long_run_fraction holds({predicate}) weighted by delay <= rational(1, 2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(package, crate::timed_hand_models::PROFILES, &body);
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
            enumerate_every(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
        check(&mut graph, &timed, original, &mut budget);
    }

    #[trace("FR-204-AC-44", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    #[test]
    fn exact_zero_given_closed_source_has_zero_payoff_independent_of_p() {
        let package = crate::timed_world::document(&["x"], &[("tick", &["x"])]);
        let extra = "pre Tick using v on M::Call::tick { true }\n\
            post Ticked using v on M::Call::tick { self.x = 0 ms }\n\
            delay M::Call::tick ~ discrete { 0 ms: 1 };";
        for predicate in ["true", "false"] {
            check_source(
                &package,
                extra,
                predicate,
                "on origin",
                |graph, timed, original, budget| {
                    assert_eq!(graph.zero_time_locks.len(), graph.nodes.len());
                    assert!(graph
                        .nodes
                        .values()
                        .any(|node| matches!(node.control, GeneralLongRunControl::Fire { .. })));
                    assert!(graph
                        .nodes
                        .values()
                        .filter(|node| matches!(node.control, GeneralLongRunControl::Fire { .. }))
                        .all(|node| node.frame.region.places().last()
                            == Some(&ClockPlace::Integer(0))));
                    let mut offered = crate::GeneralLongRunDocument {
                        certificate: crate::LongRunProbabilityDocument {
                            identity: crate::ObligationIdentity::new(
                                crate::fixture_node(1),
                                None,
                                0,
                            ),
                            optimization: crate::LongRunOptimization::Maximum,
                            fairness: Vec::new(),
                            predicate_states: graph
                                .nodes
                                .iter()
                                .filter(|(_, node)| node.control.held())
                                .map(|(key, _)| key.clone())
                                .collect(),
                            values: graph
                                .nodes
                                .keys()
                                .map(|key| crate::ExactProbabilityValue {
                                    state: key.clone(),
                                    value: crate::probability_certificate::document::timed::probability_fixture_integer(0),
                                })
                                .collect(),
                            components: Vec::new(),
                        },
                        unit: timed.source().unit_node().clone(),
                        scale: 1,
                        reading: crate::ProbabilityLimitReading::Limsup,
                        ranking: Vec::new(),
                        policy: Vec::new(),
                        conditional: None,
                    };
                    assert_eq!(
                        graph
                            .check_routing(timed, original, &offered, budget)
                            .unwrap(),
                        None
                    );
                    offered.certificate.values[0].value = crate::probability_certificate::document::timed::probability_fixture_integer(1);
                    assert!(
                        matches!(
                            graph
                                .check_routing(timed, original, &offered, budget)
                                .unwrap(),
                            Some(ProbabilityCertificateRejection {
                                rule: ProbabilityCertificateRule::InequalityFails,
                                ..
                            })
                        ),
                        "true P does not turn an exact-zero physical lock into payoff one"
                    );
                    let root = graph.roots[0].1.clone();
                    let actions = std::mem::take(&mut graph.nodes.get_mut(&root).unwrap().actions);
                    assert!(
                        derive(graph, timed, 1, budget).is_err(),
                        "an unknown actionless actual stage cannot establish zero"
                    );
                    graph.nodes.get_mut(&root).unwrap().actions = actions;
                    let fire = graph.law_cells.keys().next().unwrap().clone();
                    let law = graph.law_cells.remove(&fire).unwrap();
                    assert!(
                        derive(graph, timed, 1, budget).is_err(),
                        "a missing original Fire law cannot establish zero"
                    );
                    graph.law_cells.insert(fire, law);
                },
            );
        }
    }

    #[trace("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    #[test]
    fn open_commit_at_rounded_zero_is_a_positive_time_exit() {
        let package = crate::timed_world::document(&["x"], &[("free", &["x"]), ("given", &["x"])]);
        let extra = "pre Free using v on M::Call::free { self.x > 0 ms and self.x < 1 ms }\n\
            post Freed using v on M::Call::free { self.x = 0 ms }\n\
            pre Given using v on M::Call::given { true }\n\
            post GivenDone using v on M::Call::given { self.x = 0 ms }\n\
            delay M::Call::given ~ discrete { 1 ms: 1 };";
        check_source(
            &package,
            extra,
            "true",
            "on origin",
            |graph, timed, _, budget| {
                let open = graph
                    .nodes
                    .iter()
                    .filter(|(_, node)| {
                        matches!(node.control, GeneralLongRunControl::Fire { .. })
                            && matches!(
                                node.frame.region.places().last(),
                                Some(ClockPlace::Open { integer: 0, .. })
                            )
                            && node.frame.corner.last() == Some(&0)
                    })
                    .map(|(key, _)| key)
                    .collect::<Vec<_>>();
                assert!(
                    !open.is_empty(),
                    "the actual Open COMMIT can close at numeric corner zero"
                );
                assert!(open.iter().all(|key| !graph.zero_time_locks.contains(*key)));
                assert!(graph
                    .roots
                    .iter()
                    .all(|(_, key, _)| !graph.zero_time_locks.contains(key)));
                let before = *budget.storage;
                assert!(derive(graph, timed, 1, budget).unwrap().is_empty());
                let retained = (*budget.storage).saturating_sub(before);
                let reference_storage = graph
                    .nodes
                    .len()
                    .saturating_add(graph.edges)
                    .saturating_add(graph.law_cells.len())
                    .saturating_add(1)
                    .saturating_mul(384);
                assert!(retained <= u64::try_from(reference_storage).unwrap(),
                "a wholly positive source needs reference membership, not copies of historical key octets: retained={retained}, bound={reference_storage}");
            },
        );
    }

    #[trace("FR-204-AC-44", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    #[test]
    fn probability_zero_divergence_support_still_prevents_lock_classification() {
        use serde_json::json;
        let mut package: serde_json::Value = serde_json::from_slice(&crate::timed_world::document(
            &["x"],
            &[("tick", &["phase", "x"]), ("stop", &["x"])],
        ))
        .unwrap();
        package["types"][1]["operations"][0]["params"] = json!([{
            "identity": crate::timed_world::ident("Call/tick/b"), "name":"b", "typeRef":crate::timed_world::ident("Phase"),
            "presence":"required", "nullable":false, "defaultKind":"none",
            "multiplicity":{"lower":1,"upper":1,"ordered":false,"unique":true},
            "origin":{"generated":{"generatorIdentity":crate::timed_world::ident("Call/tick/b"),
                "generatorVersion":"1.0.0", "inputIdentities":[crate::timed_world::ident("Call/tick/b")]}}
        }]);
        let extra = "pre Tick using v on M::Call::tick { self.phase = 0 }\n\
            post Ticked using v on M::Call::tick { self.phase = b and self.x = 0 ms }\n\
            random Call::tick(b) ~ { 0: 1, 1: 1 };\n\
            delay M::Call::tick ~ discrete { 1 ms: 1 };\n\
            pre Stop using v on M::Call::stop { self.phase = 1 }\n\
            post Stopped using v on M::Call::stop { self.x = 0 ms }\n\
            delay M::Call::stop ~ discrete { 0 ms: 1 };";
        check_source(
            &serde_json::to_vec(&package).unwrap(),
            extra,
            "true",
            "on origin",
            |graph, _, _, _| {
                assert!(graph.roots.iter().all(|(_, key, _)| !graph.zero_time_locks.contains(key)),
                "the all-positive-delay retry path has probability zero but remains in original support");
                assert!(
                    !graph.zero_time_locks.is_empty(),
                    "the reached exact-zero closed suffix remains independently classified"
                );
                assert!(
                    graph.nodes.values().any(|node| node
                        .actions
                        .iter()
                        .any(|action| action.successors.len() == 2)),
                    "the source retains both positive current-draw outcomes"
                );
            },
        );
    }

    #[trace("FR-196-AC-15", "FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn exact_zero_facts_are_derived_before_original_each_phase_projection() {
        let package = crate::timed_world::document(&["x"], &[("tick", &["late", "x"])]);
        let extra = "pre Tick using v on M::Call::tick { true }\n\
            post Ticked using v on M::Call::tick { self.late = not pre(self.late) and self.x = 0 ms }\n\
            delay M::Call::tick ~ discrete { 0 ms: 1 };";
        check_source(
            &package,
            extra,
            "q.late",
            "on each (q: M::Call) when (q.late)",
            |graph, _, _, _| {
                assert_eq!(graph.zero_time_locks.len(), graph.nodes.len());
                assert!(graph.nodes.values().any(|node| node
                    .activation
                    .as_ref()
                    .is_some_and(|(_, phase)| *phase == ActivationPhase::Waiting)));
                assert!(graph.nodes.values().any(|node| node
                    .activation
                    .as_ref()
                    .is_some_and(|(_, phase)| *phase == ActivationPhase::Active)));
                assert!(graph.nodes.values().any(|node| node.control.held()));
                assert!(graph.nodes.values().any(|node| !node.control.held()));
            },
        );
    }
}
