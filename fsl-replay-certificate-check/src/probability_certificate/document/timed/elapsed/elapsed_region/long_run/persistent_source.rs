// SPDX-License-Identifier: AGPL-3.0-or-later
//! A sufficient lock proof from one preserved, uniformly bounded source clock.

use super::*;
use filament_checked::model::task::ClockOp;
use filament_semantic_value::identity_limits::IdentityLimits;
use ix_trace_rs::implements;

/// Inspect every original frame/post, including inactive and P-false frames.
/// For each clock, original predecessors of a failed bound/preservation premise
/// cannot use that clock as a witness. At any remaining source position that
/// clock stays live, bounded and preserved throughout the reachable suffix,
/// increasing by exactly elapsed time. Finitely many source frames supply a
/// uniform finite bound; unrelated idle branches do not invalidate the suffix.
/// Guards are deliberately overapproximated: an infeasible reset may prevent
/// this sufficient proof, but cannot manufacture a lock. No numerical policy,
/// fairness condition, rounded corner or absence of observations is a premise.
#[implements("FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn derive(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_, '_>,
) -> Result<BTreeSet<ProbabilityProductKey>, Error> {
    if !graph.pending_nodes.is_empty() || graph.roots.is_empty() {
        return Err(unavailable());
    }
    if *timed.source().source() != filament_checked::model::temporal::TimeSourceKind::Dense
        || timed.tick_period().is_some()
    {
        return Ok(BTreeSet::new());
    }
    let count = timed.places().len();
    budget.retain(graph.nodes.len())?;
    let mut proved = vec![0u8; graph.nodes.len()];
    for slot in 0..count {
        let mut bad = BTreeSet::new();
        for (key, node) in &graph.nodes {
            budget.work(node.frame.live_slots.len().saturating_add(1))?;
            let bounds = budget.invariants(timed, &node.frame.state)?;
            budget.work(bounds.len())?;
            let mut eligible = node.frame.live_slots.contains(&slot)
                && budget.live(timed, &timed.places()[slot], &node.frame.state)?
                && bounds.iter().any(|bound| {
                    bound.place() == slot
                        && matches!(
                            bound.op(),
                            ClockOp::Less | ClockOp::LessOrEqual | ClockOp::Equal
                        )
                });
            if eligible {
                let expansion = {
                    let mut admission = ProbabilityKeyAdmission::new(
                        budget.meter,
                        budget.storage,
                        budget.limits.storage_bytes,
                        budget.cancel,
                    );
                    timed
                        .guarded_expansion_with_budget(
                            &node.frame.state,
                            IdentityLimits::default(),
                            &mut admission.meter().ctx_mut(),
                        )
                        .map_err(|error| admission.refusal(error))?
                        .map_err(|stop| timed_stop_error(budget.meter, stop))?
                };
                if let Some(finding) = expansion.undefined {
                    return Err(timed_stop_error(
                        budget.meter,
                        timed.undefined_stop(finding, &budget.meter.ctx()),
                    ));
                }
                if let Some(finding) = expansion.refused {
                    return Err(reset_long_run::refused_finding(&finding, budget.cancel));
                }
                // With no operation to take, the tightest bound of every clock
                // decides where time stops: a strict one is only approached, so
                // its flow ends at no attained endpoint (FR-204-AC-44). This is
                // the producer's rule, read from the one timed owner.
                if expansion.steps.is_empty()
                    && !budget.meter.kernel(TimedSystem::upper_bounds_attained(
                        &bounds,
                        &budget.meter.ctx(),
                    ))?
                {
                    eligible = false;
                }
                for step in &expansion.steps {
                    budget.work(
                        step.resets()
                            .len()
                            .saturating_add(step.carries().len())
                            .saturating_add(1),
                    )?;
                    if !step.task_releases().is_empty()
                        || !budget.live(timed, &timed.places()[slot], step.post())?
                        || step.resets().iter().any(|(target, _)| *target == slot)
                        || step
                            .carries()
                            .iter()
                            .any(|(target, source)| *target == slot && target != source)
                    {
                        eligible = false;
                        break;
                    }
                }
            }
            if !eligible {
                budget.retain(128)?;
                bad.insert(key);
            }
        }
        let bad = continuation::predecessors_borrowed_where(graph, bad, |_, _| true, budget)?;
        for (at, key) in graph.nodes.keys().enumerate() {
            budget.work(1)?;
            proved[at] |= u8::from(!bad.contains(key));
        }
    }
    let mut facts = BTreeSet::new();
    for (at, (key, node)) in graph.nodes.iter().enumerate() {
        budget.work(1)?;
        if proved[at] != 0
            && matches!(
                node.control,
                GeneralLongRunControl::Ready { .. } | GeneralLongRunControl::Tied { .. }
            )
            && node.tail == DigitalTail::Running
            && node.pending.is_none()
        {
            budget.retain(key.as_bytes().len().saturating_add(128))?;
            facts.insert(key.clone());
        }
    }
    Ok(facts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probability_certificate::ProbabilityBounds;
    use ix_trace_rs::trace;

    #[trace("FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_persistent_clock_requires_original_bound_independent_of_predicate() {
        for (bounded, predicate) in [(true, true), (true, false), (false, false)] {
            super::super::super::source_lock::tests::original_source(
                bounded,
                predicate,
                |timed, original, limits, cancel, meter, storage| {
                    let mut budget = Budget {
                        limits,
                        cancel,
                        meter,
                        storage,
                    };
                    let grid = grid::reconstruct(timed, original, &mut budget).unwrap();
                    let mut graph =
                        enumerate_stages(timed, original, grid.scale, &grid.caps, &mut budget)
                            .unwrap();
                    free::qualify(&mut graph, timed, grid.scale, &mut budget).unwrap();
                    let edges = graph.edges;
                    let actions = graph
                        .nodes
                        .values()
                        .map(|node| node.actions.len())
                        .sum::<usize>();
                    let facts = derive(&graph, timed, &mut budget).unwrap();
                    assert_eq!(facts.contains(&graph.roots[0].1), bounded);
                    assert!(facts.iter().all(|key| matches!(
                        graph.nodes[key].control,
                        GeneralLongRunControl::Ready { .. }
                    ) && graph.nodes[key].tail
                        == DigitalTail::Running
                        && graph.nodes[key].pending.is_none()));
                    assert_eq!(graph.edges, edges);
                    assert_eq!(
                        graph
                            .nodes
                            .values()
                            .map(|node| node.actions.len())
                            .sum::<usize>(),
                        actions,
                        "lock facts retain every original finite-prefix activation action"
                    );
                },
            );
        }
    }

    #[trace("FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_persistent_clock_refuses_original_reset_support() {
        let document = crate::timed_world::document(&["x"], &[("tick", &["x"])]);
        let body = format!(
            "{}\n\
            pre Tick using v on M::Call::tick {{ self.x > 0 ms }}\n\
            post Reset using v on M::Call::tick {{ self.x = 0 ms }}\n\
            time invariant Bound when {{ true }} {{ self.x <= 1 ms }}\n\
            probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
            {{ long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let original = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Upper")
            .unwrap();
        let cancel = filament_exact::Cancel::new();
        let limits = crate::probability_certificate::document::ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
        );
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
        free::qualify(&mut graph, &timed, grid.scale, &mut budget).unwrap();
        assert!(derive(&graph, &timed, &mut budget).unwrap().is_empty(),
            "a positive-support reset permits unbounded cumulative residence despite a finite clock bound");
    }

    /// The producer's rule, checked independently: with no operation to take, a
    /// strict bound on any clock is only approached, so a certificate that
    /// carries a lock fact there is fabricated and its fact is not derived.
    #[trace("FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn a_persistent_lock_fact_needs_every_clocks_tightest_bound_attained() {
        let cases: [(&[&str], &[&str], bool); 5] = [
            (&["x"], &["x < 3 ms"], false),
            (&["x"], &["x < 3 ms", "x <= 5 ms"], false),
            (&["x"], &["x <= 3 ms", "x < 5 ms"], true),
            (&["x"], &["x <= 3 ms"], true),
            (&["x", "y"], &["x <= 5 ms", "y < 1 ms"], false),
        ];
        for (clocks, bounds, locked) in cases {
            let document = crate::timed_world::document(clocks, &[]);
            let invariants = bounds
                .iter()
                .enumerate()
                .map(|(index, bound)| {
                    format!("time invariant B{index} when {{ true }} {{ self.{bound} }}\n")
                })
                .collect::<String>();
            let body = format!(
                "{}\n{invariants}\
                probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
                {{ long_run_fraction holds(c.x <= rational(1, 2) ms) weighted by delay <= rational(1,2) }}\n",
                crate::timed_world::DENSE
            );
            let world =
                crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
            let system = world.system();
            let original = world
                .package
                .checked()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name() == "Upper")
                .unwrap();
            let cancel = filament_exact::Cancel::new();
            let limits =
                crate::probability_certificate::document::ProbabilityDocumentLimits::for_exact(
                    &crate::ExactProbLimits::default(),
                );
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
            let graph =
                enumerate_stages(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
            // The stage graph itself: free qualification already refuses a
            // strict end with no operation, and this test reads the rule of
            // `derive` on its own, as a tampered certificate's lock fact
            // would reach it.
            let facts = derive(&graph, &timed, &mut budget).unwrap();
            assert_eq!(
                facts.contains(&graph.roots[0].1),
                locked,
                "{bounds:?} on {clocks:?}"
            );
        }
    }
}
