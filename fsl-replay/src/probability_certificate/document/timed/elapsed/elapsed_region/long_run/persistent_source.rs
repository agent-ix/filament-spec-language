// SPDX-License-Identifier: AGPL-3.0-or-later
//! A sufficient lock proof from one preserved, uniformly bounded source clock.

use super::*;
use filament_checked::model::task::ClockOp;
use filament_semantic_value::identity_limits::IdentityLimits;
use ix_trace_rs::implements;

/// Inspect the complete original source, including inactive and P-false frames.
/// A live clock bounded in every frame and preserved by every guarded post
/// increases by exactly elapsed time. Finitely many original frames supply a
/// uniform finite upper bound, so no physical continuation can diverge in time.
/// Guards are deliberately overapproximated: an infeasible reset may prevent
/// this sufficient proof, but cannot manufacture a lock. No numerical policy,
/// fairness condition, rounded corner or absence of observations is a premise.
#[implements("FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn derive(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
) -> Result<BTreeSet<ProbabilityProductKey>, Error> {
    if !graph.pending_nodes.is_empty() || graph.roots.is_empty() {
        return Err(unavailable());
    }
    if timed.source().source != fsl_semantics::check::TimeSourceKind::Dense
        || timed.tick_period().is_some()
    {
        return Ok(BTreeSet::new());
    }
    let count = timed.places().len();
    budget.work(count.saturating_add(1))?;
    budget.retain(count.saturating_mul(std::mem::size_of::<bool>()))?;
    let mut candidates = vec![true; count];
    for node in graph.nodes.values() {
        budget.work(count.saturating_add(1))?;
        // These are the original timed invariant/liveness owners. Their
        // observation leaf admission is a separate provider obligation; this
        // proof does not replace that owner with a local predicate evaluator.
        let bounds = timed
            .invariants(&node.frame.state)
            .map_err(reset_long_run::timed_stop)?;
        for (slot, candidate) in candidates.iter_mut().enumerate() {
            budget.work(
                node.frame
                    .live_slots
                    .len()
                    .saturating_add(bounds.len())
                    .saturating_add(1),
            )?;
            *candidate &= node.frame.live_slots.contains(&slot)
                && timed.live(&timed.places()[slot], &node.frame.state)
                && bounds.iter().any(|bound| {
                    bound.place() == slot
                        && matches!(
                            bound.op(),
                            ClockOp::Less | ClockOp::LessOrEqual | ClockOp::Equal
                        )
                });
        }
        budget.work(count.saturating_add(1))?;
        if !candidates.iter().any(|candidate| *candidate) {
            return Ok(BTreeSet::new());
        }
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
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?
                .map_err(reset_long_run::timed_stop)?
        };
        if let Some(finding) = expansion.undefined {
            return Err(reset_long_run::timed_stop(timed.undefined_stop(finding)));
        }
        if let Some(finding) = expansion.refused {
            return Err(reset_long_run::refused_finding(&finding, budget.cancel));
        }
        for step in &expansion.steps {
            for (slot, candidate) in candidates.iter_mut().enumerate() {
                budget.work(
                    step.resets()
                        .len()
                        .saturating_add(step.carries().len())
                        .saturating_add(1),
                )?;
                *candidate &= step.task_releases().is_empty()
                    && timed.live(&timed.places()[slot], step.post())
                    && !step.resets().iter().any(|(target, _)| *target == slot)
                    && !step
                        .carries()
                        .iter()
                        .any(|(target, source)| *target == slot && target != source);
            }
        }
    }
    budget.work(count.saturating_add(1))?;
    if !candidates.iter().any(|candidate| *candidate) {
        return Ok(BTreeSet::new());
    }
    let mut facts = BTreeSet::new();
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        if matches!(node.control, GeneralLongRunControl::Ready { .. })
            && node.tail == DigitalTail::Running
            && node.pending.is_none()
            && node.frame.commit.is_none()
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
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Upper")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &original.subject).unwrap();
        let cancel = filament_exact::Cancel::new();
        let limits = crate::probability_certificate::document::ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
        let mut graph =
            enumerate_stages(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
        free::qualify(&mut graph, &timed, grid.scale, &mut budget).unwrap();
        assert!(derive(&graph, &timed, &mut budget).unwrap().is_empty(),
            "a positive-support reset permits unbounded cumulative residence despite a finite clock bound");
    }
}
