// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original Ready facts supplied by the independent model-only source owner.

use super::*;
use ix_trace_rs::implements;

/// Source absence is queried only where General's observation continuation
/// proof is insufficient. That need is never itself a lock proof.
#[implements("FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn derive(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    original: &CheckedProbabilisticClaim,
    scale: u64,
    caps: &[u64],
    budget: &mut Budget<'_, '_>,
) -> Result<BTreeSet<ProbabilityProductKey>, Error> {
    let continuation = continuation::classify(graph, budget)?;
    let mut selected = Vec::new();
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        if !matches!(node.control, GeneralLongRunControl::Ready { .. })
            || node.tail != DigitalTail::Running
            || node.pending.is_some()
            || node.frame.commit.is_some()
            || (!node.actions.is_empty()
                && continuation.can_reach_divergent_observations.contains(key))
        {
            continue;
        }
        budget.retain(2 * std::mem::size_of::<usize>())?;
        selected.push((key, node));
    }
    if selected.is_empty() {
        return Ok(BTreeSet::new());
    }
    // The full model-only source has a narrower domain. A failed domain
    // premise supplies no fact; it does not prevent the independent theorem.
    let model_source = !timed.carries_clocks()
        && crate::probability_certificate::document::timed::admission::delays_of(
            timed.system(),
            original,
        )? == fsl_eval::simulation::model::DelayClass::Free;
    let mut queries = Vec::new();
    let mut queried = Vec::new();
    if model_source {
        for (key, node) in &selected {
            budget.work(node.frame.live_slots.len().saturating_add(1))?;
            if node.frame.live_slots.len() != caps.len()
                || node.frame.live_slots.iter().copied().ne(0..caps.len())
            {
                continue;
            }
            let mut all_live = true;
            for slot in &node.frame.live_slots {
                all_live &= budget.live(timed, &timed.places()[*slot], &node.frame.state)?;
                if !all_live {
                    break;
                }
            }
            if !all_live {
                continue;
            }
            budget.retain(4 * std::mem::size_of::<usize>())?;
            queried.push(*key);
            queries.push((&node.frame.state, &node.frame.region));
        }
    }
    let facts = if queries.is_empty() {
        None
    } else {
        super::super::source_lock::memberships(
            timed,
            original,
            scale,
            caps,
            &queries,
            budget.limits,
            budget.cancel,
            budget.meter,
            budget.storage,
        )?
    };
    let mut locks = BTreeSet::new();
    if let Some(facts) = facts {
        if facts.len() != queried.len() {
            return Err(unavailable());
        }
        for (key, locked) in queried.into_iter().zip(facts) {
            budget.work(1)?;
            if locked {
                budget.retain(key.as_bytes().len().saturating_add(128))?;
                locks.insert(key.clone());
            }
        }
    }
    // Physical suffix facts are also needed at numerical-zero positions;
    // their payoff alone never establishes the optional-end premise.
    let persistent = super::persistent_source::derive(graph, timed, budget)?;
    locks.extend(persistent);
    Ok(locks)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_original_ready_consumes_only_independent_source_lock_facts() {
        for bounded in [true, false] {
            super::super::super::source_lock::tests::original_source(
                bounded,
                false,
                |timed, original, limits, cancel, meter, storage| {
                    let mut budget = Budget {
                        limits,
                        cancel,
                        meter,
                        storage,
                    };
                    let grid = grid::reconstruct(timed, original, &mut budget).unwrap();
                    let graph =
                        enumerate_every(timed, original, grid.scale, &grid.caps, &mut budget)
                            .unwrap();
                    let before = *budget.storage;
                    let continuation = continuation::classify(&graph, &mut budget).unwrap();
                    let reference_bound = graph
                        .nodes
                        .len()
                        .saturating_add(graph.edges)
                        .saturating_add(1)
                        .saturating_mul(576);
                    assert!((*budget.storage).saturating_sub(before) <= u64::try_from(reference_bound).unwrap(),
                        "continuation membership retains indices/references, not complete historical key copies");
                    assert!(continuation
                        .can_reach_divergent_observations
                        .iter()
                        .all(|key| graph
                            .nodes
                            .get_key_value(*key)
                            .is_some_and(|(original, _)| std::ptr::eq(*key, original))));
                    let (_, initial, _) = &graph.roots[0];
                    assert_eq!(graph.source_locks.contains(initial), bounded);
                    assert!(graph.source_locks.iter().all(|key| matches!(
                        graph.nodes[key].control,
                        GeneralLongRunControl::Ready { .. }
                    )));
                    let locks = graph
                        .physical_lock_keys(timed, grid.scale, &mut budget)
                        .unwrap();
                    assert_eq!(locks.contains(initial), bounded,
                        "an original time-divergent continuation cannot receive the source-lock payoff");
                    if bounded {
                        assert!(!graph.zero_time_locks.contains(initial),
                            "the new fact proves bounded positive residence, beyond exact-zero suffixes");
                    }
                },
            );
        }
    }
}
