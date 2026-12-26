// SPDX-License-Identifier: AGPL-3.0-or-later
//! Charge the Contract IR worklist and the conjunct DFS stack to one allowance.

use super::{normal, BareClauseRefusal, CheckedNodeId};
use filament_contract_model::{
    CheckedReferenceTraversalError, CheckedTerm,
};
use ix_trace_rs::implements;

/// The SDK yields original term order. Reverse only this parent's children
/// for a left-to-right depth-first visit, preserving pending siblings.
#[implements("FR-940-AC-84")]
pub(super) fn push_children<'p>(
    term: &'p CheckedTerm,
    work: &mut Vec<&'p CheckedNodeId>,
    budget: &mut normal::Budget<'_>,
) -> Result<(), BareClauseRefusal> {
    let start = work.len();
    let bounds = budget.bounds;
    let storage = budget.owner;
    term.visit_reference_targets_bounded(bounds, storage, |next| {
        budget
            .retain(size_of::<&CheckedNodeId>())
            .map_err(|error| match error {
                BareClauseRefusal::Stopped(stop) => stop,
                _ => unreachable!("retaining visitor output only stops on the caller"),
            })?;
        if work.len() == work.capacity() {
            let extra = work.capacity().max(1);
            let bytes = work
                .len()
                .checked_add(extra)
                .and_then(|count| count.checked_mul(size_of::<&CheckedNodeId>()))
                .ok_or_else(|| {
                    filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                        requested: filament_exact::Needed::Unrepresentable,
                    })
                })?;
            budget.retain(bytes).map_err(|error| match error {
                BareClauseRefusal::Stopped(stop) => stop,
                _ => unreachable!("retaining visitor output only stops on the caller"),
            })?;
            work.try_reserve_exact(extra).map_err(|_| {
                filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: bytes,
                })
            })?;
        }
        work.push(next);
        Ok(())
    })
    .map_err(|stop| match stop {
        CheckedReferenceTraversalError::Budget(original) => BareClauseRefusal::from(original),
        CheckedReferenceTraversalError::Allocation { requested } => normal::allocation(requested),
    })?;
    budget.poll()?;
    work[start..].reverse();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    #[test]
    #[trace("FR-940-AC-84")]
    fn nested_conjunct_walk_visits_references_in_reverse_order() {
        let id = |name: &str| -> CheckedNodeId {
            serde_json::from_value(serde_json::json!({"package":"test","path":[name],"ordinal":0}))
                .unwrap()
        };
        let claim = id("claim");
        let (bounds, owner) = crate::term_scan::deep::limits();
        let first = id("first");
        let second = id("second");
        let last = id("last");
        let mut nested = CheckedTerm::reference(second.clone());
        for _ in 0..128 {
            nested = CheckedTerm::aggregate(vec![nested]);
        }
        let term = CheckedTerm::aggregate(vec![
            CheckedTerm::reference(first.clone()),
            nested,
            CheckedTerm::reference(last.clone()),
        ]);
        let mut complete = vec![&claim];
        push_children(
            &term,
            &mut complete,
            &mut normal::new_budget(&bounds, &owner),
        )
        .unwrap();
        assert_eq!(complete, [&claim, &last, &second, &first]);
    }

    #[test]
    #[trace("FR-940-AC-84")]
    fn nested_conjunct_walk_stops_on_a_small_storage_budget() {
        let id = |name: &str| -> CheckedNodeId {
            serde_json::from_value(serde_json::json!({"package":"test","path":[name],"ordinal":0}))
                .unwrap()
        };
        let claim = id("claim");
        let (bounds, _) = crate::term_scan::deep::limits();
        let mut nested = CheckedTerm::reference(id("second"));
        for _ in 0..128 {
            nested = CheckedTerm::aggregate(vec![nested]);
        }
        let term = CheckedTerm::aggregate(vec![
            CheckedTerm::reference(id("first")),
            nested,
            CheckedTerm::reference(id("last")),
        ]);
        let owner = |bound| {
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, bound)
        };
        let walk = |storage: &filament_exact::StorageBudget| {
            let mut reached = vec![&claim];
            let mut budget = normal::new_budget(&bounds, storage);
            let result = push_children(&term, &mut reached, &mut budget);
            (result, reached.len(), storage.live())
        };
        let funded = owner(1 << 24);
        let (result, reached, held) = walk(&funded);
        result.expect("a funded owner admits the walk");
        assert_eq!(reached, 4);
        assert!(held > 0);
        assert_eq!(funded.live(), 0);
        let short = owner(held - 1);
        let (result, _, _) = walk(&short);
        assert!(
            matches!(
                result,
                Err(BareClauseRefusal::Stopped(filament_exact::Stop::Physical(
                    _
                )))
            ),
            "{result:?}"
        );
        assert_eq!(short.live(), 0);
    }
}
