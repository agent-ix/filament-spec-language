// SPDX-License-Identifier: AGPL-3.0-or-later
//! Charge the Contract IR worklist and the conjunct DFS stack to one allowance.

use super::{normal, BareClauseRefusal, CheckedNodeId};
use filament_contract_model::{
    CheckedReferenceTraversalError, CheckedTerm, CheckedTraversalBudget, NativeJoinLocus,
    NativeJoinLocusSource,
};
use ix_trace_rs::implements;

struct Traversal<'a, 'b>(&'a mut normal::Budget<'b>);

impl CheckedTraversalBudget for Traversal<'_, '_> {
    type Error = BareClauseRefusal;

    fn bounds(&self) -> &filament_exact::Bounds {
        self.0.bounds
    }

    fn storage(&self) -> &filament_exact::StorageBudget {
        self.0.owner
    }
}

/// The SDK yields original term order. Reverse only this parent's children
/// for a left-to-right depth-first visit, preserving pending siblings.
#[implements("FR-940-AC-84")]
pub(super) fn push_children<'p>(
    term: &'p CheckedTerm,
    work: &mut Vec<&'p CheckedNodeId>,
    budget: &mut normal::Budget<'_>,
) -> Result<(), BareClauseRefusal> {
    let start = work.len();
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "hyper-match",
    };
    term.visit_reference_targets_with_budget(&mut Traversal(budget), locus, |next, owner| {
        owner.0.retain(size_of::<&CheckedNodeId>())?;
        if work.len() == work.capacity() {
            let extra = work.capacity().max(1);
            let bytes = work
                .len()
                .checked_add(extra)
                .and_then(|count| count.checked_mul(size_of::<&CheckedNodeId>()))
                .ok_or_else(normal::unrepresentable)?;
            owner.0.retain(bytes)?;
            work.try_reserve_exact(extra)
                .map_err(|_| normal::allocation(bytes))?;
        }
        work.push(next);
        Ok(())
    })
    .map_err(|stop| match stop {
        CheckedReferenceTraversalError::Budget(original) => original,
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
}
