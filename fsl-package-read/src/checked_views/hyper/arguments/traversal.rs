// SPDX-License-Identifier: AGPL-3.0-or-later
//! Charge the Contract IR worklist and the conjunct DFS stack to one allowance.

use super::{normal, pending, BareClauseRefusal, CheckedNodeId};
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
    root: &CheckedNodeId,
    work: &mut Vec<&'p CheckedNodeId>,
    budget: &mut normal::Budget<'_>,
) -> Result<(), BareClauseRefusal> {
    let start = work.len();
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "hyper-match",
    };
    let allocation = || pending(root, "hyper-normal-form-work");
    term.visit_reference_targets_with_budget(&mut Traversal(budget), locus, |next, owner| {
        owner.0.charge(1, size_of::<&CheckedNodeId>())?;
        if work.len() == work.capacity() {
            let extra = work.capacity().max(1);
            let bytes = work
                .len()
                .checked_add(extra)
                .and_then(|count| count.checked_mul(size_of::<&CheckedNodeId>()))
                .ok_or_else(allocation)?;
            owner.0.charge(work.len(), bytes)?;
            work.try_reserve_exact(extra).map_err(|_| allocation())?;
        }
        work.push(next);
        Ok(())
    })
    .map_err(|stop| match stop {
        CheckedReferenceTraversalError::Budget(original) => original,
        CheckedReferenceTraversalError::Allocation { .. } => allocation(),
    })?;
    budget.charge(work.len() - start, 0)?;
    work[start..].reverse();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    #[test]
    #[trace("FR-940-AC-84")]
    fn nested_conjunct_walk_stops_at_first_denied_work_or_storage() {
        let id = |name: &str| -> CheckedNodeId {
            serde_json::from_value(serde_json::json!({"package":"test","path":[name],"ordinal":0}))
                .unwrap()
        };
        let claim = id("claim");
        let (bounds, owner) = crate::term_scan::deep::limits();
        let root = id("expression");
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
            &root,
            &mut complete,
            &mut normal::new_budget(&claim, &bounds, &owner),
        )
        .unwrap();
        assert_eq!(complete, [&claim, &last, &second, &first]);

        let work = usize::try_from(super::super::FORMULA_VISITS).unwrap();
        let storage = usize::try_from(
            filament_semantic_value::identity_limits::IdentityLimits::default().input_bytes,
        )
        .unwrap();
        for (used, held) in [(work - 64, 0), (0, storage - 4096)] {
            let mut budget = normal::new_budget(&claim, &bounds, &owner);
            budget.charge(used, held).unwrap();
            let mut reached = vec![&claim];
            assert_eq!(
                push_children(&term, &root, &mut reached, &mut budget),
                Err(pending(&claim, "hyper-normal-form-work"))
            );
            assert_eq!(reached, [&claim, &first]);
        }
    }
}
