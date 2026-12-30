// SPDX-License-Identifier: AGPL-3.0-or-later
//! C3 loan of an original admitted root to the C2 discovery publisher.

use super::super::{ModelFinding, ModelKeyError};
use super::{
    BorrowedRelation, EvalContext, ExpansionFailure, ModelKeyExpansionError, ModelSimState, RowRef,
};
use crate::simulation::runtime_contract::BorrowedRelationKey;
use ix_trace_rs::implements;

type FindingSink<'a> = dyn FnMut(ModelFinding) -> Result<(), ExpansionFailure> + 'a;
type RootFindings<'a> = dyn FnMut(&mut FindingSink<'_>) -> Result<(), ExpansionFailure> + 'a;

/// One producer-owned root. The row and the deferred findings share the
/// original root's anchor, relation and callback lifetime. C2 may skip the
/// findings for a duplicate. No root ordinal or predecessor is issued here.
pub struct AdmittedRoot<'loan> {
    owner: BorrowedRelationKey,
    row: RowRef<'loan>,
    findings: &'loan mut RootFindings<'loan>,
}

impl<'loan> AdmittedRoot<'loan> {
    /// Authority of the relation supplying this root and subsequent steps.
    pub fn discovery_key(&self) -> BorrowedRelationKey {
        self.owner
    }

    /// Borrow the complete canonical row, including its payload directory.
    pub fn row(&self) -> RowRef<'loan> {
        self.row
    }

    /// Consume the finding loan once, in the producer's original order.
    pub fn visit_findings(
        self,
        mut visit: impl FnMut(ModelFinding) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        (self.findings)(&mut visit)
    }

    /// Select the first finding for this invariant. Keep an undetermined
    /// reading distinct from a violation and propagate any traversal failure.
    pub fn first_finding(self, invariant: &str) -> Result<Option<ModelFinding>, ExpansionFailure> {
        let mut first = None;
        self.visit_findings(|finding| {
            if first.is_none()
                && matches!(&finding,
                ModelFinding::InvariantViolated { clause, .. }
                | ModelFinding::InvariantUndetermined { clause, .. } if clause == invariant)
            {
                first = Some(finding);
            }
            Ok(())
        })?;
        Ok(first)
    }
}

impl BorrowedRelation<'_, '_> {
    /// Lend one original state from this relation's admitted initial stream.
    /// The publisher owns order, deduplication and retention. Its return value
    /// cannot borrow the temporary row or the deferred finding visitor.
    ///
    /// Contract only until the C1 projection is available. An unavailable
    /// producer never calls the publisher or reports a successful empty stream.
    #[implements("FR-1097-AC-9")]
    pub fn with_admitted_root<R>(
        &self,
        _initial: &ModelSimState,
        _ctx: &EvalContext<'_>,
        _publish: impl for<'loan> FnOnce(AdmittedRoot<'loan>) -> Result<R, ExpansionFailure>,
    ) -> Result<R, ModelKeyExpansionError> {
        Err(ModelKeyError::Unsupported("C3 admitted root projection unavailable").into())
    }
}

#[cfg(test)]
mod compile_controls {
    use super::*;
    use ix_trace_rs::trace;

    // The actual explorer lives above fsl-eval. Keep its fallible, lazy
    // publication shape here without adding an engine dependency.
    struct Publisher;
    impl Publisher {
        fn observe(
            &mut self,
            _row: RowRef<'_>,
            findings: impl FnOnce() -> Result<Option<ModelFinding>, ExpansionFailure>,
        ) -> Result<(), ExpansionFailure> {
            findings().map(|_| ())
        }
    }

    #[test]
    #[trace("FR-1097-AC-9")]
    fn admitted_root_loan_compiles() {
        fn publish_original_root(
            relation: &BorrowedRelation<'_, '_>,
            initial: &ModelSimState,
            ctx: &EvalContext<'_>,
            invariant: &str,
            publisher: &mut Publisher,
        ) -> Result<(), ModelKeyExpansionError> {
            relation.with_admitted_root(initial, ctx, |root| {
                assert_eq!(root.discovery_key(), relation.discovery_key());
                publisher.observe(root.row(), || root.first_finding(invariant))
            })
        }
        let _publish = publish_original_root;
    }
}
