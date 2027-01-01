// SPDX-License-Identifier: AGPL-3.0-or-later
//! C3 loan of an original admitted root to the C2 discovery publisher.

use super::super::{ModelFinding, ModelKeyError, RowKeyExpansionError};
use super::{BorrowedRelation, EvalContext, ExpansionFailure, ModelSimState, RowRef};
use crate::simulation::runtime_contract::{
    BorrowedRelationKey, ObservationContext, RetainedObservation, RetainedRowOrigins, RowLayout,
    RowLayoutError,
};
use filament_semantic_value::{location::ExpressionLocation, provenance::OccurrenceKey};
use fsl_eval_kernel::row_view::RowBuffer;
use fsl_semantics::model::object_environment::ReferenceOriginIndices;
use ix_trace_rs::implements;

type FindingSink<'a> = dyn FnMut(ModelFinding) -> Result<(), ExpansionFailure> + 'a;
enum RootFindingRequest<'a> {
    All(&'a mut FindingSink<'a>),
    Selected,
}
type RootFindings<'a> = dyn FnMut(
        &mut EvalContext<'_>,
        RootFindingRequest<'_>,
    ) -> Result<Option<SelectedInvariantFinding>, ExpansionFailure>
    + 'a;

/// A selected invariant's original failed reading, owned for settlement.
#[derive(Debug)]
pub struct SelectedInvariantFinding {
    /// The exact false or undetermined reading with its receiver and anchor.
    pub finding: ModelFinding,
    /// The checked predicate occurrence that produced the reading.
    pub occurrence: OccurrenceKey,
    /// The original expression location when the reader supplied one.
    pub location: Option<ExpressionLocation>,
}

/// One producer-owned root. The row and the deferred findings share the
/// original root's anchor, relation and callback lifetime. C2 may skip the
/// findings for a duplicate. No root ordinal or predecessor is issued here.
pub struct AdmittedRoot<'loan> {
    owner: BorrowedRelationKey,
    row: RowRef<'loan>,
    origins: Option<&'loan ReferenceOriginIndices>,
    findings: &'loan mut RootFindings<'loan>,
    context: *const (),
    observation: ObservationContext<'loan>,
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

    /// Lend the original root observation before discovery assigns its ordinal.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn observation_context(&self) -> ObservationContext<'loan> {
        self.observation
    }

    /// Retain the original root row, including its exact reference origin custody.
    pub fn retain_observation(&self) -> Result<RetainedObservation, RowLayoutError> {
        Ok(RetainedObservation {
            relation: self.owner,
            row: self.row.retain().map_err(RowLayoutError::from)?,
            origins: self.origins.cloned(),
        })
    }

    /// Retain only this producer-issued root's reference-origin custody.
    pub fn retain_origins(&self) -> RetainedRowOrigins {
        RetainedRowOrigins {
            relation: self.owner,
            origins: self.origins.cloned().map(std::sync::Arc::new),
        }
    }

    /// Consume the finding loan once, in the producer's original order.
    pub fn visit_findings(
        self,
        ctx: &mut EvalContext<'_>,
        mut visit: impl FnMut(ModelFinding) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        if self.context != std::ptr::from_ref(ctx).cast() {
            return Err(super::stop(super::BROKEN));
        }
        (self.findings)(ctx, RootFindingRequest::All(&mut visit)).map(|_| ())
    }

    /// Read only this relation's selected claim at the original root.
    #[implements("FR-1097-AC-10")]
    pub fn selected_invariant_finding(
        self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<SelectedInvariantFinding>, ExpansionFailure> {
        if self.context != std::ptr::from_ref(ctx).cast() {
            return Err(super::stop(super::BROKEN));
        }
        (self.findings)(ctx, RootFindingRequest::Selected)
    }

    /// Select the first finding for this invariant. Keep an undetermined
    /// reading distinct from a violation and propagate any traversal failure.
    pub fn first_finding(
        self,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<ModelFinding>, ExpansionFailure> {
        let mut first = None;
        self.visit_findings(ctx, |finding| {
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
    /// Owner, provenance, universe and field bounds are checked before
    /// publication. Findings run only if the publisher requests them.
    #[implements("FR-1097-AC-9")]
    pub fn with_admitted_root<R>(
        &self,
        initial: &ModelSimState,
        ctx: &mut EvalContext<'_>,
        publish: impl for<'loan> FnOnce(
            AdmittedRoot<'loan>,
            &mut EvalContext<'_>,
        ) -> Result<R, RowKeyExpansionError>,
    ) -> Result<R, RowKeyExpansionError> {
        if !initial.admitted_by(&self.system.observation_owner) {
            return Err(super::stop(super::BROKEN).into());
        }
        let anchor = initial.required_anchor()?;
        if anchor.kind != super::super::AnchorKind::Initialization {
            return Err(super::stop(super::BROKEN).into());
        }
        ctx.bounds().poll().map_err(ModelKeyError::from)?;
        for clause in &self.system.clauses.invariants {
            self.system
                .check_package_context_population_bound(initial, clause, ctx)?;
        }
        let mut packed;
        let row = if self.root_source.matches(initial) && self.root_limits == *ctx.bounds().limits()
        {
            self.root
                .row_view()
                .map_err(|_| super::stop(super::BROKEN))?
        } else {
            packed = RowBuffer::new();
            self.layout.encode(initial, &mut packed, ctx.bounds())?;
            packed
                .try_row(self.layout.schema())
                .map_err(crate::simulation::runtime_contract::RowLayoutError::from)?
        };
        if !self.admits_row(row) {
            return Err(
                ModelKeyError::Unsupported("initial state outside the prepared relation").into(),
            );
        }
        self.validate_canonical_key(row, ctx)?;
        let origins = if self.layout.has_reference_fields() {
            super::origins::root_origins(self.system, initial, ctx)?
        } else {
            None
        };
        let observation = ObservationContext {
            owner: &self.system.observation_owner,
            initial: Some((self.discovery_key(), row)),
            relation: None,
            step: None,
            predicate: None,
            parent_origins: origins.as_ref(),
            observations: &[],
            history: &[],
            clocks: &[],
            candidate_limit: self.system.native_candidate_meter().limit(),
        };
        let mut findings =
            |ctx: &mut EvalContext<'_>, request: RootFindingRequest<'_>| match request {
                RootFindingRequest::All(emit) => {
                    self.visit_observed_findings(row, &observation, anchor, ctx, emit)?;
                    Ok(None)
                }
                RootFindingRequest::Selected => self.selected_observed_invariant_finding(
                    row,
                    &observation,
                    || Ok(anchor.clone()),
                    ctx,
                ),
            };
        let context = std::ptr::from_ref(ctx).cast();
        Ok(publish(
            AdmittedRoot {
                owner: self.discovery_key(),
                row,
                origins: origins.as_ref(),
                findings: &mut findings,
                context,
                observation,
            },
            ctx,
        )?)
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
            ctx: &mut EvalContext<'_>,
            invariant: &str,
            publisher: &mut Publisher,
        ) -> Result<(), RowKeyExpansionError> {
            relation.with_admitted_root(initial, ctx, |root, ctx| {
                assert_eq!(root.discovery_key(), relation.discovery_key());
                Ok(publisher.observe(root.row(), || root.first_finding(invariant, ctx))?)
            })
        }
        let _publish = publish_original_root;
    }
}
