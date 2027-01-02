// SPDX-License-Identifier: AGPL-3.0-or-later
//! C3 loan of an original admitted root to the C2 discovery publisher.

use super::super::{ModelFinding, ModelKeyError, RowKeyExpansionError};
use super::{BorrowedRelation, EvalContext, ExpansionFailure, ModelSimState, RowRef};
use crate::simulation::runtime_contract::CheckedRowBuffer;
use crate::simulation::runtime_contract::{
    BorrowedRelationKey, ObservationContext, OriginCustody, RetainedObservation,
    RetainedRowOrigins, RowLayout, RowLayoutError,
};
use filament_semantic_value::{location::ExpressionLocation, provenance::OccurrenceKey};
use fsl_foundation::native_execution_limits::{ResidentLease, ResidentUsage};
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
            authenticated: true,
            committed: None,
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
        self.with_funded_root(initial, None, ctx, publish)
    }

    /// Lend the admitted root, using the same borrowed projection under the
    /// caller's native ledger if it provides an empty lease.
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    pub fn with_funded_root<R>(
        &self,
        initial: &ModelSimState,
        mut lease: Option<&mut ResidentLease<'_>>,
        ctx: &mut EvalContext<'_>,
        publish: impl for<'loan> FnOnce(
            AdmittedRoot<'loan>,
            &mut EvalContext<'_>,
        ) -> Result<R, RowKeyExpansionError>,
    ) -> Result<R, RowKeyExpansionError> {
        let result = self.with_root_loan(initial, lease.as_deref_mut(), ctx, publish);
        let released = lease
            .map(|lease| lease.resize(ResidentUsage::default()))
            .transpose()
            .map_err(|record| ExpansionFailure::Stopped(*record));
        let published = result?;
        released?;
        Ok(published)
    }

    fn with_root_loan<R>(
        &self,
        initial: &ModelSimState,
        mut lease: Option<&mut ResidentLease<'_>>,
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
        let mut packed;
        let mut usage = ResidentUsage::default();
        let row = if self.root_source.matches(initial) && self.root_limits == *ctx.bounds().limits()
        {
            self.root
                .row_view()
                .map_err(|_| super::stop(super::BROKEN))?
        } else {
            // The admitted version and its original limits share the checked
            // package census. Recheck changed roots and altered limits here.
            if self.predicates.has_selected_invariant() {
                for clause in &self.system.clauses.invariants {
                    self.system
                        .check_package_context_population_bound(initial, clause, ctx)?;
                }
            }
            packed = CheckedRowBuffer::new();
            if let Some(lease) = lease.as_deref_mut() {
                use crate::simulation::runtime_contract::RowLayoutErrorCode;

                let fixed = self.layout.schema().byte_len() as u128;
                let mut refused = None;
                let encoded = self.layout.encode_borrowed_admitted(
                    initial,
                    &mut packed,
                    ctx,
                    &mut |payload, scratch| {
                        let next = ResidentUsage {
                            candidate_tile_rows: 1,
                            candidate_tile_bytes: fixed.saturating_add(payload as u128),
                            merge_workspace_bytes: scratch as u128,
                            ..ResidentUsage::default()
                        };
                        lease.resize(next).map_err(|record| {
                            refused = Some(*record);
                            RowLayoutError::new(RowLayoutErrorCode::Stopped)
                        })?;
                        usage = next;
                        Ok(())
                    },
                );
                if let Some(record) = refused {
                    return Err(ExpansionFailure::Stopped(record).into());
                }
                encoded?;
            } else {
                self.layout.encode_borrowed(initial, &mut packed, ctx)?;
            }
            packed
                .try_row(self.layout.schema())
                .map_err(crate::simulation::runtime_contract::RowLayoutError::from)?
        };
        if !self.admits_row(row) {
            return Err(
                ModelKeyError::Unsupported("initial state outside the prepared relation").into(),
            );
        }
        if let Some(lease) = lease {
            self.write_funded_key_with_usage(
                row,
                ctx,
                lease,
                usage,
                &mut super::canonical::Discard,
            )?;
        } else {
            self.validate_canonical_key(row, ctx)?;
        }
        let origins = if self.layout.has_reference_fields() {
            super::origins::root_origins(self.system, initial, ctx)?
        } else {
            None
        };
        let observation = ObservationContext {
            owner: &self.system.observation_owner,
            initial: Some((self.discovery_key(), row, initial)),
            relation: None,
            step: None,
            predicate: None,
            parent_origins: origins.as_ref(),
            origin_custody: OriginCustody::Original,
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

    #[test]
    #[trace("FR-1070-AC-14", "FR-1097-AC-9")]
    fn funded_root_fallback_keeps_candidate_capacity_through_publication() {
        use crate::simulation::sampled::world::{initial, Model, World};
        use fsl_foundation::native_execution_limits::{
            NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1,
        };

        let fixture = World::new(&Model {
            package: "test/candidate-root-fallback",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: Vec::new(),
            fields: vec![("memo", "ix://filament/native/String".into())],
            operations: Vec::new(),
            body: "invariant Live using v on M::Cell at current { true }".into(),
            initial: serde_json::json!({"memo": {"kind": "string", "text": "x".repeat(16 * 1024)}}),
        });
        let system = fixture.system();
        let initial = initial(&system);
        let relation = crate::simulation::test_route::with_ctx(|ctx| {
            system
                .borrowed_relation(&initial, "Live", ctx)
                .unwrap()
                .unwrap()
        });
        let mut limits = crate::simulation::test_route::limits();
        limits.text_input_bytes -= 1;
        let bounds = filament_exact::Bounds::new(limits, filament_exact::Cancel::new());
        let measure = |limit| {
            let mut ctx = crate::simulation::test_route::root(&bounds);
            let budget = NativeExecutionBudget::new(NativeExecutionLimitsV1 {
                candidate_tile_rows: 1,
                candidate_tile_bytes: limit,
                ..NativeExecutionLimitsV1::default()
            });
            let mut lease = budget.reserve(ResidentUsage::default()).unwrap();
            let result =
                relation.with_funded_root(&initial, Some(&mut lease), &mut ctx, |root, _| {
                    let other = budget.reserve(ResidentUsage::default()).unwrap();
                    let remaining = other.available();
                    assert_eq!(remaining.candidate_tile_rows, 0);
                    let held = u128::from(limit) - remaining.candidate_tile_bytes;
                    assert!(held >= root.row().retention_bytes().unwrap() as u128);
                    Ok(u64::try_from(held).unwrap())
                });
            assert_eq!(lease.available().candidate_tile_bytes, u128::from(limit));
            result
        };
        let exact = measure(1024 * 1024).unwrap();
        assert_eq!(measure(exact).unwrap(), exact);
        let refused = measure(exact - 1).unwrap_err();
        let ExpansionFailure::Stopped(stop) = super::super::canonical::expansion_failure(refused)
        else {
            panic!("expected a typed candidate capacity stop");
        };
        assert_eq!(
            NativeExecutionLimit::from_stop(&stop),
            Some(NativeExecutionLimit::CandidateTileBytes)
        );
    }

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

    #[test]
    #[trace("FR-1097-AC-10")]
    fn admitted_root_reads_the_selected_undefined_site_once() {
        use crate::simulation::model::{ClauseOutcome, ModelCheckInput, NativeExecutionProbe};
        use crate::simulation::sampled::world::{initial, Model, World};
        use std::sync::{
            atomic::{AtomicUsize, Ordering},
            Arc,
        };

        #[derive(Debug, Default)]
        struct Reads(AtomicUsize);

        impl NativeExecutionProbe for Reads {
            fn preparing(&self) {}
            fn prepared(&self, _: &str, _: u64, _: u64) {}
            fn expanded(&self, _: u64, _: usize) {}
            fn borrowed_predicate(&self, _: bool) {
                self.0.fetch_add(1, Ordering::Relaxed);
            }
        }

        let fixture = World::with_check_mode(
            &Model {
                package: "test/selected-root-predicate",
                object: "Cell",
                population: "cells",
                key: "a",
                integers: vec![("Digit", 0, 1)],
                fields: vec![("x", "ix://test/selected-root-predicate/Digit".to_owned())],
                operations: Vec::new(),
                body: concat!(
                    "function quotient using v(divisor: Integer): Integer pure { 2 div divisor }\n",
                    "invariant Other using v on M::Cell at current { false }\n",
                    "invariant Selected using v on M::Cell at current { quotient(self.x) = 2 }\n",
                )
                .to_owned(),
                initial: serde_json::json!({"x": {"integer": "0"}}),
            },
            &[("d", "filament.value.integer-division.truncating/v1")],
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let reads = Arc::new(Reads::default());
        let input = ModelCheckInput::source(&fixture.package).with_native_probe(reads.clone());
        let system = fixture.admit_input(input, 10).unwrap();
        let initial = initial(&system);
        let entry = system
            .input()
            .state_clauses
            .iter()
            .find(|entry| entry.name == "Selected")
            .unwrap();
        let occurrence = OccurrenceKey::new(entry.identity.clone(), entry.claim.clone());
        crate::simulation::test_route::with_ctx(|ctx| {
            let relation = system
                .borrowed_relation(&initial, "Selected", ctx)
                .unwrap()
                .unwrap();
            assert_eq!(reads.0.load(Ordering::Relaxed), 0);
            let selected = relation
                .with_admitted_root(&initial, ctx, |loan, ctx| {
                    Ok(loan.selected_invariant_finding(ctx)?)
                })
                .unwrap()
                .expect("division by zero is an observed selected finding");
            assert_eq!(reads.0.load(Ordering::Relaxed), 1);
            assert_eq!(selected.occurrence, occurrence);
            let ModelFinding::InvariantUndetermined {
                clause,
                self_object,
                anchor,
                evaluation,
            } = selected.finding
            else {
                panic!("the selected reading must remain undefined");
            };
            assert_eq!(clause, "Selected");
            assert_eq!(self_object.object().as_str(), "a");
            assert_eq!(&anchor, initial.required_anchor().unwrap());
            assert!(matches!(
                evaluation.as_ref(),
                ClauseOutcome::KernelUndefined(filament_exact::Undefined::DivisionByZero)
            ));
        });
    }
}
