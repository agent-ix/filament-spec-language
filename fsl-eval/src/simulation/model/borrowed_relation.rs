// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actions on checked borrowed rows. The prepared relation owns
//! the receiver, field bindings, and the meaning of each candidate index.

mod atoms;
pub use atoms::{
    BorrowedPredicateError, BorrowedPredicateReader, BoundAtomReader, BoundPredicateReader,
};
mod canonical;
pub use canonical::CanonicalKeyProjection;
pub mod compiled_rows;
mod conditions;
mod general;
pub use general::CompletedDelivery;
pub(in crate::simulation) use general::{FixedStageWorkspace, FrameArmWorkspace, StagedStep};
pub(super) mod observation;
mod origins;
mod root_loan;
pub use root_loan::{AdmittedRoot, SelectedInvariantFinding};
mod product_step;
pub use product_step::BoundProductStep;
mod scalar;
mod scratch;

use super::{
    native_ir::{
        NativeIrExportError, NativeModelIr, NativeParentOrdinal, NativeRank, NativeRowOrdinal,
    },
    walk::stop,
    ExpansionFailure, ModelKeyExpansionError, ModelSimState, ModelSystem, PackedLayout,
    PackedModelState, RowKeyExpansionError, BROKEN,
};
use crate::context::EvalContext;
use crate::simulation::reduction::SymmetryGroup;
use crate::simulation::runtime_contract::{
    ActionKernel, ActionOccurrence, BoundChoice, CheckedRowBuffer, ChoiceGroupEvent,
    ExpansionEvent, ExpansionScratch, ExpansionSummary, ObservationContext, OriginCustody,
    RetainedObservation, RetainedOriginPublisher, RetainedRowOrigins, RowLayoutErrorCode,
    RowUpdate, StepRef, SuccessorSink, TransitionLabel,
};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval_kernel::model_rows::{ModelRowArena, ModelRowId};
use fsl_eval_kernel::row_view::RowRef;
use ix_trace_rs::implements;
use std::sync::{
    atomic::{AtomicU16, AtomicU64, Ordering},
    Arc,
};

static NEXT_RELATION: AtomicU64 = AtomicU64::new(1);

fn next_binding() -> Option<u64> {
    NEXT_RELATION
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |v| v.checked_add(1))
        .ok()
}

fn issue_context<'a>(
    owner: &'a Arc<()>,
    binding: u64,
    parent: NativeParentOrdinal,
    row: RowRef<'a>,
    candidate_limit: u64,
) -> Result<ObservationContext<'a>, ExpansionFailure> {
    let visit = next_binding().ok_or_else(|| stop(BROKEN))?;
    Ok(ObservationContext {
        owner,
        initial: None,
        relation: Some((binding, parent, visit, row)),
        step: None,
        predicate: None,
        parent_origins: None,
        origin_custody: OriginCustody::Unbound,
        observations: &[],
        history: &[],
        clocks: &[],
        candidate_limit,
    })
}

/// A checked relation with a fixed universe and simultaneous row updates.
pub struct BorrowedRelation<'s, 'm> {
    system: &'s ModelSystem<'m>,
    layout: triomphe::Arc<PackedLayout>,
    canonical_key: super::packed::PreparedRowKey,
    general: general::PreparedActions<'s>,
    predicates: conditions::CurrentPredicates,
    root: PackedModelState,
    root_anchor: super::SelectedAnchor,
    root_origins: Option<fsl_semantics::model::object_environment::ReferenceOriginIndices>,
    root_source: super::sim_state::StateVersion,
    root_limits: filament_exact::ValueLimits,
    binding: u64,
    action_execution: AtomicU16,
}

impl<'m> ModelSystem<'m> {
    // A single staged base can vary its fields. Separate roots and a
    // domain generator can introduce other initial memberships.
    pub(in crate::simulation::model) fn single_initial_membership(&self) -> bool {
        !self.initial_domain && self.initial_base.len() == 1
    }

    /// Bind the selected invariant and every operation over the admitted row
    /// schema, choosing an implementation independently at each checked site.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn borrowed_relation<'s>(
        &'s self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        self.prepare_borrowed_relation(root, Some(invariant), ctx, true, false)
    }

    /// Prepare the same C3 relation with exact interpreted action frames.
    pub fn interpreted_borrowed_relation<'s>(
        &'s self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        self.prepare_borrowed_relation(root, Some(invariant), ctx, false, false)
    }

    /// Prepare an ordinary invariant on the exact checked relation when the
    /// native layout or provider declines it. The schema can carry both
    /// missing populations and relationship extents on every admitted root.
    #[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn residual_borrowed_relation<'s>(
        &'s self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<BorrowedRelation<'s, 'm>, ExpansionFailure> {
        let relation = self
            .prepare_borrowed_relation(root, Some(invariant), ctx, false, true)
            .map_err(|error| match error {
                NativeIrExportError::Model(error) | NativeIrExportError::Meter(error) => error,
                NativeIrExportError::Admission(
                    fsl_semantics::model::observation::AdmissionFailure::Stopped(stop),
                ) => stop.into(),
                NativeIrExportError::Admission(
                    fsl_semantics::model::observation::AdmissionFailure::Recorded(stop),
                ) => ExpansionFailure::Stopped(stop),
                _ => residual_unavailable(),
            })?
            .ok_or_else(residual_unavailable)?;
        if !relation.predicates.has_selected_invariant() {
            return Err(stop(BROKEN));
        }
        Ok(relation)
    }

    /// Prepare the shared row producer for a discrete property product.
    /// The checked state clauses remain available without a selected invariant.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn borrowed_product_relation<'s>(
        &'s self,
        root: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        self.prepare_borrowed_relation(root, None, ctx, true, false)
    }

    fn prepare_borrowed_relation<'s>(
        &'s self,
        root: &ModelSimState,
        invariant: Option<&str>,
        ctx: &mut EvalContext<'_>,
        compile_actions: bool,
        residual: bool,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        let supported = if invariant.is_some() && !residual {
            self.input().permits_untimed_native_invariant()
        } else {
            self.input().permits_untimed_row_product()
        };
        if !root.admitted_by(&self.observation_owner)
            || !supported
            || (invariant.is_some() && !residual && !self.member_bounds.is_empty())
            || (invariant.is_some() && !residual && !self.single_initial_membership())
            || invariant.is_some_and(|name| {
                (!residual && self.has_constraint(name))
                    || self
                        .clauses
                        .invariants
                        .iter()
                        .filter(|c| {
                            c.name == name
                                && (!residual
                                    || self.input().state_clauses[c.source_index].invariant)
                        })
                        .count()
                        != 1
            })
        {
            return Ok(None);
        }
        if invariant.is_some() {
            for clause in &self.clauses.invariants {
                self.check_package_context_population_bound(root, clause, ctx)
                    .map_err(NativeIrExportError::Model)?;
            }
        }
        let root_anchor = root
            .required_anchor()
            .map_err(NativeIrExportError::Model)?
            .clone();
        if root_anchor.kind != super::AnchorKind::Initialization {
            return Ok(None);
        }
        if compile_actions && invariant.is_some() {
            if let Some(extent) = root.state().extents.first() {
                let declaration = extent.relationship.clone();
                return Err(NativeIrExportError::Unsupported {
                    kind: super::native_ir::NativeIrUnsupported::RelationshipExtent,
                    locus: super::native_ir::NativeSourceLocus {
                        node: super::native_ir::NativeIrNodeIdentity::Declaration(
                            declaration.clone(),
                        ),
                        declaration,
                        artifact_id: None,
                        coordinates: None,
                    },
                });
            }
        }
        let layout = if residual {
            self.residual_packed_layout(ctx).map(Some)
        } else if invariant.is_none() {
            self.graph_packed_layout(ctx)
        } else {
            self.packed_layout(ctx)
        };
        let Some(layout) = layout.map_err(NativeIrExportError::Model)? else {
            return Ok(None);
        };
        let root_source = root.version();
        let root_origins = if layout.has_reference_fields() {
            origins::root_origins(self, root, ctx).map_err(NativeIrExportError::Model)?
        } else {
            None
        };
        let root = match layout.pack_borrowed_root(root, ctx) {
            Ok(root) => root,
            Err(error) if error.code == RowLayoutErrorCode::UnsupportedDomain => return Ok(None),
            Err(error) => return Err(NativeIrExportError::Model(observation::read_failure(error))),
        };
        // A package census bounds every later observation, including objects
        // created after initialization.
        if invariant.is_some()
            && !residual
            && (!self.single_initial_membership()
                || self.applications.values().flatten().any(|app| {
                    let effect = app.declaration.effect();
                    !effect.creates.is_empty()
                }))
        {
            for clause in &self.clauses.invariants {
                if !self
                    .within_package_context_bound(clause, ctx, |population| {
                        self.universes.get(population).map_or(0, |keys| keys.len())
                    })
                    .map_err(NativeIrExportError::Model)?
                {
                    return Ok(None);
                }
            }
        }

        let binding = next_binding().ok_or(NativeIrExportError::UnrepresentableLayout)?;
        let Some(general) = general::PreparedActions::prepare(self, &layout, ctx, compile_actions)?
        else {
            return Ok(None);
        };
        let predicates = conditions::CurrentPredicates::prepare(self, &layout, invariant, ctx)?;
        Ok(Some(BorrowedRelation {
            system: self,
            canonical_key: super::packed::PreparedRowKey::new(self, &layout, ctx)
                .map_err(NativeIrExportError::Model)?,
            layout,
            general,
            predicates,
            root_anchor,
            root_origins,
            root_source,
            root_limits: *ctx.bounds().limits(),
            root,
            binding,
            action_execution: AtomicU16::new(0),
        }))
    }
}

fn residual_unavailable() -> ExpansionFailure {
    stop(filament_semantic_value::catalog::CatalogCode::new(
        "unsupported_projection",
        "borrowed-relation",
    ))
}

impl<'s> BorrowedRelation<'s, '_> {
    /// Prepare requested invariant reads and the supported positions of the
    /// same relation using the checked first root already held by discovery.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn prepare_invariant(
        &mut self,
        first_root: &ModelSimState,
        eval: &mut EvalContext<'_>,
        meter: &mut dyn super::NativeKernelPreparationMeter,
    ) -> Result<Option<compiled_rows::RowCoverage>, super::FusedPrepareError> {
        self.prepare_invariant_positions(first_root, eval, meter, false)
    }

    /// Prepare staged fixed-stride position delivery for the selected invariant.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    pub fn prepare_fixed_stride(
        &mut self,
        first_root: &ModelSimState,
        eval: &mut EvalContext<'_>,
        meter: &mut dyn super::NativeKernelPreparationMeter,
    ) -> Result<Option<compiled_rows::RowCoverage>, super::FusedPrepareError> {
        self.prepare_invariant_positions(first_root, eval, meter, true)
    }

    fn prepare_invariant_positions(
        &mut self,
        first_root: &ModelSimState,
        eval: &mut EvalContext<'_>,
        meter: &mut dyn super::NativeKernelPreparationMeter,
        force_stride: bool,
    ) -> Result<Option<compiled_rows::RowCoverage>, super::FusedPrepareError> {
        use super::{
            native_scalar::check_fused_preparation, FusedPrepareError, NativeModelPreparationError,
        };
        let broken = || FusedPrepareError::Binding(stop(BROKEN).into());
        if !self.predicates.has_selected_invariant()
            || !first_root.admitted_by(&self.system.observation_owner)
            || !self.root_source.matches(first_root)
        {
            return Err(broken());
        }
        let coverage = self.compile(meter).map_err(|error| {
            FusedPrepareError::Preparation(NativeModelPreparationError::Compile(error))
        })?;
        let root = self.root.row_view().map_err(|_| broken())?;
        if root.bytes().is_empty() {
            return Ok(coverage);
        }
        let Some(provider) = self.system.prepare_packed_provider(eval, meter)? else {
            return Ok(coverage);
        };
        let fixed = force_stride || root.bytes().len() != 8;
        let plan = if fixed {
            provider.fixed_position_plan(self.system, root.bytes(), eval)
        } else {
            let word = u64::from_le_bytes(root.bytes().try_into().map_err(|_| broken())?);
            provider.scalar_plan(self.system, word, eval)
        };
        check_fused_preparation(meter)?;
        let Some(plan) = plan.map_err(FusedPrepareError::Binding)? else {
            return Ok(coverage);
        };
        if fixed {
            if plan.fixed_root() != Some(root.bytes()) {
                return Err(broken());
            }
        } else if plan.root().to_le_bytes().as_slice() != root.bytes() {
            return Err(broken());
        }
        if plan.position_executor().is_none() {
            return Ok(coverage);
        }
        let model = &provider.model;
        if !self.system.native_scalar_matches(model) {
            return Err(broken());
        }
        let preparation_stopped = |_| {
            FusedPrepareError::Preparation(NativeModelPreparationError::Compile(
                super::NativeKernelCompileError::PreparationStopped,
            ))
        };
        for _ in 0..plan.action_count() {
            meter.visit().map_err(preparation_stopped)?;
        }
        scalar::verify_action_order(self.system, model, plan.as_ref(), eval, true)
            .map_err(FusedPrepareError::Binding)?;
        let Some(positions) = self
            .general
            .bind_packed_positions(plan, model, self.system, &self.layout, eval)
            .map_err(FusedPrepareError::Binding)?
        else {
            return Ok(coverage);
        };
        if !ModelSystem::retain_fused_plan(positions.plan.as_ref(), meter)? {
            return Ok(coverage);
        }
        meter
            .retain_code(positions.retained_table_bytes().ok_or_else(broken)?)
            .map_err(preparation_stopped)?;
        check_fused_preparation(meter)?;
        let ready = (positions.plan.action_count(), positions.plan.key_bits());
        self.general.install_packed_positions(positions);
        if let Some(probe) = self.system.input().native_probe() {
            probe.scalar_ready(ready.0, ready.1);
        }
        Ok(coverage)
    }
}

impl BorrowedRelation<'_, '_> {
    fn checked_observation_row<'a>(
        &self,
        context: &ObservationContext<'a>,
    ) -> Result<RowRef<'a>, ExpansionFailure> {
        if context.relation_key() != Some(self.discovery_key())
            || !Arc::ptr_eq(context.owner, &self.system.observation_owner)
            || !context.clocks.is_empty()
        {
            return Err(stop(BROKEN));
        }
        let row = context.current_state().ok_or_else(|| stop(BROKEN))?;
        if !self.admits_row(row) {
            return Err(stop(BROKEN));
        }
        if let Some(step) = context.binding() {
            let (binding, parent, visit, expected) =
                context.relation.ok_or_else(|| stop(BROKEN))?;
            if binding != self.binding
                || !step.is_successor_of(self.discovery_key(), expected, parent)
                || !step.occurrence.issued_for(visit)
                || !std::ptr::eq(step.parent.bytes(), expected.bytes())
            {
                return Err(stop(BROKEN));
            }
        }
        Ok(row)
    }

    /// The immutable packed layout used by this prepared relation.
    pub fn packed_layout(&self) -> &triomphe::Arc<PackedLayout> {
        &self.layout
    }

    /// The original prepared relation's opaque discovery authority.
    pub fn discovery_key(&self) -> crate::simulation::runtime_contract::BorrowedRelationKey {
        crate::simulation::runtime_contract::BorrowedRelationKey(self.binding)
    }

    /// Lend the checked root without materializing another model state.
    pub fn root(&self) -> &PackedModelState {
        &self.root
    }

    /// Bind a discovered parent to this relation and its original search bound.
    pub fn context<'a>(
        &'a self,
        parent: NativeParentOrdinal,
        row: RowRef<'a>,
    ) -> Result<ObservationContext<'a>, ExpansionFailure> {
        if !self.admits_row(row) {
            return Err(stop(BROKEN));
        }
        let mut context = issue_context(
            &self.system.observation_owner,
            self.binding,
            parent,
            row,
            self.system.native_candidate_meter().limit(),
        )?;
        if self.root_origins.is_some()
            && self
                .root
                .row_view()
                .is_ok_and(|root| std::ptr::eq(root.bytes(), row.bytes()) && root == row)
        {
            context.parent_origins = self.root_origins.as_ref();
        }
        Ok(context)
    }

    /// Open this relation's own retained row and original origin custody for a
    /// new discovery occurrence.
    pub fn retained_context<'a>(
        &'a self,
        parent: NativeParentOrdinal,
        observation: &'a RetainedObservation,
    ) -> Result<ObservationContext<'a>, ExpansionFailure> {
        if observation.relation != self.discovery_key() {
            return Err(stop(BROKEN));
        }
        let mut context = self.context(
            parent,
            observation.row().map_err(observation::read_failure)?,
        )?;
        context.parent_origins = observation.origins.as_ref();
        Ok(context)
    }

    /// Create the private origin publisher for one C2 graph store.
    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub fn graph_origin_publisher(&self) -> Option<RetainedOriginPublisher> {
        self.layout
            .has_reference_fields()
            .then(|| RetainedOriginPublisher::new(self.discovery_key()))
    }

    /// Reopen a committed row with the origin custody issued for this
    /// relation and discovery ordinal. The arena lends the authenticated row.
    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub fn context_with_bound_origins<'a>(
        &'a self,
        ordinal: NativeParentOrdinal,
        arena: &'a ModelRowArena,
        row: ModelRowId,
        origins: &'a RetainedRowOrigins,
        publisher: &RetainedOriginPublisher,
    ) -> Result<ObservationContext<'a>, RowKeyExpansionError> {
        if !publisher
            .owned_admission(self.discovery_key(), row, ordinal, origins)
            .is_some_and(|admission| arena.certifies(admission))
        {
            return Err(stop(BROKEN).into());
        }
        let row = arena.row(row).map_err(|_| stop(BROKEN))?;
        if !row.issued_by_layout() || !self.admits_row(row) {
            return Err(stop(BROKEN).into());
        }
        let mut context = issue_context(
            &self.system.observation_owner,
            self.binding,
            ordinal,
            row,
            self.system.native_candidate_meter().limit(),
        )?;
        context.parent_origins = origins.origins.as_deref();
        context.origin_custody = OriginCustody::Committed(origins);
        Ok(context)
    }

    /// Build a scoped parent context for a consumer holding legacy origin
    /// custody. Use `context_with_bound_origins` for origin-sensitive graph
    /// reads.
    pub fn context_with_origins<'a>(
        &'a self,
        parent: NativeParentOrdinal,
        row: RowRef<'a>,
        origins: &'a RetainedRowOrigins,
    ) -> Result<ObservationContext<'a>, RowKeyExpansionError> {
        if origins.relation != self.discovery_key()
            || origins.committed.is_some()
            || !self.admits_row(row)
        {
            return Err(stop(BROKEN).into());
        }
        let mut context = issue_context(
            &self.system.observation_owner,
            self.binding,
            parent,
            row,
            self.system.native_candidate_meter().limit(),
        )
        .map_err(RowKeyExpansionError::from)?;
        context.parent_origins = origins.origins.as_deref();
        Ok(context)
    }
}

impl ActionKernel for BorrowedRelation<'_, '_> {
    #[implements("FR-1097-AC-9")]
    fn expand<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
    ) -> Result<ExpansionSummary, S::Error> {
        self.visit_general(
            parent,
            context,
            eval,
            scratch,
            sink,
            super::walk::ResultPolicy::FirstResult,
        )
    }
}

impl BorrowedRelation<'_, '_> {
    /// Bind one producer-issued step to its exact transition payload and
    /// producer-packed canonical C1 row. C3 materializes and canonicalises
    /// this occurrence's sealed post once under the selected symmetry group;
    /// no successor traversal is repeated.
    pub fn bind_product_step<'step>(
        &self,
        context: &ObservationContext<'step>,
        step: StepRef<'step>,
        symmetry: &SymmetryGroup,
        eval: &mut EvalContext<'_>,
    ) -> Result<BoundProductStep<'step>, ExpansionFailure> {
        if !step.is_successor_of_context(context) {
            return Err(stop(BROKEN));
        }
        let (_, parent, _, _) = context.relation.ok_or_else(|| stop(BROKEN))?;
        let successor = self.step_observation_context(parent, step)?;
        self.with_materialized_observation(&successor, eval, |post, eval| {
            let (canonical_state, permutation) =
                self.system
                    .canonicalise(post, symmetry, eval.bounds(), eval.builder())?;
            let transition = product_transition(self.system, step, eval)?;
            let result = step
                .exact_result
                .map(|value| super::frames::text_of(value, self.system.typing()))
                .transpose()?;
            let packed = self
                .layout
                .pack_borrowed_root(&canonical_state, eval)
                .map_err(|error| match error.code {
                    RowLayoutErrorCode::Stopped => error
                        .stop
                        .map(ExpansionFailure::from_stop)
                        .unwrap_or_else(|| stop(BROKEN)),
                    RowLayoutErrorCode::Allocation => {
                        ExpansionFailure::allocation(step.post_state().bytes().len())
                    }
                    _ => stop(BROKEN),
                })?;
            Ok(BoundProductStep::new(
                step,
                packed,
                canonical_state,
                permutation,
                transition,
                result,
            ))
        })
    }

    /// Lend every accepted result occurrence of each candidate frame.
    /// The supplied parent visit remains the authority for every step.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn expand_all_results<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
    ) -> Result<ExpansionSummary, S::Error> {
        self.visit_general(
            parent,
            context,
            eval,
            scratch,
            sink,
            super::walk::ResultPolicy::AllResults,
        )
    }

    /// Offer legal alternatives in FR-120 order.
    /// The caller can use ChoiceSource over the applicable workload weights.
    #[implements("FR-1097-AC-9")]
    pub fn visit_choices<'a>(
        &self,
        context: &ObservationContext<'a>,
        eval: &mut EvalContext<'_>,
        mut offer: impl FnMut(
            &filament_checked::key::DeclarationKey,
            BoundChoice<'a>,
        ) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        self.visit_choice_groups(context, eval, |event, _| {
            if let ChoiceGroupEvent::Complete(group) = event {
                for choice in group.alternatives() {
                    offer(group.operation(), choice.clone())?;
                }
            }
            Ok(())
        })
    }

    /// Complete parent preflight and visit ordered invocation groups, including
    /// groups with no legal alternative. The caller can draw from each group
    /// using the same recorded or seeded choice source as ordinary replay.
    #[implements("FR-1097-AC-9")]
    pub fn visit_choice_groups<'a>(
        &self,
        context: &ObservationContext<'a>,
        eval: &mut EvalContext<'_>,
        offer: impl FnMut(
            ChoiceGroupEvent<'_, 'a>,
            &mut EvalContext<'_>,
        ) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        self.visit_general_choice_groups(context, eval, offer)
    }

    /// Execute one selected legal choice against its original parent visit.
    #[implements("FR-1097-AC-9")]
    pub fn execute_choice<S: SuccessorSink>(
        &self,
        choice: BoundChoice<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
    ) -> Result<ExpansionSummary, S::Error> {
        let (binding, parent, visit, row) = context.relation.ok_or_else(|| stop(BROKEN))?;
        let index = choice
            .occurrence
            .position_in(binding, parent)
            .ok_or_else(|| stop(BROKEN))?;
        if binding != self.binding
            || !Arc::ptr_eq(context.owner, &self.system.observation_owner)
            || !choice.occurrence.issued_for(visit)
            || !std::ptr::eq(row.bytes(), choice.parent.bytes())
        {
            return Err(stop(BROKEN).into());
        }
        if let Some(prepared) = choice.prepared {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            if !prepared.same_selection(choice.occurrence, eval) {
                return Err(stop(BROKEN).into());
            }
            sink.preflight_complete(eval)?;
            StagedStep::publish(&prepared, self, row, context, eval, sink)?;
            return Ok(ExpansionSummary {
                #[cfg(feature = "engine-probe")]
                binding_positions: 1,
                candidates: 1,
                enabled: true,
                finding: false,
            });
        }
        if choice.occurrence.result_rank() != NativeRank::Absent {
            return Err(stop(BROKEN).into());
        }
        self.execute_streamed_choice(row, context, eval, scratch, sink, index)
    }

    /// Resolve one retained transition without enumerating the source parent again.
    pub fn retained_label(
        &self,
        occurrence: ActionOccurrence,
        parent: NativeParentOrdinal,
        ctx: &EvalContext<'_>,
    ) -> Result<super::NativeScalarAction, ModelKeyExpansionError> {
        let index = occurrence
            .position_in(self.binding, parent)
            .ok_or_else(|| stop(BROKEN))?;
        self.general.label(self.system, index, ctx)
    }

    /// Reopen a retained action label under its original parent row and
    /// ordinal. This reads the checked binding without executing its frame.
    #[implements("FR-1097-AC-9")]
    pub fn retained_label_at(
        &self,
        occurrence: ActionOccurrence,
        parent: NativeParentOrdinal,
        row: RowRef<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<super::NativeScalarAction, ModelKeyExpansionError> {
        if !row.issued_by_layout() || !self.admits_row(row) {
            return Err(stop(BROKEN).into());
        }
        let index = occurrence
            .position_in(self.binding, parent)
            .ok_or_else(|| stop(BROKEN))?;
        self.general
            .label_at(self.system, &self.layout, row, index, ctx)
    }
}

fn product_transition(
    system: &ModelSystem<'_>,
    step: StepRef<'_>,
    eval: &EvalContext<'_>,
) -> Result<ModelTransition, ExpansionFailure> {
    let operation = super::frames::judge::operation_identity_text(step.operation())?;
    let receiver = step
        .receiver()
        .map(|reference| {
            super::encode::bounded::reference_text(reference, system.identity_limits(), eval)
        })
        .transpose()
        .map_err(|error| expansion_from_model_key(error.into()))?;
    let arguments = step
        .exact_arguments
        .iter()
        .map(|(_, value)| super::frames::text_of(value, system.typing()))
        .collect::<Result<Vec<_>, _>>()?;
    ModelTransition::new(operation, receiver, arguments, super::frames::text_limits()).map_err(
        |error| {
            expansion_from_model_key(super::ModelKeyExpansionError::Key(
                super::ModelKeyError::Transition(error),
            ))
        },
    )
}

fn expansion_from_model_key(error: super::ModelKeyExpansionError) -> ExpansionFailure {
    match error {
        super::ModelKeyExpansionError::Expansion(stop) => stop,
        super::ModelKeyExpansionError::Key(super::ModelKeyError::Stopped(stop)) => {
            ExpansionFailure::Stopped(stop)
        }
        super::ModelKeyExpansionError::Key(_) => stop(BROKEN),
    }
}

fn checked_write_sequence<'a>(
    layout: &PackedLayout,
    parent: RowRef<'_>,
    effects: impl Iterator<Item = RowUpdate<'a>> + Clone,
    effect_count: usize,
    out: &mut CheckedRowBuffer,
    eval: &EvalContext<'_>,
) -> Result<(), ExpansionFailure> {
    layout
        .apply_update_sequence(parent, effects, effect_count, out, eval)
        .map_err(|error| match error.code {
            RowLayoutErrorCode::Stopped => error
                .stop
                .map(ExpansionFailure::from_stop)
                .unwrap_or_else(|| stop(BROKEN)),
            RowLayoutErrorCode::Allocation => ExpansionFailure::allocation(parent.bytes().len()),
            _ => eval
                .bounds()
                .poll()
                .err()
                .map(ExpansionFailure::from_stop)
                .unwrap_or_else(|| stop(BROKEN)),
        })
}
