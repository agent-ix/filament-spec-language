// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actions on checked borrowed rows. The prepared relation owns
//! the receiver, field bindings, and the meaning of each candidate index.

mod atoms;
mod bind;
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
mod membership;
pub(super) mod observation;
mod origins;
mod results;
mod root_loan;
pub use root_loan::{AdmittedRoot, SelectedInvariantFinding};
mod scalar;
pub use scalar::NativeScalarRelation;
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
use crate::simulation::runtime_contract::{
    ActionKernel, ActionOccurrence, BoundChoice, CheckedRowBuffer, ChoiceGroupEvent,
    ExpansionEvent, ExpansionScratch, ExpansionSummary, ObservationContext, ObservationPhase,
    OriginCustody, RetainedObservation, RetainedRowOrigins, RowLayoutErrorCode, RowUpdate, StepRef,
    SuccessorSink, TransitionLabel,
};
use fsl_eval_kernel::model_rows::{ModelRowArena, ModelRowId};
use fsl_eval_kernel::row_view::RowRef;
use ix_trace_rs::implements;
use std::sync::{
    atomic::{AtomicU64, AtomicU8, Ordering},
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
    selected_invariant: Option<&'s str>,
    root: PackedModelState,
    root_anchor: super::SelectedAnchor,
    root_origins: Option<fsl_semantics::model::object_environment::ReferenceOriginIndices>,
    root_source: super::sim_state::StateVersion,
    root_limits: filament_exact::ValueLimits,
    binding: u64,
    action_execution: AtomicU8,
}

impl<'m> ModelSystem<'m> {
    /// Bind the selected invariant and every operation over the admitted row
    /// schema, choosing an implementation independently at each checked site.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn borrowed_relation<'s>(
        &'s self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        self.prepare_borrowed_relation(root, Some(invariant), ctx, true)
    }

    /// Prepare the same C3 relation with exact interpreted action frames.
    pub fn interpreted_borrowed_relation<'s>(
        &'s self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        self.prepare_borrowed_relation(root, Some(invariant), ctx, false)
    }

    /// Prepare the shared row producer for a discrete property product.
    /// The checked state clauses remain available without a selected invariant.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn borrowed_product_relation<'s>(
        &'s self,
        root: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        self.prepare_borrowed_relation(root, None, ctx, true)
    }

    fn prepare_borrowed_relation<'s>(
        &'s self,
        root: &ModelSimState,
        invariant: Option<&str>,
        ctx: &mut EvalContext<'_>,
        compile_actions: bool,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        let supported = if invariant.is_some() {
            self.input().permits_untimed_native_invariant()
        } else {
            self.input().permits_untimed_row_product()
        };
        if !root.admitted_by(&self.observation_owner)
            || !supported
            || (invariant.is_some() && !self.member_bounds.is_empty())
            || invariant.is_some_and(|name| {
                self.has_constraint(name)
                    || self
                        .clauses
                        .invariants
                        .iter()
                        .filter(|c| c.name == name)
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
        let layout = if invariant.is_none() {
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
        let selected_invariant = invariant
            .and_then(|name| self.scalar_invariant(name))
            .map(|(_, claim)| claim.name.as_str());
        Ok(Some(BorrowedRelation {
            system: self,
            canonical_key: super::packed::PreparedRowKey::new(self, &layout, ctx)
                .map_err(NativeIrExportError::Model)?,
            layout,
            general,
            predicates,
            selected_invariant,
            root_anchor,
            root_origins,
            root_source,
            root_limits: *ctx.bounds().limits(),
            root,
            binding,
            action_execution: AtomicU8::new(0),
        }))
    }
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
        let invariant = self.selected_invariant.ok_or_else(broken)?;
        if !first_root.admitted_by(&self.system.observation_owner)
            || !self.root_source.matches(first_root)
        {
            return Err(broken());
        }
        let coverage = self.compile(meter).map_err(|error| {
            FusedPrepareError::Preparation(NativeModelPreparationError::Compile(error))
        })?;
        if !self
            .system
            .prepare_packed_provider(first_root, invariant, eval, meter)?
        {
            return Ok(coverage);
        }
        let root = self.root.row_view().map_err(|_| broken())?;
        let fixed = force_stride || root.bytes().len() != 8;
        let plan = if fixed {
            self.system
                .prepare_fixed_position_plan(first_root, root.bytes(), invariant, eval)
        } else {
            self.system
                .prepare_scalar_plan(first_root, invariant, eval, true)
        };
        check_fused_preparation(meter)?;
        let Some(plan) = plan.map_err(FusedPrepareError::Binding)? else {
            return Ok(coverage);
        };
        if plan.position_executor().is_none() {
            return Ok(coverage);
        }
        if !fixed && root.bytes() != plan.root().to_le_bytes() {
            return Err(broken());
        }
        let model = &self
            .system
            .native_successors
            .get()
            .ok_or_else(broken)?
            .model;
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
        self.general.install_packed_positions(positions);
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
        if (self.layout.has_reference_fields() || self.root_origins.is_some())
            && self
                .root
                .row_view()
                .is_ok_and(|root| std::ptr::eq(root.bytes(), row.bytes()) && root == row)
        {
            context.parent_origins = self.root_origins.as_ref();
            context.origin_custody = OriginCustody::Original;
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
        context.origin_custody = if observation.authenticated_origins {
            OriginCustody::Original
        } else {
            OriginCustody::Unbound
        };
        Ok(context)
    }

    /// Retain the original root origins for a committed C1 row and its
    /// discovery ordinal. The committed row must equal the producer loan.
    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub fn retain_root_origins(
        &self,
        root: &AdmittedRoot<'_>,
        arena: &ModelRowArena,
        row: ModelRowId,
        ordinal: NativeParentOrdinal,
    ) -> Result<RetainedRowOrigins, RowKeyExpansionError> {
        if root.discovery_key() != self.discovery_key() {
            return Err(stop(BROKEN).into());
        }
        self.check_committed_origin_row(root.row(), arena, row)?;
        let mut origins = root.retain_origins();
        origins.committed = Some((row, ordinal));
        Ok(origins)
    }

    /// Retain an issued successor's origins for a committed C1 row and its
    /// discovery ordinal. Origin-sensitive successors need authenticated
    /// parent custody at issuance.
    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub fn retain_step_origins(
        &self,
        step: StepRef<'_>,
        arena: &ModelRowArena,
        row: ModelRowId,
        ordinal: NativeParentOrdinal,
    ) -> Result<RetainedRowOrigins, RowKeyExpansionError> {
        if !step.authenticated_origins
            && (self.layout.has_reference_fields()
                || step.parent_origins.is_some()
                || step.origins.is_some())
        {
            return Err(stop(BROKEN).into());
        }
        self.check_committed_origin_row(step.post_state(), arena, row)?;
        let mut origins = step.retain_origins()?;
        if origins.relation != self.discovery_key() {
            return Err(stop(BROKEN).into());
        }
        origins.committed = Some((row, ordinal));
        Ok(origins)
    }

    fn check_committed_origin_row(
        &self,
        source: RowRef<'_>,
        arena: &ModelRowArena,
        row: ModelRowId,
    ) -> Result<(), RowKeyExpansionError> {
        let committed = arena.row(row).map_err(|_| stop(BROKEN))?;
        if !source.issued_by_layout()
            || !committed.issued_by_layout()
            || !self
                .layout
                .equivalent_rows(source, &self.layout, committed)?
        {
            return Err(stop(BROKEN).into());
        }
        Ok(())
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
    ) -> Result<ObservationContext<'a>, RowKeyExpansionError> {
        if origins.relation != self.discovery_key() || origins.committed != Some((row, ordinal)) {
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

    /// Retain a committed parent's origins for a synthetic alias of that
    /// same row. The alias gets its own discovery ordinal.
    #[implements("FR-1097-AC-10")]
    pub fn retain_alias_origins(
        &self,
        source: &ObservationContext<'_>,
        ordinal: NativeParentOrdinal,
    ) -> Result<RetainedRowOrigins, RowKeyExpansionError> {
        let OriginCustody::Committed(origins) = source.origin_custody else {
            return Err(stop(BROKEN).into());
        };
        let Some((row, source_ordinal)) = origins.committed else {
            return Err(stop(BROKEN).into());
        };
        if source.phase() != ObservationPhase::Parent
            || source.relation.map(|(_, parent, ..)| parent) != Some(source_ordinal)
            || origins.relation != self.discovery_key()
            || ordinal == source_ordinal
        {
            return Err(stop(BROKEN).into());
        }
        self.checked_observation_row(source)?;
        let mut alias = origins.clone();
        alias.committed = Some((row, ordinal));
        Ok(alias)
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
}

impl bind::Action {
    fn field_updates<'a>(
        &'a self,
        model: &'a NativeModelIr,
        results: &[i128],
        values: &'a mut Vec<filament_exact::FieldValue>,
    ) -> Result<FieldUpdates<'a>, ExpansionFailure> {
        let object = &model.layout.objects[self.object];
        values.clear();
        values.try_reserve(results.len()).map_err(|_| {
            ExpansionFailure::allocation(
                results
                    .len()
                    .saturating_mul(std::mem::size_of::<filament_exact::FieldValue>()),
            )
        })?;
        for (assignment, &result) in self.writes.iter().zip(results) {
            values.push(
                assignment
                    .domain
                    .field_value(result, &object.variants[0].fields[assignment.field].domain)?,
            );
        }
        self.prepared_updates(model, values)
    }

    fn prepared_updates<'a>(
        &'a self,
        model: &'a NativeModelIr,
        values: &'a [filament_exact::FieldValue],
    ) -> Result<FieldUpdates<'a>, ExpansionFailure> {
        let object = &model.layout.objects[self.object];
        let receiver = &model.layout.references[self.reference].reference;
        let updates = self
            .writes
            .iter()
            .zip(values.iter())
            .map(move |(assignment, value)| RowUpdate::Field {
                population: &object.identity.population,
                object: receiver,
                field: &object.variants[0].fields[assignment.field].declaration,
                value,
            });
        FieldUpdates::collect(updates)
    }
}

enum FieldUpdates<'a> {
    Inline([RowUpdate<'a>; 4], usize),
    Owned(Vec<RowUpdate<'a>>),
}

impl<'a> FieldUpdates<'a> {
    fn collect(
        mut updates: impl ExactSizeIterator<Item = RowUpdate<'a>>,
    ) -> Result<Self, ExpansionFailure> {
        let count = updates.len();
        if (1..=4).contains(&count) {
            let mut inline = [updates.next().ok_or_else(|| stop(BROKEN))?; 4];
            for (slot, update) in inline[1..].iter_mut().zip(updates) {
                *slot = update;
            }
            return Ok(Self::Inline(inline, count));
        }
        let mut owned = Vec::new();
        owned.try_reserve_exact(count).map_err(|_| {
            ExpansionFailure::allocation(count.saturating_mul(std::mem::size_of::<RowUpdate<'_>>()))
        })?;
        owned.extend(updates);
        Ok(Self::Owned(owned))
    }

    fn as_slice(&self) -> &[RowUpdate<'a>] {
        match self {
            Self::Inline(rows, count) => &rows[..*count],
            Self::Owned(rows) => rows,
        }
    }
}

fn checked_write(
    layout: &PackedLayout,
    parent: RowRef<'_>,
    effects: &[RowUpdate<'_>],
    out: &mut CheckedRowBuffer,
    eval: &EvalContext<'_>,
) -> Result<(), ExpansionFailure> {
    checked_write_sequence(
        layout,
        parent,
        effects.iter().copied(),
        effects.len(),
        out,
        eval,
    )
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
