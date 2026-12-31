// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actions on checked borrowed rows. The prepared relation owns
//! the receiver, field bindings, and the meaning of each candidate index.

mod bind;
mod canonical;
pub use canonical::CanonicalKeyProjection;
pub mod compiled_rows;
mod conditions;
mod general;
pub(in crate::simulation) use general::StagedStep;
mod membership;
mod observation;
mod ordered;
mod ordered_runs;
mod origins;
mod results;
mod root_loan;
pub use root_loan::AdmittedRoot;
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
    ActionKernel, ActionOccurrence, BoundChoice, BoundChoiceGroup, ChoiceGroupEvent,
    ExpansionEvent, ExpansionScratch, ExpansionSummary, ObservationContext, RetainedObservation,
    RowLayoutErrorCode, RowUpdate, StepRef, SuccessorSink, TransitionLabel,
};
use bind::Evaluation;
use fsl_eval_kernel::row_view::RowRef;
use ix_trace_rs::implements;
use std::sync::{
    atomic::{AtomicU64, Ordering},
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
        relation: Some((binding, parent, visit, row)),
        step: None,
        predicate: None,
        parent_origins: None,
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
    optimized: Option<OptimizedRelation<'s, 'm>>,
    general: Option<general::PreparedActions<'s>>,
    predicates: conditions::CurrentPredicates,
    root: PackedModelState,
    root_anchor: super::SelectedAnchor,
    root_origins: Option<fsl_semantics::model::object_environment::ReferenceOriginIndices>,
    root_source: super::sim_state::StateVersion,
    root_limits: filament_exact::ValueLimits,
    binding: u64,
}

struct OptimizedRelation<'s, 'm> {
    system: &'s ModelSystem<'m>,
    layout: triomphe::Arc<PackedLayout>,
    model: Arc<NativeModelIr>,
    compiled: Option<compiled_rows::NativeCompiledRows>,
    plan: bind::Plan,
    /// Only a proven common membership may be reused across the stream.
    fixed_receivers: Option<u64>,
    binding: u64,
}

impl<'m> ModelSystem<'m> {
    /// Bind the selected invariant and every operation. Decline the entire
    /// route before search if even one legal assignment cannot be represented.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn borrowed_relation<'s>(
        &'s self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        self.prepare_borrowed_relation(root, invariant, ctx, false)
    }

    /// Prepare the same C3 relation with compiled frame programs and the
    /// checked predicate evaluator. This entry does not select a search route.
    ///
    /// The producer binds finite typed invocation arguments, receiver and
    /// membership effects, and the writable C1 field domains. Finite domains
    /// include Boolean, bounded integer, enum, reference, optional, record,
    /// tuple, union, bounded collection and bounded map values, and all
    /// Binary64 bit patterns. Results use the ordinary typed order over a
    /// finite domain or checked finite result constants.
    ///
    /// The guarded frame program resolves total assignments over supported
    /// checked atoms. The checked evaluator handles other expressions,
    /// including partial guards and postconditions, against the borrowed
    /// predecessor and candidate rows. Candidate positions and origin
    /// custody are retained through canonical C3 emission.
    ///
    /// `RequiresExplicitBound` identifies an unrepresentable invocation or a
    /// write without a finite domain. Binary32 and Decimal writes without a
    /// finite domain refuse with `Binary32` and `ValueShape`, respectively.
    /// Write refusals identify the checked field in its operation. A result
    /// without a supported finite domain or checked constants refuses with
    /// `OperationResult` at the operation. `ProbabilisticEffect` identifies
    /// the operation and `RelationshipExtent` identifies the relationship.
    /// The same C1 layout eligibility and original evaluation stops apply.
    #[implements("FR-1070-AC-1", "FR-1070-AC-5", "FR-1097-AC-9")]
    pub fn borrowed_relation_with_lowered_actions<'s>(
        &'s self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        self.prepare_borrowed_relation(root, invariant, ctx, true)
    }

    fn prepare_borrowed_relation<'s>(
        &'s self,
        root: &ModelSimState,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
        lower_actions: bool,
    ) -> Result<Option<BorrowedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        if self.has_constraint(invariant)
            || !root.admitted_by(&self.observation_owner)
            || !self.input().permits_untimed_native_invariant()
            || !self.member_bounds.is_empty()
            || self
                .clauses
                .invariants
                .iter()
                .filter(|c| c.name == invariant)
                .count()
                != 1
        {
            return Ok(None);
        }
        for clause in &self.clauses.invariants {
            self.check_package_context_population_bound(root, clause, ctx)
                .map_err(NativeIrExportError::Model)?;
        }
        let root_anchor = root
            .required_anchor()
            .map_err(NativeIrExportError::Model)?
            .clone();
        if root_anchor.kind != super::AnchorKind::Initialization {
            return Ok(None);
        }
        if lower_actions {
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
        let Some(layout) = self
            .packed_layout(ctx)
            .map_err(NativeIrExportError::Model)?
        else {
            return Ok(None);
        };
        let root_source = root.version();
        let root_origins = if layout.has_reference_fields() {
            origins::root_origins(self, root, ctx).map_err(NativeIrExportError::Model)?
        } else {
            None
        };
        let root = match layout.pack_borrowed_root(root, ctx.bounds()) {
            Ok(root) => root,
            Err(error) if error.code == RowLayoutErrorCode::UnsupportedDomain => return Ok(None),
            Err(error) => return Err(NativeIrExportError::Model(observation::read_failure(error))),
        };
        // A package census bounds every later observation, including objects
        // created after initialization.
        if !self.single_initial_membership()
            || self.applications.values().flatten().any(|app| {
                let effect = app.declaration.effect();
                !effect.creates.is_empty()
            })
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
        let optimized = if lower_actions {
            None
        } else {
            self.optimized_borrowed_relation(&layout, &root, binding, ctx)?
        };
        let general = if optimized.is_some() {
            None
        } else {
            let Some(mut actions) = general::PreparedActions::prepare(
                self,
                &layout,
                &root,
                invariant,
                ctx,
                lower_actions,
            )?
            else {
                return Ok(None);
            };
            if lower_actions {
                actions.lower_frames(self, &layout, ctx)?;
            }
            Some(actions)
        };
        let predicates = conditions::CurrentPredicates::prepare(
            self,
            &layout,
            optimized.as_ref().map(|relation| relation.model.as_ref()),
            optimized.as_ref().map(|relation| &relation.plan),
            invariant,
            ctx,
        )
        .map_err(NativeIrExportError::Model)?;
        Ok(Some(BorrowedRelation {
            system: self,
            canonical_key: super::packed::PreparedRowKey::new(self, &layout, ctx)
                .map_err(NativeIrExportError::Model)?,
            layout,
            optimized,
            general,
            predicates,
            root_anchor,
            root_origins,
            root_source,
            root_limits: *ctx.bounds().limits(),
            root,
            binding,
        }))
    }

    fn optimized_borrowed_relation<'s>(
        &'s self,
        layout: &triomphe::Arc<PackedLayout>,
        root: &PackedModelState,
        binding: u64,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<OptimizedRelation<'s, 'm>>, NativeIrExportError<ExpansionFailure>> {
        if self.universes.len() != 1 {
            return Ok(None);
        }
        let mut domains = super::native_export::ResultDomains::new();
        let model = match self.export_relation(
            ctx,
            &mut || ctx.bounds().poll().map_err(ExpansionFailure::from_stop),
            Some(&mut domains),
        ) {
            Ok(Some(model)) => model,
            Ok(None) | Err(NativeIrExportError::Unsupported { .. }) => return Ok(None),
            Err(error) => return Err(error),
        };
        let Some(mut plan) = bind::Plan::bind(&model, layout, &domains, ctx.bounds())
            .map_err(NativeIrExportError::Model)?
        else {
            return Ok(None);
        };
        if !self
            .prepare_membership(&model, &mut plan, ctx)
            .map_err(NativeIrExportError::Model)?
        {
            return Ok(None);
        };
        if !self.native_actions_match(&model, Some(&domains)) {
            return Ok(None);
        }
        // Never specialize subsequent roots to the first root's occupied
        // slots. C1 checks each original state as the explorer supplies it.
        let fixed_receivers = if !self.single_initial_membership()
            || plan
                .actions
                .iter()
                .any(|action| action.membership.is_some())
        {
            None
        } else {
            let mask = root
                .with_row_view(|row| plan.live_mask(row))
                .map_err(|_| NativeIrExportError::Model(stop(BROKEN)))?
                .map_err(NativeIrExportError::Model)?;
            // A predicate specialized over every initial member cannot bind
            // against a different sparse root supplied by the caller.
            if mask.count_ones() as usize != model.layout.objects.len()
                && self.native_fixed_population_preflight()
            {
                return Ok(None);
            }
            Some(mask)
        };
        // A universe slot gives a reference its rank, not its existence.
        // Reading a vacant literal is undefined in the ordinary evaluator.
        // Only substitute identities guaranteed live for this whole relation.
        if !fixed_receivers
            .is_some_and(|mask| mask.count_ones() as usize == model.layout.objects.len())
            && !membership::literal_targets_are_live(&model, fixed_receivers)
        {
            return Ok(None);
        }
        Ok(Some(OptimizedRelation {
            system: self,
            layout: layout.clone(),
            model: Arc::new(model),
            compiled: None,
            plan,
            fixed_receivers,
            binding,
        }))
    }
}

struct StagedOptimizedStep {
    index: usize,
    post: Option<Vec<u8>>,
    result: Option<i128>,
}

impl StagedOptimizedStep {
    fn post_row<'a>(&'a self, parent: RowRef<'a>) -> Result<RowRef<'a>, ExpansionFailure> {
        ordered_post_row(self.post.as_deref(), parent)
    }
}

fn ordered_post_row<'a>(
    post: Option<&'a [u8]>,
    parent: RowRef<'a>,
) -> Result<RowRef<'a>, ExpansionFailure> {
    post.map_or(Ok(parent), |bytes| {
        RowRef::try_from_bytes(bytes, parent.schema()).map_err(|_| stop(BROKEN))
    })
}

impl TransitionLabel for Arc<[u8]> {
    fn encode(&self, _: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        Ok(self.clone())
    }
}

struct OptimizedLabel<'a, 's, 'm> {
    relation: &'a OptimizedRelation<'s, 'm>,
    index: usize,
}

impl TransitionLabel for OptimizedLabel<'_, '_, '_> {
    fn encode(&self, ctx: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        Ok(self.relation.label(self.index, ctx)?.key)
    }
}

fn spool_optimized_step(
    runs: &mut ordered_runs::OrderedRuns,
    relation: &BorrowedRelation<'_, '_>,
    occurrence: NativeRowOrdinal,
    transition: &[u8],
    post: RowRef<'_>,
    unchanged: bool,
    result: Option<i128>,
    eval: &mut EvalContext<'_>,
) -> Result<(), ExpansionFailure> {
    let key = relation
        .project_canonical_key(post, eval)
        .map_err(canonical::expansion_failure)?;
    let mut header = [0; 17];
    header[0] = u8::from(result.is_some());
    header[1..].copy_from_slice(&result.unwrap_or(0).to_le_bytes());
    let row = if unchanged { &[] } else { post.bytes() };
    runs.push(occurrence, transition, &key, &[&header, row], eval)
}

impl BorrowedRelation<'_, '_> {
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
                .is_ok_and(|root| std::ptr::eq(root.bytes(), row.bytes()))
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

    /// Build a scoped parent context from a pinned C1 row and the origin-only
    /// custody retained for that exact discovery.
    pub fn context_with_origins<'a>(
        &'a self,
        parent: NativeParentOrdinal,
        row: RowRef<'a>,
        origins: &'a crate::simulation::runtime_contract::RetainedRowOrigins,
    ) -> Result<ObservationContext<'a>, RowKeyExpansionError> {
        if origins.relation != self.discovery_key() || !self.admits_row(row) {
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
        self.visit(parent, context, eval, scratch, sink, None)
    }
}

impl BorrowedRelation<'_, '_> {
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
        if let Some(optimized) = &self.optimized {
            return optimized.visit_choice_groups(context, eval, offer);
        }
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
        if self.has_lowered_actions() {
            return self.execute_lowered_choice(
                row,
                context,
                eval,
                &mut scratch.successor,
                sink,
                index,
            );
        }
        let optimized = self.optimized.as_ref().ok_or_else(|| stop(BROKEN))?;
        optimized.visit(
            self,
            row,
            context,
            eval,
            scratch,
            sink,
            Some(choice.occurrence),
        )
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
        if let Some(optimized) = &self.optimized {
            return optimized.label(usize::try_from(index).map_err(|_| stop(BROKEN))?, ctx);
        }
        self.general
            .as_ref()
            .ok_or_else(|| stop(BROKEN))?
            .label(self.system, index, ctx)
    }

    fn visit<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
        selection: Option<ActionOccurrence>,
    ) -> Result<ExpansionSummary, S::Error> {
        if let Some(optimized) = &self.optimized {
            return optimized.visit(self, parent, context, eval, scratch, sink, selection);
        }
        self.visit_general(parent, context, eval, scratch, sink)
    }
}

impl OptimizedRelation<'_, '_> {
    fn visit_choice_groups<'a>(
        &self,
        context: &ObservationContext<'a>,
        eval: &mut EvalContext<'_>,
        mut offer: impl FnMut(
            ChoiceGroupEvent<'_, 'a>,
            &mut EvalContext<'_>,
        ) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let Some((binding, parent_id, visit, parent)) = context.relation else {
            return Err(stop(BROKEN));
        };
        if binding != self.binding || !Arc::ptr_eq(context.owner, &self.system.observation_owner) {
            return Err(stop(BROKEN));
        }
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let mut stack = Vec::new();
        let mut results = Vec::new();
        let mut values = Vec::new();
        let mut out = fsl_eval_kernel::row_view::RowBuffer::new();
        let mut candidates = self.system.native_candidate_meter();
        let live = self.live_receivers(parent)?;
        offer(ChoiceGroupEvent::PreflightComplete, eval)?;
        let mut choices = Vec::new();
        for (action, positions) in self.plan.runs(None, live)? {
            let positions = self.live_positions(action, positions, live)?;
            if positions.is_empty() {
                continue;
            }
            // Argument groups may be separated by arbitrarily wide skipped frames.
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let enabled = self.guard_holds(action, positions.start, parent, &mut stack)?;
            // A failed guard emits one disabled invocation. The unentered frame
            // ranks remain reserved for stable identity, not search bounds.
            let count = if enabled { positions.len() } else { 1 };
            let argument_binding = action.binding(positions.start);
            let operation = &self.model.operations[action.operation];
            let mut arguments = Vec::new();
            arguments
                .try_reserve_exact(operation.parameters.len())
                .map_err(|_| {
                    ExpansionFailure::allocation(
                        operation
                            .parameters
                            .len()
                            .saturating_mul(std::mem::size_of::<(String, filament_exact::Value)>()),
                    )
                })?;
            for (argument, parameter) in action.arguments.iter().zip(&operation.parameters) {
                let filament_exact::FieldValue::Present(value) = argument
                    .domain
                    .field_value(argument.value(argument_binding)?, &parameter.domain)?
                else {
                    return Err(stop(BROKEN));
                };
                let name = parameter.name.as_ref().ok_or_else(|| stop(BROKEN))?.clone();
                arguments.push((name, value));
            }
            for index in positions.take(count) {
                candidates.advance(eval)?;

                if enabled
                    && !matches!(
                        self.evaluate_action(
                            action,
                            index,
                            parent,
                            &mut stack,
                            &mut results,
                            &mut values,
                            &mut out,
                            &mut candidates,
                            eval
                        )?,
                        Evaluation::Disabled
                    )
                {
                    let occurrence = ActionOccurrence::general(
                        binding,
                        parent_id,
                        visit,
                        NativeRowOrdinal(index as u128),
                    );
                    choices.try_reserve(1).map_err(|_| {
                        ExpansionFailure::allocation(std::mem::size_of::<BoundChoice<'_>>())
                    })?;
                    choices.push(BoundChoice {
                        parent,
                        occurrence,
                        prepared: None,
                    });
                }
            }
            offer(
                ChoiceGroupEvent::Complete(BoundChoiceGroup {
                    operation: &operation.declaration,
                    receiver: &self.model.layout.references[action.reference].reference,
                    arguments: &arguments,
                    choices: &choices,
                }),
                eval,
            )?;
            choices.clear();
        }
        Ok(())
    }

    fn label(
        &self,
        index: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<super::NativeScalarAction, ModelKeyExpansionError> {
        let action = self.plan.action(index).ok_or_else(|| stop(BROKEN))?;
        let binding = action.binding(index);
        let mut arguments = Vec::new();
        arguments.try_reserve(action.arguments.len()).map_err(|_| {
            ExpansionFailure::allocation(
                action
                    .arguments
                    .len()
                    .saturating_mul(std::mem::size_of::<String>()),
            )
        })?;
        for (slot, argument) in action.arguments.iter().enumerate() {
            let filament_exact::FieldValue::Present(value) = argument.domain.field_value(
                argument.value(binding)?,
                &self.model.operations[action.operation].parameters[slot].domain,
            )?
            else {
                return Err(stop(BROKEN).into());
            };
            arguments.push(super::frames::text_of(&value, self.system.typing())?);
        }
        self.system
            .bound_action_label(&self.model, action.operation, action.object, arguments, ctx)
    }

    // Resolve live receivers once before expanding the parameter product.
    // An absent object has no invocations, even for a very wide parameter.
    fn live_receivers(&self, parent: RowRef<'_>) -> Result<u64, ExpansionFailure> {
        match self.fixed_receivers {
            Some(mask) => Ok(mask),
            None => self.plan.live_mask(parent),
        }
    }

    // C1 compares the full row, including any owner-local payloads. A
    // malformed directory cannot be treated as a different valid state.
    fn same_row(&self, left: RowRef<'_>, right: RowRef<'_>) -> Result<bool, ExpansionFailure> {
        self.layout
            .equivalent_rows(left, &self.layout, right)
            .map_err(|_| stop(BROKEN))
    }

    fn visit<S: SuccessorSink>(
        &self,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
        selection: Option<ActionOccurrence>,
    ) -> Result<ExpansionSummary, S::Error> {
        let Some((binding, parent_id, visit, expected)) = context.relation else {
            return Err(stop(BROKEN).into());
        };
        if !Arc::ptr_eq(context.owner, &self.system.observation_owner)
            || binding != self.binding
            || !self.same_row(expected, parent)?
        {
            return Err(stop(BROKEN).into());
        }
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let mut summary = ExpansionSummary::default();
        let mut candidates = self.system.native_candidate_meter();
        let mut stack = Vec::new();
        let mut results = Vec::new();
        let mut values = Vec::new();
        let mut successful = ordered::OrderedSuccessors::<StagedOptimizedStep>::new();
        let mut runs: Option<ordered_runs::OrderedRuns> = None;
        let mut scratch_available = true;
        let out = &mut scratch.successor;
        let selected = match selection {
            Some(occurrence) => {
                if !occurrence.issued_for(visit) {
                    return Err(stop(BROKEN).into());
                }
                let index = occurrence
                    .index_in(binding, parent_id)
                    .ok_or_else(|| stop(BROKEN))?;
                Some(index)
            }
            None => None,
        };
        let live = self.live_receivers(parent)?;
        sink.preflight_complete(eval)?;
        for (action, positions) in self.plan.runs(selected, live)? {
            let positions = self.live_positions(action, positions, live)?;
            if positions.is_empty() {
                continue;
            }
            // Argument groups may be separated by arbitrarily wide skipped frames.
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let enabled = self.guard_holds(action, positions.start, parent, &mut stack)?;
            // A failed guard emits one disabled invocation. The unentered frame
            // ranks remain reserved for stable identity, not search bounds.
            let count = if enabled { positions.len() } else { 1 };
            for index in positions.take(count) {
                candidates.advance(eval)?;
                let occurrence = ActionOccurrence::general(
                    binding,
                    parent_id,
                    visit,
                    NativeRowOrdinal(index as u128),
                );
                summary.candidates = summary
                    .candidates
                    .checked_add(1)
                    .ok_or_else(|| stop(BROKEN))?;
                let evaluation = if enabled {
                    self.evaluate_action(
                        action,
                        index,
                        parent,
                        &mut stack,
                        &mut results,
                        &mut values,
                        out,
                        &mut candidates,
                        eval,
                    )?
                } else {
                    Evaluation::Disabled
                };
                let result = match &evaluation {
                    Evaluation::Enabled(result) => *result,
                    Evaluation::Packed(_) | Evaluation::Filtered => None,
                    Evaluation::Disabled => {
                        sink.observe(
                            ExpansionEvent::Disabled {
                                occurrence: occurrence.disabled(),
                            },
                            eval,
                        )?;
                        continue;
                    }
                };
                // Keep small frames inline, including writes that left a field unchanged.
                let writes;
                let owned;
                let effects: &[RowUpdate<'_>] = if let Some(frame) = &action.membership {
                    let rank = (index - action.positions.start) % action.width;
                    let choice = frame.select(live, rank)?;
                    owned = frame.updates(&self.model, &choice, &mut values)?;
                    &owned
                } else if matches!(evaluation, Evaluation::Filtered) {
                    writes = action.prepared_updates(&self.model, &values)?;
                    writes.as_slice()
                } else {
                    writes = action.field_updates(&self.model, &results, &mut values)?;
                    writes.as_slice()
                };
                // Every rank and origin in this specialization fits i128.
                // A tighter ordinary value limit still uses the checked C1 writer.
                let post_state = match &evaluation {
                    Evaluation::Filtered => {
                        out.try_row(parent.schema()).map_err(|_| stop(BROKEN))?
                    }
                    Evaluation::Packed(word) if eval.bounds().limits().integer_bits >= 128 => {
                        RowRef::try_from_bytes(&word[..parent.bytes().len()], parent.schema())
                            .map_err(|_| stop(BROKEN))?
                    }
                    _ => {
                        checked_write(&self.layout, parent, effects, out, eval)?;
                        out.try_row(parent.schema()).map_err(|_| stop(BROKEN))?
                    }
                };
                relation
                    .validate_canonical_key(post_state, eval)
                    .map_err(canonical::expansion_failure)?;
                let transition = self
                    .label(index, eval)
                    .map_err(|error| canonical::expansion_failure(error.into()))?;
                let unchanged = self.same_row(post_state, parent)?;
                let row_bytes = if unchanged {
                    0
                } else {
                    post_state.bytes().len()
                };
                if scratch_available
                    && runs.is_none()
                    && successful.needs_run(row_bytes.saturating_add(transition.key.len()), eval)
                {
                    if let Some(mut spilled) = ordered_runs::OrderedRuns::new(eval)? {
                        let tile =
                            std::mem::replace(&mut successful, ordered::OrderedSuccessors::new());
                        for (label, ordinal, staged) in tile.into_unsorted() {
                            spool_optimized_step(
                                &mut spilled,
                                relation,
                                ordinal,
                                &label,
                                staged.post_row(parent)?,
                                staged.post.is_none(),
                                staged.result,
                                eval,
                            )?;
                        }
                        runs = Some(spilled);
                    } else {
                        scratch_available = false;
                    }
                }
                if let Some(runs) = runs.as_mut() {
                    spool_optimized_step(
                        runs,
                        relation,
                        occurrence.ordinal(),
                        &transition.key,
                        post_state,
                        unchanged,
                        result,
                        eval,
                    )?;
                } else {
                    successful.account_payload(transition.key.len());
                    successful.push(
                        transition.key,
                        occurrence.ordinal(),
                        row_bytes,
                        eval,
                        || {
                            let post = if unchanged {
                                None
                            } else {
                                let mut bytes = Vec::new();
                                bytes
                                    .try_reserve_exact(row_bytes)
                                    .map_err(|_| ExpansionFailure::allocation(row_bytes))?;
                                bytes.extend_from_slice(post_state.bytes());
                                Some(bytes)
                            };
                            Ok(StagedOptimizedStep {
                                index,
                                post,
                                result,
                            })
                        },
                    )?;
                }
                summary.enabled = true;
            }
        }
        if let Some(runs) = runs {
            runs.publish(eval, |ordinal, payload, eval| {
                let index = usize::try_from(ordinal.0).map_err(|_| stop(BROKEN))?;
                let (header, row) = payload.split_at_checked(17).ok_or_else(|| stop(BROKEN))?;
                let result = if header[0] == 0 {
                    None
                } else {
                    Some(i128::from_le_bytes(header[1..].try_into().unwrap()))
                };
                let post = ordered_post_row((!row.is_empty()).then_some(row), parent)?;
                let label = OptimizedLabel {
                    relation: self,
                    index,
                };
                self.publish(
                    index,
                    post,
                    row.is_empty(),
                    result,
                    &label,
                    parent,
                    context,
                    live,
                    eval,
                    sink,
                )
            })?;
        } else {
            successful.publish(
                eval,
                |step, eval| {
                    relation
                        .project_canonical_key(step.post_row(parent)?, eval)
                        .map_err(canonical::expansion_failure)
                },
                |staged, label, eval| {
                    self.publish(
                        staged.index,
                        staged.post_row(parent)?,
                        staged.post.is_none(),
                        staged.result,
                        label,
                        parent,
                        context,
                        live,
                        eval,
                        sink,
                    )
                },
            )?;
        }
        Ok(summary)
    }

    fn publish<S: SuccessorSink>(
        &self,
        index: usize,
        post_state: RowRef<'_>,
        unchanged: bool,
        result: Option<i128>,
        label: &dyn TransitionLabel,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        live: u64,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        let action = self.plan.action(index).ok_or_else(|| stop(BROKEN))?;
        let binding = action.binding(index);
        let arguments =
            general::try_collect(
                action.arguments.iter().enumerate().map(|(slot, arg)| {
                    action.signature.parameters[slot].select(arg.value(binding)?)
                }),
            )?
            .into_iter()
            .collect::<Result<Vec<_>, _>>()?;
        let ranks = general::try_collect(
            action
                .arguments
                .iter()
                .map(|arg| NativeRank::Present(arg.rank(binding))),
        )?;
        let rank = (index - action.positions.start) % action.width;
        let mut values = Vec::new();
        let writes;
        let membership;
        let effects = if let Some(frame) = &action.membership {
            let choice = frame.select(live, rank)?;
            membership = frame.updates(&self.model, &choice, &mut values)?;
            membership.as_slice()
        } else {
            let mut results = Vec::new();
            action.read_results(&self.plan, post_state, &mut results)?;
            writes = action.field_updates(&self.model, &results, &mut values)?;
            writes.as_slice()
        };
        let origins = origins::successor_origins(
            self.system,
            context.parent_origins,
            effects.iter().copied(),
            eval,
        )?;
        let result = result
            .map(|value| {
                action
                    .signature
                    .result
                    .as_ref()
                    .ok_or_else(|| stop(BROKEN))?
                    .select(value)
            })
            .transpose()?;
        let (relation, parent_id, visit, _) = context.relation.ok_or_else(|| stop(BROKEN))?;
        let step = StepRef {
            parent,
            post_state,
            operation: &self.model.operations[action.operation].declaration,
            receiver: Some(&self.model.layout.references[action.reference].reference),
            arguments: &arguments,
            exact_arguments: &[],
            argument_ranks: &ranks,
            occurrence: ActionOccurrence::general(
                relation,
                parent_id,
                visit,
                NativeRowOrdinal(index as u128),
            ),
            choice: if action.width == 1 {
                NativeRank::Absent
            } else {
                NativeRank::Present(rank as u128)
            },
            result,
            exact_result: None,
            effects,
            prepared: None,
            parent_origins: context.parent_origins,
            origins: origins.as_ref(),
            history: context.history,
            clocks: context.clocks,
            label,
        };
        let event = if unchanged {
            ExpansionEvent::EnabledSelfLoop(step)
        } else {
            ExpansionEvent::Enabled(step)
        };
        sink.observe(event, eval)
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
    out: &mut fsl_eval_kernel::row_view::RowBuffer,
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
    out: &mut fsl_eval_kernel::row_view::RowBuffer,
    eval: &EvalContext<'_>,
) -> Result<(), ExpansionFailure> {
    layout
        .apply_update_sequence(parent, effects, effect_count, out, eval.bounds())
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
