// SPDX-License-Identifier: AGPL-3.0-or-later
//! The finite checked relation outside the compiled row specialization.

use std::{
    collections::BTreeMap,
    ops::{Deref, Range},
};

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::OperationEffect;
use filament_checked::node::{CheckedLiteral, NodeKind};
use filament_exact::{FieldValue, ObjectReference, StorageLease, Value, ValueType};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval_kernel::row_view::{RowObject, ValueRef};
use fsl_foundation::native_execution_limits::ResidentUsage;
use fsl_semantics::model::state::StateField;
use ix_trace_rs::implements;

use super::super::native_ir::{
    NativeIrNodeIdentity, NativeIrUnsupported, NativeObservation, NativeSourceLocus,
};
use super::super::predicate_kernel::{PredicateCapability, PredicateDecline, PredicateOccurrence};
use super::super::{
    clock_domain::construction_stop,
    contracts,
    domain::{Domain, Odometer},
    frames,
    walk::ResultPolicy,
    Application, ClauseOutcome, ModelKeyError, NativeCandidateMeter, NativeScalarAction,
    NativeScalarPositionOutcome,
};
use super::observation::{live_members, read_failure, RowObservations};
use super::scratch::Scratch;
use super::{
    checked_write_sequence, stop, ActionOccurrence, Arc, BorrowedRelation, BoundChoice,
    EvalContext, ExpansionEvent, ExpansionFailure, ExpansionScratch, ExpansionSummary,
    ModelKeyExpansionError, ModelSystem, NativeParentOrdinal, NativeRank, NativeRowOrdinal,
    ObservationContext, PackedLayout, PackedModelState, RowRef, RowUpdate, StepRef, SuccessorSink,
    TransitionLabel, BROKEN,
};
use crate::simulation::runtime_contract::{
    CheckedRowBuffer, ChoiceGroupEvent, ObservationPhase, OriginCustody, PreparedAction, RowLayout,
    StepEffects,
};
use crate::simulation::{
    NativeExpansionOrdinal, NativeExpansionProviderStop, NativeKernelProviderFailure,
};
use crate::value::OperationClause;

mod lowering;
use super::NativeIrExportError;
mod order;
mod packed_positions;
mod preflight;
mod producer_capacity;
use producer_capacity::{output_pressure, StageCapacity};
mod rank_domain;
mod reselection;
pub(super) use packed_positions::PackedPositions;
pub(in crate::simulation) use preflight::StagedStep;

pub(super) struct PreparedActions<'s> {
    actions: Vec<ActionBinding<'s>>,
    frame_stride: u128,
    has_frame_arms: bool,
    can_report_findings: bool,
    packed_positions: Option<PackedPositions<'s>>,
}

/// Reusable worker storage for the prepared simultaneous frame solver.
#[derive(Default)]
pub(in crate::simulation) struct FrameArmWorkspace {
    inner: lowering::FrameArmScratch,
    owner: Option<filament_exact::StorageLease>,
    relation: Option<u64>,
}

/// Reusable ordered custody for a finding-free fixed-stride parent.
#[derive(Default)]
pub(in crate::simulation) struct FixedStageWorkspace {
    rows: Scratch<u8>,
    occurrences: Scratch<(u128, u128)>,
    owner: Option<filament_exact::StorageLease>,
    page_capacity: usize,
    stride: usize,
}

impl std::fmt::Debug for FixedStageWorkspace {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("FixedStageWorkspace")
            .field("has_storage_owner", &self.owner.is_some())
            .finish_non_exhaustive()
    }
}

impl std::fmt::Debug for FrameArmWorkspace {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("FrameArmWorkspace")
            .field("has_storage_owner", &self.owner.is_some())
            .field("prepared", &self.relation.is_some())
            .finish_non_exhaustive()
    }
}

impl FrameArmWorkspace {
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    fn prepare(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        eval: &EvalContext<'_>,
        mut admit: impl FnMut(u128) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        if !relation.general.has_frame_arms || relation.root_limits != *eval.bounds().limits() {
            if self.owner.is_some() {
                *self = Self::default();
            }
            return Ok(());
        }
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        // An empty lease tests the original storage ledger without relying on
        // the address of an EvalContext that can be dropped or moved.
        let owner = eval
            .builder()
            .reserve(0)
            .map_err(ExpansionFailure::from_stop)?;
        let new_owner = match &mut self.owner {
            Some(previous) => previous.merge(owner).err(),
            None => Some(owner),
        };
        if let Some(owner) = new_owner {
            self.inner = lowering::FrameArmScratch::default();
            self.owner = Some(owner);
            self.relation = None;
        }
        if self.relation != Some(relation.binding) {
            for arms in relation
                .general
                .actions
                .iter()
                .filter_map(|action| action.alternatives.as_ref())
            {
                self.inner.reserve(arms, eval, &mut admit)?;
            }
            self.relation = Some(relation.binding);
        }
        Ok(())
    }
}

struct ActionBinding<'s> {
    population: DeclarationKey,
    receiver: ObjectReference,
    object: RowObject,
    operation: triomphe::Arc<PreparedApplication<'s>>,
    alternatives: Option<lowering::PreparedFrameArms<'s>>,
    bindings: Range<u128>,
}

struct PreparedApplication<'s> {
    application: &'s Application<'s>,
    arguments: Vec<Domain>,
    radices: Vec<u128>,
    binding_count: u128,
    creation_slots: Vec<CreationSlot>,
    declaration_predicates: EvaluatedOperationPredicates<'s>,
    implementation: PreparedAction<InterpretedFrame<'s>, lowering::LoweredFrame<'s>>,
}

/// Declaration predicates retain the original checked world and binder order.
struct EvaluatedOperationPredicates<'s> {
    requires: &'s [OperationClause<'s>],
    ensures: &'s [OperationClause<'s>],
}

#[derive(Clone, Copy)]
struct InterpretedFrame<'s> {
    effect: &'s OperationEffect,
    narrow: bool,
}

impl<'s> InterpretedFrame<'s> {
    fn bind(application: &'s Application<'_>) -> Self {
        let effect = application.declaration.effect();
        Self {
            effect,
            narrow: !application.clauses.post.is_empty() && frames::can_narrow(effect),
        }
    }
}

// These are the two executable frame implementations, selected under the
// current evaluation limits. The outer C3 kernel owns their joint occurrence
// space, preflight and canonical emission order.
#[derive(Clone, Copy)]
enum InvocationFrame<'a> {
    Interpreted(InterpretedFrame<'a>),
    Compiled(&'a lowering::LoweredFrame<'a>),
}

impl<'a> InvocationFrame<'a> {
    fn compiled(self) -> Option<&'a lowering::LoweredFrame<'a>> {
        match self {
            Self::Interpreted(_) => None,
            Self::Compiled(frame) => Some(frame),
        }
    }
}

fn decline_action<T>(
    decline: &Option<(NativeIrUnsupported, NativeSourceLocus)>,
) -> Result<Option<T>, NativeIrExportError<ExpansionFailure>> {
    match decline {
        Some((kind, locus)) => Err(NativeIrExportError::Unsupported {
            kind: *kind,
            locus: locus.clone(),
        }),
        None => Ok(None),
    }
}

struct CreationSlot {
    population: DeclarationKey,
    variants: Vec<ObjectReference>,
}

impl<'s> PreparedActions<'s> {
    #[implements("FR-1097-AC-10")]
    pub(super) fn visit_declared_predicates(
        &self,
        mut visit: impl FnMut(
            PredicateOccurrence<'_>,
            &ObjectReference,
            NativeObservation,
            PredicateCapability<'_>,
        ),
    ) {
        for action in &self.actions {
            for (phase, clauses) in [
                (
                    NativeObservation::Pre,
                    action.declaration_predicates.requires,
                ),
                (
                    NativeObservation::Post,
                    action.declaration_predicates.ensures,
                ),
            ] {
                for &clause in clauses {
                    visit(
                        PredicateOccurrence::Operation {
                            application: &action.application.key,
                            clause: clause.into(),
                        },
                        &action.receiver,
                        phase,
                        PredicateCapability::Evaluated(PredicateDecline::DeclarationContract),
                    );
                }
            }
        }
    }

    pub(super) fn compiled_count(&self) -> usize {
        self.actions
            .iter()
            .filter(|action| matches!(action.implementation, PreparedAction::Compiled(_)))
            .count()
    }

    #[implements("FR-1070-AC-1", "FR-1097-AC-9", "FR-120-AC-2")]
    pub(super) fn prepare<'m: 's>(
        system: &'s ModelSystem<'m>,
        layout: &PackedLayout,
        ctx: &mut EvalContext<'_>,
        compile_actions: bool,
    ) -> Result<Option<Self>, NativeIrExportError<ExpansionFailure>> {
        if compile_actions {
            lowering::check_effects(system, ctx)?;
        }
        let mut slots = try_collect(layout.population_references().iter().flat_map(
            |(population, refs)| refs.iter().map(move |reference| (population, reference)),
        ))?;
        slots.sort_unstable_by(|(p, r), (q, s)| {
            p.cmp(q)
                .then_with(|| r.object().as_str().cmp(s.object().as_str()))
                .then_with(|| r.object_type().cmp(s.object_type()))
        });
        let references = try_collect(slots.iter().map(|(_, reference)| (*reference).clone()))?;
        let frame_stride = u128::from(system.native_candidate_meter().limit()) + 1;
        let mut prepared = BTreeMap::new();
        let mut actions = Vec::new();
        let mut next = 0_u128;
        for (population, reference) in slots {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let Some(applications) = system.applications.get(reference.object_type()) else {
                continue;
            };
            let receiver_type = system.type_key_of(reference).ok_or_else(|| stop(BROKEN))?;
            let object = layout
                .object(
                    layout
                        .object_id(population, reference)
                        .map_err(read_failure)?,
                )
                .map_err(read_failure)?;
            for application in applications {
                // Applications include their effective receiver's bound clauses.
                // An inherited declaration alone is not a sufficient cache key.
                let operation = match prepared.entry(std::ptr::from_ref(application)) {
                    std::collections::btree_map::Entry::Occupied(entry) => {
                        triomphe::Arc::clone(entry.get())
                    }
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        let Some(operation) = PreparedApplication::prepare(
                            system,
                            layout,
                            application,
                            receiver_type,
                            &references,
                            ctx,
                            compile_actions,
                        )?
                        else {
                            return Ok(None);
                        };
                        let operation = triomphe::Arc::try_new(operation)
                            .map_err(|_| allocation::<PreparedApplication<'_>>())?;
                        triomphe::Arc::clone(entry.insert(operation))
                    }
                };
                if operation.binding_count == 0 {
                    continue;
                }
                let alternatives = match &operation.implementation {
                    PreparedAction::Compiled(frame) => frame
                        .alternatives
                        .as_ref()
                        .map(|arms| {
                            lowering::PreparedFrameArms::bind(
                                arms, system, layout, population, reference, ctx,
                            )
                        })
                        .transpose()?,
                    PreparedAction::Interpreted { .. } => None,
                };
                let Some(end) = next
                    .checked_add(operation.binding_count)
                    .filter(|end| end.checked_mul(frame_stride).is_some())
                else {
                    return lowering::decline_binding(system, application, None, compile_actions);
                };
                actions
                    .try_reserve(1)
                    .map_err(|_| allocation::<ActionBinding<'_>>())?;
                actions.push(ActionBinding {
                    population: population.clone(),
                    receiver: reference.clone(),
                    object,
                    operation,
                    alternatives,
                    bindings: next..end,
                });
                next = end;
            }
        }
        let has_frame_arms = actions.iter().any(|action| action.alternatives.is_some());
        let can_report_findings = actions.iter().any(ActionBinding::can_report_findings);
        Ok(Some(Self {
            actions,
            frame_stride,
            has_frame_arms,
            can_report_findings,
            packed_positions: None,
        }))
    }

    pub(super) fn label(
        &self,
        system: &ModelSystem<'_>,
        index: u128,
        ctx: &EvalContext<'_>,
    ) -> Result<NativeScalarAction, ModelKeyExpansionError> {
        let binding = index / self.frame_stride;
        let action = self.action_at(binding)?;
        if let Some(label) = self.packed_positions.as_ref().and_then(|plan| {
            plan.position(binding)
                .and_then(|position| plan.label(position))
        }) {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            return Ok(NativeScalarAction {
                key: label.key.clone(),
                transition: label.transition.clone(),
            });
        }
        let arguments = action.arguments_at(binding, ctx)?;
        ActionLabel {
            system,
            action,
            arguments: &arguments,
        }
        .resolve(ctx)
    }

    pub(super) fn label_at(
        &self,
        system: &ModelSystem<'_>,
        layout: &PackedLayout,
        parent: RowRef<'_>,
        index: u128,
        ctx: &EvalContext<'_>,
    ) -> Result<NativeScalarAction, ModelKeyExpansionError> {
        let binding = index / self.frame_stride;
        let action = self.action_at(binding)?;
        if !layout
            .variant(parent, &action.object)
            .map_err(read_failure)?
            .is_some_and(|variant| {
                system.type_key_of(&action.receiver) == Some(variant.declaration())
            })
        {
            return Err(stop(BROKEN).into());
        }
        self.label(system, index, ctx)
    }

    fn action_at(&self, binding: u128) -> Result<&ActionBinding<'_>, ExpansionFailure> {
        self.actions
            .get(
                self.actions
                    .partition_point(|action| action.bindings.end <= binding),
            )
            .filter(|action| action.bindings.contains(&binding))
            .ok_or_else(|| stop(BROKEN))
    }
}

impl<'s> Deref for ActionBinding<'s> {
    type Target = PreparedApplication<'s>;

    fn deref(&self) -> &Self::Target {
        &self.operation
    }
}

impl<'s> PreparedApplication<'s> {
    fn prepare<'m: 's>(
        system: &'s ModelSystem<'m>,
        layout: &PackedLayout,
        application: &'s Application<'s>,
        receiver_type: &DeclarationKey,
        references: &[ObjectReference],
        ctx: &mut EvalContext<'_>,
        compile_actions: bool,
    ) -> Result<Option<Self>, NativeIrExportError<ExpansionFailure>> {
        let mut arguments = Vec::new();
        let mut radices = Vec::new();
        let mut binding_count = 1_u128;
        for (name, ty) in application.declaration.parameters() {
            let domain = if compile_actions {
                if loan_type(ty, true) {
                    system.lowered_value_domain(ty, references, ctx)?
                } else {
                    None
                }
            } else {
                system.value_domain(ty, references, ctx)?
            };
            let Some(domain) = domain else {
                return lowering::decline_binding(system, application, Some(name), compile_actions);
            };
            let radix = domain.len(ctx).map_err(construction_stop)?;
            let Some(product) = binding_count.checked_mul(radix) else {
                return lowering::decline_binding(system, application, Some(name), compile_actions);
            };
            binding_count = product;
            radices.try_reserve(1).map_err(|_| allocation::<u128>())?;
            arguments
                .try_reserve(1)
                .map_err(|_| allocation::<Domain>())?;
            radices.push(radix);
            arguments.push(domain);
        }
        let effect = application.declaration.effect();
        let creatable = system
            .creatable_types(effect, ctx.bounds(), ctx.builder())
            .map_err(ExpansionFailure::from_stop)?;
        let Some(creation_slots) = creation_slots(system, layout, &creatable, ctx)? else {
            if compile_actions {
                return Err(lowering::refusal(
                    application,
                    &application.key,
                    NativeIrUnsupported::Frame,
                ));
            }
            return Ok(None);
        };
        let implementation = if compile_actions && binding_count != 0 {
            Self::select(system, application, receiver_type, references, ctx)?
        } else {
            PreparedAction::Interpreted {
                kernel: InterpretedFrame::bind(application),
                decline: None,
            }
        };
        if let PreparedAction::Interpreted { kernel, decline } = &implementation {
            // The interpreter still needs an exact row domain for every write
            // or a checked defining assignment that supplies its value.
            for candidate in references {
                let ty = system.type_key_of(candidate).ok_or_else(|| stop(BROKEN))?;
                let fields = system.fields.get(ty).ok_or_else(|| stop(BROKEN))?;
                for field in fields.iter() {
                    let changed = creatable.contains(ty)
                        || effect.modifies.contains(&field.key)
                        || (ty == receiver_type && effect.receiver_modifies.contains(&field.key));
                    if binding_count != 0
                        && changed
                        && !(decline.is_none()
                            && kernel.narrow
                            && frames::can_solve_without_domain(field))
                        && system.field_domain(ty, field, references, ctx)?.is_none()
                    {
                        return decline_action(decline);
                    }
                }
            }
        }
        Ok(Some(Self {
            application,
            arguments,
            radices,
            binding_count,
            creation_slots,
            declaration_predicates: EvaluatedOperationPredicates {
                requires: &application.clauses.requires,
                ensures: &application.clauses.ensures,
            },
            implementation,
        }))
    }

    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    fn select<'m: 's>(
        system: &'s ModelSystem<'m>,
        application: &'s Application<'s>,
        receiver_type: &DeclarationKey,
        references: &[ObjectReference],
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        PreparedAction<InterpretedFrame<'s>, lowering::LoweredFrame<'s>>,
        NativeIrExportError<ExpansionFailure>,
    > {
        let decline = if application.declaration.effect().is_empty()
            && application.declaration.result().is_none()
            && !Self::unconditional_identity(system, application, ctx)?
        {
            (
                NativeIrUnsupported::NoActionFrame,
                NativeSourceLocus {
                    declaration: application.key.clone(),
                    node: NativeIrNodeIdentity::Declaration(application.key.clone()),
                    artifact_id: None,
                    coordinates: None,
                },
            )
        } else {
            match lowering::LoweredFrame::compile(
                system,
                application,
                receiver_type,
                references,
                ctx,
            ) {
                Ok(frame) => return Ok(PreparedAction::Compiled(frame)),
                Err(NativeIrExportError::Unsupported { kind, locus }) => (kind, locus),
                Err(error) => return Err(error),
            }
        };
        Ok(PreparedAction::Interpreted {
            kernel: InterpretedFrame::bind(application),
            decline: Some(decline),
        })
    }

    /// A frame-free application can still supply a compiled identity frame
    /// when its complete checked contract imposes no observations.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    fn unconditional_identity(
        system: &ModelSystem<'_>,
        application: &Application<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let clauses = &application.clauses;
        if !clauses.requires.is_empty() || !clauses.ensures.is_empty() {
            return Ok(false);
        }
        let clauses = clauses
            .pre
            .iter()
            .map(|&index| &system.clauses.preconditions[index])
            .chain(
                clauses
                    .post
                    .iter()
                    .map(|&index| &system.clauses.postconditions[index]),
            );
        for entry in clauses {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let unconditional = if let Some(owner) = system.original_package_owner {
                let projected = owner.package().project_state_clause_with_types(
                    &entry.identity,
                    &entry.name,
                    system.types,
                    ctx.bounds(),
                    ctx.builder(),
                );
                match projected {
                    Ok(clause) => {
                        let projection = clause.projection();
                        matches!(
                            projection.kind(projection.root()),
                            Some(NodeKind::Literal(CheckedLiteral(Value::Boolean(true))))
                        )
                    }
                    Err(error) => {
                        if let Some(stop) = crate::value::selection_stop(&error) {
                            return Err(ExpansionFailure::from_stop(stop));
                        }
                        false
                    }
                }
            } else {
                system
                    .input
                    .evaluator
                    .state_clause(&entry.name)
                    .is_some_and(|clause| {
                        clause.identity() == &entry.identity
                            && matches!(
                                clause.body().root().kind(),
                                NodeKind::Literal(CheckedLiteral(Value::Boolean(true)))
                            )
                    })
            };
            if !unconditional {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn frame(&self, original_limits: bool) -> InvocationFrame<'_> {
        match &self.implementation {
            PreparedAction::Compiled(frame) if original_limits => InvocationFrame::Compiled(frame),
            PreparedAction::Compiled(_) => {
                InvocationFrame::Interpreted(InterpretedFrame::bind(self.application))
            }
            PreparedAction::Interpreted { kernel, .. } => InvocationFrame::Interpreted(*kernel),
        }
    }

    fn prepared_frame(&self) -> Option<&lowering::LoweredFrame<'s>> {
        match &self.implementation {
            PreparedAction::Compiled(frame) => Some(frame),
            PreparedAction::Interpreted { .. } => None,
        }
    }
}

fn creation_slots(
    system: &ModelSystem<'_>,
    layout: &PackedLayout,
    creatable: &[DeclarationKey],
    ctx: &EvalContext<'_>,
) -> Result<Option<Vec<CreationSlot>>, ExpansionFailure> {
    let mut slots = Vec::new();
    if creatable.is_empty() {
        return Ok(Some(slots));
    }
    for (population, keys) in &system.universes {
        let Some(declaration) = system
            .populations()
            .iter()
            .find(|entry| entry.key == *population)
        else {
            return Ok(None);
        };
        let mut admitted = Vec::new();
        for candidate in creatable {
            let ty = system
                .model
                .type_identity(candidate)
                .ok_or_else(|| stop(BROKEN))?;
            for member in &declaration.member_types {
                let target = system
                    .model
                    .type_identity(member)
                    .ok_or_else(|| stop(BROKEN))?;
                if system
                    .types
                    .conforms(&ty, &target, ctx.bounds(), ctx.builder())
                    .map_err(ExpansionFailure::from_stop)?
                {
                    admitted
                        .try_reserve(1)
                        .map_err(|_| allocation::<filament_exact::EffectiveId>())?;
                    admitted.push(ty);
                    break;
                }
            }
        }
        if admitted.is_empty() {
            continue;
        }
        let Some(references) = layout.population_references().get(population) else {
            return Ok(None);
        };
        for key in keys {
            let mut variants = Vec::new();
            for ty in &admitted {
                let Some(reference) = references.iter().find(|reference| {
                    reference.object().as_str() == key && reference.object_type() == ty
                }) else {
                    return Ok(None);
                };
                variants
                    .try_reserve(1)
                    .map_err(|_| allocation::<ObjectReference>())?;
                variants.push(reference.clone());
            }
            variants.sort_unstable_by_key(|reference| system.type_key_of(reference));
            slots
                .try_reserve(1)
                .map_err(|_| allocation::<CreationSlot>())?;
            slots.push(CreationSlot {
                population: population.clone(),
                variants,
            });
        }
    }
    Ok(Some(slots))
}

fn loan_type(ty: &ValueType, lowered: bool) -> bool {
    match loan_payload_type(ty) {
        ValueType::Boolean
        | ValueType::Integer
        | ValueType::Int(_)
        | ValueType::Enum(_)
        | ValueType::Float(_)
        | ValueType::Reference(_)
        | ValueType::String
        | ValueType::Text(_)
        | ValueType::Bytes => true,
        ValueType::Composite(_) | ValueType::Collection(_) | ValueType::Map(_) => lowered,
        _ => false,
    }
}

fn loan_payload_type(mut ty: &ValueType) -> &ValueType {
    while let ValueType::Option(option) = ty {
        ty = option.payload();
    }
    ty
}

fn allocation<T>() -> ExpansionFailure {
    ExpansionFailure::allocation(std::mem::size_of::<T>())
}

fn try_collect<T>(items: impl IntoIterator<Item = T>) -> Result<Vec<T>, ExpansionFailure> {
    let mut values = Vec::new();
    for item in items {
        values.try_reserve(1).map_err(|_| allocation::<T>())?;
        values.push(item);
    }
    Ok(values)
}

fn step_array<T>(capacity: usize) -> Result<Vec<T>, ExpansionFailure> {
    let mut array = Vec::new();
    array.try_reserve_exact(capacity).map_err(|_| {
        ExpansionFailure::allocation(capacity.saturating_mul(std::mem::size_of::<T>()))
    })?;
    Ok(array)
}

fn with_step_loans<'a, S: SuccessorSink>(
    layout: &'a PackedLayout,
    types: &TypeEnvironment,
    action: &ActionBinding<'_>,
    rank: u128,
    exact_arguments: &'a [(String, Value)],
    exact_result: Option<&'a Value>,
    effects: impl Iterator<Item = RowUpdate<'a>>,
    effect_count: usize,
    base: ResidentUsage,
    eval: &mut EvalContext<'_>,
    sink: &mut S,
    publish: impl FnOnce(
        &[ValueRef<'_>],
        Option<ValueRef<'_>>,
        &[NativeRank],
        &[RowUpdate<'_>],
        &mut EvalContext<'_>,
        &mut S,
    ) -> Result<(), S::Error>,
) -> Result<(), S::Error> {
    let array_bytes = exact_arguments
        .len()
        .saturating_mul(std::mem::size_of::<ValueLoan<'_>>() + std::mem::size_of::<ValueRef<'_>>())
        .saturating_add(
            action
                .radices
                .len()
                .saturating_mul(std::mem::size_of::<NativeRank>()),
        )
        .saturating_add(effect_count.saturating_mul(std::mem::size_of::<RowUpdate<'_>>()));
    let reserve = |sink: &mut S, bytes: usize| {
        let mut usage = base;
        usage.merge_workspace_bytes += bytes as u128;
        sink.resize_producer(usage)
    };
    let published = (|| {
        reserve(sink, array_bytes)?;
        let mut loans = step_array(exact_arguments.len())?;
        let mut held = array_bytes;
        for (_, value) in exact_arguments {
            let loan = ValueLoan::new(layout, types, value, eval, &mut |bytes| {
                reserve(sink, held.saturating_add(bytes))
            })?;
            held = held.saturating_add(loan.retained_identity_bytes());
            loans.push(loan);
        }
        let result = exact_result
            .map(|value| {
                ValueLoan::new(layout, types, value, eval, &mut |bytes| {
                    reserve(sink, held.saturating_add(bytes))
                })
            })
            .transpose()?;
        held = held.saturating_add(
            result
                .as_ref()
                .map_or(0, ValueLoan::retained_identity_bytes),
        );
        reserve(sink, held)?;
        let mut arguments = step_array(loans.len())?;
        arguments.extend(loans.iter().map(ValueLoan::view));
        let ranks = action.ranks(rank);
        let mut updates = step_array(effect_count)?;
        for effect in effects {
            if updates.len() == effect_count {
                return Err(stop(BROKEN).into());
            }
            updates.push(effect);
        }
        publish(
            &arguments,
            result.as_ref().map(ValueLoan::view),
            &ranks,
            &updates,
            eval,
            sink,
        )
    })();
    let released = sink.resize_producer(base);
    published?;
    released?;
    Ok(())
}

impl ActionBinding<'_> {
    fn can_report_findings(&self) -> bool {
        let clauses = &self.application.clauses;
        !clauses.pre.is_empty()
            || !clauses.requires.is_empty()
            || !clauses.post.is_empty()
            || !clauses.ensures.is_empty()
    }

    fn argument_shell_bytes(&self) -> usize {
        let parameters = self.application.declaration.parameters();
        parameters.iter().fold(
            parameters
                .len()
                .saturating_mul(std::mem::size_of::<(String, Value)>()),
            |bytes, (name, _)| bytes.saturating_add(name.len()),
        )
    }

    fn arguments_at(
        &self,
        binding: u128,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(String, Value)>, ExpansionFailure> {
        self.arguments_at_admitted(binding, ctx, None)
    }

    fn arguments_at_admitted(
        &self,
        binding: u128,
        ctx: &EvalContext<'_>,
        mut admit: Option<&mut dyn FnMut(usize) -> Result<(), ExpansionFailure>>,
    ) -> Result<Vec<(String, Value)>, ExpansionFailure> {
        let mut bytes = self.argument_shell_bytes();
        if let Some(admit) = &mut admit {
            admit(bytes)?;
        }
        let mut rank = binding - self.bindings.start;
        let mut arguments = Vec::new();
        arguments
            .try_reserve_exact(self.arguments.len())
            .map_err(|_| ExpansionFailure::allocation(bytes))?;
        for (((name, _), domain), radix) in self
            .application
            .declaration
            .parameters()
            .iter()
            .zip(&self.arguments)
            .zip(&self.radices)
            .rev()
        {
            let value = domain
                .nth(rank % radix, ctx)
                .map_err(construction_stop)?
                .ok_or_else(|| stop(BROKEN))?;
            rank /= radix;
            if let Some(admit) = &mut admit {
                bytes = bytes.saturating_add(preflight::value_payload(&value, ctx)?);
                admit(bytes)?;
            }
            arguments.push((name.clone(), value));
        }
        arguments.reverse();
        Ok(arguments)
    }

    fn ranks(&self, binding: u128) -> Vec<NativeRank> {
        let mut rank = binding - self.bindings.start;
        let mut ranks: Vec<_> = self
            .radices
            .iter()
            .rev()
            .map(|radix| {
                let result = NativeRank::Present(rank % radix);
                rank /= radix;
                result
            })
            .collect();
        ranks.reverse();
        ranks
    }
}

struct ActionLabel<'a, 'm> {
    system: &'a ModelSystem<'m>,
    action: &'a ActionBinding<'a>,
    arguments: &'a [(String, Value)],
}

enum RejectionReading {
    Owned(ClauseOutcome),
    Shared(Arc<ClauseOutcome>),
}

impl RejectionReading {
    fn retained_bytes(&self) -> usize {
        let outcome = match self {
            Self::Owned(outcome) => outcome,
            Self::Shared(outcome) => outcome.as_ref(),
        };
        super::super::retained::arc_allocation(outcome)
    }

    fn into_shared(self) -> Arc<ClauseOutcome> {
        match self {
            Self::Owned(outcome) => Arc::new(outcome),
            Self::Shared(outcome) => outcome,
        }
    }
}

#[derive(Debug, thiserror::Error)]
#[error("{0}")]
struct LabelCapacityRefusal(ExpansionFailure);

impl ActionLabel<'_, '_> {
    fn transition(&self, ctx: &EvalContext<'_>) -> Result<ModelTransition, ModelKeyExpansionError> {
        let receiver = super::super::encode::bounded::reference_text(
            &self.action.receiver,
            self.system.identity_limits(),
            ctx,
        )?;
        let arguments = self
            .arguments
            .iter()
            .map(|(_, value)| frames::text_of(value, self.system.typing()))
            .collect::<Result<_, _>>()?;
        ModelTransition::new(
            self.action.application.text.clone(),
            Some(receiver),
            arguments,
            frames::text_limits(),
        )
        .map_err(|error| ModelKeyError::Transition(error).into())
    }

    fn resolve(&self, ctx: &EvalContext<'_>) -> Result<NativeScalarAction, ModelKeyExpansionError> {
        let transition = self.transition(ctx)?;
        let key = self.system.shared_transition_key(&transition)?;
        Ok(NativeScalarAction { key, transition })
    }

    fn funded_transition(
        &self,
        eval: &EvalContext<'_>,
        capacity: &mut StageCapacity<'_>,
    ) -> Result<ModelTransition, ExpansionFailure> {
        use super::super::encode::bounded;
        use filament_semantic_value::identity_limits::IdentityLimits;

        let base = capacity.usage.merge_workspace_bytes;
        let operation = &self.action.application.text;
        let allocation = operation.len().saturating_add(
            self.arguments
                .len()
                .saturating_mul(std::mem::size_of::<String>()),
        );
        capacity.reserve_merge(allocation as u128)?;
        let operation = operation.clone();
        let mut arguments: Vec<String> = step_array(self.arguments.len())?;
        let mut live = operation.capacity().saturating_add(
            arguments
                .capacity()
                .saturating_mul(std::mem::size_of::<String>()),
        );
        let receiver = fund_label_projection(capacity, |fund| {
            bounded::funded_reference_text(
                &self.action.receiver,
                self.system.identity_limits(),
                eval,
                fund,
            )
        })?;
        live = live.saturating_add(receiver.capacity());
        capacity.set_merge(base + live as u128)?;
        for (_, value) in self.arguments {
            let text = fund_label_projection(capacity, |fund| {
                bounded::funded_value_text(
                    value,
                    self.system.typing(),
                    IdentityLimits::default().with_input_bytes(frames::text_limit_bytes()),
                    eval,
                    fund,
                )
            })?;
            live = live.saturating_add(text.capacity());
            arguments.push(text);
            capacity.set_merge(base + live as u128)?;
        }
        use filament_canonical::{ReservationRequest, WorkKind};

        let mut encoding = false;
        let mut comparing = false;
        let validation_base = base + live as u128;
        let transition = ModelTransition::new_with_admission(
            operation,
            Some(receiver),
            arguments,
            frames::text_limits(),
            &mut |request| {
                match request {
                    ReservationRequest::Work {
                        kind: WorkKind::DocumentVisit,
                        ..
                    } => {
                        encoding = true;
                    }
                    ReservationRequest::Work {
                        kind: WorkKind::InputScan,
                        ..
                    } if encoding => {
                        // In text validation the reader scans first, then the
                        // encoder visits the document. Input scans resume only
                        // for the allocation-free canonical comparison.
                        comparing = true;
                    }
                    ReservationRequest::Capacity { bytes } => {
                        if comparing {
                            // A new growth after comparison belongs to the next
                            // text. The previous document and wire are gone.
                            capacity
                                .set_merge(validation_base)
                                .map_err(LabelCapacityRefusal)?;
                            comparing = false;
                            encoding = false;
                        }
                        capacity
                            .reserve_merge(bytes as u128)
                            .map_err(LabelCapacityRefusal)?;
                    }
                    _ => {}
                }
                Ok(())
            },
        )
        .map_err(|failure| label_funding_error(failure, self.system.identity_limits()))?;
        capacity.set_merge(base + transition.retained_bytes() as u128)?;
        Ok(transition)
    }

    fn funded_key(
        &self,
        transition: &ModelTransition,
        capacity: &mut StageCapacity<'_>,
    ) -> Result<Arc<[u8]>, ExpansionFailure> {
        let base = capacity.usage.merge_workspace_bytes;
        let limits = self.system.identity_limits();
        let bytes = transition
            .canonical_bytes_with_funding(
                filament_canonical::Limits::new(limits.input_bytes),
                &mut |bytes| {
                    capacity
                        .reserve_merge(bytes as u128)
                        .map_err(LabelCapacityRefusal)
                },
            )
            .map_err(|failure| label_funding_error(failure, limits))?;
        let retained = super::super::retained::arc_allocation(bytes.as_slice()) as u128;
        capacity.set_merge(base + bytes.capacity() as u128 + retained)?;
        let key = Arc::from(bytes);
        capacity.set_merge(base + retained)?;
        Ok(key)
    }

    fn funded_identity(
        &self,
        eval: &EvalContext<'_>,
        capacity: &mut StageCapacity<'_>,
    ) -> Result<Arc<[u8]>, ExpansionFailure> {
        let base = capacity.usage.merge_workspace_bytes;
        let transition = self.funded_transition(eval, capacity)?;
        let key = self.funded_key(&transition, capacity)?;
        drop(transition);
        capacity.set_merge(base + super::super::retained::arc_allocation(key.as_ref()) as u128)?;
        Ok(key)
    }
}

fn fund_label_projection<T>(
    capacity: &mut StageCapacity<'_>,
    project: impl FnOnce(&dyn Fn(usize) -> Result<(), ModelKeyError>) -> Result<T, ModelKeyError>,
) -> Result<T, ExpansionFailure> {
    fund_key_projection(capacity, project, |error| {
        super::canonical::expansion_failure(ModelKeyExpansionError::from(error).into())
    })
}

fn fund_key_projection<T, E>(
    capacity: &mut StageCapacity<'_>,
    project: impl FnOnce(&dyn Fn(usize) -> Result<(), ModelKeyError>) -> Result<T, E>,
    map_error: impl FnOnce(E) -> ExpansionFailure,
) -> Result<T, ExpansionFailure> {
    let capacity = std::cell::RefCell::new(capacity);
    let refusal = std::cell::RefCell::new(None);
    let result = project(&|bytes| {
        capacity
            .borrow_mut()
            .reserve_merge(bytes as u128)
            .map_err(|failure| {
                *refusal.borrow_mut() = Some(failure);
                ModelKeyError::Unsupported("canonical projection workspace")
            })
    });
    if let Some(failure) = refusal.into_inner() {
        return Err(failure);
    }
    result.map_err(map_error)
}

fn label_funding_error(
    failure: filament_semantic_value::model_transition::TransitionFundingRefusal<
        LabelCapacityRefusal,
    >,
    limits: filament_semantic_value::identity_limits::IdentityLimits,
) -> ExpansionFailure {
    use filament_semantic_value::{
        model_transition::TransitionFundingRefusal, semantic_node::IdentityRefusal,
    };
    let error = match failure {
        TransitionFundingRefusal::Caller(failure) => return failure.0,
        TransitionFundingRefusal::Invalid(error) => ModelKeyError::Transition(error),
        TransitionFundingRefusal::Identity(IdentityRefusal::InputBytes { required, .. }) => {
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    limits.input_bytes,
                    u128::from(required),
                ),
            ))
        }
        TransitionFundingRefusal::Identity(IdentityRefusal::Allocation { requested }) => {
            return ExpansionFailure::allocation(requested);
        }
        TransitionFundingRefusal::Identity(error) => ModelKeyError::TransitionIdentity(error),
    };
    super::canonical::expansion_failure(ModelKeyExpansionError::from(error).into())
}

impl TransitionLabel for ActionLabel<'_, '_> {
    fn encode(&self, ctx: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        Ok(self.resolve(ctx)?.key)
    }
}

struct FundedActionLabel<'a, 'm, 'budget> {
    label: &'a ActionLabel<'a, 'm>,
    key: std::cell::OnceCell<Arc<[u8]>>,
    lease:
        std::cell::RefCell<Option<fsl_foundation::native_execution_limits::ResidentLease<'budget>>>,
}

impl TransitionLabel for FundedActionLabel<'_, '_, '_> {
    fn encode(&self, eval: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        if let Some(key) = self.key.get() {
            return Ok(key.clone());
        }
        let mut lease = self.lease.borrow_mut();
        let Some(lease) = lease.as_mut() else {
            return self.label.encode(eval);
        };
        let mut usage = ResidentUsage::default();
        let key = self.label.funded_identity(
            eval,
            &mut StageCapacity {
                usage: &mut usage,
                resize: &mut |next| {
                    lease
                        .resize(next)
                        .map_err(|record| ExpansionFailure::Stopped(*record))
                },
            },
        );
        let key = match key {
            Ok(key) => key,
            Err(failure) => {
                lease
                    .resize(ResidentUsage::default())
                    .map_err(|record| ExpansionFailure::Stopped(*record))?;
                return Err(failure.into());
            }
        };
        Ok(self.key.get_or_init(|| key).clone())
    }
}

fn with_funded_label<S: SuccessorSink>(
    label: &ActionLabel<'_, '_>,
    base: ResidentUsage,
    eval: &mut EvalContext<'_>,
    sink: &mut S,
    publish: impl FnOnce(
        &dyn TransitionLabel,
        ResidentUsage,
        &mut EvalContext<'_>,
        &mut S,
    ) -> Result<(), S::Error>,
) -> Result<(), S::Error> {
    sink.with_label_reservation(|sink, lease| {
        let label = FundedActionLabel {
            label,
            lease: std::cell::RefCell::new(lease),
            key: std::cell::OnceCell::new(),
        };
        publish(&label, base, eval, sink)
    })
}

fn action_label<'a, 'm>(
    system: &'a ModelSystem<'m>,
    invocation: &Invocation<'a>,
) -> ActionLabel<'a, 'm> {
    ActionLabel {
        system,
        action: invocation.action,
        arguments: invocation.arguments,
    }
}

impl BorrowedRelation<'_, '_> {
    /// Inspect each bound operation's native capability decision. An absent
    /// decline identifies a compiled action in the default prepared relation.
    #[cfg(any(test, feature = "test-support"))]
    pub fn prepared_actions(
        &self,
    ) -> impl Iterator<
        Item = (
            &DeclarationKey,
            &ObjectReference,
            Option<(NativeIrUnsupported, &NativeSourceLocus)>,
        ),
    > {
        self.general.actions.iter().map(|action| {
            let decline = match &action.implementation {
                PreparedAction::Compiled(_) => None,
                PreparedAction::Interpreted { decline, .. } => {
                    decline.as_ref().map(|(kind, locus)| (*kind, locus))
                }
            };
            (&action.application.key, &action.receiver, decline)
        })
    }

    pub(super) fn visit_general_choice_groups<'a>(
        &self,
        context: &ObservationContext<'a>,
        eval: &mut EvalContext<'_>,
        offer: impl FnMut(
            ChoiceGroupEvent<'_, 'a>,
            &mut EvalContext<'_>,
        ) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let (_, _, _, parent) = context.relation.ok_or_else(|| stop(BROKEN))?;
        let mut scratch = ExpansionScratch::new(&mut []);
        self.prepare_general_workspace(parent, context, eval, &mut scratch)?;
        let mut preflight = preflight::Preflight::default();
        let mut owner = ParentCursor::new(self, context, ResultPolicy::FirstResult)?;
        self.traverse_general(
            parent,
            context,
            eval,
            &mut scratch,
            Distribution::<NoSink>::Choices(&mut preflight),
            &mut owner,
        )?;
        preflight.publish_groups(&self.general, parent, eval, offer)
    }

    #[implements("FR-101-AC-1", "FR-1070-AC-13", "FR-1097-AC-9", "FR-120-AC-3")]
    pub(super) fn visit_general<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
        result_policy: ResultPolicy,
    ) -> Result<ExpansionSummary, S::Error> {
        self.validate_general_parent(parent, context)?;
        if matches!(result_policy, ResultPolicy::AllResults)
            && self.layout.has_graph_component()
            && (!self.system.clauses.invariants.is_empty() || !self.system.member_bounds.is_empty())
        {
            self.with_materialized_observation(context, eval, |state, eval| {
                let walk = super::super::walk::walk_of(self.system, state, None, eval)?;
                super::super::contracts::check_graph_parent(&walk)
            })?;
        }
        let mut owner = ParentCursor::new(self, context, result_policy)?;
        let observes_disabled = sink.observes_disabled();
        if !observes_disabled
            && self.root_limits == *eval.bounds().limits()
            && self
                .general
                .packed_positions
                .as_ref()
                .is_some_and(|plan| plan.admits_parent(parent) && plan.direct_order().is_some())
        {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let plan = self
                .general
                .packed_positions
                .as_ref()
                .ok_or_else(|| stop(BROKEN))?;
            let order = plan.direct_order().ok_or_else(|| stop(BROKEN))?;
            if scratch.frame_arms.owner.is_some() {
                scratch.frame_arms = FrameArmWorkspace::default();
                scratch.successor = CheckedRowBuffer::new();
                sink.resize_producer(scratch.fixed_stage.retained_usage())?;
            }
            if plan.plan.fixed_root().is_some() {
                record_action_flags(&self.action_execution, ENTERED_STAGED);
                let stage = &mut scratch.fixed_stage;
                stage.prepare(parent.bytes().len(), order.len(), eval, sink)?;
                return self.traverse_general(
                    parent,
                    context,
                    eval,
                    scratch,
                    Distribution::Direct {
                        sink,
                        context,
                        staged: true,
                    },
                    &mut owner,
                );
            } else {
                record_action_flags(&self.action_execution, ENTERED_DIRECT);
                let retained = scratch.fixed_stage.retained_usage();
                let mut usage = retained;
                usage.candidate_tile_rows += 1;
                usage.candidate_tile_bytes += std::mem::size_of::<u64>() as u128;
                sink.resize_producer(usage)?;
                let result = sink.preflight_complete(eval).and_then(|()| {
                    self.traverse_general(
                        parent,
                        context,
                        eval,
                        scratch,
                        Distribution::Direct {
                            sink,
                            context,
                            staged: false,
                        },
                        &mut owner,
                    )
                });
                let released = sink.resize_producer(retained);
                let summary = result?;
                released?;
                return Ok(summary);
            }
        }
        record_action_flags(&self.action_execution, ENTERED_STAGED);
        if scratch.fixed_stage.owner.is_some() {
            scratch.fixed_stage = FixedStageWorkspace::default();
        }
        let mut usage = ResidentUsage {
            candidate_tile_rows: 1,
            candidate_tile_bytes: self.layout.row_schema().byte_len() as u128,
            merge_workspace_bytes: scratch.frame_arms.inner.resident_bytes(),
            ..ResidentUsage::default()
        };
        sink.resize_producer(usage)?;
        let prepared = scratch.frame_arms.prepare(self, eval, |bytes| {
            usage.merge_workspace_bytes = bytes;
            sink.resize_producer(usage)
        });
        usage.merge_workspace_bytes = scratch.frame_arms.inner.resident_bytes();
        let reconciled = sink.resize_producer(usage);
        prepared?;
        reconciled?;
        let result = self.expand_staged(
            parent,
            context,
            eval,
            scratch,
            sink,
            observes_disabled,
            &mut owner,
            usage,
        );
        let released = sink.resize_producer(usage);
        let summary = result?;
        released?;
        Ok(summary)
    }

    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    fn expand_staged<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
        observes_disabled: bool,
        owner: &mut ParentCursor,
        mut usage: ResidentUsage,
    ) -> Result<ExpansionSummary, S::Error> {
        let mut order = order::CheckedOrder::default();
        let finding_bearing = self.general.can_report_findings;
        let mut findings = preflight::Preflight::default();
        let mut rejections = preflight::RejectionWindow::default();
        let mut overflowed = false;
        let mut stage_retained = 0;
        let plan = self.general.packed_positions.as_ref().filter(|plan| {
            plan.plan.fixed_root().is_none()
                && self.root_limits == *eval.bounds().limits()
                && plan.admits_parent(parent)
        });
        let mut packed = reselection::PackedCustody::prepare(
            plan,
            &self.general,
            self.predicates.has_compiled_preconditions(),
            eval,
            &mut usage,
            sink,
        )?;
        let base_usage = usage;
        let free = eval.builder().bound().saturating_sub(eval.builder().live());
        let stage_limit = free / 2;
        if !finding_bearing {
            sink.preflight_complete(eval)?;
        }
        let mut summary = loop {
            let result = self.traverse_general(
                parent,
                context,
                eval,
                scratch,
                Distribution::Stage {
                    sink: &mut StageSink(sink),
                    observes_disabled,
                    order: &mut order,
                    findings: finding_bearing.then_some(&mut findings),
                    rejected: &mut rejections,
                    packed: &mut packed,
                    overflowed: &mut overflowed,
                    stage_limit,
                    stage_retained: &mut stage_retained,
                    stage_usage: &mut usage,
                    base_usage,
                },
                owner,
            );
            match result {
                Ok(summary) => break summary,
                Err(StageStop::Local(failure))
                    if stage_retained != 0 && reselection::builder_pressure(&failure) =>
                {
                    order = order::CheckedOrder::default();
                    findings = preflight::Preflight::default();
                    rejections = preflight::RejectionWindow::default();
                    overflowed = true;
                    stage_retained = 0;
                    usage = base_usage;
                    sink.resize_producer(usage)?;
                    owner.charged_prefix = owner.candidates.used();
                }
                Err(StageStop::Local(failure)) => return Err(failure.into()),
                Err(StageStop::Provider(failure)) => return Err(failure),
            }
        };
        if !overflowed
            && order.holds_runs()
            && sink
                .producer_room()
                .is_some_and(|room| room.staged_output_slots == 0 || room.staged_output_bytes == 0)
        {
            order = order::CheckedOrder::default();
            findings = preflight::Preflight::default();
            rejections = preflight::RejectionWindow::default();
            usage = base_usage;
            sink.resize_producer(usage)?;
            overflowed = true;
        }
        if overflowed {
            use reselection::Phase;
            let phases = [
                finding_bearing.then_some(Phase::Findings),
                Some(Phase::Rejections),
                Some(Phase::Successors),
            ];
            for phase in phases.into_iter().flatten() {
                let mut projection = reselection::Reselection::new(phase);
                if matches!(owner.result_policy, ResultPolicy::AllResults) {
                    projection.distinguish_results();
                }
                loop {
                    let mut scan = |projection: &mut reselection::Reselection,
                                    eval: &mut EvalContext<'_>,
                                    sink: &mut S| {
                        let mut usage = projection.resident_usage(base_usage);
                        sink.resize_producer(usage)?;
                        let expanded = {
                            let mut capacity = StageCapacity {
                                usage: &mut usage,
                                resize: &mut |usage| sink.resize_producer(usage),
                            };
                            self.traverse_general(
                                parent,
                                context,
                                eval,
                                scratch,
                                Distribution::<NoSink>::Reselect {
                                    packed: &packed,
                                    projection,
                                    observes_disabled,
                                    capacity: &mut capacity,
                                },
                                owner,
                            )
                        };
                        projection.delivery_usage = usage;
                        expanded
                    };
                    if projection.rank_only() {
                        summary.finding |=
                            projection.drain_ranks(self, parent, context, eval, sink, scan)?;
                        break;
                    }
                    projection.start_page(eval);
                    match scan(&mut projection, eval, sink) {
                        Ok(_) => {}
                        Err(failure)
                            if reselection::builder_pressure(&failure)
                                && projection.downshift() =>
                        {
                            continue
                        }
                        Err(failure) => return Err(failure.into()),
                    }
                    if projection.begin_target() {
                        match scan(&mut projection, eval, sink) {
                            Ok(_) => {}
                            Err(failure)
                                if reselection::builder_pressure(&failure)
                                    && projection.downshift() =>
                            {
                                continue
                            }
                            Err(failure) => return Err(failure.into()),
                        }
                        if !projection.finished_target() {
                            return Err(stop(BROKEN).into());
                        }
                    }
                    let (more, finding) = projection.deliver(self, parent, context, eval, sink)?;
                    summary.finding |= finding;
                    if !more {
                        break;
                    }
                }
                if phase == Phase::Findings {
                    sink.preflight_complete(eval)?;
                }
            }
        } else {
            drop(packed);
            usage.merge_workspace_bytes = scratch.frame_arms.inner.resident_bytes();
            if finding_bearing {
                summary.finding = findings.publish_findings(eval, sink)?;
            }
            rejections.publish(eval, sink)?;
            let published = order.publish(
                self,
                parent,
                context,
                &mut scratch.successor,
                eval,
                sink,
                usage,
            );
            scratch.successor.clear_graph_component();
            published?;
        }
        record_action_flags(&self.action_execution, COMPLETED_STAGED);
        Ok(summary)
    }

    #[implements("FR-1097-AC-9")]
    pub(super) fn execute_streamed_choice<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
        ordinal: u128,
    ) -> Result<ExpansionSummary, S::Error> {
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        self.validate_general_parent(parent, context)?;
        if scratch.fixed_stage.owner.is_some() {
            scratch.fixed_stage = FixedStageWorkspace::default();
        }
        let mut usage = ResidentUsage {
            candidate_tile_rows: 1,
            candidate_tile_bytes: self.layout.row_schema().byte_len() as u128,
            merge_workspace_bytes: scratch.frame_arms.inner.resident_bytes(),
            ..ResidentUsage::default()
        };
        sink.resize_producer(usage)?;
        let prepared = scratch.frame_arms.prepare(self, eval, |bytes| {
            usage.merge_workspace_bytes = bytes;
            sink.resize_producer(usage)
        });
        usage.merge_workspace_bytes = scratch.frame_arms.inner.resident_bytes();
        let reconciled = sink.resize_producer(usage);
        prepared?;
        reconciled?;
        sink.preflight_complete(eval)?;
        let mut owner = ParentCursor::new(self, context, ResultPolicy::FirstResult)?;
        let summary = self.traverse_general(
            parent,
            context,
            eval,
            scratch,
            Distribution::Selected {
                sink,
                context,
                ordinal,
                usage: &mut usage,
            },
            &mut owner,
        )?;
        if !summary.enabled {
            return Err(stop(BROKEN).into());
        }
        Ok(summary)
    }

    fn prepare_general_workspace(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
    ) -> Result<(), ExpansionFailure> {
        self.validate_general_parent(parent, context)?;
        scratch.frame_arms.prepare(self, eval, |_| Ok(()))
    }

    fn validate_general_parent(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let (binding, _, _, expected) = context.relation.ok_or_else(|| stop(BROKEN))?;
        if context.phase() != ObservationPhase::Parent
            || !Arc::ptr_eq(context.owner, &self.system.observation_owner)
            || binding != self.binding
        {
            return Err(stop(BROKEN));
        }
        let exact = matches!(context.origin_custody, OriginCustody::Committed(_))
            || (context.origin_custody.is_authenticated()
                && (self.layout.has_reference_fields() || context.parent_origins.is_some()));
        let matches = if exact {
            std::ptr::eq(parent.bytes(), expected.bytes()) && parent == expected
        } else {
            self.layout
                .equivalent_rows(parent, &self.layout, expected)
                .map_err(read_failure)?
        };
        if !matches {
            return Err(stop(BROKEN));
        }
        Ok(())
    }

    fn traverse_general<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        distribution: Distribution<'_, S>,
        owner: &mut ParentCursor,
    ) -> Result<ExpansionSummary, S::Error> {
        let (binding, parent_id, visit, _) = context.relation.ok_or_else(|| stop(BROKEN))?;
        if (binding, parent_id, visit) != (owner.binding, owner.parent, owner.visit) {
            return Err(stop(BROKEN).into());
        }
        let out = &mut scratch.successor;
        let frame_arms = &mut scratch.frame_arms.inner;
        let prepared = &self.general;
        let mut traversal = Traversal {
            relation: self,
            parent,
            parent_origins: context.parent_origins,
            parent_id,
            visit,
            result_policy: owner.result_policy,
            candidates: &mut owner.candidates,
            charged_prefix: owner.charged_prefix,
            frame_dispatched: &mut owner.frame_dispatched,
            summary: ExpansionSummary::default(),
            distribution,
            stride: prepared.frame_stride,
            candidate_payload_bytes: 0,
            candidate_scratch_bytes: 0,
            execution: ActionObservation {
                reported: &self.action_execution,
                entered: 0,
            },
        };
        if matches!(traversal.distribution, Distribution::Direct { .. }) {
            let plan = prepared
                .packed_positions
                .as_ref()
                .ok_or_else(|| stop(BROKEN))?;
            let order = plan.direct_order().ok_or_else(|| stop(BROKEN))?;
            let builder = eval.builder().clone();
            if matches!(
                traversal.distribution,
                Distribution::Direct { staged: true, .. }
            ) {
                traversal.stage_fixed(plan, order, &mut scratch.fixed_stage, &builder, eval)?;
                traversal.execution.entered |= COMPLETED_STAGED;
                return Ok(traversal.summary);
            }
            for &rank in order {
                let action = prepared.action_at(rank)?;
                let position = plan.position(rank).ok_or_else(|| stop(BROKEN))?;
                traversal.direct_position(plan, position, action, rank, &builder, eval)?;
            }
            traversal.execution.entered |= COMPLETED_DIRECT;
            return Ok(traversal.summary);
        }
        let members = live_members(self.system, &self.layout, parent, eval)?;
        let observations = RowObservations::new(
            self.system,
            &self.layout,
            (parent, context.parent_origins),
            None,
            eval,
        )?;
        let selected = traversal
            .distribution
            .ordinal()
            .map(|ordinal| ordinal / prepared.frame_stride);
        let actions = match selected {
            Some(binding) => std::slice::from_ref(prepared.action_at(binding)?),
            None => &prepared.actions,
        };
        for action in actions {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let active = self
                .layout
                .variant(parent, &action.object)
                .map_err(read_failure)?;
            if !active.is_some_and(|variant| {
                self.system.type_key_of(&action.receiver) == Some(variant.declaration())
            }) {
                continue;
            }
            let bindings = selected.map_or_else(|| action.bindings.clone(), |rank| rank..rank + 1);
            for rank in bindings {
                let packed = prepared
                    .packed_positions
                    .as_ref()
                    .filter(|plan| {
                        plan.plan.fixed_root().is_none()
                            && self.root_limits == *eval.bounds().limits()
                            && plan.admits_parent(parent)
                    })
                    .filter(|_| traversal.distribution.has_packed_custody())
                    .and_then(|plan| plan.position(rank).map(|position| (plan, position)));
                let ordinary_arguments = packed
                    .is_none()
                    .then(|| action.arguments_at(rank, eval))
                    .transpose()?;
                let arguments = match packed {
                    Some((_, position)) => position.arguments.as_slice(),
                    None => ordinary_arguments.as_deref().ok_or_else(|| stop(BROKEN))?,
                };
                let mut live_arguments = true;
                for (_, value) in arguments.iter() {
                    let live = |reference: &ObjectReference| {
                        members.iter().any(|(_, member)| *member == reference)
                    };
                    let admitted = super::origins::visit_references(
                        value,
                        self.system.types,
                        false,
                        eval,
                        |reference, _| Ok(live(reference)),
                    )?;
                    if !admitted {
                        live_arguments = false;
                        break;
                    }
                }
                if !live_arguments {
                    continue;
                }
                let revisited = traversal.charged_prefix != 0;
                traversal.charge_binding(eval)?;
                let multiple_results = matches!(traversal.result_policy, ResultPolicy::AllResults)
                    && action.application.declaration.result().is_some();
                let invocation = Invocation {
                    action,
                    frame: action
                        .frame(!multiple_results && self.root_limits == *eval.bounds().limits()),
                    rank,
                    arguments,
                    observations: &observations,
                    revisited,
                };
                let invoked =
                    traversal.invocation(invocation, packed, &members, out, frame_arms, eval);
                let released = traversal.release_candidate_payloads(out);
                out.clear_graph_component();
                invoked?;
                released?;
                if traversal.distribution.finished_target() {
                    return Ok(traversal.summary);
                }
                if let Distribution::Choices(preflight) = &mut traversal.distribution {
                    preflight.event(
                        preflight::Event::CompleteGroup {
                            binding: rank,
                            arguments: ordinary_arguments.ok_or_else(|| stop(BROKEN))?,
                        },
                        eval,
                    )?;
                }
            }
        }
        Ok(traversal.summary)
    }
}

struct Invocation<'a> {
    action: &'a ActionBinding<'a>,
    frame: InvocationFrame<'a>,
    rank: u128,
    arguments: &'a [(String, Value)],
    observations: &'a RowObservations<'a>,
    revisited: bool,
}

enum InvocationResults<'a> {
    Unit,
    Constants(&'a frames::OrderedValues),
    Ordered(frames::OrderedValues),
}

impl<'a> InvocationResults<'a> {
    fn prepare(
        system: &ModelSystem<'_>,
        action: &'a ActionBinding<'_>,
        references: &[ObjectReference],
        eval: &mut EvalContext<'_>,
        policy: ResultPolicy,
    ) -> Result<Self, ExpansionFailure> {
        let Some(ty) = action.application.declaration.result() else {
            return Ok(Self::Unit);
        };
        let domain =
            if matches!(policy, ResultPolicy::FirstResult) && action.prepared_frame().is_some() {
                if let Some(constants) = action
                    .prepared_frame()
                    .and_then(|frame| frame.results.as_ref())
                {
                    return Ok(Self::Constants(constants));
                }
                system.lowered_value_domain(ty, references, eval)?
            } else {
                system.value_domain(ty, references, eval)?
            };
        if let Some(domain) = domain {
            let ordered = frames::ordered_domain_results(&domain, system.typing(), eval)?;
            return Ok(Self::Ordered(ordered));
        }
        if let Some(constants) = action
            .prepared_frame()
            .and_then(|frame| frame.results.as_ref())
        {
            return Ok(Self::Constants(constants));
        }
        let application = action.application;
        let values = if let Some(package) = system.source_package() {
            system.finite_native_result_values(
                package,
                &application.declaring,
                &application.name,
                ty,
                eval,
            )?
        } else {
            system
                .finite_package_result_values(&application.declaring, &application.name, ty, eval)
                .map_err(|failure| match failure.into_stop() {
                    Ok(record) => ExpansionFailure::Stopped(record),
                    Err(super::super::PendingPackageForm::Allocation { requested_bytes }) => {
                        ExpansionFailure::allocation(requested_bytes)
                    }
                    Err(super::super::PendingPackageForm::Fault(code)) => {
                        ExpansionFailure::fault(code)
                    }
                    Err(_) => stop(BROKEN),
                })?
        };
        let values = values.ok_or_else(|| stop(BROKEN))?;
        Ok(Self::Ordered(values.into_ordered(system.typing(), eval)?))
    }

    fn len(&self) -> u128 {
        match self {
            Self::Unit => 1,
            Self::Constants(values) => values.len() as u128,
            Self::Ordered(values) => values.len() as u128,
        }
    }

    fn value(&self, rank: u128, eval: &EvalContext<'_>) -> Result<Option<Value>, ExpansionFailure> {
        let values = match self {
            Self::Unit => return Ok(None),
            Self::Constants(values) => *values,
            Self::Ordered(values) => values,
        };
        let rank = usize::try_from(rank).map_err(|_| stop(BROKEN))?;
        values
            .get(rank)
            .map(|value| value.checked_copy(eval.bounds()))
            .transpose()
            .map_err(ExpansionFailure::from_stop)
    }
}

impl Invocation<'_> {
    #[implements("FR-120-AC-44")]
    fn narrowing(
        &self,
        system: &ModelSystem<'_>,
        live: &[Member<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<frames::Narrowing>, ExpansionFailure> {
        let application = self.action.application;
        let narrow = match self.frame {
            InvocationFrame::Interpreted(frame) => frame.narrow,
            InvocationFrame::Compiled(frame) => frame.narrow,
        };
        if !narrow {
            return Ok(None);
        }
        let result = if let Some(ty) = application.declaration.result() {
            let references = try_collect(live.iter().map(|(_, reference)| (*reference).clone()))?;
            let prepared = self.action.prepared_frame();
            if let Some(results) = prepared.and_then(|frame| frame.results.as_ref()) {
                let Some(first) = results.get(0) else {
                    return Ok(None);
                };
                Some(
                    first
                        .checked_copy(ctx.bounds())
                        .map_err(ExpansionFailure::from_stop)?,
                )
            } else {
                let domain = if prepared.is_some() {
                    system.lowered_value_domain(ty, &references, ctx)?
                } else {
                    system.value_domain(ty, &references, ctx)?
                };
                let Some(domain) = domain else {
                    return Ok(None);
                };
                let Some(first) = domain.nth(0, ctx).map_err(construction_stop)? else {
                    return Ok(None);
                };
                Some(first)
            }
        } else {
            None
        };
        let slot = |target: &crate::value::PostField| {
            let reference = match &target.argument {
                Some(argument) => live.iter().find(|(_, reference)| *reference == argument)?.1,
                None => &self.action.receiver,
            };
            Some((
                reference,
                frames::resolve_target_field(system, reference, target)?,
            ))
        };
        let mut narrowing = frames::Narrowing::default();
        for &index in &application.clauses.post {
            let found = self.observations.post_targets(
                system,
                &system.clauses.postconditions[index],
                &self.action.receiver,
                self.arguments,
                result.as_ref(),
                &|field| slot(field).is_some(),
                ctx,
            )?;
            if !narrowing.add_clause(
                found,
                slot,
                |_, _| Ok(()),
                || ctx.bounds().poll().map_err(ExpansionFailure::from_stop),
            )? {
                return Ok(None);
            }
        }
        Ok(Some(narrowing))
    }
}

// The choice-group consumer deliberately retains its full group. Expansion
// Grouped, exhaustive and selected delivery share the same invocation walk.
enum Distribution<'a, S> {
    Choices(&'a mut preflight::Preflight),
    Direct {
        sink: &'a mut S,
        context: &'a ObservationContext<'a>,
        staged: bool,
    },
    Stage {
        sink: &'a mut S,
        observes_disabled: bool,
        order: &'a mut order::CheckedOrder,
        findings: Option<&'a mut preflight::Preflight>,
        rejected: &'a mut preflight::RejectionWindow,
        packed: &'a mut reselection::PackedCustody,
        overflowed: &'a mut bool,
        stage_limit: u64,
        stage_retained: &'a mut u64,
        stage_usage: &'a mut ResidentUsage,
        base_usage: ResidentUsage,
    },
    Reselect {
        packed: &'a reselection::PackedCustody,
        projection: &'a mut reselection::Reselection,
        observes_disabled: bool,
        capacity: &'a mut StageCapacity<'a>,
    },
    Selected {
        sink: &'a mut S,
        context: &'a ObservationContext<'a>,
        ordinal: u128,
        usage: &'a mut ResidentUsage,
    },
}

impl<S: SuccessorSink> Distribution<'_, S> {
    fn merge_workspace_bytes(&self) -> u128 {
        match self {
            Self::Stage {
                stage_usage: usage, ..
            }
            | Self::Selected { usage, .. } => usage.merge_workspace_bytes,
            Self::Reselect { capacity, .. } => capacity.usage.merge_workspace_bytes,
            Self::Choices(_) | Self::Direct { .. } => 0,
        }
    }

    fn resize_merge_workspace(&mut self, bytes: u128) -> Result<(), ExpansionFailure> {
        match self {
            Self::Stage {
                stage_usage: usage,
                sink,
                ..
            }
            | Self::Selected { usage, sink, .. } => {
                let mut next = **usage;
                next.merge_workspace_bytes = bytes;
                sink.resize_producer(next)?;
                **usage = next;
                Ok(())
            }
            Self::Reselect { capacity, .. } => capacity.set_merge(bytes),
            Self::Choices(_) | Self::Direct { .. } => Ok(()),
        }
    }

    fn resize_candidate(
        &mut self,
        fixed_bytes: usize,
        payload_bytes: u128,
        prior_scratch: u128,
        scratch: u128,
    ) -> Result<(), ExpansionFailure> {
        let candidate_bytes = fixed_bytes as u128 + payload_bytes;
        match self {
            Self::Stage {
                sink, stage_usage, ..
            } => {
                let mut next = **stage_usage;
                next.candidate_tile_bytes = candidate_bytes;
                next.merge_workspace_bytes = next.merge_workspace_bytes - prior_scratch + scratch;
                sink.resize_producer(next)?;
                **stage_usage = next;
                Ok(())
            }
            Self::Reselect { capacity, .. } => {
                let mut next = *capacity.usage;
                next.candidate_tile_bytes = candidate_bytes;
                next.merge_workspace_bytes = next.merge_workspace_bytes - prior_scratch + scratch;
                capacity.restore(next)
            }
            Self::Selected { sink, usage, .. } => {
                let mut next = **usage;
                next.candidate_tile_bytes = candidate_bytes;
                next.merge_workspace_bytes = next.merge_workspace_bytes - prior_scratch + scratch;
                sink.resize_producer(next)?;
                **usage = next;
                Ok(())
            }
            Self::Choices(_) | Self::Direct { .. } => Ok(()),
        }
    }

    fn has_packed_custody(&self) -> bool {
        match self {
            Self::Stage { packed, .. } => packed.enabled(),
            Self::Reselect { packed, .. } => packed.enabled(),
            _ => false,
        }
    }

    fn reselecting(&self) -> bool {
        matches!(self, Self::Reselect { .. })
    }

    fn finished_target(&self) -> bool {
        matches!(self, Self::Reselect { projection, .. } if projection.finished_target())
    }

    fn allows_opaque_predicates(&self) -> bool {
        // A staged parent can need any demanded exact predicate a second
        // time. No retained provider-outcome space was admitted for these
        // expression sites, so select their exact readers before demand.
        !matches!(self, Self::Stage { .. } | Self::Reselect { .. })
    }

    fn pre_predicate(&self, binding: u128, clause: usize) -> Option<Option<bool>> {
        match self {
            Self::Stage { packed, .. } => packed.pre(binding, clause),
            Self::Reselect { packed, .. } => packed.pre(binding, clause),
            _ => None,
        }
    }

    fn remember_pre_predicate(
        &mut self,
        binding: u128,
        clause: usize,
        value: &contracts::ClauseEvaluationVerdict,
    ) {
        if let Self::Stage { packed, .. } = self {
            match value {
                contracts::ClauseEvaluationVerdict::True => packed.save_pre(binding, clause, true),
                contracts::ClauseEvaluationVerdict::False => {
                    packed.save_pre(binding, clause, false)
                }
                _ => {}
            }
        }
    }

    fn owner_overflowed(&self) -> bool {
        matches!(self, Self::Stage { overflowed, .. } if **overflowed)
    }

    fn validate_staged_post(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        row: RowRef<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let Self::Stage {
            stage_usage, sink, ..
        } = self
        else {
            return Err(stop(BROKEN));
        };
        funded_validate_post(
            relation,
            row,
            &mut StageCapacity {
                usage: stage_usage,
                resize: &mut |next| sink.resize_producer(next),
            },
            eval,
        )
    }

    fn absorb_bulk_pressure(&mut self, failure: ExpansionFailure) -> Result<(), ExpansionFailure> {
        if !reselection::builder_pressure(&failure) && !output_pressure(&failure) {
            return Err(failure);
        }
        if !matches!(self, Self::Stage { .. }) {
            return Err(failure);
        }
        self.discard_bulk();
        Ok(())
    }

    fn record_stage_growth(&mut self, before: u64, eval: &EvalContext<'_>) {
        let Self::Stage {
            stage_limit,
            stage_retained,
            overflowed,
            ..
        } = self
        else {
            return;
        };
        if **overflowed {
            return;
        }
        let after = eval.builder().live();
        **stage_retained = stage_retained
            .saturating_add(after.saturating_sub(before))
            .saturating_sub(before.saturating_sub(after));
        if **stage_retained > *stage_limit {
            self.discard_bulk();
        }
    }

    fn discard_bulk(&mut self) {
        if let Self::Stage {
            order,
            findings,
            rejected,
            overflowed,
            stage_retained,
            stage_usage,
            base_usage,
            sink,
            ..
        } = self
        {
            **order = order::CheckedOrder::default();
            if let Some(findings) = findings {
                **findings = preflight::Preflight::default();
            }
            **rejected = preflight::RejectionWindow::default();
            **stage_retained = 0;
            **overflowed = true;
            let candidate_tile_bytes = stage_usage.candidate_tile_bytes;
            **stage_usage = ResidentUsage {
                candidate_tile_bytes,
                ..*base_usage
            };
            // Lowering this lease only returns storage to the coordinator.
            let _ = sink.resize_producer(**stage_usage);
        }
    }

    fn observes_disabled(&self) -> bool {
        matches!(
            self,
            Self::Stage {
                observes_disabled: true,
                ..
            } | Self::Reselect {
                observes_disabled: true,
                ..
            }
        )
    }

    fn ordinal(&self) -> Option<u128> {
        match self {
            Self::Selected { ordinal, .. } => Some(*ordinal),
            Self::Reselect { projection, .. } => projection.selected_successor(),
            _ => None,
        }
    }
}

struct NoSink;

// Provider custody, semantic charges, and every bounded projection stay
// bound to the same original relation and parent visit.
struct ParentCursor {
    binding: u64,
    parent: NativeParentOrdinal,
    visit: u64,
    result_policy: ResultPolicy,
    candidates: NativeCandidateMeter,
    charged_prefix: u64,
    frame_dispatched: Option<u128>,
}

impl ParentCursor {
    fn new(
        relation: &BorrowedRelation<'_, '_>,
        context: &ObservationContext<'_>,
        result_policy: ResultPolicy,
    ) -> Result<Self, ExpansionFailure> {
        let (binding, parent, visit, _) = context.relation.ok_or_else(|| stop(BROKEN))?;
        if binding != relation.binding {
            return Err(stop(BROKEN));
        }
        Ok(Self {
            binding,
            parent,
            visit,
            result_policy,
            candidates: relation.system.native_candidate_meter(),
            charged_prefix: 0,
            frame_dispatched: None,
        })
    }
}

impl SuccessorSink for NoSink {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        _: ExpansionEvent<'_>,
        _: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        Err(stop(BROKEN))
    }
}

struct StageSink<'a, S>(&'a mut S);

enum StageStop<E> {
    Local(ExpansionFailure),
    Provider(E),
}

impl<E> From<ExpansionFailure> for StageStop<E> {
    fn from(failure: ExpansionFailure) -> Self {
        Self::Local(failure)
    }
}

impl<S: SuccessorSink> SuccessorSink for StageSink<'_, S> {
    type Error = StageStop<S::Error>;

    fn native_provider_failure(&mut self, stop: NativeExpansionProviderStop) -> Self::Error {
        StageStop::Provider(self.0.native_provider_failure(stop))
    }

    fn resize_producer(&mut self, usage: ResidentUsage) -> Result<(), ExpansionFailure> {
        self.0.resize_producer(usage)
    }

    fn observe(
        &mut self,
        _: ExpansionEvent<'_>,
        _: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        Err(stop(BROKEN).into())
    }
}

struct Traversal<'a, 's, 'm, 'output, 'cursor, S> {
    relation: &'a BorrowedRelation<'s, 'm>,
    parent: RowRef<'a>,
    parent_origins: Option<&'a fsl_semantics::model::object_environment::ReferenceOriginIndices>,
    parent_id: NativeParentOrdinal,
    visit: u64,
    result_policy: ResultPolicy,
    candidates: &'cursor mut NativeCandidateMeter,
    charged_prefix: u64,
    frame_dispatched: &'cursor mut Option<u128>,
    summary: ExpansionSummary,
    distribution: Distribution<'output, S>,
    stride: u128,
    candidate_payload_bytes: u128,
    candidate_scratch_bytes: u128,
    execution: ActionObservation<'a>,
}

const PACKED_STAGED: u16 = 4;
const PACKED_DIRECT: u16 = 8;
const COMPLETED_STAGED: u16 = 16;
const COMPLETED_DIRECT: u16 = 32;
const ENTERED_STAGED: u16 = 64;
const ENTERED_DIRECT: u16 = 128;
const SCALAR_SPECIALIZED: u16 = 256;

/// Delivery modes that finished an exhaustive parent expansion on this relation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CompletedDelivery {
    /// A parent completed through direct delivery.
    pub direct: bool,
    /// A parent completed through staged delivery, including exact evaluation.
    pub staged: bool,
    /// Width in bytes of the fixed portion of each row in the relation.
    pub row_stride_bytes: usize,
    /// Logical bits in the fixed portion, excluding trailing padding.
    pub row_bits: usize,
}

struct ActionObservation<'a> {
    reported: &'a std::sync::atomic::AtomicU16,
    entered: u16,
}

impl Drop for ActionObservation<'_> {
    fn drop(&mut self) {
        record_action_flags(self.reported, self.entered);
    }
}

fn record_action_flags(reported: &std::sync::atomic::AtomicU16, flags: u16) {
    use std::sync::atomic::Ordering;
    if flags != 0 && flags & !reported.load(Ordering::Relaxed) != 0 {
        reported.fetch_or(flags, Ordering::Relaxed);
    }
}

impl BorrowedRelation<'_, '_> {
    /// Report completed exhaustive delivery and the prepared row dimensions.
    /// A failed or interrupted parent contributes no completed delivery mode.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    pub fn completed_delivery(&self) -> Option<CompletedDelivery> {
        self.delivery_modes(COMPLETED_DIRECT, COMPLETED_STAGED)
    }

    /// Modes entered by exhaustive expansion, including an interrupted first
    /// parent. Scalar execution has its own observation at the provider call.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    pub fn entered_delivery(&self) -> Option<CompletedDelivery> {
        self.delivery_modes(ENTERED_DIRECT, ENTERED_STAGED)
    }

    fn delivery_modes(&self, direct_flag: u16, staged_flag: u16) -> Option<CompletedDelivery> {
        let observed = self
            .action_execution
            .load(std::sync::atomic::Ordering::Relaxed);
        let direct = observed & direct_flag != 0;
        let staged = observed & staged_flag != 0;
        let schema = self.layout.row_schema();
        (direct || staged).then_some(CompletedDelivery {
            direct,
            staged,
            row_stride_bytes: schema.byte_len(),
            row_bits: schema.bit_len(),
        })
    }

    /// Whether a register-specialized action was invoked, including on a
    /// stopped parent. Fixed-stride executors can stage an eight-byte row too.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    pub fn scalar_specialized(&self) -> bool {
        self.action_execution
            .load(std::sync::atomic::Ordering::Relaxed)
            & SCALAR_SPECIALIZED
            != 0
    }

    /// Whether a packed action actually ran in staged or direct delivery,
    /// respectively, during expansion of this relation.
    pub fn packed_action_execution(&self) -> (bool, bool) {
        let observed = self
            .action_execution
            .load(std::sync::atomic::Ordering::Relaxed);
        (observed & PACKED_STAGED != 0, observed & PACKED_DIRECT != 0)
    }
}

impl<S: SuccessorSink> Traversal<'_, '_, '_, '_, '_, S> {
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    fn direct_position(
        &mut self,
        plan: &PackedPositions<'_>,
        position: &packed_positions::Position<'_>,
        action: &ActionBinding<'_>,
        binding: u128,
        builder: &filament_exact::StorageBudget,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), S::Error> {
        let mut bytes = [0_u8; 8];
        let Some((choice, tail)) =
            self.check_prepared_position(plan, position, binding, &mut bytes, true, eval)?
        else {
            return Ok(());
        };
        self.emit_prepared_position(
            plan, position, action, binding, choice, &bytes, builder, eval,
        )?;
        self.charge_attempt_range(tail, eval)?;
        Ok(())
    }

    fn stage_fixed(
        &mut self,
        plan: &PackedPositions<'_>,
        order: &[u128],
        stage: &mut FixedStageWorkspace,
        builder: &filament_exact::StorageBudget,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), S::Error> {
        let stride = self.parent.bytes().len();
        let mut preflight_pending = true;
        // The prepared order is canonical and this route has no parent
        // findings. Completed pages are an eligible publication prefix.
        for &binding in order {
            let position = plan.position(binding).ok_or_else(|| stop(BROKEN))?;
            let offset = stage.occurrences.len() * stride;
            let post = &mut stage.rows.as_mut_slice()[offset..offset + stride];
            if let Some((choice, tail)) =
                self.check_prepared_position(plan, position, binding, post, true, eval)?
            {
                self.charge_attempt_range(tail, eval)?;
                if stage.page_capacity == 0 {
                    self.finish_fixed_preflight(&mut preflight_pending, eval)?;
                    let action = self.relation.general.action_at(binding)?;
                    self.emit_prepared_position(
                        plan, position, action, binding, choice, post, builder, eval,
                    )?;
                } else {
                    stage.occurrences.push((binding, choice), eval)?;
                    if stage.occurrences.len() == stage.page_capacity {
                        self.finish_fixed_preflight(&mut preflight_pending, eval)?;
                        self.publish_fixed_page(plan, stage, builder, eval)?;
                        stage.occurrences.clear();
                    }
                }
            }
        }
        self.finish_fixed_preflight(&mut preflight_pending, eval)?;
        self.publish_fixed_page(plan, stage, builder, eval)?;
        stage.occurrences.clear();
        Ok(())
    }

    fn finish_fixed_preflight(
        &mut self,
        pending: &mut bool,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), S::Error> {
        if std::mem::take(pending) {
            let Distribution::Direct { sink, .. } = &mut self.distribution else {
                return Err(stop(BROKEN).into());
            };
            sink.preflight_complete(eval)?;
        }
        Ok(())
    }

    fn publish_fixed_page(
        &mut self,
        plan: &PackedPositions<'_>,
        stage: &FixedStageWorkspace,
        builder: &filament_exact::StorageBudget,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), S::Error> {
        for ((binding, choice), row) in stage
            .occurrences
            .iter()
            .copied()
            .zip(stage.rows.chunks_exact(self.parent.bytes().len()))
        {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let action = self.relation.general.action_at(binding)?;
            let position = plan.position(binding).ok_or_else(|| stop(BROKEN))?;
            self.emit_prepared_position(
                plan, position, action, binding, choice, row, builder, eval,
            )?;
        }
        Ok(())
    }

    // The charge after a successful candidate remains a separate operation:
    // the direct visitor can stop at the loan, while staged publication first
    // completes the parent.
    fn check_prepared_position(
        &mut self,
        plan: &PackedPositions<'_>,
        position: &packed_positions::Position<'_>,
        binding: u128,
        bytes: &mut [u8],
        charge: bool,
        eval: &EvalContext<'_>,
    ) -> Result<Option<(u128, u128)>, S::Error> {
        let malformed = NativeKernelProviderFailure::MalformedOutput;
        let start = binding * self.stride;
        let frame = position.direct_frame().ok_or_else(|| stop(BROKEN))?;
        if charge {
            self.charge_binding(eval)?;
        } else {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        }
        let outcome = self.execute_packed_position(plan, position, bytes, start)?;
        if let Some(probe) = self.relation.system.input().native_probe() {
            probe.borrowed_operation(true);
        }
        let choice = match outcome {
            NativeScalarPositionOutcome::PreconditionFalse => {
                if charge {
                    self.summary.candidates += 1;
                }
                return Ok(None);
            }
            NativeScalarPositionOutcome::PostconditionFalse => {
                if charge {
                    self.charge_attempt_range(frame.width, eval)?;
                }
                return Ok(None);
            }
            NativeScalarPositionOutcome::Enabled => position
                .direct_rank(frame, bytes)
                .ok_or_else(|| self.provider_failure(start, malformed))?,
        };
        if charge {
            self.charge_attempt_range(choice + 1, eval)?;
        }
        if matches!(self.distribution, Distribution::Direct { staged: true, .. }) {
            self.relation
                .layout
                .validate(bytes)
                .map_err(|_| self.provider_failure(start + choice, malformed))?;
        }
        Ok(Some((choice, frame.width - choice - 1)))
    }

    fn emit_prepared_position(
        &mut self,
        plan: &PackedPositions<'_>,
        position: &packed_positions::Position<'_>,
        action: &ActionBinding<'_>,
        binding: u128,
        choice: u128,
        bytes: &[u8],
        builder: &filament_exact::StorageBudget,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), S::Error> {
        let layout = &*self.relation.layout;
        let malformed = NativeKernelProviderFailure::MalformedOutput;
        let ordinal = binding * self.stride + choice;
        let post_state = layout
            .validate(bytes)
            .map_err(|_| self.provider_failure(ordinal, malformed))?;
        let label = plan
            .label(position)
            .ok_or_else(|| self.provider_failure(ordinal, malformed))?;
        let mut arguments = [ValueRef::Bool(false); 4];
        for (out, (_, argument)) in arguments.iter_mut().zip(&position.arguments) {
            *out = match argument {
                Value::Boolean(value) => ValueRef::Bool(*value),
                Value::Integer(value) => ValueRef::BoundedInteger {
                    lower: value,
                    offset: 0,
                },
                _ => return Err(stop(BROKEN).into()),
            };
        }
        let Distribution::Direct { sink, context, .. } = &mut self.distribution else {
            return Err(stop(BROKEN).into());
        };
        let effects = packed_positions::PackedEffects {
            layout,
            post: post_state,
            action,
            position,
            bounds: eval.bounds(),
            builder,
            values: Default::default(),
        };
        let step = StepRef {
            parent: self.parent,
            post_state,
            occurrence: ActionOccurrence::general(
                self.relation.binding,
                self.parent_id,
                self.visit,
                NativeRowOrdinal(ordinal),
            ),
            operation: &action.application.key,
            receiver: Some(&action.receiver),
            arguments: &arguments[..position.arguments.len()],
            exact_arguments: &position.arguments,
            argument_ranks: &position.ranks,
            choice: NativeRank::Present(choice),
            result: None,
            exact_result: None,
            effects: StepEffects::Deferred(&effects),
            prepared: None,
            parent_origins: context.parent_origins,
            origins: context.parent_origins,
            authenticated_origins: context.origin_custody.is_authenticated(),
            history: context.history,
            clocks: context.clocks,
            label,
        };
        sink.observe(
            if bytes == self.parent.bytes() {
                ExpansionEvent::EnabledSelfLoop(step)
            } else {
                ExpansionEvent::Enabled(step)
            },
            eval,
        )?;
        self.summary.enabled = true;
        Ok(())
    }

    // A packed position and an interpreted invocation have the same binding
    // identity. Candidate metering also covers each result and frame rank.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    fn charge_binding(&mut self, eval: &EvalContext<'_>) -> Result<(), ExpansionFailure> {
        self.charge_attempt(eval)?;
        #[cfg(feature = "engine-probe")]
        if !self.distribution.reselecting() {
            self.summary.binding_positions += 1;
        }
        Ok(())
    }

    fn charge_attempt(&mut self, eval: &EvalContext<'_>) -> Result<(), ExpansionFailure> {
        if self.distribution.reselecting() {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)
        } else if self.charged_prefix != 0 {
            self.charged_prefix -= 1;
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)
        } else {
            self.candidates.advance(eval)
        }
    }

    fn charge_attempt_range(
        &mut self,
        count: u128,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        if count == 0 {
            return Ok(());
        }
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        if self.distribution.reselecting() {
            return Ok(());
        }
        let repeated = count.min(u128::from(self.charged_prefix)) as u64;
        self.charged_prefix -= repeated;
        let new = count - u128::from(repeated);
        let limit = self.candidates.limit();
        let used = self.candidates.used();
        if new > u128::from(limit - used) {
            self.candidates.position = limit;
            return Err(super::super::walk::exhausted(
                crate::simulation::ExpansionLimit::MaxCandidates,
                limit,
                limit.saturating_add(1),
            ));
        }
        let charged = u64::try_from(new).map_err(|_| stop(BROKEN))?;
        self.candidates.position = used + charged;
        self.summary.candidates += charged + repeated;
        Ok(())
    }

    fn occurrence(&self, ordinal: u128) -> ActionOccurrence {
        ActionOccurrence::general(
            self.relation.binding,
            self.parent_id,
            self.visit,
            NativeRowOrdinal(ordinal),
        )
    }

    fn release_candidate_payloads(
        &mut self,
        out: &mut CheckedRowBuffer,
    ) -> Result<(), ExpansionFailure> {
        if self.candidate_payload_bytes == 0 && self.candidate_scratch_bytes == 0 {
            return Ok(());
        }
        if self.candidate_payload_bytes != 0 {
            out.discard_candidate_payloads();
        }
        self.candidate_payload_bytes = 0;
        self.distribution.resize_candidate(
            self.relation.layout.row_schema().byte_len(),
            0,
            std::mem::take(&mut self.candidate_scratch_bytes),
            0,
        )
    }

    fn invocation(
        &mut self,
        invocation: Invocation<'_>,
        packed: Option<(&PackedPositions<'_>, &packed_positions::Position<'_>)>,
        live: &[Member<'_>],
        out: &mut CheckedRowBuffer,
        frame_arms: &mut lowering::FrameArmScratch,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), S::Error> {
        let system = self.relation.system;
        let start = invocation.rank * self.stride;
        let selected = self.distribution.ordinal().map(|ordinal| ordinal - start);
        let (compiled, alternatives) = match invocation.frame {
            InvocationFrame::Interpreted(_) => (false, None),
            InvocationFrame::Compiled(_) => (true, invocation.action.alternatives.as_ref()),
        };
        let mut packed_post = [0_u8; 8];
        let mut executed = false;
        let outcome = match (&self.distribution, packed) {
            (
                Distribution::Reselect {
                    packed: custody, ..
                },
                Some((_, position)),
            ) => {
                let saved = custody
                    .read(position.custody_index)
                    .ok_or_else(|| stop(BROKEN))?;
                packed_post = saved.post;
                Some(saved.phase)
            }
            (_, Some((plan, position))) => {
                let saved = match &self.distribution {
                    Distribution::Stage { packed, .. } => packed.read(position.custody_index),
                    _ => None,
                };
                if let Some(saved) = saved {
                    packed_post = saved.post;
                    Some(saved.phase)
                } else {
                    let phase =
                        self.execute_packed_position(plan, position, &mut packed_post, start)?;
                    executed = true;
                    if let Distribution::Stage {
                        packed: custody, ..
                    } = &mut self.distribution
                    {
                        custody.save(
                            position.custody_index,
                            reselection::PackedOutcome {
                                phase,
                                post: packed_post,
                            },
                        )?;
                    }
                    Some(phase)
                }
            }
            (_, None) => None,
        };
        if executed {
            if let Some(probe) = system.input().native_probe() {
                probe.borrowed_operation(true);
            }
        }
        let verdict = match outcome {
            Some(NativeScalarPositionOutcome::PreconditionFalse) => Verdict::False,
            Some(_) => Verdict::True,
            None => evaluate(
                self.relation,
                &invocation,
                invocation.observations,
                true,
                None,
                &mut self.distribution,
                eval,
            )?,
        };
        let occurrence = self.occurrence(start);
        match verdict {
            Verdict::True => {}
            Verdict::False => {
                self.summary.candidates += 1;
                return self.reject(occurrence, None, eval);
            }
            Verdict::Partial(partials) => {
                self.summary.candidates += 1;
                let rejected =
                    self.record_findings(&invocation, occurrence, None, partials, eval)?;
                return self.reject(occurrence, rejected, eval);
            }
        }
        if outcome.is_none() && !self.distribution.reselecting() {
            self.execution.entered |= if compiled {
                super::compiled_rows::COMPILED
            } else {
                super::compiled_rows::INTERPRETED
            };
            if self
                .frame_dispatched
                .is_none_or(|last| last < invocation.rank)
            {
                *self.frame_dispatched = Some(invocation.rank);
                if let Some(probe) = system.input().native_probe() {
                    probe.borrowed_operation(compiled);
                }
            }
        }
        // Narrowing rejects every clause that reads the result slot. Its
        // proven writes therefore apply to every accepted result.
        let narrowing = invocation.narrowing(system, live, eval)?;
        let mut local = 0_u128;
        let membership = Membership::of(system, &invocation, live, eval)?;
        let mut deletion_radices = Scratch::default();
        let mut deletion_digits = Scratch::default();
        deletion_radices.resize(membership.deletions.len(), 2, eval)?;
        deletion_digits.resize(deletion_radices.len(), 0, eval)?;
        let mut deletions = Odometer::borrowed(&deletion_radices, deletion_digits.as_mut_slice());

        let mut creation_radices = Scratch::default();
        let mut creation_digits = Scratch::default();
        creation_radices.replace(
            membership
                .creations
                .iter()
                .map(|slot| slot.variants.len() as u128 + 1),
            eval,
        )?;
        creation_digits.resize(creation_radices.len(), 0, eval)?;

        let mut removed = Scratch::default();
        let mut created = Scratch::default();
        let mut frame_digits = Scratch::default();
        let mut assignment = Scratch::default();
        let mut transition = None;
        while let Some(deleted) = deletions.next_borrowed() {
            if self.distribution.finished_target() {
                return Ok(());
            }
            removed.replace(
                membership
                    .deletions
                    .iter()
                    .zip(deleted)
                    .filter_map(|(&member, &flag)| (flag != 0).then_some(member)),
                eval,
            )?;
            let mut creations =
                Odometer::borrowed(&creation_radices, creation_digits.as_mut_slice());
            while let Some(digits) = creations.next_borrowed() {
                if self.distribution.finished_target() {
                    return Ok(());
                }
                let frame_base = local;
                created.replace(
                    membership
                        .creations
                        .iter()
                        .zip(digits)
                        .filter_map(|(slot, digit)| {
                            digit
                                .checked_sub(1)
                                .and_then(|digit| slot.variants.get(digit as usize))
                                .map(|reference| (&slot.population, reference))
                        }),
                    eval,
                )?;
                let mut frame = Frame::of(
                    system,
                    &invocation,
                    live,
                    &removed,
                    &created,
                    narrowing.as_ref(),
                    eval,
                )?;
                if packed.is_none()
                    && membership.deletions.is_empty()
                    && membership.creations.is_empty()
                    && frame.width() <= u128::from(self.candidates.limit() - self.candidates.used())
                    && !self.distribution.owner_overflowed()
                {
                    if let Distribution::Stage {
                        order,
                        stage_usage,
                        sink,
                        ..
                    } = &mut self.distribution
                    {
                        let mut capacity = StageCapacity {
                            usage: stage_usage,
                            resize: &mut |usage| sink.resize_producer(usage),
                        };
                        match order.stage_unconditional(
                            self.relation,
                            &invocation,
                            &mut frame,
                            &mut capacity,
                            eval,
                        ) {
                            Ok(Some(width)) => {
                                self.charge_attempt_range(u128::from(width), eval)?;
                                self.summary.enabled = true;
                                return Ok(());
                            }
                            Ok(None) => {}
                            Err(failure) => self.distribution.absorb_bulk_pressure(failure)?,
                        }
                    }
                }
                let selected_frame = if let Some(choice) = selected {
                    let rank = choice - local;
                    let width = frame.width();
                    if width <= rank {
                        local += width;
                        continue;
                    }
                    Some(rank)
                } else {
                    None
                };
                let layout = &*self.relation.layout;
                let arms = if let Some(alternatives) = alternatives.filter(|_| outcome.is_none()) {
                    lowering::solve_arms(
                        alternatives,
                        system,
                        layout,
                        self.parent,
                        &invocation,
                        &frame,
                        frame_arms,
                        eval,
                    )?
                } else {
                    None
                };
                let mut packed_choice = None;
                let mut packed_range = None;
                let mut checked_results = None;
                let selected_frame = if let Some(((_, position), outcome)) = packed
                    .zip(outcome)
                    .filter(|_| !self.distribution.observes_disabled())
                {
                    let width = frame.width();
                    if width == 0 {
                        continue;
                    }
                    self.charge_attempt_range(1, eval)?;
                    let Some(rank) = self.resolve_packed_rank(
                        position,
                        &frame,
                        outcome,
                        &packed_post,
                        &mut assignment,
                        start,
                        eval,
                    )?
                    else {
                        self.charge_attempt_range(width - 1, eval)?;
                        continue;
                    };
                    self.charge_attempt_range(rank, eval)?;
                    packed_choice = Some(Some(rank));
                    packed_range = Some(width);
                    local = rank;
                    Some(rank)
                } else {
                    selected_frame
                };
                let mut choices =
                    frame.choices(compiled, selected_frame, &mut frame_digits, eval)?;
                while let Some(choice_ranks) = choices.next() {
                    if self.distribution.finished_target() {
                        return Ok(());
                    }
                    // A seek supplies digits at the selected rank, while
                    // local still counts the preceding membership frames.
                    let choice = selected.unwrap_or(local);
                    let ordinal = start.checked_add(choice).ok_or_else(|| stop(BROKEN))?;
                    local += 1;
                    if packed_range.is_none() {
                        self.charge_attempt(eval)?;
                        self.summary.candidates += 1;
                    }
                    if arms
                        .as_ref()
                        .is_some_and(|arms| !arms.admits(&choice_ranks))
                    {
                        if packed_choice == Some(Some(choice)) {
                            return Err(self.provider_failure(
                                ordinal,
                                NativeKernelProviderFailure::MalformedOutput,
                            ));
                        }
                        self.reject(self.occurrence(ordinal), None, eval)?;
                        if selected.is_some() {
                            return Ok(());
                        }
                        continue;
                    }
                    let prepared_post =
                        if let Some(((plan, position), outcome)) = packed.zip(outcome) {
                            let malformed = NativeKernelProviderFailure::MalformedOutput;
                            let rank = match packed_choice {
                                Some(rank) => rank,
                                None => {
                                    let rank = self.resolve_packed_rank(
                                        position,
                                        &frame,
                                        outcome,
                                        &packed_post,
                                        &mut assignment,
                                        ordinal,
                                        eval,
                                    )?;
                                    if rank.is_some_and(|rank| rank < choice) {
                                        return Err(self.provider_failure(ordinal, malformed));
                                    }
                                    packed_choice = Some(rank);
                                    rank
                                }
                            };
                            if rank != Some(choice) {
                                self.reject(self.occurrence(ordinal), None, eval)?;
                                continue;
                            }
                            if transition.is_none() {
                                let label = plan
                                    .label(position)
                                    .ok_or_else(|| self.provider_failure(ordinal, malformed))?;
                                transition = Some(label.key.clone());
                            }
                            let post = layout
                                .validate(&packed_post)
                                .map_err(|_| self.provider_failure(ordinal, malformed))?;
                            Some(post)
                        } else {
                            frame.assign(choice_ranks, &mut assignment, eval)?;
                            None
                        };
                    let effects = frame.effects(&removed, &created, &assignment);
                    let post = if let Some(post) = prepared_post {
                        post
                    } else if effects.len() == 0 {
                        self.parent
                    } else {
                        self.release_candidate_payloads(out)?;
                        checked_write_sequence(
                            layout,
                            self.parent,
                            effects.updates(),
                            effects.len(),
                            out,
                            eval,
                            |bytes, scratch| {
                                self.distribution.resize_candidate(
                                    layout.row_schema().byte_len(),
                                    bytes as u128,
                                    self.candidate_scratch_bytes,
                                    scratch as u128,
                                )?;
                                self.candidate_payload_bytes = bytes as u128;
                                self.candidate_scratch_bytes = scratch as u128;
                                Ok(())
                            },
                        )?;
                        out.try_row(layout.row_schema()).map_err(|_| stop(BROKEN))?
                    };
                    if !surviving_references_are_live(
                        system,
                        layout,
                        post,
                        &frame.references,
                        eval,
                    )? {
                        if selected.is_some() {
                            return Ok(());
                        }
                        continue;
                    }
                    let observed_post;
                    let observations = if prepared_post.is_some() {
                        // The packed proof excludes reference-valued state and
                        // establishes the post verdict on this very row.
                        invocation.observations
                    } else {
                        let origins = super::origins::successor_origins(
                            system,
                            self.parent_origins,
                            effects.updates(),
                            eval,
                        )?;
                        observed_post = invocation.observations.with_post(
                            system,
                            post,
                            removed.is_empty() && created.is_empty(),
                            origins,
                            eval,
                        )?;
                        &observed_post
                    };
                    self.complete(
                        &invocation,
                        &frame,
                        frame_base,
                        observations,
                        post,
                        effects,
                        &mut checked_results,
                        ordinal,
                        choice,
                        prepared_post.is_some(),
                        &mut transition,
                        eval,
                    )?;
                    if selected.is_some() {
                        return Ok(());
                    }
                }
                if let Some(width) = packed_range {
                    self.charge_attempt_range(width - local, eval)?;
                }
                if let Some(Some(choice)) = packed_choice {
                    if choice >= local {
                        let ordinal = start.checked_add(choice).ok_or_else(|| stop(BROKEN))?;
                        return Err(self.provider_failure(
                            ordinal,
                            NativeKernelProviderFailure::MalformedOutput,
                        ));
                    }
                }
                if let Distribution::Stage { order, .. } = &mut self.distribution {
                    order.finish_frame(invocation.rank, frame_base, &mut frame)?;
                }
            }
        }
        Ok(())
    }

    fn complete<'a>(
        &mut self,
        invocation: &Invocation<'a>,
        frame: &Frame<'_>,
        frame_base: u128,
        observations: &RowObservations<'_>,
        post: RowRef<'_>,
        effects: FrameEffects<'_>,
        checked_results: &mut Option<InvocationResults<'a>>,
        ordinal: u128,
        choice: u128,
        provider_accepted: bool,
        transition: &mut Option<Arc<[u8]>>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), S::Error> {
        let system = self.relation.system;
        let action = invocation.action;
        let multiple_results = matches!(self.result_policy, ResultPolicy::AllResults)
            && action.application.declaration.result().is_some();
        let results = match checked_results {
            Some(results) => results,
            slot @ None => slot.insert(InvocationResults::prepare(
                system,
                action,
                &frame.references,
                eval,
                self.result_policy,
            )?),
        };
        let count = results.len();
        let candidate = self.occurrence(ordinal);
        let mut rejected = None;
        let mut accepted = false;
        for rank in 0..count {
            let occurrence = if multiple_results {
                candidate.with_result_rank(rank)
            } else {
                candidate
            };
            if !matches!(results, InvocationResults::Unit) {
                self.charge_attempt(eval)?;
            }
            let selected_result = results.value(rank, eval)?;
            if matches!(results, InvocationResults::Constants(_)) {
                if let Some(result) = &selected_result {
                    if !super::origins::visit_references(
                        result,
                        system.types,
                        false,
                        eval,
                        |reference, _| Ok(frame.references.contains(reference)),
                    )? {
                        continue;
                    }
                }
            }
            let verdict = if provider_accepted {
                Verdict::True
            } else {
                evaluate(
                    self.relation,
                    invocation,
                    observations,
                    false,
                    selected_result.as_ref(),
                    &mut self.distribution,
                    eval,
                )?
            };
            match verdict {
                Verdict::False => continue,
                Verdict::Partial(partials) => {
                    rejected =
                        self.record_findings(invocation, occurrence, Some(post), partials, eval)?;
                    if self.distribution.finished_target() {
                        return Ok(());
                    }
                    continue;
                }
                Verdict::True => {}
            }
            let layout = &*self.relation.layout;
            let overflowed = self.distribution.owner_overflowed();
            match &mut self.distribution {
                Distribution::Choices(preflight) => {
                    self.relation
                        .validate_canonical_key(post, eval)
                        .map_err(super::canonical::expansion_failure)?;
                    let unchanged = layout
                        .equivalent_rows(self.parent, layout, post)
                        .map_err(read_failure)?;
                    let step = StagedStep::capture(
                        invocation,
                        occurrence,
                        choice,
                        self.parent,
                        post,
                        unchanged,
                        selected_result,
                        effects,
                        observations.origins.as_ref(),
                        None,
                        eval,
                    )?;
                    let step =
                        triomphe::Arc::try_new(step).map_err(|_| allocation::<StagedStep>())?;
                    preflight.event(preflight::Event::Enabled(step), eval)?;
                }
                Distribution::Stage {
                    order,
                    stage_usage,
                    sink,
                    ..
                } => {
                    if overflowed {
                        self.distribution
                            .validate_staged_post(self.relation, post, eval)?;
                        self.summary.enabled = true;
                        if !multiple_results {
                            return Ok(());
                        }
                        accepted = true;
                        continue;
                    }
                    let before = eval.builder().live();
                    let mut capacity = StageCapacity {
                        usage: stage_usage,
                        resize: &mut |usage| sink.resize_producer(usage),
                    };
                    let staged = capacity.with_transient_merge(|capacity| {
                        let key = match transition {
                            Some(key) => key.clone(),
                            None => {
                                action_label(system, invocation).funded_identity(eval, capacity)?
                            }
                        };
                        order.stage(
                            self.relation,
                            invocation,
                            frame,
                            frame_base,
                            occurrence,
                            choice,
                            self.parent,
                            post,
                            key.clone(),
                            results,
                            rank,
                            selected_result,
                            effects,
                            observations.origins.as_ref(),
                            capacity,
                            eval,
                        )?;
                        *transition = Some(key);
                        Ok(())
                    });
                    if let Err(failure) = staged {
                        *transition = None;
                        self.distribution.absorb_bulk_pressure(failure)?;
                        self.distribution
                            .validate_staged_post(self.relation, post, eval)?;
                    }
                    self.distribution.record_stage_growth(before, eval);
                }
                Distribution::Reselect {
                    projection,
                    capacity,
                    ..
                } => {
                    if projection.phase == reselection::Phase::Successors {
                        projection.successor(
                            self.relation,
                            invocation,
                            occurrence,
                            choice,
                            self.parent,
                            post,
                            &action_label(system, invocation),
                            transition.as_ref(),
                            selected_result,
                            effects,
                            observations.origins.as_ref(),
                            capacity,
                            eval,
                        )?;
                    }
                }
                Distribution::Selected {
                    sink,
                    context,
                    usage,
                    ..
                } => {
                    let action_label = action_label(system, invocation);
                    funded_validate_post(
                        self.relation,
                        post,
                        &mut StageCapacity {
                            usage,
                            resize: &mut |next| sink.resize_producer(next),
                        },
                        eval,
                    )?;
                    let unchanged = layout
                        .equivalent_rows(self.parent, layout, post)
                        .map_err(read_failure)?;
                    StepLoan {
                        invocation,
                        post,
                        effects,
                        occurrence,
                        choice,
                        result: selected_result.as_ref(),
                        origins: observations.origins.as_ref(),
                    }
                    .publish(
                        self.parent,
                        context,
                        layout,
                        system.types,
                        &action_label,
                        unchanged,
                        **usage,
                        eval,
                        *sink,
                    )?;
                }
                Distribution::Direct { .. } => return Err(stop(BROKEN).into()),
            }
            self.summary.enabled = true;
            accepted = true;
            if !multiple_results || self.distribution.finished_target() {
                return Ok(());
            }
        }
        if accepted {
            Ok(())
        } else {
            self.reject(candidate, rejected, eval)
        }
    }

    fn reject(
        &mut self,
        occurrence: ActionOccurrence,
        reason: Option<RejectionReading>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), S::Error> {
        if reason.is_none() && !self.distribution.observes_disabled() {
            return Ok(());
        }
        let occurrence = occurrence.disabled();
        let overflowed = self.distribution.owner_overflowed();
        match &mut self.distribution {
            Distribution::Choices(_)
            | Distribution::Selected { .. }
            | Distribution::Direct { .. } => Ok(()),
            Distribution::Stage {
                rejected: window,
                stage_usage,
                sink,
                ..
            } => {
                if !overflowed {
                    let before = eval.builder().live();
                    let mut capacity = StageCapacity {
                        usage: stage_usage,
                        resize: &mut |usage| sink.resize_producer(usage),
                    };
                    if let Err(failure) = window.stage(occurrence, reason, &mut capacity, eval) {
                        self.distribution.absorb_bulk_pressure(failure)?;
                    }
                    self.distribution.record_stage_growth(before, eval);
                }
                Ok(())
            }
            Distribution::Reselect {
                projection,
                capacity,
                ..
            } => {
                if projection.phase == reselection::Phase::Rejections {
                    projection.reject(occurrence, reason, capacity, eval)?;
                }
                Ok(())
            }
        }
    }

    fn resolve_packed_rank(
        &mut self,
        position: &packed_positions::Position<'_>,
        frame: &Frame<'_>,
        outcome: NativeScalarPositionOutcome,
        packed_post: &[u8; 8],
        assignment: &mut Scratch<FieldValue>,
        ordinal: u128,
        eval: &EvalContext<'_>,
    ) -> Result<Option<u128>, S::Error> {
        let layout = &*self.relation.layout;
        let malformed = NativeKernelProviderFailure::MalformedOutput;
        match outcome {
            NativeScalarPositionOutcome::PreconditionFalse => {
                return Err(self.provider_failure(ordinal, malformed));
            }
            NativeScalarPositionOutcome::PostconditionFalse => return Ok(None),
            NativeScalarPositionOutcome::Enabled => {}
        }
        let post = layout
            .validate(packed_post)
            .map_err(|_| self.provider_failure(ordinal, malformed))?;
        let rank = frame
            .packed_rank(layout, post, position, assignment, eval)?
            .ok_or_else(|| self.provider_failure(ordinal, malformed))?;
        Ok(Some(rank))
    }

    fn execute_packed_position(
        &mut self,
        plan: &PackedPositions<'_>,
        position: &packed_positions::Position<'_>,
        packed_post: &mut [u8],
        ordinal: u128,
    ) -> Result<NativeScalarPositionOutcome, S::Error> {
        // A traversal holds one immutable plan. Test its executor kind only
        // on first dispatch, including a call that returns a provider fault.
        if self.execution.entered & (PACKED_DIRECT | PACKED_STAGED) == 0
            && plan.plan.fixed_root().is_none()
        {
            self.execution.entered |= SCALAR_SPECIALIZED;
        }
        self.execution.entered |= super::compiled_rows::COMPILED
            | if matches!(
                self.distribution,
                Distribution::Direct { staged: false, .. }
            ) {
                PACKED_DIRECT
            } else {
                PACKED_STAGED
            };
        plan.execute(position, self.parent, packed_post)
            .map_err(|failure| self.provider_failure(ordinal, failure))
    }

    fn provider_failure(
        &mut self,
        ordinal: u128,
        failure: NativeKernelProviderFailure,
    ) -> S::Error {
        match &mut self.distribution {
            Distribution::Stage { sink, .. } | Distribution::Direct { sink, .. } => sink
                .native_provider_failure(NativeExpansionProviderStop {
                    ordinal: NativeExpansionOrdinal(ordinal),
                    failure,
                }),
            _ => stop(BROKEN).into(),
        }
    }

    fn record_findings(
        &mut self,
        invocation: &Invocation<'_>,
        occurrence: ActionOccurrence,
        candidate: Option<RowRef<'_>>,
        partials: PartialFindings,
        eval: &EvalContext<'_>,
    ) -> Result<Option<RejectionReading>, ExpansionFailure> {
        let result =
            self.stage_findings(invocation, occurrence, candidate, partials.readings, eval);
        let released = self
            .distribution
            .resize_merge_workspace(partials.merge_base);
        let rejected = result?;
        released?;
        Ok(rejected)
    }

    fn stage_findings(
        &mut self,
        invocation: &Invocation<'_>,
        occurrence: ActionOccurrence,
        candidate: Option<RowRef<'_>>,
        mut partials: Scratch<(String, ClauseOutcome)>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<RejectionReading>, ExpansionFailure> {
        let overflowed = self.distribution.owner_overflowed();
        if let Distribution::Stage {
            findings: Some(preflight),
            stage_usage,
            sink,
            ..
        } = &mut self.distribution
        {
            let before = eval.builder().live();
            let mut capacity = StageCapacity {
                usage: stage_usage,
                resize: &mut |usage| sink.resize_producer(usage),
            };
            let result = capacity.with_transient_merge(|capacity| {
                if overflowed {
                    return Ok(None);
                }
                let label = action_label(self.relation.system, invocation);
                let transition = label.funded_transition(eval, capacity)?;
                let key = label.funded_key(&transition, capacity)?;
                let action = NativeScalarAction { key, transition };
                let (candidate, _candidate_lease) =
                    funded_finding_key(self.relation, candidate, capacity, eval)?;
                let mut rejected = None;
                for (clause, reason) in partials.drain() {
                    let outcome = capacity.with_transient_merge(|capacity| {
                        capacity.reserve_merge(
                            super::super::retained::arc_allocation(&reason) as u128
                        )?;
                        let outcome = Arc::new(reason);
                        preflight.finding_shared(
                            occurrence.disabled(),
                            &action,
                            candidate.as_ref(),
                            clause,
                            outcome.clone(),
                            Some(capacity),
                            eval,
                        )?;
                        Ok(outcome)
                    })?;
                    rejected.get_or_insert(RejectionReading::Shared(outcome));
                }
                Ok(rejected)
            });
            let rejected = match result {
                Ok(rejected) => rejected,
                Err(failure) => {
                    self.distribution.absorb_bulk_pressure(failure)?;
                    None
                }
            };
            self.distribution.record_stage_growth(before, eval);
            return Ok(rejected.filter(|_| !self.distribution.owner_overflowed()));
        }
        match &self.distribution {
            Distribution::Choices(_) => {}
            Distribution::Stage { findings: None, .. }
            | Distribution::Reselect {
                projection:
                    reselection::Reselection {
                        phase: reselection::Phase::Rejections,
                        ..
                    },
                ..
            } => {
                return Ok(partials
                    .drain()
                    .next()
                    .map(|(_, reason)| RejectionReading::Owned(reason)));
            }
            Distribution::Reselect { projection, .. }
                if projection.phase != reselection::Phase::Successors => {}
            _ => return Ok(None),
        }
        let action_label = action_label(self.relation.system, invocation);
        let label = (!self.distribution.reselecting())
            .then(|| action_label.resolve(eval))
            .transpose()
            .map_err(|error| super::canonical::expansion_failure(error.into()))?;
        let state_key = if self.distribution.reselecting() {
            None
        } else {
            candidate
                .map(|row| self.relation.canonical_key_bytes(row, eval))
                .transpose()
                .map_err(super::canonical::expansion_failure)?
                .map(crate::simulation::StateKey::from_canonical_bytes)
        };
        for (clause, reason) in partials.drain() {
            match &mut self.distribution {
                Distribution::Choices(preflight) => {
                    preflight.finding_shared(
                        occurrence.disabled(),
                        label.as_ref().ok_or_else(|| stop(BROKEN))?,
                        state_key.as_ref(),
                        clause,
                        Arc::new(reason),
                        None,
                        eval,
                    )?;
                }
                Distribution::Reselect {
                    projection,
                    capacity,
                    ..
                } => {
                    capacity.with_transient_merge(|capacity| {
                        capacity.reserve_merge(
                            super::super::retained::arc_allocation(&reason) as u128
                        )?;
                        projection.finding(
                            self.relation,
                            occurrence.disabled(),
                            &action_label,
                            candidate,
                            clause,
                            Arc::new(reason),
                            capacity,
                            eval,
                        )
                    })?;
                }
                _ => {}
            }
            if self.distribution.finished_target() {
                break;
            }
        }
        Ok(None)
    }
}

fn funded_finding_key(
    relation: &BorrowedRelation<'_, '_>,
    candidate: Option<RowRef<'_>>,
    capacity: &mut StageCapacity<'_>,
    eval: &EvalContext<'_>,
) -> Result<(Option<crate::simulation::StateKey>, Option<StorageLease>), ExpansionFailure> {
    let Some(row) = candidate else {
        return Ok((None, None));
    };
    let (bytes, mut lease) = funded_post_key(relation, row, capacity, eval)?;
    let control = reselection::state_key_control_bytes();
    capacity.reserve_merge(control as u128)?;
    lease.resize(
        lease
            .bytes()
            .saturating_add(filament_exact::length_amount(control)),
    )?;
    Ok((
        Some(crate::simulation::StateKey::from_owned_canonical_bytes(
            bytes,
        )),
        Some(lease),
    ))
}

fn funded_post_key(
    relation: &BorrowedRelation<'_, '_>,
    row: RowRef<'_>,
    capacity: &mut StageCapacity<'_>,
    eval: &EvalContext<'_>,
) -> Result<(Vec<u8>, StorageLease), ExpansionFailure> {
    let base = capacity.usage.merge_workspace_bytes;
    let (bytes, lease) = fund_key_projection(
        capacity,
        |fund| {
            super::super::encode::bounded::funded_row_key_bytes(
                relation.system,
                &relation.layout,
                &relation.canonical_key,
                row,
                eval,
                fund,
            )
        },
        super::canonical::expansion_failure,
    )?;
    capacity.set_merge(base + bytes.capacity() as u128)?;
    Ok((bytes, lease))
}

fn funded_validate_post(
    relation: &BorrowedRelation<'_, '_>,
    row: RowRef<'_>,
    capacity: &mut StageCapacity<'_>,
    eval: &EvalContext<'_>,
) -> Result<(), ExpansionFailure> {
    capacity.with_transient_merge(|capacity| {
        fund_key_projection(
            capacity,
            |fund| {
                relation
                    .write_canonical_key_fragment(row, eval, 0, &mut [], fund)
                    .map(|_| ())
            },
            super::canonical::expansion_failure,
        )
    })
}

fn surviving_references_are_live(
    system: &ModelSystem<'_>,
    layout: &PackedLayout,
    row: RowRef<'_>,
    live: &[ObjectReference],
    ctx: &EvalContext<'_>,
) -> Result<bool, ExpansionFailure> {
    if !layout.has_reference_fields() {
        return Ok(true);
    }
    for (population, references) in layout.population_references() {
        for reference in references {
            if !super::observation::active(layout, row, population, reference)? {
                continue;
            }
            let type_key = system.type_key_of(reference).ok_or_else(|| stop(BROKEN))?;
            let fields = system.fields.get(type_key).ok_or_else(|| stop(BROKEN))?;
            for field in fields.iter() {
                let contains_references = super::super::packed::checked_type_has_references(
                    &field.value_type,
                    system.types,
                    ctx.bounds(),
                )
                .map_err(read_failure)?;
                if !contains_references {
                    continue;
                }
                let id = layout
                    .field_id(population, reference, &field.key)
                    .map_err(read_failure)?;
                let value = layout
                    .materialize_field(row, &layout.field(id).map_err(read_failure)?, ctx)
                    .map_err(read_failure)?;
                if let FieldValue::Present(value) = value {
                    let target_is_live = super::origins::visit_references(
                        &value,
                        system.types,
                        false,
                        ctx,
                        |target, _| Ok(live.contains(target)),
                    )?;
                    if !target_is_live {
                        return Ok(false);
                    }
                }
            }
        }
    }
    Ok(true)
}

enum Verdict {
    True,
    False,
    Partial(PartialFindings),
}

struct PartialFindings {
    readings: Scratch<(String, ClauseOutcome)>,
    merge_base: u128,
    name_bytes: u128,
}

fn evaluate<S: SuccessorSink>(
    relation: &BorrowedRelation<'_, '_>,
    invocation: &Invocation<'_>,
    observations: &RowObservations<'_>,
    pre: bool,
    result: Option<&Value>,
    distribution: &mut Distribution<'_, S>,
    eval: &mut EvalContext<'_>,
) -> Result<Verdict, ExpansionFailure> {
    let merge_base = distribution.merge_workspace_bytes();
    let evaluated = evaluate_clauses(
        relation,
        invocation,
        observations,
        pre,
        result,
        distribution,
        eval,
    );
    if evaluated.is_err() {
        distribution.resize_merge_workspace(merge_base)?;
    }
    evaluated
}

fn evaluate_clauses<S: SuccessorSink>(
    relation: &BorrowedRelation<'_, '_>,
    invocation: &Invocation<'_>,
    observations: &RowObservations<'_>,
    pre: bool,
    result: Option<&Value>,
    distribution: &mut Distribution<'_, S>,
    eval: &mut EvalContext<'_>,
) -> Result<Verdict, ExpansionFailure> {
    let system = relation.system;
    let action = invocation.action;
    let bound = &action.application.clauses;
    let (entries, indices, declarations) = if pre {
        (
            &system.clauses.preconditions,
            &bound.pre,
            action.declaration_predicates.requires,
        )
    } else {
        (
            &system.clauses.postconditions,
            &bound.post,
            action.declaration_predicates.ensures,
        )
    };
    let mut verdict = Verdict::True;
    for &index in indices {
        use contracts::ClauseEvaluationVerdict;
        let saved = pre
            .then(|| distribution.pre_predicate(action.bindings.start, index))
            .flatten();
        let prepared = if let Some(Some(value)) = saved {
            Some(if value {
                ClauseEvaluationVerdict::True
            } else {
                ClauseEvaluationVerdict::False
            })
        } else {
            let replay = distribution.reselecting();
            let allow_provider =
                distribution.allows_opaque_predicates() || (saved.is_some() && !replay);
            let prepared = relation.predicates.read_operation(
                system,
                &relation.layout,
                index,
                action.object,
                &action.receiver,
                observations,
                pre,
                allow_provider,
                !replay && (!invocation.revisited || allow_provider),
                eval,
            )?;
            if pre {
                if let Some(value) = &prepared {
                    distribution.remember_pre_predicate(action.bindings.start, index, value);
                }
            }
            prepared
        };
        let next = match prepared {
            Some(verdict) => verdict,
            None => {
                let value = observations.evaluate_clause(
                    system,
                    &entries[index],
                    &action.receiver,
                    invocation.arguments,
                    result,
                    eval,
                )?;
                contracts::verdict(value.evaluation.outcome, value.evaluation.location.as_ref())
            }
        };
        merge_verdict(
            &mut verdict,
            next,
            format_args!("{}", entries[index].name),
            distribution,
            eval,
        )?;
        if pre && !matches!(verdict, Verdict::True) {
            return Ok(verdict);
        }
    }
    for &clause in declarations {
        let value = observations.evaluate_operation(
            system,
            clause,
            &action.receiver,
            invocation.arguments,
            result,
            eval,
        )?;
        merge_verdict(
            &mut verdict,
            contracts::verdict(value.outcome, value.location.as_ref()),
            format_args!("{}", BorrowedOperationClauseName(clause)),
            distribution,
            eval,
        )?;
        if pre && !matches!(verdict, Verdict::True) {
            break;
        }
    }
    Ok(verdict)
}

fn merge_verdict<S: SuccessorSink>(
    outcome: &mut Verdict,
    next: contracts::ClauseEvaluationVerdict,
    name: std::fmt::Arguments<'_>,
    distribution: &mut Distribution<'_, S>,
    ctx: &EvalContext<'_>,
) -> Result<(), ExpansionFailure> {
    use contracts::ClauseEvaluationVerdict::{False, True, Undecided};
    match next {
        True => {}
        False => {
            if let Verdict::Partial(partials) = std::mem::replace(outcome, Verdict::False) {
                let merge_base = partials.merge_base;
                drop(partials);
                distribution.resize_merge_workspace(merge_base)?;
            }
        }
        Undecided(ClauseOutcome::KernelStopped(stop)) => return Err(stop.into()),
        Undecided(ClauseOutcome::Allocation { requested, .. }) => {
            return Err(ExpansionFailure::allocation(requested))
        }
        Undecided(reason) => {
            if matches!(outcome, Verdict::True) {
                *outcome = Verdict::Partial(PartialFindings {
                    readings: Scratch::default(),
                    merge_base: distribution.merge_workspace_bytes(),
                    name_bytes: 0,
                });
            }
            if let Verdict::Partial(partials) = outcome {
                let mut length = FindingNameLength(0);
                std::fmt::write(&mut length, name).map_err(|_| stop(BROKEN))?;
                let live = partials.merge_base + partials.name_bytes + length.0 as u128;
                let previous = u128::from(partials.readings.retained_bytes());
                let needed = partials.readings.len().saturating_add(1);
                partials.readings.reserve_admitted(needed, ctx, |bytes| {
                    distribution.resize_merge_workspace(live + previous + u128::from(bytes))
                })?;
                distribution.resize_merge_workspace(
                    live + u128::from(partials.readings.retained_bytes()),
                )?;
                let mut text = String::new();
                text.try_reserve_exact(length.0)
                    .map_err(|_| ExpansionFailure::allocation(length.0))?;
                std::fmt::write(&mut text, name).map_err(|_| stop(BROKEN))?;
                partials.name_bytes += text.capacity() as u128;
                partials.readings.push((text, reason), ctx)?;
            }
        }
    }
    Ok(())
}

struct FindingNameLength(usize);

impl std::fmt::Write for FindingNameLength {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        self.0 = self.0.checked_add(text.len()).ok_or(std::fmt::Error)?;
        Ok(())
    }
}

struct BorrowedOperationClauseName<'a>(OperationClause<'a>);

impl std::fmt::Display for BorrowedOperationClauseName<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use filament_semantic_value::location::OperationClauseKind;

        let clause = self.0;
        let member = match clause.kind() {
            OperationClauseKind::Requires => "pre",
            OperationClauseKind::Ensures => "post",
        };
        // Keep the original diagnostic spelling without making the owned path.
        write!(
            formatter,
            "{:?} MemberPath {{ root: Operation, segments: [Name({member:?}), Index({})] }}",
            clause.operation(),
            clause.position(),
        )
    }
}

fn observe_rejection<S: SuccessorSink>(
    occurrence: ActionOccurrence,
    reason: Option<&ClauseOutcome>,
    eval: &mut EvalContext<'_>,
    sink: &mut S,
) -> Result<(), S::Error> {
    match reason {
        None => sink.observe(ExpansionEvent::Disabled { occurrence }, eval),
        Some(ClauseOutcome::KernelUndefined(cause)) => sink.observe(
            ExpansionEvent::Undefined {
                occurrence,
                cause: &crate::temporal::UndefinedCause::Kernel(cause.clone()),
            },
            eval,
        ),
        Some(reason) => sink.observe(ExpansionEvent::Refused { occurrence, reason }, eval),
    }
}

type Member<'a> = (&'a DeclarationKey, &'a ObjectReference);

struct Membership<'a> {
    deletions: Scratch<Member<'a>>,
    creations: Scratch<&'a CreationSlot>,
}

impl<'a> Membership<'a> {
    fn of(
        system: &ModelSystem<'_>,
        invocation: &Invocation<'a>,
        live: &[Member<'a>],
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let action = invocation.action;
        let arguments = invocation.arguments;
        let mut deletions = Scratch::default();
        let mut creations = Scratch::default();
        for &(population, reference) in live {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let receiver = *population == action.population && *reference == action.receiver;
            let effect = match invocation.frame {
                InvocationFrame::Interpreted(frame) => frame.effect,
                InvocationFrame::Compiled(lowered) => {
                    let key = system.type_key_of(reference).ok_or_else(|| stop(BROKEN))?;
                    if lowered.for_type(key)?.delete
                        || lowered.deletes_selected(receiver, reference, arguments)
                    {
                        deletions.push((population, reference), ctx)?;
                    }
                    continue;
                }
            };
            let argument = arguments.iter().any(|(name, value)| {
                effect.deletes_arguments.contains(name)
                    && matches!(value, Value::Reference(bound) if bound == reference)
            });
            let mut granted = (effect.deletes_receiver && receiver) || argument;
            for grant in &effect.deletes {
                if let Some(target) = system.model.type_identity(grant) {
                    granted |= system
                        .types
                        .conforms(
                            reference.object_type(),
                            &target,
                            ctx.bounds(),
                            ctx.builder(),
                        )
                        .map_err(ExpansionFailure::from_stop)?;
                }
            }
            if granted {
                deletions.push((population, reference), ctx)?;
            }
        }
        for slot in &action.creation_slots {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let Some(first) = slot.variants.first() else {
                continue;
            };
            if !live.iter().any(|&(population, object)| {
                population == &slot.population
                    && object.object().as_str() == first.object().as_str()
            }) {
                creations.push(slot, ctx)?;
            }
        }
        Ok(Self {
            deletions,
            creations,
        })
    }
}

struct Dimension<'a> {
    member: Member<'a>,
    field: &'a StateField,
    values: lowering::FrameDomain<'a>,
    allowed: frames::Allowed,
}

struct Frame<'a> {
    dimensions: Scratch<Dimension<'a>>,
    radices: Scratch<u128>,
    references: Scratch<ObjectReference>,
}

enum FrameChoices<'a> {
    Empty,
    Direct,
    Selected(Option<&'a [u128]>),
    Enumerated(Odometer<&'a [u128], &'a mut [u128]>),
}

enum FrameRanks<'a> {
    Direct,
    Enumerated(&'a [u128]),
}

impl FrameRanks<'_> {
    fn digit(&self, index: usize) -> u128 {
        match self {
            Self::Direct => 0,
            Self::Enumerated(digits) => digits[index],
        }
    }
}

impl FrameChoices<'_> {
    fn next(&mut self) -> Option<FrameRanks<'_>> {
        match self {
            Self::Empty => None,
            Self::Direct => {
                *self = Self::Empty;
                Some(FrameRanks::Direct)
            }
            Self::Selected(digits) => digits.take().map(FrameRanks::Enumerated),
            Self::Enumerated(choices) => choices.next_borrowed().map(FrameRanks::Enumerated),
        }
    }
}

impl<'a> Frame<'a> {
    fn packed_rank(
        &self,
        layout: &PackedLayout,
        post: RowRef<'_>,
        position: &packed_positions::Position<'_>,
        assignment: &mut Scratch<FieldValue>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<u128>, ExpansionFailure> {
        if self.dimensions.len() != position.writes.len() {
            return Ok(None);
        }
        assignment.clear();
        let mut rank: u128 = 0;
        for (dimension, &radix) in self.dimensions.iter().zip(self.radices.iter()) {
            let Some(write) = position
                .writes
                .iter()
                .find(|write| write.declaration == &dimension.field.key)
            else {
                return Ok(None);
            };
            let value = layout
                .materialize_field(post, &write.field, eval)
                .map_err(read_failure)?;
            let FieldValue::Present(payload) = &value else {
                return Ok(None);
            };
            let Some(index) = dimension
                .values
                .index_of(payload, eval)
                .map_err(construction_stop)?
            else {
                return Ok(None);
            };
            let digit = match &dimension.allowed {
                frames::Allowed::All => index.checked_add(u128::from(dimension.field.optional)),
                frames::Allowed::Range { start, .. } => index.checked_sub(*start),
                frames::Allowed::Listed(indices) => {
                    indices.iter().position(|&i| i == index).map(|i| i as u128)
                }
            };
            let Some(digit) = digit.filter(|&digit| digit < radix) else {
                return Ok(None);
            };
            rank = rank
                .checked_mul(radix)
                .and_then(|rank| rank.checked_add(digit))
                .ok_or_else(|| stop(BROKEN))?;
            assignment.push(value, eval)?;
        }
        Ok(Some(rank))
    }

    fn of(
        system: &'a ModelSystem<'_>,
        invocation: &Invocation<'a>,
        live: &[Member<'a>],
        removed: &[Member<'a>],
        created: &[Member<'a>],
        narrowing: Option<&frames::Narrowing>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let mut members = Scratch::default();
        members.replace(
            live.iter()
                .copied()
                .filter(|member| !removed.contains(member))
                .chain(created.iter().copied()),
            ctx,
        )?;
        members.as_mut_slice().sort_unstable_by(|(p, r), (q, s)| {
            p.cmp(q)
                .then_with(|| r.object().as_str().cmp(s.object().as_str()))
        });
        let mut references = Scratch::default();
        references.replace(
            members.iter().map(|(_, reference)| (*reference).clone()),
            ctx,
        )?;
        let action = invocation.action;
        let mut dimensions = Scratch::default();
        let mut enumerate = false;
        let scope = if invocation.frame.compiled().is_some() {
            frames::NarrowScope::LoweredRows(ctx, system.native_candidate_meter().limit())
        } else {
            frames::NarrowScope::Rows(ctx)
        };
        for &(population, reference) in members.iter() {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let member = (population, reference);
            let type_key = system.type_key_of(reference).ok_or_else(|| stop(BROKEN))?;
            let effect = match invocation.frame {
                InvocationFrame::Interpreted(frame) => frame.effect,
                InvocationFrame::Compiled(lowered) => {
                    let created = created.contains(&member);
                    let receiver =
                        *population == action.population && *reference == action.receiver;
                    for write in lowered.for_type(type_key)?.writes(created, receiver) {
                        let field = write.field;
                        let targets =
                            narrowing.and_then(|narrowing| narrowing.targets(reference, field));
                        let (values, allowed) = write.bind(
                            system,
                            type_key,
                            &references,
                            targets,
                            created,
                            &scope,
                            ctx,
                        )?;
                        enumerate |= allowed.is_none();
                        dimensions.push(
                            Dimension {
                                member,
                                field,
                                values,
                                allowed: allowed.unwrap_or(frames::Allowed::All),
                            },
                            ctx,
                        )?;
                    }
                    continue;
                }
            };
            let fields = system.fields.get(type_key).ok_or_else(|| stop(BROKEN))?;
            for field in fields.iter() {
                if !created.contains(&member)
                    && !effect.modifies.contains(&field.key)
                    && !(*population == action.population
                        && *reference == action.receiver
                        && effect.receiver_modifies.contains(&field.key))
                {
                    continue;
                }
                let domain = system.field_domain(type_key, field, &references, ctx)?;
                let targets = narrowing.and_then(|narrowing| narrowing.targets(reference, field));
                let (values, allowed) = frames::narrow_write(
                    domain,
                    field,
                    targets,
                    created.contains(&member),
                    &scope,
                )?;
                enumerate |= allowed.is_none();
                dimensions.push(
                    Dimension {
                        member,
                        field,
                        values: lowering::FrameDomain::Selected(values),
                        allowed: allowed.unwrap_or(frames::Allowed::All),
                    },
                    ctx,
                )?;
            }
        }
        let mut radices = Scratch::default();
        radices.reserve(dimensions.len(), ctx)?;
        for dimension in dimensions.as_mut_slice() {
            if enumerate {
                dimension.allowed = frames::Allowed::All;
            }
            radices.push(
                dimension
                    .allowed
                    .radix(&dimension.values, dimension.field.optional, &scope)?,
                ctx,
            )?;
        }
        Ok(Self {
            dimensions,
            radices,
            references,
        })
    }

    fn width(&self) -> u128 {
        self.radices.iter().copied().fold(1, u128::saturating_mul)
    }

    // A definition guarded by the immutable parent may determine every
    // write. A remaining dimension still uses the original rank order.
    #[implements("FR-1070-AC-1", "FR-120-AC-44")]
    fn choices<'b>(
        &'b self,
        lowered: bool,
        selected: Option<u128>,
        digits: &'b mut Scratch<u128>,
        ctx: &EvalContext<'_>,
    ) -> Result<FrameChoices<'b>, ExpansionFailure> {
        if lowered {
            if self.radices.contains(&0) {
                return Ok(FrameChoices::Empty);
            }
            if selected.is_none() && self.radices.iter().all(|&radix| radix == 1) {
                return Ok(FrameChoices::Direct);
            }
        }
        digits.resize(self.radices.len(), 0, ctx)?;
        if let Some(rank) = selected {
            let mut rank = rank;
            for (digit, radix) in digits
                .as_mut_slice()
                .iter_mut()
                .zip(self.radices.iter())
                .rev()
            {
                *digit = rank % radix;
                rank /= radix;
            }
            if rank != 0 {
                return Err(stop(BROKEN));
            }
            return Ok(FrameChoices::Selected(Some(digits.as_mut_slice())));
        }
        Ok(FrameChoices::Enumerated(Odometer::borrowed(
            &self.radices,
            digits.as_mut_slice(),
        )))
    }

    fn assign(
        &self,
        ranks: FrameRanks<'_>,
        values: &mut Scratch<FieldValue>,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        values.clear();
        values.reserve(self.dimensions.len(), ctx)?;
        for (index, dimension) in self.dimensions.iter().enumerate() {
            let digit = ranks.digit(index);
            let Some(rank) = dimension
                .allowed
                .domain_index(digit, dimension.field.optional)
                .ok_or_else(|| stop(BROKEN))?
            else {
                values.push(FieldValue::Absent, ctx)?;
                continue;
            };
            values.push(
                dimension
                    .values
                    .nth(rank, ctx)
                    .map_err(construction_stop)?
                    .map(FieldValue::Present)
                    .ok_or_else(|| stop(BROKEN))?,
                ctx,
            )?;
        }
        Ok(())
    }

    fn effects<'b>(
        &'b self,
        removed: &'b [Member<'b>],
        created: &'b [Member<'b>],
        values: &'b [FieldValue],
    ) -> FrameEffects<'b> {
        FrameEffects {
            removed,
            created,
            dimensions: &self.dimensions,
            values,
        }
    }
}

/// Ordered loans of the frame's fixed targets and the current assignment.
#[derive(Clone, Copy)]
struct FrameEffects<'a> {
    removed: &'a [Member<'a>],
    created: &'a [Member<'a>],
    dimensions: &'a [Dimension<'a>],
    values: &'a [FieldValue],
}

impl<'a> FrameEffects<'a> {
    fn len(self) -> usize {
        self.removed
            .len()
            .saturating_add(self.created.len())
            .saturating_add(self.dimensions.len().min(self.values.len()))
    }

    fn updates(self) -> impl Iterator<Item = RowUpdate<'a>> + Clone {
        self.removed
            .iter()
            .map(|&(population, object)| RowUpdate::Remove { population, object })
            .chain(
                self.created
                    .iter()
                    .map(|&(population, object)| RowUpdate::Create { population, object }),
            )
            .chain(
                self.dimensions
                    .iter()
                    .zip(self.values)
                    .map(|(dimension, value)| RowUpdate::Field {
                        population: dimension.member.0,
                        object: dimension.member.1,
                        field: &dimension.field.key,
                        value,
                    }),
            )
    }
}

struct StepLoan<'a> {
    invocation: &'a Invocation<'a>,
    post: RowRef<'a>,
    effects: FrameEffects<'a>,
    occurrence: ActionOccurrence,
    choice: u128,
    result: Option<&'a Value>,
    origins: Option<&'a fsl_semantics::model::object_environment::ReferenceOriginIndices>,
}

impl StepLoan<'_> {
    #[implements("FR-1070-AC-13", "FR-1097-AC-9")]
    fn publish<S: SuccessorSink>(
        self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        layout: &PackedLayout,
        types: &TypeEnvironment,
        label: &ActionLabel<'_, '_>,
        unchanged: bool,
        usage: ResidentUsage,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        let action = self.invocation.action;
        let exact_arguments = self.invocation.arguments;
        let post_state = layout.canonical_row_view(self.post).map_err(read_failure)?;
        with_funded_label(label, usage, eval, sink, |label, usage, eval, sink| {
            with_step_loans(
                layout,
                types,
                action,
                self.invocation.rank,
                exact_arguments,
                self.result,
                self.effects.updates(),
                self.effects.len(),
                usage,
                eval,
                sink,
                |arguments, result, ranks, effects, eval, sink| {
                    let step = StepRef {
                        parent,
                        post_state,
                        operation: &action.application.key,
                        receiver: Some(&action.receiver),
                        arguments,
                        exact_arguments,
                        argument_ranks: ranks,
                        occurrence: self.occurrence,
                        choice: NativeRank::Present(self.choice),
                        result,
                        exact_result: self.result,
                        effects: StepEffects::Bound(effects),
                        prepared: None,
                        parent_origins: context.parent_origins,
                        origins: self.origins,
                        authenticated_origins: context.origin_custody.is_authenticated(),
                        history: context.history,
                        clocks: context.clocks,
                        label,
                    };
                    sink.observe(
                        if unchanged {
                            ExpansionEvent::EnabledSelfLoop(step)
                        } else {
                            ExpansionEvent::Enabled(step)
                        },
                        eval,
                    )
                },
            )
        })
    }
}

enum ValueLoan<'a> {
    Borrowed(ValueRef<'a>),
    Enumeration(Vec<u8>, u32),
    Reference(&'a PackedLayout, &'a ObjectReference, Vec<u8>),
    Record(Vec<u8>),
    Tuple(Vec<u8>),
    Union(Vec<u8>, u128),
}

impl<'a> ValueLoan<'a> {
    fn encode_identity(
        admit: &mut dyn FnMut(usize) -> Result<(), ExpansionFailure>,
        encode: impl FnOnce(
            &mut super::super::packed::PayloadGrowth<'_, '_>,
        ) -> Result<Vec<u8>, super::super::packed::PackedLayoutEncodeError>,
    ) -> Result<Vec<u8>, ExpansionFailure> {
        let mut refusal = None;
        let encoded = encode(&mut super::super::packed::PayloadGrowth::new(
            &mut |bytes| {
                admit(bytes).map_err(|failure| {
                    refusal = Some(failure);
                    crate::simulation::runtime_contract::RowLayoutError::new(
                        crate::simulation::runtime_contract::RowLayoutErrorCode::Stopped,
                    )
                })
            },
        ));
        if let Some(failure) = refusal {
            return Err(failure);
        }
        encoded.map_err(read_failure)
    }

    #[implements("FR-1070-AC-13", "FR-1097-AC-9")]
    fn new(
        layout: &'a PackedLayout,
        types: &TypeEnvironment,
        value: &'a Value,
        eval: &EvalContext<'_>,
        admit: &mut dyn FnMut(usize) -> Result<(), ExpansionFailure>,
    ) -> Result<Self, ExpansionFailure> {
        let node =
            |key: &filament_exact::NodeKey,
             admit: &mut dyn FnMut(usize) -> Result<(), ExpansionFailure>| {
                Self::encode_identity(admit, |growth| {
                    PackedLayout::node_identity_bytes_admitted(key, eval.bounds(), growth)
                })
            };
        let view = match value {
            Value::Boolean(value) => ValueRef::Bool(*value),
            Value::Integer(value) => ValueRef::BoundedInteger {
                lower: value,
                offset: 0,
            },
            Value::Enum(value) => {
                return Ok(Self::Enumeration(
                    node(value.variant().owner(), admit)?,
                    value.rank(),
                ))
            }
            Value::Float(value) => match value.width() {
                filament_exact::IeeeWidth::Binary32 => ValueRef::Binary32Bits(value.bits() as u32),
                filament_exact::IeeeWidth::Binary64 => ValueRef::Binary64Bits(value.bits()),
            },
            Value::Reference(reference) => {
                return Ok(Self::Reference(
                    layout,
                    reference,
                    Self::encode_identity(admit, |growth| {
                        PackedLayout::reference_identity_bytes_admitted(
                            reference,
                            eval.bounds(),
                            growth,
                        )
                    })?,
                ))
            }
            Value::Option(option) => ValueRef::Optional {
                has_value: option.payload().is_some(),
            },
            Value::String(value) => ValueRef::String(value.as_str()),
            Value::Text(value) => ValueRef::Text(value.retained()),
            Value::Bytes(value) => ValueRef::Bytes(value.as_slice()),
            Value::Composite(value) => {
                let declaration = types
                    .composites()
                    .find(|declaration| declaration.key() == *value.declaration())
                    .ok_or_else(|| stop(BROKEN))?;
                let identity = node(value.declaration(), admit)?;
                return match declaration.shape() {
                    CompositeShape::Record(_) => Ok(Self::Record(identity)),
                    CompositeShape::Tuple(_) => Ok(Self::Tuple(identity)),
                    CompositeShape::Union(_) => Err(stop(BROKEN)),
                };
            }
            Value::Union(value) => {
                let declaration = types
                    .composites()
                    .find(|declaration| declaration.key() == *value.declaration())
                    .ok_or_else(|| stop(BROKEN))?;
                let CompositeShape::Union(members) = declaration.shape() else {
                    return Err(stop(BROKEN));
                };
                let ordinal = members
                    .iter()
                    .position(|member| member.identifier() == value.member().identifier())
                    .ok_or_else(|| stop(BROKEN))?;
                return Ok(Self::Union(
                    node(value.declaration(), admit)?,
                    ordinal as u128,
                ));
            }
            Value::Collection(value) => ValueRef::Collection {
                kind: value.collection_type().kind(),
                length: u64::try_from(value.elements().len()).map_err(|_| stop(BROKEN))?,
            },
            Value::Map(value) => ValueRef::Map {
                length: u64::try_from(value.entries().len()).map_err(|_| stop(BROKEN))?,
            },
            _ => return Err(stop(BROKEN)),
        };
        Ok(Self::Borrowed(view))
    }

    fn retained_identity_bytes(&self) -> usize {
        match self {
            Self::Borrowed(_) => 0,
            Self::Enumeration(bytes, _)
            | Self::Reference(_, _, bytes)
            | Self::Record(bytes)
            | Self::Tuple(bytes)
            | Self::Union(bytes, _) => bytes.capacity(),
        }
    }

    fn view(&self) -> ValueRef<'_> {
        match self {
            Self::Borrowed(view) => *view,
            Self::Enumeration(family, ordinal) => ValueRef::Enumeration {
                family,
                ordinal: u128::from(*ordinal),
            },
            Self::Reference(layout, reference, identity) => {
                ValueRef::Reference(layout.reference_view(reference, identity))
            }
            Self::Record(declaration) => ValueRef::Record { declaration },
            Self::Tuple(declaration) => ValueRef::Tuple { declaration },
            Self::Union(declaration, member) => ValueRef::Union {
                declaration,
                member: *member,
            },
        }
    }
}
