// SPDX-License-Identifier: AGPL-3.0-or-later
//! The finite checked relation outside the compiled row specialization.

use std::{
    collections::BTreeMap,
    ops::{Deref, Range},
};

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::OperationEffect;
use filament_checked::node::{CheckedLiteral, NodeKind};
use filament_exact::{FieldValue, ObjectReference, Value, ValueType};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval_kernel::row_view::{RowBuffer, RowObject, ValueRef};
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
    frames, Application, ClauseOutcome, ModelKeyError, NativeCandidateMeter, NativeScalarAction,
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
    ChoiceGroupEvent, PreparedAction, RowLayout, StepEffects,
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
    #[implements("FR-1097-AC-9")]
    fn prepare(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        eval: &EvalContext<'_>,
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
                self.inner.reserve(arms, eval)?;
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
            let domain = if loan_type(ty, compile_actions) {
                if compile_actions {
                    system.lowered_value_domain(ty, references, ctx)?
                } else {
                    system.value_domain(ty, references, ctx)?
                }
            } else {
                None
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
            if let Some(ty) = application.declaration.result() {
                if !loan_type(ty, false) || system.value_domain(ty, references, ctx)?.is_none() {
                    return decline_action(decline);
                }
            }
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

impl ActionBinding<'_> {
    fn can_report_findings(&self) -> bool {
        let clauses = &self.application.clauses;
        !clauses.pre.is_empty()
            || !clauses.requires.is_empty()
            || !clauses.post.is_empty()
            || !clauses.ensures.is_empty()
    }

    fn arguments_at(
        &self,
        binding: u128,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(String, Value)>, ExpansionFailure> {
        let mut rank = binding - self.bindings.start;
        let mut arguments = Vec::new();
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

impl ActionLabel<'_, '_> {
    fn resolve(&self, ctx: &EvalContext<'_>) -> Result<NativeScalarAction, ModelKeyExpansionError> {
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
        let transition = ModelTransition::new(
            self.action.application.text.clone(),
            Some(receiver),
            arguments,
            frames::text_limits(),
        )
        .map_err(ModelKeyError::Transition)?;
        let key = self.system.shared_transition_key(&transition)?;
        Ok(NativeScalarAction { key, transition })
    }
}

impl TransitionLabel for ActionLabel<'_, '_> {
    fn encode(&self, ctx: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        Ok(self.resolve(ctx)?.key)
    }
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
        self.traverse_general(
            parent,
            context,
            eval,
            &mut scratch,
            Distribution::<NoSink>::Choices(&mut preflight),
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
    ) -> Result<ExpansionSummary, S::Error> {
        self.validate_general_parent(parent, context)?;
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
            sink.preflight_complete(eval)?;
            return self.traverse_general(
                parent,
                context,
                eval,
                scratch,
                Distribution::Direct { sink, context },
            );
        }
        scratch.frame_arms.prepare(self, eval)?;
        let mut window = order::EdgeWindow::default();
        let summary = if self.general.can_report_findings {
            let mut findings = preflight::Preflight::default();
            let mut rejections = preflight::RejectionWindow::default();
            let mut summary = self.traverse_general::<S>(
                parent,
                context,
                eval,
                scratch,
                Distribution::Stage {
                    sink,
                    observes_disabled,
                    window: Some(&mut window),
                    findings: Some(&mut findings),
                    rejected: Rejections::Deferred(&mut rejections),
                    reselection: false,
                },
            )?;
            summary.finding = findings.publish_findings(eval, sink)?;
            drop(findings);
            while rejections.publish(eval, sink)? {
                self.traverse_general::<S>(
                    parent,
                    context,
                    eval,
                    scratch,
                    Distribution::Stage {
                        sink,
                        observes_disabled,
                        window: None,
                        findings: None,
                        rejected: Rejections::Deferred(&mut rejections),
                        reselection: true,
                    },
                )?;
            }
            summary
        } else {
            sink.preflight_complete(eval)?;
            self.traverse_general(
                parent,
                context,
                eval,
                scratch,
                Distribution::Stage {
                    sink,
                    observes_disabled,
                    window: Some(&mut window),
                    findings: None,
                    rejected: Rejections::Immediate,
                    reselection: false,
                },
            )?
        };
        loop {
            let (mut edges, more) = window.drain();
            let Some(last) = edges.pop_last() else { break };
            for edge in edges {
                StagedStep::publish_labeled(
                    edge.staged.as_ref().ok_or_else(|| stop(BROKEN))?,
                    self,
                    parent,
                    context,
                    &edge,
                    eval,
                    sink,
                )?;
            }
            StagedStep::publish_labeled(
                last.staged.as_ref().ok_or_else(|| stop(BROKEN))?,
                self,
                parent,
                context,
                &last,
                eval,
                sink,
            )?;
            if !more {
                break;
            }
            window.advance(last);
            self.traverse_general::<S>(
                parent,
                context,
                eval,
                scratch,
                Distribution::Stage {
                    sink,
                    observes_disabled,
                    window: Some(&mut window),
                    findings: None,
                    rejected: Rejections::Ignore,
                    reselection: true,
                },
            )?;
        }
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
        sink.preflight_complete(eval)?;
        self.prepare_general_workspace(parent, context, eval, scratch)?;
        let summary = self.traverse_general(
            parent,
            context,
            eval,
            scratch,
            Distribution::Selected {
                sink,
                context,
                ordinal,
            },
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
        scratch.frame_arms.prepare(self, eval)
    }

    fn validate_general_parent(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let (binding, _, _, expected) = context.relation.ok_or_else(|| stop(BROKEN))?;
        if !Arc::ptr_eq(context.owner, &self.system.observation_owner)
            || binding != self.binding
            || !self
                .layout
                .equivalent_rows(parent, &self.layout, expected)
                .map_err(read_failure)?
        {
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
    ) -> Result<ExpansionSummary, S::Error> {
        let (_, parent_id, visit, _) = context.relation.ok_or_else(|| stop(BROKEN))?;
        let out = &mut scratch.successor;
        let frame_arms = &mut scratch.frame_arms.inner;
        let prepared = &self.general;
        let mut traversal = Traversal {
            relation: self,
            parent,
            parent_origins: context.parent_origins,
            parent_id,
            visit,
            candidates: self.system.native_candidate_meter(),
            summary: ExpansionSummary::default(),
            distribution,
            stride: prepared.frame_stride,
            packed_executed: false,
        };
        if matches!(traversal.distribution, Distribution::Direct { .. }) {
            let plan = prepared
                .packed_positions
                .as_ref()
                .ok_or_else(|| stop(BROKEN))?;
            let order = plan.direct_order().ok_or_else(|| stop(BROKEN))?;
            let builder = eval.builder().clone();
            for &rank in order {
                let action = prepared.action_at(rank)?;
                let position = plan.position(rank).ok_or_else(|| stop(BROKEN))?;
                traversal.direct_position(plan, position, action, rank, &builder, eval)?;
            }
            self.action_execution
                .fetch_or(PACKED_DIRECT, std::sync::atomic::Ordering::Relaxed);
            self.observe_action_execution(true);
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
                        self.root_limits == *eval.bounds().limits() && plan.admits_parent(parent)
                    })
                    .filter(|_| matches!(traversal.distribution, Distribution::Stage { .. }))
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
                traversal.charge_attempt(eval)?;
                let invocation = Invocation {
                    action,
                    frame: action.frame(self.root_limits == *eval.bounds().limits()),
                    rank,
                    arguments,
                    observations: &observations,
                };
                traversal.invocation(invocation, packed, &members, out, frame_arms, eval)?;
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
        if traversal.packed_executed && !traversal.distribution.reselecting() {
            self.action_execution
                .fetch_or(PACKED_STAGED, std::sync::atomic::Ordering::Relaxed);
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
    },
    Stage {
        sink: &'a mut S,
        observes_disabled: bool,
        window: Option<&'a mut order::EdgeWindow>,
        findings: Option<&'a mut preflight::Preflight>,
        rejected: Rejections<'a>,
        reselection: bool,
    },
    Selected {
        sink: &'a mut S,
        context: &'a ObservationContext<'a>,
        ordinal: u128,
    },
}

enum Rejections<'a> {
    Immediate,
    Deferred(&'a mut preflight::RejectionWindow),
    Ignore,
}

impl<S> Distribution<'_, S> {
    fn observes_disabled(&self) -> bool {
        matches!(
            self,
            Self::Stage {
                observes_disabled: true,
                ..
            }
        )
    }

    fn reselecting(&self) -> bool {
        matches!(
            self,
            Self::Stage {
                reselection: true,
                ..
            }
        )
    }

    fn ordinal(&self) -> Option<u128> {
        match self {
            Self::Selected { ordinal, .. } => Some(*ordinal),
            _ => None,
        }
    }
}

struct NoSink;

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

struct Traversal<'a, 's, 'm, 'output, S> {
    relation: &'a BorrowedRelation<'s, 'm>,
    parent: RowRef<'a>,
    parent_origins: Option<&'a fsl_semantics::model::object_environment::ReferenceOriginIndices>,
    parent_id: NativeParentOrdinal,
    visit: u64,
    candidates: NativeCandidateMeter,
    summary: ExpansionSummary,
    distribution: Distribution<'output, S>,
    stride: u128,
    packed_executed: bool,
}

const PACKED_STAGED: u8 = 4;
const PACKED_DIRECT: u8 = 8;

impl BorrowedRelation<'_, '_> {
    /// Whether a packed action actually ran in staged or direct delivery,
    /// respectively, during expansion of this relation.
    pub fn packed_action_execution(&self) -> (bool, bool) {
        let observed = self
            .action_execution
            .load(std::sync::atomic::Ordering::Relaxed);
        (observed & PACKED_STAGED != 0, observed & PACKED_DIRECT != 0)
    }
}

impl<S: SuccessorSink> Traversal<'_, '_, '_, '_, S> {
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
        let layout = &*self.relation.layout;
        let malformed = NativeKernelProviderFailure::MalformedOutput;
        let start = binding * self.stride;
        let frame = position.direct_frame().ok_or_else(|| stop(BROKEN))?;
        let mut bytes = [0_u8; 8];
        self.charge_attempt(eval)?;
        let outcome = self.execute_packed_position(plan, position, &mut bytes, start)?;
        if let Some(probe) = self.relation.system.input().native_probe() {
            probe.borrowed_operation(true);
        }
        let choice = match outcome {
            NativeScalarPositionOutcome::PreconditionFalse => {
                self.summary.candidates += 1;
                return Ok(());
            }
            NativeScalarPositionOutcome::PostconditionFalse => {
                return self
                    .charge_disabled_range(frame.width, eval)
                    .map_err(Into::into);
            }
            NativeScalarPositionOutcome::Enabled => position
                .direct_rank(frame, bytes)
                .ok_or_else(|| self.provider_failure(start, malformed))?,
        };
        self.charge_disabled_range(choice + 1, eval)?;
        let ordinal = start.checked_add(choice).ok_or_else(|| stop(BROKEN))?;
        let post_state = layout
            .validate(&bytes)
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
        let Distribution::Direct { sink, context } = &mut self.distribution else {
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
            history: context.history,
            clocks: context.clocks,
            label,
        };
        sink.observe(
            if bytes.as_slice() == self.parent.bytes() {
                ExpansionEvent::EnabledSelfLoop(step)
            } else {
                ExpansionEvent::Enabled(step)
            },
            eval,
        )?;
        self.summary.enabled = true;
        self.charge_disabled_range(frame.width - choice - 1, eval)?;
        Ok(())
    }

    fn charge_attempt(&mut self, eval: &EvalContext<'_>) -> Result<(), ExpansionFailure> {
        if self.distribution.reselecting() {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)
        } else {
            self.candidates.advance(eval)
        }
    }

    fn charge_disabled_range(
        &mut self,
        count: u128,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        if count == 0 {
            return Ok(());
        }
        if self.distribution.reselecting() {
            return eval.bounds().poll().map_err(ExpansionFailure::from_stop);
        }
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let limit = self.candidates.limit();
        let used = self.candidates.used();
        if count > u128::from(limit - used) {
            self.candidates.position = limit;
            return Err(super::super::walk::exhausted(
                crate::simulation::ExpansionLimit::MaxCandidates,
                limit,
                limit.saturating_add(1),
            ));
        }
        let charged = u64::try_from(count).map_err(|_| stop(BROKEN))?;
        self.candidates.position = used + charged;
        self.summary.candidates += charged;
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

    fn invocation(
        &mut self,
        invocation: Invocation<'_>,
        packed: Option<(&PackedPositions<'_>, &packed_positions::Position<'_>)>,
        live: &[Member<'_>],
        out: &mut RowBuffer,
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
        let verdict = evaluate(
            self.relation,
            &invocation,
            invocation.observations,
            true,
            None,
            eval,
        )?;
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
        self.relation.observe_action_execution(compiled);
        if let Some(probe) = system.input().native_probe() {
            probe.borrowed_operation(compiled);
        }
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
                let frame = Frame::of(
                    system,
                    &invocation,
                    live,
                    &removed,
                    &created,
                    narrowing.as_ref(),
                    eval,
                )?;
                let packed = packed.filter(|_| {
                    membership.deletions.is_empty()
                        && membership.creations.is_empty()
                        && invocation.action.application.declaration.result().is_none()
                });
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
                let arms = if let Some(alternatives) = alternatives {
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
                let mut packed_post = [0_u8; 8];
                let mut packed_choice = None;
                let mut packed_range = None;
                let selected_frame = if let Some((plan, position)) =
                    packed.filter(|_| !self.distribution.observes_disabled())
                {
                    let width = frame.width();
                    if width == 0 {
                        continue;
                    }
                    self.charge_disabled_range(1, eval)?;
                    let Some(rank) = self.resolve_packed_rank(
                        plan,
                        position,
                        &frame,
                        &mut packed_post,
                        &mut assignment,
                        start,
                        eval,
                    )?
                    else {
                        self.charge_disabled_range(width - 1, eval)?;
                        continue;
                    };
                    self.charge_disabled_range(rank, eval)?;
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
                    let prepared_post = if let Some((plan, position)) = packed {
                        let malformed = NativeKernelProviderFailure::MalformedOutput;
                        let rank = match packed_choice {
                            Some(rank) => rank,
                            None => {
                                let rank = self.resolve_packed_rank(
                                    plan,
                                    position,
                                    &frame,
                                    &mut packed_post,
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
                        checked_write_sequence(
                            layout,
                            self.parent,
                            effects.updates(),
                            effects.len(),
                            out,
                            eval,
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
                        observations,
                        post,
                        effects,
                        &frame.references,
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
                    self.charge_disabled_range(width - local, eval)?;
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
            }
        }
        Ok(())
    }

    fn complete(
        &mut self,
        invocation: &Invocation<'_>,
        observations: &RowObservations<'_>,
        post: RowRef<'_>,
        effects: FrameEffects<'_>,
        references: &[ObjectReference],
        ordinal: u128,
        choice: u128,
        provider_accepted: bool,
        transition: &mut Option<Arc<[u8]>>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), S::Error> {
        let system = self.relation.system;
        let action = invocation.action;
        let result = action.application.declaration.result();
        // Frame execution may switch to interpretation under different value
        // limits. The checked finite result space still belongs to this
        // application, and each selected constant is copied under eval's bounds.
        let prepared = action.prepared_frame();
        let constants = prepared.and_then(|frame| frame.results.as_ref());
        let results = match (result, constants, prepared) {
            (Some(ty), None, Some(_)) => system.lowered_value_domain(ty, references, eval)?,
            (Some(ty), None, None) => system.value_domain(ty, references, eval)?,
            _ => None,
        };
        let dynamic_order = if prepared.is_some() {
            results
                .as_ref()
                .map(|domain| frames::ordered_domain_results(domain, system.typing(), eval))
                .transpose()?
        } else {
            None
        };
        let ordered = constants.or(dynamic_order.as_ref());
        let count = match ordered {
            Some(values) => values.len() as u128,
            None => results
                .as_ref()
                .map(|domain| domain.len(eval))
                .transpose()
                .map_err(construction_stop)?
                .unwrap_or(u128::from(result.is_none())),
        };
        let occurrence = self.occurrence(ordinal);
        let mut rejected = None;
        for rank in 0..count {
            if result.is_some() {
                self.charge_attempt(eval)?;
            }
            let selected_result = match ordered {
                Some(values) => values
                    .get(rank as usize)
                    .map(|value| value.checked_copy(eval.bounds()))
                    .transpose()
                    .map_err(ExpansionFailure::from_stop)?,
                None => results
                    .as_ref()
                    .map(|domain| domain.nth(rank, eval))
                    .transpose()
                    .map_err(construction_stop)?
                    .flatten(),
            };
            if constants.is_some() {
                if let Some(result) = &selected_result {
                    if !super::origins::visit_references(
                        result,
                        system.types,
                        false,
                        eval,
                        |reference, _| Ok(references.contains(reference)),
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
                    eval,
                )?
            };
            match verdict {
                Verdict::False => continue,
                Verdict::Partial(partials) => {
                    rejected =
                        self.record_findings(invocation, occurrence, Some(post), partials, eval)?;
                    continue;
                }
                Verdict::True => {}
            }
            let layout = &*self.relation.layout;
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
                        eval,
                    )?;
                    let step =
                        triomphe::Arc::try_new(step).map_err(|_| allocation::<StagedStep>())?;
                    preflight.event(preflight::Event::Enabled(step), eval)?;
                }
                Distribution::Stage {
                    window: Some(window),
                    ..
                } => {
                    if transition.is_none() {
                        *transition =
                            Some(action_label(system, invocation).encode(eval).map_err(
                                |error| super::canonical::expansion_failure(error.into()),
                            )?);
                    }
                    let key = self
                        .relation
                        .canonical_key_bytes(post, eval)
                        .map_err(super::canonical::expansion_failure)?;
                    let parent = self.parent;
                    let bytes = StagedStep::capture_bytes(invocation, parent, post, &effects)?;
                    window.insert_with(
                        transition.as_ref().ok_or_else(|| stop(BROKEN))?.clone(),
                        key,
                        ordinal,
                        bytes,
                        eval,
                        || {
                            let unchanged = layout
                                .equivalent_rows(parent, layout, post)
                                .map_err(read_failure)?;
                            let step = StagedStep::capture(
                                invocation,
                                occurrence,
                                choice,
                                parent,
                                post,
                                unchanged,
                                selected_result,
                                effects,
                                observations.origins.as_ref(),
                                eval,
                            )?;
                            triomphe::Arc::try_new(step)
                                .map(Some)
                                .map_err(|_| allocation::<StagedStep>())
                        },
                    )?;
                }
                Distribution::Selected { sink, context, .. } => {
                    let action_label = action_label(system, invocation);
                    self.relation
                        .validate_canonical_key(post, eval)
                        .map_err(super::canonical::expansion_failure)?;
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
                        eval,
                        *sink,
                    )?;
                }
                Distribution::Stage { window: None, .. } => {}
                Distribution::Direct { .. } => return Err(stop(BROKEN).into()),
            }
            self.summary.enabled = true;
            return Ok(());
        }
        self.reject(occurrence, rejected, eval)
    }

    fn reject(
        &mut self,
        occurrence: ActionOccurrence,
        reason: Option<Arc<ClauseOutcome>>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), S::Error> {
        if reason.is_none() && !self.distribution.observes_disabled() {
            return Ok(());
        }
        let occurrence = occurrence.disabled();
        match &mut self.distribution {
            Distribution::Choices(_)
            | Distribution::Selected { .. }
            | Distribution::Direct { .. } => Ok(()),
            Distribution::Stage {
                sink,
                rejected: Rejections::Immediate,
                ..
            } => observe_rejection(occurrence, reason.as_deref(), eval, *sink),
            Distribution::Stage {
                rejected: Rejections::Deferred(window),
                ..
            } => Ok(window.stage(occurrence, reason, eval)?),
            Distribution::Stage {
                rejected: Rejections::Ignore,
                ..
            } => Ok(()),
        }
    }

    fn resolve_packed_rank(
        &mut self,
        plan: &PackedPositions<'_>,
        position: &packed_positions::Position<'_>,
        frame: &Frame<'_>,
        packed_post: &mut [u8; 8],
        assignment: &mut Scratch<FieldValue>,
        ordinal: u128,
        eval: &EvalContext<'_>,
    ) -> Result<Option<u128>, S::Error> {
        let layout = &*self.relation.layout;
        let malformed = NativeKernelProviderFailure::MalformedOutput;
        match self.execute_packed_position(plan, position, packed_post, ordinal)? {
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
        packed_post: &mut [u8; 8],
        ordinal: u128,
    ) -> Result<NativeScalarPositionOutcome, S::Error> {
        self.packed_executed = true;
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
        mut partials: Scratch<(String, ClauseOutcome)>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<Arc<ClauseOutcome>>, ExpansionFailure> {
        let preflight = match &mut self.distribution {
            Distribution::Choices(preflight)
            | Distribution::Stage {
                findings: Some(preflight),
                ..
            } => preflight,
            Distribution::Stage {
                rejected: Rejections::Immediate | Rejections::Deferred(_),
                ..
            } => {
                return Ok(partials.drain().next().map(|(_, reason)| Arc::new(reason)));
            }
            Distribution::Stage {
                rejected: Rejections::Ignore,
                ..
            }
            | Distribution::Selected { .. }
            | Distribution::Direct { .. } => return Ok(None),
        };
        let label = action_label(self.relation.system, invocation)
            .resolve(eval)
            .map_err(|error| super::canonical::expansion_failure(error.into()))?;
        let state_key = candidate
            .map(|row| self.relation.canonical_key_bytes(row, eval))
            .transpose()
            .map_err(super::canonical::expansion_failure)?
            .map(crate::simulation::StateKey::from_canonical_bytes);
        let mut rejected = None;
        for (clause, reason) in partials.drain() {
            let outcome = preflight.finding(
                occurrence.disabled(),
                &label,
                state_key.as_ref(),
                clause,
                reason,
                eval,
            )?;
            rejected.get_or_insert(outcome);
        }
        Ok(rejected)
    }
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
    Partial(Scratch<(String, ClauseOutcome)>),
}

fn evaluate(
    relation: &BorrowedRelation<'_, '_>,
    invocation: &Invocation<'_>,
    observations: &RowObservations<'_>,
    pre: bool,
    result: Option<&Value>,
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
        let prepared = relation.predicates.read_operation(
            system,
            &relation.layout,
            index,
            action.object,
            &action.receiver,
            observations,
            pre,
            eval,
        )?;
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
        merge_verdict(&mut verdict, next, || entries[index].name.clone(), eval)?;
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
            || contracts::operation_clause_name(clause),
            eval,
        )?;
        if pre && !matches!(verdict, Verdict::True) {
            break;
        }
    }
    Ok(verdict)
}

fn merge_verdict(
    outcome: &mut Verdict,
    next: contracts::ClauseEvaluationVerdict,
    name: impl FnOnce() -> String,
    ctx: &EvalContext<'_>,
) -> Result<(), ExpansionFailure> {
    use contracts::ClauseEvaluationVerdict::{False, True, Undecided};
    match next {
        True => {}
        False => *outcome = Verdict::False,
        Undecided(ClauseOutcome::KernelStopped(stop)) => return Err(stop.into()),
        Undecided(ClauseOutcome::Allocation { requested, .. }) => {
            return Err(ExpansionFailure::allocation(requested))
        }
        Undecided(reason) => {
            if matches!(outcome, Verdict::True) {
                *outcome = Verdict::Partial(Scratch::default());
            }
            if let Verdict::Partial(partials) = outcome {
                partials.reserve(partials.len().saturating_add(1), ctx)?;
                partials.push((name(), reason), ctx)?;
            }
        }
    }
    Ok(())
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
        label: &dyn TransitionLabel,
        unchanged: bool,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        let action = self.invocation.action;
        let exact_arguments = self.invocation.arguments;
        let loans = try_collect(
            exact_arguments
                .iter()
                .map(|(_, value)| ValueLoan::new(layout, types, value, eval)),
        )?
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
        let arguments = try_collect(loans.iter().map(ValueLoan::view))?;
        let result = self
            .result
            .map(|value| ValueLoan::new(layout, types, value, eval))
            .transpose()?;
        let ranks = action.ranks(self.invocation.rank);
        let effects = try_collect(self.effects.updates())?;
        let post_state = layout.canonical_row_view(self.post).map_err(read_failure)?;
        let step = StepRef {
            parent,
            post_state,
            operation: &action.application.key,
            receiver: Some(&action.receiver),
            arguments: &arguments,
            exact_arguments,
            argument_ranks: &ranks,
            occurrence: self.occurrence,
            choice: NativeRank::Present(self.choice),
            result: result.as_ref().map(ValueLoan::view),
            exact_result: self.result,
            effects: StepEffects::Bound(&effects),
            prepared: None,
            parent_origins: context.parent_origins,
            origins: self.origins,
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
    #[implements("FR-1070-AC-13", "FR-1097-AC-9")]
    fn new(
        layout: &'a PackedLayout,
        types: &TypeEnvironment,
        value: &'a Value,
        eval: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let view = match value {
            Value::Boolean(value) => ValueRef::Bool(*value),
            Value::Integer(value) => ValueRef::BoundedInteger {
                lower: value,
                offset: 0,
            },
            Value::Enum(value) => {
                return Ok(Self::Enumeration(
                    PackedLayout::node_identity_bytes(value.variant().owner(), eval.bounds())
                        .map_err(read_failure)?,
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
                    PackedLayout::reference_identity_bytes(reference, eval.bounds())
                        .map_err(read_failure)?,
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
                let identity =
                    PackedLayout::node_identity_bytes(value.declaration(), eval.bounds())
                        .map_err(read_failure)?;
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
                    PackedLayout::node_identity_bytes(value.declaration(), eval.bounds())
                        .map_err(read_failure)?,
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
