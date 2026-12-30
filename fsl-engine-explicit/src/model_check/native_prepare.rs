// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1070 admission and preparation accounting for the native EN-1 route.

use super::ModelCheckRequest;
use filament_exact::{Bounds, Needed};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::native_ir::{
    NativeClause, NativeExpression, NativeFieldLayout, NativeFrameAction, NativeFrameObject,
    NativeInitialStates, NativeLiteral, NativeModelIr, NativeObservation, NativeValueDomain,
};
#[cfg(feature = "engine-probe")]
use fsl_eval::simulation::model::{compiled_rows::RowCoverage, BorrowedRelation};
use fsl_eval::simulation::{
    model::ModelSystem, ExpansionFailure, NativeIrExportError, NativeIrUnsupported,
    NativeKernelCompileError, NativeKernelPreparationMeter, NativeKernelPreparationStopped,
    NativeModelPreparationError, NativeSourceLocus,
};
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
use fsl_foundation::Setting;
use fsl_replay_base::model_check::item::ModelCheckItem;
use ix_trace_rs::implements;

/// Independent limits for compiling an admitted native transition relation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativePreparationLimits {
    /// Executable and immutable generated table bytes retained.
    pub code_bytes: u64,
}

impl Default for NativePreparationLimits {
    fn default() -> Self {
        Self {
            code_bytes: Setting::ModelCheckNativePrepareCodeBytes
                .default_bound()
                .unwrap_or(67_108_864),
        }
    }
}

/// Classification of the requested native preparation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativePreparationRoute {
    /// This request uses its ordinary EN-1 reference route.
    Reference,
    /// This checked occurrence lies outside the native profile.
    Unsupported {
        /// Stable checked export refusal family.
        kind: NativeIrUnsupported,
        /// Authenticated authored occurrence.
        locus: NativeSourceLocus,
    },
    /// The compiler prepared and installed this admitted model's provider.
    Native,
}

/// Failure of native preparation after an eligible route has been selected.
#[derive(Debug)]
pub enum NativePreparationError {
    /// The original caller bound or interruption stopped preparation.
    Stopped(StopRecord),
    /// The original model preparation failed or stopped while exporting.
    Model(ExpansionFailure),
    /// The checked model's identity or reference admission failed.
    Admission(fsl_semantics::model::observation::AdmissionFailure),
    /// The layout does not fit the published finite representation.
    UnrepresentableLayout,
    /// The compiled provider could not prepare this model.
    Compiler(NativeKernelCompileError),
    /// A provider is already installed on this model.
    AlreadyPrepared,
}

/// Classify the requested route and prepare the provider with explicit bounds.
///
/// # Errors
/// Preparation stops, model failures, and compiler failures retain their
/// typed cause and do not select the reference explorer.
pub fn prepare_native_model(
    request: &ModelCheckRequest<'_>,
    system: &ModelSystem<'_>,
    limits: NativePreparationLimits,
    retained: &fsl_foundation::budget::Budget,
    ctx: &EvalContext<'_>,
) -> Result<NativePreparationRoute, NativePreparationError> {
    prepare(
        request,
        system,
        &mut PreparationMeter::new(limits, ctx.bounds()),
        retained,
        ctx,
    )
}

/// Install specializations on an already admitted borrowed relation. A
/// capability miss keeps the interpreted relation. Preserve the caller's
/// cancellation or generated-code limit if preparation stops.
#[cfg(feature = "engine-probe")]
#[implements("FR-1070-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
pub(super) fn prepare_borrowed_relation(
    relation: &mut BorrowedRelation<'_, '_>,
    limits: NativePreparationLimits,
    ctx: &EvalContext<'_>,
) -> Result<Option<RowCoverage>, NativePreparationError> {
    let mut meter = PreparationMeter::new(limits, ctx.bounds());
    relation.compile(&mut meter).map_err(|error| match error {
        NativeKernelCompileError::PreparationStopped => meter.take_failure(),
        error => NativePreparationError::Compiler(error),
    })
}

#[implements("FR-1070-AC-2", "FR-1070-AC-4")]
fn eligible(request: &ModelCheckRequest<'_>, system: &ModelSystem<'_>) -> bool {
    let input = system.input();
    let probability = &input.probabilistic;
    let ModelCheckItem::Invariant { clause } = request.item else {
        return false;
    };
    let selected = input
        .state_clauses
        .iter()
        .find(|entry| entry.identity == *clause.node && entry.claim == *clause.claim);
    request.fingerprint.is_none()
        && request.spill_memory_ceiling_bytes.is_none()
        && request.reductions.is_empty()
        && request.temporal_clock_selections.is_empty()
        && request.max_depth.is_none()
        && input.time_sources.is_empty()
        && input.timed_models.is_empty()
        && input.terminals.as_ref().is_ok_and(Vec::is_empty)
        && probability.random_parameters().is_empty()
        && probability.rewards().is_empty()
        && probability.delays().is_empty()
        && probability.workloads().is_empty()
        && probability.claims().is_empty()
        && request.workers == 1
        && selected.is_some_and(|entry| {
            entry.invariant
                && entry.operation.is_none()
                && entry.observation == filament_checked::model::observation::Observation::Current
        })
        && input
            .state_clauses
            .iter()
            .filter(|entry| entry.invariant)
            .count()
            == 1
        && !input
            .state_clauses
            .iter()
            .any(|entry| !entry.invariant && entry.operation.is_none())
        && !input.independent_evidence_requested()
        && system.native_fixed_population_preflight()
        // This only chooses the checked compiler. Direct packed discovery
        // additionally requires ModelSystem::native_scalar_plan to succeed.
        && matches!(&request.item, ModelCheckItem::Invariant { clause }
            if request.subject.simulation.input.matches_native_invariant(clause.name, clause.node, clause.claim))
            && request.subject.simulation.input.permits_untimed_native_invariant()
}

pub(super) fn prepare(
    request: &ModelCheckRequest<'_>,
    system: &ModelSystem<'_>,
    meter: &mut PreparationMeter<'_>,
    retained: &fsl_foundation::budget::Budget,
    ctx: &EvalContext<'_>,
) -> Result<NativePreparationRoute, NativePreparationError> {
    let Some(probe) = system.input().native_probe() else {
        return select(request, system, meter, retained, ctx);
    };
    let before = (meter.visits, meter.bytes);
    probe.preparing();
    let result = select(request, system, meter, retained, ctx);
    let reason = match &result {
        Ok(NativePreparationRoute::Native) => "native",
        Ok(NativePreparationRoute::Reference) if !eligible(request, system) => "excluded-request",
        Ok(NativePreparationRoute::Reference)
            if system.input().native_kernel_compiler().is_none() =>
        {
            "no-compiler"
        }
        Ok(NativePreparationRoute::Reference) => "no-layout",
        Ok(NativePreparationRoute::Unsupported { kind, locus }) => {
            probe.prepared(
                &format!("unsupported {kind:?} at {locus:?}"),
                meter.visits - before.0,
                meter.bytes - before.1,
            );
            return result;
        }
        Err(_) => "preparation-failed",
    };
    probe.prepared(reason, meter.visits - before.0, meter.bytes - before.1);
    result
}

fn select(
    request: &ModelCheckRequest<'_>,
    system: &ModelSystem<'_>,
    meter: &mut PreparationMeter<'_>,
    retained: &fsl_foundation::budget::Budget,
    ctx: &EvalContext<'_>,
) -> Result<NativePreparationRoute, NativePreparationError> {
    if !eligible(request, system) || system.input().native_kernel_compiler().is_none() {
        return Ok(NativePreparationRoute::Reference);
    }
    match system.prepare_native_successors_with_profile(ctx, meter, |ir| {
        supports_narrow_safety_profile(ir, request, system, retained)
    }) {
        Ok(true) => Ok(NativePreparationRoute::Native),
        Ok(false) => Ok(NativePreparationRoute::Reference),
        Err(NativeModelPreparationError::Export(error)) => match error {
            NativeIrExportError::Unsupported { kind, locus } => {
                Ok(NativePreparationRoute::Unsupported { kind, locus })
            }
            NativeIrExportError::Meter(_) => Err(meter.take_failure()),
            NativeIrExportError::Model(error) => Err(NativePreparationError::Model(error)),
            NativeIrExportError::Admission(error) => Err(NativePreparationError::Admission(error)),
            NativeIrExportError::UnrepresentableLayout => {
                Err(NativePreparationError::UnrepresentableLayout)
            }
        },
        Err(NativeModelPreparationError::Compile(NativeKernelCompileError::PreparationStopped)) => {
            Err(meter.take_failure())
        }
        Err(NativeModelPreparationError::Compile(error)) => {
            Err(NativePreparationError::Compiler(error))
        }
        Err(NativeModelPreparationError::AlreadyPrepared) => {
            Err(NativePreparationError::AlreadyPrepared)
        }
        Err(NativeModelPreparationError::CompilerUnavailable) => Err(
            NativePreparationError::Compiler(NativeKernelCompileError::Backend),
        ),
    }
}

/// Keep this early profile deliberately smaller than the general packed IR.
/// The outer EN-1 run still owns roots, FIFO failure choice, boundary handling,
/// and canonical successor ordering; this admits only the relation shapes for
/// which the native operation table has a complete, deterministic account.
#[implements("FR-1070-AC-2", "FR-1070-AC-4")]
fn supports_narrow_safety_profile(
    ir: &NativeModelIr,
    request: &ModelCheckRequest<'_>,
    system: &ModelSystem<'_>,
    retained: &fsl_foundation::budget::Budget,
) -> bool {
    // A declaration's raw state clauses need not be the complete bound
    // contract for this receiver. Decline before installing either native path.
    if !ir.homogeneous_scalar_receivers() || !system.native_scalar_matches(ir) {
        return false;
    }
    let object = &ir.layout.objects[0];
    if object.variants.len() != 1 || !matches!(&ir.initial, NativeInitialStates::ReferenceGenerator)
    {
        return false;
    }
    let variant = &object.variants[0];
    if variant.fields.iter().any(|field| {
        field.optional
            || !matches!(
                field.domain,
                NativeValueDomain::Boolean
                    | NativeValueDomain::Integer { .. }
                    | NativeValueDomain::Enumeration { .. }
            )
    }) {
        return false;
    }
    let Some(key_bits) = variant.fields.iter().try_fold(0usize, |bits, field| {
        bits.checked_add(usize::from(field.bit_width))
    }) else {
        return false;
    };
    // Constant presence and variant bits do not enter the membership key.
    let Some(key_bits) = key_bits.checked_mul(ir.layout.objects.len()) else {
        return false;
    };
    let Ok(key_bits) = u32::try_from(key_bits) else {
        return false;
    };
    let Some(seen_bytes) =
        super::check::scalar_seen::membership_bytes(key_bits, request.limits.limits.max_states)
    else {
        return false;
    };
    let retained_setting = Setting::AnalysisRetainedBytes;
    let available_retained = retained
        .bound(retained_setting)
        .unwrap_or(0)
        .saturating_sub(retained.consumed(retained_setting).unwrap_or(0));
    if ir.layout.bit_len > 64
        || variant.fields.iter().any(|field| field.bit_width == 0)
        || seen_bytes > available_retained
    {
        return false;
    }

    let ModelCheckItem::Invariant { clause } = request.item else {
        return false;
    };
    let Some(selected) = system
        .input()
        .state_clauses
        .iter()
        .find(|entry| entry.identity == *clause.node && entry.claim == *clause.claim)
    else {
        return false;
    };
    if !selected.invariant
        || selected.operation.is_some()
        || selected.observation != filament_checked::model::observation::Observation::Current
        || variant.effective.as_ref() != Some(&selected.context)
        || system
            .input()
            .state_clauses
            .iter()
            .filter(|entry| entry.invariant)
            .count()
            != 1
        || system
            .input()
            .state_clauses
            .iter()
            .any(|entry| entry.operation.is_none() && !entry.invariant)
        || ir.invariants.len() != 1
        || ir.invariants[0].identity != *clause.node
        || !total_clause(&ir.invariants[0], true)
    {
        return false;
    }

    let declared_operations = system.operations();
    if declared_operations.len() != ir.operations.len() {
        return false;
    }
    ir.operations.iter().all(|operation| {
        let Some((declaring, name, _text)) = declared_operations
            .iter()
            .find(|(_, _, text)| *text == operation.operation_text)
        else {
            return false;
        };
        if operation.receiver_variant != variant.declaration
            || !variant.effective.as_ref().is_some_and(|receiver| {
                system.native_operation_applies(receiver, &operation.declaration)
            })
            || !operation.parameters.is_empty()
            || !operation
                .preconditions
                .iter()
                .all(|clause| total_clause(clause, false))
        {
            return false;
        }

        let mut exported_clauses = operation
            .preconditions
            .iter()
            .chain(&operation.postconditions)
            .map(|clause| clause.identity.clone())
            .collect::<Vec<_>>();
        let mut admitted_clauses = system
            .input()
            .state_clauses
            .iter()
            .filter(|entry| {
                entry
                    .operation
                    .as_ref()
                    .is_some_and(|(owner, operation_name)| {
                        owner == declaring && operation_name == name
                    })
            })
            .map(|entry| entry.identity.clone())
            .collect::<Vec<_>>();
        exported_clauses.sort();
        admitted_clauses.sort();
        if exported_clauses != admitted_clauses {
            return false;
        }

        let mut written_fields = Vec::new();
        if !operation.frame.iter().all(|action| {
            let NativeFrameAction::WriteField {
                object: NativeFrameObject::Fixed(0) | NativeFrameObject::Receiver(0),
                field,
                ..
            } = action
            else {
                return false;
            };
            if ir.layout.objects.len() > 1
                && matches!(
                    action,
                    NativeFrameAction::WriteField {
                        object: NativeFrameObject::Fixed(_),
                        ..
                    }
                )
            {
                return false;
            }
            if written_fields.contains(field) {
                return false;
            }
            written_fields.push(*field);
            variant
                .fields
                .iter()
                .any(|candidate| candidate.index == *field)
        }) {
            return false;
        }
        valid_postconditions(&operation.postconditions, &written_fields, &variant.fields)
    })
}

/// Exclude partial, dynamically bound, or history-dependent expressions.
/// `current_only` is used for the selected safety invariant; transition clauses
/// may read their checked pre/post observations.
fn total_clause(clause: &NativeClause, current_only: bool) -> bool {
    if clause.root >= clause.nodes.len() {
        return false;
    }
    let receiver = match clause.parameters.as_slice() {
        [] => None,
        [parameter] if parameter.name.as_deref() == Some("self") => Some(parameter.slot),
        _ => return false,
    };
    for (index, node) in clause.nodes.iter().enumerate() {
        if let NativeExpression::Local(slot) = &node.expression {
            if receiver != Some(*slot)
                || !clause.nodes.iter().any(|candidate| {
                    matches!(
                        &candidate.expression,
                        NativeExpression::Field {
                            object: Some(object),
                            ..
                        } if *object == index
                    )
                })
            {
                return false;
            }
        }
    }
    clause.nodes.iter().all(|node| {
        if !matches!(
            node.domain,
            NativeValueDomain::Boolean | NativeValueDomain::Integer { .. } | NativeValueDomain::Enumeration { .. }
        ) && !matches!((&node.expression, receiver), (NativeExpression::Local(slot), Some(receiver)) if *slot == receiver)
        {
            return false;
        }
        match &node.expression {
            NativeExpression::Literal(NativeLiteral::EnumMember(rank)) => enum_code(*rank, &node.domain),
            NativeExpression::Literal(NativeLiteral::Boolean(_) | NativeLiteral::Integer(_)) => {
                true
            }
            NativeExpression::Literal(_) => false,
            NativeExpression::Field {
                object,
                observation,
                ..
            } => {
                let object_is_self = object.is_none_or(|object| {
                    clause.nodes.get(object).is_some_and(|node| {
                        matches!(
                            (&node.expression, receiver),
                            (NativeExpression::Local(slot), Some(receiver)) if *slot == receiver
                        )
                    })
                });
                object_is_self
                    && if current_only {
                        *observation == NativeObservation::Current
                    } else {
                        *observation == NativeObservation::Pre
                    }
            }
            NativeExpression::Pre(_) => false,
            NativeExpression::IntegerIdentity(child) => clause.nodes.get(*child).is_some_and(
                |child| integer_interval_contains(&node.domain, &child.domain),
            ),
            NativeExpression::Coerce { value, .. } => clause.nodes.get(*value).is_some_and(
                |child| integer_interval_contains(&node.domain, &child.domain),
            ),
            NativeExpression::Not(_)
            | NativeExpression::And(_, _)
            | NativeExpression::Or(_, _)
            | NativeExpression::Implies(_, _)
            | NativeExpression::Equal(_, _)
            | NativeExpression::NotEqual(_, _)
            | NativeExpression::Less(_, _)
            | NativeExpression::LessEqual(_, _)
            | NativeExpression::Greater(_, _)
            | NativeExpression::GreaterEqual(_, _)
            | NativeExpression::IntegerMultiply(_, _)
            | NativeExpression::IntegerQuotient(_, _, _)
            | NativeExpression::IntegerAdd(_, _)
            | NativeExpression::IntegerSubtract(_, _, _)
            | NativeExpression::IntegerModulo(_, _, _) => true,
            NativeExpression::Local(slot) => receiver == Some(*slot),
            NativeExpression::Present(_)
            | NativeExpression::Unwrap(_)
            | NativeExpression::Some(_)
            | NativeExpression::IeeeEqual(_, _) => false,
        }
    })
}

fn integer_interval_contains(outer: &NativeValueDomain, inner: &NativeValueDomain) -> bool {
    match (outer, inner) {
        (
            NativeValueDomain::Integer {
                lower_value: outer_lower,
                upper_value: outer_upper,
                ..
            },
            NativeValueDomain::Integer {
                lower_value: inner_lower,
                upper_value: inner_upper,
                ..
            },
        ) => outer_lower <= inner_lower && inner_upper <= outer_upper,
        _ => false,
    }
}

fn safe_integer_conversion_child(clause: &NativeClause, index: usize) -> Option<usize> {
    let node = clause.nodes.get(index)?;
    let child = match &node.expression {
        NativeExpression::IntegerIdentity(child) => *child,
        NativeExpression::Coerce { value, .. } => *value,
        _ => return None,
    };
    // Checked exports are topological. A forward edge must never loop
    // during assignment admission, even in a malformed export.
    if child >= index {
        return None;
    }
    let child_node = clause.nodes.get(child)?;
    integer_interval_contains(&node.domain, &child_node.domain).then_some(child)
}

fn valid_postconditions(
    clauses: &[NativeClause],
    written_fields: &[u32],
    fields: &[NativeFieldLayout],
) -> bool {
    let mut assignments = Vec::new();
    for clause in clauses {
        let mut pending = vec![clause.root];
        while let Some(index) = pending.pop() {
            let Some(node) = clause.nodes.get(index) else {
                return false;
            };
            if let NativeExpression::And(left, right) = &node.expression {
                if *left >= index || *right >= index {
                    return false;
                }
                pending.push(*left);
                pending.push(*right);
                continue;
            }
            if let Some(field) = post_assignment_field(clause, index, fields) {
                assignments.push(field);
            } else if !total_post_guard(clause, index) {
                return false;
            }
        }
    }
    assignments.sort_unstable();
    let mut expected = written_fields.to_vec();
    expected.sort_unstable();
    assignments == expected
}

fn post_assignment_field(
    clause: &NativeClause,
    root: usize,
    fields: &[NativeFieldLayout],
) -> Option<u32> {
    let NativeExpression::Equal(left, right) = &clause.nodes.get(root)?.expression else {
        return None;
    };
    let receiver = clause
        .parameters
        .iter()
        .find(|parameter| parameter.name.as_deref() == Some("self"))
        .map(|parameter| parameter.slot);
    let receiver_object = |object: Option<usize>| {
        object.is_none_or(|object| {
            clause.nodes.get(object).is_some_and(|node| {
                matches!((&node.expression, receiver), (NativeExpression::Local(slot), Some(receiver)) if *slot == receiver)
            })
        })
    };
    let post_field = |index: usize| match &clause.nodes.get(index)?.expression {
        NativeExpression::Field {
            object,
            field,
            observation: NativeObservation::Post,
        } if receiver_object(*object) => Some(*field),
        _ => None,
    };
    let copy_or_literal = |index: usize, layout: &NativeFieldLayout| {
        let mut source_index = index;
        while let Some(child) = safe_integer_conversion_child(clause, source_index) {
            source_index = child;
        }
        let Some(source_node) = clause.nodes.get(source_index) else {
            return false;
        };
        match &source_node.expression {
            NativeExpression::Literal(NativeLiteral::Boolean(_)) => {
                matches!(layout.domain, NativeValueDomain::Boolean)
            }
            NativeExpression::Literal(NativeLiteral::Integer(rank)) => {
                integer_literal_in_domain(*rank, &source_node.domain, &layout.domain)
            }
            NativeExpression::Literal(NativeLiteral::EnumMember(rank)) => {
                source_node.domain == layout.domain && enum_code(*rank, &source_node.domain)
            }
            _ => pre_field_domain(clause, source_index, receiver_object).is_some_and(|source| {
                match (&layout.domain, source) {
                    (NativeValueDomain::Boolean, NativeValueDomain::Boolean) => true,
                    (NativeValueDomain::Integer { .. }, NativeValueDomain::Integer { .. }) => {
                        integer_interval_contains(&layout.domain, source)
                    }
                    (
                        NativeValueDomain::Enumeration { .. },
                        NativeValueDomain::Enumeration { .. },
                    ) => layout.domain == *source,
                    _ => false,
                }
            }),
        }
    };
    for (target, value) in [(*left, *right), (*right, *left)] {
        let Some(field) = post_field(target) else {
            continue;
        };
        let layout = fields.iter().find(|candidate| candidate.index == field)?;
        if copy_or_literal(value, layout) {
            return Some(field);
        }
    }
    None
}

fn enum_code(rank: u32, domain: &NativeValueDomain) -> bool {
    matches!(domain, NativeValueDomain::Enumeration { declaration, variants, .. }
        if variants.get(rank as usize).is_some_and(|v| v.owner() == declaration))
}

fn integer_literal_in_domain(
    rank: u64,
    literal_domain: &NativeValueDomain,
    field_domain: &NativeValueDomain,
) -> bool {
    let NativeValueDomain::Integer {
        lower_value: literal_value,
        upper_value: literal_upper,
        ..
    } = literal_domain
    else {
        return false;
    };
    if rank != 0 || literal_value != literal_upper {
        return false;
    }
    let NativeValueDomain::Integer {
        lower_value,
        upper_value,
        ..
    } = field_domain
    else {
        return false;
    };
    lower_value.as_ref() <= literal_value.as_ref() && literal_value.as_ref() <= upper_value.as_ref()
}

fn pre_field_domain<'a>(
    clause: &'a NativeClause,
    index: usize,
    receiver_object: impl Fn(Option<usize>) -> bool,
) -> Option<&'a NativeValueDomain> {
    let node = clause.nodes.get(index)?;
    match &node.expression {
        NativeExpression::Field {
            object,
            observation: NativeObservation::Pre,
            ..
        } if receiver_object(*object) => Some(&node.domain),
        NativeExpression::Pre(child) => {
            let node = clause.nodes.get(*child)?;
            match &node.expression {
                NativeExpression::Field {
                    object,
                    observation: NativeObservation::Post,
                    ..
                } if receiver_object(*object) => Some(&node.domain),
                _ => None,
            }
        }
        _ => None,
    }
}

fn total_post_guard(clause: &NativeClause, root: usize) -> bool {
    let receiver = match clause.parameters.as_slice() {
        [] => None,
        [parameter] if parameter.name.as_deref() == Some("self") => Some(parameter.slot),
        _ => return false,
    };
    const MAX_PENDING: usize = 512;
    if root >= clause.nodes.len() {
        return false;
    }
    let object_is_self = |object: Option<usize>| {
        object.is_none_or(|object| {
            clause.nodes.get(object).is_some_and(|node| {
                matches!(
                    (&node.expression, receiver),
                    (NativeExpression::Local(slot), Some(receiver)) if *slot == receiver
                )
            })
        })
    };
    let mut pending = [0usize; MAX_PENDING];
    let mut len = 1usize;
    pending[0] = root;
    while len != 0 {
        len -= 1;
        let index = pending[len];
        let Some(node) = clause.nodes.get(index) else {
            return false;
        };
        if !matches!(
            node.domain,
            NativeValueDomain::Boolean
                | NativeValueDomain::Integer { .. }
                | NativeValueDomain::Enumeration { .. }
        ) {
            return false;
        }
        let mut push = |child: usize| {
            if child >= index || len == MAX_PENDING {
                return false;
            }
            pending[len] = child;
            len += 1;
            true
        };
        let supported = match &node.expression {
            NativeExpression::Literal(NativeLiteral::EnumMember(rank)) => enum_code(*rank, &node.domain),
            NativeExpression::Literal(NativeLiteral::Boolean(_) | NativeLiteral::Integer(_)) => {
                true
            }
            NativeExpression::Field {
                object,
                observation: NativeObservation::Pre,
                ..
            } => object_is_self(*object),
            NativeExpression::Pre(child) => clause.nodes.get(*child).is_some_and(|child| {
                matches!(
                    (&child.expression, &child.domain),
                    (
                        NativeExpression::Field {
                            object,
                            observation: NativeObservation::Post,
                            ..
                        },
                        NativeValueDomain::Boolean | NativeValueDomain::Integer { .. } | NativeValueDomain::Enumeration { .. }
                    ) if object_is_self(*object)
                )
            }),
            NativeExpression::IntegerIdentity(child) => clause
                .nodes
                .get(*child)
                .is_some_and(|child| integer_interval_contains(&node.domain, &child.domain))
                && push(*child),
            NativeExpression::Coerce { value, .. } => clause
                .nodes
                .get(*value)
                .is_some_and(|child| integer_interval_contains(&node.domain, &child.domain))
                && push(*value),
            NativeExpression::Not(child) => push(*child),
            NativeExpression::And(left, right)
            | NativeExpression::Or(left, right)
            | NativeExpression::Implies(left, right)
            | NativeExpression::Equal(left, right)
            | NativeExpression::NotEqual(left, right)
            | NativeExpression::Less(left, right)
            | NativeExpression::LessEqual(left, right)
            | NativeExpression::Greater(left, right)
            | NativeExpression::GreaterEqual(left, right) => push(*left) && push(*right),
            NativeExpression::IntegerMultiply(left, right)
            | NativeExpression::IntegerAdd(left, right)
            | NativeExpression::IntegerSubtract(left, right, _) => push(*left) && push(*right),
            NativeExpression::IntegerQuotient(value, _, _)
            | NativeExpression::IntegerModulo(value, _, _) => push(*value),
            NativeExpression::Field { .. }
            | NativeExpression::Literal(_)
            | NativeExpression::Local(_)
            | NativeExpression::Present(_)
            | NativeExpression::Unwrap(_)
            | NativeExpression::Some(_)
            | NativeExpression::IeeeEqual(_, _) => false,
        };
        if !supported {
            return false;
        }
    }
    true
}

pub(super) struct PreparationMeter<'a> {
    limits: NativePreparationLimits,
    bounds: &'a Bounds,
    visits: u64,
    bytes: u64,
    failure: Option<NativePreparationError>,
}

#[cfg(test)]
mod tests {
    use super::{integer_interval_contains, integer_literal_in_domain, NativeValueDomain};
    use filament_exact::Integer;
    use std::sync::Arc;

    fn integer_domain(lower: u64, upper: u64) -> NativeValueDomain {
        NativeValueDomain::Integer {
            lower: lower.to_string(),
            upper: upper.to_string(),
            lower_value: Arc::new(Integer::from(lower)),
            upper_value: Arc::new(Integer::from(upper)),
        }
    }

    #[test]
    fn integer_literals_use_their_exact_singleton_domain_not_the_rank() {
        assert!(integer_literal_in_domain(
            0,
            &integer_domain(11, 11),
            &integer_domain(10, 11)
        ));
        assert!(!integer_literal_in_domain(
            0,
            &integer_domain(2, 2),
            &integer_domain(0, 1)
        ));
        assert!(!integer_literal_in_domain(
            1,
            &integer_domain(1, 1),
            &integer_domain(0, 1)
        ));
    }

    #[test]
    fn integer_conversion_totality_requires_interval_containment() {
        let target = integer_domain(0, 10);
        let contained = integer_domain(2, 8);
        let wider = integer_domain(0, 11);
        assert!(integer_interval_contains(&target, &contained));
        assert!(!integer_interval_contains(&target, &wider));
        assert!(!integer_interval_contains(&contained, &target));
    }
}

impl<'a> PreparationMeter<'a> {
    pub(super) fn new(limits: NativePreparationLimits, bounds: &'a Bounds) -> Self {
        Self {
            limits,
            bounds,
            visits: 0,
            bytes: 0,
            failure: None,
        }
    }

    fn take_failure(&mut self) -> NativePreparationError {
        self.failure
            .take()
            .unwrap_or(NativePreparationError::Compiler(
                NativeKernelCompileError::Backend,
            ))
    }

    fn check_code_size(&mut self, amount: u64) -> Result<(), NativeKernelPreparationStopped> {
        let bound = self.limits.code_bytes;
        let used = &mut self.bytes;
        let cause = StopCause::StorageLimit;
        let unit = StopUnit::Bytes;
        let setting = Setting::ModelCheckNativePrepareCodeBytes;
        let needed = match used.checked_add(amount) {
            Some(next) if next <= bound => {
                *used = next;
                return Ok(());
            }
            Some(next) => Needed::AtLeast(next),
            None => Needed::Unrepresentable,
        };
        let stop = StopRecord::limit(
            cause,
            setting.name(),
            bound,
            StopNeeded {
                amount: needed,
                unit,
            },
        )
        .expect("generated code has a registered size setting");
        self.failure = Some(NativePreparationError::Stopped(stop));
        Err(NativeKernelPreparationStopped)
    }
}

impl NativeKernelPreparationMeter for PreparationMeter<'_> {
    #[implements("FR-1070-AC-8")]
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        if self.visits & 255 == 0 {
            self.check_reuse()?;
        }
        self.visits = self.visits.saturating_add(1);
        Ok(())
    }

    #[implements("FR-1070-AC-7", "FR-1070-AC-8")]
    fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
        self.check_code_size(bytes)
    }

    #[implements("FR-1070-AC-16")]
    fn check_reuse(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        if self.failure.is_some() {
            return Err(NativeKernelPreparationStopped);
        }
        if let Err(stop) = self.bounds.poll() {
            self.failure = Some(NativePreparationError::Model(ExpansionFailure::from_stop(
                stop,
            )));
            return Err(NativeKernelPreparationStopped);
        }
        Ok(())
    }
}
