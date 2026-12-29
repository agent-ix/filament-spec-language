// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1070 admission and preparation accounting for the native EN-1 route.

use super::ModelCheckRequest;
use filament_exact::{Bounds, Needed};
use filament_semantic_value::fairness::PropertyForm;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::native_ir::{
    NativeClause, NativeExpression, NativeFieldLayout, NativeFrameAction, NativeFrameObject,
    NativeInitialStates, NativeLiteral, NativeModelIr, NativeObservation, NativeValueDomain,
};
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
    ctx: &EvalContext<'_>,
) -> Result<NativePreparationRoute, NativePreparationError> {
    prepare(
        request,
        system,
        &mut PreparationMeter::new(limits, ctx.bounds()),
        ctx,
    )
}

#[implements("FR-1070-AC-2", "FR-1070-AC-4")]
fn eligible(request: &ModelCheckRequest<'_>, system: &ModelSystem<'_>) -> bool {
    let input = system.input();
    let probability = &input.probabilistic;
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
        // This only chooses the checked compiler. Direct packed discovery
        // additionally requires ModelSystem::native_scalar_plan to succeed.
        && ((matches!(&request.item, ModelCheckItem::Invariant { clause }
            if request.subject.simulation.input.matches_native_invariant(clause.name, clause.node, clause.claim))
            && request.subject.simulation.input.permits_untimed_native_invariant())
            || matches!(
                &request.item,
                ModelCheckItem::Clause { clause, .. }
                    if matches!(
                        clause.property_form(),
                        Some(PropertyForm::Safety | PropertyForm::ReachableInvariant)
                    )
            ))
}

pub(super) fn prepare(
    request: &ModelCheckRequest<'_>,
    system: &ModelSystem<'_>,
    meter: &mut PreparationMeter<'_>,
    ctx: &EvalContext<'_>,
) -> Result<NativePreparationRoute, NativePreparationError> {
    let Some(probe) = system.input().native_probe() else {
        return select(request, system, meter, ctx);
    };
    let before = (meter.visits, meter.bytes);
    probe.preparing();
    let result = select(request, system, meter, ctx);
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
    ctx: &EvalContext<'_>,
) -> Result<NativePreparationRoute, NativePreparationError> {
    if !eligible(request) || system.input().native_kernel_compiler().is_none() {
    if !eligible(request, system) || system.input().native_kernel_compiler().is_none() {
        return Ok(NativePreparationRoute::Reference);
    }
    match system.prepare_native_successors_with_profile(ctx, meter, |ir| {
        supports_narrow_safety_profile(ir, request, system)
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
) -> bool {
    if ir.layout.objects.len() != 1 || !ir.layout.references.is_empty() {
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
                NativeValueDomain::Boolean | NativeValueDomain::Integer { .. }
            )
    }) {
        return false;
    }
    let Some(key_bits) = variant.fields.iter().try_fold(0usize, |bits, field| {
        bits.checked_add(usize::from(field.bit_width))
    }) else {
        return false;
    };
    // Constant presence and variant bits do not enter this first dense key.
    if key_bits > 20 || variant.fields.iter().any(|field| field.bit_width == 0) {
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
                .chain(&operation.postconditions)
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
        operation.frame.iter().all(|action| {
            let NativeFrameAction::WriteField {
                object: NativeFrameObject::Fixed(0) | NativeFrameObject::Receiver(0),
                field,
                ..
            } = action
            else {
                return false;
            };
            if written_fields.contains(field) {
                return false;
            }
            written_fields.push(*field);
            let Some(layout_field) = variant
                .fields
                .iter()
                .find(|candidate| candidate.index == *field)
            else {
                return false;
            };
            operation
                .postconditions
                .iter()
                .filter(|clause| constant_post_assignment(clause, *field, layout_field))
                .count()
                == 1
        })
    })
}

/// Exclude partial, dynamically bound, or history-dependent expressions.
/// `current_only` is used for the selected safety invariant; transition clauses
/// may read their checked pre/post observations.
fn total_clause(clause: &NativeClause, current_only: bool) -> bool {
    if !clause.parameters.is_empty() || clause.root >= clause.nodes.len() {
        return false;
    }
    clause.nodes.iter().all(|node| {
        if !matches!(
            node.domain,
            NativeValueDomain::Boolean | NativeValueDomain::Integer { .. }
        ) {
            return false;
        }
        match &node.expression {
            NativeExpression::Literal(NativeLiteral::Boolean(_) | NativeLiteral::Integer(_)) => {
                true
            }
            NativeExpression::Literal(_) => false,
            NativeExpression::Field {
                object: None,
                observation,
                ..
            } => {
                if current_only {
                    *observation == NativeObservation::Current
                } else {
                    *observation != NativeObservation::Current
                }
            }
            NativeExpression::Pre(_) => !current_only,
            NativeExpression::IntegerIdentity(_)
            | NativeExpression::Not(_)
            | NativeExpression::And(_, _)
            | NativeExpression::Or(_, _)
            | NativeExpression::Implies(_, _)
            | NativeExpression::Equal(_, _)
            | NativeExpression::NotEqual(_, _)
            | NativeExpression::Less(_, _)
            | NativeExpression::LessEqual(_, _)
            | NativeExpression::Greater(_, _)
            | NativeExpression::GreaterEqual(_, _) => true,
            NativeExpression::Present(_)
            | NativeExpression::Unwrap(_)
            | NativeExpression::Some(_)
            | NativeExpression::Local(_)
            | NativeExpression::Coerce { .. }
            | NativeExpression::IeeeEqual(_, _)
            | NativeExpression::Field { .. } => false,
        }
    })
}

fn constant_post_assignment(
    clause: &NativeClause,
    field: u32,
    layout_field: &NativeFieldLayout,
) -> bool {
    let Some(root) = clause.nodes.get(clause.root) else {
        return false;
    };
    let NativeExpression::Equal(left, right) = root.expression else {
        return false;
    };
    let is_written_field = |index: usize| {
        clause.nodes.get(index).is_some_and(|node| {
            matches!(
                node.expression,
                NativeExpression::Field {
                    object: None,
                    field: candidate,
                    observation: NativeObservation::Post,
                } if candidate == field
            )
        })
    };
    let is_literal = |index: usize| {
        clause.nodes.get(index).is_some_and(|node| {
            node.domain == layout_field.domain
                && matches!(
                    node.expression,
                    NativeExpression::Literal(
                        NativeLiteral::Boolean(_) | NativeLiteral::Integer(_)
                    )
                )
        })
    };
    (is_written_field(left) && is_literal(right)) || (is_written_field(right) && is_literal(left))
}

pub(super) struct PreparationMeter<'a> {
    limits: NativePreparationLimits,
    bounds: &'a Bounds,
    visits: u64,
    bytes: u64,
    failure: Option<NativePreparationError>,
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
