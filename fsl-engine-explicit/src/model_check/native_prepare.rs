// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1070 admission and preparation accounting for the native EN-1 route.

use super::ModelCheckRequest;
use filament_exact::{Bounds, Needed};
use filament_semantic_value::fairness::PropertyForm;
use fsl_eval::context::EvalContext;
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
    /// Checked model nodes visited during export and lowering.
    pub compile_work_units: u64,
    /// Executable and immutable generated table bytes retained.
    pub code_bytes: u64,
}

impl Default for NativePreparationLimits {
    fn default() -> Self {
        Self {
            compile_work_units: Setting::ModelCheckNativePrepareWorkUnits
                .default_bound()
                .unwrap_or(16_777_216),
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
fn eligible(request: &ModelCheckRequest<'_>) -> bool {
    request.fingerprint.is_none()
        && request.spill_memory_ceiling_bytes.is_none()
        && request.reductions.is_empty()
        && request.temporal_clock_selections.is_empty()
        && (matches!(request.item, ModelCheckItem::Invariant { .. })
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
        Ok(NativePreparationRoute::Reference) if !eligible(request) => "excluded-request",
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
        return Ok(NativePreparationRoute::Reference);
    }
    match system.prepare_native_successors(ctx, meter) {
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

    fn charge(
        &mut self,
        amount: u64,
        charge: PreparationCharge,
    ) -> Result<(), NativeKernelPreparationStopped> {
        if self.failure.is_some() {
            return Err(NativeKernelPreparationStopped);
        }
        if let Err(stop) = self.bounds.poll() {
            self.failure = Some(NativePreparationError::Model(ExpansionFailure::from_stop(
                stop,
            )));
            return Err(NativeKernelPreparationStopped);
        }
        let (used, bound, cause, unit, setting) = match charge {
            PreparationCharge::Visit => (
                &mut self.visits,
                self.limits.compile_work_units,
                StopCause::SearchLimit,
                StopUnit::Count,
                Setting::ModelCheckNativePrepareWorkUnits,
            ),
            PreparationCharge::Code => (
                &mut self.bytes,
                self.limits.code_bytes,
                StopCause::StorageLimit,
                StopUnit::Bytes,
                Setting::ModelCheckNativePrepareCodeBytes,
            ),
        };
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
        .expect("preparation charges use registered limit settings");
        self.failure = Some(NativePreparationError::Stopped(stop));
        Err(NativeKernelPreparationStopped)
    }
}

enum PreparationCharge {
    Visit,
    Code,
}

impl NativeKernelPreparationMeter for PreparationMeter<'_> {
    #[implements("FR-1070-AC-6", "FR-1070-AC-8")]
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        self.charge(1, PreparationCharge::Visit)
    }

    #[implements("FR-1070-AC-7", "FR-1070-AC-8")]
    fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
        self.charge(bytes, PreparationCharge::Code)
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
