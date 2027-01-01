// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded preparation for generated code in the shared EN-1 relation.

use filament_exact::{Bounds, Needed};
#[cfg(all(feature = "test-support", feature = "engine-probe"))]
use fsl_eval::simulation::model::{compiled_rows::RowCoverage, BorrowedRelation};
use fsl_eval::simulation::{
    ExpansionFailure, NativeKernelCompileError, NativeKernelPreparationMeter,
    NativeKernelPreparationStopped,
};
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
use fsl_foundation::Setting;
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

/// Failure of native preparation after an eligible route has been selected.
#[derive(Debug)]
pub enum NativePreparationError {
    /// The original caller bound or interruption stopped preparation.
    Stopped(StopRecord),
    /// The original model preparation failed or stopped while exporting.
    Model(ExpansionFailure),
    /// The compiled provider could not prepare this model.
    Compiler(NativeKernelCompileError),
}

/// Install specializations on an already admitted borrowed relation. A
/// capability miss keeps the interpreted relation. Preserve the caller's
/// cancellation or generated-code limit if preparation stops.
#[cfg(all(feature = "test-support", feature = "engine-probe"))]
#[implements("FR-1070-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
pub(super) fn prepare_borrowed_relation(
    relation: &mut BorrowedRelation<'_, '_>,
    meter: &mut PreparationMeter<'_>,
) -> Result<Option<RowCoverage>, NativePreparationError> {
    relation.compile(meter).map_err(|error| match error {
        NativeKernelCompileError::PreparationStopped => meter.take_failure(),
        error => NativePreparationError::Compiler(error),
    })
}

pub(super) struct PreparationMeter<'a> {
    limits: NativePreparationLimits,
    bounds: &'a Bounds,
    bytes: u64,
    failure: Option<NativePreparationError>,
}

impl<'a> PreparationMeter<'a> {
    pub(super) fn new(limits: NativePreparationLimits, bounds: &'a Bounds) -> Self {
        Self {
            limits,
            bounds,
            bytes: 0,
            failure: None,
        }
    }

    pub(super) fn take_failure(&mut self) -> NativePreparationError {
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
        Ok(())
    }

    #[implements("FR-1070-AC-7", "FR-1070-AC-8")]
    fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
        self.check_reuse()?;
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
