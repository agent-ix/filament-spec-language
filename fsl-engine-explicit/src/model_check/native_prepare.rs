// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain per-artifact size bound for native preparation.

use filament_exact::Needed;
#[cfg(all(feature = "test-support", feature = "engine-probe"))]
use fsl_eval::simulation::model::{compiled_rows::RowCoverage, BorrowedRelation};
use fsl_eval::simulation::{ExpansionFailure, NativeKernelCompileError};
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
use fsl_foundation::Setting;
use ix_trace_rs::implements;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativePreparationLimits {
    /// Maximum bytes in any one generated artifact.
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

#[derive(Debug)]
pub enum NativePreparationError {
    Stopped(StopRecord),
    Model(ExpansionFailure),
    Compiler(NativeKernelCompileError),
}

#[cfg(all(feature = "test-support", feature = "engine-probe"))]
#[implements("FR-1070-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
pub(super) fn prepare_borrowed_relation(
    relation: &mut BorrowedRelation<'_, '_>,
    limits: NativePreparationLimits,
) -> Result<Option<RowCoverage>, NativePreparationError> {
    relation
        .compile(limits.code_bytes)
        .map_err(|error| match error {
            NativeKernelCompileError::PreparationStopped => stopped(limits.code_bytes),
            error => NativePreparationError::Compiler(error),
        })
}

pub(super) fn stopped(bound: u64) -> NativePreparationError {
    let needed = bound
        .checked_add(1)
        .map_or(Needed::Unrepresentable, Needed::AtLeast);
    NativePreparationError::Stopped(
        StopRecord::limit(
            StopCause::StorageLimit,
            Setting::ModelCheckNativePrepareCodeBytes.name(),
            bound,
            StopNeeded {
                amount: needed,
                unit: StopUnit::Bytes,
            },
        )
        .expect("generated code has a registered size setting"),
    )
}
