// SPDX-License-Identifier: AGPL-3.0-or-later
//! The crate's one fault module: fault identities and stage failures produced
//! by check-layer analysis.

use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::StageFailure;

/// Builds the fault identity for a check stage and invariant.
pub(crate) fn internal(stage: &'static str, invariant: &'static str) -> InternalFault {
    InternalFault::new(stage, invariant)
}

fn stage_failure<R>(stage: &'static str, invariant: &'static str) -> StageFailure<R> {
    StageFailure::Fault(internal(stage, invariant))
}

/// Builds the temporal-clause check stage fault.
pub(crate) fn temporal_clause<R>(invariant: &'static str) -> StageFailure<R> {
    stage_failure("check.temporal", invariant)
}

/// Builds the hyper-clause check stage fault.
pub(crate) fn hyper_clause<R>(invariant: &'static str) -> StageFailure<R> {
    stage_failure("check.hyper", invariant)
}
