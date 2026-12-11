// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stage failures produced by check-layer clause analysis.

use fsl_foundation::diagnostic::StageFailure;

fn stage_failure<R>(stage: &'static str, invariant: &'static str) -> StageFailure<R> {
    StageFailure::Fault(crate::fault::internal(stage, invariant))
}

/// Builds the temporal-clause check stage fault.
pub(crate) fn temporal_clause<R>(invariant: &'static str) -> StageFailure<R> {
    stage_failure("check.temporal", invariant)
}

/// Builds the hyper-clause check stage fault.
pub(crate) fn hyper_clause<R>(invariant: &'static str) -> StageFailure<R> {
    stage_failure("check.hyper", invariant)
}
