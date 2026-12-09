// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of semantic-core fault identities.

use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::StageFailure;

/// Builds the shared in-memory fault identity for a stage and invariant.
pub(crate) fn internal(stage: &'static str, invariant: &'static str) -> InternalFault {
    InternalFault::new(stage, invariant)
}

/// Builds a stage failure with the stable internal-fault identity.
pub(crate) fn stage_failure<R>(stage: &'static str, invariant: &'static str) -> StageFailure<R> {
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

/// Builds a fault in clock-path normalization.
pub(crate) fn clock_path(invariant: &'static str) -> InternalFault {
    internal("clock-path-normalization", invariant)
}

/// Builds a fault in clock-declaration normalization.
pub(crate) fn clock_declaration(invariant: &'static str) -> InternalFault {
    internal("clock-declaration-normalization", invariant)
}
