// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of semantic-core faults.

use filament_semantic_value::{catalog::InternalFault, location::ExpressionLocation};

use crate::check::{CheckCause, KeyFault, SemanticCheckRefusal};

/// Builds the shared in-memory fault identity for a stage and invariant.
pub(crate) fn internal(stage: &'static str, invariant: &'static str) -> InternalFault {
    InternalFault::new(stage, invariant)
}

/// Builds a located S3 stage fault.
pub(crate) fn semantic_stage(
    location: &ExpressionLocation,
    invariant: &'static str,
) -> SemanticCheckRefusal {
    semantic_key(location, KeyFault::StageFault(internal("S3", invariant)))
}

/// Builds a located semantic-keying fault.
pub(crate) fn semantic_key(location: &ExpressionLocation, fault: KeyFault) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(CheckCause::InternalFault(Box::new(fault))),
    }
}

/// The state-model checker lost a checked result shape.
pub(crate) fn state_model(location: &ExpressionLocation) -> SemanticCheckRefusal {
    semantic_stage(location, "state-model-check-result-shape")
}

/// Builds a fault in clock-path normalization.
pub(crate) fn clock_path(invariant: &'static str) -> InternalFault {
    internal("clock-path-normalization", invariant)
}

/// Builds a fault in clock-declaration normalization.
pub(crate) fn clock_declaration(invariant: &'static str) -> InternalFault {
    internal("clock-declaration-normalization", invariant)
}
