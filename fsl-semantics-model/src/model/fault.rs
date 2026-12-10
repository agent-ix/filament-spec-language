// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fault identities produced by model-layer normalization.

use filament_semantic_value::catalog::InternalFault;

/// Builds a fault in clock-path normalization.
pub(crate) fn clock_path(invariant: &'static str) -> InternalFault {
    fsl_semantics_value::fault::internal("clock-path-normalization", invariant)
}

/// Builds a fault in clock-declaration normalization.
pub(crate) fn clock_declaration(invariant: &'static str) -> InternalFault {
    fsl_semantics_value::fault::internal("clock-declaration-normalization", invariant)
}
