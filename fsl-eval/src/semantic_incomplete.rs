// SPDX-License-Identifier: AGPL-3.0-or-later
//! Snapshot construction for the shared semantic incomplete result.

use filament_semantic_value::incomplete::IncompleteCoded;
pub use fsl_foundation::semantic_incomplete::SemanticIncomplete;

/// Copies shared cause data once at the FSL evaluator boundary.
pub fn snapshot(cause: &dyn IncompleteCoded) -> SemanticIncomplete {
    SemanticIncomplete {
        code: cause.catalog_code(),
        fields: cause.catalog_fields(),
        occurrence_index: cause.occurrence_index(),
    }
}
