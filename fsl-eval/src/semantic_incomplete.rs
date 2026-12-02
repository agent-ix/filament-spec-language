// SPDX-License-Identifier: AGPL-3.0-or-later
//! Snapshot construction for the shared semantic incomplete result.

use filament_semantic_value::incomplete::IncompleteCoded;
pub use fsl_foundation::semantic_incomplete::SemanticIncomplete;
use ix_trace_rs::implements;

/// Copies shared cause data once at the FSL evaluator boundary.
#[implements("FR-090-AC-27")]
pub fn snapshot(cause: &dyn IncompleteCoded) -> SemanticIncomplete {
    let code = cause.catalog_code();
    SemanticIncomplete {
        code: code.code().to_owned(),
        cause: code.cause().to_owned(),
        fields: cause.catalog_fields().map(|fields| {
            fields
                .into_iter()
                .map(|(name, value)| (name.to_owned(), value))
                .collect()
        }),
        occurrence_index: cause.occurrence_index(),
    }
}
