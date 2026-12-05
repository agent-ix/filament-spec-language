// SPDX-License-Identifier: AGPL-3.0-or-later
//! Snapshot construction for the shared semantic incomplete result.

use filament_semantic_value::incomplete::IncompleteCoded;
pub use fsl_foundation::semantic_incomplete::SemanticIncomplete;
use ix_trace_rs::implements;

/// Copies the cause identity and occurrence at the FSL evaluator boundary.
///
/// This boundary has no field-projection funding policy, so it does not ask
/// the cause to materialize catalog fields outside its owner's budget.
#[implements("FR-090-AC-27")]
pub fn snapshot(cause: &dyn IncompleteCoded) -> SemanticIncomplete {
    let code = cause.catalog_code();
    SemanticIncomplete {
        code: code.code().to_owned(),
        cause: code.cause().to_owned(),
        fields: None,
        occurrence_index: cause.occurrence_index(),
    }
}

#[cfg(test)]
mod tests {
    use super::{snapshot, SemanticIncomplete};
    use filament_semantic_value::incomplete::UnavailableObservation;
    use ix_trace_rs::trace;

    /// FR-090-AC-27: snapshot preserves cause identity without unfunded fields.
    #[test]
    #[trace("FR-090-AC-27")]
    fn snapshot_preserves_unavailable_observation_identity() {
        let actual = snapshot(&UnavailableObservation::new(4));
        assert_eq!(
            actual,
            SemanticIncomplete {
                code: "unavailable_observation".to_owned(),
                cause: "missing-required-valuation".to_owned(),
                fields: None,
                occurrence_index: Some(4),
            }
        );
    }
}
