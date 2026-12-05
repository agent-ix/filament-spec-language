// SPDX-License-Identifier: AGPL-3.0-or-later
//! Snapshot construction for the shared semantic incomplete result.

use filament_semantic_value::incomplete::IncompleteCoded;
pub use fsl_foundation::semantic_incomplete::SemanticIncomplete;
use ix_trace_rs::implements;

/// Copies shared cause data once at the FSL evaluator boundary.
#[implements("FR-090-AC-27")]
pub fn snapshot(cause: Box<dyn IncompleteCoded>) -> SemanticIncomplete {
    let code = cause.catalog_code();
    let occurrence_index = cause.occurrence_index();
    SemanticIncomplete {
        code: code.code().to_owned(),
        cause: code.cause().to_owned(),
        fields: fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected,
        occurrence_index,
        value_path: None,
        source: Some(cause),
    }
}

#[cfg(test)]
mod tests {
    use super::{snapshot, IncompleteCoded, SemanticIncomplete};
    use filament_semantic_value::catalog::CatalogCode;
    use ix_trace_rs::trace;

    #[derive(Debug)]
    struct CauseWithoutProjection;

    impl IncompleteCoded for CauseWithoutProjection {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("incomplete_population", "unclosed-subtypes")
        }

        fn occurrence_index(&self) -> Option<usize> {
            Some(4)
        }
    }

    /// FR-090-AC-27: snapshot preserves present catalog fields and occurrence identity.
    #[test]
    #[trace("FR-090-AC-27")]
    fn snapshot_preserves_native_path_and_keeps_unprojected_fields_absent() {
        let actual = snapshot(Box::new(CauseWithoutProjection));
        assert_eq!(actual.code, "incomplete_population");
        assert_eq!(actual.cause, "unclosed-subtypes");
        assert!(matches!(
            actual.fields,
            fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected
        ));
        assert_eq!(actual.occurrence_index, Some(4));
        assert!(actual.source_value_path().is_none());
        assert!(actual.source.is_some());
    }
}
