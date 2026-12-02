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

#[cfg(test)]
mod tests {
    use super::{snapshot, IncompleteCoded, SemanticIncomplete};
    use filament_semantic_value::catalog::CatalogCode;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    #[derive(Debug)]
    struct CauseWithFields;

    impl IncompleteCoded for CauseWithFields {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("incomplete_population", "unclosed-subtypes")
        }

        fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
            Some(BTreeMap::from([("type", "Vehicle".to_owned())]))
        }

        fn occurrence_index(&self) -> Option<usize> {
            Some(4)
        }
    }

    /// FR-090-AC-27: snapshot preserves present catalog fields and occurrence identity.
    #[test]
    #[trace("FR-090-AC-27")]
    fn snapshot_preserves_some_catalog_fields() {
        let actual = snapshot(&CauseWithFields);
        assert_eq!(
            actual,
            SemanticIncomplete {
                code: "incomplete_population".to_owned(),
                cause: "unclosed-subtypes".to_owned(),
                fields: Some(BTreeMap::from([("type".to_owned(), "Vehicle".to_owned())])),
                occurrence_index: Some(4),
            }
        );
    }
}
