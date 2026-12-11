// SPDX-License-Identifier: AGPL-3.0-or-later
//! Edge-owned writer for the `filament-outcome/1` output document.

use ix_trace_rs::implements;
use serde::ser::SerializeStruct;
use serde::{Serialize, Serializer};

/// Encode an outcome document as canonical `filament-outcome/1` bytes.
#[implements(
    "FR-286-AC-44",
    "FR-355-AC-1",
    "FR-355-AC-2",
    "FR-355-AC-3",
    "FR-355-AC-4",
    "FR-355-AC-5"
)]
pub fn outcome_document_bytes(
    document: &fsl_replay::OutcomeDocument,
) -> Result<Vec<u8>, fsl_foundation::canonical_json::CanonicalJsonError> {
    fsl_foundation::canonical_json::encode(&OutcomeDocumentWriter(document))
}

/// Project an outcome document to the edge's JSON value representation.
pub(crate) fn outcome_document_value(
    document: &fsl_replay::OutcomeDocument,
) -> Result<serde_json::Value, serde_json::Error> {
    serde_json::to_value(OutcomeDocumentWriter(document))
}

struct OutcomeDocumentWriter<'a>(&'a fsl_replay::OutcomeDocument);

impl Serialize for OutcomeDocumentWriter<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let document = self.0;
        let generated_items = document.generate_items_data();
        let requirements = document.requirement_items();
        let empty_lifecycle_members = document.empty_lifecycle_members();
        let fields = if generated_items.is_some() || empty_lifecycle_members {
            10
        } else if requirements.is_some() {
            9
        } else {
            8
        };
        let mut output = serializer.serialize_struct("OutcomeDocument", fields)?;
        output.serialize_field("format", fsl_replay::OUTCOME_FORMAT)?;
        output.serialize_field("operation", &document.operation())?;
        output.serialize_field("last_stage", &document.last_stage())?;
        output.serialize_field("category", document.category().as_str())?;

        if let Some(items) = generated_items {
            output.serialize_field("items", items)?;
        } else if let Some((entries, _)) = requirements {
            output.serialize_field("items", entries)?;
        } else {
            #[cfg(feature = "filament-extraction")]
            if let Some(items) = document.filament_fence_items_data() {
                output.serialize_field("items", items)?;
            } else if let Some(items) = document.native_fence_items_data() {
                output.serialize_field("items", items)?;
            } else {
                output.serialize_field("items", document.items())?;
            }
            #[cfg(not(feature = "filament-extraction"))]
            output.serialize_field("items", document.items())?;
        }

        output.serialize_field("diagnostics", document.diagnostics())?;
        output.serialize_field("artifacts", &[(); 0])?;
        output.serialize_field("result", &document.result_data())?;
        if generated_items.is_some() {
            let (Some(registry), Some(aggregate)) = (
                document.generate_registry_data(),
                document.generate_aggregate_data(),
            ) else {
                return Err(serde::ser::Error::custom(
                    "generated outcome data is incomplete",
                ));
            };
            output.serialize_field("registry", registry)?;
            output.serialize_field("aggregate", aggregate)?;
        } else if let Some((_, registry)) = requirements {
            output.serialize_field("registry", registry)?;
        } else if empty_lifecycle_members {
            output.serialize_field("registry", &[(); 0])?;
            output.serialize_field(
                "aggregate",
                &serde_json::json!({"status": "incomplete", "gaps": []}),
            )?;
        }
        output.end()
    }
}

#[cfg(test)]
mod tests {
    use filament_semantic_value::catalog::Category;
    use fsl_replay::{Operation, OutcomeDocument, OutcomeStage};
    use ix_trace_rs::trace;

    use super::outcome_document_bytes;

    /// FR-286-AC-44: the edge writer preserves the canonical outcome bytes.
    #[trace("FR-286-AC-44")]
    #[test]
    fn outcome_document_byte_format_is_unchanged() {
        let document =
            OutcomeDocument::new(Operation::Check, Some(OutcomeStage::S4), Category::Success);
        let bytes = outcome_document_bytes(&document).expect("outcome document encodes");

        assert_eq!(
            bytes,
            br#"{"artifacts":[],"category":"success","diagnostics":[],"format":"filament-outcome/1","items":[],"last_stage":"S4","operation":"check","result":null}"#
        );
        assert_eq!(
            bytes,
            outcome_document_bytes(&document).expect("same document encodes identically")
        );
    }
}
