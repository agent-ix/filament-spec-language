// SPDX-License-Identifier: AGPL-3.0-or-later
//! The FR-286 document of an operation refused by an admission failure,
//! written by the analyze adapter and by the runtime monitor.

use filament_semantic_value::catalog::Category;
use fsl_foundation::diagnostic::exit_category_of;
use fsl_replay::{Operation, OutcomeDiagnostic, OutcomeDocument};
use fsl_semantics::model::observation::AdmissionFailure;

/// The FR-286 document of an `operation` refused by an admission `failure`:
/// the failure's category and one diagnostic with its catalog code and cause.
pub(crate) fn refusal_document(
    operation: Operation,
    failure: &AdmissionFailure,
    message: String,
) -> OutcomeDocument {
    let (catalog, category, details) = match failure {
        AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
            let details = (!record.fields.is_empty()).then(|| {
                record
                    .fields
                    .iter()
                    .map(|(name, value)| ((*name).to_owned(), serde_json::json!(value)))
                    .collect()
            });
            (
                record.catalog,
                exit_category_of(&record.catalog).unwrap_or(Category::Refusal),
                details,
            )
        }
        AdmissionFailure::Fault(fault) => (fault.catalog_code(), fault.category(), None),
    };
    OutcomeDocument::new(operation, None, category).with_diagnostics(vec![OutcomeDiagnostic::new(
        Some(catalog.cause()),
        catalog.code(),
        None,
        message,
    )
    .with_details(details)])
}
