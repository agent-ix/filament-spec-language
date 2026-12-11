// SPDX-License-Identifier: AGPL-3.0-or-later
//! The category and diagnostic of an operation refused by an admission
//! failure, which the analyze adapter and the runtime monitor write.

use filament_semantic_value::catalog::Category;
use fsl_foundation::diagnostic::exit_category_of;
use fsl_replay::OutcomeDiagnostic;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

/// The category of an operation refused by an admission `failure`, and its one
/// diagnostic with the failure's catalog code and cause.
#[implements("FR-285-AC-1")]
pub fn admission_refusal(
    failure: &AdmissionFailure,
    message: String,
) -> (Category, OutcomeDiagnostic) {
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
    let diagnostic = OutcomeDiagnostic::new(Some(catalog.cause()), catalog.code(), None, message)
        .with_details(details);
    (category, diagnostic)
}
