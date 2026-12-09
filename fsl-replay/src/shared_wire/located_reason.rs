// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one read-error shape for a reader that can say only where and why.

/// A document refused at one location, with the reason.
///
/// `at` is the location in the reading format's own spelling: a dotted
/// member name for the ledger and request readers, an RFC 6901 pointer for
/// the relationship and schema readers. The type does not translate between
/// the two.
///
/// A reader whose failure has a cause no other reader has keeps its own
/// error enum and carries this type in the variants that are only a location
/// and a reason.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{at}: {reason}")]
pub struct LocatedReason {
    /// The location, in the reader's own spelling.
    pub at: String,
    /// Why the document is refused there.
    pub reason: String,
}

impl LocatedReason {
    /// A refusal at `at` for `reason`.
    #[must_use]
    pub fn new(at: impl Into<String>, reason: impl Into<String>) -> Self {
        Self {
            at: at.into(),
            reason: reason.into(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::LocatedReason;
    use crate::spine::{NativeRunReadError, NativeRunResultError, PackageSelectionNotRead};
    use crate::statistical::StatisticalVerdictReadError;
    use crate::OutcomeReadError;
    use crate::ReplayRefusal;
    use ix_trace_rs::trace;

    /// The ledger and request readers rendered `{member}: {reason}`.
    #[test]
    #[trace("TC-3306", "FR-1067-AC-6")]
    fn renders_the_location_then_the_reason() {
        assert_eq!(
            LocatedReason::new("entries.binding.clause", "a clause is required").to_string(),
            "entries.binding.clause: a clause is required"
        );
    }

    #[test]
    #[trace("TC-3306", "FR-1067-AC-6")]
    fn a_ledger_that_has_no_document_form_keeps_its_prefix() {
        let error = NativeRunResultError::Ledger(LocatedReason::new(
            "entries.binding.clause",
            "has no text spelling",
        ));
        assert_eq!(
            error.to_string(),
            "cannot write the progress ledger: entries.binding.clause: has no text spelling"
        );
    }

    #[test]
    #[trace("TC-3306", "FR-1067-AC-6")]
    fn an_outcome_schema_violation_renders_pointer_then_message() {
        let error = OutcomeReadError::Schema(LocatedReason::new(
            "/items/0/accounting",
            "accounting names an unknown dependency graph",
        ));
        assert_eq!(
            error.to_string(),
            "outcome schema violation at /items/0/accounting: accounting names an unknown dependency graph"
        );
    }

    #[test]
    #[trace("TC-3306", "FR-1067-AC-6")]
    fn a_statistical_schema_violation_renders_pointer_then_message_and_names_its_wire_path() {
        let error =
            StatisticalVerdictReadError::Schema(LocatedReason::new("/decision", "no spelling"));
        assert_eq!(
            error.to_string(),
            "FR-410 schema violation at /decision: no spelling"
        );
        assert_eq!(error.wire_path(), "/decision");
    }

    #[test]
    #[trace("TC-3306", "FR-1067-AC-6")]
    fn a_native_run_result_member_fault_keeps_its_invalid_member_text() {
        let error = NativeRunReadError::invalid(
            "disposition.outcome.cause",
            "kernel refusal cause disagrees with catalog code",
        );
        assert_eq!(
            error.to_string(),
            "invalid member disposition.outcome.cause: kernel refusal cause disagrees with catalog code"
        );
    }

    #[test]
    #[trace("TC-3306", "FR-1067-AC-6")]
    fn an_observed_temporal_input_keeps_its_invalid_value_text() {
        let error = ReplayRefusal::ObservedTemporalInput(LocatedReason::new(
            "/replay/observed_counterexample/prefix",
            "an observed counterexample must contain at least one document",
        ));
        assert_eq!(
            error.to_string(),
            "invalid_runtime_input/invalid-value at /replay/observed_counterexample/prefix: an observed counterexample must contain at least one document"
        );
    }

    #[test]
    #[trace("TC-3306", "FR-1067-AC-6")]
    fn a_package_selection_refusal_keeps_its_member_and_reason() {
        let PackageSelectionNotRead::Selection(located) = PackageSelectionNotRead::selection(
            "clause.selection.trace",
            "a model trace is required",
        ) else {
            panic!("a selection refusal");
        };
        assert_eq!(located.at, "clause.selection.trace");
        assert_eq!(located.reason, "a model trace is required");
    }
}
