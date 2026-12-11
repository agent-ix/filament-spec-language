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
    use crate::OutcomeReadError;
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
}
