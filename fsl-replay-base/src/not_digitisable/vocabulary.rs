// SPDX-License-Identifier: AGPL-3.0-or-later
//! The stored shape of FSpec FR-272's `not_digitisable` member and its strict
//! reading (ADR-039 rank 0). The rules that produce it stay in the parent
//! module.

use fsl_foundation::diagnostic::CatalogCode;
use fsl_foundation::Span;
use serde::{Deserialize, Serialize};

/// Why digitisation does not preserve an item's verdict: FSL FR-243's closed
/// set of `rule` spellings.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum NotDigitisableRule {
    /// (b): an atom reads a clock.
    ClockAtom,
    /// (c): a second `eventually`, `until`, `once` or `since` carries an
    /// interval other than `[0, *]`.
    SecondBoundedOperator,
    /// (d): such an interval has a nonzero lower bound and an upper bound.
    TwoSidedInterval,
    /// (e): such an operator is nested where its position is not fixed.
    NestedBoundedOperator,
    /// (f): a fairness constraint over a subject with a clock constraint.
    FairnessOverClockConstraint,
    /// An `always possible` state-graph item.
    AlwaysPossible,
    /// A `unique path` state-graph item.
    UniquePath,
}

/// The `not_digitisable` member `{rule, span: {start, end}}`.
///
/// Reading refuses a span whose `start` exceeds its `end`: such a range names
/// no part (FSpec FR-272), so no read value carries one.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields, try_from = "WrittenNotDigitisable")]
pub struct NotDigitisable {
    /// The rule the declined part breaks.
    pub rule: NotDigitisableRule,
    /// The byte range, in the claim's source unit, of the declined part.
    pub span: Span,
}

/// The member as written, before its span is checked.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WrittenNotDigitisable {
    rule: NotDigitisableRule,
    span: Span,
}

/// A written span whose `start` exceeds its `end`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("span start {start} is after its end {end}")]
pub struct SpanStartAfterEnd {
    /// The written `start`.
    pub start: usize,
    /// The written `end`.
    pub end: usize,
}

impl TryFrom<WrittenNotDigitisable> for NotDigitisable {
    type Error = SpanStartAfterEnd;

    fn try_from(written: WrittenNotDigitisable) -> Result<Self, SpanStartAfterEnd> {
        if written.span.start > written.span.end {
            return Err(SpanStartAfterEnd {
                start: written.span.start,
                end: written.span.end,
            });
        }
        Ok(Self {
            rule: written.rule,
            span: written.span,
        })
    }
}

impl NotDigitisable {
    /// The member's FSpec FR-272 payload name.
    pub const MEMBER: &'static str = "not_digitisable";
    /// The one code and cause whose detail carries the member.
    pub const CATALOG: CatalogCode = CatalogCode::new("invalid_runtime_input", "invalid-value");
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::NotDigitisable;

    #[trace("TC-2290", "FR-243-AC-5")]
    #[test]
    fn a_span_ending_before_it_starts_is_not_read() {
        let read = |start: u32, end: u32| {
            serde_json::from_value::<NotDigitisable>(
                json!({"rule": "two-sided-interval", "span": {"start": start, "end": end}}),
            )
        };
        assert!(read(3, 3).is_ok());
        assert!(read(3, 9).is_ok());
        assert!(read(9, 3).is_err());
    }

    #[trace("TC-2290", "FR-243-AC-5")]
    #[test]
    fn the_refused_span_is_the_typed_start_after_end_error() {
        let refused = NotDigitisable::try_from(super::WrittenNotDigitisable {
            rule: super::NotDigitisableRule::UniquePath,
            span: fsl_foundation::Span { start: 9, end: 3 },
        });
        assert_eq!(refused, Err(super::SpanStartAfterEnd { start: 9, end: 3 }));
    }
}
