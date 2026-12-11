// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-272's `not_digitisable` payload member, the one type the
//! digital-clock route's writer (FSL FR-243) and the strict result-entry
//! reader ([`crate::planner::read_result_entry`]) share. It travels in the
//! `detail` of an `invalid_runtime_input`/`invalid-value` diagnostic and on
//! no other.

use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::state_graph::StateGraphFormView;
use fsl_foundation::diagnostic::CatalogCode;
use fsl_foundation::Span;
use fsl_semantics::source::TimedSite;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

/// The first strict constraint excluded by the digital closed-subject theorem,
/// in the core's guard, family and invariant order. Timing admission handles a
/// subject without a timed model separately.
#[implements("FR-1051-AC-21", "FR-1051-AC-22")]
pub fn digital_closed_constraint(
    timed: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
) -> Option<TimedSite> {
    use filament_checked::model::task::ClockOp;
    let model = timed.timed_model()?;
    let facts = timed.system().input().source_package().and_then(|package| {
        let graph = package.checker_record();
        graph
            .checked()
            .timed_models()
            .iter()
            .zip(graph.timed_model_facts())
            .find(|(candidate, _)| {
                candidate.model() == model.model() && candidate.model_node() == model.model_node()
            })
            .map(|(_, facts)| facts)
    });
    let site = |site: Option<&TimedSite>| {
        site.cloned()
            .unwrap_or_else(|| TimedSite::PackageOrigin(model.model_node().clone()))
    };
    let strict = |constraint: &filament_checked::model::timed::CheckedClockConstraint| {
        matches!(constraint.op(), ClockOp::Less | ClockOp::Greater)
    };
    let mut parts: std::collections::VecDeque<(
        &filament_checked::model::timed::CheckedClockGuardPart,
        Option<&fsl_semantics::source::PartFacts>,
    )> = model
        .guards()
        .iter()
        .enumerate()
        .flat_map(|(guard, checked)| {
            let guard_facts = facts.and_then(|facts| facts.guards().get(guard));
            checked
                .parts()
                .iter()
                .enumerate()
                .map(move |(part, checked)| {
                    (
                        checked,
                        guard_facts.and_then(|guard| guard.parts().get(part)),
                    )
                })
        })
        .collect();
    while let Some((part, part_facts)) = parts.pop_front() {
        if let Some(position) = part.clocks().iter().position(strict) {
            return Some(site(
                part_facts.and_then(|facts| facts.clocks().get(position)),
            ));
        }
        for (index, family) in part.families().iter().enumerate() {
            let family_facts = part_facts.and_then(|facts| facts.families().get(index));
            parts.extend(
                family.parts().iter().enumerate().map(|(part, checked)| {
                    (checked, family_facts.and_then(|facts| facts.get(part)))
                }),
            );
        }
    }
    model
        .invariants()
        .iter()
        .enumerate()
        .find_map(|(invariant, checked)| {
            let position = checked.bounds().iter().position(strict)?;
            Some(site(
                facts
                    .and_then(|facts| facts.invariants().get(invariant))
                    .and_then(|facts| facts.bounds().get(position)),
            ))
        })
}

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

    /// The state-graph half of FSL FR-243's rule, read by the digital-clock
    /// route and by its replay: `always possible` and `unique path` quantify
    /// over every reachable timed state, which an integer-clock reading does
    /// not visit. `possible` is preserved.
    #[must_use]
    #[implements("FR-243-AC-6")]
    pub fn of_state_graph(claim: &CheckedStateGraphClaim, span: Span) -> Option<Self> {
        let rule = match claim.form().view() {
            StateGraphFormView::Possible { .. } => return None,
            StateGraphFormView::AlwaysPossible { .. } => NotDigitisableRule::AlwaysPossible,
            StateGraphFormView::UniquePath { .. } => NotDigitisableRule::UniquePath,
        };
        Some(Self { rule, span })
    }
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
