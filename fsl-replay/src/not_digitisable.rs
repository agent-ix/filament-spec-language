// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-272's `not_digitisable` payload member, the one type the
//! digital-clock route's writer (FSL FR-243) and the strict result-entry
//! reader ([`crate::planner::read_result_entry`]) share. It travels in the
//! `detail` of an `invalid_runtime_input`/`invalid-value` diagnostic and on
//! no other.

use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::state_graph::StateGraphFormView;
use fsl_foundation::Span;
use fsl_semantics::source::TimedSite;
use ix_trace_rs::implements;

mod vocabulary;
pub use vocabulary::{NotDigitisable, NotDigitisableRule, SpanStartAfterEnd};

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

impl NotDigitisable {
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
