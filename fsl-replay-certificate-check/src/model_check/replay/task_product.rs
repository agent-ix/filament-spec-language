// SPDX-License-Identifier: AGPL-3.0-or-later
//! Claim settlement for a task-product counterexample.

use std::num::NonZeroU64;

use filament_semantic_value::catalog::Category;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::SearchPolicy;
use ix_trace_rs::implements;

use super::{disagreement, ModelTraceObservation, ModelTraceSettlement, ModelTraceValue};
use crate::certificate::task_product::{
    replay_task_product_trace_under, TaskProductTraceReplayRefusal,
};
use crate::{CheckedSubject, TaskProductTransition, TaskTransitionAction, TemporalCounterexample};

/// Replay a schedulability refutation from its checked claim and subject.
/// An honest finite sequence alone supplies no refutation. A refutation
/// requires exactly one missed deadline before the loop and a valid
/// positive-time continuation, checked against the freshly rebuilt product.
///
/// # Errors
/// Retains the sequence replay's native claim, admission, step-member,
/// clock, state-key and loop refusals.
#[implements("FR-1051-AC-16", "FR-249-AC-9", "FR-249-AC-11")]
#[implements("FR-237-AC-16")]
pub fn replay_task_product_counterexample(
    subject: &CheckedSubject<'_>,
    claim: &OccurrenceKey,
    max_clocks: NonZeroU64,
    payload: &TemporalCounterexample<TaskProductTransition>,
    resources: &mut crate::certificate::zone_certificate::TaskReplayResources<'_>,
) -> Result<ModelTraceSettlement, TaskProductTraceReplayRefusal> {
    replay_task_product_counterexample_under(
        subject,
        claim,
        max_clocks,
        payload,
        resources,
        SearchPolicy::V1,
    )
}

/// Replay a task refutation under the selected scheduler tie order.
///
/// # Errors
/// As [`replay_task_product_counterexample`].
pub fn replay_task_product_counterexample_under(
    subject: &CheckedSubject<'_>,
    claim: &OccurrenceKey,
    max_clocks: NonZeroU64,
    payload: &TemporalCounterexample<TaskProductTransition>,
    resources: &mut crate::certificate::zone_certificate::TaskReplayResources<'_>,
    policy: SearchPolicy,
) -> Result<ModelTraceSettlement, TaskProductTraceReplayRefusal> {
    replay_task_product_trace_under(subject, claim, max_clocks, payload, resources, policy)?;
    let Some(miss) = decisive_miss(payload) else {
        return Ok(ModelTraceSettlement::new(ModelTraceObservation::Inconclusive(disagreement(
            Category::Success,
        ))));
    };
    Ok(ModelTraceSettlement::new(ModelTraceObservation::Reproduced {
        value: ModelTraceValue::Truth(false),
        trace_position: u64::try_from(miss).ok(),
    }))
}

#[implements("FR-249-AC-9", "FR-249-AC-11")]
fn decisive_miss(payload: &TemporalCounterexample<TaskProductTransition>) -> Option<usize> {
    let entry = payload.lasso.as_ref()?.entry;
    let mut misses = payload
        .prefix
        .iter()
        .enumerate()
        .filter_map(|(index, step)| {
            matches!(
                &step.transition,
                TaskProductTransition::Task(identity)
                    if identity.action == TaskTransitionAction::DeadlineMiss
            )
            .then_some(index)
        });
    let first = misses.next()?;
    (first < entry && misses.next().is_none()).then_some(first)
}
