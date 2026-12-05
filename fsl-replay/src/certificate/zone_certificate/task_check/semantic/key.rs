// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker reconstruction of the scheduler key, without the producer writer.

use ix_trace_rs::implements;

use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{AllowancePhase, CriticalityMode};
use fsl_eval::simulation::StateKey;

use super::super::super::super::task_product::{
    TaskArrivalPhase, TaskJobPhase, TaskProductKeyRefusal, TaskSchedulerControl,
};
use super::funding::{self, Checked, Funding};

/// Validate finite identities independently and write the native key grammar.
#[implements("FR-249-AC-3")]
pub(super) fn encode(
    source: &StateKey,
    control: &TaskSchedulerControl,
    funding: &dyn Funding,
) -> Checked<StateKey> {
    funding::spend(funding, 1)?;
    let mut jobs = funding::refs(funding, &control.jobs)?;
    funding::sort(funding, &mut jobs, |a, b| {
        (a.task, a.rank).cmp(&(b.task, b.rank))
    })?;
    let mut ranks = funding::filled(funding, control.arrivals.len(), 0_u64)?;
    let mut slots = Vec::new();
    let mut ready = Vec::new();
    let mut live = Vec::new();
    let mut running = false;
    for job in &jobs {
        funding::spend(funding, 1)?;
        let Some(expected) = ranks.get_mut(job.task) else {
            return Err(TaskProductKeyRefusal::UnknownTask { task: job.task }.into());
        };
        if job.rank != *expected {
            return Err(TaskProductKeyRefusal::RankNotDense { task: job.task }.into());
        }
        *expected = expected
            .checked_add(1)
            .ok_or(TaskProductKeyRefusal::RankNotDense { task: job.task })?;
        funding::spend(funding, slots.len())?;
        if slots.contains(&(job.task, job.slot)) {
            return Err(TaskProductKeyRefusal::SlotShared {
                task: job.task,
                slot: job.slot,
            }
            .into());
        }
        funding::push(funding, &mut slots, (job.task, job.slot))?;
        funding::push(funding, &mut live, (job.task, job.rank))?;
        match job.phase {
            TaskJobPhase::Ready => funding::push(funding, &mut ready, (job.task, job.rank))?,
            TaskJobPhase::Running if running => {
                return Err(TaskProductKeyRefusal::MultipleRunning.into())
            }
            TaskJobPhase::Running => running = true,
            TaskJobPhase::Pending => {}
        }
    }
    let mut queued = Vec::new();
    for entry in &control.queue {
        funding::spend(funding, queued.len().saturating_add(1))?;
        if queued.contains(entry) {
            return Err(TaskProductKeyRefusal::QueueMismatch.into());
        }
        funding::push(funding, &mut queued, *entry)?;
    }
    funding::sort(funding, &mut queued, Ord::cmp)?;
    funding::spend(funding, queued.len().saturating_add(ready.len()))?;
    if queued != ready {
        return Err(TaskProductKeyRefusal::QueueMismatch.into());
    }
    let mut changes = funding::refs(funding, &control.pending_budget_changes)?;
    funding::sort(funding, &mut changes, |a, b| {
        (a.task, a.rank).cmp(&(b.task, b.rank))
    })?;
    let mut previous = None;
    for change in &changes {
        funding::spend(funding, 1)?;
        if previous == Some((change.task, change.rank)) {
            return Err(TaskProductKeyRefusal::DuplicateChange.into());
        }
        previous = Some((change.task, change.rank));
    }
    for change in &changes {
        funding::spend(funding, live.len().saturating_add(1))?;
        if !live.contains(&(change.task, change.rank)) {
            return Err(TaskProductKeyRefusal::DanglingChange.into());
        }
    }
    funding::spend(funding, source.as_bytes().len().saturating_mul(2))?;
    let mut text = source.hex();
    funding::text(funding, &mut text, "|")?;
    for (task, phase) in control.arrivals.iter().enumerate() {
        funding::spend(funding, 1)?;
        number(funding, &mut text, task)?;
        funding::text(
            funding,
            &mut text,
            match phase {
                TaskArrivalPhase::NotArrived => ":-;",
                TaskArrivalPhase::Arrived => ":=;",
            },
        )?;
    }
    for job in jobs {
        funding::spend(funding, 1)?;
        funding::text(funding, &mut text, "|")?;
        number(funding, &mut text, job.task)?;
        funding::text(funding, &mut text, ":")?;
        number(funding, &mut text, job.rank)?;
        funding::text(funding, &mut text, ":")?;
        number(funding, &mut text, job.slot)?;
        funding::text(
            funding,
            &mut text,
            match job.allowance {
                AllowancePhase::Lo => ":l:",
                AllowancePhase::Hi => ":h:",
            },
        )?;
        funding::text(
            funding,
            &mut text,
            match job.phase {
                TaskJobPhase::Pending => "p:-:",
                TaskJobPhase::Ready => "r:-:",
                TaskJobPhase::Running => "r:x:",
            },
        )?;
        funding::text(funding, &mut text, if job.started { "s:" } else { "-:" })?;
        identity(&mut text, &job.release, funding)?;
    }
    funding::text(funding, &mut text, "|q")?;
    for (task, rank) in &control.queue {
        funding::spend(funding, 1)?;
        funding::text(funding, &mut text, ":")?;
        number(funding, &mut text, *task)?;
        funding::text(funding, &mut text, ".")?;
        number(funding, &mut text, *rank)?;
    }
    funding::text(
        funding,
        &mut text,
        match control.mode {
            CriticalityMode::Lo => "l",
            CriticalityMode::Hi => "h",
        },
    )?;
    for change in changes {
        funding::spend(funding, 1)?;
        funding::text(funding, &mut text, ":")?;
        number(funding, &mut text, change.task)?;
        funding::text(funding, &mut text, "@")?;
        number(funding, &mut text, change.rank)?;
        funding::text(funding, &mut text, ":")?;
        identity(&mut text, &change.source_transition, funding)?;
    }
    funding::text(funding, &mut text, if control.missed { "!" } else { "." })?;
    Ok(StateKey::from_canonical_bytes(text.into_bytes()))
}

fn number(
    funding: &dyn Funding,
    target: &mut String,
    value: impl std::fmt::Display,
) -> Checked<()> {
    funding::spend(funding, 20)?;
    funding::text(funding, target, &value.to_string())
}

fn identity(text: &mut String, value: &ModelTransition, funding: &dyn Funding) -> Checked<()> {
    funding::identity_work(funding, value)?;
    let wire = fsl_eval::simulation::model::canonical_json(value)
        .ok_or(TaskProductKeyRefusal::Transition)?;
    let spelling = serde_json::to_string(&wire).map_err(|_| TaskProductKeyRefusal::Transition)?;
    funding::text(funding, text, &spelling)
}
