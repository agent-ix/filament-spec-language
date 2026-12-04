// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funded lossless readmission of the public task trace data.

use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    TaskProductTrace, TaskProductTraceStep, TaskProductTransition, TaskTransitionIdentity,
};
use fsl_eval::simulation::StateKey;

use crate::certificate::resources::{CheckerResourceRefusal, Scope};
use crate::{TaskProductTraceReplayRefusal, TemporalCounterexample};

fn text(scope: &Scope<'_, '_>, value: &str) -> Result<String, CheckerResourceRefusal> {
    let mut owned = String::new();
    scope.append(&mut owned, value)?;
    Ok(owned)
}

fn transition(
    scope: &Scope<'_, '_>,
    value: &ModelTransition,
) -> Result<ModelTransition, CheckerResourceRefusal> {
    scope.work(1)?;
    let operation = text(scope, value.operation())?;
    let receiver = value
        .receiver()
        .map(|value| text(scope, value))
        .transpose()?;
    let bytes = value
        .arguments()
        .len()
        .checked_mul(size_of::<String>())
        .ok_or(CheckerResourceRefusal::SizeOverflow)?;
    scope.retain(bytes)?;
    let mut arguments = Vec::new();
    arguments
        .try_reserve_exact(value.arguments().len())
        .map_err(|_| CheckerResourceRefusal::Allocation)?;
    for argument in value.arguments() {
        arguments.push(text(scope, argument)?);
    }
    Ok(ModelTransition::new(operation, receiver, arguments))
}

fn task_identity(
    scope: &Scope<'_, '_>,
    value: &crate::TaskTransitionIdentity,
) -> Result<TaskTransitionIdentity, CheckerResourceRefusal> {
    scope.work(1)?;
    Ok(TaskTransitionIdentity {
        action: value.action.into(),
        task_set: text(scope, &value.task_set)?,
        task: text(scope, &value.task)?,
        job: value.job,
        slot: value.slot,
        generation: value.generation,
        release: transition(scope, &value.release)?,
        source_transition: value
            .source_transition
            .as_ref()
            .map(|value| transition(scope, value))
            .transpose()?,
        demand: scope.copy_rational(&value.demand)?,
        jitter: scope.copy_rational(&value.jitter)?,
        deadline: scope.copy_rational(&value.deadline)?,
        priority: value.priority,
        budget_delta: value
            .budget_delta
            .as_ref()
            .map(|value| scope.copy_rational(value))
            .transpose()?,
    })
}

fn step(
    scope: &Scope<'_, '_>,
    value: &crate::TaskProductTransition,
) -> Result<TaskProductTransition, CheckerResourceRefusal> {
    scope.work(1)?;
    match value {
        crate::TaskProductTransition::Source(value) => {
            transition(scope, value).map(TaskProductTransition::Source)
        }
        crate::TaskProductTransition::Task(value) => {
            scope.retain(size_of::<TaskTransitionIdentity>())?;
            Ok(TaskProductTransition::Task(Box::new(task_identity(
                scope, value,
            )?)))
        }
        crate::TaskProductTransition::TerminalStutter => Ok(TaskProductTransition::TerminalStutter),
    }
}

/// Only copies existing native fields; it makes no enabled-step or claim decision.
pub(crate) fn prepare<'p>(
    scope: &Scope<'_, '_>,
    payload: &'p TemporalCounterexample<crate::TaskProductTransition>,
) -> Result<(TaskProductTrace, Vec<&'p StateKey>), TaskProductTraceReplayRefusal> {
    use TaskProductTraceReplayRefusal as Refused;
    scope.work(1).map_err(Refused::Resources)?;
    let terminal = payload
        .lasso
        .as_ref()
        .is_some_and(|lasso| lasso.terminal_stutter);
    let count = payload
        .prefix
        .len()
        .checked_add(usize::from(terminal))
        .ok_or(Refused::Resources(CheckerResourceRefusal::SizeOverflow))?;
    let bytes = count
        .checked_mul(size_of::<TaskProductTraceStep>())
        .and_then(|bytes| {
            payload
                .prefix
                .len()
                .checked_mul(size_of::<&StateKey>())
                .and_then(|keys| bytes.checked_add(keys))
        })
        .ok_or(Refused::Resources(CheckerResourceRefusal::SizeOverflow))?;
    scope.retain(bytes).map_err(Refused::Resources)?;
    let mut steps = Vec::new();
    let mut keys = Vec::new();
    steps
        .try_reserve_exact(count)
        .map_err(|_| Refused::Resources(CheckerResourceRefusal::Allocation))?;
    keys.try_reserve_exact(payload.prefix.len())
        .map_err(|_| Refused::Resources(CheckerResourceRefusal::Allocation))?;
    for (index, value) in payload.prefix.iter().enumerate() {
        scope.work(1).map_err(Refused::Resources)?;
        let delay = value.delay.as_ref().ok_or_else(|| Refused::MissingDelay {
            pointer: format!("/prefix/{index}/delay"),
        })?;
        steps.push(TaskProductTraceStep {
            delay: scope.copy_rational(delay).map_err(Refused::Resources)?,
            transition: step(scope, &value.transition).map_err(Refused::Resources)?,
        });
        keys.push(&value.post_state);
    }
    if terminal {
        let delay = payload
            .lasso
            .as_ref()
            .and_then(|lasso| lasso.terminal_stutter_delay.as_ref())
            .ok_or_else(|| Refused::MissingDelay {
                pointer: "/loop/0/delay".into(),
            })?;
        steps.push(TaskProductTraceStep {
            delay: scope.copy_rational(delay).map_err(Refused::Resources)?,
            transition: TaskProductTransition::TerminalStutter,
        });
    }
    Ok((
        TaskProductTrace {
            initial_state: payload.initial_state,
            steps,
            lasso_entry: payload.lasso.as_ref().map(|lasso| lasso.entry),
        },
        keys,
    ))
}
