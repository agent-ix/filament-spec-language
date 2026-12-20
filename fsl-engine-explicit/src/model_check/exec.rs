// SPDX-License-Identifier: AGPL-3.0-or-later
//! The route context as the explicit-state engine reads it.
//!
//! The engine builds no context of its own: every entry takes the caller's
//! [`EvalContext`], created at the route root. The engine admits its own
//! discrete visits (a state, an edge or a permutation step) against the run's
//! `max_transitions` through the route-level counters of that context, and
//! reads a stop record for its outcome. Nothing here counts work.

use filament_exact::{CancelCause, Stop};
use fsl_eval::context::EvalContext;
use fsl_foundation::exec::Exec;
use fsl_foundation::setting::Setting;
use fsl_foundation::stop_record::{RoutePosition, StopCause, StopRecord};
use fsl_replay_base::result::terminal_data::{IncompleteCause, ModelCheckLimit, ReachedLimit};

/// Admit one graph visit (a state, an edge or a permutation step) against
/// `max_transitions`, observing cancellation first.
///
/// # Errors
///
/// The stop record of a cancellation, a deadline or the exhausted bound.
pub(crate) fn visit(exec: &Exec<'_>, max_transitions: u64) -> Result<(), Box<StopRecord>> {
    exec.poll()?;
    exec.visit(Setting::ModelCheckMaxTransitions.name(), max_transitions)
}

/// Record the search position a later stop reports.
pub(crate) fn at(exec: &Exec<'_>, kind: &'static str, index: u64) {
    exec.set_position(RoutePosition { kind, index });
}

/// What a stop record means to an engine outcome.
pub(crate) enum Reached {
    /// A cancellation or the deadline: never a verdict.
    Interrupted(CancelCause),
    /// A named search bound and its configured value.
    Limit(ModelCheckLimit, u64),
    /// Any other bound: a value, storage, live-frame or input limit, kept as
    /// its own record.
    Stopped(Box<StopRecord>),
}

/// Read a stop record for an engine outcome.
pub(crate) fn reached(record: Box<StopRecord>) -> Reached {
    let bound = record.bound.unwrap_or(0);
    match record.cause {
        StopCause::Cancelled => Reached::Interrupted(CancelCause::Requested),
        StopCause::Deadline => Reached::Interrupted(CancelCause::Deadline),
        StopCause::SearchLimit => match record.setting {
            Some(name) if name == Setting::ModelCheckMaxTransitions.name() => {
                Reached::Limit(ModelCheckLimit::MaxTransitions, bound)
            }
            Some(name) if name == Setting::ModelCheckMaxStates.name() => {
                Reached::Limit(ModelCheckLimit::MaxStates, bound)
            }
            _ => Reached::Stopped(record),
        },
        StopCause::ValueLimit
        | StopCause::StorageLimit
        | StopCause::LiveFrames
        | StopCause::InputLimit => Reached::Stopped(record),
    }
}

/// The incomplete cause and named limit a stop record settles.
pub(crate) fn incomplete(record: Box<StopRecord>) -> (IncompleteCause, Option<ReachedLimit>) {
    match reached(record) {
        Reached::Interrupted(source) => (IncompleteCause::Cancelled { source }, None),
        Reached::Limit(limit, value) => (
            IncompleteCause::ResourceExhausted,
            Some(ReachedLimit { limit, value }),
        ),
        Reached::Stopped(stop) => (IncompleteCause::Stopped { stop }, None),
    }
}

/// Poll the route's cancellation where no evaluator dispatch is taken: a
/// cache hit or a loop over retained data (R7, R10).
///
/// # Errors
///
/// The kernel's cancellation stop, carrying the observed cause.
pub(crate) fn poll(ctx: &EvalContext<'_>) -> Result<(), Stop> {
    let cancel = ctx.bounds().cancel();
    if cancel.poll() {
        if let Some(cause) = cancel.cause() {
            return Err(Stop::Cancelled { cause });
        }
    }
    Ok(())
}

/// The portable record of a kernel stop at the route, or the stop itself
/// back when it is a semantic or physical failure, which has its own outcome.
///
/// # Errors
///
/// The original stop, when it is no bound or interruption.
pub(crate) fn record(ctx: &EvalContext<'_>, stop: Stop) -> Result<Box<StopRecord>, Stop> {
    ctx.portable_stop(stop, None).map_err(|not| not.0)
}
