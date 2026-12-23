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
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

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

/// Preserve the one typed stop record at the engine outcome boundary.
pub(crate) fn incomplete(record: Box<StopRecord>) -> Box<StopRecord> {
    record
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
