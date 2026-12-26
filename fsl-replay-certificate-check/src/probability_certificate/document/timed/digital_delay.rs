// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clock projection and delay admission on the checker's integer grid.

use super::{rational_units, time_units, timed_stop_error, ProbabilityDocumentError};
use crate::probability_certificate::ProbabilityCheck;
use filament_exact::Rational;
use fsl_eval::simulation::model::{ClockValuation, TimedState, TimedSystem};
use ix_trace_rs::implements;

/// Advance a digital state directly to its capped endpoint. Each invariant
/// compares one place against a constant strictly below that place's cap,
/// so the capped endpoint preserves the result of every comparison.
#[implements("FR-196-AC-9", "FR-921-AC-29")]
pub(super) fn capped_delay(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    caps: &[u64],
    scale: u64,
    ticks: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<TimedState>, ProbabilityDocumentError> {
    // Admit the issued delay under the caller's scalar bounds as before.
    rational_units(ticks, scale, meter)?;
    if ticks > 0
        && (timed.tick_period().is_some()
            || timed
                .is_urgent(state.discrete(), &mut meter.ctx_mut())
                .map_err(|stop| timed_stop_error(meter, stop))?)
    {
        return Ok(None);
    }
    if state.clocks().values().len() != caps.len() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let clocks = meter.kernel(ClockValuation::new(
        projected_clocks(state, caps, scale, ticks, meter)?,
        meter.bounds(),
        meter.storage(),
    ))?;
    if ticks > 0 {
        let invariants = timed
            .invariants(state.discrete(), &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?;
        for constraint in &invariants {
            let holds = constraint
                .holds(&clocks, meter.bounds(), meter.storage())
                .map_err(|stop| timed_stop_error(meter, stop.into()))?;
            if !holds {
                return Ok(None);
            }
        }
    }
    Ok(Some(TimedState::new(state.discrete().clone(), clocks)))
}

pub(super) fn quantized_clocks(
    state: &TimedState,
    caps: &[u64],
    scale: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<Rational>, ProbabilityDocumentError> {
    projected_clocks(state, caps, scale, 0, meter)
}

fn projected_clocks(
    state: &TimedState,
    caps: &[u64],
    scale: u64,
    ticks: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<Rational>, ProbabilityDocumentError> {
    let values = state.clocks().values();
    let mut clocks = Vec::new();
    clocks
        .try_reserve_exact(values.len().min(caps.len()))
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for (value, cap) in values.iter().zip(caps) {
        let value = time_units(value, scale)
            .ok_or(ProbabilityDocumentError::Unsupported)?
            .saturating_add(ticks)
            .min(*cap);
        clocks.push(rational_units(value, scale, meter)?);
    }
    Ok(clocks)
}
