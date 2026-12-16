// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independently read one bounded event-position window on a plan.

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::Meter;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{ClauseLetters, ModelSimState, PreparedClauseLetters};
use fsl_eval::temporal::{
    AtomReading, CaptureReading, TemporalOutcome, TemporalPosition, UndefinedCause,
    UndefinedEvaluation,
};
use fsl_eval::value::TemporalUseFailure;
use ix_trace_rs::implements;

use super::types::RuleStop;
use crate::certificate::automaton::plan_event_window;

pub(in crate::certificate) fn undefined_outcome(
    at: TemporalPosition,
    cause: UndefinedCause,
) -> TemporalOutcome {
    TemporalOutcome::Undefined(UndefinedEvaluation { at, cause })
}

#[implements("FR-1012-AC-15", "FSpec-FR-803-AC-5")]
pub(super) fn read(
    prepared: &PreparedClauseLetters<'_, '_>,
    instances: &[ModelInstance],
    states: &[ModelSimState],
    closed: bool,
    meter: &mut Meter,
) -> Result<TemporalOutcome, RuleStop> {
    let clause: &CheckedTemporalClause = prepared.clause();
    let (always, lower, upper, atom) = plan_event_window(clause).ok_or_else(|| {
        fsl_eval::automaton::AutomatonError::ProfileNotTranslated {
            profile: clause.profile(),
        }
    })?;
    let Some((initial, terminal)) = states.first().zip(states.last()) else {
        return Err(fsl_eval::temporal::TemporalRefusal::EmptyTrace.into());
    };
    let Ok(length) = u64::try_from(states.len()) else {
        return Err(fsl_eval::temporal::TemporalRefusal::TraceTooLong.into());
    };
    let origin = TemporalPosition::new(0);
    let mut unresolved = None;
    for instance in instances {
        let letters = prepared.reader();
        let captures = if clause.captures().is_empty() {
            Vec::new()
        } else {
            native(&letters, letters.begin_position(initial))?;
            let (fixed, values) =
                native(&letters, letters.capture_values(instance, initial, meter))?;
            match fixed {
                CaptureReading::Fixed => values,
                CaptureReading::Undefined { cause, .. } => {
                    unresolved.get_or_insert(undefined_outcome(origin, cause));
                    continue;
                }
            }
        };
        let positions = states
            .iter()
            .enumerate()
            .map(|(index, state)| (u64::try_from(index).unwrap_or(u64::MAX), state))
            .take_while(|(position, _)| *position <= upper);
        let final_stutter = (closed && upper >= length).then_some((length.max(lower), terminal));
        let mut decided = None;
        let mut undefined = None;
        for (position, state) in positions.chain(final_stutter) {
            if position != 0 || clause.captures().is_empty() {
                native(&letters, letters.begin_position(state))?;
            }
            if position < lower {
                continue;
            }
            let reading = if captures.is_empty() {
                letters.atom(atom, instance, state, meter)
            } else {
                letters.atom_under(atom, instance, state, &captures, meter)
            };
            match native(&letters, reading)? {
                AtomReading::True if !always => {
                    decided = Some(true);
                    break;
                }
                AtomReading::False if always => {
                    decided = Some(false);
                    break;
                }
                AtomReading::Undefined(cause) => {
                    let at = TemporalPosition::new(position);
                    undefined.get_or_insert(undefined_outcome(at, cause));
                }
                _ => {}
            }
        }
        if decided == Some(false) {
            return Ok(TemporalOutcome::Violated { at: origin });
        }
        if decided == Some(true) {
            continue;
        }
        if let Some(undefined) = undefined {
            unresolved.get_or_insert(undefined);
        } else if !closed && upper >= length {
            unresolved.get_or_insert(TemporalOutcome::Pending);
        } else if !always {
            return Ok(TemporalOutcome::Violated { at: origin });
        }
    }
    Ok(unresolved.unwrap_or(TemporalOutcome::Holds))
}

fn native<T>(letters: &ClauseLetters<'_, '_>, reading: Result<T, AtomStop>) -> Result<T, RuleStop> {
    if let Some(original) = letters.take_use_failure() {
        return Err(TemporalUseFailure::Use(original).into());
    }
    if let Some(original) = letters.take_call_failure() {
        return Err(TemporalUseFailure::Call(original).into());
    }
    reading.map_err(RuleStop::from)
}
