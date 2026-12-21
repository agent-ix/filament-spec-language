// SPDX-License-Identifier: AGPL-3.0-or-later
//! Activation and capture selection for the original timed clause evaluator.

use crate::context::EvalContext;
use filament_checked::model::temporal::{Activation, CheckedTemporalClause, TemporalProfile};
use ix_trace_rs::implements;

use super::observed::ObservedLocus;
use super::{
    AtomReading, CaptureReading, LetterStop, TemporalLetters, TemporalOutcome, TemporalPosition,
    TemporalRefusal, TimedTrace, UndefinedCause, UndefinedEvaluation,
};
use filament_semantic_value::catalog::InternalFault;

/// Read every original clause activation, including the transient copies of
/// a timed lasso before its formula settles. Each activation fixes its own
/// native captures before the existing pointwise evaluator reads its body.
/// `note_undefined` retains the caller's original diagnostic attribution.
///
/// # Errors
/// The original timed evaluator's trace, letter and condition refusals.
#[implements("FR-1012-AC-17", "FR-259-AC-6", "FR-259-AC-7")]
pub(crate) fn evaluate_timed_clause<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: &TimedTrace,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
    mut note_undefined: impl FnMut(&mut L, ObservedLocus, TemporalPosition, &UndefinedCause),
) -> Result<TemporalOutcome, TemporalRefusal> {
    if clause.profile() != TemporalProfile::Timed {
        return Err(TemporalRefusal::NotTimedProfile {
            profile: clause.profile(),
        });
    }
    let activation_positions = match super::timed::activation_positions(clause, trace, ctx) {
        Ok(positions) => positions,
        Err(super::timed::Stop::Incomplete(incomplete)) => {
            return Ok(TemporalOutcome::Incomplete(incomplete));
        }
        Err(super::timed::Stop::FamilyIncomplete(cause)) => {
            return Ok(TemporalOutcome::FamilyIncomplete(cause));
        }
        Err(super::timed::Stop::Refused(refusal)) => return Err(refusal),
    };
    let guarded = matches!(clause.activation(), Activation::Each { guarded: true });
    let mut pending = false;
    for index in activation_positions {
        let at = TemporalPosition::new(u64::try_from(index).unwrap_or(u64::MAX));
        if let Err(stop) = super::letters::enter_position(letters, at, ctx) {
            return match stop {
                LetterStop::Refused => Err(TemporalRefusal::ConditionRefused { at }),
                _ => match super::timed::Stop::from(stop) {
                    super::timed::Stop::Incomplete(original) => {
                        Ok(TemporalOutcome::Incomplete(original))
                    }
                    super::timed::Stop::FamilyIncomplete(original) => {
                        Ok(TemporalOutcome::FamilyIncomplete(original))
                    }
                    super::timed::Stop::Refused(original) => Err(original),
                },
            };
        }
        if guarded {
            match letters.activation(at, ctx) {
                Ok(AtomReading::True) => {}
                Ok(AtomReading::False) => continue,
                Ok(AtomReading::Undefined(cause)) => {
                    note_undefined(letters, ObservedLocus::Activation, at, &cause);
                    return Ok(TemporalOutcome::Undefined(UndefinedEvaluation {
                        at,
                        cause,
                    }));
                }
                Err(LetterStop::Refused) => {
                    return Err(TemporalRefusal::ConditionRefused { at });
                }
                Err(LetterStop::PopulationRefused { at, refusal }) => {
                    return Err(TemporalRefusal::PopulationRefused { at, refusal });
                }
                Err(LetterStop::Incomplete(incomplete)) => {
                    return Ok(TemporalOutcome::Incomplete(incomplete));
                }
                Err(LetterStop::FamilyIncomplete(cause)) => {
                    return Ok(TemporalOutcome::FamilyIncomplete(cause));
                }
                Err(LetterStop::NativeConstruction(outcome)) => {
                    return Err(TemporalRefusal::NativeConstruction(outcome))
                }
                Err(LetterStop::Encoding(error)) => return Err(TemporalRefusal::Encoding(error)),
                Err(LetterStop::Fault(fault)) => return Err(TemporalRefusal::Fault(fault)),
                Err(LetterStop::Window(refusal)) => {
                    return Err(TemporalRefusal::Window(refusal));
                }
                Err(LetterStop::WindowLimit(_)) => {
                    return Err(TemporalRefusal::Fault(InternalFault::new(
                        "temporal.timed",
                        "timed-activation-has-no-window-aggregate",
                    )));
                }
            }
        }
        if !clause.captures().is_empty() {
            match letters.captures(at, ctx) {
                Ok(CaptureReading::Fixed) => {}
                Ok(CaptureReading::Undefined { capture, cause }) => {
                    note_undefined(letters, ObservedLocus::Capture(capture), at, &cause);
                    return Ok(TemporalOutcome::Undefined(UndefinedEvaluation {
                        at,
                        cause,
                    }));
                }
                Err(LetterStop::Refused) => {
                    return Err(TemporalRefusal::ConditionRefused { at });
                }
                Err(LetterStop::PopulationRefused { at, refusal }) => {
                    return Err(TemporalRefusal::PopulationRefused { at, refusal });
                }
                Err(LetterStop::Incomplete(incomplete)) => {
                    return Ok(TemporalOutcome::Incomplete(incomplete));
                }
                Err(LetterStop::FamilyIncomplete(cause)) => {
                    return Ok(TemporalOutcome::FamilyIncomplete(cause));
                }
                Err(LetterStop::NativeConstruction(outcome)) => {
                    return Err(TemporalRefusal::NativeConstruction(outcome))
                }
                Err(LetterStop::Encoding(error)) => return Err(TemporalRefusal::Encoding(error)),
                Err(LetterStop::Fault(fault)) => return Err(TemporalRefusal::Fault(fault)),
                Err(LetterStop::Window(refusal)) => {
                    return Err(TemporalRefusal::Window(refusal));
                }
                Err(LetterStop::WindowLimit(_)) => {
                    return Err(TemporalRefusal::Fault(InternalFault::new(
                        "temporal.timed",
                        "timed-activation-has-no-window-aggregate",
                    )));
                }
            }
        }
        if !clause.captures().is_empty() {
            letters.select_activation(at).map_err(|stop| match stop {
                LetterStop::PopulationRefused { at, refusal } => {
                    TemporalRefusal::PopulationRefused { at, refusal }
                }
                LetterStop::NativeConstruction(outcome) => {
                    TemporalRefusal::NativeConstruction(outcome)
                }
                LetterStop::Encoding(error) => TemporalRefusal::Encoding(error),
                LetterStop::Fault(fault) => TemporalRefusal::Fault(fault),
                _ => TemporalRefusal::Fault(InternalFault::new(
                    "temporal.timed",
                    "timed-activation-selects-captures",
                )),
            })?;
        }
        match super::timed::evaluate_activation_at(clause, trace, at, &mut *letters, ctx)? {
            TemporalOutcome::Holds => {}
            TemporalOutcome::Pending => pending = true,
            result => return Ok(result),
        }
    }
    Ok(if pending {
        TemporalOutcome::Pending
    } else {
        TemporalOutcome::Holds
    })
}
