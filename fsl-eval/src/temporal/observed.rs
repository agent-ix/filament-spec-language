// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-330 (FR-327, FR-328, FR-329): a temporal clause evaluated over
//! observed snapshots, the one clause evaluator (FR-107) filling the
//! [`TemporalLetters`] seam.
//!
//! Each position of the trace is the object environment its snapshot
//! admitted. A `holds` atom reads its condition through
//! [`crate::value::CheckedPackageEvaluation::evaluate_holds`] with the clause's `over`
//! object bound, and an `on each` guard through
//! [`crate::value::CheckedPackageEvaluation::evaluate_guard`] with both binders bound to
//! it; a lasso position past the represented ones reads the environment its
//! wrapped index names.

use crate::context::EvalContext;
use ix_trace_rs::implements;

use std::collections::{BTreeMap, HashMap};
use std::hash::Hash;

use filament_checked::model::temporal::AggregateWindow;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::{Activation, FormulaNode, FormulaNodeId, TemporalProfile};
use filament_eval::FamilyOutcome;
use filament_exact::{NodeKey, ObjectReference, Outcome, Rational, StorageLease, Value};
use filament_semantic_value::catalog::InternalFault;
use fsl_package_base::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::AdmissionFailure;

use super::engine::DecisiveSearch;
use super::facts::ClauseFacts;
use super::finite_window::{evaluate_finite_window, TimestampedTrace, Valuation};
use super::letters::{classify, copy_value, copy_values, letter_stop, Classified};
use super::observed_aggregate;
use super::tape::{TapeEntry, TapeLetter, TapeReading};
use super::window::{
    AggregateAtom, TermError, WindowRead, WindowSource, WindowTrace, DEFAULT_MAX_WINDOW_VALUES,
};
use super::{
    AtomReading, CaptureReading, LetterStop, TemporalLetters, TemporalOutcome, TemporalPosition,
    TemporalRefusal, TemporalTrace, UndefinedCause, UndefinedEvaluation,
};
use crate::value::evaluate_capture;
use filament_eval::{CallFailure, Evaluation};

/// Why a `holds` condition stopped the run without a reading, kept whole so
/// the caller reports it as FR-109 reports the same S6a result of a state
/// clause (a refusal with its record; a failed call by its own mapping).
#[derive(Debug)]
pub enum HoldsStop {
    /// The condition's S6a result was a refusal at `at`, the position of
    /// the condition (FR-327 "Refused condition").
    Refused {
        /// The position the refused condition was read at.
        at: TemporalPosition,
        /// The refused S6a evaluation, whole.
        evaluation: Evaluation,
    },
    /// The call failed before or during S6a.
    Failed(CallFailure),
    /// Exact consuming-use attribution stopped before evaluation.
    Use(fsl_package_read::occurrence_source::UseSourceRefusal),
    /// A contextual condition refused in its actual consuming slot.
    RefusedUse {
        /// The represented position where the refusal was read.
        at: TemporalPosition,
        /// The original evaluation, including any genuine callee body location.
        evaluation: Evaluation,
        /// The caller's actual consuming slot; this does not replace a callee root.
        slot: filament_contract_model::CheckedUseLocationSlot,
    },
    /// A contextual call failed in its actual consuming slot.
    FailedUse {
        /// The original evaluator admission or execution failure.
        failure: CallFailure,
        /// The actual consuming slot that initiated the call.
        slot: filament_contract_model::CheckedUseLocationSlot,
    },
    /// Exact attribution stopped at the caller's actual consuming slot.
    UseAt {
        /// The original source or native-accounting refusal.
        failure: fsl_package_read::occurrence_source::UseSourceRefusal,
        /// The actual consuming slot whose projection stopped.
        slot: filament_contract_model::CheckedUseLocationSlot,
    },
}

/// What [`evaluate_observed`] returns: the evaluator's result and, when a
/// condition stopped the run, why (the result is then the stop's fault).
#[derive(Debug)]
pub struct ObservedRun<O = TemporalOutcome> {
    /// A completed guarded clause over a closed trace or a lasso whose every
    /// guard was false. No instance exists, even though the formula scan
    /// holds. Open prefixes, unresolved guards and formula-at-position calls
    /// never establish this fact.
    pub inactive: bool,
    /// The evaluator's result.
    pub result: Result<O, TemporalRefusal>,
    /// The condition stop that ended the run, if one did.
    pub stopped: Option<HoldsStop>,
    /// The first undefined reading, with its locus, trace position and cause.
    pub undefined: Option<FirstUndefined>,
    /// The violation's decisive atom, found by [`evaluate_observed_decisive`]
    /// on the run's own evaluator and context; `None` for every other run.
    pub decisive: Option<DecisiveSearch>,
    /// The captures the violating activation fixed (FR-860), which the
    /// decisive atom is read again with; empty for every other run and for a
    /// clause with no capture.
    pub captures: Vec<Value>,
}

/// The expression an observed run first read as undefined: a `holds` atom,
/// the `on each` activation guard or a capture initializer (FR-337).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ObservedLocus {
    /// A `holds` atom, by its formula node.
    Atom(FormulaNodeId),
    /// The `when` condition of the clause's guarded `on each` activation.
    Activation,
    /// A capture's initializer, by the capture's name.
    Capture(String),
}

/// The first undefined reading of an observed run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FirstUndefined {
    /// The expression read as undefined.
    pub locus: ObservedLocus,
    /// The trace position it was read at.
    pub position: TemporalPosition,
    /// Why it had no value.
    pub cause: UndefinedCause,
}

/// Evaluate `clause`, a temporal clause of `package`, over `environments`,
/// the object environment of each represented position, prefix first, then
/// loop. `trace` is their shape and `over` the object the clause's `over`
/// parameter is bound to.
///
/// A trace whose shape and environments disagree is a fault, not a
/// refusal: the caller builds both from one trace.
pub fn evaluate_observed(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    environments: &[ObjectEnvironment],
    trace: TemporalTrace,
    over: &ObjectReference,
    ctx: &mut EvalContext<'_>,
) -> ObservedRun {
    evaluate_observed_goal(
        package,
        clause,
        ObservedPositions::Objects { environments, over },
        trace,
        (super::engine::Goal::Clause, false, None),
        ctx,
    )
}

/// [`evaluate_observed`] that also finds the decisive atom of a violation
/// (FR-330 "The decisive atom") on the same evaluator and context.
/// `silent_from` is the first silent sample of a progressed trace (FR-504):
/// it carries no observation and every `holds` atom there reads false.
pub fn evaluate_observed_decisive(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    environments: &[ObjectEnvironment],
    trace: TemporalTrace,
    over: &ObjectReference,
    silent_from: Option<u64>,
    ctx: &mut EvalContext<'_>,
) -> ObservedRun {
    evaluate_observed_goal(
        package,
        clause,
        ObservedPositions::Objects { environments, over },
        trace,
        (super::engine::Goal::Clause, true, silent_from),
        ctx,
    )
}

/// Evaluate the temporal formula at one represented position of an
/// observed trace. Unlike [`evaluate_observed`], this does not apply the
/// clause's activation rule: a replay packet names the position whose
/// claimed value is being checked (FR-331).
pub fn evaluate_observed_at(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    environments: &[ObjectEnvironment],
    trace: TemporalTrace,
    over: &ObjectReference,
    position: TemporalPosition,
    ctx: &mut EvalContext<'_>,
) -> ObservedRun {
    evaluate_observed_goal(
        package,
        clause,
        ObservedPositions::Objects { environments, over },
        trace,
        (super::engine::Goal::At(position), false, None),
        ctx,
    )
}

/// The shape of a timed trace of `stamps`, looping from `loop_start`.
fn timed_shape(count: usize, loop_start: Option<&(u64, Rational)>) -> TemporalTrace {
    match loop_start {
        Some((start, _)) => TemporalTrace::Lasso {
            prefix: *start,
            loop_len: u64::try_from(count)
                .unwrap_or(u64::MAX)
                .saturating_sub(*start),
        },
        None => TemporalTrace::Finite {
            len: u64::try_from(count).unwrap_or(u64::MAX),
        },
    }
}

/// A letter source that keeps the first undefined reading of a timed run.
pub(super) trait NoteUndefined {
    /// Keep the reading at `position` when it is the earliest undefined one
    /// read, the position the evaluator reports (ADR-018 UE-1).
    fn note_undefined(
        &mut self,
        locus: ObservedLocus,
        position: TemporalPosition,
        cause: &UndefinedCause,
    );
}

/// Enter the activation at `at`: read its `on each` guard when `guard` asks,
/// and take and select its captures. `None` when the guard is false; `Some`
/// with an outcome when entering already decides the clause; `Some(None)`
/// when the activation is to be evaluated.
fn enter_activation<L: TemporalLetters + NoteUndefined>(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    letters: &mut L,
    at: TemporalPosition,
    (guard, read_position): (bool, bool),
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Option<TemporalOutcome>>, TemporalRefusal> {
    if read_position {
        match super::letters::enter_position(letters, at, ctx) {
            Ok(()) => {}
            Err(LetterStop::Refused) => return Err(TemporalRefusal::ConditionRefused { at }),
            Err(LetterStop::PopulationRefused { at, refusal }) => {
                return Err(TemporalRefusal::PopulationRefused { at, refusal })
            }
            Err(LetterStop::Fault(fault)) => return Err(TemporalRefusal::Fault(fault)),
            Err(LetterStop::Incomplete(incomplete)) => {
                return Ok(Some(Some(TemporalOutcome::Incomplete(incomplete))));
            }
            Err(LetterStop::FamilyIncomplete(cause)) => {
                return Ok(Some(Some(TemporalOutcome::FamilyIncomplete(cause))));
            }
            Err(LetterStop::NativeConstruction(outcome)) => {
                return Err(TemporalRefusal::NativeConstruction(outcome));
            }
            Err(LetterStop::Encoding(error)) => return Err(TemporalRefusal::Encoding(error)),
            Err(LetterStop::Window(refusal)) => return Err(TemporalRefusal::Window(refusal)),
            Err(LetterStop::WindowLimit(_)) => {
                return Err(TemporalRefusal::Fault(InternalFault::new(
                    "temporal.timed",
                    "position-has-no-window-aggregate",
                )));
            }
        }
    }
    if guard {
        match letters.activation(at, ctx) {
            Ok(AtomReading::True) => {}
            Ok(AtomReading::False) => return Ok(None),
            Ok(AtomReading::Undefined(cause)) => {
                letters.note_undefined(ObservedLocus::Activation, at, &cause);
                return Ok(Some(Some(TemporalOutcome::Undefined(
                    UndefinedEvaluation { at, cause },
                ))));
            }
            Err(LetterStop::Refused) => {
                return Err(TemporalRefusal::ConditionRefused { at });
            }
            Err(LetterStop::PopulationRefused { at, refusal }) => {
                return Err(TemporalRefusal::PopulationRefused { at, refusal })
            }
            Err(LetterStop::Incomplete(incomplete)) => {
                return Ok(Some(Some(TemporalOutcome::Incomplete(incomplete))));
            }
            Err(LetterStop::FamilyIncomplete(cause)) => {
                return Ok(Some(Some(TemporalOutcome::FamilyIncomplete(cause))));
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
                letters.note_undefined(ObservedLocus::Capture(capture), at, &cause);
                return Ok(Some(Some(TemporalOutcome::Undefined(
                    UndefinedEvaluation { at, cause },
                ))));
            }
            Err(LetterStop::Refused) => {
                return Err(TemporalRefusal::ConditionRefused { at });
            }
            Err(LetterStop::PopulationRefused { at, refusal }) => {
                return Err(TemporalRefusal::PopulationRefused { at, refusal })
            }
            Err(LetterStop::Incomplete(incomplete)) => {
                return Ok(Some(Some(TemporalOutcome::Incomplete(incomplete))));
            }
            Err(LetterStop::FamilyIncomplete(cause)) => {
                return Ok(Some(Some(TemporalOutcome::FamilyIncomplete(cause))));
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
            LetterStop::NativeConstruction(outcome) => TemporalRefusal::NativeConstruction(outcome),
            LetterStop::Encoding(error) => TemporalRefusal::Encoding(error),
            LetterStop::Fault(fault) => TemporalRefusal::Fault(fault),
            _ => TemporalRefusal::Fault(InternalFault::new(
                "temporal.timed",
                "timed-activation-selects-captures",
            )),
        })?;
    }
    Ok(Some(None))
}

/// An `on each` clause over a finite timed trace, read by one cursor: at each
/// position the stamp counts first, for every open activation; then the values
/// there, for each still open in order and then the one the position starts. The first
/// violation or undefined value reached decides the clause; an activation
/// decided true is dropped and reads nothing further. `carry` keeps the cursor
/// and the open activations, so a later call reads only what is new (FR-642,
/// FR-820).
#[implements("FR-642-AC-8", "FR-820-AC-5")]
fn step_activations<L: TemporalLetters + NoteUndefined>(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    trace: &mut super::TimedTrace,
    letters: &mut L,
    guarded: bool,
    ctx: &mut EvalContext<'_>,
    carry: &mut super::TimedCarry,
) -> Result<TemporalOutcome, TemporalRefusal> {
    for position in std::mem::take(&mut carry.each.reopened) {
        let activation = activation_at(clause, position);
        carry.each.open.insert(position, activation);
    }
    let represented = trace.position_count();
    let mut rest = trace.cut_at(carry.each.cursor);
    let outcome = read_positions(
        clause,
        trace,
        (&mut rest, represented),
        letters,
        guarded,
        ctx,
        carry,
    );
    trace.join(rest);
    outcome
}

/// The carry of what starts at `position`: an activation of an `on each`
/// clause, or the operand of an `always` activated at the origin, whose
/// positions are read one by one for its breaches.
fn activation_at(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    position: usize,
) -> super::TimedCarry {
    match clause.activation() {
        Activation::Origin => super::TimedCarry::operand_activation(clause.formula(), position),
        Activation::Each { .. } => super::TimedCarry::activation(clause.formula(), position),
    }
}

/// The position whose captures what starts at `index` reads.
fn activated_at(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    index: usize,
) -> TemporalPosition {
    TemporalPosition::new(match clause.activation() {
        Activation::Origin => 0,
        Activation::Each { .. } => u64::try_from(index).unwrap_or(u64::MAX),
    })
}

/// A retained timed suffix has already admitted its origin activation.
fn enter_timed_activation<L: TemporalLetters + NoteUndefined>(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    letters: &mut L,
    (index, guarded): (usize, bool),
    ctx: &mut EvalContext<'_>,
    carry: &super::TimedCarry,
) -> Result<Option<Option<TemporalOutcome>>, TemporalRefusal> {
    let expired_origin =
        carry.position_base() > 0 && matches!(clause.activation(), Activation::Origin);
    if expired_origin && clause.captures().is_empty() {
        Ok(Some(None))
    } else {
        enter_activation(
            clause,
            letters,
            activated_at(clause, index),
            (guarded, !expired_origin),
            ctx,
        )
    }
}

/// The cursor of [`step_activations`], over the trace cut at it. A carry that
/// reads for every breach notes each and goes on: its outcome is then the
/// undefined value the call read, if any.
#[implements("FR-643-AC-18")]
fn read_positions<L: TemporalLetters + NoteUndefined>(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    step: &mut super::TimedTrace,
    (rest, represented): (&mut super::timed::Rest, usize),
    letters: &mut L,
    guarded: bool,
    ctx: &mut EvalContext<'_>,
    carry: &mut super::TimedCarry,
) -> Result<TemporalOutcome, TemporalRefusal> {
    // With no new position there is still one pass over the open
    // activations: a `through` boundary may decide them.
    let first = represented.min(carry.each.cursor.saturating_add(1));
    let mut ended = false;
    for length in first..=represented {
        step.grow(rest, length);
        let new = (carry.each.cursor < length).then(|| length - 1);
        if let Some(newest) = new {
            // The stamp of this position alone: it closes windows, deciding
            // an open activation true or violated, and no value is read.
            let through = step.replace_through(None);
            let settled = read_open(clause, step, newest, letters, ctx, carry);
            step.replace_through(through);
            if let Some(outcome) = settled? {
                return Ok(outcome);
            }
        }
        // Of a clause activated at the origin, a position starts one more
        // operand while it is in the `always` window.
        let mut started = new;
        if matches!(clause.activation(), Activation::Origin) {
            let window = match super::timed::always_window(
                clause.formula(),
                step,
                carry.origin_stamp(),
                ctx,
            )? {
                Ok(window) => window,
                Err(outcome) => return Ok(outcome),
            };
            ended = window == super::timed::AlwaysWindow::Past;
            started = new.filter(|_| window == super::timed::AlwaysWindow::Inside);
        }
        let open: Vec<usize> = carry.each.open.keys().copied().chain(started).collect();
        for index in open {
            let at = TemporalPosition::new(u64::try_from(index).unwrap_or(u64::MAX));
            let held = carry.each.open.remove(&index);
            let guard = guarded && held.is_none();
            match enter_timed_activation(clause, &mut *letters, (index, guard), ctx, carry)? {
                None => continue,
                Some(Some(outcome)) => match carry.note_breach(index, outcome) {
                    None => continue,
                    Some(outcome) => return Ok(outcome),
                },
                Some(None) => {}
            }
            let mut activation = held.unwrap_or_else(|| activation_at(clause, index));
            match activation.evaluate(clause.formula(), step, (at, length), &mut *letters, ctx)? {
                TemporalOutcome::Holds => {}
                TemporalOutcome::Pending => {
                    carry.each.open.insert(index, activation);
                }
                result => {
                    if let Some(result) = carry.note_breach(index, result) {
                        return Ok(result);
                    }
                }
            }
        }
        carry.each.cursor = length;
    }
    Ok(match carry.take_undefined() {
        Some(undefined) => TemporalOutcome::Undefined(undefined),
        // Every operand of the ended window is decided: no breach can follow.
        None if ended && carry.each.open.is_empty() => TemporalOutcome::Holds,
        None => TemporalOutcome::Pending,
    })
}

/// Read every open activation with the letters of the positions before
/// `newest` and the stamp at it, dropping those it decides true. The first it
/// violates is the outcome.
fn read_open<L: TemporalLetters + NoteUndefined>(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    step: &super::TimedTrace,
    newest: usize,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
    carry: &mut super::TimedCarry,
) -> Result<Option<TemporalOutcome>, TemporalRefusal> {
    let open: Vec<usize> = carry.each.open.keys().copied().collect();
    for index in open {
        let at = TemporalPosition::new(u64::try_from(index).unwrap_or(u64::MAX));
        match enter_timed_activation(clause, &mut *letters, (index, false), ctx, carry)? {
            None => continue,
            Some(Some(outcome)) => return Ok(Some(outcome)),
            Some(None) => {}
        }
        let Some(activation) = carry.each.open.get_mut(&index) else {
            continue;
        };
        match activation.evaluate(clause.formula(), step, (at, newest), &mut *letters, ctx)? {
            TemporalOutcome::Holds => {
                carry.each.open.remove(&index);
            }
            TemporalOutcome::Pending => {}
            result => {
                if let Some(result) = carry.note_breach(index, result) {
                    return Ok(Some(result));
                }
                carry.each.open.remove(&index);
            }
        }
    }
    Ok(None)
}

/// The outcome of the timed clause `clause` over the stamps of a trace, its
/// letters read through `letters` (FR-234, FR-283).
#[implements("FR-259-AC-6", "FR-259-AC-7")]
fn timed_result<L: TemporalLetters + NoteUndefined>(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    letters: &mut L,
    (stamps, loop_start, through): (Vec<Rational>, Option<(u64, Rational)>, Option<Rational>),
    ctx: &mut EvalContext<'_>,
    mut carry: Option<&mut super::TimedCarry>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    let loop_at = loop_start.as_ref().map(|(start, _)| *start);
    let trace = match (loop_start, through) {
        (Some((start, delay)), None) => super::TimedTrace::lasso(stamps, start, delay, &*ctx),
        (Some(_), Some(_)) => Err(TemporalRefusal::Fault(InternalFault::new(
            "temporal.timed",
            "lasso-has-no-through-boundary",
        ))),
        (None, Some(through)) => match carry.as_deref_mut() {
            Some(carry) => super::TimedTrace::through_carried(stamps, through, carry, &*ctx),
            None => super::TimedTrace::through(stamps, through, &*ctx),
        },
        (None, None) => match carry.as_deref_mut() {
            Some(carry) => super::TimedTrace::new_carried(stamps, carry, &*ctx),
            None => super::TimedTrace::new(stamps, &*ctx),
        },
    };
    trace.and_then(|mut trace| {
        let represented = trace.position_count();
        let result = (|| {
            let guarded = matches!(clause.activation(), Activation::Each { guarded: true });
            let every = carry
                .as_deref()
                .is_some_and(super::TimedCarry::reads_breaches);
            let each = matches!(clause.activation(), Activation::Each { .. });
            if (each || every) && trace.steps() {
                return match carry.as_deref_mut() {
                    Some(carry) => {
                        step_activations(clause, &mut trace, letters, guarded, ctx, carry)
                    }
                    // A whole recorded trace is stepped position by position
                    // too, so `run` and a monitor read the same positions.
                    None => step_activations(
                        clause,
                        &mut trace,
                        letters,
                        guarded,
                        ctx,
                        &mut super::TimedCarry::default(),
                    ),
                };
            }
            let activation_positions: Vec<usize> = match (clause.activation(), loop_at) {
                (Activation::Origin, _) => vec![0],
                (Activation::Each { .. }, Some(start)) => (0..usize::try_from(start)
                    .unwrap_or(usize::MAX))
                    .chain(
                        (0..represented.saturating_sub(usize::try_from(start).unwrap_or(0)))
                            .map(|offset| represented.saturating_add(offset)),
                    )
                    .collect(),
                (Activation::Each { .. }, None) => (0..represented).collect(),
            };
            let mut pending = false;
            for index in activation_positions {
                let at = TemporalPosition::new(u64::try_from(index).unwrap_or(u64::MAX));
                match enter_activation(clause, &mut *letters, at, (guarded, true), ctx)? {
                    None => continue,
                    Some(Some(outcome)) => return Ok(outcome),
                    Some(None) => {}
                }
                let outcome = match carry.as_deref_mut() {
                    Some(carry) => super::evaluate_timed_at_carried(
                        clause,
                        &trace,
                        at,
                        &mut *letters,
                        ctx,
                        carry,
                    )?,
                    None => super::evaluate_timed_at(clause, &trace, at, &mut *letters, ctx)?,
                };
                match outcome {
                    TemporalOutcome::Holds => {}
                    TemporalOutcome::Pending => pending = true,
                    result => return Ok(result),
                }
            }
            // A recorded prefix that is not a lasso says nothing of the
            // activations later positions start (FR-642).
            let more = loop_at.is_none() && matches!(clause.activation(), Activation::Each { .. });
            Ok(if pending || more {
                TemporalOutcome::Pending
            } else {
                TemporalOutcome::Holds
            })
        })();
        if let Some(carry) = carry.as_deref_mut() {
            carry.take_back(trace);
        }
        result
    })
}

/// Evaluate one timed clause formula at an observed position, using the
/// admitted object environments as its letters (FR-234, FR-283).
#[allow(clippy::too_many_arguments)]
pub fn evaluate_observed_timed(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    stamps: Vec<Rational>,
    loop_start: Option<(u64, Rational)>,
    through: Option<Rational>,
    ctx: &mut EvalContext<'_>,
    mut carry: Option<&mut super::TimedCarry>,
) -> ObservedRun {
    let held = carry.as_ref().map_or(0, |carry| carry.stamp_count());
    let shape = timed_shape(held + stamps.len(), loop_start.as_ref());
    let mut letters = ObservedLetters::over(package, clause, positions, shape, ctx);
    let evaluator_clause = clause.clause();
    let retain_origin = matches!(evaluator_clause.activation(), Activation::Origin)
        && !evaluator_clause.captures().is_empty()
        && carry.as_ref().is_some_and(|carry| carry.reads_breaches());
    if let Some(carry) = carry.as_deref_mut().filter(|_| retain_origin) {
        let fixed = carry.take_origin_captures();
        if !fixed.is_empty() {
            letters.fixed.insert(0, fixed);
        }
    }
    let closed = loop_start.is_some() || through.is_some();
    let result = timed_result(
        evaluator_clause,
        &mut letters,
        (stamps, loop_start, through),
        ctx,
        carry.as_deref_mut(),
    );
    if let Some(carry) = carry.filter(|_| retain_origin) {
        carry.restore_origin_captures(letters.fixed.remove(&0).unwrap_or_default());
    }
    let stopped = match (letters.stopped, &result) {
        (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
        (stopped, _) => stopped,
    };
    let inactive = closed
        && matches!(
            clause.clause().activation(),
            Activation::Each { guarded: true }
        )
        && matches!(result, Ok(TemporalOutcome::Holds))
        && !letters.activated;
    ObservedRun {
        inactive,
        result,
        stopped,
        undefined: letters.undefined,
        decisive: None,
        captures: Vec::new(),
    }
}

/// What the represented positions of an observed run hold.
#[derive(Clone, Copy, Debug)]
pub enum ObservedPositions<'a> {
    /// Snapshot positions: the object environment each admitted, and the
    /// object the clause's `over` parameter names.
    Objects {
        /// The environment of each represented position.
        environments: &'a [ObjectEnvironment],
        /// The object bound to `over`.
        over: &'a ObjectReference,
    },
    /// FR-641: record samples of a declared record trace subject, one per
    /// represented position. The sample is the value of the clause's subject
    /// parameter at its position; no object environment is read.
    Samples(&'a [Value]),
    /// FR-820: record samples read once into a letter tape, one entry per
    /// represented position. A letter is read from the tape; a position the
    /// tape holds by value is read as a sample.
    Tape {
        /// The tape.
        tape: &'a dyn super::tape::TapeReadView,
        /// The captures the origin activation fixed when its position was
        /// read, which the letters were read with (FR-860). Empty when no
        /// letter reads a capture.
        captures: &'a [Value],
    },
    /// FR-820: snapshot positions read once into a letter tape. A letter is
    /// read from the tape; a position the tape holds as its object environment
    /// is read there with the `over` parameter bound to `over`. Position `p`
    /// of the run is the tape's entry `from + p`, so a run can read a slice
    /// of the tape.
    ObjectTape {
        /// The tape.
        tape: &'a dyn super::tape::TapeReadView,
        /// The object bound to `over`.
        over: &'a ObjectReference,
        /// The tape entry of the run's position 0.
        from: u64,
    },
}

/// [`evaluate_sampled`] over any represented positions: the run FR-330 makes
/// of a clause over record samples, or over a letter tape of them (FR-820).
pub fn evaluate_positions(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: TemporalTrace,
    silent_from: Option<u64>,
    ctx: &mut EvalContext<'_>,
) -> ObservedRun {
    evaluate_observed_goal(
        package,
        clause,
        positions,
        trace,
        (super::engine::Goal::Clause, false, silent_from),
        ctx,
    )
}

/// Read one activation or origin-always operand with its own captures over
/// the admitted finite positions. An open bounded reading cannot use false
/// extension.
pub fn evaluate_monitor_activation(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: TemporalTrace,
    (at, open): (TemporalPosition, bool),
    ctx: &mut EvalContext<'_>,
) -> ObservedRun {
    evaluate_observed_goal(
        package,
        clause,
        positions,
        trace,
        (super::engine::Goal::Activation { at, open }, false, None),
        ctx,
    )
}

/// [`evaluate_sampled_finite_window`] over any represented positions,
/// a letter tape of record samples included (FR-820).
pub fn evaluate_positions_finite_window(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    ctx: &mut EvalContext<'_>,
) -> ObservedWindowRun {
    if let Some(atom) = super::observed_root_atom(clause.clause()) {
        return CarriedWindow::default()
            .evaluate_observed_root(package, clause, positions, trace, atom, ctx);
    }
    evaluate_window_over(package, clause, positions, trace, valuations, ctx)
}

/// [`evaluate_observed`] over record samples (FR-641): `samples` holds the
/// sample of each represented position, prefix first, then loop. A violation
/// is not searched for a decisive atom.
pub fn evaluate_sampled(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    samples: &[Value],
    trace: TemporalTrace,
    silent_from: Option<u64>,
    ctx: &mut EvalContext<'_>,
) -> ObservedRun {
    evaluate_observed_goal(
        package,
        clause,
        ObservedPositions::Samples(samples),
        trace,
        (super::engine::Goal::Clause, false, silent_from),
        ctx,
    )
}

fn evaluate_observed_goal(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: TemporalTrace,
    (goal, seek, silent_from): (super::engine::Goal, bool, Option<u64>),
    ctx: &mut EvalContext<'_>,
) -> ObservedRun {
    let classes = checked_atom_classes(clause, ctx);
    let mut letters = ObservedLetters {
        package,
        clause,
        positions,
        empty: ObjectEnvironment::default(),
        trace,
        stopped: None,
        undefined: None,
        absent: &[],
        max_window_values: DEFAULT_MAX_WINDOW_VALUES,
        classes: classes.values,
        _classes_lease: classes.lease,
        classes_stop: classes.stop,
        silent_from,
        fixed: BTreeMap::new(),
        active: None,
        windows: None,
        activated: false,
    };
    let evaluator_clause = clause.clause();
    let (result, decisive, inactive) = super::engine::run_seeking(
        super::engine::Subject::of_clause(evaluator_clause),
        trace,
        goal,
        seek,
        &mut letters,
        ctx,
    );
    // A refusal the result does not stop at was passed over: an activation
    // before it evaluated false, or an atom before it was undefined, and
    // that result is the run's (FR-327 "Refused condition").
    let stopped = match (letters.stopped, &result) {
        (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
        (stopped, _) => stopped,
    };
    let captures = match &result {
        Ok(TemporalOutcome::Violated { at }) => {
            letters.fixed.remove(&at.index()).unwrap_or_default()
        }
        _ => Vec::new(),
    };
    ObservedRun {
        inactive,
        result,
        stopped,
        undefined: letters.undefined,
        decisive,
        captures,
    }
}

/// What a finite-window run reads of each atom beyond the observations.
#[derive(Clone, Copy, Debug)]
pub struct WindowValuations<'a> {
    /// The caller's bound on values retained by one aggregate window (FR-194).
    pub max_window_values: u64,
    /// The `(position, atom node)` valuations absent from the admitted
    /// observations.
    pub absent: &'a [(u64, u64)],
    /// Each formula node's atom class: a node index shared by the nodes that
    /// are one atom (the same `holds` condition), so they read one
    /// valuation; empty makes every node its own atom.
    pub classes: &'a [usize],
    /// The first position that is a silent sample (FR-504): it carries no
    /// observation and every `holds` atom there reads false. `None` when
    /// every position is an observation.
    pub silent_from: Option<u64>,
}

/// What [`evaluate_observed_finite_window`] returns: the evaluator's result
/// and, when a condition stopped the run, why (the result is then the stop's
/// fault).
#[derive(Debug)]
pub struct ObservedWindowRun {
    /// The evaluator's result.
    pub result: Result<super::finite_window::WindowEvaluationView, TemporalRefusal>,
    /// The condition stop that ended the run, if one did.
    pub stopped: Option<HoldsStop>,
    /// The first undefined reading, with its locus, trace position and cause.
    pub undefined: Option<FirstUndefined>,
}

/// Evaluate `clause` under the finite-window profile (FR-501) over the object
/// environment of each position of `trace` in canonical order, reading the
/// possibility sets of its atoms, and return the full result report: verdict,
/// basis, decision support, premises and result identity. `valuations` names
/// the `(position, atom node)` valuations absent from the admitted
/// observations; two observations of one stamp that read differently are a
/// conflict the evaluator finds itself.
pub fn evaluate_observed_finite_window(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    environments: &[ObjectEnvironment],
    trace: &TimestampedTrace,
    over: &ObjectReference,
    valuations: WindowValuations<'_>,
    ctx: &mut EvalContext<'_>,
) -> ObservedWindowRun {
    evaluate_window_over(
        package,
        clause,
        ObservedPositions::Objects { environments, over },
        trace,
        valuations,
        ctx,
    )
}

/// [`evaluate_observed_finite_window`] over record samples (FR-641):
/// `samples` holds the sample of each position of `trace` in canonical order.
pub fn evaluate_sampled_finite_window(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    samples: &[Value],
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    ctx: &mut EvalContext<'_>,
) -> ObservedWindowRun {
    evaluate_window_over(
        package,
        clause,
        ObservedPositions::Samples(samples),
        trace,
        valuations,
        ctx,
    )
}

/// The aggregate window follows the clause's selected position or timestamp profile.
#[implements("FR-194-AC-2", "FR-194-AC-14")]
fn aggregate_window_trace(
    clause: &CheckedTemporalClauseNode,
    trace: &TimestampedTrace,
    ctx: &EvalContext<'_>,
) -> Result<WindowTrace, LetterStop> {
    if clause.clause().profile() == TemporalProfile::EventPositionFalseExtension {
        Ok(WindowTrace::positions(
            u64::try_from(trace.len()).unwrap_or(u64::MAX),
        ))
    } else {
        trace.timed_window_trace(ctx)
    }
}

/// The refusal of a run whose window trace cannot be built.
fn window_trace_refusal(stop: LetterStop) -> TemporalRefusal {
    match stop {
        LetterStop::Window(refusal) => TemporalRefusal::Window(refusal),
        LetterStop::Incomplete(record) => TemporalRefusal::Stopped(record),
        LetterStop::Fault(fault) => TemporalRefusal::Fault(fault),
        _ => TemporalRefusal::Fault(InternalFault::new(
            "temporal.observed",
            "window-trace-stopped",
        )),
    }
}

#[implements("FR-194-AC-2", "FR-194-AC-3")]
fn evaluate_window_over(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    ctx: &mut EvalContext<'_>,
) -> ObservedWindowRun {
    let mut letters = ObservedLetters {
        package,
        clause,
        positions,
        empty: ObjectEnvironment::default(),
        trace: TemporalTrace::Finite {
            len: u64::try_from(trace.len()).unwrap_or(u64::MAX),
        },
        stopped: None,
        undefined: None,
        absent: valuations.absent,
        max_window_values: valuations.max_window_values,
        classes: valuations.classes.to_vec(),
        _classes_lease: None,
        classes_stop: None,
        silent_from: valuations.silent_from,
        fixed: BTreeMap::new(),
        active: None,
        windows: None,
        activated: false,
    };
    // A window aggregate is read as an atom of its own (FR-194 "Evaluation"):
    // a clause that holds one reads its duration window against the stamps of
    // the admitted trace.
    let evaluator_clause = clause.clause();
    let aggregated = evaluator_clause
        .formula()
        .nodes()
        .iter()
        .any(|node| matches!(node, FormulaNode::Aggregate));
    if aggregated {
        match aggregate_window_trace(clause, trace, &*ctx) {
            Ok(windows) => letters.windows = Some(windows),
            Err(stop) => {
                return ObservedWindowRun {
                    result: Err(window_trace_refusal(stop)),
                    stopped: None,
                    undefined: None,
                };
            }
        }
    }
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let facts = match positions {
        ObservedPositions::Tape { .. } | ObservedPositions::Samples(_) => {
            ClauseFacts::of_checked_letters(clause.clause(), bounds, storage)
        }
        ObservedPositions::Objects { .. } | ObservedPositions::ObjectTape { .. } => {
            ClauseFacts::of_checked(clause.clause(), bounds, storage)
        }
    };
    let facts = match facts {
        Ok(facts) => facts,
        Err(stop) => {
            return ObservedWindowRun {
                result: Err(super::visit::refusal(&*ctx, stop)),
                stopped: None,
                undefined: None,
            };
        }
    };
    let probe_holds = ctx.finite_window_probe().is_some()
        && matches!(
            evaluator_clause.formula().nodes(),
            [FormulaNode::Unary { .. }, FormulaNode::Holds]
        );
    let result = super::finite_window::evaluate_finite_window_with_probe(
        &facts,
        trace,
        &mut letters,
        ctx,
        probe_holds,
    )
    .map(|evaluation| super::finite_window::WindowEvaluationView::Owned(Box::new(evaluation)));
    // As `evaluate_observed`: a refusal the result passed over is dropped.
    let stopped = match (letters.stopped, &result) {
        (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
        (stopped, _) => stopped,
    };
    ObservedWindowRun {
        result,
        stopped,
        undefined: letters.undefined,
    }
}

/// FR-820: [`evaluate_positions_finite_window`] carried across a trace that
/// grows. The state reads only the positions an open activation can still
/// read ([`WindowState`](super::finite_window::WindowState)), so each step's work is bounded by them, and its
/// report equals the batch report over the prefix.
#[derive(Clone, Debug, Default)]
pub struct CarriedWindow {
    provisional: bool,
    state: Option<super::finite_window::WindowState>,
    resume: Option<super::WindowProgressState>,
    /// The first undefined reading of each earlier evaluation: a summarized
    /// activation is not read again, so the reading an `Undefined` verdict
    /// names may come from an earlier step.
    undefined: Option<FirstUndefined>,
    monitor: Option<WindowMonitor>,
    observed_root: Option<super::finite_window::ObservedRootProgress>,
    track_observed_root: bool,
    observed_breaches: Vec<ObservedWindowBreach>,
}

/// Monitor-only progress of independent activations in a finite-window trace.
#[derive(Clone, Debug, Default)]
pub struct WindowMonitor {
    scan: super::finite_window::MonitorWindows,
    found: Vec<ObservedWindowBreach>,
}

/// A definite breach newly found by a finite-window monitor evaluation.
#[derive(Clone, Debug)]
pub enum ObservedWindowBreach {
    /// A false activation at its absolute observation position.
    Violated(u64),
    /// An undefined reading at its absolute observation position.
    Undefined(FirstUndefined),
}

impl WindowMonitor {
    /// Whether the current reading can admit no further breach.
    pub fn finished(&self) -> bool {
        self.scan.finished()
    }

    /// The earliest position this scanner can still read for a future breach.
    pub fn position_base(&self) -> usize {
        self.scan.position_base()
    }

    /// Return the breaches the last reading found.
    pub fn take_breaches(&mut self) -> Vec<ObservedWindowBreach> {
        std::mem::take(&mut self.found)
    }

    /// The carried scan without its transient publication queue.
    pub fn state(&self) -> Result<serde_json::Value, serde_json::Error> {
        serde_json::to_value(&self.scan)
    }

    /// Decode the carried scan. The caller validates it against the positions.
    pub fn from_state(value: serde_json::Value, positions: usize) -> Option<Self> {
        let scan: super::finite_window::MonitorWindows = serde_json::from_value(value).ok()?;
        scan.fits(positions).then_some(Self {
            scan,
            found: Vec::new(),
        })
    }
}

impl CarriedWindow {
    /// Fork an unpublished reading for a canonical listing. Its owner must
    /// discard it on any prefix edit, progress change, refusal or rollback.
    /// This copy is never used to assert progress or write a checkpoint.
    #[implements("FR-643-AC-29")]
    pub fn provisional_copy(&self) -> Self {
        Self {
            provisional: true,
            ..self.clone()
        }
    }

    /// Length of the derived prefix safe to extend under the same assertion.
    #[implements("FR-643-AC-29")]
    pub fn provisional_len(&self) -> Option<usize> {
        self.state
            .as_ref()?
            .preview_len()
            .filter(|_| self.provisional && self.undefined.is_none())
    }

    /// Save the observed root in the existing progress and position-stream
    /// carriers. A typed undefined atom is recovered from its retained sample.
    pub fn observed_checkpoint(&self) -> Option<(super::WindowProgressState, Vec<u8>)> {
        self.observed_root.as_ref()?.checkpoint()
    }

    /// Restore the observed root from the admitted progress and stream carriers.
    pub fn restore_observed_checkpoint(
        &mut self,
        summary: super::WindowProgressState,
        mut stream: super::ClauseStream,
        positions: usize,
        undefined: Option<FirstUndefined>,
    ) -> bool {
        if stream.stopped() != undefined.as_ref().map(|reading| reading.position.index()) {
            return false;
        }
        if let Some(reading) = undefined.as_ref() {
            stream.restore_stop(
                Some(UndefinedEvaluation {
                    at: reading.position,
                    cause: reading.cause.clone(),
                }),
                None,
            );
        }
        self.observed_root =
            super::finite_window::ObservedRootProgress::resume(summary, stream, positions);
        self.undefined = undefined;
        self.observed_root.is_some()
    }

    /// Keep independent breach positions of the observed-position root.
    pub fn track_observed_root(&mut self) {
        self.track_observed_root = true;
    }

    /// Take observed root breaches admitted by the last reading.
    pub fn take_observed_breaches(&mut self) -> Vec<ObservedWindowBreach> {
        std::mem::take(&mut self.observed_breaches)
    }

    fn evaluate_observed_root(
        &mut self,
        package: &CheckedPackage,
        clause: &CheckedTemporalClauseNode,
        positions: ObservedPositions<'_>,
        trace: &TimestampedTrace,
        atom: FormulaNodeId,
        ctx: &mut EvalContext<'_>,
    ) -> ObservedWindowRun {
        let classes = checked_atom_classes(clause, ctx);
        let mut letters = ObservedLetters {
            package,
            clause,
            positions,
            empty: ObjectEnvironment::default(),
            trace: TemporalTrace::Finite {
                len: u64::try_from(trace.observed()).unwrap_or(u64::MAX),
            },
            stopped: None,
            undefined: None,
            absent: &[],
            max_window_values: DEFAULT_MAX_WINDOW_VALUES,
            classes: classes.values,
            _classes_lease: classes.lease,
            classes_stop: classes.stop,
            silent_from: None,
            fixed: BTreeMap::new(),
            active: None,
            windows: None,
            activated: false,
        };
        let result = (|| {
            let mut carried = match &self.observed_root {
                Some(carried) => carried.clone(),
                None => super::finite_window::ObservedRootProgress::open(clause.clause(), ctx)?,
            };
            let (evaluation, breaches) = carried.evaluate(
                clause.clause(),
                atom,
                trace,
                &mut letters,
                self.track_observed_root,
                ctx,
            )?;
            if self.track_observed_root
                && evaluation.premises.assessment == super::Assessment::Completed
            {
                self.observed_breaches
                    .extend(breaches.into_iter().map(ObservedWindowBreach::Violated));
                if let Some(undefined) = letters.undefined.as_ref() {
                    self.observed_breaches
                        .push(ObservedWindowBreach::Undefined(undefined.clone()));
                }
                self.observed_root = Some(carried);
            }
            Ok(super::WindowEvaluationView::Owned(Box::new(evaluation)))
        })();
        if let Some(undefined) = letters.undefined.as_ref() {
            self.undefined.get_or_insert_with(|| undefined.clone());
        }
        ObservedWindowRun {
            stopped: if result.is_ok() {
                None
            } else {
                letters.stopped
            },
            undefined: self.undefined.clone(),
            result,
        }
    }

    /// Return a compact primary reading, if its frozen activations are all quiet.
    /// An empty cache has no summary.
    pub fn progress_state(&self) -> Option<Option<super::WindowProgressState>> {
        if self.undefined.is_some() {
            return None;
        }
        match &self.state {
            Some(state) => state.progress_state().map(Some),
            None => Some(self.resume.clone()),
        }
    }

    /// Supply the quiet prefix for the next evaluation's retained suffix.
    pub fn restore_progress(&mut self, saved: Option<super::WindowProgressState>) {
        self.resume = saved;
    }

    /// The first observation the finite-window evaluator can still need.
    pub fn position_base(&self) -> usize {
        if let Some(observed) = &self.observed_root {
            observed.position_base().unwrap_or(0)
        } else {
            self.state
                .as_ref()
                .map_or(0, super::finite_window::WindowState::position_base)
        }
    }
    /// Attach or recover the monitor scan for this reading only.
    pub fn replace_monitor(&mut self, monitor: Option<WindowMonitor>) -> Option<WindowMonitor> {
        std::mem::replace(&mut self.monitor, monitor)
    }
    /// The number of positions the carried evaluation holds (identities and
    /// stamps, no value).
    pub fn held(&self) -> usize {
        self.state
            .as_ref()
            .map_or(0, super::finite_window::WindowState::retained)
    }

    /// [`evaluate_positions_finite_window`] over `trace`, the batch-admitted
    /// trace of the prefix, reading only what the carried state has not
    /// summarized. The observations of `trace` past those admitted earlier
    /// are admitted; its silent samples are read as FR-504 reads them. A run
    /// a condition stopped leaves the state as it was, so the next step reads
    /// the stop again as the batch run does.
    #[implements("FR-194-AC-2", "FR-194-AC-3", "FR-820-AC-1")]
    pub fn evaluate(
        &mut self,
        package: &CheckedPackage,
        clause: &CheckedTemporalClauseNode,
        positions: ObservedPositions<'_>,
        trace: &TimestampedTrace,
        valuations: WindowValuations<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> ObservedWindowRun {
        if let Some(atom) = super::observed_root_atom(clause.clause()) {
            return self.evaluate_observed_root(package, clause, positions, trace, atom, ctx);
        }
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        let facts = match positions {
            ObservedPositions::Tape { .. } => {
                ClauseFacts::of_checked_letters(clause.clause(), bounds, storage)
            }
            ObservedPositions::Objects { .. }
            | ObservedPositions::ObjectTape { .. }
            | ObservedPositions::Samples(_) => {
                ClauseFacts::of_checked(clause.clause(), bounds, storage)
            }
        };
        let facts = match facts {
            Ok(facts) => facts,
            Err(stop) => {
                return ObservedWindowRun {
                    result: Err(super::visit::refusal(&*ctx, stop)),
                    stopped: None,
                    undefined: None,
                };
            }
        };
        let mut state = match self.state.clone() {
            Some(state) => state,
            None => match super::finite_window::WindowState::open(
                &facts,
                trace.clause_identity().to_owned(),
                trace.clock().to_owned(),
            ) {
                Ok(state) if self.resume.is_some() => state
                    .resume_progress(self.resume.take().expect("the carried prefix is present")),
                Ok(state) if trace.position_base() > 0 => {
                    state.resume_suffix(trace.position_base(), trace.origin_stamp())
                }
                Ok(state) => state,
                Err(refusal) => {
                    return ObservedWindowRun {
                        result: Err(refusal),
                        stopped: None,
                        undefined: None,
                    };
                }
            },
        };
        let observed = trace.observed().min(trace.len());
        let available = trace.position_base();
        let stable = if self.provisional
            && clause.clause().aggregates().is_empty()
            && state.preview_append(&facts, trace)
        {
            Some(state.len())
        } else {
            None
        };
        for position in trace
            .positions()
            .get(state.len().saturating_sub(available)..observed.saturating_sub(available))
            .unwrap_or(&[])
        {
            state.admit(position.clone());
        }
        let admitted = state.clone();
        let silent = trace
            .positions()
            .get(observed.saturating_sub(available)..)
            .unwrap_or(&[]);
        let mut letters = ObservedLetters {
            package,
            clause,
            positions,
            empty: ObjectEnvironment::default(),
            trace: TemporalTrace::Finite {
                len: u64::try_from(trace.len()).unwrap_or(u64::MAX),
            },
            stopped: None,
            undefined: None,
            absent: valuations.absent,
            max_window_values: valuations.max_window_values,
            classes: valuations.classes.to_vec(),
            _classes_lease: None,
            classes_stop: None,
            silent_from: valuations.silent_from,
            fixed: BTreeMap::new(),
            active: None,
            windows: None,
            activated: false,
        };
        // FR-194 "Evaluation": a window aggregate reads the stamps of the
        // admitted trace, so a carried run reads the contents the one-shot
        // run reads.
        let evaluator_clause = clause.clause();
        if evaluator_clause
            .formula()
            .nodes()
            .iter()
            .any(|node| matches!(node, FormulaNode::Aggregate))
        {
            match aggregate_window_trace(clause, trace, &*ctx) {
                Ok(windows) => letters.windows = Some(windows),
                Err(stop) => {
                    return ObservedWindowRun {
                        result: Err(window_trace_refusal(stop)),
                        stopped: None,
                        undefined: None,
                    };
                }
            }
        }
        let mut result = state.evaluate(
            &facts,
            silent,
            *trace.progress(),
            *trace.asserted(),
            &mut letters,
            ctx,
        );
        if result.is_ok() && letters.stopped.is_none() {
            if let Some(monitor) = &mut self.monitor {
                use super::finite_window::{WindowBreach, WindowBreachReading};
                let primary_undefined = letters.undefined.take();
                match monitor.scan.check(&facts, trace, &mut letters, ctx, stable) {
                    Ok(WindowBreachReading::Found(found)) => {
                        for breach in found {
                            match breach {
                                WindowBreach::False(at) => {
                                    monitor.found.push(ObservedWindowBreach::Violated(at));
                                }
                                WindowBreach::Undefined(undefined, atom, guard) => {
                                    let locus = atom
                                        .map(ObservedLocus::Atom)
                                        .or_else(|| guard.then_some(ObservedLocus::Activation))
                                        .or_else(|| {
                                            letters
                                                .undefined
                                                .as_ref()
                                                .filter(|reading| reading.position == undefined.at)
                                                .map(|reading| reading.locus.clone())
                                        });
                                    if let Some(locus) = locus {
                                        monitor.found.push(ObservedWindowBreach::Undefined(
                                            FirstUndefined {
                                                locus,
                                                position: undefined.at,
                                                cause: undefined.cause,
                                            },
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    Ok(WindowBreachReading::Stopped(stopped)) => {
                        result = Ok(super::finite_window::WindowEvaluationView::Owned(stopped));
                    }
                    Err(refusal) => result = Err(refusal),
                }
                letters.undefined = primary_undefined;
            }
        }
        let stopped = match (letters.stopped, &result) {
            (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
            (stopped, _) => stopped,
        };
        let earlier = self.undefined.clone();
        let undefined = match (&result, letters.undefined, earlier) {
            (Ok(evaluation), fresh, earlier)
                if let super::finite_window::WindowVerdict::Undefined(named) =
                    &evaluation.verdict =>
            {
                [fresh, earlier]
                    .into_iter()
                    .flatten()
                    .find(|first| first.position == named.at)
            }
            (_, fresh, _) => fresh,
        };
        if result.is_err() {
            // The state is unchanged but for the positions admitted, which the
            // next step evaluates with the ones it adds.
            self.state = Some(state);
        } else if stopped.is_some() {
            self.state = Some(admitted);
        } else {
            if let Some(first) = &undefined {
                let earliest = self
                    .undefined
                    .as_ref()
                    .is_none_or(|carried| first.position < carried.position);
                if earliest {
                    self.undefined = Some(first.clone());
                }
            }
            self.state = Some(state);
        }
        ObservedWindowRun {
            result,
            stopped,
            undefined,
        }
    }
}

/// The fault codes of a `holds` condition: a failed call and a non-Boolean
/// completion. A refusal is a refused condition, not a fault.
const HOLDS_CODES: [&str; 2] = ["holds-condition-call-failed", "holds-condition-boolean"];

/// The fault codes of an `on each` guard, as [`HOLDS_CODES`].
const ACTIVATION_CODES: [&str; 2] = [
    "activation-condition-call-failed",
    "activation-condition-boolean",
];

/// Keep the first undefined reading at the earliest position read, the
/// position the evaluator reports (ADR-018 UE-1).
fn keep_first_undefined(
    undefined: &mut Option<FirstUndefined>,
    locus: impl FnOnce() -> ObservedLocus,
    position: TemporalPosition,
    cause: &UndefinedCause,
) {
    if undefined
        .as_ref()
        .is_none_or(|first| position.index() < first.position.index())
    {
        *undefined = Some(FirstUndefined {
            locus: locus(),
            position,
            cause: cause.clone(),
        });
    }
}

/// The represented slot position `index` of `trace` reads: a lasso wraps past
/// its last represented position into the loop. `None` for an empty loop,
/// which the evaluator refuses before it reads a letter.
fn represented_slot(trace: TemporalTrace, index: u64) -> Option<usize> {
    let slot = match trace {
        TemporalTrace::Finite { .. } => Some(index),
        TemporalTrace::Lasso { prefix, loop_len } => {
            if index < prefix {
                Some(index)
            } else {
                (index - prefix)
                    .checked_rem(loop_len)
                    .and_then(|offset| prefix.checked_add(offset))
            }
        }
    };
    slot.and_then(|slot| usize::try_from(slot).ok())
}

pub(super) struct ObservedLetters<'a> {
    /// Whether a guard admitted any represented activation.
    activated: bool,
    package: &'a CheckedPackage,
    clause: &'a CheckedTemporalClauseNode,
    positions: ObservedPositions<'a>,
    /// The environment a sample position reads: it holds no object.
    empty: ObjectEnvironment,
    trace: TemporalTrace,
    stopped: Option<HoldsStop>,
    /// The first undefined reading (the evaluator reports its position and
    /// cause, not its locus).
    undefined: Option<FirstUndefined>,
    /// The `(position, atom node)` valuations the finite-window input names
    /// as absent from the admitted observation (FSpec FR-160).
    absent: &'a [(u64, u64)],
    /// The run's bound on values retained by one aggregate window.
    max_window_values: u64,
    /// Each node's atom class (empty: every node is its own atom).
    classes: Vec<usize>,
    /// Storage charged for checked identity classes.
    _classes_lease: Option<StorageLease>,
    /// Preparation stop reported before the first position is evaluated.
    classes_stop: Option<LetterStop>,
    /// The first silent sample, where every `holds` atom reads false.
    silent_from: Option<u64>,
    /// The capture values of each activation, by its position, fixed once
    /// when the activation was read (FR-860).
    fixed: BTreeMap<u64, Vec<Value>>,
    /// The activation whose captures a `holds` atom reads.
    active: Option<u64>,
    /// The time stamps of a timestamped trace, which a window aggregate over
    /// record samples reads its duration window against (FR-194 "Evaluation").
    windows: Option<WindowTrace>,
}

/// The checked condition identity shared by repeated `holds` nodes. Other
/// formula nodes remain distinct because they do not denote condition reads.
#[implements("FR-328-AC-1")]
#[must_use = "the class map holds evaluator-accounted storage for its lifetime"]
pub struct AtomClasses {
    pub(crate) values: Vec<usize>,
    pub(crate) lease: Option<StorageLease>,
    pub(crate) stop: Option<LetterStop>,
}

pub(crate) fn checked_atom_classes_from_ids<'a>(
    formula_nodes: &[FormulaNode],
    checked_ids: impl Iterator<Item = &'a NodeKey>,
    ctx: &mut EvalContext<'_>,
) -> AtomClasses {
    let atom_ids = formula_nodes
        .iter()
        .zip(checked_ids)
        .filter_map(|(node, checked_id)| matches!(node, FormulaNode::Holds).then_some(checked_id));
    checked_atom_classes_with_keys(formula_nodes, atom_ids, ctx)
}

/// The package-read temporal view points repeated formula uses at the one
/// checked node stored in its admitted package. Use the borrowed checked-node
/// references as identity keys so preparation does not copy or re-encode paths.
pub(crate) fn checked_atom_classes_from_checked_ids<'a>(
    formula_nodes: &[FormulaNode],
    checked_ids: impl Iterator<Item = &'a filament_contract_model::CheckedNodeId>,
    ctx: &mut EvalContext<'_>,
) -> AtomClasses {
    checked_atom_classes_with_keys(formula_nodes, checked_ids.map(std::ptr::from_ref), ctx)
}

fn checked_atom_classes_with_keys<K>(
    formula_nodes: &[FormulaNode],
    checked_ids: impl Iterator<Item = K>,
    ctx: &mut EvalContext<'_>,
) -> AtomClasses
where
    K: Copy + Eq + Hash,
{
    let count = formula_nodes.len();
    let retained_bytes = count.checked_mul(std::mem::size_of::<usize>());
    let temporary_entry_bytes = std::mem::size_of::<(Option<K>, usize)>()
        .checked_mul(3)
        .and_then(|bytes| bytes.checked_add(1));
    let temporary_bytes = temporary_entry_bytes.and_then(|bytes| count.checked_mul(bytes));
    let (Some(retained_bytes), Some(temporary_bytes)) = (retained_bytes, temporary_bytes) else {
        return AtomClasses {
            values: Vec::new(),
            lease: None,
            stop: Some(LetterStop::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: usize::MAX,
                },
            )),
        };
    };
    let lease = match ctx
        .pending()
        .reserve(u64::try_from(retained_bytes).unwrap_or(u64::MAX))
    {
        Ok(lease) => lease,
        Err(stop) => {
            let stop = match super::visit::portable(ctx, stop) {
                Ok(record) => LetterStop::Incomplete(record),
                Err(filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes,
                })) => {
                    LetterStop::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                        requested: requested_bytes,
                    })
                }
                Err(_) => LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "checked-atom-classes-storage",
                )),
            };
            return AtomClasses {
                values: Vec::new(),
                lease: None,
                stop: Some(stop),
            };
        }
    };
    let _temporary_lease = match ctx
        .pending()
        .reserve(u64::try_from(temporary_bytes).unwrap_or(u64::MAX))
    {
        Ok(lease) => lease,
        Err(stop) => {
            let stop = match super::visit::portable(ctx, stop) {
                Ok(record) => LetterStop::Incomplete(record),
                Err(filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes,
                })) => {
                    LetterStop::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                        requested: requested_bytes,
                    })
                }
                Err(_) => LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "checked-atom-class-map-storage",
                )),
            };
            return AtomClasses {
                values: Vec::new(),
                lease: Some(lease),
                stop: Some(stop),
            };
        }
    };
    let mut values = Vec::new();
    if values.try_reserve_exact(count).is_err() {
        return AtomClasses {
            values: Vec::new(),
            lease: Some(lease),
            stop: Some(LetterStop::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: retained_bytes,
                },
            )),
        };
    }
    values.resize(count, 0);
    let mut seen = HashMap::<K, usize>::new();
    if seen.try_reserve(count).is_err() {
        return AtomClasses {
            values: Vec::new(),
            lease: Some(lease),
            stop: Some(LetterStop::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: temporary_bytes,
                },
            )),
        };
    }
    let mut checked_ids = checked_ids;
    for index in 0..count {
        if let Err(record) = super::visit::visit(ctx) {
            return AtomClasses {
                values: Vec::new(),
                lease: Some(lease),
                stop: Some(LetterStop::Incomplete(record)),
            };
        }
        let Some(destination) = values.get_mut(index) else {
            return AtomClasses {
                values: Vec::new(),
                lease: Some(lease),
                stop: Some(LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "checked-atom-class-index",
                ))),
            };
        };
        let is_holds = matches!(formula_nodes.get(index), Some(FormulaNode::Holds));
        *destination = if is_holds {
            let Some(checked_id) = checked_ids.next() else {
                return AtomClasses {
                    values: Vec::new(),
                    lease: Some(lease),
                    stop: Some(LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "checked-formula-node-identity-count",
                    ))),
                };
            };
            *seen.entry(checked_id).or_insert(index)
        } else {
            index
        };
    }
    if checked_ids.next().is_some() {
        return AtomClasses {
            values: Vec::new(),
            lease: Some(lease),
            stop: Some(LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "checked-formula-node-identity-count",
            ))),
        };
    }
    AtomClasses {
        values,
        lease: Some(lease),
        stop: None,
    }
}

fn checked_atom_classes(
    clause: &CheckedTemporalClauseNode,
    ctx: &mut EvalContext<'_>,
) -> AtomClasses {
    checked_atom_classes_from_ids(
        clause.clause().formula().nodes(),
        clause.formula_nodes().iter(),
        ctx,
    )
}

impl<'a> ObservedLetters<'a> {
    /// Letters over `positions` of `trace`, reading no silent sample, absent
    /// valuation or atom class.
    pub(super) fn over(
        package: &'a CheckedPackage,
        clause: &'a CheckedTemporalClauseNode,
        positions: ObservedPositions<'a>,
        trace: TemporalTrace,
        ctx: &mut EvalContext<'_>,
    ) -> Self {
        let classes = checked_atom_classes(clause, ctx);
        Self {
            package,
            clause,
            positions,
            empty: ObjectEnvironment::default(),
            trace,
            stopped: None,
            undefined: None,
            absent: &[],
            max_window_values: DEFAULT_MAX_WINDOW_VALUES,
            classes: classes.values,
            _classes_lease: classes.lease,
            classes_stop: classes.stop,
            silent_from: None,
            fixed: BTreeMap::new(),
            active: None,
            windows: None,
            activated: false,
        }
    }

    /// The letter the tape read at `position`, when the positions are a tape
    /// that holds a letter there.
    fn taped(&self, position: TemporalPosition) -> Option<&'a TapeLetter> {
        let (tape, from) = match self.positions {
            ObservedPositions::Tape { tape, .. } => (tape, 0),
            ObservedPositions::ObjectTape { tape, from, .. } => {
                let index = u64::try_from(represented_slot(self.trace, position.index())?).ok()?;
                return tape.letter(index.checked_add(from)?);
            }
            ObservedPositions::Objects { .. } | ObservedPositions::Samples(_) => return None,
        };
        let index = u64::try_from(represented_slot(self.trace, position.index())?).ok()?;
        match tape.entry(index.checked_add(from)?)? {
            TapeEntry::Read(letter) | TapeEntry::Anchored(_, letter) => Some(letter),
            TapeEntry::Held(_) | TapeEntry::Object(_) | TapeEntry::ObjectSlot(_) => None,
        }
    }
}

impl NoteUndefined for ObservedLetters<'_> {
    fn note_undefined(
        &mut self,
        locus: ObservedLocus,
        position: TemporalPosition,
        cause: &UndefinedCause,
    ) {
        self.note(|| locus, position, cause);
    }
}

impl ObservedLetters<'_> {
    /// Keep the first undefined reading at the earliest position read.
    fn note(
        &mut self,
        locus: impl FnOnce() -> ObservedLocus,
        position: TemporalPosition,
        cause: &UndefinedCause,
    ) {
        keep_first_undefined(&mut self.undefined, locus, position, cause);
    }

    /// Whether `position` is a silent sample (FR-504).
    fn is_silent(&self, position: TemporalPosition) -> bool {
        self.silent_from
            .is_some_and(|first| position.index() >= first)
    }

    /// The environment position `position` observes and the value its `over`
    /// parameter takes there: a lasso wraps past its last represented
    /// position into the loop.
    fn subject(
        &self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(&ObjectEnvironment, Value), LetterStop> {
        enum Over<'o> {
            Reference(&'o ObjectReference),
            Sample(&'o Value),
        }
        let slot = represented_slot(self.trace, position.index());
        let found = match self.positions {
            ObservedPositions::Objects { environments, over } => slot
                .and_then(|slot| environments.get(slot))
                .map(|environment| (environment, Over::Reference(over))),
            ObservedPositions::Samples(samples) => slot
                .and_then(|slot| samples.get(slot))
                .map(|sample| (&self.empty, Over::Sample(sample))),
            ObservedPositions::Tape { tape, .. } => slot
                .and_then(|slot| tape.entry(u64::try_from(slot).ok()?))
                .and_then(|entry| match entry {
                    TapeEntry::Held(sample) | TapeEntry::Anchored(sample, _) => {
                        Some((&self.empty, Over::Sample(sample)))
                    }
                    TapeEntry::Read(_) | TapeEntry::Object(_) | TapeEntry::ObjectSlot(_) => None,
                }),
            ObservedPositions::ObjectTape { tape, over, from } => slot
                .and_then(|slot| u64::try_from(slot).ok()?.checked_add(from))
                .and_then(|slot| tape.object(slot))
                .map(|environment| (environment, Over::Reference(over))),
        };
        let (environment, over) = found.ok_or_else(|| {
            LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "position-has-an-environment",
            ))
        })?;
        let over = match over {
            Over::Reference(reference) => Value::Reference(reference.clone()),
            Over::Sample(sample) => copy_value(ctx, sample)?,
        };
        Ok((environment, over))
    }

    /// The reading of a condition's S6a `evaluation`; the fault codes name
    /// the condition (`HOLDS_CODES`, `ACTIVATION_CODES`). A refusal or a
    /// failed call is kept whole in `stopped` and ends the run.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn reading(
        ctx: &EvalContext<'_>,
        stopped: &mut Option<HoldsStop>,
        position: TemporalPosition,
        evaluation: Result<Evaluation, CallFailure>,
        [failed, boolean]: [&'static str; 2],
    ) -> Result<AtomReading, LetterStop> {
        let stop =
            |code: &'static str| LetterStop::Fault(InternalFault::new("temporal.observed", code));
        let evaluation = match evaluation {
            Ok(evaluation) => evaluation,
            Err(failure) => {
                if let Some(stop) = super::letters::call_stop(ctx, &failure) {
                    return Err(stop);
                }
                *stopped = Some(HoldsStop::Failed(failure));
                return Err(stop(failed));
            }
        };
        match classify(ctx, evaluation) {
            Classified::Completed(Value::Boolean(true)) => Ok(AtomReading::True),
            Classified::Completed(Value::Boolean(false)) => Ok(AtomReading::False),
            Classified::Completed(_) => Err(stop(boolean)),
            Classified::Undefined(cause) => Ok(AtomReading::Undefined(cause)),
            Classified::Stopped(record) => Err(LetterStop::Incomplete(record)),
            Classified::FamilyIncomplete(cause) => Err(LetterStop::FamilyIncomplete(cause)),
            Classified::Native(native) => Err(native),
            Classified::Refused(evaluation) => {
                *stopped = Some(HoldsStop::Refused {
                    at: position,
                    evaluation,
                });
                Err(LetterStop::Refused)
            }
        }
    }
}

impl TemporalLetters for ObservedLetters<'_> {
    #[implements("FSpec-FR-370-AC-23")]
    fn begin_position(
        &mut self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(), LetterStop> {
        if let Some(stop) = self.classes_stop.take() {
            return Err(stop);
        }
        // The tape caches only letters that already passed admission. Silent
        // extension positions carry no live observation.
        if self.is_silent(position) || self.taped(position).is_some() {
            return Ok(());
        }
        let slot = || represented_slot(self.trace, position.index());
        let objects = match self.positions {
            ObservedPositions::Objects { environments, .. } => {
                slot().and_then(|slot| environments.get(slot))
            }
            ObservedPositions::ObjectTape { tape, from, .. } => slot()
                .and_then(|slot| u64::try_from(slot).ok()?.checked_add(from))
                .and_then(|slot| tape.object(slot)),
            ObservedPositions::Samples(_) | ObservedPositions::Tape { .. } => return Ok(()),
        }
        .ok_or_else(|| InternalFault::new("temporal.observed", "position-has-an-environment"))?;
        let claim = filament_semantic_value::provenance::OccurrenceKey::new(
            self.clause.identity().clone(),
            self.clause.claim().clone(),
        );
        check_position_population(
            self.package,
            self.clause.clause(),
            self.clause.identity(),
            Some(&claim),
            objects,
            position,
            &mut self.stopped,
            ctx,
        )
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        if self.is_silent(position) {
            return Ok(AtomReading::False);
        }
        if let Some(letter) = self.taped(position) {
            return letter
                .atom(atom.index())
                .map(TapeReading::reading)
                .ok_or_else(|| {
                    LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "tape-letter-reads-every-atom",
                    ))
                });
        }
        if self.windows.is_some() && self.clause.aggregates().contains_key(&atom.index()) {
            // The window dispatches the context for each position it visits.
            let mut visit = |_ctx: &mut EvalContext<'_>| Ok(());
            return match self.read_aggregate(atom, position, ctx, &mut visit)? {
                Valuation::True => Ok(AtomReading::True),
                Valuation::False => Ok(AtomReading::False),
                Valuation::Undefined(cause) => Ok(AtomReading::Undefined(cause)),
                Valuation::Missing => Err(LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "aggregate-sample-is-present",
                ))),
            };
        }
        let (objects, over) = self.subject(position, &*ctx)?;
        let captures = self.active_captures()?;
        let named = crate::value::HoldsAtom::of_source(self.clause, atom).ok_or_else(|| {
            LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "atom-is-a-formula-use",
            ))
        })?;
        let claim = filament_semantic_value::provenance::OccurrenceKey::new(
            self.clause.identity().clone(),
            self.clause.claim().clone(),
        );
        let evaluation = crate::value::evaluate_holds_at_claim(
            self.package,
            &named,
            over,
            captures,
            objects,
            ctx,
            &claim,
        );
        let reading = Self::reading(&*ctx, &mut self.stopped, position, evaluation, HOLDS_CODES)?;
        if let AtomReading::Undefined(cause) = &reading {
            self.note(|| ObservedLocus::Atom(atom), position, cause);
        }
        Ok(reading)
    }

    fn valuation_with_window_visits(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
        visit: &mut dyn FnMut(&mut EvalContext<'_>) -> Result<(), LetterStop>,
    ) -> Result<Valuation, LetterStop> {
        if self.windows.is_some()
            && self.clause.aggregates().contains_key(&atom.index())
            && !self.is_silent(position)
            && self.taped(position).is_none()
        {
            // FR-501 "Verdicts": an aggregate is an atom, so a valuation
            // absent from the admitted observation is `MissingValuation`.
            let absent = u64::try_from(atom.index())
                .is_ok_and(|atom| self.absent.contains(&(position.index(), atom)));
            if absent {
                return Ok(Valuation::Missing);
            }
            return self.read_aggregate(atom, position, ctx, visit);
        }
        self.valuation(atom, position, ctx)
    }

    fn aggregate_lag(&self, atom: FormulaNodeId) -> Option<i128> {
        let checked = self.clause.clause().aggregates().get(&atom.index())?;
        let AggregateWindow::Duration(window) = &checked.window() else {
            return None;
        };
        let lower = &window.lower();
        // A bound that does not convert reads as 0, the latest window end:
        // the most conservative reading, never a window taken as complete.
        Some(super::numbers::lag_ceiling(lower.numerator(), lower.denominator()).unwrap_or(0))
    }

    fn valuation(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Valuation, LetterStop> {
        let key = u64::try_from(atom.index())
            .map(|atom| (position.index(), atom))
            .map_err(|_| {
                LetterStop::Fault(InternalFault::new("temporal.observed", "atom-in-u64"))
            })?;
        if self.absent.contains(&key) {
            return Ok(Valuation::Missing);
        }
        self.atom(atom, position, ctx).map(Valuation::from)
    }

    fn atom_class(&self, atom: FormulaNodeId) -> usize {
        self.classes
            .get(atom.index())
            .copied()
            .unwrap_or(atom.index())
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let reading = if let Some(letter) = self.taped(position) {
            match letter.activation() {
                Some(true) => Ok(AtomReading::True),
                Some(false) => Ok(AtomReading::False),
                None => Err(LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "tape-letter-reads-the-guard",
                ))),
            }?
        } else {
            let (objects, over) = self.subject(position, &*ctx)?;
            let claim = filament_semantic_value::provenance::OccurrenceKey::new(
                self.clause.identity().clone(),
                self.clause.claim().clone(),
            );
            let evaluation = crate::value::evaluate_guard_at_claim(
                self.package,
                self.clause.identity(),
                over,
                objects,
                ctx,
                &claim,
            );
            Self::reading(
                &*ctx,
                &mut self.stopped,
                position,
                evaluation,
                ACTIVATION_CODES,
            )?
        };
        self.activated |= matches!(reading, AtomReading::True);
        if let AtomReading::Undefined(cause) = &reading {
            self.note(|| ObservedLocus::Activation, position, cause);
        }
        Ok(reading)
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, LetterStop> {
        if matches!(self.clause.clause().activation(), Activation::Origin)
            && self.fixed.contains_key(&position.index())
        {
            return Ok(CaptureReading::Fixed);
        }
        if let Some(letter) = self.taped(position) {
            return if letter.captures() {
                self.fix_taped_captures(position, ctx)
            } else {
                Err(LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "tape-letter-reads-the-captures",
                )))
            };
        }
        self.fix_captures(position, ctx)
    }

    fn reads_captures(&self, atom: FormulaNodeId) -> bool {
        self.clause.atom_reads_captures(
            filament_checked::model::temporal::FormulaNodeId::from_arena_index(atom.index()),
        )
    }

    fn select_activation(&mut self, activation: TemporalPosition) -> Result<(), LetterStop> {
        if !self.fixed.contains_key(&activation.index()) {
            return Err(LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "selected-activation-fixed-its-captures",
            )));
        }
        self.active = Some(activation.index());
        Ok(())
    }
}

impl ObservedLetters<'_> {
    /// FR-194 "Evaluation": the window aggregate atom `atom` at `position`,
    /// its window read over the record samples, `visit` charged once for each
    /// window position (FR-194 "Evaluation", work).
    #[implements("FR-194-AC-3")]
    fn read_aggregate(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
        visit: &mut dyn FnMut(&mut EvalContext<'_>) -> Result<(), LetterStop>,
    ) -> Result<Valuation, LetterStop> {
        let stop =
            |code: &'static str| LetterStop::Fault(InternalFault::new("temporal.observed", code));
        let (Some(windows), Some(samples)) = (
            self.windows.as_ref(),
            match self.positions {
                ObservedPositions::Samples(samples) => {
                    Some(observed_aggregate::Held::Listed(samples))
                }
                ObservedPositions::Tape { tape, .. } => Some(observed_aggregate::Held::Tape(tape)),
                ObservedPositions::Objects { .. } | ObservedPositions::ObjectTape { .. } => None,
            },
        ) else {
            return Err(stop("aggregate-reads-samples-with-a-stamped-trace"));
        };
        let expressions = self
            .clause
            .aggregates()
            .get(&atom.index())
            .map(|conditions| conditions.read())
            .ok_or_else(|| stop("atom-is-an-aggregate"))?;
        let checked = self
            .clause
            .clause()
            .aggregates()
            .get(&atom.index())
            .ok_or_else(|| stop("aggregate-term-retained"))?;
        let sample = usize::try_from(position.index())
            .ok()
            .and_then(|slot| samples.get(slot))
            .ok_or_else(|| stop("position-has-a-sample"))?;
        let captures = copy_values(&*ctx, self.active_captures()?)?;
        let mut bindings = vec![copy_value(&*ctx, sample)?];
        if self.clause.clause().trigger().is_some() {
            bindings.push(copy_value(&*ctx, sample)?);
        }
        bindings.extend(copy_values(&*ctx, &captures)?);
        let mut refused = None;
        let reading = observed_aggregate::read(
            self.package,
            expressions.threshold,
            bindings,
            &mut refused,
            ctx,
        );
        let threshold = match reading {
            Ok(observed_aggregate::Reading::Defined(value)) => {
                observed_aggregate::magnitude(&*ctx, value)?
            }
            Ok(observed_aggregate::Reading::Undefined(cause)) => {
                self.note(|| ObservedLocus::Atom(atom), position, &cause);
                return Ok(Valuation::Undefined(cause));
            }
            Err(LetterStop::Refused) => return Err(self.refuse(refused, position)),
            Err(other) => return Err(other),
        };
        let aggregate = AggregateAtom::of_checked(checked, threshold, ctx.bounds(), ctx.builder())
            .map_err(|error| match error {
                TermError::Stopped(stop) => LetterStop::of_kernel(&*ctx, stop),
                TermError::Refused(_) => stop("checked-aggregate-term-is-valid"),
            })?;
        let mut source = observed_aggregate::SampleWindowSource {
            package: self.package,
            expressions,
            samples,
            trigger: self.clause.clause().trigger().is_some(),
            captures: &captures,
            refused: None,
            absent: self.absent,
            atom: u64::try_from(atom.index()).map_err(|_| stop("atom-in-u64"))?,
        };
        let valuation = aggregate.evaluate_valuation_with_visits(
            windows,
            &mut source,
            self.max_window_values,
            position,
            ctx,
            visit,
        );
        match valuation {
            Ok(Valuation::Undefined(cause)) => {
                if !matches!(cause, UndefinedCause::InsufficientData(_)) {
                    self.note(|| ObservedLocus::Atom(atom), position, &cause);
                }
                Ok(Valuation::Undefined(cause))
            }
            Ok(other) => Ok(other),
            Err(LetterStop::Refused) => Err(self.refuse(source.refused.take(), position)),
            Err(other) => Err(other),
        }
    }

    /// Keep a refused aggregate expression whole, as a refused `holds`
    /// condition is, and stop the run there.
    fn refuse(&mut self, evaluation: Option<Evaluation>, position: TemporalPosition) -> LetterStop {
        if let Some(evaluation) = evaluation {
            self.stopped = Some(HoldsStop::Refused {
                at: position,
                evaluation,
            });
        }
        LetterStop::Refused
    }

    /// The captures a `holds` atom reads: those of the selected activation
    /// (FR-860), none for a clause that declares no capture.
    fn active_captures(&self) -> Result<&[Value], LetterStop> {
        if self.clause.clause().captures().iter().next().is_none() {
            return Ok(&[]);
        }
        self.active
            .and_then(|active| self.fixed.get(&active))
            .map(Vec::as_slice)
            .ok_or_else(|| {
                LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "holds-atom-reads-its-activation-captures",
                ))
            })
    }

    /// Fix the captures of the activation at `position` from the tape, whose
    /// letter there was read with them, so the activation can be selected and
    /// a position the tape holds by value reads them. A tape without capture
    /// values belongs to a clause whose atoms read none.
    #[implements("FR-860-AC-5")]
    fn fix_taped_captures(
        &mut self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<CaptureReading, LetterStop> {
        if let ObservedPositions::Tape { captures, .. } = self.positions {
            if !captures.is_empty() {
                let values = captures
                    .iter()
                    .map(|value| copy_value(ctx, value))
                    .collect::<Result<Vec<_>, _>>()?;
                self.fixed.insert(position.index(), values);
                self.active = Some(position.index());
            }
        }
        Ok(CaptureReading::Fixed)
    }

    /// FR-337 "Capture observation": the clause's captures at `position`, in
    /// source order, each through the clause evaluator with the `over`
    /// parameter and the trigger binder both `over` and each earlier capture
    /// bound to its value.
    fn fix_captures(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, LetterStop> {
        let clause = self.clause.clause();
        if clause.captures().iter().next().is_none() {
            return Ok(CaptureReading::Fixed);
        }
        let (objects, over) = self.subject(position, &*ctx)?;
        let binders = 1 + usize::from(clause.trigger().is_some());
        let mut values: Vec<Value> = Vec::new();
        for (index, (name, _)) in clause.captures().iter().enumerate() {
            let (body, slots) = self
                .clause
                .captures()
                .get(index)
                .map(|(body, slots)| (body.root(), *slots))
                .ok_or_else(|| {
                    LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "clause-has-its-typed-captures",
                    ))
                })?;
            let mut arguments = Vec::with_capacity(binders + values.len());
            for _ in 0..binders {
                arguments.push(copy_value(&*ctx, &over)?);
            }
            for value in &values {
                arguments.push(copy_value(&*ctx, value)?);
            }
            let evaluation = evaluate_capture(
                self.package,
                &Capture { body, slots },
                objects,
                arguments,
                None,
                ctx,
            )
            .map_err(LetterStop::Fault)?;
            if let FamilyOutcome::Evaluated(Outcome::Completed(value)) = &evaluation.outcome {
                values.push(copy_value(&*ctx, value)?);
                continue;
            }
            return match Self::reading(
                &*ctx,
                &mut self.stopped,
                position,
                Ok(evaluation),
                CAPTURE_CODES,
            )? {
                AtomReading::Undefined(cause) => {
                    self.note(|| ObservedLocus::Capture(name.to_owned()), position, &cause);
                    Ok(CaptureReading::Undefined {
                        capture: name.to_owned(),
                        cause,
                    })
                }
                AtomReading::True | AtomReading::False => Err(LetterStop::Fault(
                    InternalFault::new("temporal.observed", CAPTURE_CODES[1]),
                )),
            };
        }
        self.fixed.insert(position.index(), values);
        self.active = Some(position.index());
        Ok(CaptureReading::Fixed)
    }
}

/// The fault codes of a capture's initializer, as [`HOLDS_CODES`].
const CAPTURE_CODES: [&str; 2] = ["capture-initializer-call-failed", CAPTURE_COMPLETES_VALUE];
const CAPTURE_COMPLETES_VALUE: &str = "capture-initializer-completes-a-value";

/// One capture's initializer as a predicate of the clause evaluator.
struct Capture<'n> {
    body: filament_checked::CheckedNode<'n>,
    slots: usize,
}

impl filament_checked::model::state_graph::StatePredicate for Capture<'_> {
    fn body(&self) -> Option<filament_checked::CheckedNode<'_>> {
        Some(self.body)
    }

    fn slots(&self) -> usize {
        self.slots
    }
}

/// FR-820: what reading one record sample found besides its letter: the
/// condition stop and the first undefined reading there, at the sample's
/// position in the trace.
#[derive(Debug, Default)]
pub struct SampleStop {
    /// The condition stop the reading met.
    pub stopped: Option<HoldsStop>,
    /// The first undefined reading.
    pub undefined: Option<FirstUndefined>,
}

impl SampleStop {
    /// Whether the reading met no stop and no undefined reading.
    pub fn is_empty(&self) -> bool {
        self.stopped.is_none() && self.undefined.is_none()
    }

    fn of(letters: ObservedLetters<'_>, index: u64) -> Self {
        let at = TemporalPosition::new(index);
        Self {
            stopped: letters.stopped.map(|stop| match stop {
                HoldsStop::Refused { evaluation, .. } => HoldsStop::Refused { at, evaluation },
                HoldsStop::RefusedUse {
                    evaluation, slot, ..
                } => HoldsStop::RefusedUse {
                    at,
                    evaluation,
                    slot,
                },
                original @ (HoldsStop::Failed(_)
                | HoldsStop::Use(_)
                | HoldsStop::FailedUse { .. }
                | HoldsStop::UseAt { .. }) => original,
            }),
            undefined: letters.undefined.map(|first| FirstUndefined {
                position: at,
                ..first
            }),
        }
    }
}

/// FR-820: read the record sample `sample` as the next position of `stream`,
/// the streaming form of [`evaluate_sampled`] over a `Finite` trace.
///
/// # Errors
///
/// [`StreamStop`](super::StreamStop) when the execution context stops; the stream is
/// unchanged.
pub fn push_sample(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    stream: &mut super::ClauseStream,
    sample: &Value,
    ctx: &mut EvalContext<'_>,
) -> Result<SampleStop, super::StreamStop> {
    push_position(
        package,
        clause,
        stream,
        ObservedPositions::Samples(std::slice::from_ref(sample)),
        ctx,
    )
}

/// FR-820: read the snapshot position whose object environment is
/// `environment` as the next position of `stream`, with the clause's `over`
/// parameter bound to `over`: the streaming form of [`evaluate_observed`] over
/// a `Finite` trace.
///
/// # Errors
///
/// [`StreamStop`](super::StreamStop) when the execution context stops; the stream is
/// unchanged.
pub fn push_object(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    stream: &mut super::ClauseStream,
    (environment, over): (&ObjectEnvironment, &ObjectReference),
    ctx: &mut EvalContext<'_>,
) -> Result<SampleStop, super::StreamStop> {
    push_position(
        package,
        clause,
        stream,
        ObservedPositions::Objects {
            environments: std::slice::from_ref(environment),
            over,
        },
        ctx,
    )
}

/// Read the one position `positions` holds as the next position of `stream`.
fn push_position(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    stream: &mut super::ClauseStream,
    positions: ObservedPositions<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<SampleStop, super::StreamStop> {
    let index = stream.len();
    let mut letters = ObservedLetters::over(
        package,
        clause,
        positions,
        TemporalTrace::Finite { len: 1 },
        ctx,
    );
    stream.push(clause.clause(), &mut letters, TemporalPosition::new(0), ctx)?;
    Ok(SampleStop::of(letters, index))
}

/// Recover the undefined read made by the specified timed activation.
/// The atom may have been read at a later position under that activation's
/// bindings. An absent atom identifies a guard or a capture initializer.
///
/// # Errors
///
/// A refusal or stop of the checked condition read.
pub fn read_timed_undefined(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    len: u64,
    (activation, at, atom): (u64, u64, Option<usize>),
    origin_captures: &[Value],
    ctx: &mut EvalContext<'_>,
) -> Result<Option<FirstUndefined>, LetterStop> {
    let mut letters = ObservedLetters::over(
        package,
        clause,
        positions,
        TemporalTrace::Finite { len },
        ctx,
    );
    let checked = clause.clause();
    let activation = TemporalPosition::new(activation);
    let at = TemporalPosition::new(at);
    if !origin_captures.is_empty() {
        letters.fixed.insert(0, copy_values(ctx, origin_captures)?);
    }
    if matches!(checked.activation(), Activation::Each { guarded: true }) {
        match letters.activation(activation, ctx)? {
            AtomReading::False => return Ok(None),
            AtomReading::Undefined(_) => return Ok(letters.undefined),
            AtomReading::True => {}
        }
    }
    if !checked.captures().is_empty() {
        match letters.captures(activation, ctx)? {
            CaptureReading::Fixed => letters.select_activation(activation)?,
            CaptureReading::Undefined { capture, cause } => {
                letters.note_undefined(ObservedLocus::Capture(capture), activation, &cause);
                return Ok(letters.undefined);
            }
        }
    }
    if let Some(atom) = atom.and_then(|index| checked.formula().node_id(index)) {
        let _ = letters.atom(atom, at, ctx)?;
    }
    Ok(letters.undefined)
}

/// FR-820: read the record sample `sample` at position `index` again for
/// the stop it meets, as [`push_sample`] read it.
pub fn read_sample_stop(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    sample: &Value,
    index: u64,
    ctx: &mut EvalContext<'_>,
) -> SampleStop {
    read_position_stop(
        package,
        clause,
        ObservedPositions::Samples(std::slice::from_ref(sample)),
        index,
        ctx,
    )
}

/// FR-820: read the snapshot position `index`, whose object environment is
/// `environment`, again for the stop it meets, as [`push_object`] read it.
pub fn read_object_stop(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    (environment, over): (&ObjectEnvironment, &ObjectReference),
    index: u64,
    ctx: &mut EvalContext<'_>,
) -> SampleStop {
    read_position_stop(
        package,
        clause,
        ObservedPositions::Objects {
            environments: std::slice::from_ref(environment),
            over,
        },
        index,
        ctx,
    )
}

fn read_position_stop(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    index: u64,
    ctx: &mut EvalContext<'_>,
) -> SampleStop {
    let mut letters = ObservedLetters::over(
        package,
        clause,
        positions,
        TemporalTrace::Finite { len: 1 },
        ctx,
    );
    let checked = clause.clause();
    let plan = match super::plan::Plan::new(checked.formula()) {
        Ok(plan) => plan,
        Err(_) => return SampleStop::default(),
    };
    let reader = super::engine::PositionReader {
        formula: checked.formula(),
        atoms: &plan.atoms,
        guarded: matches!(checked.activation(), Activation::Each { guarded: true }),
        captured: checked.capture_site(),
        deferred: &[],
    };
    // The reading only recovers what the letters noted; its letter was read
    // when the position was pushed.
    let _ = reader.read(
        &mut letters,
        TemporalPosition::new(0),
        TemporalPosition::new(index),
        ctx,
    );
    SampleStop::of(letters, index)
}

/// The snapshot tape a decisive descent reads: the tape, the object bound to
/// the clause's `over` parameter, and the tape entry the descent starts at.
#[derive(Clone, Copy, Debug)]
pub struct DescentSlice<'a> {
    /// The tape.
    pub tape: &'a dyn super::tape::TapeReadView,
    /// The object bound to `over`.
    pub over: &'a ObjectReference,
    /// The first tape entry the descent reads.
    pub from: u64,
}

/// FR-330 "The decisive atom", FR-820: the descent to the decisive atom of
/// the violated activation `at` over `slice`, to the end of a trace of `len`
/// positions whose positions from `silent_from` on are silent samples
/// (FR-504). `slice.from` is at most `at` less the formula's past reach
/// ([`ClauseStream::descent_floor`](super::ClauseStream::descent_floor)), so
/// the descent reads every value the batch descent reads. The atom's position
/// is the trace's; the run's other members read the slice. `None` when `at`
/// lies before the slice.
pub fn descend_positions(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    slice: DescentSlice<'_>,
    (len, at, silent_from): (u64, u64, Option<u64>),
    ctx: &mut EvalContext<'_>,
) -> Option<ObservedRun> {
    let DescentSlice { tape, over, from } = slice;
    let relative = at.checked_sub(from)?;
    let run = evaluate_observed_goal(
        package,
        clause,
        ObservedPositions::ObjectTape { tape, over, from },
        TemporalTrace::Finite {
            len: len.checked_sub(from)?,
        },
        (
            super::engine::Goal::At(TemporalPosition::new(relative)),
            true,
            silent_from.map(|first| first.saturating_sub(from)),
        ),
        ctx,
    );
    let shift = |atom: super::engine::DecisiveAtom| super::engine::DecisiveAtom {
        position: TemporalPosition::new(atom.position.index().saturating_add(from)),
        ..atom
    };
    Some(ObservedRun {
        decisive: run
            .decisive
            .map(|search| search.map(|found| found.map(shift))),
        ..run
    })
}

#[cfg(test)]
mod tests {
    use filament_eval::FamilyResult;
    use filament_exact::{CheckedInvariantCause, Refusal, SemanticStop, Stop};
    use ix_trace_rs::trace;

    use crate::temporal::testing::{bounds, with_context};

    use super::*;

    /// FR-327-AC-6: a condition whose S6a evaluation is the kernel
    /// `Refusal::CheckedInvariant` at position 1 is kept whole as a refused
    /// condition at position 1, ending the run with `LetterStop::Refused`
    /// and not as a fault, as every other refusal is; FR-330 reports it as
    /// an internal failure (the report layer's mapping).
    #[trace("TC-1160", "FR-327-AC-6")]
    #[test]
    fn a_checked_invariant_refusal_is_a_refused_condition_at_its_position() {
        let mut stopped = None;
        let evaluation = Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                SemanticStop::Refused(Refusal::CheckedInvariant {
                    cause: CheckedInvariantCause::EqualityOperandSourceNotAdmitted,
                }),
            ))),
            location: None,
            losses: Vec::new(),
            stop: None,
            peak_live_occurrences: 0,
        };
        let reading = with_context(&bounds(), |ctx| {
            ObservedLetters::reading(
                &*ctx,
                &mut stopped,
                TemporalPosition::new(1),
                Ok(evaluation),
                HOLDS_CODES,
            )
        });
        assert!(matches!(reading, Err(LetterStop::Refused)));
        let Some(HoldsStop::Refused { at, evaluation }) = stopped else {
            panic!("the refusal is kept whole, got {stopped:?}");
        };
        assert_eq!(at, TemporalPosition::new(1));
        assert!(matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                Refusal::CheckedInvariant {
                    cause: CheckedInvariantCause::EqualityOperandSourceNotAdmitted
                }
            ))))
        ));
    }

    /// A family refusal with the catalog code `invalid_runtime_input`/
    /// `absent-key`.
    #[derive(Debug)]
    struct FamilyCause;

    impl filament_semantic_value::catalog::CatalogCoded for FamilyCause {
        fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
            filament_semantic_value::catalog::CatalogCode::new(
                "invalid_runtime_input",
                "absent-key",
            )
        }

        fn catalog_fields(&self) -> Option<std::collections::BTreeMap<&'static str, String>> {
            None
        }
    }

    /// FR-327 "Refused condition": a family's `FamilyResult::Refused` is a
    /// refused condition as a kernel refusal is, kept whole at its position.
    #[trace("TC-1160", "FR-327-AC-6")]
    #[test]
    fn a_family_refusal_is_a_refused_condition_at_its_position() {
        let mut stopped = None;
        let evaluation = Evaluation {
            outcome: FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(Box::new(FamilyCause))),
            location: None,
            losses: Vec::new(),
            stop: None,
            peak_live_occurrences: 0,
        };
        let reading = with_context(&bounds(), |ctx| {
            ObservedLetters::reading(
                &*ctx,
                &mut stopped,
                TemporalPosition::new(2),
                Ok(evaluation),
                HOLDS_CODES,
            )
        });
        assert!(matches!(reading, Err(LetterStop::Refused)));
        let Some(HoldsStop::Refused { at, evaluation }) = stopped else {
            panic!("the refusal is kept whole, got {stopped:?}");
        };
        assert_eq!(at, TemporalPosition::new(2));
        assert!(matches!(
            evaluation.outcome,
            FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))
        ));
    }
}

/// What [`observed_valuation`] returns: the reading of every `holds` atom of
/// a clause at each represented position of a closed finite trace or a lasso,
/// and the clause formula's native value at each activation position (FR-757
/// "Cross-evaluation"). Over a lasso the activation positions are the
/// unrolled positions `n + m x L` (FR-329), the readings the represented ones.
#[derive(Debug)]
pub struct ObservedValuation {
    /// The clause's `holds` atoms, in arena order.
    pub atoms: Vec<FormulaNodeId>,
    /// For each represented position, each atom's reading, in the order of
    /// [`Self::atoms`].
    pub readings: Vec<Vec<AtomReading>>,
    /// Each activation position, in order, with the formula's native value
    /// there.
    pub activations: Vec<(TemporalPosition, TemporalOutcome)>,
    /// The trace the valuation reads: the closed finite trace, or the lasso
    /// whose prefix and loop the readings are split by.
    pub trace: TemporalTrace,
}

/// Why [`observed_valuation`] has no valuation.
#[derive(Debug)]
pub enum ValuationStop {
    /// Exact consuming-use projection stopped before a value was read.
    Use(fsl_package_read::occurrence_source::UseSourceRefusal),
    /// Exact projection stopped with its actual consuming slot retained.
    UseAt {
        /// The original source or native-accounting refusal.
        failure: fsl_package_read::occurrence_source::UseSourceRefusal,
        /// The actual consuming slot whose projection stopped.
        slot: filament_contract_model::CheckedUseLocationSlot,
    },
    /// A letter stopped: a condition refused or failed, the execution context stopped, or
    /// an internal invariant broke.
    Letter(LetterStop),
    /// The evaluator refused the trace at an activation position.
    Refused(TemporalRefusal),
}

/// The valuation FR-757's cross-evaluation compares: each `holds` atom of
/// `clause` read by the one clause evaluator at every position of the
/// closed finite `trace`, the activation positions (position 0 `on origin`;
/// every position `on each` whose `when` condition, if any, holds) and the
/// formula's value at each, as [`evaluate_observed_at`] reads it.
pub fn observed_valuation(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: TemporalTrace,
    ctx: &mut EvalContext<'_>,
) -> Result<ObservedValuation, ValuationStop> {
    let classes = checked_atom_classes(clause, ctx);
    let mut letters = ObservedLetters {
        package,
        clause,
        positions,
        empty: ObjectEnvironment::default(),
        trace,
        stopped: None,
        undefined: None,
        absent: &[],
        max_window_values: DEFAULT_MAX_WINDOW_VALUES,
        classes: classes.values,
        _classes_lease: classes.lease,
        classes_stop: classes.stop,
        silent_from: None,
        fixed: BTreeMap::new(),
        active: None,
        windows: None,
        activated: false,
    };
    let evaluator_clause = clause.clause();
    letters_valuation(evaluator_clause, &mut letters, trace, ctx)
}

/// The represented snapshot objects or record samples of a package run.
#[derive(Clone, Copy, Debug)]
pub enum PackagePositions<'a> {
    /// Objects in each represented snapshot, with the clause's bound object.
    Objects {
        /// The admitted environments.
        environments: &'a [ObjectEnvironment],
        /// The object bound to the clause's subject.
        over: &'a ObjectReference,
    },
    /// One record sample per represented position.
    Samples(&'a [Value]),
}

#[derive(Clone, Copy)]
/// The authenticated caller context for package observed-evaluation routes.
/// The supplied package must be the exact admitted instance used by the evaluator.
pub struct PackageUseContext<'a> {
    /// The authenticated claim occurrence being consumed.
    pub claim: &'a filament_semantic_value::provenance::OccurrenceKey,
    /// The admitted package instance that owns the claim.
    pub package: &'a filament_contract_model::CheckedPackageV2,
}

/// Inputs for evaluating a package clause over a timestamped finite window.
pub struct PackageFiniteWindowInput<'a, 'c> {
    /// The evaluator for the admitted package.
    pub evaluator: &'a dyn crate::simulation::model::ModelEvaluator,
    /// The checked temporal clause.
    pub clause: &'a filament_checked::model::temporal::CheckedTemporalClause,
    /// The clause's admitted package key.
    pub key: &'a filament_exact::NodeKey,
    /// The positions and values supplied by the caller.
    pub positions: PackagePositions<'a>,
    /// The timestamped trace.
    pub trace: &'a TimestampedTrace,
    /// The clause's admitted window valuation settings.
    pub valuations: WindowValuations<'a>,
    /// The original caller context.
    pub ctx: &'a mut EvalContext<'c>,
}

/// Aggregate facts supplied for one observed package evaluation.
pub struct PackageAggregateFacts<'a> {
    /// The checked aggregate facts, indexed by package node slot.
    pub facts: &'a BTreeMap<usize, filament_checked::model::temporal::CheckedAggregate>,
}

/// Aggregate facts and window bound for package position evaluation.
pub struct PackagePositionAggregates<'a> {
    /// The checked aggregate facts, indexed by package node slot.
    pub facts: &'a BTreeMap<usize, filament_checked::model::temporal::CheckedAggregate>,
    /// The caller's maximum number of window values.
    pub max_window_values: u64,
}

/// Inputs for evaluating a package clause over positions of an observed trace.
pub struct PackagePositionsInput<'a, 'c> {
    /// The evaluator for the admitted package.
    pub evaluator: &'a dyn crate::simulation::model::ModelEvaluator,
    /// The checked temporal clause.
    pub clause: &'a filament_checked::model::temporal::CheckedTemporalClause,
    /// The clause's admitted package key.
    pub key: &'a filament_exact::NodeKey,
    /// The represented positions and their supplied values.
    pub positions: PackagePositions<'a>,
    /// The observed trace's temporal positions.
    pub trace: TemporalTrace,
    /// The caller's original context.
    pub ctx: &'a mut EvalContext<'c>,
}

fn package_reading(
    ctx: &EvalContext<'_>,
    stopped: &mut Option<HoldsStop>,
    position: TemporalPosition,
    evaluation: Result<Evaluation, CallFailure>,
    codes: [&'static str; 2],
    slot: Option<filament_contract_model::CheckedUseLocationSlot>,
) -> Result<AtomReading, LetterStop> {
    let result = ObservedLetters::reading(ctx, stopped, position, evaluation, codes);
    if result.is_err() {
        if let Some(slot) = slot {
            *stopped = match stopped.take() {
                Some(HoldsStop::Refused { at, evaluation }) => Some(HoldsStop::RefusedUse {
                    at,
                    evaluation,
                    slot,
                }),
                Some(HoldsStop::Failed(failure)) => Some(HoldsStop::FailedUse { failure, slot }),
                original => original,
            };
        }
    }
    result
}

#[allow(clippy::too_many_arguments)]
fn check_position_population(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
    objects: &ObjectEnvironment,
    position: TemporalPosition,
    stopped: &mut Option<HoldsStop>,
    ctx: &EvalContext<'_>,
) -> Result<(), LetterStop> {
    let checked = evaluator
        .temporal_population_refusal(
            clause,
            key,
            claim,
            &|_, population| objects.population_size_by_declaration(population),
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(|failure| match failure {
            AdmissionFailure::Stopped(stop) => LetterStop::of_kernel(ctx, stop),
            AdmissionFailure::Recorded(record) => LetterStop::Incomplete(Box::new(record)),
            AdmissionFailure::Fault(fault) => LetterStop::Fault(fault),
            AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_) => letter_stop(
                "temporal.population",
                "population-check-returns-no-admission-record",
            ),
        })?;
    if let Some(refusal) = checked {
        *stopped = Some(HoldsStop::Refused {
            at: position,
            evaluation: population_refusal_evaluation(refusal.clone()),
        });
        return Err(LetterStop::PopulationRefused {
            at: position,
            refusal,
        });
    }
    Ok(())
}

pub(crate) fn population_refusal_evaluation(refusal: filament_exact::Refusal) -> Evaluation {
    Evaluation {
        outcome: FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Semantic(
            filament_exact::SemanticStop::Refused(refusal),
        ))),
        location: None,
        losses: Vec::new(),
        stop: None,
        peak_live_occurrences: 0,
    }
}

struct PackageLetters<'a> {
    classes: Vec<usize>,
    _classes_lease: Option<StorageLease>,
    classes_stop: Option<LetterStop>,
    aggregates: Option<(
        &'a BTreeMap<usize, filament_checked::model::temporal::CheckedAggregate>,
        u64,
    )>,
    context: Option<PackageUseContext<'a>>,
    evaluator: &'a dyn crate::simulation::model::ModelEvaluator,
    clause: &'a filament_checked::model::temporal::CheckedTemporalClause,
    key: &'a filament_exact::NodeKey,
    positions: PackagePositions<'a>,
    /// Timestamped sample trace used to build duration aggregate windows.
    /// Position windows continue to use their position count directly.
    timestamped_trace: Option<&'a TimestampedTrace>,
    /// Aggregate atom valuations missing at a represented position.
    absent: &'a [(u64, u64)],
    activated: bool,
    trace: TemporalTrace,
    /// The environment a sample position reads: it holds no object.
    empty: ObjectEnvironment,
    stopped: Option<HoldsStop>,
    /// The first undefined reading, at the earliest position read.
    undefined: Option<FirstUndefined>,
    /// Captures fixed by each activation.
    fixed: BTreeMap<u64, Vec<Value>>,
    /// The activation whose capture values the current atom reads.
    active: Option<u64>,
}

impl NoteUndefined for PackageLetters<'_> {
    fn note_undefined(
        &mut self,
        locus: ObservedLocus,
        position: TemporalPosition,
        cause: &UndefinedCause,
    ) {
        keep_first_undefined(&mut self.undefined, || locus, position, cause);
    }
}

fn package_atom_classes(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
    ctx: &mut EvalContext<'_>,
) -> AtomClasses {
    evaluator.temporal_atom_classes(clause, key, claim, ctx)
}

impl PackageLetters<'_> {
    #[implements("FR-531-AC-76")]
    fn aggregate_component(
        &mut self,
        slot: filament_contract_model::CheckedUseLocationSlot,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<observed_aggregate::Reading>, LetterStop> {
        let (objects, over) = self.subject(position, &*ctx)?;
        let captures = self.active_captures()?;
        let evaluated = match self.context {
            Some(context) => self.evaluator.evaluate_aggregate_component(
                self.key,
                &slot,
                over,
                captures,
                objects,
                ctx,
                Some(context.claim),
            ),
            None => self
                .evaluator
                .evaluate_aggregate_component(self.key, &slot, over, captures, objects, ctx, None),
        };
        let evaluation = match evaluated {
            Ok(Some(evaluation)) => evaluation,
            Ok(None) => return Ok(None),
            Err(crate::value::TemporalUseFailure::Use(failure)) => {
                self.stopped = Some(HoldsStop::UseAt { failure, slot });
                return Err(LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "consuming-use-stopped",
                )));
            }
            Err(crate::value::TemporalUseFailure::Call(failure)) => {
                self.stopped = Some(if self.context.is_some() {
                    HoldsStop::FailedUse { failure, slot }
                } else {
                    HoldsStop::Failed(failure)
                });
                return Err(LetterStop::Refused);
            }
        };
        let mut refused = None;
        let reading = observed_aggregate::reading(&*ctx, evaluation, &mut refused);
        if let Some(evaluation) = refused {
            self.stopped = Some(if self.context.is_some() {
                HoldsStop::RefusedUse {
                    at: position,
                    evaluation,
                    slot,
                }
            } else {
                HoldsStop::Refused {
                    at: position,
                    evaluation,
                }
            });
        }
        reading.map(Some)
    }

    #[implements("FR-531-AC-76")]
    fn aggregate(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        // The window dispatches the context for each position it visits.
        let mut visit = |_ctx: &mut EvalContext<'_>| Ok(());
        match self.aggregate_valuation(atom, position, ctx, &mut visit)? {
            Valuation::True => Ok(AtomReading::True),
            Valuation::False => Ok(AtomReading::False),
            Valuation::Undefined(cause) => Ok(AtomReading::Undefined(cause)),
            Valuation::Missing => Err(LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "aggregate-sample-is-present",
            ))),
        }
    }

    #[implements(
        "FR-531-AC-76",
        "FR-531-AC-78",
        "FR-531-AC-81",
        "FR-531-AC-82",
        "FR-531-AC-83"
    )]
    fn aggregate_valuation(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
        visit: &mut dyn FnMut(&mut EvalContext<'_>) -> Result<(), LetterStop>,
    ) -> Result<Valuation, LetterStop> {
        let fault = |name| LetterStop::Fault(InternalFault::new("temporal.observed", name));
        let (aggregates, max_window_values) = self
            .aggregates
            .ok_or_else(|| fault("aggregate-facts-retained"))?;
        let checked = aggregates
            .get(&atom.index())
            .ok_or_else(|| fault("aggregate-facts-retained"))?;
        let formula_ordinal =
            u64::try_from(atom.index()).map_err(|_| fault("raw-formula-position-fits"))?;
        let threshold = match self.aggregate_component(
            filament_contract_model::CheckedUseLocationSlot::AggregateThreshold { formula_ordinal },
            position,
            ctx,
        )? {
            Some(observed_aggregate::Reading::Defined(value)) => {
                observed_aggregate::magnitude(&*ctx, value)?
            }
            Some(observed_aggregate::Reading::Undefined(cause)) => {
                return Ok(Valuation::Undefined(cause))
            }
            None => return Err(fault("aggregate-threshold-present")),
        };
        let TemporalTrace::Finite { len } = self.trace else {
            return Err(fault("aggregate-reads-finite-samples"));
        };
        let window_trace = match &checked.window() {
            AggregateWindow::Positions { .. } => WindowTrace::positions(len),
            AggregateWindow::Duration(_) => self
                .timestamped_trace
                .ok_or_else(|| fault("duration-aggregate-has-timestamped-trace"))?
                .timed_window_trace(&*ctx)
                .map_err(|_| fault("duration-aggregate-timestamps-are-ordered"))?,
        };
        let aggregate = AggregateAtom::of_checked(checked, threshold, ctx.bounds(), ctx.builder())
            .map_err(|error| match error {
                TermError::Stopped(stop) => LetterStop::of_kernel(&*ctx, stop),
                TermError::Refused(_) => fault("checked-aggregate-term-is-valid"),
            })?;
        let reading = aggregate.evaluate_valuation_with_visits(
            &window_trace,
            &mut PackageAggregateSource {
                letters: self,
                formula_ordinal,
            },
            max_window_values,
            position,
            ctx,
            visit,
        )?;
        if let Valuation::Undefined(cause) = &reading {
            if !matches!(cause, UndefinedCause::InsufficientData(_)) {
                keep_first_undefined(
                    &mut self.undefined,
                    || ObservedLocus::Atom(atom),
                    position,
                    cause,
                );
            }
        }
        Ok(reading)
    }

    /// The environment position `position` observes and the value its `over`
    /// parameter takes there: the record sample at its represented slot.
    fn subject(
        &self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(&ObjectEnvironment, Value), LetterStop> {
        let slot = represented_slot(self.trace, position.index());
        let found = match self.positions {
            PackagePositions::Objects { environments, over } => slot
                .and_then(|slot| environments.get(slot))
                .map(|environment| (environment, Value::Reference(over.clone()))),
            PackagePositions::Samples(samples) => slot
                .and_then(|slot| samples.get(slot))
                .map(|sample| copy_value(ctx, sample).map(|sample| (&self.empty, sample)))
                .transpose()?,
        };
        found.ok_or_else(|| {
            LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "position-has-an-environment",
            ))
        })
    }
}

struct PackageAggregateSource<'a, 'p> {
    letters: &'a mut PackageLetters<'p>,
    formula_ordinal: u64,
}

impl PackageAggregateSource<'_, '_> {
    #[implements("FR-194-AC-17", "FR-531-AC-76", "FR-531-AC-77")]
    fn boolean(
        &mut self,
        slot: filament_contract_model::CheckedUseLocationSlot,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<WindowRead<bool>>, LetterStop> {
        if self
            .letters
            .absent
            .contains(&(position.index(), self.formula_ordinal))
        {
            return Ok(Some(WindowRead::Missing));
        }
        match self.letters.aggregate_component(slot, position, ctx)? {
            Some(observed_aggregate::Reading::Defined(Value::Boolean(value))) => {
                Ok(Some(WindowRead::Defined(value)))
            }
            Some(observed_aggregate::Reading::Undefined(cause)) => {
                Ok(Some(WindowRead::Undefined(cause)))
            }
            None => Ok(None),
            _ => Err(LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "aggregate-condition-is-boolean",
            ))),
        }
    }
}

impl WindowSource for PackageAggregateSource<'_, '_> {
    #[implements("FR-531-AC-76", "FR-531-AC-77")]
    fn admits(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        Ok(self
            .boolean(
                filament_contract_model::CheckedUseLocationSlot::AggregateFilter {
                    formula_ordinal: self.formula_ordinal,
                },
                position,
                ctx,
            )?
            .unwrap_or(WindowRead::Defined(true)))
    }
    #[implements("FR-194-AC-17", "FR-531-AC-77")]
    fn value(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<Rational>, LetterStop> {
        if self
            .letters
            .absent
            .contains(&(position.index(), self.formula_ordinal))
        {
            return Ok(WindowRead::Missing);
        }
        match self.letters.aggregate_component(
            filament_contract_model::CheckedUseLocationSlot::AggregateValue {
                formula_ordinal: self.formula_ordinal,
            },
            position,
            ctx,
        )? {
            Some(observed_aggregate::Reading::Defined(value)) => Ok(WindowRead::Defined(
                observed_aggregate::magnitude(&*ctx, value)?,
            )),
            Some(observed_aggregate::Reading::Undefined(cause)) => Ok(WindowRead::Undefined(cause)),
            None => Err(LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "aggregate-value-present",
            ))),
        }
    }
    #[implements("FR-531-AC-77")]
    fn predicate(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WindowRead<bool>, LetterStop> {
        self.boolean(
            filament_contract_model::CheckedUseLocationSlot::AggregatePredicate {
                formula_ordinal: self.formula_ordinal,
            },
            position,
            ctx,
        )?
        .ok_or_else(|| {
            LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "aggregate-predicate-present",
            ))
        })
    }
}

impl TemporalLetters for PackageLetters<'_> {
    #[implements("FSpec-FR-370-AC-23")]
    fn begin_position(
        &mut self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(), LetterStop> {
        if let Some(stop) = self.classes_stop.take() {
            return Err(stop);
        }
        let PackagePositions::Objects { environments, .. } = self.positions else {
            return Ok(());
        };
        let objects = represented_slot(self.trace, position.index())
            .and_then(|slot| environments.get(slot))
            .ok_or_else(|| {
                InternalFault::new("temporal.observed", "position-has-an-environment")
            })?;
        check_position_population(
            self.evaluator,
            self.clause,
            self.key,
            self.context.map(|context| context.claim),
            objects,
            position,
            &mut self.stopped,
            ctx,
        )
    }

    fn atom_class(&self, atom: FormulaNodeId) -> usize {
        self.classes
            .get(atom.index())
            .copied()
            .unwrap_or(atom.index())
    }

    #[implements("FR-531-AC-76")]
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        if matches!(
            self.clause.formula().nodes().get(atom.index()),
            Some(FormulaNode::Aggregate)
        ) {
            return self.aggregate(atom, position, ctx);
        }
        let (objects, over) = self.subject(position, &*ctx)?;
        let consuming_slot = filament_contract_model::CheckedUseLocationSlot::Holds {
            formula_ordinal: u64::try_from(atom.index()).map_err(|_| {
                LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "raw-formula-position-fits",
                ))
            })?,
        };
        let named = crate::value::HoldsAtom {
            clause: self.key.clone(),
            position: atom.index(),
        };
        let captures = self.active_captures()?;
        let evaluation = if let Some(context) = self.context {
            match self.evaluator.evaluate_holds_for_use(
                &named,
                over,
                captures,
                objects,
                ctx,
                context.claim,
            ) {
                Ok(evaluation) => Ok(evaluation),
                Err(crate::value::TemporalUseFailure::Call(failure)) => Err(failure),
                Err(crate::value::TemporalUseFailure::Use(failure)) => {
                    self.stopped = Some(HoldsStop::UseAt {
                        failure,
                        slot: consuming_slot,
                    });
                    return Err(LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "consuming-use-stopped",
                    )));
                }
            }
        } else {
            self.evaluator
                .evaluate_holds(&named, over, captures, objects, ctx)
        };
        let reading = package_reading(
            &*ctx,
            &mut self.stopped,
            position,
            evaluation,
            HOLDS_CODES,
            self.context.map(|_| consuming_slot),
        )?;
        if let AtomReading::Undefined(cause) = &reading {
            keep_first_undefined(
                &mut self.undefined,
                || ObservedLocus::Atom(atom),
                position,
                cause,
            );
        }
        Ok(reading)
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let (objects, over) = self.subject(position, &*ctx)?;
        let consuming_slot = filament_contract_model::CheckedUseLocationSlot::ActivationGuard;
        let evaluation = if let Some(context) = self.context {
            match self
                .evaluator
                .evaluate_guard_for_use(self.key, over, objects, ctx, context.claim)
            {
                Ok(evaluation) => Ok(evaluation),
                Err(crate::value::TemporalUseFailure::Call(failure)) => Err(failure),
                Err(crate::value::TemporalUseFailure::Use(failure)) => {
                    self.stopped = Some(HoldsStop::UseAt {
                        failure,
                        slot: consuming_slot,
                    });
                    return Err(LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "consuming-use-stopped",
                    )));
                }
            }
        } else {
            self.evaluator.evaluate_guard(self.key, over, objects, ctx)
        };
        let reading = package_reading(
            &*ctx,
            &mut self.stopped,
            position,
            evaluation,
            ACTIVATION_CODES,
            self.context.map(|_| consuming_slot),
        )?;
        if let AtomReading::Undefined(cause) = &reading {
            keep_first_undefined(
                &mut self.undefined,
                || ObservedLocus::Activation,
                position,
                cause,
            );
        }
        self.activated |= matches!(reading, AtomReading::True);
        Ok(reading)
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, LetterStop> {
        if self.clause.captures().is_empty() {
            return Ok(CaptureReading::Fixed);
        }
        let (objects, over) = self.subject(position, &*ctx)?;
        let mut values = Vec::with_capacity(self.clause.captures().len());
        for (index, (name, _)) in self.clause.captures().iter().enumerate() {
            let consuming_slot = filament_contract_model::CheckedUseLocationSlot::Capture {
                index: u64::try_from(index).map_err(|_| {
                    LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "capture-index-fits",
                    ))
                })?,
            };
            let evaluation = if let Some(context) = self.context {
                match self.evaluator.evaluate_package_capture_for_use(
                    self.key,
                    index,
                    copy_value(&*ctx, &over)?,
                    &values,
                    objects,
                    ctx,
                    context.claim,
                ) {
                    Ok(evaluation) => Ok(evaluation),
                    Err(crate::value::TemporalUseFailure::Call(failure)) => Err(failure),
                    Err(crate::value::TemporalUseFailure::Use(failure)) => {
                        self.stopped = Some(HoldsStop::UseAt {
                            failure,
                            slot: consuming_slot,
                        });
                        return Err(LetterStop::Fault(InternalFault::new(
                            "temporal.observed",
                            "consuming-use-stopped",
                        )));
                    }
                }
            } else {
                self.evaluator.evaluate_package_capture(
                    self.key,
                    index,
                    copy_value(&*ctx, &over)?,
                    &values,
                    objects,
                    ctx,
                )
            };
            if let Ok(evaluation) = &evaluation {
                if let FamilyOutcome::Evaluated(Outcome::Completed(value)) = &evaluation.outcome {
                    values.push(copy_value(&*ctx, value)?);
                    continue;
                }
            }
            let reading = package_reading(
                &*ctx,
                &mut self.stopped,
                position,
                evaluation,
                CAPTURE_CODES,
                self.context.map(|_| consuming_slot),
            )?;
            match reading {
                AtomReading::Undefined(cause) => {
                    self.note_undefined(ObservedLocus::Capture(name.to_owned()), position, &cause);
                    return Ok(CaptureReading::Undefined {
                        capture: name.to_owned(),
                        cause,
                    });
                }
                AtomReading::True | AtomReading::False => {
                    return Err(LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        CAPTURE_COMPLETES_VALUE,
                    )));
                }
            }
        }
        self.fixed.insert(position.index(), values);
        self.active = Some(position.index());
        Ok(CaptureReading::Fixed)
    }

    fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
        // Package forms carry capture declarations but not the source
        // condition bodies needed to distinguish which atom reads them.
        // Conservatively defer every atom of a captured clause so its
        // activation's values are selected before evaluation.
        !self.clause.captures().is_empty()
    }

    fn select_activation(&mut self, activation: TemporalPosition) -> Result<(), LetterStop> {
        if !self.fixed.contains_key(&activation.index()) {
            return Err(LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "selected-activation-fixed-its-captures",
            )));
        }
        self.active = Some(activation.index());
        Ok(())
    }
}

impl PackageLetters<'_> {
    fn active_captures(&self) -> Result<&[Value], LetterStop> {
        if self.clause.captures().is_empty() {
            return Ok(&[]);
        }
        self.active
            .and_then(|active| self.fixed.get(&active))
            .map(Vec::as_slice)
            .ok_or_else(|| {
                LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "holds-atom-reads-its-activation-captures",
                ))
            })
    }
}

/// FR-501/FR-504 over admitted package expressions. The existing window
/// engine owns truth, support and charges; this supplies the same letters
/// through the package evaluator, without reconstructing checked source.
pub fn evaluate_package_finite_window(
    input: PackageFiniteWindowInput<'_, '_>,
) -> ObservedWindowRun {
    evaluate_package_finite_window_with_context(input, None, None)
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
///
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_package_finite_window_for_use(
    input: PackageFiniteWindowInput<'_, '_>,
    context: PackageUseContext<'_>,
) -> ObservedWindowRun {
    evaluate_package_finite_window_with_context(input, Some(context), None)
}

/// Evaluate a package window with its admitted aggregate facts and the original
/// consuming owner. Window visits and value limits use the caller's valuations.
///
#[implements("FR-531-AC-78")]
pub fn evaluate_package_window_with_aggregates(
    input: PackageFiniteWindowInput<'_, '_>,
    aggregates: &PackageAggregateFacts<'_>,
    consuming: Option<PackageUseContext<'_>>,
) -> ObservedWindowRun {
    evaluate_package_finite_window_with_context(input, consuming, Some(aggregates))
}

#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69", "FR-531-AC-78")]

fn evaluate_package_finite_window_with_context(
    input: PackageFiniteWindowInput<'_, '_>,
    context: Option<PackageUseContext<'_>>,
    aggregates: Option<&PackageAggregateFacts<'_>>,
) -> ObservedWindowRun {
    let PackageFiniteWindowInput {
        evaluator,
        clause,
        key,
        positions,
        trace,
        valuations,
        ctx,
    } = input;
    if context.is_some_and(|context| !evaluator.matches_package_instance(context.package)) {
        return ObservedWindowRun {
            result: Err(TemporalRefusal::PackageInstanceMismatch),
            stopped: None,
            undefined: None,
        };
    }
    let aggregates = aggregates.map(|facts| (facts.facts, valuations.max_window_values));
    let classes = package_atom_classes(
        evaluator,
        clause,
        key,
        context.map(|context| context.claim),
        ctx,
    );
    let mut letters = PackageWindowLetters {
        inner: PackageLetters {
            classes: classes.values,
            _classes_lease: classes.lease,
            classes_stop: classes.stop,
            aggregates,
            context,
            evaluator,
            clause,
            key,
            positions,
            timestamped_trace: Some(trace),
            absent: valuations.absent,
            trace: TemporalTrace::Finite {
                len: u64::try_from(trace.len()).unwrap_or(u64::MAX),
            },
            empty: ObjectEnvironment::default(),
            stopped: None,
            undefined: None,
            activated: false,
            fixed: BTreeMap::new(),
            active: None,
        },
        valuations,
    };
    if let Some(atom) = super::observed_root_atom(clause) {
        let result = super::finite_window::ObservedRootProgress::open(clause, ctx)
            .and_then(|mut root| root.evaluate(clause, atom, trace, &mut letters, false, ctx))
            .map(|(evaluation, _)| super::WindowEvaluationView::Owned(Box::new(evaluation)));
        return ObservedWindowRun {
            stopped: if result.is_ok() {
                None
            } else {
                letters.inner.stopped
            },
            undefined: letters.inner.undefined,
            result,
        };
    }
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let facts = match positions {
        PackagePositions::Objects { .. } => ClauseFacts::of_checked(clause, bounds, storage),
        PackagePositions::Samples(_) => ClauseFacts::of_checked_letters(clause, bounds, storage),
    };
    let facts = match facts {
        Ok(facts) => facts,
        Err(stop) => {
            return ObservedWindowRun {
                result: Err(super::visit::refusal(&*ctx, stop)),
                stopped: None,
                undefined: None,
            };
        }
    };
    let result = evaluate_finite_window(&facts, trace, &mut letters, ctx)
        .map(|evaluation| super::finite_window::WindowEvaluationView::Owned(Box::new(evaluation)));
    let stopped = match (letters.inner.stopped, &result) {
        (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
        (stopped, _) => stopped,
    };
    ObservedWindowRun {
        result,
        stopped,
        undefined: letters.inner.undefined,
    }
}

struct PackageWindowLetters<'a> {
    inner: PackageLetters<'a>,
    valuations: WindowValuations<'a>,
}

impl TemporalLetters for PackageWindowLetters<'_> {
    fn begin_position(
        &mut self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(), LetterStop> {
        if self
            .valuations
            .silent_from
            .is_some_and(|first| position.index() >= first)
        {
            return Ok(());
        }
        self.inner.begin_position(position, ctx)
    }

    #[implements("FR-531-AC-78")]
    fn valuation_with_window_visits(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
        visit: &mut dyn FnMut(&mut EvalContext<'_>) -> Result<(), LetterStop>,
    ) -> Result<Valuation, LetterStop> {
        if self.inner.aggregates.is_some()
            && matches!(
                self.inner.clause.formula().nodes().get(atom.index()),
                Some(FormulaNode::Aggregate)
            )
            && !self
                .valuations
                .silent_from
                .is_some_and(|first| position.index() >= first)
        {
            let absent = u64::try_from(atom.index())
                .is_ok_and(|atom| self.valuations.absent.contains(&(position.index(), atom)));
            if absent {
                return Ok(Valuation::Missing);
            }
            let reading = self.inner.aggregate_valuation(atom, position, ctx, visit)?;
            if let Valuation::Undefined(cause) = &reading {
                self.inner
                    .note_undefined(ObservedLocus::Atom(atom), position, cause);
            }
            return Ok(reading);
        }
        self.valuation(atom, position, ctx)
    }

    #[implements("FR-194-AC-16")]
    fn aggregate_lag(&self, atom: FormulaNodeId) -> Option<i128> {
        let (aggregates, _) = self.inner.aggregates?;
        let checked = aggregates.get(&atom.index())?;
        let AggregateWindow::Duration(window) = &checked.window() else {
            return None;
        };
        let lower = &window.lower();
        // A bound that does not convert reads as 0, the latest window end:
        // the most conservative reading, never a window taken as complete.
        Some(super::numbers::lag_ceiling(lower.numerator(), lower.denominator()).unwrap_or(0))
    }

    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        if self
            .valuations
            .silent_from
            .is_some_and(|first| position.index() >= first)
        {
            return Ok(AtomReading::False);
        }
        self.inner.atom(atom, position, ctx)
    }

    fn valuation(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Valuation, LetterStop> {
        let atom_index = u64::try_from(atom.index()).map_err(|_| {
            LetterStop::Fault(InternalFault::new("temporal.observed", "atom-in-u64"))
        })?;
        if self
            .valuations
            .absent
            .contains(&(position.index(), atom_index))
        {
            return Ok(Valuation::Missing);
        }
        self.atom(atom, position, ctx).map(Valuation::from)
    }

    fn atom_class(&self, atom: FormulaNodeId) -> usize {
        self.valuations
            .classes
            .get(atom.index())
            .copied()
            .unwrap_or(atom.index())
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        self.inner.activation(position, ctx)
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, LetterStop> {
        self.inner.captures(position, ctx)
    }

    fn reads_captures(&self, atom: FormulaNodeId) -> bool {
        self.inner.reads_captures(atom)
    }

    fn select_activation(&mut self, activation: TemporalPosition) -> Result<(), LetterStop> {
        self.inner.select_activation(activation)
    }
}

/// [`observed_valuation`] for a clause a checked package carries: its `holds`
/// atoms and guard read through the package's own evaluator `evaluator`,
/// the clause's formula and activation from its package form `clause`, whose
/// node is `key`. A clause with captures is not read.
///
/// # Errors
///
/// [`ValuationStop`], as for [`observed_valuation`].
pub fn package_observed_valuation(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    ctx: &mut EvalContext<'_>,
) -> Result<ObservedValuation, ValuationStop> {
    package_observed_valuation_with_context(evaluator, clause, key, samples, trace, ctx, None)
}

fn package_observed_valuation_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    ctx: &mut EvalContext<'_>,
    context: Option<PackageUseContext<'_>>,
) -> Result<ObservedValuation, ValuationStop> {
    let classes = package_atom_classes(
        evaluator,
        clause,
        key,
        context.map(|context| context.claim),
        ctx,
    );
    let mut letters = PackageLetters {
        classes: classes.values,
        _classes_lease: classes.lease,
        classes_stop: classes.stop,
        aggregates: None,
        context,
        evaluator,
        clause,
        key,
        positions: PackagePositions::Samples(samples),
        timestamped_trace: None,
        absent: &[],
        trace,
        empty: ObjectEnvironment::default(),
        stopped: None,
        undefined: None,
        activated: false,
        fixed: BTreeMap::new(),
        active: None,
    };
    let result = letters_valuation(clause, &mut letters, trace, ctx);
    match letters.stopped {
        Some(HoldsStop::Use(failure)) => Err(ValuationStop::Use(failure)),
        Some(HoldsStop::UseAt { failure, slot }) => Err(ValuationStop::UseAt { failure, slot }),
        _ => result,
    }
}

/// Evaluate a finite record trace with its admitted aggregate facts. A supplied
/// consuming owner is used unchanged; no native allowance is manufactured.
///
#[implements("FR-531-AC-76")]
pub fn evaluate_package_positions_with_aggregates(
    input: PackagePositionsInput<'_, '_>,
    aggregates: &PackagePositionAggregates<'_>,
    consuming: Option<PackageUseContext<'_>>,
) -> ObservedRun {
    package_positions_run(
        input,
        false,
        false,
        consuming,
        Some((aggregates.facts, aggregates.max_window_values)),
    )
}

/// Evaluate package holds conditions without an aggregate fact map.
pub fn evaluate_package_positions(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    ctx: &mut EvalContext<'_>,
) -> ObservedRun {
    evaluate_package_positions_with_context(
        evaluator,
        clause,
        key,
        PackagePositions::Samples(samples),
        trace,
        ctx,
        None,
    )
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
///
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_package_positions_for_use(
    input: PackagePositionsInput<'_, '_>,
    context: PackageUseContext<'_>,
) -> ObservedRun {
    package_positions_run(input, false, false, Some(context), None)
}

/// Evaluate the ordinary package request using its original optional claim.
///
/// The selected closed sample uses TL within the same observed letter reader.
pub fn evaluate_ordinary_package_sample(
    input: PackagePositionsInput<'_, '_>,
    context: Option<PackageUseContext<'_>>,
) -> ObservedRun {
    package_positions_run(input, false, true, context, None)
}

fn evaluate_package_positions_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: TemporalTrace,
    ctx: &mut EvalContext<'_>,
    context: Option<PackageUseContext<'_>>,
) -> ObservedRun {
    package_positions_run(
        PackagePositionsInput {
            evaluator,
            clause,
            key,
            positions,
            trace,
            ctx,
        },
        false,
        false,
        context,
        None,
    )
}

/// [`evaluate_package_positions`] that also finds the decisive atom of a
/// violation (FR-330 "The decisive atom") on the same evaluator and context.
pub fn evaluate_package_positions_decisive(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: TemporalTrace,
    ctx: &mut EvalContext<'_>,
) -> ObservedRun {
    evaluate_package_positions_decisive_with_context(
        evaluator, clause, key, positions, trace, ctx, None,
    )
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
///
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_package_positions_decisive_for_use(
    input: PackagePositionsInput<'_, '_>,
    context: PackageUseContext<'_>,
) -> ObservedRun {
    let PackagePositionsInput {
        evaluator,
        clause,
        key,
        positions,
        trace,
        ctx,
    } = input;
    evaluate_package_positions_decisive_with_context(
        evaluator,
        clause,
        key,
        positions,
        trace,
        ctx,
        Some(context),
    )
}

fn evaluate_package_positions_decisive_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: TemporalTrace,
    ctx: &mut EvalContext<'_>,
    context: Option<PackageUseContext<'_>>,
) -> ObservedRun {
    package_positions_run(
        PackagePositionsInput {
            evaluator,
            clause,
            key,
            positions,
            trace,
            ctx,
        },
        true,
        false,
        context,
        None,
    )
}

#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
#[implements("FR-531-AC-76")]

fn package_positions_run(
    input: PackagePositionsInput<'_, '_>,
    seek: bool,
    ordinary_temporal: bool,
    context: Option<PackageUseContext<'_>>,
    aggregates: Option<(
        &BTreeMap<usize, filament_checked::model::temporal::CheckedAggregate>,
        u64,
    )>,
) -> ObservedRun {
    let PackagePositionsInput {
        evaluator,
        clause,
        key,
        positions,
        trace,
        ctx,
    } = input;
    if context.is_some_and(|context| !evaluator.matches_package_instance(context.package)) {
        return ObservedRun {
            inactive: false,
            result: Err(TemporalRefusal::PackageInstanceMismatch),
            stopped: None,
            undefined: None,
            decisive: None,
            captures: Vec::new(),
        };
    }
    let classes = package_atom_classes(
        evaluator,
        clause,
        key,
        context.map(|context| context.claim),
        ctx,
    );
    let mut letters = PackageLetters {
        classes: classes.values,
        _classes_lease: classes.lease,
        classes_stop: classes.stop,
        aggregates,
        context,
        evaluator,
        clause,
        key,
        positions,
        timestamped_trace: None,
        absent: &[],
        trace,
        empty: ObjectEnvironment::default(),
        stopped: None,
        undefined: None,
        activated: false,
        fixed: BTreeMap::new(),
        active: None,
    };
    let closed_sample = if ordinary_temporal && matches!(positions, PackagePositions::Samples(_)) {
        super::evaluate_closed_sample_origin(clause, trace, &mut letters, ctx)
    } else {
        None
    };
    let (result, decisive, inactive) = match (closed_sample, super::observed_root_atom(clause), trace) {
        (Some(result), _, _) => (result, None, false),
        (None, Some(atom), TemporalTrace::Finite { len }) => {
            let (result, false_at) = super::evaluate_observed_root(clause, len, &mut letters, ctx);
            let decisive = false_at.map(|index| {
                Ok(Some(super::engine::DecisiveAtom {
                    atom,
                    position: TemporalPosition::new(index),
                }))
            });
            (result, decisive, false)
        }
        _ => super::engine::run_seeking(
            super::engine::Subject::of_clause(clause),
            trace,
            super::engine::Goal::Clause,
            seek,
            &mut letters,
            ctx,
        ),
    };
    // A refusal the result does not stop at was passed over: an activation
    // before it evaluated false, or an atom before it was undefined, and
    // that result is the run's (FR-327 "Refused condition").
    let stopped = match (letters.stopped, &result) {
        (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
        (stopped, _) => stopped,
    };
    ObservedRun {
        inactive,
        result,
        stopped,
        undefined: letters.undefined,
        decisive,
        captures: Vec::new(),
    }
}

/// [`observed_valuation`] over any letter source: each `holds` atom of
/// `clause` read through `letters` at every position of the closed finite
/// `trace`, the activation positions, and the formula's value at each, on
/// the one clause evaluator. A model behaviour's letters reach FR-931's
/// cross-evaluation through this entry.
///
/// # Errors
///
/// [`ValuationStop`], as for [`observed_valuation`].
pub fn letters_valuation<L: TemporalLetters>(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    letters: &mut L,
    trace: TemporalTrace,
    ctx: &mut EvalContext<'_>,
) -> Result<ObservedValuation, ValuationStop> {
    // A lasso reads its represented positions and is activated over the
    // unrolled word (FR-329): every unrolled position past the represented
    // ones reads the loop position it wraps to.
    let (len, unrolled) = match trace {
        TemporalTrace::Finite { len } => (len, len),
        TemporalTrace::Lasso { .. } => {
            let represented = trace
                .represented()
                .ok_or(ValuationStop::Refused(TemporalRefusal::TraceTooLong))?;
            let unrolled = super::engine::unrolling(clause, trace)
                .map_err(ValuationStop::Refused)?
                .positions;
            let unrolled = u64::try_from(unrolled)
                .map_err(|_| ValuationStop::Refused(TemporalRefusal::TraceTooLong))?;
            (represented, unrolled)
        }
    };
    let atoms: Vec<FormulaNodeId> = clause
        .formula()
        .nodes()
        .iter()
        .enumerate()
        .filter(|(_, node)| matches!(node, filament_checked::model::temporal::FormulaNode::Holds))
        .map(|(index, _)| FormulaNodeId::from_arena_index(index))
        .collect();
    let mut readings = Vec::new();
    let mut activations = Vec::new();
    #[cfg(feature = "test-support")]
    let profile_all_anchors = unrolled >= 512 && std::env::var_os("FSL_TL_PROFILE").is_some();
    #[cfg(feature = "test-support")]
    let mut native_anchor_evaluation_us = 0_u128;
    // Whether the guard of an `on each ... when` clause holds at each
    // represented position.
    let mut guards = Vec::new();
    for index in 0..unrolled {
        let position = TemporalPosition::new(index);
        if index < len {
            super::letters::enter_position(letters, position, ctx).map_err(|stop| match stop {
                LetterStop::PopulationRefused { at, refusal } => {
                    ValuationStop::Refused(TemporalRefusal::PopulationRefused { at, refusal })
                }
                other => ValuationStop::Letter(other),
            })?;
            let row = atoms
                .iter()
                .map(|atom| letters.atom(*atom, position, ctx))
                .collect::<Result<Vec<_>, _>>()
                .map_err(ValuationStop::Letter)?;
            readings.push(row);
            if matches!(clause.activation(), Activation::Each { guarded: true }) {
                guards.push(matches!(
                    letters
                        .activation(position, ctx)
                        .map_err(ValuationStop::Letter)?,
                    AtomReading::True
                ));
            }
        }
        let active = match clause.activation() {
            Activation::Origin => index == 0,
            Activation::Each { guarded: false } => true,
            Activation::Each { guarded: true } => {
                let represented = match trace {
                    TemporalTrace::Lasso { prefix, loop_len } if index >= len => {
                        prefix + (index - prefix) % loop_len
                    }
                    TemporalTrace::Finite { .. } | TemporalTrace::Lasso { .. } => index,
                };
                usize::try_from(represented)
                    .ok()
                    .and_then(|represented| guards.get(represented))
                    .copied()
                    .ok_or(ValuationStop::Refused(TemporalRefusal::TraceTooLong))?
            }
        };
        if active {
            #[cfg(feature = "test-support")]
            let evaluation_started = profile_all_anchors.then(std::time::Instant::now);
            let (result, _, _) = super::engine::run_seeking(
                super::engine::Subject::of_clause(clause),
                trace,
                super::engine::Goal::At(position),
                false,
                letters,
                ctx,
            );
            #[cfg(feature = "test-support")]
            if let Some(started) = evaluation_started {
                native_anchor_evaluation_us =
                    native_anchor_evaluation_us.saturating_add(started.elapsed().as_micros());
            }
            activations.push((position, result.map_err(ValuationStop::Refused)?));
        }
    }
    #[cfg(feature = "test-support")]
    if profile_all_anchors {
        eprintln!(
            "native-temporal-profile anchors={} per_anchor_evaluation_us={}",
            activations.len(),
            native_anchor_evaluation_us,
        );
    }
    Ok(ObservedValuation {
        atoms,
        readings,
        activations,
        trace,
    })
}

/// FR-820 "Summarized positions": the letter of the position `at` of a carried
/// clause state, read while the samples of the position's window
/// are still held: each `holds` atom and each window aggregate atom, the
/// aggregate read against the selected profile's positions or stamps of `trace`.
/// `Ok(None)` for a clause with a guard or captures, and for a reading that
/// does not reduce to a letter, which keep the sample. `valuations.absent`
/// names the `(position, atom)` valuations the observations hold none of: a
/// window holding such a member, or an anchor missing an atom, reads no
/// letter (FR-194-AC-17), so it keeps its sample. The same caller window limit
/// applies when reducing an anchor to its letter.
/// Native construction failure or context stop is returned to the caller;
/// other non-letter readings keep
/// their sample for the clause's ordinary evaluation.
///
/// # Errors
///
/// The original native construction failure or caller's context stop, including
/// cancellation, before a letter is returned.
#[implements(
    "FR-194-AC-2",
    "FR-194-AC-3",
    "FR-820-AC-2",
    "FR-643-AC-12",
    "FR-820-AC-3"
)]
pub fn read_anchor_letter(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    tape: &super::tape::LetterTape,
    trace: &TimestampedTrace,
    at: u64,
    valuations: WindowValuations<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<TapeLetter>, super::StreamStop> {
    let checked = clause.clause();
    if !checked.captures().is_empty()
        || matches!(checked.activation(), Activation::Each { guarded: true })
    {
        return Ok(None);
    }
    let (Ok(len), Ok(windows)) = (
        u64::try_from(trace.len()),
        aggregate_window_trace(clause, trace, &*ctx),
    ) else {
        return Ok(None);
    };
    let mut letters = ObservedLetters::over(
        package,
        clause,
        ObservedPositions::Tape {
            tape,
            captures: &[],
        },
        TemporalTrace::Finite { len },
        ctx,
    );
    letters.absent = valuations.absent;
    letters.max_window_values = valuations.max_window_values;
    letters.windows = Some(windows);
    let evaluator_clause = clause.clause();
    let formula = evaluator_clause.formula();
    let mut atoms = Vec::new();
    for (index, node) in formula.nodes().iter().enumerate() {
        if matches!(node, FormulaNode::Holds | FormulaNode::Aggregate) {
            let (Some(id), Ok(atom)) = (formula.node_id(index), u64::try_from(index)) else {
                return Ok(None);
            };
            if valuations.absent.contains(&(at, atom)) {
                return Ok(None);
            }
            let reading = match letters.atom(id, TemporalPosition::new(at), ctx) {
                Ok(reading) => reading,
                Err(LetterStop::NativeConstruction(outcome)) => {
                    return Err(super::StreamStop::NativeConstruction(outcome));
                }
                Err(LetterStop::Incomplete(incomplete)) => {
                    return Err(super::StreamStop::Incomplete(incomplete));
                }
                Err(LetterStop::Encoding(_)) => return Ok(None),
                Err(
                    LetterStop::FamilyIncomplete(_)
                    | LetterStop::PopulationRefused { .. }
                    | LetterStop::WindowLimit(_)
                    | LetterStop::Window(_)
                    | LetterStop::Fault(_)
                    | LetterStop::Refused,
                ) => return Ok(None),
            };
            let Some(reading) = super::tape::TapeReading::of(&reading) else {
                return Ok(None);
            };
            atoms.push((index, reading));
        }
    }
    Ok(Some(TapeLetter::new(atoms, None, false)))
}

mod package;
pub use package::*;
