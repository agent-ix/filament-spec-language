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

use ix_trace_rs::implements;

use std::collections::BTreeMap;

use filament_checked::model::temporal::{Activation, FormulaNode, FormulaNodeId, TemporalProfile};
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{Charge, ChargePoint, Meter, ObjectReference, Outcome, Rational, Value};
use filament_semantic_value::catalog::InternalFault;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::source::{self, AggregateWindow, TemporalClauseNode};

use super::engine::DecisiveSearch;
use super::finite_window::{evaluate_finite_window, TimestampedTrace, Valuation, WindowEvaluation};
use super::observed_aggregate;
use super::tape::{TapeEntry, TapeLetter, TapeReading};
use super::window::{
    AggregateAtom, WindowRead, WindowSource, WindowTrace, DEFAULT_MAX_WINDOW_VALUES,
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
    Use(fsl_package::occurrence_source::UseSourceRefusal),
    /// A contextual condition refused in its actual consuming slot.
    RefusedUse {
        /// The represented position where the refusal was read.
        at: TemporalPosition,
        /// The original evaluation, including any genuine callee body location.
        evaluation: Evaluation,
        /// The caller's actual consuming slot; this does not replace a callee root.
        slot: fsl_package::CheckedUseLocationSlot,
    },
    /// A contextual call failed in its actual consuming slot.
    FailedUse {
        /// The original evaluator admission or execution failure.
        failure: CallFailure,
        /// The actual consuming slot that initiated the call.
        slot: fsl_package::CheckedUseLocationSlot,
    },
    /// Exact attribution stopped at the caller's actual consuming slot.
    UseAt {
        /// The original source or native-accounting refusal.
        failure: fsl_package::occurrence_source::UseSourceRefusal,
        /// The actual consuming slot whose projection stopped.
        slot: fsl_package::CheckedUseLocationSlot,
    },
}

/// What [`evaluate_observed`] returns: the evaluator's result and, when a
/// condition stopped the run, why (the result is then the stop's fault).
#[derive(Debug)]
pub struct ObservedRun {
    /// A completed guarded clause over a closed trace or a lasso whose every
    /// guard was false. No instance exists, even though the formula scan
    /// holds. Open prefixes, unresolved guards and formula-at-position calls
    /// never establish this fact.
    pub inactive: bool,
    /// The evaluator's result.
    pub result: Result<TemporalOutcome, TemporalRefusal>,
    /// The condition stop that ended the run, if one did.
    pub stopped: Option<HoldsStop>,
    /// The first undefined reading, with its locus, trace position and cause.
    pub undefined: Option<FirstUndefined>,
    /// The violation's decisive atom, found by [`evaluate_observed_decisive`]
    /// on the run's own evaluator and meter; `None` for every other run.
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
    clause: &TemporalClauseNode,
    environments: &[ObjectEnvironment],
    trace: TemporalTrace,
    over: &ObjectReference,
    meter: &mut Meter,
) -> ObservedRun {
    evaluate_observed_goal(
        package,
        clause,
        ObservedPositions::Objects { environments, over },
        trace,
        (super::engine::Goal::Clause, false, None),
        meter,
    )
}

/// [`evaluate_observed`] that also finds the decisive atom of a violation
/// (FR-330 "The decisive atom") on the same evaluator and meter.
/// `silent_from` is the first silent sample of a progressed trace (FR-504):
/// it carries no observation and every `holds` atom there reads false.
pub fn evaluate_observed_decisive(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    environments: &[ObjectEnvironment],
    trace: TemporalTrace,
    over: &ObjectReference,
    silent_from: Option<u64>,
    meter: &mut Meter,
) -> ObservedRun {
    evaluate_observed_goal(
        package,
        clause,
        ObservedPositions::Objects { environments, over },
        trace,
        (super::engine::Goal::Clause, true, silent_from),
        meter,
    )
}

/// Evaluate the temporal formula at one represented position of an
/// observed trace. Unlike [`evaluate_observed`], this does not apply the
/// clause's activation rule: a replay packet names the position whose
/// claimed value is being checked (FR-331).
pub fn evaluate_observed_at(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    environments: &[ObjectEnvironment],
    trace: TemporalTrace,
    over: &ObjectReference,
    position: TemporalPosition,
    meter: &mut Meter,
) -> ObservedRun {
    evaluate_observed_goal(
        package,
        clause,
        ObservedPositions::Objects { environments, over },
        trace,
        (super::engine::Goal::At(position), false, None),
        meter,
    )
}

/// The shape of a timed trace of `stamps`, looping from `loop_start`.
fn timed_shape(stamps: &[Rational], loop_start: Option<&(u64, Rational)>) -> TemporalTrace {
    match loop_start {
        Some((start, _)) => TemporalTrace::Lasso {
            prefix: *start,
            loop_len: u64::try_from(stamps.len())
                .unwrap_or(u64::MAX)
                .saturating_sub(*start),
        },
        None => TemporalTrace::Finite {
            len: u64::try_from(stamps.len()).unwrap_or(u64::MAX),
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

/// The outcome of the timed clause `clause` over the stamps of a trace, its
/// letters read through `letters` (FR-234, FR-283).
#[implements("FR-259-AC-6", "FR-259-AC-7")]
fn timed_result<L: TemporalLetters + NoteUndefined>(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    letters: &mut L,
    (stamps, loop_start, through): (Vec<Rational>, Option<(u64, Rational)>, Option<Rational>),
    meter: &mut Meter,
) -> Result<TemporalOutcome, TemporalRefusal> {
    let represented = stamps.len();
    let trace = match (loop_start.clone(), through) {
        (Some((start, delay)), None) => super::TimedTrace::lasso(stamps, start, delay),
        (Some(_), Some(_)) => Err(TemporalRefusal::Fault(InternalFault::new(
            "temporal.timed",
            "lasso-has-no-through-boundary",
        ))),
        (None, Some(through)) => super::TimedTrace::through(stamps, through),
        (None, None) => super::TimedTrace::new(stamps),
    };
    trace.and_then(|trace| {
        let activation_positions: Vec<usize> = match (clause.activation(), loop_start.as_ref()) {
            (Activation::Origin, _) => vec![0],
            (Activation::Each { .. }, Some((start, _))) => (0..usize::try_from(*start)
                .unwrap_or(usize::MAX))
                .chain(
                    (0..represented.saturating_sub(usize::try_from(*start).unwrap_or(0)))
                        .map(|offset| represented.saturating_add(offset)),
                )
                .collect(),
            (Activation::Each { .. }, None) => (0..represented).collect(),
        };
        let guarded = matches!(clause.activation(), Activation::Each { guarded: true });
        let mut pending = false;
        for index in activation_positions {
            let at = TemporalPosition::new(u64::try_from(index).unwrap_or(u64::MAX));
            if guarded {
                match letters.activation(at, meter) {
                    Ok(AtomReading::True) => {}
                    Ok(AtomReading::False) => continue,
                    Ok(AtomReading::Undefined(cause)) => {
                        letters.note_undefined(ObservedLocus::Activation, at, &cause);
                        return Ok(TemporalOutcome::Undefined(UndefinedEvaluation {
                            at,
                            cause,
                        }));
                    }
                    Err(LetterStop::Refused) => {
                        return Err(TemporalRefusal::ConditionRefused { at });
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
                    Err(LetterStop::Encoding(error)) => {
                        return Err(TemporalRefusal::Encoding(error))
                    }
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
                match letters.captures(at, meter) {
                    Ok(CaptureReading::Fixed) => {}
                    Ok(CaptureReading::Undefined { capture, cause }) => {
                        letters.note_undefined(ObservedLocus::Capture(capture), at, &cause);
                        return Ok(TemporalOutcome::Undefined(UndefinedEvaluation {
                            at,
                            cause,
                        }));
                    }
                    Err(LetterStop::Refused) => {
                        return Err(TemporalRefusal::ConditionRefused { at });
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
                    Err(LetterStop::Encoding(error)) => {
                        return Err(TemporalRefusal::Encoding(error))
                    }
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
            match super::evaluate_timed_at(clause, &trace, at, &mut *letters, meter)? {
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
    })
}

/// Evaluate one timed clause formula at an observed position, using the
/// admitted object environments as its letters (FR-234, FR-283).
pub fn evaluate_observed_timed(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    positions: ObservedPositions<'_>,
    stamps: Vec<Rational>,
    loop_start: Option<(u64, Rational)>,
    through: Option<Rational>,
    meter: &mut Meter,
) -> ObservedRun {
    let shape = timed_shape(&stamps, loop_start.as_ref());
    let mut letters = ObservedLetters::over(package, clause, positions, shape);
    let evaluator_clause = clause.clause().evaluator_view();
    let closed = loop_start.is_some() || through.is_some();
    let result = timed_result(
        &evaluator_clause,
        &mut letters,
        (stamps, loop_start, through),
        meter,
    );
    let stopped = match (letters.stopped, &result) {
        (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
        (stopped, _) => stopped,
    };
    let inactive = closed
        && matches!(
            clause.clause().evaluator_view().activation(),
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

/// [`evaluate_observed_timed`] for a clause a checked package carries: its
/// atoms and guard read through the package's own evaluator `evaluator`, the
/// clause from its package form `clause`, whose node is `key`. A clause with
/// captures is not read.
pub fn evaluate_package_timed(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    timing: (Vec<Rational>, Option<(u64, Rational)>, Option<Rational>),
    meter: &mut Meter,
) -> ObservedRun {
    evaluate_package_timed_with_context(evaluator, clause, key, positions, timing, meter, None)
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_package_timed_for_use(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    timing: (Vec<Rational>, Option<(u64, Rational)>, Option<Rational>),
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    native_budget: &std::sync::Mutex<fsl_package::NativeJoinBudget>,
) -> ObservedRun {
    evaluate_package_timed_with_context(
        evaluator,
        clause,
        key,
        positions,
        timing,
        meter,
        Some(PackageUseContext {
            claim,
            budget: native_budget,
        }),
    )
}

fn evaluate_package_timed_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    (stamps, loop_start, through): (Vec<Rational>, Option<(u64, Rational)>, Option<Rational>),
    meter: &mut Meter,
    context: Option<PackageUseContext<'_>>,
) -> ObservedRun {
    let shape = timed_shape(&stamps, loop_start.as_ref());
    let mut letters = PackageLetters {
        aggregates: None,
        window_stamps: None,
        absent: &[],
        context,
        evaluator,
        clause,
        key,
        positions,
        trace: shape,
        empty: ObjectEnvironment::default(),
        stopped: None,
        undefined: None,
        activated: false,
        fixed: BTreeMap::new(),
        active: None,
    };
    let closed = loop_start.is_some() || through.is_some();
    let result = timed_result(clause, &mut letters, (stamps, loop_start, through), meter);
    let stopped = match (letters.stopped, &result) {
        (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
        (stopped, _) => stopped,
    };
    let inactive = closed
        && matches!(clause.activation(), Activation::Each { guarded: true })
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
    Tape(&'a super::tape::LetterTape),
    /// FR-820: snapshot positions read once into a letter tape. A letter is
    /// read from the tape; a position the tape holds as its object environment
    /// is read there with the `over` parameter bound to `over`. Position `p`
    /// of the run is the tape's entry `from + p`, so a run can read a slice
    /// of the tape.
    ObjectTape {
        /// The tape.
        tape: &'a super::tape::LetterTape,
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
    clause: &TemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: TemporalTrace,
    silent_from: Option<u64>,
    meter: &mut Meter,
) -> ObservedRun {
    evaluate_observed_goal(
        package,
        clause,
        positions,
        trace,
        (super::engine::Goal::Clause, false, silent_from),
        meter,
    )
}

/// [`evaluate_sampled_finite_window`] over any represented positions,
/// a letter tape of record samples included (FR-820).
pub fn evaluate_positions_finite_window(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
) -> ObservedWindowRun {
    evaluate_window_over(package, clause, positions, trace, valuations, meter)
}

/// [`evaluate_observed`] over record samples (FR-641): `samples` holds the
/// sample of each represented position, prefix first, then loop. A violation
/// is not searched for a decisive atom.
pub fn evaluate_sampled(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    samples: &[Value],
    trace: TemporalTrace,
    silent_from: Option<u64>,
    meter: &mut Meter,
) -> ObservedRun {
    evaluate_observed_goal(
        package,
        clause,
        ObservedPositions::Samples(samples),
        trace,
        (super::engine::Goal::Clause, false, silent_from),
        meter,
    )
}

fn evaluate_observed_goal(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: TemporalTrace,
    (goal, seek, silent_from): (super::engine::Goal, bool, Option<u64>),
    meter: &mut Meter,
) -> ObservedRun {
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
        classes: &[],
        silent_from,
        fixed: BTreeMap::new(),
        active: None,
        windows: None,
        activated: false,
    };
    let evaluator_clause = clause.clause().evaluator_view();
    let (result, decisive, inactive) = super::engine::run_seeking(
        super::engine::Subject::of_clause(&evaluator_clause),
        trace,
        goal,
        seek,
        &mut letters,
        meter,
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
    pub result: Result<WindowEvaluation, TemporalRefusal>,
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
    clause: &TemporalClauseNode,
    environments: &[ObjectEnvironment],
    trace: &TimestampedTrace,
    over: &ObjectReference,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
) -> ObservedWindowRun {
    evaluate_window_over(
        package,
        clause,
        ObservedPositions::Objects { environments, over },
        trace,
        valuations,
        meter,
    )
}

/// [`evaluate_observed_finite_window`] over record samples (FR-641):
/// `samples` holds the sample of each position of `trace` in canonical order.
pub fn evaluate_sampled_finite_window(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    samples: &[Value],
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
) -> ObservedWindowRun {
    evaluate_window_over(
        package,
        clause,
        ObservedPositions::Samples(samples),
        trace,
        valuations,
        meter,
    )
}

/// The aggregate window follows the clause's selected position or timestamp profile.
#[implements("FR-194-AC-2", "FR-194-AC-14")]
fn aggregate_window_trace(
    clause: &TemporalClauseNode,
    trace: &TimestampedTrace,
) -> Result<WindowTrace, super::window::WindowRefusal> {
    if clause.clause().evaluator_view().profile() == TemporalProfile::EventPositionFalseExtension {
        Ok(WindowTrace::positions(
            u64::try_from(trace.len()).unwrap_or(u64::MAX),
        ))
    } else {
        trace.timed_window_trace()
    }
}

#[implements("FR-194-AC-2", "FR-194-AC-3")]
fn evaluate_window_over(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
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
        classes: valuations.classes,
        silent_from: valuations.silent_from,
        fixed: BTreeMap::new(),
        active: None,
        windows: None,
        activated: false,
    };
    // A window aggregate is read as an atom of its own (FR-194 "Evaluation"):
    // a clause that holds one reads its duration window against the stamps of
    // the admitted trace.
    let evaluator_clause = clause.clause().evaluator_view();
    let aggregated = evaluator_clause
        .formula()
        .nodes()
        .iter()
        .any(|node| matches!(node, FormulaNode::Aggregate));
    if aggregated {
        match aggregate_window_trace(clause, trace) {
            Ok(windows) => letters.windows = Some(windows),
            Err(refusal) => {
                return ObservedWindowRun {
                    result: Err(TemporalRefusal::Window(refusal)),
                    stopped: None,
                    undefined: None,
                };
            }
        }
    }
    let facts = match positions {
        ObservedPositions::Tape(_) => crate::temporal::facts::ClauseFacts::of_checked_letters(
            &clause.clause().evaluator_view(),
        ),
        ObservedPositions::Objects { .. } | ObservedPositions::ObjectTape { .. } => {
            crate::temporal::facts::ClauseFacts::of_checked(&clause.clause().evaluator_view())
        }
        ObservedPositions::Samples(_) => crate::temporal::facts::ClauseFacts::of_checked_letters(
            &clause.clause().evaluator_view(),
        ),
    };
    let result = evaluate_finite_window(&facts, trace, &mut letters, meter);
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
    state: Option<super::finite_window::WindowState>,
    /// The first undefined reading of each earlier evaluation: a summarized
    /// activation is not read again, so the reading an `Undefined` verdict
    /// names may come from an earlier step.
    undefined: Option<FirstUndefined>,
}

impl CarriedWindow {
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
        clause: &TemporalClauseNode,
        positions: ObservedPositions<'_>,
        trace: &TimestampedTrace,
        valuations: WindowValuations<'_>,
        meter: &mut Meter,
    ) -> ObservedWindowRun {
        let facts = match positions {
            ObservedPositions::Tape(_) => crate::temporal::facts::ClauseFacts::of_checked_letters(
                &clause.clause().evaluator_view(),
            ),
            ObservedPositions::Objects { .. }
            | ObservedPositions::ObjectTape { .. }
            | ObservedPositions::Samples(_) => {
                crate::temporal::facts::ClauseFacts::of_checked(&clause.clause().evaluator_view())
            }
        };
        let mut state = match self.state.clone() {
            Some(state) => state,
            None => match super::finite_window::WindowState::open(
                &facts,
                trace.clause_identity().to_owned(),
                trace.clock().clone(),
            ) {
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
        for position in trace.positions().get(state.len()..observed).unwrap_or(&[]) {
            state.admit(position.clone());
        }
        let admitted = state.clone();
        let silent = trace.positions().get(observed..).unwrap_or(&[]);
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
            classes: valuations.classes,
            silent_from: valuations.silent_from,
            fixed: BTreeMap::new(),
            active: None,
            windows: None,
            activated: false,
        };
        // FR-194 "Evaluation": a window aggregate reads the stamps of the
        // admitted trace, so a carried run reads the contents the one-shot
        // run reads.
        let evaluator_clause = clause.clause().evaluator_view();
        if evaluator_clause
            .formula()
            .nodes()
            .iter()
            .any(|node| matches!(node, FormulaNode::Aggregate))
        {
            match aggregate_window_trace(clause, trace) {
                Ok(windows) => letters.windows = Some(windows),
                Err(refusal) => {
                    return ObservedWindowRun {
                        result: Err(TemporalRefusal::Window(refusal)),
                        stopped: None,
                        undefined: None,
                    };
                }
            }
        }
        let result = state.evaluate(
            &facts,
            silent,
            *trace.progress(),
            *trace.asserted(),
            &mut letters,
            meter,
        );
        let stopped = match (letters.stopped, &result) {
            (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
            (stopped, _) => stopped,
        };
        let earlier = self.undefined.clone();
        let undefined = match (&result, letters.undefined, earlier) {
            (
                Ok(WindowEvaluation {
                    verdict: super::finite_window::WindowVerdict::Undefined(named),
                    ..
                }),
                fresh,
                earlier,
            ) => [fresh, earlier]
                .into_iter()
                .flatten()
                .find(|first| first.position == named.at),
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
    clause: &'a TemporalClauseNode,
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
    classes: &'a [usize],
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

impl<'a> ObservedLetters<'a> {
    /// Letters over `positions` of `trace`, reading no silent sample, absent
    /// valuation or atom class.
    pub(super) fn over(
        package: &'a CheckedPackage,
        clause: &'a TemporalClauseNode,
        positions: ObservedPositions<'a>,
        trace: TemporalTrace,
    ) -> Self {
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
            classes: &[],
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
            ObservedPositions::Tape(tape) => (tape, 0),
            ObservedPositions::ObjectTape { tape, from, .. } => (tape, from),
            ObservedPositions::Objects { .. } | ObservedPositions::Samples(_) => return None,
        };
        let index = u64::try_from(represented_slot(self.trace, position.index())?).ok()?;
        match tape.entry(index.checked_add(from)?)? {
            TapeEntry::Read(letter) | TapeEntry::Anchored(_, letter) => Some(letter),
            TapeEntry::Held(_) | TapeEntry::Object(_) => None,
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
    ) -> Result<(&ObjectEnvironment, Value), LetterStop> {
        let slot = represented_slot(self.trace, position.index());
        let found = match self.positions {
            ObservedPositions::Objects { environments, over } => slot
                .and_then(|slot| environments.get(slot))
                .map(|environment| (environment, Value::Reference(over.clone()))),
            ObservedPositions::Samples(samples) => slot
                .and_then(|slot| samples.get(slot))
                .map(|sample| (&self.empty, sample.clone())),
            ObservedPositions::Tape(tape) => slot
                .and_then(|slot| tape.entries().get(slot))
                .and_then(|entry| match entry {
                    TapeEntry::Held(sample) | TapeEntry::Anchored(sample, _) => {
                        Some((&self.empty, sample.clone()))
                    }
                    TapeEntry::Read(_) | TapeEntry::Object(_) => None,
                }),
            ObservedPositions::ObjectTape { tape, over, from } => slot
                .and_then(|slot| u64::try_from(slot).ok()?.checked_add(from))
                .and_then(|slot| tape.entry(slot))
                .and_then(|entry| match entry {
                    TapeEntry::Object(environment) => {
                        Some((&**environment, Value::Reference(over.clone())))
                    }
                    TapeEntry::Read(_) | TapeEntry::Held(_) | TapeEntry::Anchored(..) => None,
                }),
        };
        found.ok_or_else(|| {
            LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "position-has-an-environment",
            ))
        })
    }

    /// The reading of a condition's S6a `evaluation`; the fault codes name
    /// the condition (`HOLDS_CODES`, `ACTIVATION_CODES`). A refusal or a
    /// failed call is kept whole in `stopped` and ends the run.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn reading(
        stopped: &mut Option<HoldsStop>,
        position: TemporalPosition,
        evaluation: Result<Evaluation, CallFailure>,
        [failed, boolean]: [&'static str; 2],
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let stop =
            |code: &'static str| LetterStop::Fault(InternalFault::new("temporal.observed", code));
        let evaluation = match evaluation {
            Ok(evaluation) => evaluation,
            Err(failure) => {
                *stopped = Some(HoldsStop::Failed(failure));
                return Err(stop(failed));
            }
        };
        if let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = &evaluation.outcome {
            let outcome = crate::simulation::model::ClauseOutcome::family_refusal(
                cause.as_ref(),
                evaluation.location.as_ref(),
            );
            if outcome.allocation_stop().is_some() {
                return Err(LetterStop::NativeConstruction(outcome));
            }
        }
        let refused = matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Refused(_))
                | FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))
        );
        if refused {
            *stopped = Some(HoldsStop::Refused {
                at: position,
                evaluation,
            });
            return Err(LetterStop::Refused);
        }
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true))) => {
                Ok(AtomReading::True)
            }
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false))) => {
                Ok(AtomReading::False)
            }
            FamilyOutcome::Evaluated(Outcome::Completed(_)) => Err(stop(boolean)),
            FamilyOutcome::Evaluated(Outcome::Undefined(undefined)) => {
                Ok(AtomReading::Undefined(UndefinedCause::Kernel(undefined)))
            }
            FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => {
                Err(LetterStop::Incomplete(incomplete))
            }
            FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) => Err(
                match crate::semantic_incomplete::snapshot(cause.as_ref(), meter) {
                    Ok(snapshot) => LetterStop::FamilyIncomplete(snapshot),
                    Err(crate::semantic_incomplete::SnapshotFailure::Incomplete(incomplete)) => {
                        LetterStop::Incomplete(incomplete)
                    }
                    Err(crate::semantic_incomplete::SnapshotFailure::Allocation { requested }) => {
                        LetterStop::NativeConstruction(
                            crate::simulation::model::ClauseOutcome::Allocation {
                                requested,
                                location: None,
                            },
                        )
                    }
                },
            ),
            FamilyOutcome::Evaluated(Outcome::Refused(_))
            | FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_)) => Err(LetterStop::Refused),
            FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => Ok(
                AtomReading::Undefined(UndefinedCause::Family(cause.undefined_record())),
            ),
            #[cfg(seam_probe_eval_downstream)]
            FamilyOutcome::__SeamProbe => unreachable!("never constructed outside the probe build"),
        }
    }
}

impl TemporalLetters for ObservedLetters<'_> {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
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
        if self.windows.is_some()
            && source::temporal_aggregate_conditions(self.clause, atom.index()).is_some()
        {
            let mut visit = |meter: &mut Meter| {
                meter
                    .charge(Charge::new(ChargePoint::TemporalVisit))
                    .map_err(LetterStop::Incomplete)
            };
            return match self.read_aggregate(atom, position, meter, &mut visit)? {
                Valuation::True => Ok(AtomReading::True),
                Valuation::False => Ok(AtomReading::False),
                Valuation::Undefined(cause) => Ok(AtomReading::Undefined(cause)),
                Valuation::Missing => Err(LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "aggregate-sample-is-present",
                ))),
            };
        }
        let (objects, over) = self.subject(position)?;
        let captures = self.active_captures()?;
        let named = crate::value::HoldsAtom::of_source(self.clause, atom).ok_or_else(|| {
            LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "atom-is-a-formula-use",
            ))
        })?;
        let claim = filament_semantic_value::provenance::OccurrenceKey::new(
            self.clause.identity(),
            self.clause.claim().clone(),
        );
        let evaluation = crate::value::evaluate_holds_at_claim(
            self.package,
            &named,
            over,
            captures,
            objects,
            meter,
            &claim,
        );
        let reading = Self::reading(&mut self.stopped, position, evaluation, HOLDS_CODES, meter)?;
        if let AtomReading::Undefined(cause) = &reading {
            self.note(|| ObservedLocus::Atom(atom), position, cause);
        }
        Ok(reading)
    }

    fn valuation_with_window_visits(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
        visit: &mut dyn FnMut(&mut Meter) -> Result<(), LetterStop>,
    ) -> Result<Valuation, LetterStop> {
        if self.windows.is_some()
            && source::temporal_aggregate_conditions(self.clause, atom.index()).is_some()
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
            return self.read_aggregate(atom, position, meter, visit);
        }
        self.valuation(atom, position, meter)
    }

    fn aggregate_lag(&self, atom: FormulaNodeId) -> Option<i128> {
        duration_lag(&source::temporal_aggregate(self.clause, atom.index())?.window)
    }

    fn valuation(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<Valuation, LetterStop> {
        let key = u64::try_from(atom.index())
            .map(|atom| (position.index(), atom))
            .map_err(|_| {
                LetterStop::Fault(InternalFault::new("temporal.observed", "atom-in-u64"))
            })?;
        if self.absent.contains(&key) {
            return Ok(Valuation::Missing);
        }
        self.atom(atom, position, meter).map(Valuation::from)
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
        meter: &mut Meter,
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
            let (objects, over) = self.subject(position)?;
            let claim = filament_semantic_value::provenance::OccurrenceKey::new(
                self.clause.identity(),
                self.clause.claim().clone(),
            );
            let evaluation = crate::value::evaluate_guard_at_claim(
                self.package,
                &self.clause.identity(),
                over,
                objects,
                meter,
                &claim,
            );
            Self::reading(
                &mut self.stopped,
                position,
                evaluation,
                ACTIVATION_CODES,
                meter,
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
        meter: &mut Meter,
    ) -> Result<CaptureReading, LetterStop> {
        if let Some(letter) = self.taped(position) {
            return if letter.captures() {
                Ok(CaptureReading::Fixed)
            } else {
                Err(LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "tape-letter-reads-the-captures",
                )))
            };
        }
        self.fix_captures(position, meter)
    }

    fn reads_captures(&self, atom: FormulaNodeId) -> bool {
        source::temporal_atom_reads_captures(self.clause, atom.index())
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
        meter: &mut Meter,
        visit: &mut dyn FnMut(&mut Meter) -> Result<(), LetterStop>,
    ) -> Result<Valuation, LetterStop> {
        let stop =
            |code: &'static str| LetterStop::Fault(InternalFault::new("temporal.observed", code));
        let (Some(windows), Some(samples)) = (
            self.windows.as_ref(),
            match self.positions {
                ObservedPositions::Samples(samples) => {
                    Some(observed_aggregate::Held::Listed(samples))
                }
                ObservedPositions::Tape(tape) => Some(observed_aggregate::Held::Tape(tape)),
                ObservedPositions::Objects { .. } | ObservedPositions::ObjectTape { .. } => None,
            },
        ) else {
            return Err(stop("aggregate-reads-samples-with-a-stamped-trace"));
        };
        let expressions = source::temporal_aggregate_conditions(self.clause, atom.index())
            .ok_or_else(|| stop("atom-is-an-aggregate"))?;
        let checked = source::temporal_aggregate(self.clause, atom.index())
            .ok_or_else(|| stop("aggregate-term-retained"))?;
        let sample = usize::try_from(position.index())
            .ok()
            .and_then(|slot| samples.get(slot))
            .ok_or_else(|| stop("position-has-a-sample"))?;
        let captures = self.active_captures()?.to_vec();
        let mut bindings = vec![sample.clone()];
        if self.clause.clause().trigger().is_some() {
            bindings.push(sample.clone());
        }
        bindings.extend(captures.iter().cloned());
        let mut refused = None;
        let reading = observed_aggregate::read(
            self.package,
            expressions.threshold,
            bindings,
            &mut refused,
            meter,
        );
        let threshold = match reading {
            Ok(observed_aggregate::Reading::Defined(value)) => {
                observed_aggregate::magnitude(value)?
            }
            Ok(observed_aggregate::Reading::Undefined(cause)) => {
                self.note(|| ObservedLocus::Atom(atom), position, &cause);
                return Ok(Valuation::Undefined(cause));
            }
            Err(LetterStop::Refused) => return Err(self.refuse(refused, position)),
            Err(other) => return Err(other),
        };
        let aggregate = AggregateAtom::of_checked(checked, threshold)
            .map_err(|_| stop("checked-aggregate-term-is-valid"))?;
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
            meter,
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
        if self.clause.clause().captures().next().is_none() {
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

    /// FR-337 "Capture observation": the clause's captures at `position`, in
    /// source order, each through the clause evaluator with the `over`
    /// parameter and the trigger binder both `over` and each earlier capture
    /// bound to its value.
    fn fix_captures(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<CaptureReading, LetterStop> {
        let clause = self.clause.clause();
        if clause.captures().next().is_none() {
            return Ok(CaptureReading::Fixed);
        }
        let (objects, over) = self.subject(position)?;
        let binders = 1 + usize::from(clause.trigger().is_some());
        let mut values: Vec<Value> = Vec::new();
        for (index, (name, _)) in clause.captures().enumerate() {
            let (body, slots) = self.clause.capture(index).ok_or_else(|| {
                LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "clause-has-its-typed-captures",
                ))
            })?;
            let mut arguments = vec![over.clone(); binders];
            arguments.extend(values.iter().cloned());
            let evaluation = evaluate_capture(
                self.package,
                &Capture { body, slots },
                objects,
                arguments,
                None,
                meter,
            )
            .map_err(LetterStop::Fault)?;
            if let FamilyOutcome::Evaluated(Outcome::Completed(value)) = &evaluation.outcome {
                values.push(value.clone());
                continue;
            }
            return match Self::reading(
                &mut self.stopped,
                position,
                Ok(evaluation),
                CAPTURE_CODES,
                meter,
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
const CAPTURE_CODES: [&str; 2] = [
    "capture-initializer-call-failed",
    "capture-initializer-completes-a-value",
];

/// One capture's initializer as a predicate of the clause evaluator.
struct Capture<'n> {
    body: fsl_semantics::source::CheckedNode<'n>,
    slots: usize,
}

impl fsl_semantics::source::StatePredicate for Capture<'_> {
    fn body(&self) -> Option<fsl_semantics::source::CheckedNode<'_>> {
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
/// [`StreamStop`](super::StreamStop) when `meter` runs out; the stream is
/// unchanged.
pub fn push_sample(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    stream: &mut super::ClauseStream,
    sample: &Value,
    meter: &mut Meter,
) -> Result<SampleStop, super::StreamStop> {
    push_position(
        package,
        clause,
        stream,
        ObservedPositions::Samples(std::slice::from_ref(sample)),
        meter,
    )
}

/// FR-820: read the snapshot position whose object environment is
/// `environment` as the next position of `stream`, with the clause's `over`
/// parameter bound to `over`: the streaming form of [`evaluate_observed`] over
/// a `Finite` trace.
///
/// # Errors
///
/// [`StreamStop`](super::StreamStop) when `meter` runs out; the stream is
/// unchanged.
pub fn push_object(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    stream: &mut super::ClauseStream,
    (environment, over): (&ObjectEnvironment, &ObjectReference),
    meter: &mut Meter,
) -> Result<SampleStop, super::StreamStop> {
    push_position(
        package,
        clause,
        stream,
        ObservedPositions::Objects {
            environments: std::slice::from_ref(environment),
            over,
        },
        meter,
    )
}

/// Read the one position `positions` holds as the next position of `stream`.
fn push_position(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    stream: &mut super::ClauseStream,
    positions: ObservedPositions<'_>,
    meter: &mut Meter,
) -> Result<SampleStop, super::StreamStop> {
    let index = stream.len();
    let mut letters =
        ObservedLetters::over(package, clause, positions, TemporalTrace::Finite { len: 1 });
    stream.push(
        &clause.clause().evaluator_view(),
        &mut letters,
        TemporalPosition::new(0),
        meter,
    )?;
    Ok(SampleStop::of(letters, index))
}

/// FR-820: read the record sample `sample` at position `index` again for
/// the stop it meets, as [`push_sample`] read it.
pub fn read_sample_stop(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    sample: &Value,
    index: u64,
    meter: &mut Meter,
) -> SampleStop {
    read_position_stop(
        package,
        clause,
        ObservedPositions::Samples(std::slice::from_ref(sample)),
        index,
        meter,
    )
}

/// FR-820: read the snapshot position `index`, whose object environment is
/// `environment`, again for the stop it meets, as [`push_object`] read it.
pub fn read_object_stop(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    (environment, over): (&ObjectEnvironment, &ObjectReference),
    index: u64,
    meter: &mut Meter,
) -> SampleStop {
    read_position_stop(
        package,
        clause,
        ObservedPositions::Objects {
            environments: std::slice::from_ref(environment),
            over,
        },
        index,
        meter,
    )
}

fn read_position_stop(
    package: &CheckedPackage,
    clause: &TemporalClauseNode,
    positions: ObservedPositions<'_>,
    index: u64,
    meter: &mut Meter,
) -> SampleStop {
    let mut letters =
        ObservedLetters::over(package, clause, positions, TemporalTrace::Finite { len: 1 });
    let checked = clause.clause().evaluator_view();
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
        meter,
    );
    SampleStop::of(letters, index)
}

/// The snapshot tape a decisive descent reads: the tape, the object bound to
/// the clause's `over` parameter, and the tape entry the descent starts at.
#[derive(Clone, Copy, Debug)]
pub struct DescentSlice<'a> {
    /// The tape.
    pub tape: &'a super::tape::LetterTape,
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
    clause: &TemporalClauseNode,
    slice: DescentSlice<'_>,
    (len, at, silent_from): (u64, u64, Option<u64>),
    meter: &mut Meter,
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
        meter,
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
    use filament_exact::{CheckedInvariantCause, LimitKind, Meter, Refusal, ScalarLimits};
    use filament_semantic_value::catalog::projection::{FieldFormatter, ProjectionFailure};
    use filament_semantic_value::incomplete::IncompleteCoded;
    use ix_trace_rs::trace;

    use super::*;

    #[derive(Debug)]
    struct ProjectedCause;

    impl IncompleteCoded for ProjectedCause {
        fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
            filament_semantic_value::catalog::CatalogCode::new(
                "incomplete_population",
                "missing-required-artifact",
            )
        }

        fn project_incomplete_fields(
            &self,
            output: &mut FieldFormatter<'_>,
        ) -> Result<Option<()>, ProjectionFailure> {
            output.text("member", "sender")?;
            Ok(Some(()))
        }
    }

    #[test]
    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    fn observed_condition_snapshot_preserves_funded_fields() {
        let mut stopped = None;
        let evaluation = Evaluation {
            outcome: FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(Box::new(
                ProjectedCause,
            ))),
            location: None,
            losses: Vec::new(),
            frame_depth: 0,
            peak_live_occurrences: 0,
        };
        let mut meter = Meter::new(crate::test_support::scalar_limits());
        let result = ObservedLetters::reading(
            &mut stopped,
            TemporalPosition::new(1),
            Ok(evaluation),
            HOLDS_CODES,
            &mut meter,
        );
        assert_eq!(
            result,
            Err(LetterStop::FamilyIncomplete(
                crate::semantic_incomplete::SemanticIncomplete {
                    code: "incomplete_population".to_owned(),
                    cause: "missing-required-artifact".to_owned(),
                    fields: Some([("member".to_owned(), "sender".to_owned())].into()),
                    occurrence_index: None,
                }
            ))
        );
        assert!(meter.consumed(LimitKind::ProjectionBytes) > 0);
    }

    #[test]
    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    fn observed_condition_projection_exhaustion_is_meter_incomplete() {
        let mut stopped = None;
        let evaluation = Evaluation {
            outcome: FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(Box::new(
                ProjectedCause,
            ))),
            location: None,
            losses: Vec::new(),
            frame_depth: 0,
            peak_live_occurrences: 0,
        };
        let mut limits = crate::test_support::scalar_limits();
        limits.projection_bytes = 0;
        let mut meter = Meter::new(limits);
        assert!(matches!(
            ObservedLetters::reading(
                &mut stopped,
                TemporalPosition::new(1),
                Ok(evaluation),
                HOLDS_CODES,
                &mut meter,
            ),
            Err(LetterStop::Incomplete(incomplete))
                if incomplete.limit_kind == LimitKind::ProjectionBytes && incomplete.limit == 0
        ));
    }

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
            outcome: FamilyOutcome::Evaluated(Outcome::Refused(Refusal::CheckedInvariant {
                cause: CheckedInvariantCause::EqualityOperandSourceNotAdmitted,
            })),
            location: None,
            losses: Vec::new(),
            frame_depth: 0,
            peak_live_occurrences: 0,
        };
        let reading = ObservedLetters::reading(
            &mut stopped,
            TemporalPosition::new(1),
            Ok(evaluation),
            HOLDS_CODES,
            &mut Meter::new(crate::test_support::scalar_limits()),
        );
        assert_eq!(reading, Err(LetterStop::Refused));
        let Some(HoldsStop::Refused { at, evaluation }) = stopped else {
            panic!("the refusal is kept whole, got {stopped:?}");
        };
        assert_eq!(at, TemporalPosition::new(1));
        assert!(matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Refused(Refusal::CheckedInvariant {
                cause: CheckedInvariantCause::EqualityOperandSourceNotAdmitted
            }))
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
            frame_depth: 0,
            peak_live_occurrences: 0,
        };
        let reading = ObservedLetters::reading(
            &mut stopped,
            TemporalPosition::new(2),
            Ok(evaluation),
            HOLDS_CODES,
            &mut Meter::new(crate::test_support::scalar_limits()),
        );
        assert_eq!(reading, Err(LetterStop::Refused));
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
    Use(fsl_package::occurrence_source::UseSourceRefusal),
    /// Exact projection stopped with its actual consuming slot retained.
    UseAt {
        /// The original source or native-accounting refusal.
        failure: fsl_package::occurrence_source::UseSourceRefusal,
        /// The actual consuming slot whose projection stopped.
        slot: fsl_package::CheckedUseLocationSlot,
    },
    /// A letter stopped: a condition refused or failed, a meter stopped, or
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
    clause: &TemporalClauseNode,
    positions: ObservedPositions<'_>,
    trace: TemporalTrace,
    meter: &mut Meter,
) -> Result<ObservedValuation, ValuationStop> {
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
        classes: &[],
        silent_from: None,
        fixed: BTreeMap::new(),
        active: None,
        windows: None,
        activated: false,
    };
    let evaluator_clause = clause.clause().evaluator_view();
    letters_valuation(&evaluator_clause, &mut letters, trace, meter)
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

/// The `holds` atoms and `on each` guard of a clause a checked package
/// carries, read at the positions of an observed trace through the package's
/// own evaluator.
#[derive(Clone, Copy)]
struct PackageClause<'a> {
    clause: &'a filament_checked::model::temporal::CheckedTemporalClause,
    key: &'a filament_exact::NodeKey,
}

#[derive(Clone, Copy)]
struct PackageUseContext<'a> {
    claim: &'a filament_semantic_value::provenance::OccurrenceKey,
    budget: &'a std::sync::Mutex<fsl_package::NativeJoinBudget>,
}

fn package_reading(
    stopped: &mut Option<HoldsStop>,
    position: TemporalPosition,
    evaluation: Result<Evaluation, CallFailure>,
    codes: [&'static str; 2],
    meter: &mut Meter,
    slot: Option<fsl_package::CheckedUseLocationSlot>,
) -> Result<AtomReading, LetterStop> {
    let result = ObservedLetters::reading(stopped, position, evaluation, codes, meter);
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

struct PackageLetters<'a> {
    aggregates: Option<(&'a BTreeMap<usize, source::CheckedAggregate>, u64)>,
    /// The exact clock stamps a `duration` aggregate window reads, when the
    /// trace is timestamped.
    window_stamps: Option<std::rc::Rc<WindowTrace>>,
    /// The `(position, atom)` valuations absent from the admitted
    /// observations: a window member absent for an aggregate atom reads as
    /// missing (FR-194-AC-17).
    absent: &'a [(u64, u64)],
    context: Option<PackageUseContext<'a>>,
    evaluator: &'a dyn crate::simulation::model::ModelEvaluator,
    clause: &'a filament_checked::model::temporal::CheckedTemporalClause,
    key: &'a filament_exact::NodeKey,
    positions: PackagePositions<'a>,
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

impl PackageLetters<'_> {
    #[implements("FR-531-AC-76")]
    fn aggregate_component(
        &mut self,
        slot: fsl_package::CheckedUseLocationSlot,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<Option<observed_aggregate::Reading>, LetterStop> {
        let (objects, over) = self.subject(position)?;
        let captures = self.active_captures()?;
        let evaluated = match self.context {
            Some(context) => {
                let mut budget = context.budget.lock().map_err(|_| {
                    LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "native-join-budget-lock",
                    ))
                })?;
                self.evaluator.evaluate_aggregate_component(
                    self.key,
                    &slot,
                    over,
                    captures,
                    objects,
                    meter,
                    Some((context.claim, &mut budget)),
                )
            }
            None => self.evaluator.evaluate_aggregate_component(
                self.key, &slot, over, captures, objects, meter, None,
            ),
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
        let mut meter = Meter::new(crate::test_support::scalar_limits());
        let reading = observed_aggregate::reading(evaluation, &mut refused, &mut meter);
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
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let mut visit = |meter: &mut Meter| {
            meter
                .charge(Charge::new(ChargePoint::TemporalVisit))
                .map_err(LetterStop::Incomplete)
        };
        match self.aggregate_valuation(atom, position, meter, &mut visit)? {
            Valuation::True => Ok(AtomReading::True),
            Valuation::False => Ok(AtomReading::False),
            Valuation::Undefined(cause) => Ok(AtomReading::Undefined(cause)),
            Valuation::Missing => Err(LetterStop::Fault(InternalFault::new(
                "temporal.observed",
                "aggregate-sample-is-present",
            ))),
        }
    }

    #[implements("FR-531-AC-76", "FR-531-AC-78")]
    fn aggregate_valuation(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
        visit: &mut dyn FnMut(&mut Meter) -> Result<(), LetterStop>,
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
            fsl_package::CheckedUseLocationSlot::AggregateThreshold { formula_ordinal },
            position,
            meter,
        )? {
            Some(observed_aggregate::Reading::Defined(value)) => {
                observed_aggregate::magnitude(value)?
            }
            Some(observed_aggregate::Reading::Undefined(cause)) => {
                return Ok(Valuation::Undefined(cause))
            }
            None => return Err(fault("aggregate-threshold-present")),
        };
        let TemporalTrace::Finite { len } = self.trace else {
            return Err(fault("aggregate-reads-finite-samples"));
        };
        let aggregate = AggregateAtom::of_checked(checked, threshold)
            .map_err(|_| fault("checked-aggregate-term-is-valid"))?;
        let window_trace = match &checked.window {
            AggregateWindow::Duration(_) => self
                .window_stamps
                .clone()
                .ok_or_else(|| fault("duration-window-reads-stamps"))?,
            AggregateWindow::Positions { .. } => std::rc::Rc::new(WindowTrace::positions(len)),
        };
        let reading = aggregate.evaluate_valuation_with_visits(
            &window_trace,
            &mut PackageAggregateSource {
                letters: self,
                formula_ordinal,
            },
            max_window_values,
            position,
            meter,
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
    ) -> Result<(&ObjectEnvironment, Value), LetterStop> {
        let slot = represented_slot(self.trace, position.index());
        let found = match self.positions {
            PackagePositions::Objects { environments, over } => slot
                .and_then(|slot| environments.get(slot))
                .map(|environment| (environment, Value::Reference(over.clone()))),
            PackagePositions::Samples(samples) => slot
                .and_then(|slot| samples.get(slot))
                .map(|sample| (&self.empty, sample.clone())),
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
    /// Whether the observation at `position` holds no valuation for this
    /// aggregate atom (FR-194-AC-17).
    #[implements("FR-194-AC-17")]
    fn absent_at(&self, position: TemporalPosition) -> bool {
        self.letters
            .absent
            .contains(&(position.index(), self.formula_ordinal))
    }

    #[implements("FR-531-AC-76", "FR-531-AC-77")]
    fn boolean(
        &mut self,
        slot: fsl_package::CheckedUseLocationSlot,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<Option<WindowRead<bool>>, LetterStop> {
        match self.letters.aggregate_component(slot, position, meter)? {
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
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        if self.absent_at(position) {
            return Ok(WindowRead::Missing);
        }
        Ok(self
            .boolean(
                fsl_package::CheckedUseLocationSlot::AggregateFilter {
                    formula_ordinal: self.formula_ordinal,
                },
                position,
                meter,
            )?
            .unwrap_or(WindowRead::Defined(true)))
    }
    #[implements("FR-531-AC-77")]
    fn value(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<WindowRead<Rational>, LetterStop> {
        if self.absent_at(position) {
            return Ok(WindowRead::Missing);
        }
        match self.letters.aggregate_component(
            fsl_package::CheckedUseLocationSlot::AggregateValue {
                formula_ordinal: self.formula_ordinal,
            },
            position,
            meter,
        )? {
            Some(observed_aggregate::Reading::Defined(value)) => {
                Ok(WindowRead::Defined(observed_aggregate::magnitude(value)?))
            }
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
        meter: &mut Meter,
    ) -> Result<WindowRead<bool>, LetterStop> {
        self.boolean(
            fsl_package::CheckedUseLocationSlot::AggregatePredicate {
                formula_ordinal: self.formula_ordinal,
            },
            position,
            meter,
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
    #[implements("FR-531-AC-76")]
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        if matches!(
            self.clause.formula().nodes().get(atom.index()),
            Some(FormulaNode::Aggregate)
        ) {
            return self.aggregate(atom, position, meter);
        }
        let (objects, over) = self.subject(position)?;
        let consuming_slot = fsl_package::CheckedUseLocationSlot::Holds {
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
            let mut budget = context.budget.lock().map_err(|_| {
                LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "native-join-budget-lock",
                ))
            })?;
            match self.evaluator.evaluate_holds_for_use(
                &named,
                over,
                captures,
                objects,
                meter,
                context.claim,
                &mut budget,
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
                .evaluate_holds(&named, over, captures, objects, meter)
        };
        let reading = package_reading(
            &mut self.stopped,
            position,
            evaluation,
            HOLDS_CODES,
            meter,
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
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let (objects, over) = self.subject(position)?;
        let consuming_slot = fsl_package::CheckedUseLocationSlot::ActivationGuard;
        let evaluation = if let Some(context) = self.context {
            let mut budget = context.budget.lock().map_err(|_| {
                LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "native-join-budget-lock",
                ))
            })?;
            match self.evaluator.evaluate_guard_for_use(
                self.key,
                over,
                objects,
                meter,
                context.claim,
                &mut budget,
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
                .evaluate_guard(self.key, over, objects, meter)
        };
        let reading = package_reading(
            &mut self.stopped,
            position,
            evaluation,
            ACTIVATION_CODES,
            meter,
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
        meter: &mut Meter,
    ) -> Result<CaptureReading, LetterStop> {
        if self.clause.captures().is_empty() {
            return Ok(CaptureReading::Fixed);
        }
        let (objects, over) = self.subject(position)?;
        let mut values = Vec::with_capacity(self.clause.captures().len());
        for (index, (name, _)) in self.clause.captures().iter().enumerate() {
            let consuming_slot = fsl_package::CheckedUseLocationSlot::Capture {
                index: u64::try_from(index).map_err(|_| {
                    LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "capture-index-fits",
                    ))
                })?,
            };
            let evaluation = if let Some(context) = self.context {
                let mut budget = context.budget.lock().map_err(|_| {
                    LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "native-join-budget-lock",
                    ))
                })?;
                match self.evaluator.evaluate_package_capture_for_use(
                    self.key,
                    index,
                    over.clone(),
                    &values,
                    objects,
                    meter,
                    context.claim,
                    &mut budget,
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
                    over.clone(),
                    &values,
                    objects,
                    meter,
                )
            };
            if let Ok(evaluation) = &evaluation {
                if let FamilyOutcome::Evaluated(Outcome::Completed(value)) = &evaluation.outcome {
                    values.push(value.clone());
                    continue;
                }
            }
            let reading = package_reading(
                &mut self.stopped,
                position,
                evaluation,
                CAPTURE_CODES,
                meter,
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
                        CAPTURE_CODES[1],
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
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
) -> ObservedWindowRun {
    evaluate_package_finite_window_with_context(
        evaluator,
        PackageClause { clause, key },
        positions,
        trace,
        valuations,
        meter,
        None,
        None,
    )
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_package_finite_window_for_use(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    native_budget: &std::sync::Mutex<fsl_package::NativeJoinBudget>,
) -> ObservedWindowRun {
    evaluate_package_finite_window_with_context(
        evaluator,
        PackageClause { clause, key },
        positions,
        trace,
        valuations,
        meter,
        Some(PackageUseContext {
            claim,
            budget: native_budget,
        }),
        None,
    )
}

/// Evaluate a package window with its admitted aggregate facts and the original
/// consuming owner. Window visits and value limits use the caller's valuations.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-78")]
pub fn evaluate_package_window_with_aggregates(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
    aggregates: &BTreeMap<usize, source::CheckedAggregate>,
    consuming: Option<(
        &filament_semantic_value::provenance::OccurrenceKey,
        &std::sync::Mutex<fsl_package::NativeJoinBudget>,
    )>,
) -> ObservedWindowRun {
    evaluate_package_finite_window_with_context(
        evaluator,
        PackageClause { clause, key },
        positions,
        trace,
        valuations,
        meter,
        consuming.map(|(claim, budget)| PackageUseContext { claim, budget }),
        Some(aggregates),
    )
}

#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69", "FR-531-AC-78")]
#[allow(clippy::too_many_arguments)]
fn evaluate_package_finite_window_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    subject: PackageClause<'_>,
    positions: PackagePositions<'_>,
    trace: &TimestampedTrace,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
    context: Option<PackageUseContext<'_>>,
    aggregates: Option<&BTreeMap<usize, source::CheckedAggregate>>,
) -> ObservedWindowRun {
    let PackageClause { clause, key } = subject;
    let mut letters = PackageWindowLetters {
        inner: PackageLetters {
            aggregates: aggregates.map(|facts| (facts, valuations.max_window_values)),
            window_stamps: trace.timed_window_trace().ok().map(std::rc::Rc::new),
            absent: valuations.absent,
            context,
            evaluator,
            clause,
            key,
            positions,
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
    let facts = match positions {
        PackagePositions::Objects { .. } => crate::temporal::facts::ClauseFacts::of_checked(clause),
        PackagePositions::Samples(_) => {
            crate::temporal::facts::ClauseFacts::of_checked_letters(clause)
        }
    };
    let result = evaluate_finite_window(&facts, trace, &mut letters, meter);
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

/// The ticks a duration window ends before its position: the ceiling of its
/// lower bound (FR-194-AC-16). `None` for a positions window.
#[implements("FR-194-AC-16")]
fn duration_lag(window: &AggregateWindow) -> Option<i128> {
    let AggregateWindow::Duration(window) = window else {
        return None;
    };
    let lower = &window.lower;
    // A bound that does not convert reads as 0, the latest window end:
    // the most conservative reading, never a window taken as complete.
    let ceiling = || {
        let denominator = filament_exact::NonZeroInteger::try_from(lower.denominator()).ok()?;
        let (whole, rest) = lower.numerator().div_rem_truncating(denominator);
        let whole = i128::from(whole.to_u64()?);
        Some(if rest.is_zero() { whole } else { whole + 1 })
    };
    Some(ceiling().unwrap_or(0))
}

struct PackageWindowLetters<'a> {
    inner: PackageLetters<'a>,
    valuations: WindowValuations<'a>,
}

impl TemporalLetters for PackageWindowLetters<'_> {
    fn aggregate_lag(&self, atom: FormulaNodeId) -> Option<i128> {
        let (aggregates, _) = self.inner.aggregates?;
        duration_lag(&aggregates.get(&atom.index())?.window)
    }

    #[implements("FR-531-AC-78")]
    fn valuation_with_window_visits(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
        visit: &mut dyn FnMut(&mut Meter) -> Result<(), LetterStop>,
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
            let reading = self
                .inner
                .aggregate_valuation(atom, position, meter, visit)?;
            if let Valuation::Undefined(cause) = &reading {
                self.inner
                    .note_undefined(ObservedLocus::Atom(atom), position, cause);
            }
            return Ok(reading);
        }
        self.valuation(atom, position, meter)
    }

    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        if self
            .valuations
            .silent_from
            .is_some_and(|first| position.index() >= first)
        {
            return Ok(AtomReading::False);
        }
        self.inner.atom(atom, position, meter)
    }

    fn valuation(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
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
        self.atom(atom, position, meter).map(Valuation::from)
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
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        self.inner.activation(position, meter)
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<CaptureReading, LetterStop> {
        self.inner.captures(position, meter)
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
    meter: &mut Meter,
) -> Result<ObservedValuation, ValuationStop> {
    package_observed_valuation_with_context(evaluator, clause, key, samples, trace, meter, None)
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn package_observed_valuation_for_use(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    native_budget: &std::sync::Mutex<fsl_package::NativeJoinBudget>,
) -> Result<ObservedValuation, ValuationStop> {
    package_observed_valuation_with_context(
        evaluator,
        clause,
        key,
        samples,
        trace,
        meter,
        Some(PackageUseContext {
            claim,
            budget: native_budget,
        }),
    )
}

fn package_observed_valuation_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
    context: Option<PackageUseContext<'_>>,
) -> Result<ObservedValuation, ValuationStop> {
    let mut letters = PackageLetters {
        aggregates: None,
        window_stamps: None,
        absent: &[],
        context,
        evaluator,
        clause,
        key,
        positions: PackagePositions::Samples(samples),
        trace,
        empty: ObjectEnvironment::default(),
        stopped: None,
        undefined: None,
        activated: false,
        fixed: BTreeMap::new(),
        active: None,
    };
    let result = letters_valuation(clause, &mut letters, trace, meter);
    match letters.stopped {
        Some(HoldsStop::Use(failure)) => Err(ValuationStop::Use(failure)),
        Some(HoldsStop::UseAt { failure, slot }) => Err(ValuationStop::UseAt { failure, slot }),
        _ => result,
    }
}

/// Evaluate a finite record trace with its admitted aggregate facts. A supplied
/// consuming owner is used unchanged; no native allowance is manufactured.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-76")]
pub fn evaluate_package_positions_with_aggregates(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
    aggregates: &BTreeMap<usize, source::CheckedAggregate>,
    max_window_values: u64,
    consuming: Option<(
        &filament_semantic_value::provenance::OccurrenceKey,
        &std::sync::Mutex<fsl_package::NativeJoinBudget>,
    )>,
) -> ObservedRun {
    package_positions_run(
        evaluator,
        PackageClause { clause, key },
        PackagePositions::Samples(samples),
        trace,
        false,
        meter,
        consuming.map(|(claim, budget)| PackageUseContext { claim, budget }),
        Some((aggregates, max_window_values)),
    )
}

/// Evaluate package holds conditions without an aggregate fact map.
pub fn evaluate_package_positions(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
) -> ObservedRun {
    evaluate_package_positions_with_context(evaluator, clause, key, samples, trace, meter, None)
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_package_positions_for_use(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    native_budget: &std::sync::Mutex<fsl_package::NativeJoinBudget>,
) -> ObservedRun {
    evaluate_package_positions_with_context(
        evaluator,
        clause,
        key,
        samples,
        trace,
        meter,
        Some(PackageUseContext {
            claim,
            budget: native_budget,
        }),
    )
}

fn evaluate_package_positions_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    samples: &[Value],
    trace: TemporalTrace,
    meter: &mut Meter,
    context: Option<PackageUseContext<'_>>,
) -> ObservedRun {
    package_positions_run(
        evaluator,
        PackageClause { clause, key },
        PackagePositions::Samples(samples),
        trace,
        false,
        meter,
        context,
        None,
    )
}

/// [`evaluate_package_positions`] that also finds the decisive atom of a
/// violation (FR-330 "The decisive atom") on the same evaluator and meter.
pub fn evaluate_package_positions_decisive(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: TemporalTrace,
    meter: &mut Meter,
) -> ObservedRun {
    evaluate_package_positions_decisive_with_context(
        evaluator, clause, key, positions, trace, meter, None,
    )
}

/// Evaluate the actual consuming claim using the invocation's original ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_package_positions_decisive_for_use(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: TemporalTrace,
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    native_budget: &std::sync::Mutex<fsl_package::NativeJoinBudget>,
) -> ObservedRun {
    evaluate_package_positions_decisive_with_context(
        evaluator,
        clause,
        key,
        positions,
        trace,
        meter,
        Some(PackageUseContext {
            claim,
            budget: native_budget,
        }),
    )
}

fn evaluate_package_positions_decisive_with_context(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    key: &filament_exact::NodeKey,
    positions: PackagePositions<'_>,
    trace: TemporalTrace,
    meter: &mut Meter,
    context: Option<PackageUseContext<'_>>,
) -> ObservedRun {
    package_positions_run(
        evaluator,
        PackageClause { clause, key },
        positions,
        trace,
        true,
        meter,
        context,
        None,
    )
}

#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
#[implements("FR-531-AC-76")]
#[allow(clippy::too_many_arguments)]
fn package_positions_run(
    evaluator: &dyn crate::simulation::model::ModelEvaluator,
    subject: PackageClause<'_>,
    positions: PackagePositions<'_>,
    trace: TemporalTrace,
    seek: bool,
    meter: &mut Meter,
    context: Option<PackageUseContext<'_>>,
    aggregates: Option<(&BTreeMap<usize, source::CheckedAggregate>, u64)>,
) -> ObservedRun {
    let PackageClause { clause, key } = subject;
    let mut letters = PackageLetters {
        aggregates,
        window_stamps: None,
        absent: &[],
        context,
        evaluator,
        clause,
        key,
        positions,
        trace,
        empty: ObjectEnvironment::default(),
        stopped: None,
        undefined: None,
        activated: false,
        fixed: BTreeMap::new(),
        active: None,
    };
    let (result, decisive, inactive) = super::engine::run_seeking(
        super::engine::Subject::of_clause(clause),
        trace,
        super::engine::Goal::Clause,
        seek,
        &mut letters,
        meter,
    );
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
    meter: &mut Meter,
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
    // Whether the guard of an `on each ... when` clause holds at each
    // represented position.
    let mut guards = Vec::new();
    for index in 0..unrolled {
        let position = TemporalPosition::new(index);
        if index < len {
            let row = atoms
                .iter()
                .map(|atom| letters.atom(*atom, position, meter))
                .collect::<Result<Vec<_>, _>>()
                .map_err(ValuationStop::Letter)?;
            readings.push(row);
            if matches!(clause.activation(), Activation::Each { guarded: true }) {
                guards.push(matches!(
                    letters
                        .activation(position, meter)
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
            let (result, _, _) = super::engine::run_seeking(
                super::engine::Subject::of_clause(clause),
                trace,
                super::engine::Goal::At(position),
                false,
                letters,
                meter,
            );
            activations.push((position, result.map_err(ValuationStop::Refused)?));
        }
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
/// Native construction failure or meter denial is returned to the caller;
/// other non-letter readings keep
/// their sample for the clause's ordinary evaluation.
///
/// # Errors
///
/// The original native construction failure or caller's meter denial, including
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
    clause: &TemporalClauseNode,
    tape: &super::tape::LetterTape,
    trace: &TimestampedTrace,
    at: u64,
    valuations: WindowValuations<'_>,
    meter: &mut Meter,
) -> Result<Option<TapeLetter>, super::StreamStop> {
    let checked = clause.clause().evaluator_view();
    if !checked.captures().is_empty()
        || matches!(checked.activation(), Activation::Each { guarded: true })
    {
        return Ok(None);
    }
    let (Ok(len), Ok(windows)) = (
        u64::try_from(trace.len()),
        aggregate_window_trace(clause, trace),
    ) else {
        return Ok(None);
    };
    let mut letters = ObservedLetters::over(
        package,
        clause,
        ObservedPositions::Tape(tape),
        TemporalTrace::Finite { len },
    );
    letters.absent = valuations.absent;
    letters.max_window_values = valuations.max_window_values;
    letters.windows = Some(windows);
    let evaluator_clause = clause.clause().evaluator_view();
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
            let reading = match letters.atom(id, TemporalPosition::new(at), meter) {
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
