// SPDX-License-Identifier: AGPL-3.0-or-later
//! The seam between the temporal evaluator and the one clause evaluator
//! (FR-107): the evaluator owns the temporal meaning of a trace, and a
//! [`TemporalLetters`] reads each atom of the clause at a position.

use filament_checked::model::temporal::FormulaNodeId;
use filament_semantic_value::catalog::{InternalFault, UndefinedRecord};
use fsl_foundation::stop_record::StopRecord;

use crate::context::EvalContext;

use super::finite_window::Valuation;
use super::position::TemporalPosition;
use super::window::{InsufficientData, WindowLimitReached, WindowRefusal};

/// Observe a cancellation already recorded before position admission, then
/// admit the position.
pub(super) fn enter_position(
    letters: &mut impl TemporalLetters,
    position: TemporalPosition,
    ctx: &mut EvalContext<'_>,
) -> Result<(), LetterStop> {
    super::visit::poll(ctx)?;
    letters.begin_position(position, ctx)
}

/// What reading the captures of an activation gave (FR-337 "Capture
/// observation").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CaptureReading {
    /// Every capture has a value for the activation: the clause has none, or
    /// each initializer is defined.
    Fixed,
    /// The capture `capture` has no value at the activation: its initializer
    /// is undefined.
    Undefined {
        /// The capture's name.
        capture: String,
        /// Why the initializer is undefined.
        cause: UndefinedCause,
    },
}

/// Why an atom has no value at a position (ADR-018 UE-2): the kernel's
/// undefined outcome, a family's `UndefinedRecord`, or a window aggregate
/// that found too few values (ADR-024 WA-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UndefinedCause {
    /// The kernel `Outcome::Undefined`, for example division by zero.
    Kernel(filament_exact::Undefined),
    /// A family's `FamilyResult::Undefined` record.
    Family(UndefinedRecord),
    /// A window aggregate held fewer values than its `min_count`.
    InsufficientData(InsufficientData),
}

/// The value of one atom at one position.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AtomReading {
    /// The atom is true.
    True,
    /// The atom is false.
    False,
    /// The atom is undefined at the position (ADR-018 UE-1).
    Undefined(UndefinedCause),
}

/// Why a letter cannot give a reading: the run stops, with no truth value.
#[derive(Debug)]
pub enum LetterStop {
    /// A live admitted position exceeded an authored population bound.
    PopulationRefused {
        /// The first affected position.
        at: TemporalPosition,
        /// The original cardinality refusal.
        refusal: filament_exact::Refusal,
    },
    /// The original native allocation outcome, including its available checked point.
    NativeConstruction(Box<crate::simulation::model::ClauseOutcome>),
    /// A source identity read stopped under the operation allowance.
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
    /// The evaluation stopped on a bound or an interruption (ADR-014 TR-5):
    /// no truth value.
    Incomplete(Box<StopRecord>),
    /// A family reported a semantic incomplete result, not a stop.
    FamilyIncomplete(Box<crate::semantic_incomplete::SemanticIncomplete>),
    /// A window aggregate outgrew `max_window_values` (ADR-018 V-7).
    WindowLimit(WindowLimitReached),
    /// A window cannot be read on the trace.
    Window(WindowRefusal),
    /// An invariant of the letter broke.
    Fault(InternalFault),
    /// The S6a evaluation of a condition at the requested position was a
    /// refusal (FR-327 "Refused condition"). The letter keeps the refusal
    /// whole; the evaluator stops reading at that position and returns
    /// [`TemporalRefusal::ConditionRefused`](super::TemporalRefusal) there,
    /// unless an activation before it evaluates false or an atom before it
    /// is undefined.
    Refused,
}

impl From<Box<StopRecord>> for LetterStop {
    fn from(record: Box<StopRecord>) -> Self {
        Self::Incomplete(record)
    }
}

impl LetterStop {
    /// The stop of a kernel `stop` that arose in a letter's own work at this
    /// point of the evaluation.
    pub(crate) fn of_kernel(ctx: &EvalContext<'_>, stop: filament_exact::Stop) -> Self {
        match super::visit::kernel(ctx, stop) {
            super::visit::Kernel::Record(record) => Self::Incomplete(record),
            super::visit::Kernel::Allocation(requested) => {
                Self::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested,
                })
            }
            super::visit::Kernel::Refused => Self::Fault(InternalFault::new(
                "temporal.letters",
                "kernel-operation-refused-an-admitted-operand",
            )),
        }
    }
}

impl From<WindowRefusal> for LetterStop {
    fn from(refusal: WindowRefusal) -> Self {
        Self::Window(refusal)
    }
}

impl From<InternalFault> for LetterStop {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

/// Reads the clause's letter, the value of each atom of the clause at a
/// position (ADR-018 UE-1).
///
/// Every method runs under the caller's execution context, whose one step
/// counter and cancellation poll it shares; the evaluator begins one dispatch
/// for the read itself. A stop is returned as `Err(LetterStop::Incomplete)`,
/// never as a reading.
pub trait TemporalLetters {
    /// Admit a live position before reading its guard, captures or atoms.
    /// Letters over record samples or precomputed valuations need no check.
    fn begin_position(
        &mut self,
        _position: TemporalPosition,
        _ctx: &EvalContext<'_>,
    ) -> Result<(), LetterStop> {
        Ok(())
    }

    /// The `holds` atom `atom` at the represented `position`.
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop>;

    /// The valuation of the `holds` atom `atom` at the represented
    /// `position` under the finite-window profile (FR-501 "Verdicts"), which
    /// distinguishes a valuation absent from the observation and two
    /// differing admitted valuations from a defined one. The default reads
    /// [`Self::atom`], so letters that never miss a valuation need not
    /// override it.
    fn valuation(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Valuation, LetterStop> {
        self.atom(atom, position, ctx).map(Valuation::from)
    }

    /// Read an atom while exposing one charge seam per aggregate window
    /// position. Ordinary atoms use `valuation` without calling the seam.
    fn valuation_with_window_visits(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
        _visit: &mut dyn FnMut(&mut EvalContext<'_>) -> Result<(), LetterStop>,
    ) -> Result<Valuation, LetterStop> {
        self.valuation(atom, position, ctx)
    }

    /// The ticks an aggregate atom's window ends before its position, the
    /// ceiling of its duration window's lower bound (FR-194-AC-16): the
    /// window reads stamps up to the position's own stamp minus this, so it
    /// is established only once completeness covers them. `None` for an atom
    /// that is not a duration-window aggregate.
    fn aggregate_lag(&self, _atom: FormulaNodeId) -> Option<i128> {
        None
    }

    /// The atom `atom` stands for under the finite-window profile: nodes that
    /// are the same atom (the same `holds` condition) return one value, a node
    /// index, and share one valuation at a position (FSpec FR-160). The
    /// default makes every node its own atom.
    fn atom_class(&self, atom: FormulaNodeId) -> usize {
        atom.index()
    }

    /// The `when` condition of an `on each` activation at the represented
    /// `position`. Called only for a clause whose activation has one.
    fn activation(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop>;

    /// FR-337 "Capture observation": fix the clause's captures, in source
    /// order, at the represented `position`, where an instance of the clause
    /// activates: the evaluator calls it at position 0 of an `on origin`
    /// clause and at each position an `on each` clause activates (where its
    /// guard, when it has one, is true), once per activation. A clause with
    /// no capture is never asked. The default fails closed: letters that do
    /// not read captures stop with a fault rather than treat a capture as
    /// defined.
    fn captures(
        &mut self,
        _position: TemporalPosition,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, LetterStop> {
        Err(LetterStop::Fault(InternalFault::new(
            "temporal.letters",
            "letters-of-a-captured-clause-read-its-captures",
        )))
    }

    /// Whether the `holds` atom `atom` reads a capture (FR-860): its value
    /// then depends on the activation it is read for, not on its position
    /// alone. The default reads none, which is exact for letters of a clause
    /// with no capture.
    fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
        false
    }

    /// FR-860: bind the captures the activation at the represented
    /// `activation` fixed (when [`Self::captures`] read it) for every later
    /// reading of an atom that [`Self::reads_captures`]. Asked only after
    /// the activation's captures were fixed. The default fails closed.
    fn select_activation(&mut self, _activation: TemporalPosition) -> Result<(), LetterStop> {
        Err(LetterStop::Fault(InternalFault::new(
            "temporal.letters",
            "letters-of-a-captured-clause-select-an-activation",
        )))
    }

    /// Whether the step into the represented `position` counts for interval
    /// distance (ADR-027 PB-3, FSpec FR-431). Every step of a model subject
    /// does, which is ADR-018's reading, so a letter of a protocol subject
    /// alone answers otherwise.
    fn counts_step(&self, _position: TemporalPosition) -> bool {
        true
    }

    /// Whether the step that closes a lasso's loop, from its last position
    /// back to its entry, counts. Asked only of a lasso.
    fn counts_loop_edge(&self) -> bool {
        true
    }
}

/// Builds a temporal letter fault.
pub(crate) fn letter_stop(stage: &'static str, invariant: &'static str) -> LetterStop {
    LetterStop::Fault(crate::fault::identity(stage, invariant))
}

/// The stop a failed call carries, read as the evaluation's own stop: a
/// cancellation, or a value, storage or live-frame bound the call reached, is
/// `Incomplete` with its portable record, never a fault. `None` when the
/// failure carries no such stop.
pub(super) fn call_stop(
    ctx: &EvalContext<'_>,
    failure: &filament_eval::CallFailure,
) -> Option<LetterStop> {
    let stop = match failure {
        filament_eval::CallFailure::Cancelled(cause) => {
            filament_exact::Stop::Cancelled { cause: *cause }
        }
        filament_eval::CallFailure::Storage { stop, .. } => stop.clone(),
        _ => return None,
    };
    super::visit::portable(ctx, stop)
        .ok()
        .map(LetterStop::Incomplete)
}

/// How the evaluation of one `holds` condition, a window expression or an
/// aggregate term reads at the temporal seam.
pub(super) enum Classified {
    /// The expression completed with a value.
    Completed(filament_exact::Value),
    /// The expression is undefined (ADR-018 UE-2).
    Undefined(UndefinedCause),
    /// A value, storage or live-frame bound, or an interruption, stopped it.
    Stopped(Box<StopRecord>),
    /// A family reported a semantic incomplete result.
    FamilyIncomplete(Box<crate::semantic_incomplete::SemanticIncomplete>),
    /// The allocator refused native storage, or a size was not representable.
    Native(LetterStop),
    /// The expression was refused. The evaluation is kept whole.
    Refused(filament_eval::Evaluation),
}

/// Classify a finished `evaluation` for the temporal seam. The step count and
/// location of a stop come from the evaluation's own record.
#[deny(clippy::wildcard_enum_match_arm)]
pub(super) fn classify(ctx: &EvalContext<'_>, evaluation: filament_eval::Evaluation) -> Classified {
    use filament_eval::{Evaluation, FamilyOutcome, FamilyResult};
    use filament_exact::{Outcome, PhysicalStop, SemanticStop, Stop};

    if let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = &evaluation.outcome {
        let outcome = crate::simulation::model::ClauseOutcome::family_refusal(
            cause.as_ref(),
            evaluation.location.as_ref(),
        );
        if outcome.allocation_stop().is_some() {
            return Classified::Native(LetterStop::NativeConstruction(Box::new(outcome)));
        }
    }
    let Evaluation {
        outcome,
        location,
        losses: _,
        stop,
        peak_live_occurrences,
    } = evaluation;
    let rebuilt = |outcome| {
        Classified::Refused(Evaluation {
            outcome,
            location: location.clone(),
            losses: Vec::new(),
            stop: stop.clone(),
            peak_live_occurrences,
        })
    };
    match outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => Classified::Completed(value),
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            undefined,
        )))) => Classified::Undefined(UndefinedCause::Kernel(undefined)),
        FamilyOutcome::Evaluated(Outcome::Stopped(
            stop_cause @ (Stop::ValueLimit { .. }
            | Stop::Cancelled { .. }
            | Stop::Physical(PhysicalStop::WorkspaceLimit { .. })),
        )) => match ctx.portable_stop(stop_cause.clone(), stop.as_deref()) {
            Ok(record) => Classified::Stopped(record),
            Err(_) => rebuilt(FamilyOutcome::Evaluated(Outcome::Stopped(stop_cause))),
        },
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Physical(PhysicalStop::Allocation {
            requested_bytes,
        }))) => Classified::Native(LetterStop::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: requested_bytes,
            },
        )),
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Physical(PhysicalStop::Capacity {
            ..
        }))) => Classified::Native(LetterStop::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: usize::MAX,
            },
        )),
        FamilyOutcome::Evaluated(Outcome::Stopped(refused @ Stop::Semantic(_))) => {
            rebuilt(FamilyOutcome::Evaluated(Outcome::Stopped(refused)))
        }
        FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => {
            Classified::Undefined(UndefinedCause::Family(cause.undefined_record()))
        }
        FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) => {
            Classified::FamilyIncomplete(Box::new(crate::semantic_incomplete::snapshot(cause)))
        }
        FamilyOutcome::Stopped(record) => Classified::Stopped(Box::new(record)),
        refused @ FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_)) => rebuilt(refused),
        #[cfg(seam_probe_eval_downstream)]
        FamilyOutcome::__SeamProbe => unreachable!("never constructed outside the probe build"),
    }
}

/// A copy of `value` under the bounds and builder storage of `ctx`.
pub(super) fn copy_value(
    ctx: &EvalContext<'_>,
    value: &filament_exact::Value,
) -> Result<filament_exact::Value, LetterStop> {
    value
        .checked_copy(ctx.bounds(), ctx.builder())
        .map_err(|stop| LetterStop::of_kernel(ctx, stop))
}

/// Copies of `values` under the bounds and builder storage of `ctx`.
pub(super) fn copy_values(
    ctx: &EvalContext<'_>,
    values: &[filament_exact::Value],
) -> Result<Vec<filament_exact::Value>, LetterStop> {
    values.iter().map(|value| copy_value(ctx, value)).collect()
}
