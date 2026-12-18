// SPDX-License-Identifier: AGPL-3.0-or-later
//! The seam between the temporal evaluator and the one clause evaluator
//! (FR-107): the evaluator owns the temporal meaning of a trace, and a
//! [`TemporalLetters`] reads each atom of the clause at a position.

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Incomplete, Meter};
use filament_semantic_value::catalog::{InternalFault, UndefinedRecord};

use super::finite_window::Valuation;
use super::position::TemporalPosition;
use super::window::{InsufficientData, WindowLimitReached, WindowRefusal};

/// Preserve a cancellation already recorded before position admission without
/// changing the successful letter's work charges or injection points.
pub(super) fn enter_position(
    letters: &mut impl TemporalLetters,
    position: TemporalPosition,
    meter: &mut Meter,
) -> Result<(), LetterStop> {
    if meter
        .cancel()
        .is_some_and(|cancel| cancel.cause().is_some())
    {
        meter.charge(filament_exact::Charge::new(
            filament_exact::ChargePoint::TemporalVisit,
        ))?;
    }
    letters.begin_position(position)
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
    /// The work budget ran out (ADR-014 TR-5).
    Incomplete(Incomplete),
    /// A family reported a semantic incomplete result, not a meter denial.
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

impl From<Incomplete> for LetterStop {
    fn from(incomplete: Incomplete) -> Self {
        Self::Incomplete(incomplete)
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
/// Every method charges the caller's `meter` for its own work; the evaluator
/// charges one work unit for the read itself. An exhausted meter is
/// returned as `Err(LetterStop::Incomplete)`, never as a reading.
pub trait TemporalLetters {
    /// Admit a live position before reading its guard, captures or atoms.
    /// Letters over record samples or precomputed valuations need no check.
    fn begin_position(&mut self, _position: TemporalPosition) -> Result<(), LetterStop> {
        Ok(())
    }

    /// The `holds` atom `atom` at the represented `position`.
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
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
        meter: &mut Meter,
    ) -> Result<Valuation, LetterStop> {
        self.atom(atom, position, meter).map(Valuation::from)
    }

    /// Read an atom while exposing one charge seam per aggregate window
    /// position. Ordinary atoms use `valuation` without calling the seam.
    fn valuation_with_window_visits(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut Meter,
        _visit: &mut dyn FnMut(&mut Meter) -> Result<(), LetterStop>,
    ) -> Result<Valuation, LetterStop> {
        self.valuation(atom, position, meter)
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
        meter: &mut Meter,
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
        _meter: &mut Meter,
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
