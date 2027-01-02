// SPDX-License-Identifier: AGPL-3.0-or-later
//! The layer-5 TemporalTrace evaluator (FR-327, FR-328, FR-329, FR-125):
//! the one definition of a checked temporal clause's truth on a closed
//! finite trace, a finite prefix and a fair lasso, which replay, monitors and
//! the model checker answer to (ADR-018 SM-1).
//!
//! [`evaluate`] settles a [`CheckedTemporalClause`] on a [`TemporalTrace`]:
//! it reads the clause's letter through a [`TemporalLetters`], visits the
//! formula with one dispatch of the caller's execution context for each visit,
//! and returns a [`TemporalOutcome`], or [`TemporalRefusal`] for a trace it
//! cannot read. [`evaluate_at`] reads the formula at one position, and
//! [`unrolling`] states the positions a lasso is unrolled to (ADR-018 SM-8).
//!
//! [`AggregateAtom`] is the other kind of atom a monitor reads: a window
//! aggregate over the positions before the current one (FR-194), computed
//! at atom evaluation as an exact function of the trace, so the temporal
//! evaluator receives a Boolean per position.
//!
//! [`evaluate_timed_at`] reads a clause under the timed profile at one
//! position of a [`TimedTrace`], whose positions carry exact rational time
//! stamps (FR-234), and [`timed_elapsed`], [`timed_steps`] and
//! [`timed_fraction`] read FR-407's measures on one.
//!
//! [`evaluate_tuple`] evaluates a hyper body over a tuple of behaviours in
//! lockstep (FR-175) by reading the tuple as one lasso;
//! [`evaluate_projected_prefix`] evaluates it three-valued over a tuple of
//! projected prefixes (FR-178).
//!
//! An interval measures distance in positions, unless the letter says a step
//! does not count ([`TemporalLetters::counts_step`], ADR-027 PB-3): then it
//! measures counted steps, several positions share a distance, and a lasso
//! with such a step is refused.
//!
//! The trace's observations and the `holds` conditions are the caller's:
//! the evaluator reaches them only through [`TemporalLetters`], the seam to
//! the one clause evaluator (FR-107).

mod covered;
mod closed_sample;
mod engine;
pub mod evidence;
mod facts;
mod finite_window;
mod input;
mod ledger;
mod letters;
mod loop_admission;
pub use loop_admission::{
    CheckedProtocolLasso, CheckedProtocolWalk, CompleteLoopObservation, ProtocolWalkError, ReplayedPosition,
    ZeroCountProtocolAdmission,
};
mod numbers;
pub(crate) use numbers::Numbers;
mod observed;
pub use observed::AtomClasses;
pub(crate) use observed::{checked_atom_classes_from_checked_ids, checked_atom_classes_from_ids};
mod observed_aggregate;
mod observed_window;
mod outcome;
mod plan;
mod position;
mod steps;
mod stream;
mod tape;
#[cfg(feature = "test-support")]
pub mod test_support;
#[cfg(test)]
pub(crate) mod testing;
mod tick_monitor;
mod tick_shape;
mod timed;
mod timed_clause;
mod timed_idle;
mod timed_measure;
mod tuple;

mod visit;
pub(crate) use visit::portable;
mod window;

pub(crate) use visit::refusal as stop_refusal;

pub use fsl_eval_kernel::temporal_subject::samples_subject_admitted;
pub use closed_sample::{
    discrete_interval, discrete_kind, evaluate_closed_sample_origin, lower_bounded_unary,
};
#[cfg(feature = "test-support")]
pub use closed_sample::{with_closed_sample_tl_probe, ClosedSampleProbe};

pub use covered::CoveredList;
pub use engine::{unrolling, DecisiveAtom, DecisiveSearch, DecisiveStop, Unrolling};
pub use finite_window::{
    correction_identity, evaluate_finite_window, evaluate_finite_window_at, window_reach,
    Assessment, Basis, ClockCover, Containment, FiniteWindowProbe, IndeterminateReason, LateCutoff,
    LateObservation, Lateness, LowerBoundary, OrderKey, Premises, ProgressedRefusal,
    ResultIdentity, SampleProgress, StampInterval, SupportPair, TimestampedObservation,
    TimestampedTrace, Valuation, Watermark, WindowClock, WindowEvaluation, WindowEvaluationView,
    WindowProgress, WindowProgressState, WindowState, WindowVerdict, WindowVisit,
    WindowVisitAdmission,
};
pub use input::TemporalTrace;
pub use ledger::{
    CoveredPositionsLimitReached, LedgerEntry, LedgerRefusal, MonitorCoverageBoundary,
    MonitorPositionOrder, ProgressLedger, COVERED_POSITIONS_SETTING, DEFAULT_COVERED_POSITIONS,
};
pub use letters::{AtomReading, CaptureReading, LetterStop, TemporalLetters, UndefinedCause};
pub use observed::{
    descend_positions, evaluate_monitor_activation, evaluate_observed, evaluate_observed_at,
    evaluate_observed_decisive, evaluate_observed_finite_window, evaluate_observed_timed,
    evaluate_package_finite_window, evaluate_package_positions,
    evaluate_package_positions_decisive, evaluate_package_positions_with_aggregates,
    evaluate_package_timed, evaluate_package_window_with_aggregates, evaluate_positions,
    evaluate_positions_finite_window, evaluate_sampled, evaluate_sampled_finite_window,
    letters_valuation, observed_valuation, package_observed_valuation, push_object, push_sample,
    read_anchor_letter, read_object_stop, read_sample_stop, read_timed_undefined, CarriedWindow,
    DescentSlice, FirstUndefined, HoldsStop, ObservedLocus, ObservedPositions, ObservedRun,
    ObservedValuation, ObservedWindowBreach, ObservedWindowRun, PackageAggregateFacts,
    PackageFiniteWindowInput, PackagePositionAggregates, PackagePositions, PackagePositionsInput,
    PackageUseContext, SampleStop, ValuationStop, WindowMonitor, WindowValuations,
};
pub use observed::{
    evaluate_ordinary_package_sample, evaluate_package_finite_window_for_use,
    evaluate_package_positions_decisive_for_use, evaluate_package_positions_for_use,
    evaluate_package_timed_for_use,
};
pub use observed_window::{ObservedWindowExpressions, ObservedWindowSource};
pub use outcome::{
    InsufficientDataEvaluation, TemporalOutcome, TemporalOutcomeView, TemporalRefusal,
    UndefinedEvaluation,
};
pub use position::{PositionRefusal, TemporalPosition};
pub use stream::{evaluate_observed_root, observed_root_atom, ClauseStream, StreamStop};
pub use tape::{
    read_object_letter, read_object_letter_view, read_sample_letter, share_value, LetterTape,
    PreparedTapePermutation, TapeEntry, TapeJournal, TapeJournalError, TapeLetter, TapeReadView,
    TapeReading,
};
pub use tick_monitor::{
    definitely_before, within_bound, TickBound, TickMonitorReference, TickMonitorSpec, TickOutcome,
    TickResult, TickStep, TickStepError,
};
pub use tick_shape::{operator_parts, temporal_leaves, NodeShape, TickShape};
pub use timed::{
    evaluate_timed_at, evaluate_timed_at_carried, evaluate_timed_formula_at, TimedCarry,
    TimedCarryMark, TimedTrace,
};
pub(crate) use timed_clause::evaluate_timed_clause;
pub use timed_idle::{idle_tail_fraction, idle_tail_stutters};
pub use timed_measure::{
    timed_accumulate, timed_delay_fraction, timed_elapsed, timed_fraction, timed_steps,
    timed_weighted_fraction, MeasureReading,
};
pub use tuple::{
    evaluate_closed_tuple, evaluate_projected_prefix, evaluate_tuple, read_closed_atom,
    ComponentPosition, ComponentTrace, TupleLetters,
};
pub use window::{
    AggregateAtom, AggregateSample, AggregateTerm, InsufficientData, PastWindow, SampledWindow,
    TermError, TermRefusal, WindowLimitReached, WindowRead, WindowRefusal, WindowSource,
    WindowTrace, DEFAULT_MAX_WINDOW_VALUES, MAX_WINDOW_VALUES_SETTING,
};

use crate::context::EvalContext;
use filament_checked::model::temporal::CheckedTemporalClause;
use ix_trace_rs::implements;

/// Evaluate `clause` on `trace` under the clause's profile (FR-327 for a
/// closed trace, FR-328 for a prefix, FR-329 for a lasso).
///
/// A clause under the infinite-trace profile that has a fairness set settles
/// [`TemporalOutcome::MissingFairnessPremise`] on any trace given as
/// observations, and evaluates nothing.
pub fn evaluate<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: TemporalTrace,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    engine::run(
        engine::Subject::of_clause(clause),
        trace,
        engine::Goal::Clause,
        letters,
        ctx,
    )
}

/// Evaluate a completed operation plan with its final state repeated forever.
/// Event-position plans have no closed finite boundary: their stutter steps
/// count like the represented steps. The original clause remains unchanged.
///
/// # Errors
/// [`TemporalRefusal`] for an empty plan behaviour or an unsupported profile.
#[implements("FR-1012-AC-15")]
pub(crate) fn evaluate_plan_stutter<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    len: u64,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    use filament_checked::model::temporal::TemporalProfile;

    if len == 0 {
        return Err(TemporalRefusal::EmptyTrace);
    }
    let profile = match clause.profile() {
        TemporalProfile::EventPositionFalseExtension | TemporalProfile::InfiniteTrace => {
            TemporalProfile::InfiniteTrace
        }
        profile => return Err(TemporalRefusal::ProfileNotEvaluated { profile }),
    };
    engine::run(
        engine::Subject {
            profile,
            ..engine::Subject::of_clause(clause)
        },
        TemporalTrace::Lasso {
            prefix: len - 1,
            loop_len: 1,
        },
        engine::Goal::Clause,
        letters,
        ctx,
    )
}

/// Evaluate `clause` on `trace` like [`evaluate`], for a caller whose trace
/// carries the enabledness a fairness set needs and who has checked the set
/// itself (replay re-executes a model, FR-128): the clause's fairness set
/// does not make the evaluation `MissingFairnessPremise`, and it does not
/// otherwise enter the formula's value.
pub fn evaluate_with_enabledness<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: TemporalTrace,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    engine::run(
        engine::Subject {
            fairness: &[],
            ..engine::Subject::of_clause(clause)
        },
        trace,
        engine::Goal::Clause,
        letters,
        ctx,
    )
}

/// Evaluate a checked bounded protocol lasso after FR-217's scheduler check.
#[implements("FR-1097-AC-11")]
pub fn evaluate_checked_protocol_lasso<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: TemporalTrace,
    admission: &CheckedProtocolLasso<'_>,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    if !admission.admits(clause, trace) {
        return Err(TemporalRefusal::LassoUnderBoundedProfile { profile: clause.profile() });
    }
    evaluate_with_enabledness(clause, trace, letters, ctx)
}

/// [`evaluate_with_enabledness`] that also finds the decisive atom of a
/// violation (FR-330 "The decisive atom") on the same evaluator and context.
pub fn evaluate_with_enabledness_decisive<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: TemporalTrace,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> (
    Result<TemporalOutcome, TemporalRefusal>,
    Option<DecisiveSearch>,
) {
    let (result, decisive, _) = engine::run_seeking(
        engine::Subject {
            fairness: &[],
            ..engine::Subject::of_clause(clause)
        },
        trace,
        engine::Goal::Clause,
        true,
        letters,
        ctx,
    );
    (result, decisive)
}

/// Whether the owning evaluation reached the requested activation position.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ActivationPresence {
    /// The evaluator did not reach this position as an activation candidate.
    #[default]
    Unread,
    /// The checked guard was false at this position.
    Inactive,
    /// The evaluator entered the clause's active formula at this position.
    Active,
}

/// One requested activation and the owning evaluation's observation of it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ActivationObservation {
    /// The logical position, including any represented lasso iteration.
    pub at: TemporalPosition,
    /// What the evaluator established at that position.
    pub presence: ActivationPresence,
    /// The entire closed scope held without an admitted activation.
    pub clause_inactive: bool,
}

/// Read one activation during the same enabledness-checked evaluation that
/// returns the verdict and decisive atom. The observation alone is no verdict.
pub fn evaluate_with_enabledness_at_activation<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: TemporalTrace,
    at: TemporalPosition,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> (
    Result<TemporalOutcome, TemporalRefusal>,
    Option<DecisiveSearch>,
    ActivationObservation,
) {
    let mut activation = ActivationObservation {
        at,
        presence: ActivationPresence::Unread,
        clause_inactive: false,
    };
    let (result, decisive, inactive) = engine::run_seeking_observing_activation(
        engine::Subject {
            fairness: &[],
            ..engine::Subject::of_clause(clause)
        },
        trace,
        engine::Goal::Clause,
        true,
        letters,
        ctx,
        Some(&mut activation),
    );
    activation.clause_inactive = inactive;
    (result, decisive, activation)
}

/// [`evaluate`] that also reports whether the clause is inactive: a guarded
/// `on each` clause over a closed trace or a lasso that holds with no guard
/// true at any position, so no instance of it exists.
pub fn evaluate_reporting_inactive<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: TemporalTrace,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> (Result<TemporalOutcome, TemporalRefusal>, bool) {
    let (result, _, inactive) = engine::run_seeking(
        engine::Subject::of_clause(clause),
        trace,
        engine::Goal::Clause,
        false,
        letters,
        ctx,
    );
    (result, inactive)
}

/// Evaluate `clause` on a finite prefix of `len` positions whose continuation
/// is unknown, under any profile: the three-valued reading of an
/// infinite-trace prefix (FR-328), where a position past the prefix is
/// neither true nor false. `Violated` is a falsity every continuation shares;
/// `Pending` is a prefix that decides nothing. The clause's fairness set is
/// not read (see [`evaluate_with_enabledness`]).
pub fn evaluate_open_prefix<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    len: u64,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    engine::run(
        engine::Subject {
            fairness: &[],
            profile: filament_checked::model::temporal::TemporalProfile::InfiniteTrace,
            ..engine::Subject::of_clause(clause)
        },
        TemporalTrace::Finite { len },
        engine::Goal::Clause,
        letters,
        ctx,
    )
}

/// Evaluate `clause`'s formula at `position` of `trace`, ignoring its
/// activation and fairness (ADR-018 SM-8; FR-125 "Reading a lasso"). A
/// lasso reaches every position by wrapping; a finite trace refuses a
/// position it does not represent. `Holds` and `Violated` are the formula's
/// value at `position`.
pub fn evaluate_at<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    trace: TemporalTrace,
    position: TemporalPosition,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    engine::run(
        engine::Subject::of_clause(clause),
        trace,
        engine::Goal::At(position),
        letters,
        ctx,
    )
}
