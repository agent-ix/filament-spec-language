// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the temporal evaluator returns: an outcome that settles the clause
//! on the trace, and the typed refusals of a trace it cannot read.

use filament_checked::model::temporal::{FormulaNodeId, TemporalProfile};
use filament_exact::Incomplete;
use filament_semantic_value::catalog::Category;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::fairness::FairnessConstraint;
use ix_trace_rs::implements;

use super::letters::UndefinedCause;
use super::position::{PositionRefusal, TemporalPosition};
use super::window::{InsufficientData, WindowLimitReached, WindowRefusal};

/// A claim that is not defined on the trace (ADR-018 UE-2): where it first
/// reads an undefined atom, and why.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndefinedEvaluation {
    /// The first position at which an atom the clause reads is undefined.
    pub at: TemporalPosition,
    /// The first undefined atom at `at`, in clause-node order.
    pub cause: UndefinedCause,
}

/// A window aggregate activation that lacks its required data (FR-327).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InsufficientDataEvaluation {
    /// The first position whose activation lacked data.
    pub at: TemporalPosition,
    /// The first short window atom at `at`, in clause-node order.
    pub atom: FormulaNodeId,
    /// The window's available and required counts.
    pub data: InsufficientData,
}

/// The settlement of a clause on one trace (FR-327 "Outputs").
#[derive(Debug)]
pub enum TemporalOutcome {
    /// `Completed(true)`: every activation evaluated true. Evidence for this
    /// trace only (`tested`), never `proved` (ADR-014 section 8).
    Holds,
    /// `Completed(false)`: the first activation, in position order, that
    /// evaluated false.
    Violated {
        /// The position of that activation.
        at: TemporalPosition,
    },
    /// The claim is not defined on the trace; it does not hold on it.
    Undefined(UndefinedEvaluation),
    /// No activation decides the clause because a window has too little data.
    InsufficientData(InsufficientDataEvaluation),
    /// A finite prefix that neither shows a bad prefix nor can show more
    /// (FR-328): O-16 inconclusive.
    Pending,
    /// The clause has a fairness set and the trace carries no enabledness
    /// to check it against (FR-328, FR-329): O-16 unsupported, wire cause
    /// `unsupported_projection`/`missing-fairness-premise`.
    MissingFairnessPremise {
        /// The first constraint of the checked fairness set.
        constraint: FairnessConstraint,
    },
    /// The work budget ran out; no truth value (ADR-014 TR-5).
    Incomplete(Incomplete),
    /// A semantic family result was incomplete independently of the kernel meter.
    FamilyIncomplete(crate::semantic_incomplete::SemanticIncomplete),
    /// A window aggregate outgrew `max_window_values` (FR-194; ADR-018
    /// V-7); no truth value.
    WindowLimitReached(WindowLimitReached),
}

/// A repeatable stream read. Ordinary readings are owned; a semantic
/// incomplete terminal is borrowed from the stream's retained terminal cause.
#[derive(Debug)]
pub enum TemporalOutcomeView {
    /// An ordinary reading produced by this call.
    Owned(TemporalOutcome),
    /// The terminal semantic cause retained by the stream.
    FamilyIncomplete(std::sync::Arc<crate::semantic_incomplete::SemanticIncomplete>),
}

impl TemporalOutcomeView {
    /// The ADR-013 category of the represented outcome.
    pub fn category(&self) -> Category {
        match self {
            Self::Owned(outcome) => outcome.category(),
            Self::FamilyIncomplete(_) => Category::Incomplete,
        }
    }
}

impl TemporalOutcome {
    /// The ADR-013 O-16 category of this outcome (FR-327 "Results").
    pub fn category(&self) -> Category {
        match self {
            Self::Holds => Category::Success,
            Self::Violated { .. } | Self::Undefined(_) => Category::Violation,
            Self::InsufficientData(_) => Category::Undefined,
            Self::Pending => Category::Inconclusive,
            Self::MissingFairnessPremise { .. } => Category::Unsupported,
            Self::Incomplete(_) | Self::FamilyIncomplete(_) | Self::WindowLimitReached(_) => {
                Category::Incomplete
            }
        }
    }
}

/// Why a trace cannot be read at all.
#[derive(Debug, thiserror::Error)]
pub enum TemporalRefusal {
    /// Native construction failed before the requested reading completed.
    #[error("native construction failed: {0:?} ")]
    NativeConstruction(crate::simulation::model::ClauseOutcome),
    /// A source identity read stopped with its original canonical cause.
    #[error(transparent)]
    Encoding(crate::simulation::EncodingRefusal),
    /// A finite trace holds no observation (FR-327 "Inputs").
    #[error("a finite trace holds at least one observation")]
    EmptyTrace,
    /// A tuple whose component count differs from the hyper clause's trace
    /// variables (FR-175 "Inputs").
    #[error("the tuple holds {found} traces for {expected} trace variables")]
    TupleArity {
        /// The clause's trace variables.
        expected: usize,
        /// The components supplied.
        found: usize,
    },
    /// A hyper clause with `align skip` (HP-6, FR-178) handed to the lockstep
    /// evaluator: such a clause is read over projected prefixes, never in
    /// lockstep.
    #[error("a clause with `align skip` is read over projected prefixes, not in lockstep")]
    AlignSkipNotLockstep,
    /// A clause that is not projection-aligned (HP-6) handed to the projected
    /// prefix evaluator: a projected prefix is read for an `align skip`
    /// clause only.
    #[error("a projected prefix is read for a projection-aligned (HP-6) clause only")]
    NotProjectionAligned,
    /// A lasso with an empty loop (FR-329 "Lasso shape").
    #[error("a lasso holds at least one loop position")]
    EmptyLoop,
    /// A lasso's prefix and loop together exceed `u64` positions.
    #[error("a lasso's prefix and loop exceed u64 positions")]
    TraceTooLong,
    /// A lasso under a bounded profile: only the infinite-trace profile
    /// reads one (FR-329), but for a lasso whose loop has no counted step
    /// (ADR-027 PB-3, FR-338), which never leaves a bounded horizon. Remaining
    /// work: STD-254 settles that exception against FR-329.
    #[error("a lasso is read under the infinite-trace profile only, not {profile:?}")]
    LassoUnderBoundedProfile {
        /// The clause's profile.
        profile: TemporalProfile,
    },
    /// The profile reads timestamped instants, which a position trace does
    /// not carry.
    #[error("{profile:?} reads timestamped instants, which this trace does not carry")]
    ProfileNotEvaluated {
        /// The clause's profile.
        profile: TemporalProfile,
    },
    /// A `Finite` or `Lasso` trace handed to a clause under the finite-window
    /// profile, which reads the stamps of a timestamped trace (FR-501 "Entry
    /// through the spine").
    #[error(
        "{profile:?} reads the stamps of a timestamped trace, which this trace does not carry"
    )]
    TraceCarriesNoStamps {
        /// The clause's profile.
        profile: TemporalProfile,
    },
    /// A clause handed to the finite-window evaluator that was not checked
    /// under the timestamped-event finite-window profile (FR-501).
    #[error("the finite-window evaluator reads a clause under the timestamped-event finite-window profile, not {profile:?}")]
    NotFiniteWindowProfile {
        /// The clause's profile.
        profile: TemporalProfile,
    },
    /// Two positions of equal stamp that take part in an order-sensitive
    /// operator lack comparable order keys; the later position (FSpec
    /// FR-090-AC-4).
    #[error("the positions of equal stamp at {position:?} have no comparable order key")]
    UnorderedTie {
        /// The later of the two positions.
        position: TemporalPosition,
    },
    /// A clause handed to the timed evaluator that was not checked under the
    /// timed profile (FR-234).
    #[error("the timed evaluator reads a clause under the timed profile, not {profile:?}")]
    NotTimedProfile {
        /// The clause's profile.
        profile: TemporalProfile,
    },
    /// A timed lasso whose loop has no positive total delay: the behaviour
    /// would not be time-divergent (ADR-026 CT-2).
    #[error("a timed lasso's loop has no positive total delay")]
    NonPositiveLoopDelay,
    /// A timed lasso whose loop re-enters its start before the last
    /// represented position's stamp.
    #[error("a timed lasso's loop re-enters its start before the last represented stamp")]
    LoopReentersBeforeLastStamp,
    /// A timed trace whose stamp is negative (FR-231: a stamp is a
    /// non-negative exact rational).
    #[error("the time stamp at {position:?} is negative")]
    NegativeStamp {
        /// The first position with a negative stamp.
        position: TemporalPosition,
    },
    /// A timed trace whose stamp is below its predecessor's (FR-231: stamps
    /// are non-decreasing).
    #[error("the time stamp at {position:?} is below its predecessor's")]
    DecreasingStamp {
        /// The first position whose stamp decreases.
        position: TemporalPosition,
    },
    /// A finite recording whose completeness boundary precedes its last stamp.
    #[error("the timed trace's through stamp precedes its last position")]
    ThroughBeforeLastStamp,
    /// A time-lock stamp before the trace's last position.
    #[error("the time-lock stamp precedes the timed trace's last position")]
    LockBeforeLastStamp,
    /// A time-lock on a lasso, whose time diverges.
    #[error("a timed lasso diverges in time and has no time-lock")]
    LockedLasso,
    /// A position is outside the represented trace (FR-327 "Positions").
    #[error(transparent)]
    Position(#[from] PositionRefusal),
    /// A window aggregate cannot be read on the trace.
    #[error(transparent)]
    Window(#[from] WindowRefusal),
    /// A `holds` condition the clause reads was refused at `at` by its S6a
    /// evaluation (FR-327 "Refused condition"). The refusal itself, which may
    /// be the kernel's `CheckedInvariant`, is kept by the letter that read
    /// the condition; no activation before `at` evaluated false and no atom
    /// before it was undefined.
    #[error("a holds condition was refused at {at:?}")]
    ConditionRefused {
        /// The position of the refused condition.
        at: TemporalPosition,
    },
    /// An invariant of the checked clause or the evaluator broke.
    #[error("temporal evaluation broke invariant {0:?}")]
    Fault(InternalFault),
}

impl TemporalRefusal {
    /// The catalog code of this refusal: `invalid_runtime_input`/`invalid-value`
    /// for a malformed trace or position (FR-327, FR-329),
    /// `unsupported_construct`/`expression-form` for a profile or trace shape
    /// the evaluator does not read, and
    /// `runtime_invariant`/`established-invariant-broken` for a fault.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn catalog_code(&self) -> CatalogCode {
        match self {
            Self::NativeConstruction(_) => fsl_foundation::diagnostic::ALLOCATION_FAILED,
            Self::EmptyTrace
            | Self::EmptyLoop
            | Self::TraceTooLong
            | Self::TupleArity { .. }
            | Self::NegativeStamp { .. }
            | Self::DecreasingStamp { .. }
            | Self::ThroughBeforeLastStamp
            | Self::LockBeforeLastStamp
            | Self::LockedLasso
            | Self::NonPositiveLoopDelay
            | Self::LoopReentersBeforeLastStamp
            | Self::NotFiniteWindowProfile { .. }
            | Self::TraceCarriesNoStamps { .. }
            | Self::UnorderedTie { .. }
            | Self::Window(_) => CatalogCode::new("invalid_runtime_input", "invalid-value"),
            Self::AlignSkipNotLockstep
            | Self::NotProjectionAligned
            | Self::LassoUnderBoundedProfile { .. }
            | Self::ProfileNotEvaluated { .. }
            | Self::NotTimedProfile { .. } => {
                CatalogCode::new("unsupported_construct", "expression-form")
            }
            Self::Position(refusal) => refusal.catalog_code(),
            // The refusal's own record is the letter's; this code is only
            // the evaluator's, for a caller that holds no such record.
            Self::ConditionRefused { .. } => {
                CatalogCode::new("runtime_invariant", "established-invariant-broken")
            }
            Self::Encoding(error) => match error {
                crate::simulation::EncodingRefusal::Limit(limit) => {
                    filament_semantic_value::catalog::CatalogCoded::catalog_code(limit)
                }
                crate::simulation::EncodingRefusal::Allocation { .. } => {
                    CatalogCode::new("resource_exhausted", "allocation-failed")
                }
                crate::simulation::EncodingRefusal::NoEncoding(_) => {
                    CatalogCode::new("invalid_runtime_input", "invalid-value")
                }
            },
            Self::Fault(fault) => fault.catalog_code(),
        }
    }
}
