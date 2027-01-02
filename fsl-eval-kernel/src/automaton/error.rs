// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one refusal type of the automaton kernels and of the property-automaton
//! translation built on them.

use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{CancelCause, PhysicalStop};
use thiserror::Error;

use crate::automaton::state::StateId;

impl From<PhysicalStop> for AutomatonError {
    fn from(stop: PhysicalStop) -> Self {
        match stop {
            PhysicalStop::Allocation { requested_bytes } => Self::Allocation {
                requested: requested_bytes,
            },
            PhysicalStop::WorkspaceLimit {
                class,
                bound,
                requested,
            } => Self::WorkspaceLimit {
                class,
                bound,
                requested,
            },
            PhysicalStop::Capacity { requested } => Self::Capacity { requested },
        }
    }
}

impl AutomatonError {
    /// Recover the storage owner's original stop.
    pub fn physical(self) -> Option<PhysicalStop> {
        match self {
            Self::Allocation { requested } => Some(PhysicalStop::Allocation {
                requested_bytes: requested,
            }),
            Self::WorkspaceLimit {
                class,
                bound,
                requested,
            } => Some(PhysicalStop::WorkspaceLimit {
                class,
                bound,
                requested,
            }),
            Self::Capacity { requested } => Some(PhysicalStop::Capacity { requested }),
            _ => None,
        }
    }
}

/// Why an automaton kernel refused its input or stopped.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
pub enum AutomatonError {
    /// An atom index is not below the number of atoms a letter holds.
    #[error("atom index {index} is not below the {max} atoms a letter holds")]
    AtomOutOfRange {
        /// The index asked for.
        index: usize,
        /// The number of atoms a letter holds.
        max: usize,
    },
    /// A state does not exist in the automaton or numbering asked.
    #[error("automaton state {state:?} does not exist")]
    UnknownState {
        /// The state asked for.
        state: StateId,
    },
    /// A monitor was asked for over an automaton that carries acceptance
    /// sets; only a safety automaton has a bad-prefix monitor.
    #[error("a safety automaton carries no acceptance sets; this one has {sets}")]
    NotSafetyAutomaton {
        /// The number of acceptance sets the automaton carries.
        sets: usize,
    },
    /// Numbering one more state would exceed the state limit
    /// (`max_automaton_states`, ADR-018 IV-6).
    #[error("the automaton reached its limit of {limit} states")]
    StateLimit {
        /// The limit that was reached.
        limit: u64,
    },
    /// A tableau allocation failed before the successor row could be produced.
    #[error("the automaton could not allocate {requested} bytes")]
    Allocation {
        /// Bytes requested by the failed reservation.
        requested: usize,
    },
    /// The route's live storage owner denied a tableau allocation.
    #[error("the automaton exceeded its {bound}-byte {class:?} storage bound")]
    WorkspaceLimit {
        /// Owner of the storage.
        class: filament_exact::StorageClass,
        /// Live byte bound.
        bound: u64,
        /// Needed live bytes.
        requested: filament_exact::Needed,
    },
    /// The tableau capacity is not representable.
    #[error("the automaton requested an unrepresentable capacity")]
    Capacity {
        /// Needed bytes.
        requested: filament_exact::Needed,
    },
    /// A structural history key cannot fit under its canonical input-byte
    /// ceiling and must be refused before expanding its offset set.
    #[error("the automaton state key exceeds its {limit}-byte encoding limit")]
    KeyEncodingLimit {
        /// The key's byte ceiling.
        limit: u64,
    },
    /// An interval's lower bound exceeds its upper bound.
    #[error("interval lower bound {lower} exceeds upper bound {upper}")]
    InvertedInterval {
        /// The lower bound.
        lower: u64,
        /// The upper bound.
        upper: u64,
    },
    /// A past operator's operand holds a future operator: its truth at the
    /// previous position is not a function of the history, so the automaton
    /// cannot track it as state (ADR-018 SM-6). Remaining work: QSL-878.
    #[error("a past operator's operand holds a future operator")]
    PastOverFuture,
    /// A punctual interval on an operator the negation starts at many
    /// positions, or on a past operator read below a future one. No timed
    /// automaton accepts such a negation in general: the timed regular
    /// languages are not closed under complement, and the set of words in
    /// which no two events lie exactly one unit apart is not timed regular
    /// (Alur and Dill, "A theory of timed automata", 1994). FR-242 reads
    /// TT-3 and TT-4 with no punctual interval (FR-234 disposes of them);
    /// such an interval reaches this automaton only in a TT-2 window.
    #[error("a punctual interval is started or read at many positions")]
    RepeatedPunctualInterval,
    /// The construction needs more automaton clocks than it builds: each
    /// interval operator started at many positions takes two clocks per
    /// copy, and its copies grow with `a / (b - a)`.
    #[error("the claim automaton needs at least {clocks} clocks, above its limit of {limit}")]
    ClockLimit {
        /// The clocks the construction needs, or, for an interval refused
        /// before its copies are counted, a lower bound on them, saturated.
        clocks: usize,
        /// The limit.
        limit: usize,
    },
    /// The clause's profile has no property automaton.
    #[error("the {profile:?} profile has no property automaton")]
    ProfileNotTranslated {
        /// The profile the clause was checked under.
        profile: TemporalProfile,
    },
    /// The translation's own invariant broke.
    #[error("the property-automaton translation broke its invariant `{invariant}`")]
    Invariant {
        /// The stable name of the invariant.
        invariant: &'static str,
    },
    /// The caller's cancellation handle fired while the automaton was being
    /// translated or expanded; the cause is the handle's own.
    #[error("the automaton translation was cancelled: {0:?}")]
    Cancelled(CancelCause),
}
