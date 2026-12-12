// SPDX-License-Identifier: AGPL-3.0-or-later
//! The replay outcomes a hybrid trace keeps on a record (FSpec FR-193
//! "Trace replay"); the replays that produce them are `hybrid_replay`.

use fsl_foundation::diagnostic::JsonPointer;

/// The outcome of static replay (FR-450 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StaticReplay {
    /// No check is definitely false.
    Consistent,
    /// The first check, in trace order, that is definitely false.
    Inconsistent {
        /// The RFC 6901 pointer of the member the check reads.
        at: JsonPointer,
        /// Which check.
        check: StaticCheck,
    },
}

impl StaticReplay {
    /// The encoded contribution of this replay result to its retained record.
    pub(crate) fn measured_bytes(&self) -> usize {
        match self {
            Self::Consistent => 0,
            Self::Inconsistent { at, .. } => at.to_string().len(),
        }
    }
}

/// FSpec FR-193's static checks 1 to 5.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum StaticCheck {
    /// 1: `start` meets an initial entry of its mode.
    Initial,
    /// 2: a state meets its mode's invariant.
    Invariant,
    /// 3: no time runs backwards and a jump takes no time.
    Time,
    /// 4: the source invariant, the guard and the reset across a jump.
    Jump,
    /// 5: a lasso's last state meets the state it returns to.
    Loop,
    /// 6: the finite end of the final dwell.
    End,
}

impl StaticCheck {
    /// The check's number on the stored record's `replay` member.
    pub const fn number(self) -> u8 {
        match self {
            Self::Initial => 1,
            Self::Invariant => 2,
            Self::Time => 3,
            Self::Jump => 4,
            Self::Loop => 5,
            Self::End => 6,
        }
    }
}

/// The replay outcomes kept with a trace on an `inconclusive` record: FSpec
/// FR-193's `replay` member, `static` and, when exact replay ran and did not
/// reproduce, `exact`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReplayRecord {
    /// The static replay outcome.
    pub static_outcome: StaticReplay,
    /// The exact replay outcome, when exact replay ran and did not
    /// reproduce the trace.
    pub exact: Option<ExactRecord>,
}

/// An exact replay outcome that settles no value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExactRecord {
    /// The trace is not eligible for exact replay.
    NotExact,
    /// The first exact check that fails.
    NotReproduced {
        /// The RFC 6901 pointer of the member the check reads.
        at: JsonPointer,
        /// Which check.
        check: ExactCheck,
    },
}

impl ExactRecord {
    /// The encoded contribution of this replay result to its retained record.
    pub(crate) fn measured_bytes(&self) -> usize {
        match self {
            Self::NotExact => 0,
            Self::NotReproduced { at, .. } => at.to_string().len(),
        }
    }
}

/// FSpec FR-193's exact checks 1 to 5.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ExactCheck {
    /// 1: `start` satisfies an initial entry.
    Initial,
    /// 2: a dwell's solution reaches the jump's `before` and keeps the
    /// mode's invariant.
    Dwell,
    /// 3: the guard, the jump's time, the reset and the target invariant.
    Jump,
    /// 4: a lasso returns to the state it names after a positive dwell.
    Loop,
    /// 5: the claim is false on the replayed behaviour.
    Claim,
}

impl ExactCheck {
    /// The check's number on the stored record's `replay` member.
    pub const fn number(self) -> u8 {
        match self {
            Self::Initial => 1,
            Self::Dwell => 2,
            Self::Jump => 3,
            Self::Loop => 4,
            Self::Claim => 5,
        }
    }
}
