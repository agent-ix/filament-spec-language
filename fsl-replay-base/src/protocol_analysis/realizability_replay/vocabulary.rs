// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stored disagreement reasons for a realizability counterexample replay.

/// Why a realizability counterexample's replay disagrees with the arena or
/// the request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RealizabilityDisagreement {
    /// The counterexample's key is not the request's realizability key.
    KeyMismatch,
    /// The FR-351 record is not the one the request's root and the
    /// counterexample give.
    RecordMismatch,
    /// A play's initial state does not exist, or a step is not the admitted
    /// successor its index names; `at` is the step's index in its play.
    StepNotSuccessor {
        /// The step's index.
        at: usize,
    },
    /// A play exceeds `max_depth`, or a history's end that the role could
    /// still step from exceeds `max_history`.
    BeyondBounds,
    /// The stated role is no role of the protocol.
    UnknownRole,
    /// The role's observations of the two histories differ.
    Distinguishable,
    /// The two stated actions are one action.
    SameAction,
    /// A stated action is not enabled for the role at its history's end.
    ActionNotEnabled,
    /// An action is enabled at both ends, so the two ends need not require
    /// different actions.
    NotDisjoint,
    /// At a state where a play takes a role step some move is another step,
    /// so the role could delay it or another could reorder around it.
    Avoidable,
    /// Another role or the environment can move at a history's end, so the
    /// role could wait there for an action the end does not enable yet.
    NotSoleMover,
    /// A state a play passes through, or a history's end, carries a finding
    /// (a violated invariant or an undecided evaluation), which the engine
    /// never steps past or decides at.
    FindingOnPlay,
    /// A defeating play does not end in a violation of the stated
    /// obligation, or no play is stated.
    NotTheStatedViolation,
}
