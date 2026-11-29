// SPDX-License-Identifier: AGPL-3.0-or-later
//! The refuting chain of an expected-elapsed claim (FR-922 "Behavior",
//! FR-921).
//!
//! A refutation of an expected-elapsed bound over a branching subject states
//! a finite induced Markov chain: for each state its chosen exact delay, its
//! chosen operation and its branches. The producer writes this type and the
//! checker reads the same type; the checker rebuilds every state from the
//! stated delays and solves the value itself.

use filament_exact::Rational;

/// One branch of a chain state: a target state index and its probability.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedChainBranch {
    /// Index of the target state in [`TimedChain::states`].
    pub target: u32,
    /// The exact probability of the branch.
    pub probability: Rational,
}

/// One state of a refuting chain.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedChainState {
    /// Lowercase hexadecimal of the state's FR-236 timed-state key: the model
    /// state and the exact clock valuation, before the state's delay.
    pub state: String,
    /// The exact delay taken in the state before its operation runs.
    pub delay: Rational,
    /// The operation run after the delay; empty for a goal state.
    pub action: String,
    /// The operation's draws, merged by target. A goal state has none.
    pub branches: Vec<TimedChainBranch>,
    /// Whether the state satisfies the claim's target predicate.
    pub goal: bool,
}

/// A finite chain that refutes an expected-elapsed bound, with the value its
/// producer solved for the initial state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedChain {
    /// Index of the initial state.
    pub initial: u32,
    /// The stated expected elapsed time from the initial state.
    pub value: Rational,
    /// The chain's states.
    pub states: Vec<TimedChainState>,
}
