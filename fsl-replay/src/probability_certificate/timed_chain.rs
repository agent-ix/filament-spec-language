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
    /// The operation run after the delay, as its checked declaration identity
    /// text names it (the canonical `{"node":..,"package":..}` text); empty
    /// for a goal state.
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

/// Why a refuting chain was refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ChainRefusal {
    /// A non-goal state's probabilities do not sum to 1, or one is negative.
    ProbabilitiesDoNotSumToOne,
    /// A branch names a state the chain does not have.
    TargetOutOfRange,
    /// A goal state has branches, an action or a delay, two states share a
    /// key, a state is not reached from the initial one, or there is no
    /// initial state.
    Malformed,
    /// Some state cannot reach the goal: its expected time is infinite.
    Improper,
    /// The chain or its solve exceeds the checker's limits.
    LimitReached,
    /// The checker's own recomputation reaches a state whose key differs from
    /// the stated one.
    StateDiffers,
    /// A state's stated goal flag differs from the claim's target predicate.
    GoalDiffers,
    /// The model does not admit the stated delay in the state.
    DelayNotAdmitted,
    /// The stated operation is not one enabled action of the state, or one of
    /// its draws is not an enabled step.
    ActionNotEnabled,
    /// The stated branches differ from the operation's draws.
    BranchesDiffer,
    /// The stated value differs from the value the checker solved.
    ValueDiffers,
    /// The solved value does not violate the claim's bound.
    DoesNotRefute,
    /// The document carries failure rows or a policy, which a refutation by a
    /// chain does not state.
    ExtraEvidence,
}

/// The checker's acceptance of a refuting chain: the only evidence a
/// `refuted` record of an expected-elapsed claim is built from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReproducedTimedChain {
    item: crate::ObligationIdentity,
    value: Rational,
}

impl ReproducedTimedChain {
    pub(crate) fn new(item: crate::ObligationIdentity, value: Rational) -> Self {
        Self { item, value }
    }

    /// The claim the chain refutes.
    pub fn item(&self) -> &crate::ObligationIdentity {
        &self.item
    }

    /// The value the checker solved for the chain.
    pub fn value(&self) -> &Rational {
        &self.value
    }
}
