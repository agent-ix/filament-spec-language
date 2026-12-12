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

pub(super) use fsl_replay_base::probability_certificate::timed_chain::vocabulary;
pub use vocabulary::{ChainRefusal, TimedChain, TimedChainBranch, TimedChainState};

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
