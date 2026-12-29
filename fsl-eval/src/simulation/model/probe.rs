// SPDX-License-Identifier: AGPL-3.0-or-later
//! Feature-gated event bridge to the model checker's caller-owned probe.

/// Work performed by the model identity and expansion providers.
#[derive(Clone, Copy, Debug)]
pub enum ModelWorkEvent {
    /// Whole raw state writes through the unmetered identity provider.
    RawStateEncode,
    /// Whole raw state writes under a caller-owned admission budget.
    BudgetedStateEncode,
    /// Whole state writes through the generic `ModelKey` encoder.
    TreeStateEncode,
    /// Canonical transition-order writes on a memo miss.
    TransitionEncode,
    /// Object sort-key writes during symmetry canonicalisation.
    SymmetryObjectEncode,
    /// Completed raw model expansions, before explorer deduplication.
    ModelExpansion,
    /// Successors emitted by those raw expansions, including revisits.
    GeneratedSuccessor,
    /// Candidate-budget units used by completed raw expansions.
    CompletedCandidateBudgetUse,
}

/// The analysis layer's probe receives work from its model systems.
pub trait ModelWorkObserver: Send + Sync {
    /// Record `count` occurrences of the provider event.
    fn record(&self, event: ModelWorkEvent, count: u64);
}
