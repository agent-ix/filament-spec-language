// SPDX-License-Identifier: AGPL-3.0-or-later
//! The values the FR-621 instance fold reads and returns (ADR-039 rank 0).
//! The fold and record selection live in `fsl-engine-kernel::instance_records`.

/// One instance's verdict, pushed to an `InstanceFold` in canonical
/// instance order. `O` is the route's own outcome for the instance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InstanceVerdict<O> {
    /// The instance is refuted: the item is refuted by it.
    Refuted(O),
    /// The instance is proved.
    Proved(O),
    /// The instance ended undecided, at a bound or on a per-instance limit.
    NotProved(O),
    /// A run-level end stopped the instance (FR-126 "TP-4 items"): no later
    /// instance is decided. `cancel` is set for a cancellation, which gives
    /// the item's outcome whatever an earlier instance gave.
    RunStop {
        /// The stopped instance's outcome.
        outcome: O,
        /// Whether the end is a cancellation.
        cancel: bool,
    },
}

/// Whether the caller decides the next instance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InstanceRecordStep {
    /// Decide the next instance.
    Next,
    /// Decide no further instance and call `InstanceFold::finish`.
    Stop,
}

/// The item's settlement over its instances.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Combined<O> {
    /// The first refuted instance, at `index`.
    Refuted {
        /// The instance's position in canonical order.
        index: usize,
        /// Its outcome.
        outcome: O,
    },
    /// A run-level end settles the item: a cancellation, or a stop with no
    /// earlier not-proved instance.
    Stopped {
        /// The stopped instance's position.
        index: usize,
        /// Its outcome.
        outcome: O,
    },
    /// No instance is refuted and the first not-proved one, at `index`,
    /// settles the item.
    NotProved {
        /// The instance's position in canonical order.
        index: usize,
        /// Its outcome.
        outcome: O,
    },
    /// Every instance is proved: their outcomes in canonical order.
    Proved {
        /// One outcome per instance.
        proofs: Vec<O>,
    },
}
