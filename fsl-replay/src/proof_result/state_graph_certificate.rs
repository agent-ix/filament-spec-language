// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-169's state-graph certificate: the data the producer writes and the
//! checker reads.

use fsl_eval::simulation::StateKey;

/// FR-169's state-graph certificate of one item instance.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StateGraphCertificate {
    /// Every explored model state's full canonical key, strictly ascending.
    pub closure: Vec<StateKey>,
    /// `possible` and `always possible`: `(closure index, d)`, the state's
    /// distance to the nearest target state, for every state that reaches
    /// one; ascending by index.
    pub ranks: Vec<(u64, u32)>,
    /// `unique path`: `(closure index, count, order)` for every node of `H`:
    /// its path count to `to`, saturated at 2, and its position in a reverse
    /// topological order of `H`; ascending by index.
    pub counts: Vec<(u64, u8, u64)>,
}
