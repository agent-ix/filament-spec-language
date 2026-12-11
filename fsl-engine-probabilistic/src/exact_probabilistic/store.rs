// SPDX-License-Identifier: AGPL-3.0-or-later
//! The state-store contract shared by the untimed and digital EN-5 builders.

/// Append product states while preserving each builder's existing storage.
/// The digital builder retains a `Vec`; the untimed builder retains states in
/// `RetainedGraph` and keeps graph-specific admission in its own producer.
pub(super) trait ProductStateStore<S> {
    /// Number of states already stored.
    fn state_count(&self) -> usize;

    /// Store the next state in discovery order.
    fn push_state(&mut self, state: S);

    /// Bytes admitted for one state by the existing builder policy.
    fn reserved_bytes_per_state(&self) -> usize;
}

impl<S> ProductStateStore<S> for Vec<S> {
    fn state_count(&self) -> usize {
        self.len()
    }

    fn push_state(&mut self, state: S) {
        self.push(state);
    }

    fn reserved_bytes_per_state(&self) -> usize {
        std::mem::size_of::<S>()
    }
}
