// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bounded scan over the canonical successor tuples of one parent.

use std::cmp::Ordering;
use std::collections::BinaryHeap;
use std::sync::Arc;

use filament_exact::{length_amount, StorageLease};
use ix_trace_rs::implements;

use super::{allocation, EvalContext, ExpansionFailure, ModelKeyExpansionError, TransitionLabel};

pub(super) const WINDOW_EDGES: usize = 256;

pub(super) struct EdgeKey {
    transition: Arc<[u8]>,
    pub(super) post: Vec<u8>,
    pub(super) ordinal: u128,
    _lease: StorageLease,
}

impl EdgeKey {
    fn order(&self) -> (&[u8], &[u8], u128) {
        (&self.transition, &self.post, self.ordinal)
    }
}

impl Ord for EdgeKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.order().cmp(&other.order())
    }
}

impl PartialOrd for EdgeKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for EdgeKey {
    fn eq(&self, other: &Self) -> bool {
        self.order() == other.order()
    }
}

impl Eq for EdgeKey {}

impl TransitionLabel for EdgeKey {
    fn encode(&self, _: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        Ok(self.transition.clone())
    }
}

#[derive(Default)]
pub(super) struct EdgeWindow {
    after: Option<EdgeKey>,
    heap: BinaryHeap<EdgeKey>,
    more: bool,
}

impl EdgeWindow {
    // Equal transition/post bytes remain separate occurrences by original position.
    #[implements("FR-101-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
    pub(super) fn insert(
        &mut self,
        transition: Arc<[u8]>,
        post: Vec<u8>,
        ordinal: u128,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let order = (transition.as_ref(), post.as_slice(), ordinal);
        if self
            .after
            .as_ref()
            .is_some_and(|after| order <= after.order())
        {
            return Ok(());
        }
        if self.heap.len() == WINDOW_EDGES {
            self.more = true;
            if self.heap.peek().is_some_and(|last| order >= last.order()) {
                return Ok(());
            }
            self.heap.pop();
        }
        let bytes = std::mem::size_of::<EdgeKey>()
            .saturating_add(transition.len())
            .saturating_add(post.capacity());
        let lease = eval
            .builder()
            .reserve(length_amount(bytes))
            .map_err(ExpansionFailure::from_stop)?;
        self.heap
            .try_reserve(1)
            .map_err(|_| allocation::<EdgeKey>())?;
        self.heap.push(EdgeKey {
            transition,
            post,
            ordinal,
            _lease: lease,
        });
        Ok(())
    }

    pub(super) fn drain(&mut self) -> (Vec<EdgeKey>, bool) {
        let edges = std::mem::take(&mut self.heap).into_sorted_vec();
        let more = std::mem::take(&mut self.more);
        (edges, more)
    }

    pub(super) fn advance(&mut self, after: EdgeKey) {
        self.after = Some(after);
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    #[test]
    #[trace("FR-101-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
    fn lowered_action_window_preserves_edges_with_equal_transition_and_post_keys() {
        let count = WINDOW_EDGES as u128 + 3;
        let transition: Arc<[u8]> = Arc::from([0xc3, 0xa9]);
        let mut window = EdgeWindow::default();
        let mut seen = Vec::new();
        crate::simulation::test_route::with_ctx(|eval| {
            for expected_more in [true, false] {
                for ordinal in (0..count).rev() {
                    window
                        .insert(transition.clone(), vec![b'0'], ordinal, eval)
                        .unwrap();
                }
                let (mut edges, more) = window.drain();
                assert_eq!(more, expected_more);
                let last = edges.pop().unwrap();
                seen.extend(edges.into_iter().map(|edge| edge.ordinal));
                seen.push(last.ordinal);
                window.advance(last);
            }
        });
        assert_eq!(seen, (0..count).collect::<Vec<_>>());
    }
}
