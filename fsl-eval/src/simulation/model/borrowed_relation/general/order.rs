// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bounded scan over the canonical successor tuples of one parent.

use std::collections::BinaryHeap;
use std::sync::Arc;

use super::{allocation, EvalContext, ExpansionFailure, ModelKeyExpansionError, TransitionLabel};

pub(super) const WINDOW_EDGES: usize = 256;

// Derived order compares unsigned bytes, then the original candidate
// position. Equal transition/post bytes remain separate edge occurrences.
#[derive(Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct EdgeKey {
    pub(super) transition: Arc<[u8]>,
    pub(super) post: Vec<u8>,
    pub(super) ordinal: u128,
}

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
    pub(super) fn insert(&mut self, edge: EdgeKey) -> Result<(), ExpansionFailure> {
        if self.after.as_ref().is_some_and(|after| &edge <= after) {
            return Ok(());
        }
        if self.heap.len() < WINDOW_EDGES {
            self.heap
                .try_reserve(1)
                .map_err(|_| allocation::<EdgeKey>())?;
            self.heap.push(edge);
        } else {
            self.more = true;
            if let Some(mut last) = self.heap.peek_mut() {
                if edge < *last {
                    *last = edge;
                }
            }
        }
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
        for expected_more in [true, false] {
            for ordinal in (0..count).rev() {
                window
                    .insert(EdgeKey {
                        transition: transition.clone(),
                        post: vec![b'0'],
                        ordinal,
                    })
                    .unwrap();
            }
            let (mut edges, more) = window.drain();
            assert_eq!(more, expected_more);
            let last = edges.pop().unwrap();
            seen.extend(edges.into_iter().map(|edge| edge.ordinal));
            seen.push(last.ordinal);
            window.advance(last);
        }
        assert_eq!(seen, (0..count).collect::<Vec<_>>());
    }
}
