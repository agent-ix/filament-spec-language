// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bounded scan over the canonical successor tuples of one parent.

use std::cmp::Ordering;
use std::collections::BinaryHeap;
use std::sync::Arc;

use filament_exact::{length_amount, StorageLease};
use fsl_eval_kernel::exact_key_index::ExactKeyView;
use ix_trace_rs::implements;

use super::super::canonical::{self, CanonicalKeyProjection};
use super::{
    allocation, stop, EvalContext, ExpansionFailure, ModelKeyExpansionError, TransitionLabel,
    BROKEN,
};

pub(super) const WINDOW_EDGES: usize = 256;
const SLOT_BYTES: u64 = std::mem::size_of::<EdgeKey>() as u64;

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
    backing: Option<StorageLease>,
    more: bool,
}

pub(super) struct OrderedEdges {
    edges: std::vec::IntoIter<EdgeKey>,
    _backing: Option<StorageLease>,
}

impl OrderedEdges {
    pub(super) fn pop_last(&mut self) -> Option<EdgeKey> {
        self.edges.next_back()
    }
}

impl Iterator for OrderedEdges {
    type Item = EdgeKey;

    fn next(&mut self) -> Option<Self::Item> {
        self.edges.next()
    }
}

fn available(eval: &EvalContext<'_>) -> u64 {
    eval.builder().bound().saturating_sub(eval.builder().live())
}

impl EdgeWindow {
    // Equal transition/post bytes remain separate occurrences by original position.
    #[implements("FR-101-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
    pub(super) fn insert(
        &mut self,
        transition: Arc<[u8]>,
        post: &CanonicalKeyProjection,
        ordinal: u128,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let compare = |edge: &EdgeKey| {
            transition
                .as_ref()
                .cmp(&edge.transition)
                .then_with(|| post.bytes().cmp(edge.post.iter().copied()))
                .then_with(|| ordinal.cmp(&edge.ordinal))
        };
        let bytes = length_amount(transition.len())
            .saturating_add(post.exact_len().map_err(|_| stop(BROKEN))?);
        let Some(mut lease) = self.admit(&compare, bytes, eval)? else {
            return Ok(());
        };
        // Replay needs the exact scanned key only for edges this window keeps.
        let retained = post.try_to_vec().map_err(canonical::expansion_failure)?;
        let actual = length_amount(transition.len().saturating_add(retained.capacity()));
        if actual != bytes {
            drop(lease);
            let Some(recharged) = self.admit(compare, actual, eval)? else {
                return Ok(());
            };
            lease = recharged;
        }
        self.push(
            EdgeKey {
                transition,
                post: retained,
                ordinal,
                _lease: lease,
            },
            eval,
        )
    }

    fn admit(
        &mut self,
        compare: impl Fn(&EdgeKey) -> Ordering,
        bytes: u64,
        eval: &EvalContext<'_>,
    ) -> Result<Option<StorageLease>, ExpansionFailure> {
        if self
            .after
            .as_ref()
            .is_some_and(|after| compare(after).is_le())
        {
            return Ok(None);
        }
        // Once a key is omitted, the retained maximum must never increase:
        // a later, cheaper key could otherwise follow an omitted predecessor.
        if self.more && self.heap.peek().is_some_and(|last| compare(last).is_ge()) {
            return Ok(None);
        }
        loop {
            let full = self.heap.len() == WINDOW_EDGES;
            if !full {
                if self.fits(bytes, eval) {
                    break;
                }
                if self.heap.capacity() > self.heap.len() + 1 {
                    self.heap.shrink_to(self.heap.len() + 1);
                    self.charge_backing(self.heap.capacity(), eval)?;
                    if self.fits(bytes, eval) {
                        break;
                    }
                }
            }
            let Some(last) = self.heap.peek() else {
                // A single key must fit even in an otherwise empty window.
                break;
            };
            self.more = true;
            if compare(last).is_ge() {
                return Ok(None);
            }
            self.heap.pop();
        }
        eval.builder()
            .reserve(bytes)
            .map(Some)
            .map_err(ExpansionFailure::from_stop)
    }

    fn push(&mut self, edge: EdgeKey, eval: &EvalContext<'_>) -> Result<(), ExpansionFailure> {
        if self.heap.len() == self.heap.capacity() {
            self.grow_backing(eval)?;
        }
        self.heap.push(edge);
        Ok(())
    }

    fn fits(&self, bytes: u64, eval: &EvalContext<'_>) -> bool {
        let slot = if self.heap.len() == self.heap.capacity() {
            SLOT_BYTES
        } else {
            0
        };
        bytes.saturating_add(slot) <= available(eval)
    }

    fn grow_backing(&mut self, eval: &EvalContext<'_>) -> Result<(), ExpansionFailure> {
        let capacity = self.heap.capacity();
        let affordable = usize::try_from(available(eval) / SLOT_BYTES).unwrap_or(usize::MAX);
        let growth = capacity
            .max(4)
            .min(WINDOW_EDGES - capacity)
            .min(affordable)
            .max(1);
        self.charge_backing(capacity + growth, eval)?;
        if self.heap.try_reserve_exact(growth).is_err() {
            self.charge_backing(capacity, eval)?;
            return Err(allocation::<EdgeKey>());
        }
        if self.heap.capacity() != capacity + growth {
            self.charge_backing(self.heap.capacity(), eval)?;
        }
        Ok(())
    }

    fn charge_backing(
        &mut self,
        capacity: usize,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let bytes = length_amount(capacity).saturating_mul(SLOT_BYTES);
        match &mut self.backing {
            Some(lease) => lease.resize(bytes).map_err(ExpansionFailure::from_stop),
            None => {
                self.backing = Some(
                    eval.builder()
                        .reserve(bytes)
                        .map_err(ExpansionFailure::from_stop)?,
                );
                Ok(())
            }
        }
    }

    pub(super) fn drain(&mut self) -> (OrderedEdges, bool) {
        let edges = std::mem::take(&mut self.heap).into_sorted_vec().into_iter();
        let more = std::mem::take(&mut self.more);
        (
            OrderedEdges {
                edges,
                _backing: self.backing.take(),
            },
            more,
        )
    }

    pub(super) fn advance(&mut self, after: EdgeKey) {
        self.after = Some(after);
    }
}

#[cfg(test)]
mod tests {
    use crate::simulation::runtime_contract::{
        ActionKernel, ExpansionEvent, ExpansionScratch, SuccessorSink,
    };
    use crate::simulation::sampled::world::{initial, Model, Operation, World};
    use crate::simulation::{NativeParentOrdinal, NativeRank};
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::super::BorrowedRelation;
    use super::*;

    fn insert_bytes(
        window: &mut EdgeWindow,
        transition: Arc<[u8]>,
        post: Vec<u8>,
        ordinal: u128,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let bytes = length_amount(transition.len().saturating_add(post.capacity()));
        let order = (transition.as_ref(), post.as_slice(), ordinal);
        if let Some(lease) = window.admit(|edge| order.cmp(&edge.order()), bytes, eval)? {
            window.push(
                EdgeKey {
                    transition,
                    post,
                    ordinal,
                    _lease: lease,
                },
                eval,
            )?;
        }
        Ok(())
    }

    #[test]
    #[trace("FR-101-AC-1", "FR-1097-AC-9")]
    fn successor_order_compares_producer_projections_across_chunks() {
        const COMMON_BYTES: usize = 4_096;
        const FANOUT: usize = WINDOW_EDGES + 3;
        let world = World::new(&Model {
            package: "test/segmented-successor-order",
            object: "Node",
            population: "nodes",
            key: "node",
            integers: vec![("Rank", 0, i64::try_from(FANOUT - 1).unwrap())],
            fields: vec![
                ("padding", "ix://filament/native/String".to_owned()),
                (
                    "rank",
                    "ix://test/segmented-successor-order/Rank".to_owned(),
                ),
            ],
            operations: vec![Operation {
                name: "write",
                parameters: Vec::new(),
                modifies: vec!["rank"],
            }],
            body: "invariant Live using v on M::Node at current { true }".to_owned(),
            initial: json!({
                "padding": {"kind": "string", "text": "x".repeat(COMMON_BYTES)},
                "rank": {"integer": "0"},
            }),
        });

        struct Capture<'a, 's, 'm> {
            relation: &'a BorrowedRelation<'s, 'm>,
            transition: Option<Arc<[u8]>>,
            previous: Option<CanonicalKeyProjection>,
            ranks: Vec<u128>,
        }

        impl SuccessorSink for Capture<'_, '_, '_> {
            type Error = ExpansionFailure;

            fn observe(
                &mut self,
                event: ExpansionEvent<'_>,
                eval: &mut EvalContext<'_>,
            ) -> Result<(), Self::Error> {
                let (ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step)) = event
                else {
                    panic!("all write choices succeed: {event:?}");
                };
                let transition = step.encode_transition(eval).unwrap();
                let expected = self
                    .transition
                    .get_or_insert_with(|| Arc::clone(&transition));
                assert_eq!(*expected, transition);
                let key = self
                    .relation
                    .project_canonical_key(step.post_state(), eval)
                    .unwrap();
                let mut chunks = 0;
                key.visit_chunks(&mut |_| {
                    chunks += 1;
                    Ok(())
                })
                .unwrap();
                assert!(chunks > 1);
                if let Some(previous) = &self.previous {
                    let shared = previous
                        .bytes()
                        .zip(key.bytes())
                        .take_while(|(left, right)| left == right)
                        .count();
                    assert!(shared >= COMMON_BYTES);
                }
                self.previous = Some(key);
                let NativeRank::Present(rank) = step.choice() else {
                    panic!("write exposes the original frame choice");
                };
                assert_eq!(step.occurrence().ordinal().0, rank);
                self.ranks.push(rank);
                Ok(())
            }
        }

        let system = world.system();
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let relation = system
                .interpreted_borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let row = relation.root().row_view().unwrap();
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            let mut sink = Capture {
                relation: &relation,
                transition: None,
                previous: None,
                ranks: Vec::new(),
            };
            let summary = relation
                .expand(
                    row,
                    &context,
                    eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut sink,
                )
                .unwrap();
            assert_eq!(summary.candidates, FANOUT as u64);
            let mut expected: Vec<_> = (0..FANOUT as u128).collect();
            expected.sort_by_key(|rank| rank.to_string());
            assert_eq!(sink.ranks, expected);
        });
    }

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
                    insert_bytes(&mut window, transition.clone(), vec![b'0'], ordinal, eval)
                        .unwrap();
                }
                let (mut edges, more) = window.drain();
                assert_eq!(more, expected_more);
                let last = edges.pop_last().unwrap();
                seen.extend(edges.into_iter().map(|edge| edge.ordinal));
                seen.push(last.ordinal);
                window.advance(last);
            }
        });
        assert_eq!(seen, (0..count).collect::<Vec<_>>());
    }

    #[test]
    #[trace("FR-101-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
    fn ordered_window_shortens_under_variable_key_pressure_and_charges_drained_capacity() {
        use filament_exact::{StorageBudget, StorageClass};

        use crate::simulation::expansion::ExpansionLimit;
        use crate::simulation::test_route;

        let bounds = test_route::bounds();
        let storage = StorageBudget::new(StorageClass::Builder, 4 * SLOT_BYTES + 768);
        let eval = EvalContext::route_root_with_owner(&bounds, storage.clone());
        let label: Arc<[u8]> = Arc::from([b't']);
        let sizes = [1, 256, 73, 220, 201, 130, 64, 88, 42, 257, 8, 253];
        let input = [5, 9, 10, 7, 1, 6, 0, 8, 11, 3, 2, 4];
        let mut seen = Vec::new();
        let mut window = EdgeWindow::default();
        loop {
            let previous = seen.len();
            for (index, ordinal) in input.into_iter().enumerate() {
                insert_bytes(
                    &mut window,
                    label.clone(),
                    vec![ordinal as u8; sizes[ordinal]],
                    ordinal as u128,
                    &eval,
                )
                .unwrap();
                let held = window
                    .heap
                    .iter()
                    .map(|key| key._lease.bytes())
                    .sum::<u64>();
                let cursor = window.after.as_ref().map_or(0, |key| key._lease.bytes());
                assert_eq!(
                    storage.live(),
                    held + cursor + SLOT_BYTES * window.heap.capacity() as u64
                );
                if previous == 0 && index == 0 {
                    assert!(window.heap.capacity() > window.heap.len());
                }
            }
            let backing = SLOT_BYTES * window.heap.capacity() as u64;
            let live = storage.live();
            let (mut edges, more) = window.drain();
            assert_eq!(storage.live(), live);
            let last = edges.pop_last().unwrap();
            for edge in edges.by_ref() {
                seen.push(edge.ordinal);
            }
            seen.push(last.ordinal);
            assert_eq!(seen, (0..seen.len() as u128).collect::<Vec<_>>());
            if previous == 0 {
                assert!(more);
                assert!(seen.len() < sizes.len());
            }
            let live = storage.live();
            drop(edges);
            assert_eq!(storage.live(), live - backing);
            if !more {
                break;
            }
            window.advance(last);
        }
        assert_eq!(seen.len(), sizes.len());
        drop(window);
        assert_eq!(storage.live(), 0);

        let tiny = StorageBudget::new(StorageClass::Builder, SLOT_BYTES + 1);
        let eval = EvalContext::route_root_with_owner(&bounds, tiny.clone());
        let error =
            insert_bytes(&mut EdgeWindow::default(), label, vec![b'p'], 0, &eval).unwrap_err();
        assert_eq!(
            error.limit(),
            Some(ExpansionLimit::Storage(StorageClass::Builder))
        );
        assert_eq!(tiny.live(), 0);
    }
}
