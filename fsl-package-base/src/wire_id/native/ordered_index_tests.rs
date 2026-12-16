// SPDX-License-Identifier: AGPL-3.0-or-later
//! The native inverse index preserves canonical order and original authority.

use super::*;
use filament_contract_model::{CheckedNativeTraversalBudget, CheckedTraversalBudgetError};
use ix_trace_rs::trace;
use std::sync::{
    atomic::{AtomicU32, Ordering},
    OnceLock,
};

fn original_graph() -> (Vec<CheckedNodeId>, WireGraph) {
    let prefix = "OriginalSharedIdentityPrefix".repeat(8);
    let ids: Vec<_> = ["zeta", "beta", "mu", "alpha"]
        .into_iter()
        .map(|name| CheckedNodeId {
            package: "native-input".into(),
            path: vec![
                CheckedNodePathSegment::Name("claim".into()),
                CheckedNodePathSegment::Name(format!("{prefix}{name}").into()),
            ],
            ordinal: 0,
        })
        .collect();
    let rows = vec![Vec::new(); ids.len()];
    let graph = WireGraph::with_operand_rows(&ids, &rows)
        .expect("the original canonical graph resolves these independent identities");
    (ids, graph)
}

type InverseIndexRows = (HashMap<NodeKey, u64>, Vec<(NodeKey, u64)>);

fn insert_originals(
    keys: &[NodeKey],
    budget: &mut NativeJoinBudget,
    cancel: &Cancel,
) -> Result<InverseIndexRows, NativeWireGraphError<CheckedTraversalBudgetError>> {
    insert_with(keys, &mut CheckedNativeTraversalBudget::new(budget, cancel))
}

fn insert_with<B: CheckedTraversalBudget>(
    keys: &[NodeKey],
    budget: &mut B,
) -> Result<InverseIndexRows, NativeWireGraphError<B::Error>> {
    let mut index = HashMap::new();
    let mut ordered = Vec::new();
    let mut owner = Native { budget };
    owner.work_units(7)?;
    for (position, key) in keys.iter().enumerate().rev() {
        owner.add_index(&mut index, &mut ordered, key, position as u64)?;
    }
    // An equal key read through the original graph must overwrite its value,
    // retaining one inverse entry rather than treating shared handles as identity.
    let equal = keys[1].clone();
    owner.add_index(&mut index, &mut ordered, &equal, 99)?;
    Ok((index, ordered))
}

struct Recording<'a, B> {
    original: &'a mut B,
    schedule: &'a mut Vec<CheckedTraversalCharge>,
}
impl<B: CheckedTraversalBudget> CheckedTraversalBudget for Recording<'_, B> {
    type Error = B::Error;
    fn charge(&mut self, event: CheckedTraversalCharge) -> Result<(), Self::Error> {
        self.original.charge(event)?;
        self.schedule.push(event);
        Ok(())
    }
}

fn first_crossing(
    schedule: &[CheckedTraversalCharge],
    kind: NativeJoinChargeKind,
    bound: u64,
) -> (
    NativeJoinDeniedCharge,
    filament_contract_model::NativeJoinCharge,
    NativeJoinLocus,
) {
    let mut prefix = filament_contract_model::NativeJoinCharge::default();
    for event in schedule {
        let (event_kind, amount, locus) = match *event {
            CheckedTraversalCharge::Work { units, locus } => {
                (NativeJoinChargeKind::Work, units, locus)
            }
            CheckedTraversalCharge::Storage { footprint, locus } => (
                NativeJoinChargeKind::Storage,
                footprint.logical_units,
                locus,
            ),
            CheckedTraversalCharge::AllocationReservation { .. } => continue,
        };
        let paid = match event_kind {
            NativeJoinChargeKind::Work => prefix.work,
            NativeJoinChargeKind::Storage => prefix.storage,
        };
        if event_kind == kind && u128::from(paid) + amount > u128::from(bound) {
            return (NativeJoinDeniedCharge { kind, amount }, prefix, locus);
        }
        let total = u64::try_from(u128::from(paid) + amount).unwrap();
        match event_kind {
            NativeJoinChargeKind::Work => prefix.work = total,
            NativeJoinChargeKind::Storage => prefix.storage = total,
        }
    }
    panic!("the one-below bound must cross the recorded original schedule");
}

#[test]
#[trace("FR-940-AC-67")]
fn native_ordered_inverse_index_keeps_canonical_order_graph_order_and_last_equal_write() {
    let (ids, graph) = original_graph();
    let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let (index, ordered) = insert_originals(graph.keys(), &mut budget, &Cancel::new()).unwrap();
    let mut expected: Vec<_> = graph
        .keys()
        .iter()
        .cloned()
        .enumerate()
        .map(|(at, key)| (key, if at == 1 { 99 } else { at as u64 }))
        .collect();
    expected.sort_by(|left, right| left.0.cmp(&right.0));
    assert_eq!(ordered, expected);
    assert!(
        index.is_empty(),
        "native preparation owns the ordered inverse, without a duplicate hash index"
    );
    assert_eq!(ordered.len(), graph.keys().len());
    assert_eq!(
        ordered
            .iter()
            .find(|(key, _)| key == &graph.keys()[1])
            .map(|(_, value)| *value),
        Some(99)
    );
    let cancel = Cancel::new();
    let mut graph_budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let native = WireGraph::try_with_operand_rows_native(
        ids.iter(),
        &vec![Vec::new(); ids.len()],
        &mut CheckedNativeTraversalBudget::new(&mut graph_budget, &cancel),
    )
    .unwrap();
    assert_eq!(
        native.keys(),
        graph.keys(),
        "inverse ordering must retain original document key order"
    );
    for (at, id) in ids.iter().enumerate() {
        assert_eq!(native.key(id).unwrap(), graph.keys()[at]);
        assert_eq!(native.index_of(&graph.keys()[at]), Some(at as u64));
    }
}

#[test]
#[trace("FR-940-AC-67")]
fn native_ordered_inverse_index_retains_exact_original_boundary_and_first_unpaid_prefix() {
    let (_, graph) = original_graph();
    let mut baseline = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let cancel = Cancel::new();
    let mut schedule = Vec::new();
    let expected = insert_with(
        graph.keys(),
        &mut Recording {
            original: &mut CheckedNativeTraversalBudget::new(&mut baseline, &cancel),
            schedule: &mut schedule,
        },
    )
    .unwrap();
    let paid = baseline.consumed();
    assert!(paid.work > 7 && paid.storage > 0);
    for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
        for below in [false, true] {
            let bound = match kind {
                NativeJoinChargeKind::Work => paid.work,
                NativeJoinChargeKind::Storage => paid.storage,
            } - u64::from(below);
            let mut original = match kind {
                NativeJoinChargeKind::Work => NativeJoinBudget::new(bound, u64::MAX),
                NativeJoinChargeKind::Storage => NativeJoinBudget::new(u64::MAX, bound),
            };
            let result = insert_originals(graph.keys(), &mut original, &Cancel::new());
            if below {
                let Err(NativeWireGraphError::Funding(CheckedTraversalBudgetError::Exhausted {
                    denied,
                    bound: actual,
                    paid: prefix,
                    locus: actual_locus,
                })) = result
                else {
                    panic!("the actual original inverse-index event must refuse before its unpaid work");
                };
                let (expected_denied, expected_prefix, expected_locus) =
                    first_crossing(&schedule, kind, bound);
                assert_eq!(actual, bound);
                assert_eq!(denied, expected_denied);
                assert_eq!(prefix, expected_prefix);
                assert_eq!(actual_locus, expected_locus);
                assert_eq!(prefix, original.consumed());
                let amount = match kind {
                    NativeJoinChargeKind::Work => prefix.work,
                    NativeJoinChargeKind::Storage => prefix.storage,
                };
                assert!(u128::from(amount) + denied.amount > u128::from(bound));
            } else {
                assert_eq!(result.unwrap(), expected);
                assert_eq!(original.consumed(), paid);
            }
        }
    }
}

#[test]
#[trace("FR-940-AC-67")]
fn native_ordered_inverse_index_observes_deadline_during_original_comparison() {
    let (_, graph) = original_graph();
    let seed = &graph.keys()[0];
    let target = &graph.keys()[1];
    let mut baseline = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let live = Cancel::new();
    let mut index = HashMap::new();
    let mut ordered = Vec::new();
    Native {
        budget: &mut CheckedNativeTraversalBudget::new(&mut baseline, &live),
    }
    .add_index(&mut index, &mut ordered, seed, 0)
    .unwrap();
    let before = baseline.consumed();
    let counting = live.count_charges();
    Native {
        budget: &mut CheckedNativeTraversalBudget::new(&mut baseline, &live),
    }
    .add_index(&mut index, &mut ordered, target, 1)
    .unwrap();
    let stop_at = live.charges() / 2;
    assert!(
        stop_at > 1,
        "the original comparison contains observing traversal events"
    );
    drop(counting);
    let slot = Arc::new(OnceLock::<Cancel>::new());
    let weak = Arc::downgrade(&slot);
    let observed = Arc::new(AtomicU32::new(0));
    let seen = Arc::clone(&observed);
    let cancel = Cancel::observing(move || {
        if seen.fetch_add(1, Ordering::Relaxed) + 1 == stop_at {
            weak.upgrade()
                .unwrap()
                .get()
                .unwrap()
                .cancel(CancelCause::Deadline);
        }
    });
    slot.set(cancel.clone()).unwrap();
    let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let mut index = HashMap::new();
    let mut ordered = Vec::new();
    Native {
        budget: &mut CheckedNativeTraversalBudget::new(&mut original, &live),
    }
    .add_index(&mut index, &mut ordered, seed, 0)
    .unwrap();
    assert_eq!(original.consumed(), before);
    let result = Native {
        budget: &mut CheckedNativeTraversalBudget::new(&mut original, &cancel),
    }
    .add_index(&mut index, &mut ordered, target, 1);
    let Err(NativeWireGraphError::Funding(CheckedTraversalBudgetError::Cancelled {
        cause: CancelCause::Deadline,
        paid,
        ..
    })) = result
    else {
        panic!("the actual key comparison retains original Deadline cancellation");
    };
    assert_eq!(paid, original.consumed());
    assert_eq!(observed.load(Ordering::Relaxed), stop_at);
    assert!(paid.work > before.work && paid.work < baseline.consumed().work);
    assert!(index.is_empty());
    assert_eq!(ordered, [(seed.clone(), 0)]);
}
