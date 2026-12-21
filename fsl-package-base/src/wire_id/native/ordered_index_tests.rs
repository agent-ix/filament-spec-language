// SPDX-License-Identifier: AGPL-3.0-or-later
//! The native inverse index preserves canonical order and original authority.

use super::*;
use crate::wire_id::test_limits::{limits, limits_cancelled};
use filament_contract_model::CheckedNativeTraversalBudget;
use ix_trace_rs::trace;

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
    let (bounds, storage) = limits();
    let graph = WireGraph::with_operand_rows(&ids, &rows, &bounds, &storage)
        .expect("the original canonical graph resolves these independent identities");
    (ids, graph)
}

type InverseIndexRows = (GraphIndex, Vec<(NodeKey, u64)>);

fn insert_with<B: CheckedTraversalBudget>(
    keys: &[NodeKey],
    budget: &mut B,
) -> Result<InverseIndexRows, NativeWireGraphError<B::Error>> {
    let mut index = HashMap::new();
    let mut ordered = Vec::new();
    let mut owner = Native::new(budget)?;
    owner.poll()?;
    for (position, key) in keys.iter().enumerate().rev() {
        owner.add_index(&mut index, &mut ordered, key, position as u64)?;
    }
    // An equal key read through the original graph must overwrite its value,
    // retaining one inverse entry rather than treating shared handles as identity.
    let equal = keys[1].clone();
    owner.add_index(&mut index, &mut ordered, &equal, 99)?;
    Ok((index, ordered))
}

#[test]
#[trace("FR-940-AC-67")]
fn native_ordered_inverse_index_keeps_canonical_order_graph_order_and_last_equal_write() {
    let (ids, graph) = original_graph();
    let (bounds, storage) = limits();
    let (index, ordered) = insert_with(
        graph.keys(),
        &mut CheckedNativeTraversalBudget::new(&bounds, &storage),
    )
    .unwrap();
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
    let native = WireGraph::try_with_operand_rows_native(
        ids.iter(),
        &vec![Vec::new(); ids.len()],
        &mut CheckedNativeTraversalBudget::new(&bounds, &storage),
    )
    .unwrap();
    assert_eq!(
        native.keys(),
        graph.keys(),
        "inverse ordering must retain original document key order"
    );
    for (at, id) in ids.iter().enumerate() {
        let (bounds, storage) = limits();
        assert_eq!(native.key(id, &bounds, &storage).unwrap(), graph.keys()[at]);
        assert_eq!(native.index_of(&graph.keys()[at]), Some(at as u64));
    }
}

#[test]
#[trace("FR-940-AC-67")]
fn native_ordered_inverse_index_retains_the_original_deadline_before_a_comparison() {
    let (_, graph) = original_graph();
    let seed = &graph.keys()[0];
    let target = &graph.keys()[1];
    let (bounds, storage) = limits();
    let mut index = HashMap::new();
    let mut ordered = Vec::new();
    Native::new(&mut CheckedNativeTraversalBudget::new(&bounds, &storage))
        .unwrap()
        .add_index(&mut index, &mut ordered, seed, 0)
        .unwrap();
    let (cancelled, cancelled_storage) = limits_cancelled(CancelCause::Deadline);
    let result = Native::new(&mut CheckedNativeTraversalBudget::new(
        &cancelled,
        &cancelled_storage,
    ))
    .unwrap()
    .add_index(&mut index, &mut ordered, target, 1);
    assert!(matches!(
        result,
        Err(NativeWireGraphError::Funding(Stop::Cancelled {
            cause: CancelCause::Deadline
        }))
    ));
    assert!(index.is_empty());
    assert_eq!(ordered, [(seed.clone(), 0)]);
}

#[test]
#[trace("FR-940-AC-67")]
fn native_ordered_inverse_index_refuses_an_entry_a_short_owner_cannot_hold() {
    let (_, graph) = original_graph();
    let (bounds, _) = limits();
    let empty = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
    let mut index = HashMap::new();
    let mut ordered = Vec::new();
    let result = Native::new(&mut CheckedNativeTraversalBudget::new(&bounds, &empty))
        .unwrap()
        .add_index(&mut index, &mut ordered, &graph.keys()[0], 0);
    assert!(matches!(
        result,
        Err(NativeWireGraphError::Funding(Stop::Physical(_)))
    ));
    assert!(ordered.is_empty());
    assert_eq!(empty.live(), 0);
}
