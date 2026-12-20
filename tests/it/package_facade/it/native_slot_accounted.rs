// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded slot resolution preserves the structural identity of a caller-owned graph.

use std::sync::Arc;

use filament_contract_model::{CheckedNodeId, CheckedNodePathSegment, CheckedOperandEntry};
use fsl_package::wire_id::WireGraph;
use ix_trace_rs::trace;

fn id(path: Vec<CheckedNodePathSegment>) -> CheckedNodeId {
    CheckedNodeId {
        package: Arc::from("slot-accounted"),
        path,
        ordinal: 0,
    }
}

#[trace("FSpec-FR-492-AC-19", "FR-620-AC-21")]
#[test]
fn bounded_projection_resolves_slots_from_the_caller_graph() {
    let root = id(vec![
        CheckedNodePathSegment::Name(Arc::from("root")),
        CheckedNodePathSegment::Operand(0),
    ]);
    let leaf = id(vec![CheckedNodePathSegment::Name(Arc::from("leaf"))]);
    let ids = [root.clone(), leaf];
    let rows = [vec![CheckedOperandEntry::Node(1)], Vec::new()];
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let storage = fsl_replay_base::test_support::fixture_storage();

    let graph = WireGraph::with_operand_rows(&ids, &rows, bounds, storage)
        .expect("caller-bounded graph resolves its own slot rows");
    assert_eq!(
        graph.key_in_row(0, &root, bounds, storage),
        Ok(graph.keys()[0].clone()),
        "the root's operand slot resolves to the graph's indexed key"
    );
    assert_eq!(graph.keys().len(), 2);
}
