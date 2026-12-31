// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use filament_exact::{RankedNode, RankedSegment};
use ix_trace_rs::trace;

#[trace("NFR-160-AC-2")]
#[test]
fn dense_operand_ranges_preserve_empty_rows_and_adjacent_holders() {
    let table = OperandRows::try_from_rows(&[
        Vec::new(),
        vec![CheckedOperandEntry::Node(0), CheckedOperandEntry::Node(2)],
        Vec::new(),
        vec![CheckedOperandEntry::Node(1)],
    ])
    .expect("operand ranges fit");
    assert_eq!(table.get(0), Some([].as_slice()));
    assert_eq!(
        table.get(1),
        Some([CheckedOperandEntry::Node(0), CheckedOperandEntry::Node(2)].as_slice())
    );
    assert_eq!(table.get(2), Some([].as_slice()));
    assert_eq!(table.get(3), Some([CheckedOperandEntry::Node(1)].as_slice()));
    assert_eq!(table.get(4), None);
}

fn limits_cell() -> &'static (filament_exact::Bounds, filament_exact::StorageBudget) {
    static LIMITS: std::sync::OnceLock<(filament_exact::Bounds, filament_exact::StorageBudget)> =
        std::sync::OnceLock::new();
    LIMITS.get_or_init(test_limits::limits)
}

fn b() -> &'static filament_exact::Bounds {
    &limits_cell().0
}

fn s() -> &'static filament_exact::StorageBudget {
    &limits_cell().1
}

fn traversal() -> filament_contract_model::CheckedNativeTraversalBudget<'static> {
    filament_contract_model::CheckedNativeTraversalBudget::new(b(), s())
}

fn read_bytes(bytes: &[u8]) -> Result<WireGraph, WireGraphError> {
    WireGraph::read_package_bytes_accounted(
        bytes,
        &traversal(),
        IdentityLimits::default(),
        &Cancel::new(),
    )
}

fn plain_structural_value(
    graph: &WireGraph,
    value: &serde_json::Value,
) -> Result<serde_json::Value, WireGraphError> {
    graph.structural_value_accounted(value, &traversal(), IdentityLimits::default(), b().cancel())
}

fn plain_document_value(
    graph: &WireGraph,
    value: &serde_json::Value,
) -> Result<serde_json::Value, WireGraphError> {
    graph.document_value_accounted(value, &traversal(), IdentityLimits::default(), b().cancel())
}

fn plain_component_key(
    graph: &WireGraph,
    package: Option<&str>,
    key: &serde_json::Value,
    assumptions: &[usize],
) -> Result<serde_json::Value, ComponentKeyRefusal> {
    component_key_structural(
        graph,
        package,
        key,
        assumptions,
        &traversal(),
        IdentityLimits::default(),
        &Cancel::new(),
    )
}

fn component_key_held_plain(
    graph: &WireGraph,
    key: &serde_json::Value,
    assumptions: &[usize],
) -> Result<serde_json::Value, WireGraphError> {
    component_key_held(
        graph,
        key,
        assumptions,
        &traversal(),
        IdentityLimits::default(),
        &Cancel::new(),
    )
}

trait PlainRow {
    fn plain_document_value_in_row(
        &self,
        row: usize,
        value: &serde_json::Value,
    ) -> Result<serde_json::Value, WireGraphError>;
    fn plain_structural_value_in_row(
        &self,
        row: usize,
        value: &serde_json::Value,
    ) -> Result<serde_json::Value, WireGraphError>;
}

impl PlainRow for WireGraph {
    fn plain_document_value_in_row(
        &self,
        row: usize,
        value: &serde_json::Value,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.document_value_in_row(
            row,
            value,
            &traversal(),
            IdentityLimits::default(),
            &Cancel::new(),
        )
    }
    fn plain_structural_value_in_row(
        &self,
        row: usize,
        value: &serde_json::Value,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.structural_value_in_row(
            row,
            value,
            &traversal(),
            IdentityLimits::default(),
            &Cancel::new(),
        )
    }
}

fn node_key(
    package: &str,
    path: Vec<PathSegment>,
    ordinal: u64,
) -> Result<NodeKey, filament_exact::Stop> {
    NodeKey::construct(package.to_owned(), path, ordinal, b(), s())
}

/// FR-322-AC-280: only a complete nested node identity is structural; a
/// path segment with incidental identity-like fields remains ordinary
/// data.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
#[test]
fn nested_structural_identity_requires_all_node_id_fields() {
    let nested = serde_json::json!({
        "package": "p",
        "path": [{"package": "q", "path": ["expression", "literal"], "ordinal": 0}],
        "ordinal": 0,
    });
    assert!(is_nested_structural(&nested));

    let partial = serde_json::json!({
        "package": "p",
        "path": [{"package": "q", "path": ["expression", "literal"]}],
        "ordinal": 0,
    });
    assert!(!is_nested_structural(&partial));
}

#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
#[test]
fn operand_slots_use_the_holding_rows_and_ambiguous_ids_are_refused() {
    let keys = chain(2);
    let mut ids = wire_ids(&keys);
    ids[1].path.pop();
    ids[1].path.push(CheckedNodePathSegment::Operand(0));
    ids[2].path.pop();
    ids[2].path.push(CheckedNodePathSegment::Operand(0));
    assert_eq!(ids[1], ids[2]);
    let row = |index| vec![CheckedOperandEntry::Node(index)];
    let rows = vec![vec![], row(0), row(1)];
    let graph = WireGraph::with_operand_rows(&ids, &rows, b(), s()).unwrap();
    assert_eq!(graph.keys(), keys);
    assert_eq!(graph.key_in_row(1, &ids[1], b(), s()).unwrap(), keys[1]);
    assert_eq!(graph.key_in_row(2, &ids[2], b(), s()).unwrap(), keys[2]);
    assert!(matches!(
        graph.key(&ids[1], b(), s()),
        Err(WireIdError::OperandSlot { slot: 0 })
    ));
    assert!(matches!(
        WireGraph::with_operand_rows(&ids, &[vec![], vec![], row(1)], b(), s()),
        Err(WireIdError::OperandSlot { slot: 0 })
    ));
    assert!(matches!(
        WireGraph::with_operand_rows(&ids, &[vec![], row(2), row(1)], b(), s()),
        Err(WireIdError::Cycle { .. })
    ));
    assert_eq!(
        WireGraph::with_operand_rows(&ids, &[vec![], row(3), row(1)], b(), s()).unwrap_err(),
        WireIdError::IndexOutOfRange { index: 3, len: 3 }
    );
    assert_eq!(
        WireGraph::with_operand_rows(&ids, &[], b(), s()).unwrap_err(),
        WireIdError::OperandRowCount { nodes: 3, rows: 0 }
    );
}

fn index_holder_graph(row: Vec<CheckedOperandEntry>) -> WireGraph {
    let ids = ["left", "right"].map(|name| CheckedNodeId {
        package: "p".into(),
        path: vec![CheckedNodePathSegment::Name(name.into())],
        ordinal: 0,
    });
    WireGraph::with_operand_rows(&ids, &[row, vec![]], b(), s())
        .expect("two independent graph nodes")
}

#[trace("IR-FR-038-AC-671")]
#[test]
fn node_index_views_follow_the_holder_table_and_preserve_wire_errors() {
    use CheckedNodePathSegment::{Dependency, Index, Name, Node, Operand};

    let graph = index_holder_graph(vec![
        CheckedOperandEntry::Node(1),
        CheckedOperandEntry::Dependency(CheckedDependencyOperand {
            package: "lib".into(),
            node: 7,
        }),
        CheckedOperandEntry::Node(2),
        CheckedOperandEntry::Node(u64::MAX),
    ]);
    let nested = Arc::new(CheckedNodeId {
        package: "p".into(),
        path: vec![Name("nested".into())],
        ordinal: 3,
    });
    let foreign = Dependency {
        package: "lib".into(),
        node: 7,
    };
    let cases = [
        (
            "name",
            vec![Name("reference".into())],
            Ok(vec![Name("reference".into())]),
        ),
        (
            "structural",
            vec![Node(Arc::clone(&nested))],
            Ok(vec![Node(nested)]),
        ),
        ("index", vec![Index(1)], Ok(vec![Index(1)])),
        ("local slot", vec![Operand(0)], Ok(vec![Index(1)])),
        (
            "dependency slot",
            vec![Operand(1)],
            Ok(vec![foreign.clone()]),
        ),
        ("dependency", vec![foreign.clone()], Ok(vec![foreign])),
        (
            "index at bound",
            vec![Index(2)],
            Err(WireIdError::IndexOutOfRange { index: 2, len: 2 }),
        ),
        (
            "largest index",
            vec![Index(u64::MAX)],
            Err(WireIdError::IndexOutOfRange {
                index: u64::MAX,
                len: 2,
            }),
        ),
        (
            "row index at bound",
            vec![Operand(2)],
            Err(WireIdError::IndexOutOfRange { index: 2, len: 2 }),
        ),
        (
            "largest row index",
            vec![Operand(3)],
            Err(WireIdError::IndexOutOfRange {
                index: u64::MAX,
                len: 2,
            }),
        ),
        (
            "slot at bound",
            vec![Operand(4)],
            Err(WireIdError::OperandSlot { slot: 4 }),
        ),
        (
            "largest slot",
            vec![Operand(u64::MAX)],
            Err(WireIdError::OperandSlot { slot: u64::MAX }),
        ),
    ];
    for (name, path, expected) in cases {
        let id = CheckedNodeId {
            package: "owner".into(),
            path,
            ordinal: 11,
        };
        let expected = expected.map(|path| CheckedNodeId {
            package: "owner".into(),
            path,
            ordinal: 11,
        });
        assert_eq!(graph.resolved_in_row(0, &id), expected, "FSL: {name}");
        let row = &graph.rows[0];
        let provider = resolve_held_id(&id, HeldIn::NodeIndex { row, nodes: 2 })
            .map_err(|refusal| held_error(&id, refusal, 2, Some(row)));
        assert_eq!(provider, expected, "provider: {name}");
    }

    let empty = index_holder_graph(vec![]);
    let id = CheckedNodeId {
        package: "owner".into(),
        path: vec![Operand(0)],
        ordinal: 11,
    };
    assert_eq!(
        empty.resolved_in_row(0, &id),
        Err(WireIdError::OperandSlot { slot: 0 })
    );
    assert_eq!(
        graph.resolved_in_row(2, &id),
        Err(WireIdError::IndexOutOfRange { index: 2, len: 2 })
    );
}

#[trace("IR-FR-038-AC-671")]
#[test]
fn a_dependency_document_view_refuses_its_out_of_range_local_position() {
    let graph = index_holder_graph(vec![CheckedOperandEntry::Dependency(
        CheckedDependencyOperand {
            package: "lib".into(),
            node: 7,
        },
    )]);
    let mut id = CheckedNodeId {
        package: "lib".into(),
        path: vec![
            CheckedNodePathSegment::Name("reference".into()),
            CheckedNodePathSegment::Operand(0),
            CheckedNodePathSegment::Index(1),
        ],
        ordinal: 9,
    };
    let expected = serde_json::json!({
        "package": "lib",
        "path": ["reference", {"package": "lib", "node": 7}, {"node": 1}],
        "ordinal": 9,
    });
    assert_eq!(
        graph
            .plain_document_value_in_row(0, &serde_json::to_value(&id).unwrap())
            .unwrap(),
        expected
    );
    *id.path.last_mut().unwrap() = CheckedNodePathSegment::Index(2);
    let error = WireIdError::IndexOutOfRange { index: 2, len: 2 };
    assert_eq!(graph.resolved_in_row(0, &id), Err(error.clone()));
    assert_eq!(
        graph
            .plain_document_value_in_row(0, &serde_json::to_value(&id).unwrap())
            .map_err(|found| found.to_string()),
        Err(error.to_string())
    );
}

#[trace("IR-FR-038-AC-671")]
#[test]
fn several_holder_faults_are_reported_by_node_then_path_position() {
    let id = |path| CheckedNodeId {
        package: "p".into(),
        path,
        ordinal: 0,
    };
    let rows = vec![vec![], vec![]];
    let ids = [
        id(vec![CheckedNodePathSegment::Index(2)]),
        id(vec![CheckedNodePathSegment::Operand(0)]),
    ];
    assert_eq!(
        WireGraph::with_operand_rows(&ids, &rows, b(), s()).unwrap_err(),
        WireIdError::IndexOutOfRange { index: 2, len: 2 }
    );
    for (path, expected) in [
        (
            vec![
                CheckedNodePathSegment::Index(2),
                CheckedNodePathSegment::Operand(0),
            ],
            WireIdError::IndexOutOfRange { index: 2, len: 2 },
        ),
        (
            vec![
                CheckedNodePathSegment::Operand(0),
                CheckedNodePathSegment::Index(2),
            ],
            WireIdError::OperandSlot { slot: 0 },
        ),
    ] {
        let ids = [
            id(path),
            id(vec![CheckedNodePathSegment::Name("valid".into())]),
        ];
        assert_eq!(
            WireGraph::with_operand_rows(&ids, &rows, b(), s()).unwrap_err(),
            expected
        );
    }
}

/// An index segment of a node-held id is refused as not held there
/// (FSpec FR-322), with an in-range index too: `key_in_row` names the real
/// cause, not an out-of-range index.
#[test]
fn a_node_held_id_with_an_index_segment_is_not_held_here() {
    let keys = chain(2);
    let by_index = wire_ids(&keys);
    let mut ids = by_index.clone();
    ids[1].path.pop();
    ids[1].path.push(CheckedNodePathSegment::Operand(0));
    ids[2].path.pop();
    ids[2].path.push(CheckedNodePathSegment::Operand(0));
    let row = |index| vec![CheckedOperandEntry::Node(index)];
    let graph = WireGraph::with_operand_rows(&ids, &[vec![], row(0), row(1)], b(), s()).unwrap();
    let slot = by_index[1].path.len() - 1;
    assert_eq!(by_index[1].path[slot], CheckedNodePathSegment::Index(0));
    assert_eq!(
        graph.key_in_row(1, &by_index[1], b(), s()).unwrap_err(),
        WireIdError::NotHeldHere { slot }
    );
}

/// Current checked-package documents may already hold resolved node IDs
/// and omit operand rows; byte and value readers interpret that form alike.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
#[test]
fn package_bytes_without_operand_rows_read_as_a_resolved_graph() {
    let keys = chain(2);
    let ids = wire_ids(&keys);
    let envelope = serde_json::json!({
        "semantic_graph": {
            "nodes": ids.iter().map(|node_id| serde_json::json!({"node_id": node_id})).collect::<Vec<_>>()
        }
    });
    let bytes = serde_json::to_vec(&envelope).expect("the package value encodes");

    let from_bytes = read_bytes(&bytes).expect("the graph reads from bytes");
    let from_value =
        WireGraph::of_package_value(&envelope, b(), s()).expect("the graph reads from value");
    assert_eq!(from_bytes.keys(), keys);
    assert_eq!(from_bytes.keys(), from_value.keys());
}

fn text(value: &str) -> PathSegment {
    PathSegment::Text(value.to_owned())
}

fn integer() -> NodeKey {
    node_key("p", vec![text("scalar_type"), text("integer")], 0).unwrap()
}

fn chain(length: usize) -> Vec<NodeKey> {
    let mut keys = vec![integer()];
    for _ in 0..length {
        let previous = keys.last().unwrap().clone();
        keys.push(
            node_key(
                "p",
                vec![
                    text("expression"),
                    text("application"),
                    text("+"),
                    PathSegment::Node(previous),
                ],
                0,
            )
            .unwrap(),
        );
    }
    keys
}

#[implements("FR-226-AC-13")]
fn wire_ids(keys: &[NodeKey]) -> Vec<CheckedNodeId> {
    let graph = WireGraph {
        admission: None,
        keys: keys.to_vec(),
        ordered_index: Vec::new(),
        resolved: Vec::new(),
        slots: SlotIndex::default(),
        rows: Vec::new(),
        index: {
            let mut index = GraphIndex::new();
            for (at, key) in keys.iter().enumerate() {
                graph_index_insert_unmetered(&mut index, key, at as u64);
            }
            index
        },
    };
    keys.iter().map(|key| graph.wire_id(key).unwrap()).collect()
}

/// FR-322-AC-281: a left-nested chain of 100,000 applications writes one
/// index segment per operand, and rebuilds 100,001 distinct keys, each
/// holding its predecessor's key as its last path element.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-281")]
#[test]
fn a_100000_node_chain_round_trips_through_index_segments() {
    let keys = chain(100_000);
    let ids = wire_ids(&keys);
    assert_eq!(ids[1].path.last(), Some(&CheckedNodePathSegment::Index(0)));
    assert!(ids.iter().all(|id| index_segments(id).len() <= 1));
    let graph = WireGraph::new(&ids, b(), s()).unwrap();
    assert_eq!(graph.keys().len(), keys.len());
    // One deep comparison: two independently built chains compare in
    // time linear in their depth.
    assert_eq!(graph.keys().last(), keys.last());
    let distinct: std::collections::HashSet<_> = graph.keys().iter().collect();
    assert_eq!(distinct.len(), 100_001);
    for (at, key) in graph.keys().iter().enumerate().skip(1) {
        assert!(matches!(
            RankedNode::segments(key).last(),
            Some(RankedSegment::Child(child)) if child == &graph.keys()[at - 1]
        ));
    }
}

/// FR-322 "Order": an index segment may name a later node.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
#[test]
fn an_index_segment_naming_a_later_node_resolves() {
    let keys = chain(3);
    let mut ids = wire_ids(&keys);
    ids.reverse();
    for id in &mut ids {
        for segment in &mut id.path {
            if let CheckedNodePathSegment::Index(index) = segment {
                *index = 3 - *index;
            }
        }
    }
    let graph = WireGraph::new(&ids, b(), s()).unwrap();
    let mut expected = keys.clone();
    expected.reverse();
    assert_eq!(graph.keys(), expected.as_slice());
}

/// FR-322-AC-279 and AC-280: an index past the graph, a self-naming node
/// and two nodes naming each other are refused.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-279")]
#[test]
fn out_of_range_and_cyclic_index_segments_are_refused() {
    let node = |index: u64| CheckedNodeId {
        package: "p".into(),
        path: vec![
            CheckedNodePathSegment::Name("expression".into()),
            CheckedNodePathSegment::Index(index),
        ],
        ordinal: 0,
    };
    assert_eq!(
        WireGraph::new([&node(4)], b(), s()).unwrap_err(),
        WireIdError::IndexOutOfRange { index: 4, len: 1 }
    );
    assert_eq!(
        WireGraph::new([&node(0)], b(), s()).unwrap_err(),
        WireIdError::Cycle { node: 0 }
    );
    assert!(matches!(
        WireGraph::new([&node(1), &node(0)], b(), s()).unwrap_err(),
        WireIdError::Cycle { .. }
    ));
}

/// The structural form shares an operand named twice.
#[test]
fn structural_id_round_trips_and_shares_operands() {
    let integer = integer();
    let pair = node_key(
        "p",
        vec![
            text("composite_type"),
            text("map"),
            PathSegment::Node(integer.clone()),
            PathSegment::Node(integer),
        ],
        0,
    )
    .unwrap();
    let id = structural_id(&pair);
    let (CheckedNodePathSegment::Node(left), CheckedNodePathSegment::Node(right)) =
        (&id.path[2], &id.path[3])
    else {
        panic!("two operands");
    };
    assert!(Arc::ptr_eq(left, right));
    assert_eq!(structural_key(&id, b(), s()).unwrap(), pair);
}

/// FR-322 "Dependency references": a declared id holds only strings.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-278")]
#[test]
fn a_declared_id_refuses_an_operand() {
    let keys = chain(1);
    assert!(declared_id(&keys[0]).is_ok());
    assert!(matches!(
        declared_id(&keys[1]),
        Err(WireIdError::NotDeclared { .. })
    ));
}

/// The inverse memo preserves the emitter's original operand storage,
/// so formatting an inspection view beside its source graph never has
/// to compare separately allocated copies of their entire chains.
/// Provenance: QSL-1358, QSL-381; component sharing regression.
#[test]
fn emitted_identity_inspection_reuses_original_operand_keys() {
    let keys = chain(2_000);
    let ids = StructuralIds::default();
    let id = ids.id(keys.last().unwrap());
    let rebuilt = ids.key_reader().key(&id, b(), s()).unwrap();
    assert_eq!(rebuilt, *keys.last().unwrap());
    let Some(RankedSegment::Child(operand)) = RankedNode::segments(&rebuilt).last() else {
        panic!("the chain ends in its operand");
    };
    assert!(
        std::ptr::eq(operand.package(), keys[keys.len() - 2].package()),
        "the inverse memo retains the original operand's shared storage"
    );
}
#[ix_trace_rs::trace("TC-1081", "FR-251-AC-49")]
#[test]
fn bounded_structural_materialization_preserves_original_ids_and_shared_operands() {
    let keys = chain(2);
    let key = node_key(
        "example/charged-node",
        vec![
            PathSegment::Node(keys[1].clone()),
            PathSegment::Node(keys[1].clone()),
        ],
        7,
    )
    .unwrap();
    let actual = try_structural_id_bounded(&key, b(), s()).unwrap();
    assert_eq!(actual, structural_id(&key));
    let (CheckedNodePathSegment::Node(left), CheckedNodePathSegment::Node(right)) =
        (&actual.path[0], &actual.path[1])
    else {
        panic!("original operand paths");
    };
    assert!(Arc::ptr_eq(left, right));
    // A handle cancelled before the call is the caller's stop, unchanged.
    let (cancelled, storage) = test_limits::limits_cancelled(filament_exact::CancelCause::Deadline);
    assert!(matches!(
        try_structural_id_bounded(&key, &cancelled, &storage),
        Err(BoundedStructuralIdError::Stopped(Stop::Cancelled {
            cause: CancelCause::Deadline
        }))
    ));
}

fn dependency_id() -> CheckedNodeId {
    CheckedNodeId {
        package: "pkg".into(),
        path: vec![
            CheckedNodePathSegment::Name("clause".into()),
            CheckedNodePathSegment::Dependency {
                package: "test/producer".into(),
                node: 7,
            },
        ],
        ordinal: 0,
    }
}

/// FR-322 "Operand index segments": a canonical document's index segment
/// is a local entry, and one carrying a package is a dependency entry.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
#[test]
fn canonical_entries_separate_local_and_dependency_segments() {
    let document = serde_json::json!({
        "a": {"package": "pkg", "ordinal": 0, "path": [{"node": 3}]},
        "b": {"package": "pkg", "ordinal": 0, "path": [
            {"node": 5, "package": "test/producer"}
        ]},
    });
    let bytes = serde_json::to_vec(&document).unwrap();
    assert_eq!(
        canonical_operand_entries(&bytes, 1 << 20).unwrap(),
        vec![
            CheckedOperandEntry::Node(3),
            CheckedOperandEntry::Dependency(CheckedDependencyOperand {
                package: "test/producer".into(),
                node: 5,
            }),
        ]
    );
}

/// A key reader holds no dependency graph, so it refuses a position.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
#[test]
fn a_dependency_position_has_no_key() {
    assert_eq!(
        StructuralKeys::default()
            .key(&dependency_id(), b(), s())
            .unwrap_err(),
        WireIdError::DependencyPosition {
            package: "test/producer".to_owned(),
            node: 7,
        }
    );
}

/// The one structural-id conversion accepts name and node segments and
/// refuses every segment a holder resolves first.
#[test]
fn the_structural_key_accepts_names_and_nodes_only() {
    let keys = chain(1);
    let ids = wire_ids(&keys);
    let structural = structural_id(&keys[1]);
    assert_eq!(structural_key(&structural, b(), s()).unwrap(), keys[1]);
    // The document-held form of the same node holds an index segment.
    assert_eq!(
        structural_key(&ids[1], b(), s()).unwrap_err(),
        WireIdError::NoGraph { index: 0 }
    );
    let mut operand = ids[1].clone();
    operand.path.pop();
    operand.path.push(CheckedNodePathSegment::Operand(3));
    assert_eq!(
        structural_key(&operand, b(), s()).unwrap_err(),
        WireIdError::OperandSlot { slot: 3 }
    );
    assert!(matches!(
        structural_key(&dependency_id(), b(), s()),
        Err(WireIdError::DependencyPosition { node: 7, .. })
    ));
}

/// The document view keeps a dependency position as the wire writes it.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
#[test]
fn the_document_view_keeps_a_dependency_position_inline() {
    let ids = wire_ids(&chain(1));
    let graph = WireGraph::new(&ids, b(), s()).unwrap();
    let held = serde_json::to_value(dependency_id()).unwrap();
    let value = serde_json::json!({"clause": held.clone()});
    assert_eq!(graph.plain_document_value_in_row(0, &value).unwrap(), value);
    // The structural view has no key for it.
    assert!(graph.plain_structural_value_in_row(0, &value).is_err());
}

/// The graph of FSpec's `positive-dependency-library.json`
/// (package `test/predicates`, 19 nodes).
fn library_graph() -> WireGraph {
    let (_, bytes) =
        filament_specification::published_files("proposals/checked-package-v2/fixtures/")
            .find(|(path, _)| path.ends_with("positive-dependency-library.json"))
            .expect("the published library fixture");
    read_bytes(bytes).expect("the library's graph")
}

const LIBRARY: &str = "test/predicates";

/// A `component-guarantee` key whose `claim` node is the library node
/// `["composite_type", "set", {"node": index}]`.
fn library_key(index: u64, identity: &str) -> serde_json::Value {
    serde_json::json!({"component_package": identity.split_once(" using ").map_or(identity, |(package, _)| package),
        "assumptions": [], "claim": {"node": {"package": LIBRARY, "ordinal": 0,
        "path": ["composite_type", "set", {"node": index}]},
        "occurrence": {"role": "claim", "ordinal": 0}},
        "temporal": {"subject": {"identity": identity}}})
}

/// FR-322-AC-520 (NI-25): the key's claim node, written with index
/// segments of the component's graph, rebuilds to the structural key of
/// library node 8, and the written form resolves back to the held one.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
#[test]
fn a_component_key_resolves_in_the_component_graph() {
    let graph = library_graph();
    let held = library_key(6, "test/predicates using m");
    let structural = plain_component_key(&graph, Some(LIBRARY), &held, &[]).expect("resolves");
    let node =
        fsl_foundation::node_wire::node_key_to_json(&graph.keys()[8], b(), s()).expect("json");
    assert_eq!(structural["claim"]["node"], node);
    assert_eq!(
        component_key_held_plain(&graph, &structural, &[]).expect("held"),
        held
    );
}

/// FR-322-AC-520 (NI-26): an `interface` id, written in the component's
/// graph, rebuilds to the key of library node 15.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
#[test]
fn an_interface_id_resolves_in_the_component_graph() {
    let graph = library_graph();
    let held = serde_json::json!({"package": LIBRARY, "ordinal": 0,
        "path": ["composite_type", "reference", {"node": 14}]});
    let structural = plain_structural_value(&graph, &held).expect("resolves");
    assert_eq!(
        structural,
        fsl_foundation::node_wire::node_key_to_json(&graph.keys()[15], b(), s()).expect("json")
    );
    assert_eq!(
        plain_document_value(&graph, &structural).expect("held"),
        held
    );
}

/// FR-322-AC-520 (NI-27): an index not below the library's 19 nodes is
/// refused at the segment's `node` member.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
#[test]
fn a_component_key_index_out_of_range_names_its_member() {
    let held = library_key(19, "test/predicates using m");
    let refusal = plain_component_key(&library_graph(), Some(LIBRARY), &held, &[]);
    assert!(
        matches!(
            &refusal,
            Err(ComponentKeyRefusal::IndexOutOfRange { pointer, index: 19, len: 19 })
                if pointer == "/claim/node/path/2/node"
        ),
        "{refusal:?}"
    );
}

/// FR-322-AC-520 (NI-28): a key of another package, or of a guarantee
/// naming no component, is refused before the range check, with or
/// without an index segment.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
#[test]
fn a_component_key_of_another_package_is_refused_before_the_range_check() {
    let graph = library_graph();
    let foreign = library_key(19, "other using m");
    assert!(matches!(
        plain_component_key(&graph, Some(LIBRARY), &foreign, &[]),
        Err(ComponentKeyRefusal::Package)
    ));
    assert!(matches!(
        plain_component_key(
            &graph,
            None,
            &library_key(6, "test/predicates using m"),
            &[]
        ),
        Err(ComponentKeyRefusal::Package)
    ));
    let plain = serde_json::json!({"claim": {"node": {"package": LIBRARY, "ordinal": 0,
        "path": ["x"]}}, "temporal": {"subject": {"identity": "other using m"}}});
    assert!(!key_holds_index_segment(&plain));
    assert!(matches!(
        check_component_key_package(Some(LIBRARY), &plain),
        Err(ComponentKeyRefusal::Package)
    ));
}

/// FSpec FR-492-AC-18: a component key whose closed subject carries no
/// identity names its package in `component_package` alone. That package
/// is admitted; a foreign one, or none, is refused before the range check.
#[trace("FSpec-FR-492-AC-18")]
#[test]
fn a_component_key_without_a_subject_identity_is_read_by_its_component_package() {
    let graph = library_graph();
    let mut own = library_key(19, LIBRARY);
    own["temporal"]["subject"] = serde_json::json!({"proof_bounds": []});
    assert!(check_component_key_package(Some(LIBRARY), &own).is_ok());
    let mut foreign = own.clone();
    foreign["component_package"] = serde_json::json!("other");
    assert!(matches!(
        plain_component_key(&graph, Some(LIBRARY), &foreign, &[]),
        Err(ComponentKeyRefusal::Package)
    ));
    let mut unnamed = own.clone();
    unnamed
        .as_object_mut()
        .expect("a key object")
        .remove("component_package");
    assert!(matches!(
        check_component_key_package(Some(LIBRARY), &unnamed),
        Err(ComponentKeyRefusal::Package)
    ));
}

/// FR-322-AC-520: the first out-of-range segment in canonical order is
/// named, so position 2 precedes position 10.
#[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
#[test]
fn the_first_out_of_range_segment_is_in_canonical_order() {
    let mut path = vec![serde_json::json!("p"); 12];
    path[10] = serde_json::json!({"node": 40});
    path[2] = serde_json::json!({"node": 50});
    let value = serde_json::json!({"claim": {"node": {"path": path}}});
    assert_eq!(
        out_of_range_segment(&value, 19),
        Some(("/claim/node/path/2/node".to_owned(), 50))
    );
}

/// Structural conversion converts a shared descendant once and keeps the
/// caller's stop and the original structural refusals.
#[ix_trace_rs::trace("TC-1081", "FR-251-AC-49")]
#[test]
fn structural_key_materialization_converts_shared_descendants_once() {
    let child = Arc::new(CheckedNodeId {
        package: "owner".into(),
        path: vec![CheckedNodePathSegment::Name("child".into())],
        ordinal: 0,
    });
    let root = CheckedNodeId {
        package: "owner".into(),
        path: vec![
            CheckedNodePathSegment::Name("root".into()),
            CheckedNodePathSegment::Node(Arc::clone(&child)),
            CheckedNodePathSegment::Node(child),
        ],
        ordinal: 0,
    };
    let locus = NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::Package,
        form: "composition_slot_key",
    };
    let child_key = node_key("owner", vec![text("child")], 0).expect("independent child key");
    let expected = node_key(
        "owner",
        vec![
            text("root"),
            PathSegment::Node(child_key.clone()),
            PathSegment::Node(child_key),
        ],
        0,
    )
    .expect("independent root key");
    assert_eq!(
        StructuralKeys::default().key(&root, b(), s()).expect("key"),
        expected
    );
    let mut keys = StructuralKeys::default();
    assert_eq!(
        keys.try_key(&root, b(), s(), locus).expect("paid key"),
        expected
    );
    assert_eq!(
        keys.by_operand.len(),
        1,
        "the shared descendant is converted once"
    );
    assert_eq!(
        keys.try_key(&root, b(), s(), locus)
            .expect("paid cached key"),
        expected
    );
    assert_eq!(keys.by_operand.len(), 1);
    let empty = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
    assert!(matches!(
        StructuralKeys::default().try_key(&root, b(), &empty, locus),
        Err(StructuralKeyMaterializationError::Stopped {
            stop: filament_exact::Stop::Physical(_),
            ..
        })
    ));
    assert_eq!(empty.live(), 0);
    let (cancelled, storage) = test_limits::limits_cancelled(filament_exact::CancelCause::Deadline);
    assert!(matches!(
        StructuralKeys::default().try_key(&root, &cancelled, &storage, locus),
        Err(StructuralKeyMaterializationError::Stopped {
            stop: filament_exact::Stop::Cancelled { .. },
            ..
        })
    ));
    let malformed = CheckedNodeId {
        package: "owner".into(),
        path: vec![CheckedNodePathSegment::Index(2)],
        ordinal: 0,
    };
    assert!(matches!(
        StructuralKeys::default().try_key(
            &malformed,
            b(),
            s(),
            locus
        ),
        Err(StructuralKeyMaterializationError::Wire(
            WireIdError::NoGraph { index: 2 }
        ))
    ));
}
