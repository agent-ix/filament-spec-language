// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered replacement chains and first-owner joins have literal expected results.

use super::*;
use filament_contract_model::CheckedNodePathSegment as Segment;

fn id(name: &str) -> CheckedNodeId {
    CheckedNodeId {
        package: "rekey".into(),
        path: vec![Segment::Name(name.into())],
        ordinal: 0,
    }
}

#[trace("FSpec-FR-322-AC-120")]
#[test]
fn replacement_chains_keep_last_duplicates_and_increasing_original_positions() {
    struct Case {
        changes: &'static [(&'static str, &'static str)],
        input: &'static str,
        expected: Option<&'static str>,
    }
    let cases = [
        Case {
            changes: &[],
            input: "a",
            expected: None,
        },
        Case {
            changes: &[("b", "c")],
            input: "a",
            expected: None,
        },
        Case {
            changes: &[("a", "b"), ("b", "c"), ("c", "d")],
            input: "a",
            expected: Some("d"),
        },
        Case {
            changes: &[("b", "c"), ("a", "b")],
            input: "a",
            expected: Some("b"),
        },
        Case {
            changes: &[("a", "a")],
            input: "a",
            expected: None,
        },
        Case {
            changes: &[("a", "b"), ("b", "a")],
            input: "a",
            expected: None,
        },
        Case {
            changes: &[("a", "b"), ("a", "c"), ("c", "d")],
            input: "a",
            expected: Some("d"),
        },
        Case {
            changes: &[("a", "b"), ("b", "c"), ("a", "d")],
            input: "a",
            expected: Some("d"),
        },
    ];
    for Case {
        changes,
        input,
        expected,
    } in cases
    {
        let changes: Vec<_> = changes
            .iter()
            .map(|(old, new)| (id(old), id(new)))
            .collect();
        let replacements = keyed_node_replacements(&changes);
        assert_eq!(mapped_node_id(&id(input), &replacements), expected.map(id));
    }
}

#[trace("FSpec-FR-322-AC-120")]
#[test]
fn operand_rewrites_preserve_prefix_tail_and_independent_operand_changes() {
    let input = CheckedNodeId {
        package: "rekey".into(),
        ordinal: 7,
        path: vec![
            Segment::Name("holder".into()),
            Segment::Operand(3),
            Segment::Node(Arc::new(id("a"))),
            Segment::Index(9),
            Segment::Node(Arc::new(id("b"))),
            Segment::Dependency {
                package: "dep".into(),
                node: 4,
            },
            Segment::Name("tail".into()),
        ],
    };
    let changes = vec![(id("a"), id("c")), (id("b"), id("d"))];
    let expected = CheckedNodeId {
        package: "rekey".into(),
        ordinal: 7,
        path: vec![
            Segment::Name("holder".into()),
            Segment::Operand(3),
            Segment::Node(Arc::new(id("c"))),
            Segment::Index(9),
            Segment::Node(Arc::new(id("d"))),
            Segment::Dependency {
                package: "dep".into(),
                node: 4,
            },
            Segment::Name("tail".into()),
        ],
    };
    assert_eq!(
        with_keyed_operands(&input, &keyed_node_replacements(&changes)),
        Some(expected)
    );
    let nested = CheckedNodeId {
        package: "rekey".into(),
        ordinal: 0,
        path: vec![Segment::Node(Arc::new(input))],
    };
    assert_eq!(
        with_keyed_operands(&nested, &keyed_node_replacements(&changes)),
        None,
        "only direct operand IDs are replaced"
    );
}

#[trace("FSpec-FR-322-AC-120")]
#[test]
fn unchanged_references_allocate_no_replacement_output() {
    let changes = vec![(id("a"), id("b"))];
    let replacements = keyed_node_replacements(&changes);
    let missing = id("missing");
    let holder = CheckedNodeId {
        package: "rekey".into(),
        ordinal: 0,
        path: vec![
            Segment::Name("holder".into()),
            Segment::Node(Arc::new(missing.clone())),
        ],
    };
    let measured = allocation_counter::measure(|| {
        assert_eq!(
            mapped_node_id(std::hint::black_box(&missing), &replacements),
            None
        );
        assert_eq!(
            with_keyed_operands(std::hint::black_box(&holder), &replacements),
            None
        );
    });
    assert_eq!(measured.bytes_total, 0);
}

#[trace("FSpec-FR-322-AC-120")]
#[test]
fn shared_holder_rebuilds_both_operands_from_one_snapshot() {
    let holder = |left, right| CheckedNodeId {
        package: "rekey".into(),
        ordinal: 0,
        path: vec![
            Segment::Name("holder".into()),
            Segment::Node(Arc::new(id(left))),
            Segment::Node(Arc::new(id(right))),
        ],
    };
    let node = |node_id: CheckedNodeId, dependencies: Vec<CheckedNodeId>| CheckedSemanticNodeV2 {
        node_id,
        semantic_type: id("type"),
        schema_version: GRAPH_V2.into(),
        node_tag: "expression".into(),
        semantic_form: "reference".into(),
        body: CheckedTerm::Aggregate {
            members: dependencies
                .iter()
                .cloned()
                .map(|target| CheckedTerm::Reference { target })
                .collect(),
            temporal_profile: None,
        },
        dependencies,
        occurrences: Vec::new(),
        recursion_group: None,
        declaration: None,
        owner: None,
        owner_model: None,
        check_mode: None,
    };
    let mut nodes = vec![
        node(id("a"), Vec::new()),
        node(id("b"), Vec::new()),
        node(holder("a", "b"), vec![id("a"), id("b")]),
    ];
    let mut rows = vec![CheckedSourceMapEntry {
        temporal_intervals: None,
        node_id: holder("a", "b"),
        role: CheckedOccurrenceRole::Generated,
        ordinal: 0,
        regions: Vec::new(),
    }];
    let ids = StructuralIds::default();
    let mut substitutions = Vec::new();
    apply_renames(
        &mut ids.key_reader(),
        vec![(id("a"), id("c")), (id("b"), id("d"))],
        &mut nodes,
        &mut rows,
        &mut None,
        &mut substitutions,
        None,
    )
    .unwrap();
    assert_eq!(
        nodes
            .iter()
            .map(|node| node.node_id.clone())
            .collect::<Vec<_>>(),
        [id("c"), id("d"), holder("c", "d")]
    );
    assert_eq!(nodes[2].dependencies, [id("c"), id("d")]);
    assert_eq!(
        nodes[2].body,
        CheckedTerm::Aggregate {
            members: vec![
                CheckedTerm::Reference { target: id("c") },
                CheckedTerm::Reference { target: id("d") }
            ],
            temporal_profile: None
        }
    );
    assert_eq!(
        rows,
        [CheckedSourceMapEntry {
            temporal_intervals: None,
            node_id: holder("c", "d"),
            role: CheckedOccurrenceRole::Generated,
            ordinal: 0,
            regions: Vec::new()
        }]
    );
    let key =
        |name: &str| NodeKey::new("rekey", vec![PathSegment::Text(name.to_owned())], 0).unwrap();
    let holder_key = |left, right| {
        NodeKey::new(
            "rekey",
            vec![
                PathSegment::Text("holder".to_owned()),
                PathSegment::Node(key(left)),
                PathSegment::Node(key(right)),
            ],
            0,
        )
        .unwrap()
    };
    assert_eq!(
        substitutions,
        [
            (key("a"), key("c")),
            (key("b"), key("d")),
            (holder_key("a", "b"), holder_key("c", "d"))
        ]
    );
}

fn wire_integer(owner: Option<CheckedNodeOwner>) -> CheckedSemanticNodeV2 {
    let id = CheckedNodeId {
        package: "pkg".into(),
        path: vec![
            Segment::Name("scalar_type".into()),
            Segment::Name("integer".into()),
        ],
        ordinal: 0,
    };
    CheckedSemanticNodeV2 {
        node_id: id.clone(),
        semantic_type: id,
        schema_version: GRAPH_V2.into(),
        node_tag: "scalar_type".into(),
        semantic_form: "integer".into(),
        dependencies: Vec::new(),
        occurrences: Vec::new(),
        recursion_group: None,
        declaration: None,
        owner,
        owner_model: None,
        check_mode: None,
        body: CheckedTerm::Aggregate {
            members: Vec::new(),
            temporal_profile: None,
        },
    }
}

#[trace("FR-495-AC-24")]
#[test]
fn equality_witness_lookup_keeps_first_duplicate_owner_and_integer_source_facts() {
    const DECLARATIONS: &str = "profile d = \"filament.value.integer-division.euclidean/v1\";\nfunction f using v(n: Int[0,100]): Boolean pure { n mod 3 = n mod 2 }";
    let graph = converted_equality::checked_graph(DECLARATIONS);
    let emission = converted_equality::emitted(DECLARATIONS);
    let rows = emission.equality_producer_identity_rows();
    assert_eq!(rows.len(), 1);
    let target = wire_integer(None).node_id;
    let mut emitted = HashMap::new();
    for fact in rows[0].producer_identity.operand_type_nodes() {
        emitted.insert(fact.node.clone(), target.clone());
    }
    let first = CheckedNodeOwner::ModelRoot {
        identity: "first".into(),
    };
    let second = CheckedNodeOwner::ModelRoot {
        identity: "second".into(),
    };
    for (nodes, expected_owner) in [
        (
            vec![
                wire_integer(Some(first.clone())),
                wire_integer(Some(second.clone())),
            ],
            Some(first),
        ),
        (
            vec![
                wire_integer(Some(second.clone())),
                wire_integer(Some(CheckedNodeOwner::ModelRoot {
                    identity: "first".into(),
                })),
            ],
            Some(second.clone()),
        ),
        (vec![wire_integer(None), wire_integer(Some(second))], None),
    ] {
        let actual = equality_fact_witness_rows(&graph, &emitted, &nodes, rows)
            .expect("the real checked plan's type joins");
        assert_eq!(
            actual
                .iter()
                .map(|row| row.fact.clone())
                .collect::<Vec<_>>(),
            [
                EqualityFactWitness::OperandType {
                    position: 0,
                    role: EqualityOperandTypeRole::Source
                },
                EqualityFactWitness::OperandType {
                    position: 1,
                    role: EqualityOperandTypeRole::Source
                },
                EqualityFactWitness::TextPlanType {
                    position: 0,
                    role: EqualityOperandTypeRole::Source
                },
                EqualityFactWitness::TextPlanType {
                    position: 1,
                    role: EqualityOperandTypeRole::Source
                },
            ]
        );
        assert!(actual.iter().all(|row| row.owner == expected_owner));
        assert!(actual.iter().all(|row| row.structural_node == target
            && row.value_type == Some(filament_exact::ValueType::Integer)));
    }
    let missing = equality_fact_witness_rows(&graph, &emitted, &[], rows);
    assert!(
        matches!(missing, Err(EmitRefusal::MissingEqualityIdentityContext { application }) if application == *rows[0].application())
    );
    let mut foreign = rows.to_vec();
    foreign[0].application = NodeKey::new(
        "foreign",
        vec![PathSegment::Text("application".to_owned())],
        0,
    )
    .unwrap();
    assert!(equality_fact_witness_rows(&graph, &emitted, &[], &foreign)
        .unwrap()
        .is_empty());
    assert!(
        equality_fact_witness_rows(&graph, &HashMap::new(), &[], &foreign)
            .unwrap()
            .is_empty()
    );
}
