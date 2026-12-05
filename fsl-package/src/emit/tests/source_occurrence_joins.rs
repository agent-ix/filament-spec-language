// SPDX-License-Identifier: AGPL-3.0-or-later
//! Preserve the source-map joins' ordered scan semantics when indexing them.

use super::*;
use filament_contract_model::CheckedNodePathSegment;

fn id(name: &str) -> CheckedNodeId {
    CheckedNodeId {
        package: "source-joins".into(),
        path: vec![CheckedNodePathSegment::Name(name.into())],
        ordinal: 0,
    }
}

fn region(name: &str, start: u64) -> CheckedSourceRegion {
    CheckedSourceRegion {
        source: CheckedSourceRef {
            authority: "test".into(),
            identity: name.into(),
        },
        start,
        end: start + 1,
    }
}

fn entry(name: &str, role: CheckedOccurrenceRole, ordinal: u64) -> CheckedSourceMapEntry {
    CheckedSourceMapEntry {
        temporal_intervals: None,
        node_id: id(name),
        role,
        ordinal,
        regions: vec![region(name, ordinal)],
    }
}

fn node(name: &str, identity: &str, root: bool) -> CheckedSemanticNodeV2 {
    let node_id = id(name);
    CheckedSemanticNodeV2 {
        semantic_type: node_id.clone(),
        body: CheckedTerm::Reference {
            target: node_id.clone(),
        },
        node_id,
        schema_version: GRAPH_V2.into(),
        node_tag: "model".into(),
        semantic_form: if root { "model_root" } else { "object_type" }.into(),
        dependencies: Vec::new(),
        occurrences: vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Expression,
            ordinal: 7,
        }],
        recursion_group: None,
        declaration: None,
        owner: Some(if root {
            CheckedNodeOwner::ModelRoot {
                identity: identity.into(),
            }
        } else {
            CheckedNodeOwner::Model {
                identity: identity.into(),
                node: name.into(),
            }
        }),
        owner_model: None,
        check_mode: None,
    }
}

fn roots() -> Vec<CheckedSemanticNodeV2> {
    vec![node("root-a", "a", true), node("root-b", "b", true)]
}

fn rooted(
    declarations: impl IntoIterator<Item = CheckedSemanticNodeV2>,
) -> Vec<CheckedSemanticNodeV2> {
    let mut nodes = roots();
    nodes.extend(declarations);
    nodes
}

fn base_rows() -> Vec<CheckedSourceMapEntry> {
    vec![
        entry("unrelated", CheckedOccurrenceRole::Claim, 4),
        entry("root-b", CheckedOccurrenceRole::Generated, 0),
        entry("a", CheckedOccurrenceRole::Expression, 8),
        entry("root-a", CheckedOccurrenceRole::Generated, 0),
        entry("a", CheckedOccurrenceRole::Claim, 3),
    ]
}

fn normalized_node(name: &str, owner: &str) -> CheckedSemanticNodeV2 {
    let mut node = node(name, owner, false);
    node.occurrences = vec![CheckedOccurrence {
        role: CheckedOccurrenceRole::Generated,
        ordinal: 0,
    }];
    node
}

fn normalized_row(name: &str, regions: Vec<CheckedSourceRegion>) -> CheckedSourceMapEntry {
    CheckedSourceMapEntry {
        temporal_intervals: None,
        node_id: id(name),
        role: CheckedOccurrenceRole::Generated,
        ordinal: 0,
        regions,
    }
}

struct NormalizationCase {
    name: &'static str,
    nodes: Vec<CheckedSemanticNodeV2>,
    rows: Vec<CheckedSourceMapEntry>,
    expected_nodes: Vec<CheckedSemanticNodeV2>,
    expected_rows: Vec<CheckedSourceMapEntry>,
    expected_result: Result<(), Code>,
}

#[trace("FSpec-FR-322-AC-485")]
#[test]
fn model_normalization_preserves_literal_rows_and_partial_refusals() {
    let forward = || {
        rooted([
            node("a", "a", false),
            node("missing-b", "b", false),
            node("missing-a", "a", false),
            node("a", "b", false),
        ])
    };
    let reversed = || {
        rooted([
            node("a", "b", false),
            node("missing-a", "a", false),
            node("missing-b", "b", false),
            node("a", "a", false),
        ])
    };
    let reversed_rows = || {
        vec![
            entry("a", CheckedOccurrenceRole::Claim, 3),
            entry("root-a", CheckedOccurrenceRole::Generated, 0),
            entry("a", CheckedOccurrenceRole::Expression, 8),
            entry("root-b", CheckedOccurrenceRole::Generated, 0),
            entry("unrelated", CheckedOccurrenceRole::Claim, 4),
        ]
    };
    let expected_forward = || {
        rooted([
            normalized_node("a", "a"),
            normalized_node("missing-b", "b"),
            normalized_node("missing-a", "a"),
            normalized_node("a", "b"),
        ])
    };
    let expected_reversed = || {
        rooted([
            normalized_node("a", "b"),
            normalized_node("missing-a", "a"),
            normalized_node("missing-b", "b"),
            normalized_node("a", "a"),
        ])
    };
    let refused = Err(EmitRefusal::SourceMapInvariant.code());
    let cases = vec![
        NormalizationCase {
            name: "forward nodes and rows",
            nodes: forward(),
            rows: base_rows(),
            expected_nodes: expected_forward(),
            expected_rows: vec![
                entry("unrelated", CheckedOccurrenceRole::Claim, 4),
                entry("root-b", CheckedOccurrenceRole::Generated, 0),
                normalized_row("a", vec![region("root-b", 0)]),
                entry("root-a", CheckedOccurrenceRole::Generated, 0),
                normalized_row("missing-b", vec![region("root-b", 0)]),
                normalized_row("missing-a", vec![region("root-a", 0)]),
            ],
            expected_result: Ok(()),
        },
        NormalizationCase {
            name: "forward nodes reversed rows",
            nodes: forward(),
            rows: reversed_rows(),
            expected_nodes: expected_forward(),
            expected_rows: vec![
                normalized_row("a", vec![region("root-b", 0)]),
                entry("root-a", CheckedOccurrenceRole::Generated, 0),
                entry("root-b", CheckedOccurrenceRole::Generated, 0),
                entry("unrelated", CheckedOccurrenceRole::Claim, 4),
                normalized_row("missing-b", vec![region("root-b", 0)]),
                normalized_row("missing-a", vec![region("root-a", 0)]),
            ],
            expected_result: Ok(()),
        },
        NormalizationCase {
            name: "reversed nodes forward rows",
            nodes: reversed(),
            rows: base_rows(),
            expected_nodes: expected_reversed(),
            expected_rows: vec![
                entry("unrelated", CheckedOccurrenceRole::Claim, 4),
                entry("root-b", CheckedOccurrenceRole::Generated, 0),
                normalized_row("a", vec![region("root-a", 0)]),
                entry("root-a", CheckedOccurrenceRole::Generated, 0),
                normalized_row("missing-a", vec![region("root-a", 0)]),
                normalized_row("missing-b", vec![region("root-b", 0)]),
            ],
            expected_result: Ok(()),
        },
        NormalizationCase {
            name: "reversed nodes and rows",
            nodes: reversed(),
            rows: reversed_rows(),
            expected_nodes: expected_reversed(),
            expected_rows: vec![
                normalized_row("a", vec![region("root-a", 0)]),
                entry("root-a", CheckedOccurrenceRole::Generated, 0),
                entry("root-b", CheckedOccurrenceRole::Generated, 0),
                entry("unrelated", CheckedOccurrenceRole::Claim, 4),
                normalized_row("missing-a", vec![region("root-a", 0)]),
                normalized_row("missing-b", vec![region("root-b", 0)]),
            ],
            expected_result: Ok(()),
        },
        NormalizationCase {
            name: "first refusal preserves earlier mutation only",
            nodes: rooted([
                node("a", "a", false),
                node("bad", "absent", false),
                node("not-reached", "a", false),
            ]),
            rows: base_rows(),
            expected_nodes: rooted([
                normalized_node("a", "a"),
                node("bad", "absent", false),
                node("not-reached", "a", false),
            ]),
            expected_rows: vec![
                entry("unrelated", CheckedOccurrenceRole::Claim, 4),
                entry("root-b", CheckedOccurrenceRole::Generated, 0),
                normalized_row("a", vec![region("root-a", 0)]),
                entry("root-a", CheckedOccurrenceRole::Generated, 0),
            ],
            expected_result: refused,
        },
        NormalizationCase {
            name: "duplicate root row refuses before mutation",
            nodes: roots(),
            rows: vec![
                entry("root-a", CheckedOccurrenceRole::Generated, 0),
                entry("root-b", CheckedOccurrenceRole::Generated, 0),
                entry("root-a", CheckedOccurrenceRole::Generated, 0),
            ],
            expected_nodes: roots(),
            expected_rows: vec![
                entry("root-a", CheckedOccurrenceRole::Generated, 0),
                entry("root-b", CheckedOccurrenceRole::Generated, 0),
                entry("root-a", CheckedOccurrenceRole::Generated, 0),
            ],
            expected_result: refused,
        },
        NormalizationCase {
            name: "alias roots refuse before mutation",
            nodes: rooted([node("root-alias", "a", true)]),
            rows: vec![
                entry("root-a", CheckedOccurrenceRole::Generated, 0),
                entry("root-b", CheckedOccurrenceRole::Generated, 0),
                entry("root-alias", CheckedOccurrenceRole::Generated, 0),
            ],
            expected_nodes: rooted([node("root-alias", "a", true)]),
            expected_rows: vec![
                entry("root-a", CheckedOccurrenceRole::Generated, 0),
                entry("root-b", CheckedOccurrenceRole::Generated, 0),
                entry("root-alias", CheckedOccurrenceRole::Generated, 0),
            ],
            expected_result: refused,
        },
        NormalizationCase {
            name: "missing root row refuses before mutation",
            nodes: roots(),
            rows: vec![entry("root-b", CheckedOccurrenceRole::Generated, 0)],
            expected_nodes: roots(),
            expected_rows: vec![entry("root-b", CheckedOccurrenceRole::Generated, 0)],
            expected_result: refused,
        },
        NormalizationCase {
            name: "empty root regions remain empty",
            nodes: vec![node("root-a", "a", true), node("a", "a", false)],
            rows: vec![
                normalized_row("root-a", Vec::new()),
                entry("a", CheckedOccurrenceRole::Expression, 8),
                entry("a", CheckedOccurrenceRole::Claim, 3),
            ],
            expected_nodes: vec![node("root-a", "a", true), normalized_node("a", "a")],
            expected_rows: vec![
                normalized_row("root-a", Vec::new()),
                normalized_row("a", Vec::new()),
            ],
            expected_result: Ok(()),
        },
        NormalizationCase {
            name: "no model nodes leaves unused rows untouched",
            nodes: Vec::new(),
            rows: vec![entry("unused", CheckedOccurrenceRole::Generated, 0)],
            expected_nodes: Vec::new(),
            expected_rows: vec![entry("unused", CheckedOccurrenceRole::Generated, 0)],
            expected_result: Ok(()),
        },
    ];
    for mut case in cases {
        let actual = normalize_model_declaration_occurrences(&mut case.nodes, &mut case.rows);
        assert_eq!(
            actual.map_err(|error| error.code()),
            case.expected_result,
            "{}",
            case.name
        );
        assert_eq!(case.nodes, case.expected_nodes, "{}: node state", case.name);
        assert_eq!(case.rows, case.expected_rows, "{}: row state", case.name);
    }
}

#[trace("FSpec-FR-322-AC-460")]
#[test]
fn declaration_regions_keep_the_first_matching_row_even_when_empty() {
    let graph = root_graph();
    let occurrence = claim_occurrence(2);
    let span = fsl_foundation::Span { start: 4, end: 19 };
    for first_empty in [false, true] {
        let mut first = entry("claim", CheckedOccurrenceRole::Claim, 2);
        if first_empty {
            first.regions.clear();
        }
        let mut later = entry("claim", CheckedOccurrenceRole::Claim, 2);
        later.regions = vec![region("later-source", 99)];
        let rows = vec![
            entry("claim", CheckedOccurrenceRole::Claim, 0),
            first,
            later,
        ];
        let mut index = None;
        let actual = declaration_region(
            &graph,
            &rows,
            &mut index,
            &id("claim"),
            &occurrence,
            span,
        );
        if first_empty {
            assert!(matches!(actual, Err(EmitRefusal::SourceMapInvariant)));
        } else {
            assert_eq!(
                actual.unwrap(),
                CheckedSourceRegion {
                    source: region("claim", 2).source,
                    start: 4,
                    end: 19
                }
            );
        }
        assert!(matches!(
            declaration_region(
                &graph,
                &rows,
                &mut index,
                &id("missing"),
                &occurrence,
                span,
            ),
            Err(EmitRefusal::SourceMapInvariant)
        ));
        assert!(matches!(
            declaration_region(
                &graph,
                &rows,
                &mut index,
                &id("claim"),
                &claim_occurrence(8),
                span,
            ),
            Err(EmitRefusal::SourceMapInvariant)
        ));
    }
}
