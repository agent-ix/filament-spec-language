// SPDX-License-Identifier: AGPL-3.0-or-later
//! Positive nominal lookup facts live only within an append-only writer phase.

use super::*;
use filament_contract_model::CheckedNodePathSegment;
use fsl_semantics::check::{TimeNominalForm, TimeNominalNode};
use fsl_semantics::value::{ModelSubject, OwnerSubject};

fn graph() -> CheckedGraph {
    super::temporal_clause::check_graph(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function keep using v(): Boolean pure { true }\n",
    )
}

fn dimension() -> TimeNominalNode {
    TimeNominalNode {
        key: NodeKey::new("memo", vec![PathSegment::Text("Time".to_owned())], 0).unwrap(),
        form: TimeNominalForm::Dimension,
        origin: TimeNominalOrigin::Model(ModelSubject {
            identity: "example/time".to_owned(),
            node: "ix://example/time/dimension/Time".to_owned(),
        }),
        dependencies: Vec::new(),
        nominal: None,
    }
}

fn dimension_id() -> CheckedNodeId {
    CheckedNodeId {
        package: "memo".into(),
        path: vec![CheckedNodePathSegment::Name("Time".into())],
        ordinal: 0,
    }
}

fn generated(identity: &str, start: u64) -> SourceRegion {
    SourceRegion::new(
        RawSourceRef::new("test", identity).unwrap(),
        start,
        start + 3,
    )
    .unwrap()
}

fn expected_row(identity: &str, start: u64) -> CheckedSourceMapEntry {
    CheckedSourceMapEntry {
        temporal_intervals: None,
        node_id: dimension_id(),
        role: CheckedOccurrenceRole::Generated,
        ordinal: 0,
        regions: vec![CheckedSourceRegion {
            source: CheckedSourceRef {
                authority: "test".into(),
                identity: identity.into(),
            },
            start,
            end: start + 3,
        }],
    }
}

fn expected_dimension() -> CheckedSemanticNodeV2 {
    CheckedSemanticNodeV2 {
        node_id: dimension_id(),
        schema_version: GRAPH_V2.into(),
        node_tag: "scalar_type".into(),
        semantic_form: "dimension".into(),
        semantic_type: dimension_id(),
        dependencies: Vec::new(),
        occurrences: vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Generated,
            ordinal: 0,
        }],
        recursion_group: None,
        declaration: None,
        owner_model: None,
        check_mode: None,
        owner: Some(CheckedNodeOwner::Model {
            identity: "example/time".into(),
            node: "ix://example/time/dimension/Time".into(),
        }),
        body: CheckedTerm::Aggregate {
            members: Vec::new(),
            temporal_profile: None,
        },
    }
}

fn invalid_source_dimension() -> TimeNominalNode {
    let mut nominal = dimension();
    nominal.origin = TimeNominalOrigin::Source {
        owner: OwnerSubject {
            authority: "test".to_owned(),
            identity: "invalid".to_owned(),
            package_name: "memo".to_owned(),
        },
        qualified_declaration: vec!["Time".to_owned()],
        name_span: fsl_foundation::Span { start: 0, end: 4 },
    };
    nominal
}

#[trace("FSpec-FR-322-AC-1", "FSpec-FR-322-AC-105")]
#[test]
fn positive_nominal_memo_keeps_first_region_and_existing_id_suppression() {
    let graph = graph();
    let ids = StructuralIds::default();
    let mut nodes = Vec::new();
    let mut rows = Vec::new();
    let mut known = BTreeSet::new();
    write_time_nominal(
        &ids,
        &graph,
        &dimension(),
        &generated("first", 4),
        &mut nodes,
        &mut rows,
        &mut known,
    )
    .unwrap();
    // An independently constructed key with an invalid body must still be
    // suppressed before body validation when its ID already exists.
    write_time_nominal(
        &ids,
        &graph,
        &invalid_source_dimension(),
        &generated("second", 12),
        &mut nodes,
        &mut rows,
        &mut known,
    )
    .unwrap();
    assert_eq!(nodes, [expected_dimension()]);
    assert_eq!(rows, [expected_row("first", 4)]);
    assert_eq!(known.len(), 1);
    let mut fresh = BTreeSet::new();
    write_time_nominal(
        &ids,
        &graph,
        &invalid_source_dimension(),
        &generated("third", 20),
        &mut nodes,
        &mut rows,
        &mut fresh,
    )
    .unwrap();
    assert_eq!(nodes, [expected_dimension()]);
    assert_eq!(rows, [expected_row("first", 4)]);
    assert!(fresh.contains(&dimension_id()));
}

#[trace("FSpec-FR-322-AC-1", "FSpec-FR-322-AC-105")]
#[test]
fn nominal_refusal_is_not_cached_and_mutated_phases_need_fresh_facts() {
    let graph = graph();
    let ids = StructuralIds::default();
    let mut nodes = Vec::new();
    let mut rows = Vec::new();
    let mut known = BTreeSet::new();
    let refused = write_time_nominal(
        &ids,
        &graph,
        &invalid_source_dimension(),
        &generated("first", 4),
        &mut nodes,
        &mut rows,
        &mut known,
    );
    assert!(matches!(
        refused,
        Err(EmitRefusal::TimedModelWriterInvariant(
            "a source-owned timed nominal must carry its typed body"
        ))
    ));
    assert!(nodes.is_empty());
    assert!(rows.is_empty());
    assert!(known.is_empty());
    write_time_nominal(
        &ids,
        &graph,
        &dimension(),
        &generated("first", 4),
        &mut nodes,
        &mut rows,
        &mut known,
    )
    .unwrap();
    assert_eq!(nodes, [expected_dimension()]);
    assert_eq!(rows, [expected_row("first", 4)]);
    // A rekey/removal ends the append-only phase. Its positive facts are
    // deliberately not supplied to the later writer phase.
    nodes.clear();
    rows.clear();
    assert!(known.contains(&dimension_id()));
    let mut after_rekey = BTreeSet::new();
    write_time_nominal(
        &ids,
        &graph,
        &dimension(),
        &generated("second", 12),
        &mut nodes,
        &mut rows,
        &mut after_rekey,
    )
    .unwrap();
    assert_eq!(nodes, [expected_dimension()]);
    assert_eq!(rows, [expected_row("second", 12)]);
}

#[trace("FR-480-AC-22")]
#[test]
fn timed_root_ordinals_follow_alias_encounters_across_packages() {
    struct Case {
        sources: &'static [(&'static str, &'static str)],
        expected: &'static [usize],
    }
    let cases = [
        Case {
            sources: &[],
            expected: &[],
        },
        Case {
            sources: &[("a", "one"), ("b", "two"), ("c", "three")],
            expected: &[0, 0, 0],
        },
        Case {
            sources: &[("shared", "one"), ("shared", "two")],
            expected: &[0, 1],
        },
        Case {
            sources: &[
                ("a", "one"),
                ("b", "two"),
                ("a", "three"),
                ("c", "four"),
                ("b", "five"),
                ("a", "six"),
            ],
            expected: &[0, 0, 1, 0, 1, 2],
        },
        Case {
            sources: &[("a", "same"), ("a", "same"), ("a", "same")],
            expected: &[0, 1, 2],
        },
        Case {
            sources: &[("a", "same"), ("b", "same"), ("a", "same")],
            expected: &[0, 0, 1],
        },
    ];
    for Case { sources, expected } in cases {
        let mut ordinals = BTreeMap::new();
        let actual: Vec<_> = sources
            .iter()
            .map(|(alias, _package)| next_timed_root_ordinal(&mut ordinals, alias))
            .collect();
        assert_eq!(actual, expected);
    }
}
