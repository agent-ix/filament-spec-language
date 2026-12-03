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

// The preceding scan algorithm is retained only as a shallow equivalence oracle.
fn prior_normalize(
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &mut Vec<CheckedSourceMapEntry>,
) -> Result<(), EmitRefusal> {
    let mut root_regions = BTreeMap::new();
    for root in nodes.iter().filter(|node| {
        node.node_tag.as_ref() == CheckedNodeTag::Model.as_wire()
            && node.semantic_form.as_ref() == "model_root"
            && matches!(
                node.owner.as_ref(),
                Some(CheckedNodeOwner::ModelRoot { .. })
            )
    }) {
        let Some(CheckedNodeOwner::ModelRoot { identity }) = root.owner.as_ref() else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        let mut entries = source_map.iter().filter(|entry| {
            entry.node_id == root.node_id
                && entry.role == CheckedOccurrenceRole::Generated
                && entry.ordinal == 0
        });
        let Some(entry) = entries.next() else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        if entries.next().is_some()
            || root_regions
                .insert(identity.to_string(), entry.regions.clone())
                .is_some()
        {
            return Err(EmitRefusal::SourceMapInvariant);
        }
    }
    for node in nodes.iter_mut().filter(|node| {
        matches!(node.node_tag.as_ref(), "model" | "relation")
            && matches!(node.owner.as_ref(), Some(CheckedNodeOwner::Model { .. }))
    }) {
        let Some(CheckedNodeOwner::Model { identity, .. }) = node.owner.as_ref() else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        let regions = root_regions
            .get(identity.as_ref())
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        node.occurrences = vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Generated,
            ordinal: 0,
        }];
        let mut inserted = false;
        source_map.retain_mut(|entry| {
            if entry.node_id != node.node_id {
                return true;
            }
            if inserted {
                return false;
            }
            entry.role = CheckedOccurrenceRole::Generated;
            entry.ordinal = 0;
            entry.regions.clone_from(&regions);
            inserted = true;
            true
        });
        if !inserted {
            source_map.push(CheckedSourceMapEntry {
                node_id: node.node_id.clone(),
                role: CheckedOccurrenceRole::Generated,
                ordinal: 0,
                regions,
            });
        }
    }
    Ok(())
}

fn assert_normalization_matches(
    nodes: Vec<CheckedSemanticNodeV2>,
    rows: Vec<CheckedSourceMapEntry>,
    succeeds: bool,
) {
    let mut expected_nodes = nodes.clone();
    let mut expected_rows = rows.clone();
    let expected = prior_normalize(&mut expected_nodes, &mut expected_rows);
    let mut actual_nodes = nodes;
    let mut actual_rows = rows;
    let actual = normalize_model_declaration_occurrences(&mut actual_nodes, &mut actual_rows);
    assert_eq!(actual.is_ok(), succeeds);
    assert_eq!(
        actual.map_err(|error| error.code()),
        expected.map_err(|error| error.code())
    );
    assert_eq!(
        actual_nodes, expected_nodes,
        "including partial mutation before the first refusal"
    );
    assert_eq!(
        actual_rows, expected_rows,
        "including first-row placement and append order"
    );
}

#[trace("FSpec-FR-322-AC-485")]
#[test]
fn model_normalization_matches_ordered_scans_for_duplicates_aliases_and_missing_rows() {
    let roots = [node("root-a", "a", true), node("root-b", "b", true)];
    let rows = vec![
        entry("unrelated", CheckedOccurrenceRole::Claim, 4),
        entry("root-b", CheckedOccurrenceRole::Generated, 0),
        entry("a", CheckedOccurrenceRole::Expression, 8),
        entry("root-a", CheckedOccurrenceRole::Generated, 0),
        entry("a", CheckedOccurrenceRole::Claim, 3),
    ];
    for reverse_nodes in [false, true] {
        for reverse_rows in [false, true] {
            let mut declarations = vec![
                node("a", "a", false),
                node("missing-b", "b", false),
                node("missing-a", "a", false),
                node("a", "b", false),
            ];
            if reverse_nodes {
                declarations.reverse();
            }
            let mut nodes = roots.to_vec();
            nodes.extend(declarations);
            let mut rows = rows.clone();
            if reverse_rows {
                rows.reverse();
            }
            assert_normalization_matches(nodes, rows, true);
        }
    }
    let mut nodes = roots.to_vec();
    nodes.extend([
        node("a", "a", false),
        node("bad", "absent", false),
        node("not-reached", "a", false),
    ]);
    assert_normalization_matches(nodes, rows.clone(), false);
    let mut duplicate_rows = rows.clone();
    duplicate_rows.push(entry("root-a", CheckedOccurrenceRole::Generated, 0));
    assert_normalization_matches(roots.to_vec(), duplicate_rows, false);
    let mut aliases = roots.to_vec();
    aliases.push(node("root-alias", "a", true));
    let mut alias_rows = rows.clone();
    alias_rows.push(entry("root-alias", CheckedOccurrenceRole::Generated, 0));
    assert_normalization_matches(aliases, alias_rows, false);
    let mut missing_root_rows = rows.clone();
    missing_root_rows.retain(|entry| entry.node_id != id("root-a"));
    assert_normalization_matches(roots.to_vec(), missing_root_rows, false);
    let mut empty_root_rows = rows;
    empty_root_rows
        .iter_mut()
        .find(|entry| entry.node_id == id("root-a"))
        .unwrap()
        .regions
        .clear();
    assert_normalization_matches(
        vec![roots[0].clone(), node("a", "a", false)],
        empty_root_rows,
        true,
    );
    assert_normalization_matches(
        Vec::new(),
        vec![entry("unused", CheckedOccurrenceRole::Generated, 0)],
        true,
    );
}

#[trace("FSpec-FR-322-AC-460")]
#[test]
fn declaration_regions_keep_the_first_matching_row_even_when_empty() {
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
        let actual = declaration_region(&rows, &mut index, &id("claim"), &occurrence, span);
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
            declaration_region(&rows, &mut index, &id("missing"), &occurrence, span),
            Err(EmitRefusal::SourceMapInvariant)
        ));
        assert!(matches!(
            declaration_region(&rows, &mut index, &id("claim"), &claim_occurrence(8), span),
            Err(EmitRefusal::SourceMapInvariant)
        ));
    }
}
