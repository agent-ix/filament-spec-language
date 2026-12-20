// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural-to-index identity comparisons reuse the encoder's source keys.

use super::*;
use filament_contract_model::{CheckedNodePathSegment as Segment, CheckedTerm};
use std::hint::black_box;

fn named(package: &str, name: &str, ordinal: u64) -> NodeKey {
    crate::emit::tests::node_key(package, vec![PathSegment::Text(name.to_owned())], ordinal)
}

fn chain(depth: usize) -> Vec<NodeKey> {
    let mut keys = vec![named("index-identity", "leaf", 0)];
    for _ in 0..depth {
        let previous = keys.last().expect("the preceding key").clone();
        keys.push(crate::emit::tests::node_key(
            "index-identity",
            vec![
                PathSegment::Text("wrap".to_owned()),
                PathSegment::Node(previous),
            ],
            0,
        ));
    }
    keys
}

fn source_key_equality_preserves_all_identity_fields_without_comparison_allocation() {
    let (bounds, storage) = crate::emit::tests::execution();
    let left = chain(512).pop().expect("the deepest key");
    let equal = chain(512).pop().expect("an independently built equal key");
    let differing = [
        (equal.clone(), true),
        (
            crate::emit::tests::node_key("other-package", segments(equal.view()), equal.ordinal()),
            false,
        ),
        (
            crate::emit::tests::node_key(
                equal.package(),
                segments(equal.view()),
                equal.ordinal() + 1,
            ),
            false,
        ),
        (named("index-identity", "other-leaf", 0), false),
    ];
    let ids = StructuralIds::default();
    let holder = ids.id(&left);
    let mut reader = ids.key_reader();
    let holder_key = reader
        .key(&holder, &bounds, &storage)
        .expect("the source identity");
    for (key, expected) in differing {
        let id = crate::wire_id::structural_id(&key);
        let id_key = reader
            .key(&id, &bounds, &storage)
            .expect("the independently held source identity");
        assert_eq!(holder == id, expected);
        let previous = allocation_counter::measure(|| {
            assert_eq!(black_box(&holder) == black_box(&id), expected);
        });
        let reused = allocation_counter::measure(|| {
            assert_eq!(black_box(&holder_key) == black_box(&id_key), expected);
        });
        assert_eq!(
            reused.bytes_total, 0,
            "source-key comparisons allocate no scratch"
        );
        eprintln!(
            "QSL4014_IDENTITY expected_equal={expected} checked_id_bytes={} source_key_bytes={}",
            previous.bytes_total, reused.bytes_total,
        );
    }
}

fn nodes(keys: &[NodeKey], ids: &StructuralIds) -> Vec<CheckedSemanticNodeV2> {
    keys.iter()
        .enumerate()
        .map(|(at, key)| {
            let dependency = ids.id(&keys[at.saturating_sub(1)]);
            CheckedSemanticNodeV2 {
                node_id: ids.id(key),
                schema_version: "filament.checked-semantic-graph/v2".into(),
                node_tag: "expression".into(),
                semantic_form: "reference".into(),
                semantic_type: ids.id(&keys[0]),
                dependencies: vec![dependency.clone()],
                occurrences: Vec::new(),
                recursion_group: None,
                declaration: None,
                owner: None,
                owner_model: None,
                check_mode: None,
                body: CheckedTerm::Reference { target: dependency },
            }
        })
        .collect()
}

fn rewrite(depth: usize, repeated: bool) -> (u64, Vec<u8>) {
    let (bounds, storage) = crate::emit::tests::execution();
    let keys = chain(depth);
    let ids = StructuralIds::default();
    let mut nodes = nodes(&keys, &ids);
    let aliases = HashMap::new();
    let foreign = ForeignNodes::default();
    let mut events = |_: crate::test_support::EmitProbeEvent<'_>| {};
    let mut probe = crate::test_support::EmissionProbe::new(&mut events);
    if repeated {
        probe.force_repeated_compile_index_rewrites();
    }
    let allocation = allocation_counter::measure(|| {
        let (_, originals) = write_index_segments(
            IndexSegmentInput {
                ids: &ids,
                nodes: &mut nodes,
                source_map: &mut [],
                step_rows: &mut [],
                schedulability_rows: &mut [],
                interned_aliases: &aliases,
                foreign: &foreign,
            },
            &mut probe,
            None,
            &bounds,
            &storage,
        )
        .expect("every operand is listed");
        assert_eq!(originals, keys);
    });
    for (at, node) in nodes.iter().enumerate().skip(1) {
        assert_eq!(node.node_id.path.len(), 2);
        assert!(matches!(node.node_id.path[1], Segment::Index(index) if index == (at - 1) as u64));
        let CheckedTerm::Reference { target } = &node.body else {
            panic!("the reference body remains a reference");
        };
        assert_eq!(target, &nodes[at - 1].node_id);
        assert_eq!(node.dependencies, [nodes[at - 1].node_id.clone()]);
    }
    let bytes = jcs(&serde_json::to_value(&nodes).expect("typed graph JSON"));
    (allocation.bytes_total, bytes)
}

#[test]
#[trace("FSpec-FR-322-AC-278")]
fn structural_index_rewrite_keeps_allocation_linear_in_chain_depth() {
    source_key_equality_preserves_all_identity_fields_without_comparison_allocation();
    let (small, _) = rewrite(256, false);
    let (large, _) = rewrite(512, false);
    eprintln!("QSL4014_REWRITE depth256_bytes={small} depth512_bytes={large}");
    assert!(large <= small * 3, "doubling shared-chain nodes allocated {large} bytes after {small}; no repeated depth-sized comparison scratch");
}

#[test]
#[trace("FSpec-FR-322-AC-278")]
fn structural_index_rewrite_reference_and_one_pass_preserve_the_same_identity_bytes() {
    let (_, one_pass) = rewrite(32, false);
    let (_, repeated) = rewrite(32, true);
    assert_eq!(one_pass, repeated);
}

/// The owned direct path of `key`, rebuilt from its borrowed view.
fn segments(key: filament_exact::NodeKeyView<'_>) -> Vec<filament_exact::PathSegment> {
    key.path()
        .map(|segment| match segment {
            filament_exact::PathSegmentView::Text(text) => {
                filament_exact::PathSegment::Text(text.to_owned())
            }
            filament_exact::PathSegmentView::Node(operand) => {
                filament_exact::PathSegment::Node(crate::emit::tests::node_key(
                    operand.package(),
                    segments(operand),
                    operand.ordinal(),
                ))
            }
        })
        .collect()
}
