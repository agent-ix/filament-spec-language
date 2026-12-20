// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stack safety of the emitter's term walks: each reads or rewrites a body
//! term nested to any depth without a native stack frame per level, and
//! agrees with the recursive form it replaced on ordinary terms.

use crate::wire_id::{StructuralIds, StructuralKeys};
use filament_contract_model::{CheckedNodeId, CheckedSemanticNodeV2, CheckedTerm};
use filament_exact::{NodeKey, PathSegment};
use fsl_semantics::check::{
    AggregateTerm, Binding, BindingValue, GroupMember, GroupTerm, LeafTerm, MemberTerm, NodeRef,
    TupleMember, TupleTerm,
};
use ix_trace_rs::trace;
use std::collections::BTreeMap;

use super::super::{
    member_term, rewrite_source_keys_in_clock_place, timed_body_operands, EmitRefusal, GRAPH_V2,
};
use crate::term_scan::deep::{aggregate_chain, binding_chain, dismantle, on_small_stack, DEPTH};

fn key(ordinal: u64) -> NodeKey {
    crate::emit::tests::node_key("pkg", vec![PathSegment::Text("k".to_owned())], ordinal)
}

fn id(ids: &StructuralIds, ordinal: u64) -> CheckedNodeId {
    ids.id(&key(ordinal))
}

/// The recursive form of `timed_body_operands` this module's walk replaced.
fn recursive_operands(
    keys: &mut StructuralKeys,
    term: &CheckedTerm,
    operands: &mut Vec<PathSegment>,
) -> Result<(), EmitRefusal> {
    let (bounds, storage) = crate::emit::tests::execution();
    match term {
        CheckedTerm::Aggregate { members, .. } => {
            for member in members {
                recursive_operands(keys, member, operands)?;
            }
        }
        CheckedTerm::Binding { name, value, .. } => {
            operands.push(PathSegment::Text(name.as_ref().to_owned()));
            recursive_operands(keys, value, operands)?;
        }
        CheckedTerm::Reference { target } => {
            operands.push(PathSegment::Node(
                keys.key(target, &bounds, &storage)
                    .map_err(|_| EmitRefusal::SourceMapInvariant)?,
            ));
        }
        CheckedTerm::Literal { type_id, value, .. } => {
            operands.push(PathSegment::Node(
                keys.key(type_id, &bounds, &storage)
                    .map_err(|_| EmitRefusal::SourceMapInvariant)?,
            ));
            let text = value
                .as_str()
                .map(str::to_owned)
                .or_else(|| value.number_text().map(str::to_owned))
                .ok_or(EmitRefusal::LiteralEncoding)?;
            operands.push(PathSegment::Text(text));
        }
        _ => {
            return Err(EmitRefusal::TimedModelWriterInvariant(
                "timed body has a term outside the closed path grammar",
            ));
        }
    }
    Ok(())
}

fn timed_body(ids: &StructuralIds) -> CheckedTerm {
    CheckedTerm::aggregate(vec![
        CheckedTerm::binding("a", CheckedTerm::literal_text(id(ids, 1), "x")),
        CheckedTerm::binding(
            "b",
            CheckedTerm::aggregate(vec![
                CheckedTerm::reference(id(ids, 2)),
                CheckedTerm::binding("c", CheckedTerm::literal_integer(id(ids, 3), 7)),
            ]),
        ),
        CheckedTerm::reference(id(ids, 4)),
    ])
}

/// The walk appends the operands the recursive form did, and refuses the same
/// shape with the same operands already appended.
#[test]
fn timed_body_operands_match_the_recursive_form() {
    let (bounds, storage) = crate::emit::tests::execution();
    let ids = StructuralIds::default();
    let mut bodies = vec![timed_body(&ids)];
    bodies.push(CheckedTerm::aggregate(vec![
        CheckedTerm::binding("a", CheckedTerm::reference(id(&ids, 1))),
        CheckedTerm::binding(
            "b",
            CheckedTerm::Frame {
                modifies: Vec::new(),
                creates: Vec::new(),
                deletes: Vec::new(),
                deletes_scoped: Vec::new(),
            },
        ),
        CheckedTerm::reference(id(&ids, 2)),
    ]));
    for body in &bodies {
        let (mut walked, mut recursed) = (Vec::new(), Vec::new());
        let walk = timed_body_operands(&mut ids.key_reader(), body, &mut walked, &bounds, &storage);
        let reference = recursive_operands(&mut ids.key_reader(), body, &mut recursed);
        assert_eq!(walk, reference);
        assert_eq!(walked, recursed);
    }
    let mut operands = Vec::new();
    assert!(timed_body_operands(
        &mut ids.key_reader(),
        &bodies[0],
        &mut operands,
        &bounds,
        &storage
    )
    .is_ok());
    assert_eq!(operands.len(), 9);
}

/// A literal under 100,000 nested aggregates and bindings contributes its
/// operands on a 512 KiB stack.
#[test]
fn timed_body_operands_walk_a_deep_body_on_a_small_stack() {
    let (bounds, storage) = crate::emit::tests::execution();
    on_small_stack(move || {
        let ids = StructuralIds::default();
        let leaf = CheckedTerm::literal_text(id(&ids, 1), "x");
        let body = aggregate_chain(DEPTH, binding_chain(DEPTH, "b", leaf));
        let mut operands = Vec::new();
        timed_body_operands(
            &mut ids.key_reader(),
            &body,
            &mut operands,
            &bounds,
            &storage,
        )
        .expect("a body of the closed grammar");
        assert_eq!(operands.len(), DEPTH + 2);
        dismantle(body);
    });
}

fn clock_place(body: CheckedTerm) -> CheckedSemanticNodeV2 {
    let ids = StructuralIds::default();
    let node_id = id(&ids, 0);
    CheckedSemanticNodeV2 {
        owner_model: None,
        check_mode: None,
        node_id: node_id.clone(),
        schema_version: GRAPH_V2.into(),
        node_tag: "scalar_type".into(),
        semantic_form: "clock_place".into(),
        semantic_type: node_id,
        dependencies: Vec::new(),
        occurrences: Vec::new(),
        recursion_group: None,
        declaration: None,
        owner: None,
        body,
    }
}

/// The recursive form of the clock-place rewrite this module's walk replaced.
fn recursive_rewrite(
    term: &mut CheckedTerm,
    source_keys: &super::super::SourceDeclarationKeys,
    declaring: Option<&str>,
    binding: Option<&str>,
) -> Result<(), EmitRefusal> {
    use filament_contract_model::{CheckedJson, LiteralKind};
    match term {
        CheckedTerm::Literal {
            value_kind: LiteralKind::Text,
            value,
            ..
        } => {
            if let Some(text) = value.as_str() {
                let rewritten = match (binding, declaring) {
                    (Some("member_identity"), Some(declaring)) => source_keys
                        .member(declaring, text)
                        .map_err(|_| EmitRefusal::SourceMapInvariant)?,
                    _ => source_keys.text(text),
                };
                if rewritten != text {
                    *value = CheckedJson::from_serializable(&rewritten)
                        .map_err(|_| EmitRefusal::SourceMapInvariant)?;
                }
            }
        }
        CheckedTerm::Aggregate { members, .. } => {
            let row_declaring = members.iter().find_map(|member| match member {
                CheckedTerm::Binding { name, value, .. } if name.as_ref() == "declaring_type" => {
                    match value.as_ref() {
                        CheckedTerm::Literal {
                            value_kind: LiteralKind::Text,
                            value,
                            ..
                        } => value.as_str().map(str::to_owned),
                        _ => None,
                    }
                }
                _ => None,
            });
            let declaring = row_declaring.as_deref().or(declaring);
            for member in members {
                recursive_rewrite(member, source_keys, declaring, binding)?;
            }
        }
        CheckedTerm::Binding { name, value, .. } => {
            recursive_rewrite(value, source_keys, declaring, Some(name.as_ref()))?;
        }
        _ => {}
    }
    Ok(())
}

fn rows(ids: &StructuralIds) -> CheckedTerm {
    let text = id(ids, 1);
    let row = |declaring: &str, member: &str| {
        CheckedTerm::aggregate(vec![
            CheckedTerm::binding(
                "declaring_type",
                CheckedTerm::literal_text(text.clone(), declaring),
            ),
            CheckedTerm::binding(
                "member_identity",
                CheckedTerm::literal_text(text.clone(), member),
            ),
            CheckedTerm::binding("other", CheckedTerm::literal_text(text.clone(), declaring)),
        ])
    };
    CheckedTerm::aggregate(vec![
        CheckedTerm::binding(
            "member_identity",
            CheckedTerm::literal_text(text.clone(), "m"),
        ),
        row("Order", "amount"),
        CheckedTerm::binding(
            "rows",
            CheckedTerm::aggregate(vec![row("Order", "id"), row("Missing", "x")]),
        ),
    ])
}

/// The walk rewrites an ordinary clock-place body, and refuses it, as the
/// recursive form did.
#[test]
fn clock_place_rewrite_matches_the_recursive_form() {
    let (bounds, storage) = crate::emit::tests::execution();
    let package = super::source_objects::fixture_s_package();
    let source_keys = fsl_semantics::check::source_declarations_from_graph(
        package.checker_record(),
        &bounds,
        &storage,
    )
    .expect("actual checked source-owner declarations")
    .expect("unique source declarations");
    let ids = StructuralIds::default();
    let mut node = clock_place(rows(&ids));
    let mut recursed = rows(&ids);
    let walk = rewrite_source_keys_in_clock_place(&mut node, &source_keys);
    let reference = recursive_rewrite(&mut recursed, &source_keys, None, None);
    assert_eq!(walk, reference);
    assert_eq!(node.body, recursed);
}

/// One row whose member identity the rewrite qualifies by its declaring type.
fn order_row(ids: &StructuralIds) -> CheckedTerm {
    let text = id(ids, 1);
    CheckedTerm::aggregate(vec![
        CheckedTerm::binding(
            "declaring_type",
            CheckedTerm::literal_text(text.clone(), "ix://p/Order"),
        ),
        CheckedTerm::binding(
            "member_identity",
            CheckedTerm::literal_text(text.clone(), "Order/amount"),
        ),
        CheckedTerm::binding("other", CheckedTerm::literal_text(text, "ix://p/Order")),
    ])
}

/// A row of text literals under 100,000 nested aggregates and bindings is
/// rewritten on a 512 KiB stack, to what the recursive form gives the row
/// alone, which is not the row as written.
#[test]
fn clock_place_rewrite_walks_a_deep_body_on_a_small_stack() {
    let (bounds, storage) = crate::emit::tests::execution();
    let package = super::source_objects::fixture_s_package();
    let source_keys = fsl_semantics::check::source_declarations_from_graph(
        package.checker_record(),
        &bounds,
        &storage,
    )
    .expect("actual checked source-owner declarations")
    .expect("unique source declarations");
    on_small_stack(move || {
        let ids = StructuralIds::default();
        let mut expected = order_row(&ids);
        recursive_rewrite(&mut expected, &source_keys, None, None).expect("a rewritable row");
        assert_ne!(expected, order_row(&ids), "the fixture rewrites the row");
        let mut node = clock_place(aggregate_chain(
            DEPTH,
            binding_chain(DEPTH, "b", order_row(&ids)),
        ));
        rewrite_source_keys_in_clock_place(&mut node, &source_keys).expect("a rewritable body");
        let mut innermost = &node.body;
        let mut levels = 0;
        loop {
            match innermost {
                CheckedTerm::Aggregate { members, .. } if members.len() == 1 => {
                    innermost = &members[0];
                }
                CheckedTerm::Binding { value, .. } => innermost = value,
                _ => break,
            }
            levels += 1;
        }
        assert_eq!(levels, 2 * DEPTH);
        assert_eq!(innermost, &expected);
        dismantle(std::mem::replace(
            &mut node.body,
            CheckedTerm::aggregate(Vec::new()),
        ));
    });
}

fn reference_leaf(ordinal: u64) -> LeafTerm {
    LeafTerm::Reference {
        target: NodeRef::Admitted(key(ordinal)),
    }
}

/// The recursive form of `member_term` this module's walk replaced.
fn recursive_member(ids: &StructuralIds, member: &MemberTerm) -> Result<CheckedTerm, EmitRefusal> {
    let (bounds, storage) = crate::emit::tests::execution();
    use super::super::{admitted_id, group_term, leaf_term, tuple_term};
    Ok(match member {
        MemberTerm::Leaf(leaf) => leaf_term(ids, leaf, &bounds, &storage)?,
        MemberTerm::Group(group) => group_term(ids, group, &bounds, &storage)?,
        MemberTerm::Binding(binding) => {
            let value = match &binding.value {
                BindingValue::Leaf(leaf) => leaf_term(ids, leaf, &bounds, &storage)?,
                BindingValue::Group(group) => group_term(ids, group, &bounds, &storage)?,
                BindingValue::Tuple(tuple) => tuple_term(ids, tuple, &bounds, &storage)?,
                BindingValue::Aggregate(aggregate) => CheckedTerm::aggregate(
                    aggregate
                        .members
                        .iter()
                        .map(|value| recursive_member(ids, value))
                        .collect::<Result<_, _>>()?,
                ),
                BindingValue::ExecutionPoint(_) => {
                    return Err(super::super::encoding(
                        "execution point appears outside operation-anchor body",
                    ))
                }
            };
            CheckedTerm::Binding {
                name: binding.name.as_str().into(),
                binder: binding
                    .binder
                    .as_ref()
                    .map(|binder| admitted_id(ids, binder))
                    .transpose()?,
                value: Box::new(value),
            }
        }
    })
}

fn binding(name: &str, value: BindingValue, binder: Option<u64>) -> MemberTerm {
    MemberTerm::Binding(Binding {
        name: name.to_owned(),
        value,
        binder: binder.map(|ordinal| NodeRef::Admitted(key(ordinal))),
    })
}

fn nested_members() -> MemberTerm {
    let group = GroupTerm {
        members: vec![
            GroupMember::Leaf(reference_leaf(2)),
            GroupMember::Binding(Binding {
                name: "g".to_owned(),
                value: reference_leaf(3),
                binder: None,
            }),
        ],
    };
    let tuple = TupleTerm {
        members: vec![
            TupleMember::Leaf(reference_leaf(4)),
            TupleMember::Group(group.clone()),
        ],
    };
    binding(
        "outer",
        BindingValue::Aggregate(AggregateTerm {
            members: vec![
                MemberTerm::Leaf(reference_leaf(1)),
                MemberTerm::Group(group.clone()),
                binding("t", BindingValue::Tuple(tuple), Some(9)),
                binding("l", BindingValue::Leaf(reference_leaf(5)), None),
                binding(
                    "inner",
                    BindingValue::Aggregate(AggregateTerm {
                        members: vec![binding("gg", BindingValue::Group(group), Some(8))],
                        temporal_profile: None,
                    }),
                    Some(7),
                ),
                binding(
                    "empty",
                    BindingValue::Aggregate(AggregateTerm {
                        members: Vec::new(),
                        temporal_profile: None,
                    }),
                    None,
                ),
            ],
            temporal_profile: None,
        }),
        None,
    )
}

/// An aggregate with a native bytes literal and an execution point outside
/// an operation-anchor body. Both member orders retain the point's refusal.
fn refusing_members(bytes_first: bool) -> MemberTerm {
    use fsl_semantics::value::AcceptedPoint;
    let bytes = MemberTerm::Leaf(LeafTerm::Literal {
        ty: NodeRef::Admitted(key(2)),
        value: fsl_semantics::check::LiteralValue::Bytes(Default::default()),
    });
    let point = binding(
        "p",
        BindingValue::ExecutionPoint(AcceptedPoint::new(
            filament_contract_model::ExecutionPoint::Pre {
                operation: filament_contract_model::ExecutionPointName::new("go").expect("name"),
            },
        )),
        None,
    );
    let members = if bytes_first {
        vec![MemberTerm::Leaf(reference_leaf(1)), bytes, point]
    } else {
        vec![MemberTerm::Leaf(reference_leaf(1)), point, bytes]
    };
    binding(
        "outer",
        BindingValue::Aggregate(AggregateTerm {
            members,
            temporal_profile: None,
        }),
        None,
    )
}

/// The fold builds an ordinary member term as the recursive form did.
#[test]
fn member_term_matches_the_recursive_form() {
    let (bounds, storage) = crate::emit::tests::execution();
    let ids = StructuralIds::default();
    let member = nested_members();
    assert_eq!(
        member_term(&ids, &member, &bounds, &storage),
        recursive_member(&ids, &member)
    );
    assert_eq!(
        member_term(
            &ids,
            &MemberTerm::Leaf(reference_leaf(1)),
            &bounds,
            &storage
        ),
        recursive_member(&ids, &MemberTerm::Leaf(reference_leaf(1)))
    );
    for member in [refusing_members(true), refusing_members(false)] {
        let walk = member_term(&ids, &member, &bounds, &storage);
        assert!(walk.is_err());
        assert_eq!(walk, recursive_member(&ids, &member));
    }
}

/// A source member nested 100,000 bindings deep is written on a 512 KiB
/// stack.
#[test]
fn member_term_writes_a_deep_member_on_a_small_stack() {
    let (bounds, storage) = crate::emit::tests::execution();
    on_small_stack(move || {
        let ids = StructuralIds::default();
        let member = (0..DEPTH).fold(MemberTerm::Leaf(reference_leaf(1)), |inner, _| {
            binding(
                "b",
                BindingValue::Aggregate(AggregateTerm {
                    members: vec![inner],
                    temporal_profile: None,
                }),
                None,
            )
        });
        let term = member_term(&ids, &member, &bounds, &storage).expect("a writable member");
        let mut innermost = &term;
        let mut levels = 0;
        while let CheckedTerm::Binding { value, .. } = innermost {
            let CheckedTerm::Aggregate { members, .. } = &**value else {
                break;
            };
            innermost = &members[0];
            levels += 1;
        }
        assert_eq!(levels, DEPTH);
        assert!(matches!(innermost, CheckedTerm::Reference { .. }));
        dismantle(term);
    });
}

fn operand_key(path: Vec<PathSegment>, ordinal: u64) -> NodeKey {
    crate::emit::tests::node_key("operands", path, ordinal)
}

/// The owned direct path of `key`, rebuilt from its borrowed view.
fn owned_segments(key: filament_exact::NodeKeyView<'_>) -> Vec<PathSegment> {
    key.path()
        .map(|segment| match segment {
            filament_exact::PathSegmentView::Text(text) => PathSegment::Text(text.to_owned()),
            filament_exact::PathSegmentView::Node(operand) => {
                PathSegment::Node(crate::emit::tests::node_key(
                    operand.package(),
                    owned_segments(operand),
                    operand.ordinal(),
                ))
            }
        })
        .collect()
}

fn recursive_key_operands(
    key: &NodeKey,
    package: &str,
    operands: &mut BTreeMap<NodeKey, Box<str>>,
) {
    for segment in key.view().path() {
        if let filament_exact::PathSegmentView::Node(view) = segment {
            let operand =
                crate::emit::tests::node_key(view.package(), owned_segments(view), view.ordinal());
            operands
                .entry(operand.clone())
                .or_insert_with(|| package.into());
            recursive_key_operands(&operand, package, operands);
        }
    }
}

#[trace("FR-356-AC-14")]
#[test]
fn key_operands_match_recursive_order_and_preseeded_package_precedence() {
    let (bounds, storage) = crate::emit::tests::execution();
    for depth in 0..6 {
        for repeated in 1..4 {
            let leaf = operand_key(vec![PathSegment::Text("leaf".into())], 0);
            let mut shared = leaf.clone();
            for level in 0..depth {
                shared = operand_key(
                    vec![
                        PathSegment::Text(format!("name-{level}")),
                        PathSegment::Node(shared),
                        PathSegment::Text(level.to_string()),
                        PathSegment::Node(leaf.clone()),
                    ],
                    level,
                );
            }
            let mut path = vec![PathSegment::Text("root".into())];
            path.extend((0..repeated).map(|_| PathSegment::Node(shared.clone())));
            let root = operand_key(path, 9);
            // The preseeded shared key does not imply that its descendants
            // have been collected. Its original package must still win.
            let seed = BTreeMap::from([(shared.clone(), Box::<str>::from("existing"))]);
            let (mut walked, mut reference) = (seed.clone(), seed);
            for package in ["first", "later"] {
                super::super::add_key_operands(&root, package, &mut walked, &bounds, &storage)
                    .expect("the operands collect");
                recursive_key_operands(&root, package, &mut reference);
                assert_eq!(walked, reference);
            }
            assert_eq!(walked.get(&shared).map(AsRef::as_ref), Some("existing"));
            if depth > 0 {
                assert_eq!(walked.get(&leaf).map(AsRef::as_ref), Some("first"));
            }
        }
    }
}

/// Uniform wrappers use Exact's cached chain ordering, so inserting the
/// 100,000 distinct operands costs O(n log n), rather than comparing every
/// descendant on every ordered-map insertion. The root adds mixed text and
/// shared operands without making the chain's wrappers nonuniform.
#[trace("FR-356-AC-14")]
#[test]
fn key_operands_walk_a_deep_mixed_root_and_release_it_on_a_small_stack() {
    let (bounds, storage) = crate::emit::tests::execution();
    on_small_stack(move || {
        let leaf = operand_key(vec![PathSegment::Text("leaf".into())], 0);
        let mut chain = leaf.clone();
        let mut expected = Vec::with_capacity(DEPTH + 1);
        expected.push(leaf.clone());
        for _ in 0..DEPTH {
            chain = operand_key(
                vec![
                    PathSegment::Text("add".into()),
                    PathSegment::Node(chain),
                    PathSegment::Text("type".into()),
                ],
                0,
            );
            expected.push(chain.clone());
        }
        let root = operand_key(
            vec![
                PathSegment::Text("mixed".into()),
                PathSegment::Node(chain.clone()),
                PathSegment::Text("17".into()),
                PathSegment::Node(leaf.clone()),
                PathSegment::Node(chain.clone()),
            ],
            1,
        );
        let cloned = root.clone();
        let mut operands = BTreeMap::from([(chain.clone(), Box::<str>::from("existing"))]);
        super::super::add_key_operands(&root, "component", &mut operands, &bounds, &storage)
                    .expect("the operands collect");
        assert_eq!(operands.len(), DEPTH + 1);
        assert!(expected.iter().all(|key| operands.contains_key(key)));
        assert_eq!(operands.get(&chain).map(AsRef::as_ref), Some("existing"));
        assert_eq!(operands.get(&leaf).map(AsRef::as_ref), Some("component"));
        assert_eq!(
            operands
                .values()
                .filter(|package| &***package == "component")
                .count(),
            DEPTH
        );
        drop(root);
        let mut again = BTreeMap::new();
        super::super::add_key_operands(&cloned, "surviving-owner", &mut again, &bounds, &storage)
                    .expect("the operands collect");
        assert_eq!(again.len(), DEPTH + 1);
        assert!(expected.iter().all(|key| again.contains_key(key)));
        assert!(again
            .values()
            .all(|package| &**package == "surviving-owner"));
        drop((operands, again, cloned, chain, leaf, expected));
    });
}

#[trace("FR-356-AC-14")]
#[test]
fn key_operands_expand_shared_descendants_independently_of_preseeded_entries() {
    let (bounds, storage) = crate::emit::tests::execution();
    let leaf = operand_key(vec![PathSegment::Text("leaf".into())], 0);
    let mut shared = leaf.clone();
    for level in 0..24 {
        shared = operand_key(
            vec![
                PathSegment::Text(level.to_string()),
                PathSegment::Node(shared.clone()),
                PathSegment::Node(shared),
            ],
            0,
        );
    }
    let root = operand_key(vec![PathSegment::Node(shared.clone())], 0);
    let mut operands = BTreeMap::from([(shared.clone(), Box::<str>::from("preseeded"))]);
    super::super::add_key_operands(&root, "component", &mut operands, &bounds, &storage)
                    .expect("the operands collect");
    assert_eq!(operands.len(), 25);
    assert_eq!(operands.get(&shared).map(AsRef::as_ref), Some("preseeded"));
    assert_eq!(operands.get(&leaf).map(AsRef::as_ref), Some("component"));
}
