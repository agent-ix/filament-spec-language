// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stack safety of the emitter's term walks: each reads or rewrites a body
//! term nested to any depth without a native stack frame per level, and
//! agrees with the recursive form it replaced on ordinary terms.

use filament_contract_model::{CheckedNodeId, CheckedSemanticNodeV2, CheckedTerm};
use filament_exact::{NodeKey, PathSegment};
use fsl_semantics::check::wire_id::{StructuralIds, StructuralKeys};
use fsl_semantics::check::{
    AggregateTerm, Binding, BindingValue, GroupMember, GroupTerm, LeafTerm, MemberTerm, NodeRef,
    TupleMember, TupleTerm,
};

use super::super::{
    member_term, rewrite_source_keys_in_clock_place, timed_body_operands, EmitRefusal, GRAPH_V2,
};
use crate::term_scan::deep::{aggregate_chain, binding_chain, dismantle, on_small_stack, DEPTH};

fn key(ordinal: u64) -> NodeKey {
    NodeKey::new("pkg", vec![PathSegment::Text("k".to_owned())], ordinal).expect("a node key")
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
                keys.key(target)
                    .map_err(|_| EmitRefusal::SourceMapInvariant)?,
            ));
        }
        CheckedTerm::Literal { type_id, value, .. } => {
            operands.push(PathSegment::Node(
                keys.key(type_id)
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
        let walk = timed_body_operands(&mut ids.key_reader(), body, &mut walked);
        let reference = recursive_operands(&mut ids.key_reader(), body, &mut recursed);
        assert_eq!(walk, reference);
        assert_eq!(walked, recursed);
    }
    let mut operands = Vec::new();
    assert!(timed_body_operands(&mut ids.key_reader(), &bodies[0], &mut operands).is_ok());
    assert_eq!(operands.len(), 9);
}

/// A literal under 100,000 nested aggregates and bindings contributes its
/// operands on a 512 KiB stack.
#[test]
fn timed_body_operands_walk_a_deep_body_on_a_small_stack() {
    on_small_stack(|| {
        let ids = StructuralIds::default();
        let leaf = CheckedTerm::literal_text(id(&ids, 1), "x");
        let body = aggregate_chain(DEPTH, binding_chain(DEPTH, "b", leaf));
        let mut operands = Vec::new();
        timed_body_operands(&mut ids.key_reader(), &body, &mut operands)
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
    let package = super::source_objects::fixture_s_package();
    let source_keys = super::super::SourceDeclarationKeys::from_graph(package.graph())
        .expect("actual checked source-owner declarations");
    let ids = StructuralIds::default();
    let mut node = clock_place(rows(&ids));
    let mut recursed = rows(&ids);
    let walk = rewrite_source_keys_in_clock_place(&mut node, &source_keys);
    let reference = recursive_rewrite(&mut recursed, &source_keys, None, None);
    assert_eq!(walk, reference);
    assert_eq!(node.body, recursed);
}

/// A text literal under 100,000 nested aggregates and bindings is rewritten
/// on a 512 KiB stack.
#[test]
fn clock_place_rewrite_walks_a_deep_body_on_a_small_stack() {
    let package = super::source_objects::fixture_s_package();
    let source_keys = super::super::SourceDeclarationKeys::from_graph(package.graph())
        .expect("actual checked source-owner declarations");
    on_small_stack(move || {
        let ids = StructuralIds::default();
        let leaf = CheckedTerm::literal_text(id(&ids, 1), "x");
        let mut node = clock_place(aggregate_chain(DEPTH, binding_chain(DEPTH, "b", leaf)));
        rewrite_source_keys_in_clock_place(&mut node, &source_keys).expect("a rewritable body");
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
    use super::super::{admitted_id, group_term, leaf_term, tuple_term};
    Ok(match member {
        MemberTerm::Leaf(leaf) => leaf_term(ids, leaf)?,
        MemberTerm::Group(group) => group_term(ids, group)?,
        MemberTerm::Binding(binding) => {
            let value = match &binding.value {
                BindingValue::Leaf(leaf) => leaf_term(ids, leaf)?,
                BindingValue::Group(group) => group_term(ids, group)?,
                BindingValue::Tuple(tuple) => tuple_term(ids, tuple)?,
                BindingValue::Aggregate(aggregate) => CheckedTerm::aggregate(
                    aggregate
                        .members
                        .iter()
                        .map(|value| recursive_member(ids, value))
                        .collect::<Result<_, _>>()?,
                ),
                BindingValue::ExecutionPoint(_) => unreachable!("not built here"),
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

/// The fold builds an ordinary member term as the recursive form did.
#[test]
fn member_term_matches_the_recursive_form() {
    let ids = StructuralIds::default();
    let member = nested_members();
    assert_eq!(member_term(&ids, &member), recursive_member(&ids, &member));
    assert_eq!(
        member_term(&ids, &MemberTerm::Leaf(reference_leaf(1))),
        recursive_member(&ids, &MemberTerm::Leaf(reference_leaf(1)))
    );
}

/// A source member nested 100,000 bindings deep is written on a 512 KiB
/// stack. `MemberTerm` belongs to `fsl-semantics`, whose drop recurses, so
/// the test leaks the source term.
#[test]
fn member_term_writes_a_deep_member_on_a_small_stack() {
    on_small_stack(|| {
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
        let term = member_term(&ids, &member).expect("a writable member");
        assert!(matches!(term, CheckedTerm::Binding { .. }));
        dismantle(term);
        std::mem::forget(member);
    });
}
