// SPDX-License-Identifier: AGPL-3.0-or-later
//! Writer-side construction of timed-model nodes from source declarations.

use super::*;
use alloc::{format, vec, vec::Vec};
use filament_contract_model::{
    CheckedDeclaration, CheckedNodeId, CheckedNodeOwner, CheckedNodePathSegment, CheckedOccurrence,
    CheckedOccurrenceRole, CheckedSemanticNodeV2, CheckedTerm, TimedModelForm,
};
use fsl_package_read::{
    CheckedClockPlace, CheckedConstraintTarget, CheckedGuardQuantifier, CheckedResetTarget,
    CheckedTimeSource, CheckedTimeSourceKind, ClockConstraintNode, ClockGuardNode, ClockPathStep,
    ClockResetNode, TimeInvariantNode, TimedLiteralTypes, TimedModelError, TimedModelNodes,
    TimedNodeMetadata, UrgencyNode,
};
use ix_trace_rs::implements;

#[implements("FR-850-AC-18")]
pub(crate) fn from_checked_time_source(
    source: &fsl_semantics::source::ModelTimeSource,
    source_id: CheckedNodeId,
    root_id: CheckedNodeId,
    owner: CheckedNodeOwner,
    text_type: CheckedNodeId,
    rational_type: CheckedNodeId,
    admission: Admission<'_>,
) -> Result<TimedModelNodes, EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let model = checked_id(&source.model_node);
    let source_metadata = TimedNodeMetadata {
        node_id: source_id.clone(),
        schema_version: "filament.checked-semantic-graph/v2".into(),
        semantic_type: source_id,
        dependencies: Vec::new(),
        occurrences: vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Expression,
            ordinal: 0,
        }],
        recursion_group: None,
        declaration: None,
        owner: None,
    };
    let (kind, model_ref, operation, period, period_type) = match &source.source {
        filament_checked::model::temporal::TimeSourceKind::Dense => {
            (CheckedTimeSourceKind::Dense, None, None, None, None)
        }
        filament_checked::model::temporal::TimeSourceKind::Tick { period, .. } => (
            CheckedTimeSourceKind::Tick,
            Some(model.clone()),
            Some(checked_id(source.tick_operation_anchor.as_ref().ok_or(
                EmitRefusal::TimedModelWriterInvariant(
                    "checked tick source has no operation anchor",
                ),
            )?)),
            Some(format!(
                "{}/{}",
                period
                    .numerator()
                    .to_decimal_text(bounds, storage)?
                    .as_str(),
                period
                    .denominator()
                    .to_decimal_text(bounds, storage)?
                    .as_str()
            )),
            Some(rational_type),
        ),
    };
    let timed_source = CheckedTimeSource {
        metadata: source_metadata,
        kind,
        unit: checked_id(&source.unit_node),
        model: model_ref,
        operation,
        period,
        period_type,
    };
    let qualified_name = root_id
        .path
        .iter()
        .map(|segment| match segment {
            CheckedNodePathSegment::Name(name) => Ok(Box::<str>::from(name.as_ref())),
            _ => Err(EmitRefusal::TimedModelWriterInvariant(
                "a declared timed root must have a name path",
            )),
        })
        .collect::<Result<_, _>>()?;
    let root_metadata = TimedNodeMetadata {
        node_id: root_id.clone(),
        schema_version: "filament.checked-semantic-graph/v2".into(),
        semantic_type: root_id,
        dependencies: Vec::new(),
        occurrences: vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Declaration,
            ordinal: 0,
        }],
        recursion_group: None,
        declaration: Some(CheckedDeclaration { qualified_name }),
        owner: Some(owner),
    };
    Ok(TimedModelNodes {
        metadata: root_metadata,
        model: model.clone(),
        time_dimension: checked_id(&source.time_dimension),
        source: timed_source,
        clock_places: Vec::new(),
        resets: Vec::new(),
        guards: Vec::new(),
        invariants: Vec::new(),
        urgencies: Vec::new(),
        constraints: Vec::new(),
        literal_types: TimedLiteralTypes {
            text: text_type,
            integer: None,
        },
    })
}

pub(super) fn is_root(node: &CheckedSemanticNodeV2) -> bool {
    node.node_tag.as_ref() == CheckedNodeTag::TimedModel.as_wire()
        && node.semantic_form.as_ref() == TimedModelForm::Model.as_wire()
}

pub(super) fn check_repeated_node(
    first: &CheckedSemanticNodeV2,
    second: &CheckedSemanticNodeV2,
) -> Result<(), EmitRefusal> {
    if is_root(first) || is_root(second) {
        return Err(duplicate_root(first, second));
    }
    // Equal auxiliary declarations share one node (FR-322).
    if first != second {
        return Err(EmitRefusal::TimedModelNodeSetMismatch);
    }
    Ok(())
}

fn root_binding(node: &CheckedSemanticNodeV2) -> Option<&CheckedNodeId> {
    if !is_root(node) {
        return None;
    }
    let CheckedTerm::Aggregate { members, .. } = &node.body else {
        return None;
    };
    let CheckedTerm::Binding { value, .. } = members.first()? else {
        return None;
    };
    let CheckedTerm::Reference { target } = value.as_ref() else {
        return None;
    };
    Some(target)
}

#[implements("FR-850-AC-18")]
pub(super) fn duplicate_root(
    first: &CheckedSemanticNodeV2,
    second: &CheckedSemanticNodeV2,
) -> EmitRefusal {
    fn binding(node: &CheckedSemanticNodeV2) -> Box<CheckedNodeId> {
        Box::new(root_binding(node).unwrap_or(&node.node_id).clone())
    }

    EmitRefusal::DuplicateTimedRoot {
        first: binding(first),
        second: binding(second),
    }
}

pub(crate) fn write_nodes(
    model: &TimedModelNodes,
) -> Result<Vec<CheckedSemanticNodeV2>, TimedModelError> {
    let types = &model.literal_types;
    let mut nodes = Vec::with_capacity(
        2 + model.clock_places.len()
            + model.resets.len()
            + model.guards.len()
            + model.invariants.len()
            + model.urgencies.len()
            + model.constraints.len(),
    );
    nodes.push(write_source(&model.source, types));
    for place in &model.clock_places {
        nodes.push(write_place(place, types)?);
    }
    nodes.extend(model.resets.iter().map(|reset| write_reset(reset, types)));
    nodes.extend(model.guards.iter().map(|guard| write_guard(guard, types)));
    nodes.extend(model.invariants.iter().map(write_invariant));
    nodes.extend(
        model
            .urgencies
            .iter()
            .map(|urgency| write_urgency(urgency, types)),
    );
    nodes.extend(
        model
            .constraints
            .iter()
            .map(|constraint| write_constraint(constraint, types)),
    );
    nodes.push(write_root(model));
    Ok(nodes)
}

fn checked_id(key: impl std::borrow::Borrow<filament_exact::NodeKey>) -> CheckedNodeId {
    crate::wire_id::structural_id(key.borrow())
}

fn metadata_node(
    metadata: &TimedNodeMetadata,
    form: TimedModelForm,
    body: CheckedTerm,
) -> CheckedSemanticNodeV2 {
    CheckedSemanticNodeV2 {
        owner_model: None,
        check_mode: None,
        node_id: metadata.node_id.clone(),
        schema_version: metadata.schema_version.as_ref().into(),
        node_tag: CheckedNodeTag::TimedModel.as_wire().into(),
        semantic_form: form.as_wire().into(),
        semantic_type: metadata.semantic_type.clone(),
        dependencies: metadata.dependencies.clone(),
        occurrences: metadata.occurrences.clone(),
        recursion_group: metadata.recursion_group.as_deref().map(Into::into),
        declaration: metadata.declaration.clone(),
        owner: metadata.owner.clone(),
        body,
    }
}

fn write_source(source: &CheckedTimeSource, types: &TimedLiteralTypes) -> CheckedSemanticNodeV2 {
    let mut fields = vec![
        binding_term("kind", text_literal(&types.text, source.kind.as_wire())),
        binding_term("unit", reference_term(&source.unit)),
    ];
    if let (Some(model), Some(operation), Some(period), Some(period_type)) = (
        &source.model,
        &source.operation,
        &source.period,
        &source.period_type,
    ) {
        fields.extend([
            binding_term("model", reference_term(model)),
            binding_term("operation", reference_term(operation)),
            binding_term(
                "period",
                CheckedTerm::literal_rational(period_type.clone(), period.as_str()),
            ),
        ]);
    }
    metadata_node(
        &source.metadata,
        TimedModelForm::Source,
        aggregate_term(fields),
    )
}

fn write_place(
    place: &CheckedClockPlace,
    types: &TimedLiteralTypes,
) -> Result<CheckedSemanticNodeV2, TimedModelError> {
    let path = place
        .path
        .iter()
        .map(|step| -> Result<CheckedTerm, TimedModelError> {
            Ok(match step {
                ClockPathStep::Field(name) => aggregate_term(vec![
                    binding_term("kind", text_literal(&types.text, "field")),
                    binding_term("name", text_literal(&types.text, name)),
                ]),
                ClockPathStep::Tuple(index) => aggregate_term(vec![
                    binding_term("kind", text_literal(&types.text, "tuple")),
                    binding_term("index", integer_literal(types, *index)?),
                ]),
                ClockPathStep::Union(case) => aggregate_term(vec![
                    binding_term("kind", text_literal(&types.text, "union")),
                    binding_term("case", text_literal(&types.text, case)),
                ]),
                ClockPathStep::Slot {
                    collection,
                    selector,
                    minimum,
                    maximum,
                } => {
                    let selector = reference_term(selector);
                    let maximum = match maximum {
                        Some(value) => integer_literal(types, *value)?,
                        None => text_literal(&types.text, "unbounded"),
                    };
                    aggregate_term(vec![
                        binding_term("kind", text_literal(&types.text, "slot")),
                        binding_term("collection", text_literal(&types.text, collection)),
                        binding_term("selector", selector),
                        binding_term("minimum", integer_literal(types, *minimum)?),
                        binding_term("maximum", maximum),
                    ])
                }
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let resolved_path = place
        .resolved_path
        .iter()
        .map(|step| -> Result<CheckedTerm, TimedModelError> {
            Ok(aggregate_term(vec![
                binding_term("path_step", integer_literal(types, step.path_step)?),
                binding_term(
                    "declaring_type",
                    text_literal(&types.text, &step.declaring_type),
                ),
                binding_term(
                    "member_identity",
                    text_literal(&types.text, &step.member_identity),
                ),
                binding_term("member_type", text_literal(&types.text, &step.member_type)),
                binding_term(
                    "collection_kind",
                    text_literal(&types.text, &step.collection_kind),
                ),
                binding_term("minimum", text_literal(&types.text, &step.minimum)),
                binding_term("maximum", text_literal(&types.text, &step.maximum)),
            ]))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(metadata_node(
        &place.metadata,
        TimedModelForm::Place,
        aggregate_term(vec![
            binding_term("model", reference_term(&place.model)),
            binding_term("path", aggregate_term(path)),
            binding_term("resolved_path", aggregate_term(resolved_path)),
        ]),
    ))
}

fn write_reset(reset: &ClockResetNode, types: &TimedLiteralTypes) -> CheckedSemanticNodeV2 {
    let value = binding_term(
        "value",
        CheckedTerm::literal_quantity(reset.value_type.clone(), reset.value.as_str()),
    );
    let operation = binding_term("operation", reference_term(&reset.operation));
    let members = match &reset.target {
        CheckedResetTarget::Place {
            place,
            owner,
            slots,
            binders,
            condition,
        } => vec![
            binding_term("kind", text_literal(&types.text, "place")),
            operation,
            binding_term("place", reference_term(place)),
            binding_term("owner", reference_term(owner)),
            binding_term("slots", reference_terms(slots)),
            binding_term("binders", reference_terms(binders)),
            binding_term("condition", reference_term(condition)),
            value,
        ]
        .into_iter()
        .chain(point_anchor_term(reset.point_anchor.as_ref()))
        .collect(),
        CheckedResetTarget::Parameter { parameter } => vec![
            binding_term("kind", text_literal(&types.text, "parameter")),
            operation,
            binding_term("parameter", text_literal(&types.text, parameter)),
            value,
        ]
        .into_iter()
        .chain(point_anchor_term(reset.point_anchor.as_ref()))
        .collect(),
    };
    metadata_node(
        &reset.metadata,
        TimedModelForm::Reset,
        aggregate_term(members),
    )
}

#[implements("FSpec-FR-322-AC-568", "FSpec-FR-322-AC-570")]
fn write_guard(guard: &ClockGuardNode, types: &TimedLiteralTypes) -> CheckedSemanticNodeV2 {
    let parts = write_guard_parts(&guard.parts, types);
    metadata_node(
        &guard.metadata,
        TimedModelForm::Guard,
        aggregate_term(
            [
                binding_term("operation", reference_term(&guard.operation)),
                binding_term("parts", aggregate_term(parts)),
            ]
            .into_iter()
            .chain(point_anchor_term(guard.point_anchor.as_ref()))
            .collect(),
        ),
    )
}

#[implements("FSpec-FR-322-AC-568", "FSpec-FR-322-AC-570", "FR-356-AC-14")]
fn write_guard_parts(
    parts: &[fsl_package_read::CheckedGuardPart],
    types: &TimedLiteralTypes,
) -> Vec<CheckedTerm> {
    enum Frame<'a> {
        Enter(&'a fsl_package_read::CheckedGuardPart),
        Finish(&'a fsl_package_read::CheckedGuardPart),
    }
    let mut pending: Vec<_> = parts.iter().rev().map(Frame::Enter).collect();
    let mut built = Vec::new();
    while let Some(frame) = pending.pop() {
        let part = match frame {
            Frame::Enter(part) => {
                pending.push(Frame::Finish(part));
                pending.extend(
                    part.families
                        .iter()
                        .rev()
                        .flat_map(|family| family.parts.iter().rev())
                        .map(Frame::Enter),
                );
                continue;
            }
            Frame::Finish(part) => part,
        };
        let count = part
            .families
            .iter()
            .map(|family| family.parts.len())
            .sum::<usize>();
        let children = built.split_off(built.len() - count);
        let mut children = children.into_iter();
        let families = (!part.families.is_empty()).then(|| {
            binding_term(
                "families",
                aggregate_term(
                    part.families
                        .iter()
                        .map(|family| {
                            aggregate_term(vec![
                                binding_term("domain", reference_term(&family.domain)),
                                binding_term("binders", reference_terms(&family.binders)),
                                binding_term(
                                    "quantifier",
                                    text_literal(
                                        &types.text,
                                        match family.quantifier {
                                            CheckedGuardQuantifier::Each => "each",
                                            CheckedGuardQuantifier::Some => "some",
                                        },
                                    ),
                                ),
                                binding_term(
                                    "parts",
                                    aggregate_term(
                                        children.by_ref().take(family.parts.len()).collect(),
                                    ),
                                ),
                            ])
                        })
                        .collect(),
                ),
            )
        });
        let binders = (!part.binders.is_empty())
            .then(|| binding_term("binders", reference_terms(&part.binders)));
        let quantifier = part.quantifier.map(|quantifier| {
            let spelling = match quantifier {
                CheckedGuardQuantifier::Each => "each",
                CheckedGuardQuantifier::Some => "some",
            };
            binding_term("quantifier", text_literal(&types.text, spelling))
        });
        let part_term = aggregate_term(
            std::iter::once(binding_term("predicate", reference_term(&part.predicate)))
                .chain(binders)
                .chain(quantifier)
                .chain(families)
                .chain(part.constraints.iter().map(reference_term))
                .collect(),
        );
        built.push(part_term);
    }
    built
}

/// FSpec FR-322-AC-454: the final `point_anchor` binding of a point-bound
/// `clock_guard` or `clock_reset`, none for a point-free one.
fn point_anchor_term(anchor: Option<&CheckedNodeId>) -> Option<CheckedTerm> {
    anchor.map(|anchor| binding_term("point_anchor", reference_term(anchor)))
}

fn write_invariant(invariant: &TimeInvariantNode) -> CheckedSemanticNodeV2 {
    let binders = (!invariant.binders.is_empty())
        .then(|| binding_term("binders", reference_terms(&invariant.binders)));
    metadata_node(
        &invariant.metadata,
        TimedModelForm::Invariant,
        aggregate_term(
            std::iter::once(binding_term(
                "predicate",
                reference_term(&invariant.predicate),
            ))
            .chain(binders)
            .chain(std::iter::once(binding_term(
                "bounds",
                reference_terms(&invariant.bounds),
            )))
            .collect(),
        ),
    )
}

fn write_urgency(urgency: &UrgencyNode, types: &TimedLiteralTypes) -> CheckedSemanticNodeV2 {
    match urgency {
        UrgencyNode::When {
            metadata,
            predicate,
        } => metadata_node(
            metadata,
            TimedModelForm::Urgency,
            aggregate_term(vec![
                binding_term("kind", text_literal(&types.text, "when")),
                binding_term("predicate", reference_term(predicate)),
            ]),
        ),
        UrgencyNode::Operation {
            metadata,
            model,
            operation_name,
        } => metadata_node(
            metadata,
            TimedModelForm::Urgency,
            aggregate_term(vec![
                binding_term("kind", text_literal(&types.text, "operation")),
                binding_term("model", reference_term(model)),
                binding_term("operation_name", text_literal(&types.text, operation_name)),
            ]),
        ),
    }
}

fn write_constraint(
    constraint: &ClockConstraintNode,
    types: &TimedLiteralTypes,
) -> CheckedSemanticNodeV2 {
    let tail = [
        binding_term(
            "comparison",
            text_literal(&types.text, constraint.comparison.as_wire()),
        ),
        binding_term(
            "bound",
            CheckedTerm::literal_quantity(constraint.bound_type.clone(), constraint.bound.as_str()),
        ),
    ];
    let head = match &constraint.target {
        CheckedConstraintTarget::Place {
            place,
            owner,
            slots,
        } => vec![
            binding_term("kind", text_literal(&types.text, "place")),
            binding_term("place", reference_term(place)),
            binding_term("owner", reference_term(owner)),
            binding_term("slots", reference_terms(slots)),
        ],
        CheckedConstraintTarget::Parameter {
            operation,
            parameter,
        } => vec![
            binding_term("kind", text_literal(&types.text, "parameter")),
            binding_term("operation", reference_term(operation)),
            binding_term("parameter", text_literal(&types.text, parameter)),
        ],
    };
    metadata_node(
        &constraint.metadata,
        TimedModelForm::Constraint,
        aggregate_term(head.into_iter().chain(tail).collect()),
    )
}

fn write_root(model: &TimedModelNodes) -> CheckedSemanticNodeV2 {
    let references =
        |ids: Vec<&CheckedNodeId>| aggregate_term(ids.into_iter().map(reference_term).collect());
    metadata_node(
        &model.metadata,
        TimedModelForm::Model,
        aggregate_term(vec![
            binding_term("model", reference_term(&model.model)),
            binding_term("time_dimension", reference_term(&model.time_dimension)),
            binding_term("source", reference_term(&model.source.metadata.node_id)),
            binding_term(
                "clock_places",
                references(
                    model
                        .clock_places
                        .iter()
                        .map(|place| &place.metadata.node_id)
                        .collect(),
                ),
            ),
            binding_term(
                "resets",
                references(
                    model
                        .resets
                        .iter()
                        .map(|reset| &reset.metadata.node_id)
                        .collect(),
                ),
            ),
            binding_term(
                "guards",
                references(
                    model
                        .guards
                        .iter()
                        .map(|guard| &guard.metadata.node_id)
                        .collect(),
                ),
            ),
            binding_term(
                "invariants",
                references(
                    model
                        .invariants
                        .iter()
                        .map(|item| &item.metadata.node_id)
                        .collect(),
                ),
            ),
            binding_term(
                "urgencies",
                references(
                    model
                        .urgencies
                        .iter()
                        .map(urgency_metadata)
                        .map(|metadata| &metadata.node_id)
                        .collect(),
                ),
            ),
            binding_term(
                "constraints",
                references(
                    model
                        .constraints
                        .iter()
                        .map(|constraint| &constraint.metadata.node_id)
                        .collect(),
                ),
            ),
        ]),
    )
}

fn urgency_metadata(urgency: &UrgencyNode) -> &TimedNodeMetadata {
    match urgency {
        UrgencyNode::When { metadata, .. } | UrgencyNode::Operation { metadata, .. } => metadata,
    }
}

fn reference_term(id: &CheckedNodeId) -> CheckedTerm {
    CheckedTerm::reference(id.clone())
}

fn reference_terms(ids: &[CheckedNodeId]) -> CheckedTerm {
    aggregate_term(ids.iter().map(reference_term).collect())
}

fn binding_term(name: &str, value: CheckedTerm) -> CheckedTerm {
    CheckedTerm::binding(name, value)
}

fn aggregate_term(members: Vec<CheckedTerm>) -> CheckedTerm {
    CheckedTerm::aggregate(members)
}

fn text_literal(type_id: &CheckedNodeId, value: &str) -> CheckedTerm {
    CheckedTerm::literal_text(type_id.clone(), value)
}

fn integer_literal(types: &TimedLiteralTypes, value: u64) -> Result<CheckedTerm, TimedModelError> {
    let type_id = types
        .integer
        .as_ref()
        .ok_or(TimedModelError::TimedModelNeedsAnIntegerLiteralTypeToWriteThisClockPath)?;
    Ok(CheckedTerm::literal_integer(type_id.clone(), value))
}

#[cfg(test)]
mod family_tests {
    use super::*;
    use fsl_package_read::{CheckedGuardFamily, CheckedGuardPart};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-322-AC-570")]
    fn guard_families_legacy_keys_use_the_unchanged_flat_helper() {
        let (bounds, storage) = crate::emit::tests::execution();
        use fsl_package_read::internal::test_support::reader_fixtures::{
            admitted_fixture_bytes, admitted_guard_family_witness,
        };
        let original = admitted_guard_family_witness().unwrap();
        let models = TimedModelNodes::from_admitted(&original, &bounds, &storage).unwrap();
        let emitted =
            super::super::emit_timed_models(&original, &models, EmitLimits::fixture()).unwrap();
        let admitted = admitted_fixture_bytes(
            "fixtures/positive-guard-families.json",
            emitted.package().bytes(),
        )
        .unwrap();
        let ids = StructuralIds::default();
        let mut nodes = admitted.resolved_graph().nodes.clone();
        let mut source_map = admitted.source_map().to_vec();
        super::super::read_index_segments(
            &ids,
            &mut nodes,
            &mut source_map,
            &mut NoopEmitProbe,
            &bounds,
            &storage,
        )
        .unwrap();
        let mut keys = ids.key_reader();
        for index in [47, 86] {
            let node = &nodes[index];
            let body = serde_json::to_value(&node.body).unwrap();
            assert_eq!(
                body["members"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|m| m["name"].as_str().unwrap())
                    .collect::<Vec<_>>(),
                ["operation", "parts"]
            );
            for part in body["members"][1]["value"]["members"].as_array().unwrap() {
                let members = part["members"].as_array().unwrap();
                assert_eq!(members[0]["name"], "predicate");
                assert!(members[1..]
                    .iter()
                    .all(|member| member["term"] == "reference"));
            }
            let mut operands = Vec::new();
            super::super::timed_body_operands(
                &mut keys,
                &node.body,
                &mut operands,
                &bounds,
                &storage,
            )
            .unwrap();
            let expected = fsl_semantics::check::derived_node_key(
                &node.node_id.package,
                NodeTag::TimedModel,
                "clock_guard",
                operands,
                fsl_semantics::check::timed_node_ordinal("clock_guard", node.node_id.ordinal),
                &bounds,
                &storage,
            )
            .unwrap();
            assert_eq!(
                keys.key(&node.node_id, &bounds, &storage).unwrap(),
                expected
            );
        }
    }

    #[test]
    #[trace("FSpec-FR-322-AC-570")]
    fn guard_families_mixed_outer_parts_have_one_prefix_and_ordered_atomic_suffix() {
        let (bounds, storage) = crate::emit::tests::execution();
        use fsl_package_read::internal::test_support::reader_fixtures::admitted_guard_family_witness;
        let admitted = admitted_guard_family_witness().unwrap();
        let id = |name: &str| CheckedNodeId {
            package: "p".into(),
            path: vec![filament_contract_model::CheckedNodePathSegment::Name(
                name.into(),
            )],
            ordinal: 0,
        };
        let op = id("operation");
        let p0 = id("predicate0");
        let p1 = id("predicate1");
        let c0 = id("constraint0");
        let c1 = id("constraint1");
        let domain = id("domain");
        let binder = id("selector");
        let child = id("child");
        let anchor = id("anchor");
        let types = TimedLiteralTypes {
            text: id("text"),
            integer: None,
        };
        for family_outer in [0usize, 1] {
            let atomic_outer = 1 - family_outer;
            let mut parts: Vec<_> = [(p0.clone(), c0.clone()), (p1.clone(), c1.clone())]
                .into_iter()
                .map(|(predicate, constraint)| CheckedGuardPart {
                    predicate,
                    binders: Vec::new(),
                    quantifier: None,
                    families: Vec::new(),
                    constraints: vec![constraint],
                })
                .collect();
            parts[atomic_outer].binders = vec![binder.clone()];
            parts[atomic_outer].quantifier = Some(CheckedGuardQuantifier::Some);
            parts[family_outer].families = vec![CheckedGuardFamily {
                domain: domain.clone(),
                binders: vec![binder.clone()],
                quantifier: CheckedGuardQuantifier::Each,
                parts: vec![CheckedGuardPart {
                    predicate: child.clone(),
                    binders: Vec::new(),
                    quantifier: None,
                    families: Vec::new(),
                    constraints: Vec::new(),
                }],
            }];
            let mut node = admitted.resolved_graph().nodes[94].clone();
            node.node_id = id("unrelated-original-key");
            node.body = aggregate_term(vec![
                binding_term("operation", reference_term(&op)),
                binding_term("parts", aggregate_term(write_guard_parts(&parts, &types))),
                binding_term("point_anchor", reference_term(&anchor)),
            ]);
            let ids = StructuralIds::default();
            let mut keys = ids.key_reader();
            let word = |s: &str| PathSegment::Text(s.to_owned());
            let operand = |id: &CheckedNodeId| {
                PathSegment::Node(ids.key_reader().key(id, &bounds, &storage).unwrap())
            };
            let expected = fsl_semantics::check::derived_node_key(
                "p",
                NodeTag::TimedModel,
                "clock_guard",
                vec![
                    word("operation"),
                    operand(&op),
                    word("parts"),
                    word("predicate"),
                    operand(&p0),
                    operand(&c0),
                    operand(&p1),
                    operand(&c1),
                    word("point_anchor"),
                    operand(&anchor),
                    word("quantifier"),
                    word(&atomic_outer.to_string()),
                    word("some"),
                    word("families"),
                    word("part"),
                    word(&family_outer.to_string()),
                    word("family"),
                    word("0"),
                    word("domain"),
                    operand(&domain),
                    word("binders"),
                    operand(&binder),
                    word("quantifier"),
                    word("each"),
                    word("parts"),
                    word("part"),
                    word("0"),
                    word("predicate"),
                    operand(&child),
                    word("constraints"),
                    word("end_part"),
                    word("end_family"),
                ],
                fsl_semantics::check::timed_node_ordinal("clock_guard", 0),
                &bounds,
                &storage,
            )
            .unwrap();
            let actual =
                super::super::timed_model_node_id(&ids, &mut keys, &node, &bounds, &storage)
                    .unwrap();
            assert_eq!(keys.key(&actual, &bounds, &storage).unwrap(), expected);
        }
    }

    #[test]
    #[trace("FR-356-AC-14", "FSpec-FR-322-AC-570")]
    fn guard_families_deep_writer_and_identity_use_heap_walks() {
        let (bounds, storage) = crate::emit::tests::execution();
        std::thread::Builder::new().stack_size(512 * 1024).spawn(move || {
            let node = CheckedNodeId { package: "p".into(), path: vec![filament_contract_model::CheckedNodePathSegment::Name("n".into())], ordinal: 0 };
            let make = |families| CheckedGuardPart { predicate: node.clone(), binders: Vec::new(), quantifier: None, families, constraints: Vec::new() };
            let mut part = make(Vec::new());
            for _ in 0..100_000 {
                part = make(vec![CheckedGuardFamily { domain: node.clone(), binders: vec![node.clone()], quantifier: CheckedGuardQuantifier::Each, parts: vec![part] }]);
            }
            let types = TimedLiteralTypes { text: node.clone(), integer: None };
            let parts = write_guard_parts(&[part], &types);
            let body = aggregate_term(vec![binding_term("operation", reference_term(&node)), binding_term("parts", aggregate_term(parts))]);
            let ids = StructuralIds::default();
            let mut keys = ids.key_reader();
            let mut operands = Vec::new();
            assert!(super::super::scoped_guard_operands(&mut keys, &body, &mut operands, &bounds, &storage).unwrap());
            let text = |value: &str| PathSegment::Text(value.to_owned());
            let node_key = ids.key_reader().key(&node, &bounds, &storage).unwrap();
            let reference = || PathSegment::Node(node_key.clone());
            let mut expected = vec![text("operation"), reference(), text("parts"), text("predicate"), reference(), text("families"), text("part"), text("0")];
            for depth in 0..100_000 {
                expected.extend([text("family"), text("0"), text("domain"), reference(), text("binders"), reference(), text("quantifier"), text("each"), text("parts"), text("part"), text("0"), text("predicate"), reference(), text("constraints")]);
                if depth != 99_999 { expected.push(text("families")); }
            }
            for _ in 0..100_000 { expected.extend([text("end_part"), text("end_family")]); }
            assert_eq!(operands, expected, "complete deep key operands, including every index and terminator");
            assert_eq!(operands.iter().filter(|segment| matches!(segment, PathSegment::Text(value) if value == "end_family")).count(), 100_000);
            assert_eq!(operands.iter().filter(|segment| matches!(segment, PathSegment::Text(value) if value == "end_part")).count(), 100_000);
            crate::term_scan::deep::dismantle(body);
        }).unwrap().join().unwrap();
    }
}
