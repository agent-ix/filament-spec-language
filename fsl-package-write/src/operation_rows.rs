// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-496 and FR-576: the `operation_effects` and `operation_bodies` carriers,
//! written from the checker's operation facts. Rows and entries order by
//! structural id, which is why the ordering is here and not in the checker.

use std::collections::{BTreeSet, HashMap};

use crate::wire_id::structural_id;
use filament_contract_model::{
    CheckedFieldScope, CheckedFrameModification, CheckedNodeId, CheckedOperationEffect,
    CheckedOperationEffectOrigin, CheckedOperationEffectProvenance, CheckedOperationEffectRow,
    CheckedScopedDeletion, CheckedSemanticNodeV2, OperationBody, OperationBodyRow,
};
use filament_exact::NodeKey;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{FrameDeclaredIn, FrameWrite, OperationFrameFact};
use ix_trace_rs::implements;

/// The source-object identity row for an operation this type declares itself.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-610-AC-10", "FSpec-FR-322-AC-687")]
pub(crate) fn source_operation_declaration_row(
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    declaring: &NodeKey,
    source_identity: &str,
    operation: &fsl_semantics::model::domain_package::OperationMemberRecord,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_contract_model::SelectedSourceObjectOperation, fsl_package_base::EmitRefusal> {
    use filament_contract_model::SelectedSourceObjectMember;
    use fsl_package_base::EmitRefusal;
    let operation_name = operation
        .key
        .node
        .strip_prefix(&format!("{}/", operation.owner.node))
        .filter(|name| !name.is_empty() && !name.contains('/'))
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
    let identity: Box<str> = format!("{source_identity}::{operation_name}").into();
    let query = operation.result.is_some() && operation.effect.is_empty();
    let parameter_prefix = format!("{}/", operation.key.node);
    let clock_parameters = operation
        .parameters
        .iter()
        .filter(|parameter| {
            parameter.value_type == fsl_semantics::model::domain_package::ValueTypeRef::Clock
        })
        .map(|parameter| {
            parameter
                .key
                .node
                .strip_prefix(&parameter_prefix)
                .filter(|name| !name.is_empty() && !name.contains('/'))
                .map(Box::<str>::from)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
        })
        .collect::<Result<Vec<_>, _>>()?;
    // FSpec FR-610 "Identity rows": a data entry for a parameter whose
    // type has a node, a clock entry (the type's rendering) for one
    // whose type has none.
    let parameters = operation
        .parameters
        .iter()
        .map(|parameter| {
            let name = parameter
                .key
                .node
                .strip_prefix(&parameter_prefix)
                .filter(|name| !name.is_empty() && !name.contains('/'))
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let declared = graph
                .source_parameter_node(declaring, operation_name, name)
                .and_then(|key| emitted.get(key));
            let node = match (declared, parameter.value_type.as_package()) {
                (Some(node), _) => Some(node),
                (None, Some(key)) => emitted.get(&fsl_semantics::model::key::object_type_node_key(
                    key, bounds, storage,
                )?),
                (None, None) => None,
            };
            Ok(match node {
                Some(node) => SelectedSourceObjectMember::data(
                    name,
                    node.clone(),
                    parameter.presence == filament_exact::Presence::Optional,
                ),
                None => {
                    let collections = collection_layers(&parameter.multiplicity);
                    let element = parameter.value_type.identity(bounds, storage)?;
                    let rendering = match collections.first() {
                        Some(layer) => {
                            let wrapper =
                                crate::read::source_model_read::collection_wrapper(&layer.kind)
                                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
                            // The wrapper encloses the element's spelling, and the
                            // `resolved:` marker leads the whole rendering.
                            match element.strip_prefix("resolved:") {
                                Some(element) => {
                                    format!("resolved:{wrapper}<{element}>")
                                }
                                None => format!("{wrapper}<{element}>"),
                            }
                        }
                        None => element,
                    };
                    let mut member = SelectedSourceObjectMember::clock(name, rendering);
                    member.collections = collections;
                    member
                }
            })
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    Ok(filament_contract_model::SelectedSourceObjectOperation {
        identity,
        query,
        clock_parameters,
        parameters,
        result: Some(
            operation
                .result
                .as_ref()
                .map(|_| {
                    source_operation_result(graph, emitted, declaring, operation_name, operation)
                })
                .transpose()?,
        ),
    })
}

#[implements("FSpec-FR-610-AC-10", "FSpec-FR-322-AC-687")]
fn source_operation_result(
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    declaring: &NodeKey,
    name: &str,
    operation: &fsl_semantics::model::domain_package::OperationMemberRecord,
) -> Result<filament_contract_model::SelectedSourceObjectMember, fsl_package_base::EmitRefusal> {
    use filament_contract_model::{SelectedClockCollectionLayer, SelectedSourceObjectMember};
    if let Some(clock) = graph.source_operation_clock_result(&operation.key) {
        let mut member = SelectedSourceObjectMember::clock("result", clock.member_type.as_str());
        member.optional = clock.optional;
        member.collections = clock
            .collections
            .iter()
            .map(|(kind, min, max)| SelectedClockCollectionLayer {
                kind: kind.as_str().into(),
                minimum: min.as_str().into(),
                maximum: max.as_str().into(),
            })
            .collect();
        return Ok(member);
    }
    let node = graph
        .source_result_node(declaring, name)
        .and_then(|node| emitted.get(node))
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
    Ok(SelectedSourceObjectMember::data(
        "result",
        node.clone(),
        false,
    ))
}

/// The collection layer of a source operation parameter whose multiplicity is
/// not exactly one value (FR-789 "Rendering"): the kind its ordering and
/// uniqueness spell and its bounds, so a reader rebuilds the multiplicity the
/// rendering of the element type does not carry. A single-valued parameter has
/// no layer.
pub(crate) fn collection_layers(
    multiplicity: &fsl_semantics::model::domain_package::Multiplicity,
) -> Vec<filament_contract_model::SelectedClockCollectionLayer> {
    if multiplicity.lower == 1 && multiplicity.upper == Some(1) {
        return Vec::new();
    }
    let kind = match (multiplicity.ordered, multiplicity.unique) {
        (true, false) => "sequence",
        (false, true) => "set",
        (true, true) => "ordered_set",
        (false, false) => "bag",
    };
    vec![filament_contract_model::SelectedClockCollectionLayer {
        kind: kind.into(),
        minimum: multiplicity.lower.to_string().into(),
        maximum: multiplicity
            .upper
            .map_or_else(|| "unbounded".into(), |upper| upper.to_string().into()),
    }]
}

/// The `operation_effects` member for `frames`, or `None` when a node a row
/// names is not a node of the package. An omitted node (an unsupported form,
/// or a node naming one) makes the effect unavailable, and a present member
/// must cover every operation, so the whole member is then left out rather
/// than refused by the reader (FR-496).
#[implements("FR-496-AC-3", "FR-496-AC-5")]
pub(crate) fn operation_effect_rows(
    frames: &[OperationFrameFact],
    nodes: &[CheckedSemanticNodeV2],
) -> Option<Vec<CheckedOperationEffectRow>> {
    let carried: BTreeSet<&CheckedNodeId> = nodes.iter().map(|node| &node.node_id).collect();
    let mut rows: Vec<CheckedOperationEffectRow> = frames.iter().map(effect_row).collect();
    // FSpec FR-322 and FR-496: `document` as UTF-8 bytes, then `declaring` by
    // structural identity, then `operation` as UTF-8 bytes. The declaring
    // `DeclarationKey` order is not that order: the structural path leads
    // with the declaration's form.
    rows.sort_by(|left, right| {
        left.document
            .as_bytes()
            .cmp(right.document.as_bytes())
            .then_with(|| left.declaring.cmp(&right.declaring))
            .then_with(|| left.operation.as_bytes().cmp(right.operation.as_bytes()))
    });
    let all_carried = rows.iter().all(|row| {
        let modified = row.effect.modifies.iter().map(|entry| match entry {
            CheckedFrameModification::Field { declaration, .. }
            | CheckedFrameModification::Relationship { declaration } => declaration,
        });
        std::iter::once(&row.declaring)
            .chain(modified)
            .chain(&row.effect.creates)
            .chain(&row.effect.deletes)
            .all(|id| carried.contains(id))
    });
    all_carried.then_some(rows)
}

/// One operation's row, its entries in FR-340 canonical order.
fn effect_row(frame: &OperationFrameFact) -> CheckedOperationEffectRow {
    let mut modifies: Vec<CheckedFrameModification> = frame
        .writes
        .iter()
        .map(|write| match write {
            FrameWrite::Relationship(relationship) => CheckedFrameModification::Relationship {
                declaration: structural_id(relationship),
            },
            FrameWrite::Field {
                owner,
                name,
                receiver_only,
            } => CheckedFrameModification::Field {
                declaration: structural_id(owner),
                name: name.as_str().into(),
                scope: if *receiver_only {
                    CheckedFieldScope::Receiver
                } else {
                    CheckedFieldScope::EveryObject
                },
            },
        })
        .collect();
    modifies.sort_by(|left, right| modification_key(left).cmp(&modification_key(right)));
    let ordered = |nodes: &[NodeKey]| {
        let mut ids: Vec<CheckedNodeId> = nodes.iter().map(structural_id).collect();
        ids.sort();
        ids
    };
    let mut deletes_scoped = Vec::new();
    if frame.deletes_receiver {
        deletes_scoped.push(CheckedScopedDeletion::Receiver);
    }
    let mut parameters = frame.deletes_arguments.clone();
    parameters.sort();
    deletes_scoped.extend(
        parameters
            .into_iter()
            .map(|name| CheckedScopedDeletion::Parameter { name: name.into() }),
    );
    let (origin, member) = match &frame.declared_in {
        FrameDeclaredIn::SourceDeclaration { member } => (
            CheckedOperationEffectOrigin::SourceDeclarationOperationFrame,
            member,
        ),
        FrameDeclaredIn::ModelDocument { member } => (
            CheckedOperationEffectOrigin::ModelDocumentOperationFrame,
            member,
        ),
    };
    CheckedOperationEffectRow {
        document: frame.document.as_str().into(),
        declaring: structural_id(&frame.declaring),
        operation: frame.operation.as_str().into(),
        effect: CheckedOperationEffect {
            modifies,
            creates: ordered(&frame.creates),
            deletes: ordered(&frame.deletes),
            deletes_scoped,
        },
        provenance: CheckedOperationEffectProvenance {
            origin,
            member: member.as_str().into(),
        },
    }
}

fn modification_key(entry: &CheckedFrameModification) -> (&CheckedNodeId, &str, u8) {
    match entry {
        CheckedFrameModification::Relationship { declaration } => (declaration, "", 0),
        CheckedFrameModification::Field {
            declaration,
            name,
            scope,
        } => (
            declaration,
            name.as_ref(),
            match scope {
                CheckedFieldScope::EveryObject => 0,
                CheckedFieldScope::Receiver => 1,
            },
        ),
    }
}

/// FR-576: the `operation_bodies` rows of `graph`, sourced from the checked
/// body function of each operation, in the FR-496 row order. A body node or
/// declaring node the package does not carry makes the whole member
/// unavailable, as for [`operation_effect_rows`]; the rows are never partial.
#[implements("FR-576-AC-4")]
pub(crate) fn operation_body_rows(
    graph: &SourceCheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    nodes: &[CheckedSemanticNodeV2],
) -> Option<Vec<OperationBodyRow>> {
    let carried: BTreeSet<&CheckedNodeId> = nodes.iter().map(|node| &node.node_id).collect();
    let mut rows = graph
        .operation_bodies()?
        .iter()
        .map(|row| {
            let body = match row.body {
                None => OperationBody::NoBody,
                Some(index) => {
                    let identity = graph.function_identity_at(index)?;
                    OperationBody::Function {
                        node: emitted_node_ids.get(&identity)?.clone(),
                    }
                }
            };
            let named = match &body {
                OperationBody::Function { node } => carried.contains(node),
                OperationBody::NoBody => true,
            };
            let declaring = structural_id(&row.declaring);
            (named && carried.contains(&declaring)).then(|| OperationBodyRow {
                document: row.document.as_str().into(),
                declaring,
                operation: row.operation.as_str().into(),
                body,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    rows.sort_by(|left, right| {
        left.document
            .as_bytes()
            .cmp(right.document.as_bytes())
            .then_with(|| left.declaring.cmp(&right.declaring))
            .then_with(|| left.operation.as_bytes().cmp(right.operation.as_bytes()))
    });
    Some(rows)
}
