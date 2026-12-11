// SPDX-License-Identifier: AGPL-3.0-or-later
//! Timed source node projection for checked-package emission.

use filament_exact::NodeKey;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use super::*;

pub(super) type TimedModelsBySource<'a> = BTreeMap<(String, NodeKey), Vec<TimedModelRef<'a>>>;

pub(super) struct TimeSourceNodeRequest<'a> {
    pub(super) ids: &'a StructuralIds,
    pub(super) graph: &'a SourceCheckedGraph,
    pub(super) timed_models_by_source: &'a TimedModelsBySource<'a>,
    pub(super) existing_node_ids: &'a mut BTreeSet<CheckedNodeId>,
    pub(super) clock_place_nodes: &'a ClockPlaces,
    pub(super) text_type: &'a CheckedNodeId,
    pub(super) rational_type: &'a CheckedNodeId,
    pub(super) nodes: &'a mut Vec<CheckedSemanticNodeV2>,
    pub(super) source_map: &'a mut Vec<CheckedSourceMapEntry>,
}

#[implements("FSpec-FR-322-AC-137")]
pub(super) fn append_time_source_nodes(
    request: TimeSourceNodeRequest<'_>,
) -> Result<(), EmitRefusal> {
    let TimeSourceNodeRequest {
        ids,
        graph,
        timed_models_by_source,
        existing_node_ids,
        clock_place_nodes,
        text_type,
        rational_type,
        nodes,
        source_map,
    } = request;
    for (index, source) in graph.time_sources().iter().enumerate() {
        let source_timed_models = timed_models_by_source
            .get(&(source.model.clone(), source.model_node.clone()))
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let placeholder = |kind: &str| {
            fsl_semantics::check::structural_node_key(
                graph.checked().package_name(),
                vec![PathSegment::Text(format!("timed-pending-{kind}-{index}"))],
                0,
            )
            .map(|key| node_id(ids, key))
            .map_err(encoding)
        };
        // Two units may bind one alias to two packages, each timing its own
        // model: the roots share one declared name, so the ordinal among
        // the sources of that alias tells them apart. The first (and, with
        // one package, the only) root keeps ordinal 0.
        let root_id = time_source_root_id(ids, graph, index, source)?;
        let unit_source = source
            .declared_in
            .clone()
            .unwrap_or_else(|| graph.source().clone());
        let mut model = super::timed_model::from_checked_time_source(
            source,
            placeholder("source")?,
            root_id,
            CheckedNodeOwner::Source {
                authority: unit_source.authority().into(),
                identity: unit_source.identity().into(),
            },
            text_type.clone(),
            rational_type.clone(),
            &source.model,
        )
        .ok_or(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
            "checked tick source has no operation anchor",
        ))?;
        let source_region = SourceRegion::new(
            unit_source.clone(),
            source.span.start as u64,
            source.span.end as u64,
        )
        .map_err(encoding)?;
        let generated = CheckedSourceRegion {
            source: source_artifact(&unit_source),
            start: source_region.start(),
            end: source_region.end(),
        };
        push_scalar_type_indexed(
            nodes,
            source_map,
            existing_node_ids,
            text_type,
            "text",
            &generated,
        );
        if matches!(
            &source.source,
            filament_checked::model::temporal::TimeSourceKind::Tick { .. }
        ) {
            push_scalar_type_indexed(
                nodes,
                source_map,
                existing_node_ids,
                rational_type,
                "rational",
                &generated,
            );
        }
        // FSpec FR-322 "Timed-model nodes": the template `clock_place`
        // of each clock path, which S3 wrote so that a `presence_read`
        // names it, read back from its emitted node.
        let integer_type = node_id(
            ids,
            fsl_semantics::check::builtin_integer_type_key(graph.checked().package_name())
                .map_err(encoding)?,
        );
        model.clock_places = source_timed_models
            .iter()
            .flat_map(|timed| timed.place_nodes().iter())
            .map(|key| {
                let id = node_id(ids, key);
                let written = clock_place_nodes.get(&id).ok_or(
                    fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
                        "a clock place S3 wrote is emitted",
                    ),
                )?;
                written.clone().map_err(|error| {
                    fsl_package_base::EmitRefusal::TimedModelWriterInvariant(error.invariant())
                })
            })
            .collect::<Result<_, _>>()?;
        // FSpec FR-322 "Timed-model nodes": one `urgency` node for each
        // `urgent` declaration, in declared order (FR-322 "Aggregate
        // order"), each located at its declaration so that its order key
        // is its own region. S3 refuses a model whose `urgent when`
        // predicate it has not lowered (FR-230-AC-50), so each `when`
        // here names its predicate's expression node. Declarations of
        // equal content are one node (its key is its content) with one
        // `expression` occurrence at each declaration (FR-322: every node
        // has one or more source occurrences); the root lists it once.
        let mut regions_of: BTreeMap<CheckedNodeId, Vec<(u64, u64)>> = BTreeMap::new();
        let mut declared = Vec::new();
        for timed in source_timed_models {
            for (at, urgency) in timed.urgency().iter().enumerate() {
                let id = placeholder(&format!("urgency-{at}"))?;
                let metadata = TimedNodeMetadata {
                    node_id: id.clone(),
                    schema_version: GRAPH_V2.into(),
                    semantic_type: id.clone(),
                    dependencies: Vec::new(),
                    occurrences: vec![CheckedOccurrence {
                        role: CheckedOccurrenceRole::Expression,
                        ordinal: 0,
                    }],
                    recursion_group: None,
                    declaration: None,
                    owner: None,
                };
                let node = match urgency {
                    filament_checked::model::timed::CheckedUrgency::When { .. } => {
                        UrgencyNode::When {
                            metadata,
                            predicate: timed
                                .urgency_predicate_node(at)
                                .map(|key| node_id(ids, key))
                                .ok_or(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
                                    "an emitted `urgent when` has a lowered predicate",
                                ))?,
                        }
                    }
                    filament_checked::model::timed::CheckedUrgency::Operation {
                        operation_name,
                        ..
                    } => UrgencyNode::Operation {
                        metadata,
                        model: model.model.clone(),
                        operation_name: operation_name.clone(),
                    },
                };
                let span = timed.urgency_facts()[at].span();
                declared.push(((span.start as u64, span.end as u64), node));
            }
        }
        declared.sort_by_key(|(region, _)| *region);
        let mut urgencies: Vec<UrgencyNode> = Vec::new();
        for (region, node) in declared {
            let same = urgencies
                .iter_mut()
                .find(|written| match (&**written, &node) {
                    (
                        UrgencyNode::When { predicate, .. },
                        UrgencyNode::When {
                            predicate: other, ..
                        },
                    ) => predicate == other,
                    (
                        UrgencyNode::Operation {
                            model,
                            operation_name,
                            ..
                        },
                        UrgencyNode::Operation {
                            model: other_model,
                            operation_name: other_name,
                            ..
                        },
                    ) => model == other_model && operation_name == other_name,
                    _ => false,
                });
            let (written, metadata) = match same {
                Some(written) => {
                    let metadata = match written {
                        UrgencyNode::When { metadata, .. }
                        | UrgencyNode::Operation { metadata, .. } => metadata,
                    };
                    let ordinal = metadata.occurrences.len() as u64;
                    metadata.occurrences.push(CheckedOccurrence {
                        role: CheckedOccurrenceRole::Expression,
                        ordinal,
                    });
                    (true, metadata.node_id.clone())
                }
                None => {
                    let id = match &node {
                        UrgencyNode::When { metadata, .. }
                        | UrgencyNode::Operation { metadata, .. } => metadata.node_id.clone(),
                    };
                    (false, id)
                }
            };
            regions_of.entry(metadata).or_default().push(region);
            if !written {
                urgencies.push(node);
            }
        }
        model.urgencies = urgencies;
        let unit_node = model.source.unit.clone();
        // FSpec FR-322 "Clause nodes": the guards, resets, invariants
        // and constraints S3 lowered, each located at its own source.
        if let Some(clauses) = source_timed_models
            .first()
            .copied()
            .and_then(|timed| timed.clause_nodes())
        {
            let places: Vec<CheckedNodeId> = model
                .clock_places
                .iter()
                .map(|place| place.metadata.node_id.clone())
                .collect();
            let unit = model.source.unit.clone();
            write_clauses(
                ids,
                &mut model,
                clauses,
                &places,
                &unit,
                &placeholder,
                &mut regions_of,
            )?;
        }
        if let Some(timed) = timed_models_of(graph, source).next() {
            list_claim_constraints(ids, &mut model, timed.claim_constraints(), &unit_node)?;
        }
        if !model.clock_places.is_empty() {
            push_scalar_type_indexed(
                nodes,
                source_map,
                existing_node_ids,
                &integer_type,
                "integer",
                &generated,
            );
            model.literal_types.integer = Some(integer_type);
        }
        for nominal in &source.nominal_nodes {
            write_time_nominal(ids, graph, nominal, &source_region, nodes, source_map)?;
        }
        for node in super::timed_model::write_nodes(&model).map_err(|error| {
            fsl_package_base::EmitRefusal::TimedModelWriterInvariant(error.invariant())
        })? {
            // A clock place is S3's node, emitted with the graph.
            if existing_node_ids.contains(&node.node_id) {
                continue;
            }
            if node.occurrences.is_empty() {
                return Err(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
                    "timed nodes must retain their source occurrence",
                ));
            }
            let regions = regions_of.get(&node.node_id);
            for (at, occurrence) in node.occurrences.iter().enumerate() {
                let (start, end) = regions
                    .and_then(|regions| regions.get(at))
                    .copied()
                    .unwrap_or((source_region.start(), source_region.end()));
                source_map.push(CheckedSourceMapEntry {
                    temporal_intervals: None,
                    node_id: node.node_id.clone(),
                    role: occurrence.role.clone(),
                    ordinal: occurrence.ordinal,
                    regions: vec![CheckedSourceRegion {
                        source: source_artifact(&unit_source),
                        start,
                        end,
                    }],
                });
            }
            existing_node_ids.insert(node.node_id.clone());
            nodes.push(node);
        }
    }
    Ok(())
}

fn time_source_root_id(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    index: usize,
    source: &fsl_semantics::check::ModelTimeSource,
) -> Result<CheckedNodeId, EmitRefusal> {
    let root_ordinal = graph.time_sources()[..index]
        .iter()
        .filter(|earlier| earlier.model == source.model)
        .count() as u64;
    fsl_semantics::check::structural_node_key(
        graph.checked().package_name(),
        vec![PathSegment::Text(format!("timed-pending-root-{index}"))],
        root_ordinal,
    )
    .map(|key| node_id(ids, key))
    .map_err(encoding)
}
