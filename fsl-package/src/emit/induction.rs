// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 Agent-IX

//! Retain checked induction obligations through the public V2 package route.

use super::*;

#[implements("FR-1064-AC-10", "FSpec-FR-322-AC-667")]
pub(super) fn append(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    emitted: &HashSet<NodeKey>,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    sources: &mut BTreeSet<CheckedSourceRef>,
) -> Result<(), EmitRefusal> {
    for declaration in graph.inductions() {
        let targets = [
            declaration.property(),
            declaration.base(),
            declaration.step(),
            declaration.order(),
        ];
        if targets.iter().any(|target| !emitted.contains(*target)) {
            return Err(fsl_package_base::EmitRefusal::UnresolvedNodeReference);
        }
        let region = graph
            .induction_declaration_region(declaration)
            .filter(|region| region.start() < region.end())
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let mut path = vec![
            PathSegment::Text("relation".into()),
            PathSegment::Text("induction".into()),
            PathSegment::Text(declaration.name().into()),
        ];
        path.extend(targets.map(|target| PathSegment::Node(target.clone())));
        let key =
            fsl_semantics::check::structural_node_key(graph.checked().package_name(), path, 0)
                .map_err(encoding)?;
        let id = node_id(ids, key);
        let [property, base, step, order] = targets.map(|target| node_id(ids, target));
        let body =
            CheckedTerm::induction(property.clone(), base.clone(), step.clone(), order.clone());
        let mut dependencies = vec![property, base, step, order];
        dependencies.sort();
        dependencies.dedup();
        let source = source_artifact(region.source());
        let node = CheckedSemanticNodeV2 {
            node_id: id.clone(),
            schema_version: GRAPH_V2.into(),
            node_tag: CheckedNodeTag::Relation.as_wire().into(),
            semantic_form: "induction".into(),
            semantic_type: id.clone(),
            dependencies,
            occurrences: vec![CheckedOccurrence {
                role: CheckedOccurrenceRole::Declaration,
                ordinal: 0,
            }],
            recursion_group: None,
            declaration: Some(CheckedDeclaration {
                qualified_name: vec![declaration.name().into()],
            }),
            owner: Some(CheckedNodeOwner::Source {
                authority: source.authority.clone(),
                identity: source.identity.clone(),
            }),
            owner_model: None,
            check_mode: None,
            body,
        };
        let insertion = nodes.partition_point(|existing| existing.node_id < node.node_id);
        nodes.insert(insertion, node);
        source_map.push(CheckedSourceMapEntry {
            temporal_intervals: None,
            node_id: id,
            role: CheckedOccurrenceRole::Declaration,
            ordinal: 0,
            regions: vec![CheckedSourceRegion {
                source: source.clone(),
                start: region.start(),
                end: region.end(),
            }],
        });
        sources.insert(source);
    }
    Ok(())
}
