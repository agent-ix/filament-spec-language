// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source declaration provenance gathered from an already checked graph.

use filament_checked::key::DeclarationKey;
use filament_semantic_value::catalog::InternalFault;

use crate::model::clock_reference::normalization::{SourceDeclarationFact, SourceDeclarations};
use crate::value::identity::Owner;

use super::SourceCheckedGraph;

/// Read source declaration provenance retained by checking.
///
/// No short-name search or caller-created numeric id becomes authority.
pub fn source_declarations_from_graph(
    graph: &SourceCheckedGraph,
) -> Result<SourceDeclarations, InternalFault> {
    source_declarations_from_graph_with_composites(graph, graph.scope().types().composites())
}

/// Read source declaration provenance, including composites retained in
/// isolated checked scopes, through their semantic declaration nodes.
pub fn source_declarations_from_graph_with_composites<'a>(
    graph: &SourceCheckedGraph,
    composites: impl IntoIterator<Item = &'a filament_semantic_value::declaration::CompositeDeclaration>,
) -> Result<SourceDeclarations, InternalFault> {
    let composites: Vec<_> = composites.into_iter().collect();
    let mut facts = Vec::new();
    for node in graph.semantic_graph().nodes() {
        let Some(Owner::Source(owner)) = node.owner() else {
            continue;
        };
        let Some(name) = node.declaration() else {
            continue;
        };
        facts.push(SourceDeclarationFact {
            owner: owner.clone(),
            node: node.key(),
            name: name.to_vec(),
            original: graph.checked().resolve_declaration(&node.key()).cloned(),
        });
    }
    for declaration in &composites {
        let Some(key) = graph.semantic_graph().composite_node(&declaration.key()) else {
            continue;
        };
        let Some(node) = graph.semantic_graph().node(key.clone()) else {
            return Err(InternalFault::new(
                "clock-declaration-normalization",
                "checked-composite-has-a-declaration-node",
            ));
        };
        let (Some(Owner::Source(owner)), Some(name)) = (node.owner(), node.declaration()) else {
            continue;
        };
        facts.push(SourceDeclarationFact {
            owner: owner.clone(),
            node: key.clone(),
            name: name.to_vec(),
            original: None,
        });
    }
    let result = SourceDeclarations::from_facts(facts)?;
    let mut result =
        result.with_model_declarations(graph.semantic_graph().nodes().filter_map(|node| {
            let Some(Owner::Model(owner)) = node.owner() else {
                return None;
            };
            Some((
                node.key(),
                DeclarationKey {
                    package: owner.identity().to_owned(),
                    node: owner.node().to_owned(),
                },
            ))
        }));
    for declaration in &composites {
        if let Some(node) = graph.semantic_graph().composite_node(&declaration.key()) {
            if result.node_scope(node).is_some() {
                result.retain_node_alias(node, declaration.key())?;
            }
        }
    }
    Ok(result)
}
