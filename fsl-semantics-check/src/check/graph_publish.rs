// SPDX-License-Identifier: AGPL-3.0-or-later
//! The parts of the checked graph that checking derives again when a step
//! relation is bound (FR-400 "Reward port": a later write rebuilds the graph
//! through `construct` and never mutates it).

use std::collections::BTreeMap;
use std::sync::Arc;

use filament_checked::construct;
use filament_checked::model::hyper::CheckedModelRelation;
use filament_checked::model::semantic_graph::SemanticGraphProjection;
use filament_checked::ClaimPopulations;
use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;

use super::lowering::SemanticGraph;
use super::node_key::BodyTerm;
use super::{AbstractionKey, SourceCheckedGraph};
use crate::value::identity::NodeTag;

/// What evaluation reads of every node of `graph`, in its key order.
#[implements("FR-400-AC-62")]
fn projection(graph: &SemanticGraph) -> SemanticGraphProjection {
    construct::semantic_graph_projection(
        graph
            .nodes()
            .map(|node| {
                let application = match node.body() {
                    BodyTerm::Application(application) => Some(application.operator),
                    BodyTerm::Leaf(_)
                    | BodyTerm::Aggregate(_)
                    | BodyTerm::Frame(_)
                    | BodyTerm::Abstraction(_)
                    | BodyTerm::ImplementationGuarantee(_)
                    | BodyTerm::Composition(_)
                    | BodyTerm::Extension(_)
                    | BodyTerm::StepRead(_) => None,
                };
                (
                    node.key(),
                    construct::projected_node(
                        node.node_tag() == NodeTag::Value,
                        application,
                        node.function_parameters(),
                    ),
                )
            })
            .collect(),
    )
}

impl SourceCheckedGraph {
    /// Replace the checked graph with one that holds `step_relations` and the
    /// occurrences, semantic-graph projection and claim populations this
    /// record now holds. The identity token and everything else are shared.
    #[implements("FR-400-AC-75", "FR-306-AC-6")]
    ///
    /// # Errors
    ///
    /// The [`filament_exact::Stop`] of reading the occurrences under `exact`.
    pub(super) fn bind_step_relations(
        &mut self,
        step_relations: Vec<CheckedModelRelation>,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<(), filament_exact::Stop> {
        let occurrences = construct::occurrence_map(
            self.occurrences
                .iter(exact)?
                .map(|(node, origin, location)| {
                    (OccurrenceKey::new(node, origin), location.clone())
                })
                .collect(),
        );
        let mut claim_populations: ClaimPopulations = BTreeMap::new();
        for claim in self.requirements.keys() {
            let Some(elements) = self.item_elements(claim, exact.bounds(), exact.storage())? else {
                continue;
            };
            let populations = elements.map(|elements| {
                elements
                    .into_iter()
                    .filter_map(|element| match element {
                        AbstractionKey::Population(key) => Some(key),
                        AbstractionKey::Object(_)
                        | AbstractionKey::Relationship(_)
                        | AbstractionKey::Frame(_) => None,
                    })
                    .collect()
            });
            claim_populations.insert(claim.clone(), populations);
        }
        self.checked = Arc::new(construct::rebind_step_relations(
            &self.checked,
            construct::StepBindingParts {
                step_relations,
                occurrences,
                semantic_graph: projection(&self.semantic_graph),
                claim_populations,
            },
        ));
        Ok(())
    }
}
