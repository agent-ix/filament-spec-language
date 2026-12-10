// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: typed abstraction bindings admitted with a checked package.

use std::collections::BTreeSet;

use filament_contract_model::{CheckedNodeId, CheckedPackageV2, CheckedTerm};
use ix_trace_rs::implements;

/// The typed frame, object and population bindings in one admitted package.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PackageAbstractionBindings {
    objects: BTreeSet<CheckedNodeId>,
    populations: BTreeSet<CheckedNodeId>,
    frames: BTreeSet<(CheckedNodeId, Box<str>)>,
}

impl PackageAbstractionBindings {
    /// Read only the admitted `abstraction_relation` rows of `package`.
    #[implements("FR-940-AC-53")]
    pub fn read(package: &CheckedPackageV2) -> Result<Self, AbstractionBindingRefusal> {
        let mut bindings = Self::default();
        for node in package
            .resolved_graph()
            .nodes
            .iter()
            .filter(|node| is_abstraction_relation_form(&node.semantic_form))
        {
            let CheckedTerm::AbstractionRelation {
                objects,
                populations,
                frames,
            } = &node.body
            else {
                return Err(AbstractionBindingRefusal::MalformedNode(
                    node.node_id.clone(),
                ));
            };
            bindings
                .objects
                .extend(objects.iter().map(|object| object.type_id.clone()));
            bindings.populations.extend(
                populations
                    .iter()
                    .map(|population| population.population.clone()),
            );
            bindings.frames.extend(
                frames
                    .iter()
                    .map(|frame| (frame.context.clone(), frame.operation.clone())),
            );
        }
        Ok(bindings)
    }

    /// Whether an abstraction row binds this object type.
    #[implements("FR-940-AC-53")]
    pub fn binds_object(&self, object: &CheckedNodeId) -> bool {
        self.objects.contains(object)
    }

    /// Whether an abstraction row binds this population.
    #[implements("FR-940-AC-53")]
    pub fn binds_population(&self, population: &CheckedNodeId) -> bool {
        self.populations.contains(population)
    }

    /// Whether an abstraction row binds this operation frame.
    #[implements("FR-940-AC-53")]
    pub fn binds_frame(&self, context: &CheckedNodeId, operation: &str) -> bool {
        self.frames.contains(&(context.clone(), operation.into()))
    }
}

/// Whether the `semantic_form` word names an abstraction relation: the
/// admitted graph carries the form as a string, and a node so named whose
/// body is another term is refused (FR-064's string edge).
#[ix_trace_rs::string_edge]
fn is_abstraction_relation_form(semantic_form: &str) -> bool {
    semantic_form == filament_contract_model::CorrespondenceForm::AbstractionRelation.as_wire()
}

/// An admitted abstraction-relation node did not expose its typed term.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum AbstractionBindingRefusal {
    /// The node is named as an abstraction relation but its body has another form.
    #[error("abstraction relation node {0:?} has no typed abstraction body")]
    MalformedNode(CheckedNodeId),
}
