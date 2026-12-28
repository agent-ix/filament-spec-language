// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: typed abstraction bindings admitted with a checked package.

use std::collections::BTreeMap;

use filament_contract_model::{
    CheckedAbstractionConstructor, CheckedAbstractionField, CheckedAbstractionFrame,
    CheckedAbstractionIdentity, CheckedAbstractionRelationship, CheckedNodeId, CheckedPackageV2,
    CheckedTerm,
};
use ix_trace_rs::implements;

/// The typed frame, object and population bindings in one admitted package.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PackageAbstractionBindings {
    objects: BTreeMap<CheckedNodeId, BTreeMap<Box<str>, CheckedAbstractionField>>,
    object_identities: BTreeMap<CheckedNodeId, CheckedAbstractionIdentity>,
    constructors: BTreeMap<CheckedNodeId, CheckedAbstractionConstructor>,
    populations: BTreeMap<CheckedNodeId, Box<str>>,
    relationships: BTreeMap<CheckedNodeId, CheckedAbstractionRelationship>,
    frames: BTreeMap<(CheckedNodeId, Box<str>), CheckedAbstractionFrame>,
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
                relationships,
                frames,
                ..
            } = &node.body
            else {
                return Err(AbstractionBindingRefusal::MalformedNode(
                    node.node_id.clone(),
                ));
            };
            for object in objects {
                if let Some(constructor) = &object.constructor {
                    bindings
                        .constructors
                        .insert(object.type_id.clone(), constructor.clone());
                }
                if let Some(identity) = &object.identity {
                    bindings
                        .object_identities
                        .insert(object.type_id.clone(), identity.clone());
                }
                bindings.objects.insert(
                    object.type_id.clone(),
                    object
                        .fields
                        .iter()
                        .cloned()
                        .map(|field| (field.name.clone(), field))
                        .collect(),
                );
            }
            for relationship in relationships {
                bindings.relationships.insert(
                    relationship.relationship.clone(),
                    relationship.clone(),
                );
            }
            for population in populations {
                bindings
                    .populations
                    .insert(population.population.clone(), population.collection.join("::").into());
            }
            for frame in frames {
                let key = (frame.context.clone(), frame.operation.clone());
                bindings.frames.insert(key, frame.clone());
            }
        }
        Ok(bindings)
    }

    /// Whether an abstraction row binds this object type.
    #[implements("FR-940-AC-53")]
    pub fn binds_object(&self, object: &CheckedNodeId) -> bool {
        self.objects.contains_key(object)
    }

    /// Whether an abstraction row binds this population.
    #[implements("FR-940-AC-53")]
    pub fn binds_population(&self, population: &CheckedNodeId) -> bool {
        self.populations.contains_key(population)
    }

    /// The direct stable-identity field for a bound object type.
    #[implements("FR-940-AC-53", "FSpec-FR-451-AC-11")]
    pub fn object_identity(&self, object: &CheckedNodeId) -> Option<&CheckedAbstractionIdentity> {
        self.object_identities.get(object)
    }

    /// The admitted constructor and argument order for a bound object type.
    pub fn constructor(&self, object: &CheckedNodeId) -> Option<&CheckedAbstractionConstructor> {
        self.constructors.get(object)
    }

    /// The relationship extent binding for a selected relationship node.
    #[implements("FR-940-AC-53", "FSpec-FR-451-AC-11")]
    pub fn relationship(
        &self,
        relationship: &CheckedNodeId,
    ) -> Option<&CheckedAbstractionRelationship> {
        self.relationships.get(relationship)
    }

    /// Whether an abstraction row binds this operation frame.
    #[implements("FR-940-AC-53")]
    pub fn binds_frame(&self, context: &CheckedNodeId, operation: &str) -> bool {
        self.frames.contains_key(&(context.clone(), operation.into()))
    }

    /// The complete identity and rename member mapping for an object value.
    #[implements("FR-940-AC-53")]
    pub fn object_fields(
        &self,
        object: &CheckedNodeId,
    ) -> Option<&BTreeMap<Box<str>, CheckedAbstractionField>> {
        self.objects.get(object)
    }

    /// The complete identity and rename parameter mapping for an operation.
    #[implements("FR-940-AC-53")]
    pub fn frame_parameters(
        &self,
        context: &CheckedNodeId,
        operation: &str,
    ) -> Option<&[filament_contract_model::CheckedAbstractionParameter]> {
        self.frames
            .get(&(context.clone(), operation.into()))
            .map(|frame| frame.parameters.as_slice())
    }

    /// The complete checked operation binding, including its parameter and
    /// result value views.
    #[implements("FR-940-AC-53")]
    pub fn frame(
        &self,
        context: &CheckedNodeId,
        operation: &str,
    ) -> Option<&CheckedAbstractionFrame> {
        self.frames
            .get(&(context.clone(), operation.into()))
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
