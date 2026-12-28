// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-451: the body of a `correspondence`/`abstraction_relation` node.
//!
//! The body's arrays are in FR-451's canonical order whatever order they were
//! built in: [`AbstractionTerm::new`] sorts them. Each Rust path is the array
//! of its segments, so a `::` of the checked spelling is a segment boundary.

use std::collections::BTreeSet;

use filament_exact::NodeKey;

use super::super::{FrameBindingAdapters, ObjectBindingAdapters};
use super::{NodeKeyRefusal, NodeRef};

/// An abstraction relation node's body, `{term: "abstraction_relation",
/// objects, populations, frames}` (FSpec FR-451).
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct AbstractionTerm {
    objects: Vec<ObjectEntry>,
    populations: Vec<PopulationEntry>,
    relationships: Vec<RelationshipEntry>,
    frames: Vec<FrameEntry>,
}

filament_semantic_value::debug_with_struct!(AbstractionTerm, "AbstractionTerm" { objects: with, populations: with, relationships: with, frames: with });

/// One object binding: `{type, rust_type, fields}`.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct ObjectEntry {
    ty: NodeRef,
    rust_type: Vec<String>,
    identity: Option<String>,
    adapters: ObjectBindingAdapters,
    fields: Vec<FieldEntry>,
}

filament_semantic_value::debug_with_struct!(ObjectEntry, "ObjectEntry" { ty: with, rust_type: plain, identity: plain, adapters: plain, fields: plain });

/// One relationship extent binding and its direct endpoint/position fields.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct RelationshipEntry {
    relationship: NodeRef,
    collection: Vec<String>,
    source: String,
    target: String,
    source_position: Option<String>,
    target_position: Option<String>,
}

filament_semantic_value::debug_with_struct!(RelationshipEntry, "RelationshipEntry" { relationship: with, collection: plain, source: plain, target: plain, source_position: plain, target_position: plain });

/// One field binding: `{name, rust_field}`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct FieldEntry {
    name: String,
    rust_field: Option<String>,
    view: ValueViewEntry,
}

/// One recursive value view carried by the checked abstraction relation.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ValueViewEntry {
    type_node: NodeRef,
    members: Vec<ValueViewMemberEntry>,
}

/// One FSL member identity/rename with its nested value view.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ValueViewMemberEntry {
    name: String,
    rust_name: String,
    view: ValueViewEntry,
}

impl ValueViewEntry {
    /// A value type and its complete member mapping.
    pub(crate) fn new(type_node: NodeKey, members: Vec<(String, String, ValueViewEntry)>) -> Self {
        Self {
            type_node: NodeRef::Admitted(type_node),
            members: members
                .into_iter()
                .map(|(name, rust_name, view)| ValueViewMemberEntry {
                    name,
                    rust_name,
                    view,
                })
                .collect(),
        }
    }

    /// The checked package type node.
    pub fn type_node(&self) -> &NodeRef {
        &self.type_node
    }

    /// Each FSL member, Rust spelling and nested value view.
    pub fn members(&self) -> impl Iterator<Item = (&str, &str, &ValueViewEntry)> {
        self.members.iter().map(|member| {
            (
                member.name.as_str(),
                member.rust_name.as_str(),
                &member.view,
            )
        })
    }

    fn for_each_ref(&self, visit: &mut impl FnMut(&NodeRef)) {
        visit(&self.type_node);
        for member in &self.members {
            member.view.for_each_ref(visit);
        }
    }

    fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        Self {
            type_node: map(&self.type_node),
            members: self
                .members
                .iter()
                .map(|member| ValueViewMemberEntry {
                    view: member.view.map_refs(map),
                    ..member.clone()
                })
                .collect(),
        }
    }
}

/// One population binding: `{population, collection}`.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct PopulationEntry {
    population: NodeRef,
    collection: Vec<String>,
}

filament_semantic_value::debug_with_struct!(PopulationEntry, "PopulationEntry" { population: with, collection: plain });

/// One operation binding: `{context, operation, function, receiver,
/// parameters}`.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct FrameEntry {
    context: NodeRef,
    operation: String,
    function: Vec<String>,
    receiver: String,
    parameters: Vec<ParameterEntry>,
    result_view: Option<ValueViewEntry>,
    adapters: FrameBindingAdapters,
}

filament_semantic_value::debug_with_struct!(FrameEntry, "FrameEntry" { context: with, operation: plain, function: plain, receiver: plain, parameters: plain, result_view: plain, adapters: plain });

/// One parameter binding: `{name, rust_parameter}`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ParameterEntry {
    name: String,
    rust_parameter: String,
    view: ValueViewEntry,
}

impl ObjectEntry {
    /// The object type node.
    pub fn ty(&self) -> &NodeRef {
        &self.ty
    }

    /// The Rust path of the type, one element per segment.
    pub fn rust_type(&self) -> &[String] {
        &self.rust_type
    }

    /// Direct Rust identity field, when the source binding declared one.
    pub fn identity(&self) -> Option<&str> {
        self.identity.as_deref()
    }

    /// Each `(field, rust_field)` pair, in field-name order.
    pub fn fields(&self) -> impl Iterator<Item = (&str, &str)> {
        self.fields
            .iter()
            .filter_map(|field| Some((field.name.as_str(), field.rust_field.as_deref()?)))
    }

    /// Selections for constructing the object and observing its fields.
    pub fn adapters(&self) -> &ObjectBindingAdapters {
        &self.adapters
    }

    /// All model field names, including getter-backed fields.
    pub fn field_names(&self) -> impl Iterator<Item = (&str, Option<&str>)> {
        self.fields
            .iter()
            .map(|field| (field.name.as_str(), field.rust_field.as_deref()))
    }

    /// The checked value type of one field.
    pub fn field_type(&self, name: &str) -> Option<&NodeRef> {
        self.fields
            .iter()
            .find(|field| field.name == name)
            .map(|field| &field.view.type_node)
    }

    /// The complete recursive view of a field's implementation value.
    pub fn field_view(&self, name: &str) -> Option<&ValueViewEntry> {
        self.fields
            .iter()
            .find(|field| field.name == name)
            .map(|field| &field.view)
    }

    /// The binding of the object type `ty`, with each `(field, rust_field)`
    /// pair; the pairs are sorted by field name as UTF-8 bytes.
    pub(crate) fn new(
        ty: NodeKey,
        rust_type: Vec<String>,
        identity: Option<String>,
        adapters: ObjectBindingAdapters,
        mut fields: Vec<(String, Option<String>, ValueViewEntry)>,
    ) -> Self {
        fields.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
        Self {
            ty: NodeRef::Admitted(ty),
            rust_type,
            identity,
            adapters,
            fields: fields
                .into_iter()
                .map(|(name, rust_field, view)| FieldEntry {
                    name,
                    rust_field,
                    view,
                })
                .collect(),
        }
    }
}

impl PopulationEntry {
    /// The population node.
    pub fn population(&self) -> &NodeRef {
        &self.population
    }

    /// The Rust path of the collection, one element per segment.
    pub fn collection(&self) -> &[String] {
        &self.collection
    }

    /// The binding of the population `population` to `collection`.
    pub(crate) fn new(population: NodeKey, collection: Vec<String>) -> Self {
        Self {
            population: NodeRef::Admitted(population),
            collection,
        }
    }
}

impl RelationshipEntry {
    /// The selected relationship declaration node.
    pub fn relationship(&self) -> &NodeRef {
        &self.relationship
    }

    /// Rust path from the implementation state root to the collection.
    pub fn collection(&self) -> &[String] {
        &self.collection
    }

    /// Source endpoint field.
    pub fn source(&self) -> &str {
        &self.source
    }

    /// Target endpoint field.
    pub fn target(&self) -> &str {
        &self.target
    }

    /// Source position field for an ordered source end.
    pub fn source_position(&self) -> Option<&str> {
        self.source_position.as_deref()
    }

    /// Target position field for an ordered target end.
    pub fn target_position(&self) -> Option<&str> {
        self.target_position.as_deref()
    }

    /// A checked relationship extent mapping.
    pub(crate) fn new(
        relationship: NodeKey,
        collection: Vec<String>,
        source: String,
        target: String,
        source_position: Option<String>,
        target_position: Option<String>,
    ) -> Self {
        Self {
            relationship: NodeRef::Admitted(relationship),
            collection,
            source,
            target,
            source_position,
            target_position,
        }
    }
}

impl FrameEntry {
    /// The object type node the operation belongs to.
    pub fn context(&self) -> &NodeRef {
        &self.context
    }

    /// The operation name.
    pub fn operation(&self) -> &str {
        &self.operation
    }

    /// The Rust path of the implementing function, one element per segment.
    pub fn function(&self) -> &[String] {
        &self.function
    }

    /// The Rust receiver name.
    pub fn receiver(&self) -> &str {
        &self.receiver
    }

    /// Each `(parameter, rust_parameter)` pair, in parameter-name order.
    pub fn parameters(&self) -> impl Iterator<Item = (&str, &str)> {
        self.parameters
            .iter()
            .map(|parameter| (parameter.name.as_str(), parameter.rust_parameter.as_str()))
    }

    /// The checked value type of one operation parameter.
    pub fn parameter_type(&self, name: &str) -> Option<&NodeRef> {
        self.parameters
            .iter()
            .find(|parameter| parameter.name == name)
            .map(|parameter| &parameter.view.type_node)
    }

    /// The complete recursive view of an operation parameter.
    pub fn parameter_view(&self, name: &str) -> Option<&ValueViewEntry> {
        self.parameters
            .iter()
            .find(|parameter| parameter.name == name)
            .map(|parameter| &parameter.view)
    }

    /// The operation result's recursive view, when it returns a value.
    pub fn result_view(&self) -> Option<&ValueViewEntry> {
        self.result_view.as_ref()
    }

    /// The checked operation binding suffixes.
    pub fn adapters(&self) -> &FrameBindingAdapters {
        &self.adapters
    }

    /// The binding of `operation` of the object type `context`, with each
    /// `(parameter, rust_parameter)` pair; the pairs are sorted by parameter
    /// name as UTF-8 bytes.
    pub(crate) fn new(
        context: NodeKey,
        operation: String,
        function: Vec<String>,
        receiver: String,
        mut parameters: Vec<(String, String, ValueViewEntry)>,
        result_view: Option<ValueViewEntry>,
        adapters: FrameBindingAdapters,
    ) -> Self {
        parameters.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
        Self {
            context: NodeRef::Admitted(context),
            operation,
            function,
            receiver,
            parameters: parameters
                .into_iter()
                .map(|(name, rust_parameter, view)| ParameterEntry {
                    name,
                    rust_parameter,
                    view,
                })
                .collect(),
            result_view,
            adapters,
        }
    }
}

impl AbstractionTerm {
    /// The body holding these entries, each array in FR-451's canonical
    /// order: `objects` by `type`, `populations` by `population`,
    /// `relationships` by `relationship`, and `frames` by `context` and then `operation` as UTF-8 bytes, each
    /// structural node identity compared by its component order.
    pub(crate) fn new(
        mut objects: Vec<ObjectEntry>,
        mut populations: Vec<PopulationEntry>,
        mut relationships: Vec<RelationshipEntry>,
        mut frames: Vec<FrameEntry>,
    ) -> Self {
        objects.sort_by(|left, right| left.ty.cmp(&right.ty));
        populations.sort_by(|left, right| left.population.cmp(&right.population));
        relationships.sort_by(|left, right| left.relationship.cmp(&right.relationship));
        frames.sort_by(|left, right| {
            (&left.context, &left.operation).cmp(&(&right.context, &right.operation))
        });
        Self {
            objects,
            populations,
            relationships,
            frames,
        }
    }

    /// The object bindings, in canonical order.
    pub fn objects(&self) -> &[ObjectEntry] {
        &self.objects
    }

    /// The population bindings, in canonical order.
    pub fn populations(&self) -> &[PopulationEntry] {
        &self.populations
    }

    /// The relationship extent bindings, in canonical relationship-node order.
    pub fn relationships(&self) -> &[RelationshipEntry] {
        &self.relationships
    }

    /// The operation bindings, in canonical order.
    pub fn frames(&self) -> &[FrameEntry] {
        &self.frames
    }

    /// Every admitted `type`, `population` and `context` target in structural
    /// order. A pending target is a lowering fault and cannot be emitted.
    pub fn targets(&self) -> Result<BTreeSet<NodeKey>, NodeKeyRefusal> {
        let mut refs = Vec::new();
        self.for_each_ref(&mut |reference| refs.push(reference.clone()));
        refs.into_iter()
            .map(|reference| {
                reference
                    .admitted()
                    .cloned()
                    .ok_or(NodeKeyRefusal::UnresolvedPlaceholder)
            })
            .collect()
    }

    /// Call `visit` with every node reference this term holds.
    pub(crate) fn for_each_ref(&self, visit: &mut impl FnMut(&NodeRef)) {
        for entry in &self.objects {
            visit(&entry.ty);
            for field in &entry.fields {
                field.view.for_each_ref(visit);
            }
        }
        for entry in &self.populations {
            visit(&entry.population);
        }
        for entry in &self.relationships {
            visit(&entry.relationship);
        }
        for entry in &self.frames {
            visit(&entry.context);
            for parameter in &entry.parameters {
                parameter.view.for_each_ref(visit);
            }
            if let Some(result_view) = &entry.result_view {
                result_view.for_each_ref(visit);
            }
        }
    }

    /// Remap every node reference.
    pub(crate) fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        let objects = self
            .objects
            .iter()
            .map(|entry| ObjectEntry {
                ty: map(&entry.ty),
                fields: entry
                    .fields
                    .iter()
                    .map(|field| FieldEntry {
                        view: field.view.map_refs(map),
                        ..field.clone()
                    })
                    .collect(),
                ..entry.clone()
            })
            .collect();
        let populations = self
            .populations
            .iter()
            .map(|entry| PopulationEntry {
                population: map(&entry.population),
                ..entry.clone()
            })
            .collect();
        let relationships = self
            .relationships
            .iter()
            .map(|entry| RelationshipEntry {
                relationship: map(&entry.relationship),
                ..entry.clone()
            })
            .collect();
        let frames = self
            .frames
            .iter()
            .map(|entry| FrameEntry {
                context: map(&entry.context),
                parameters: entry
                    .parameters
                    .iter()
                    .map(|parameter| ParameterEntry {
                        view: parameter.view.map_refs(map),
                        ..parameter.clone()
                    })
                    .collect(),
                result_view: entry.result_view.as_ref().map(|view| view.map_refs(map)),
                ..entry.clone()
            })
            .collect();
        Self::new(objects, populations, relationships, frames)
    }
}
