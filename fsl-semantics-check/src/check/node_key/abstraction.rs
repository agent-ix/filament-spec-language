// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-451: the body of a `correspondence`/`abstraction_relation` node.
//!
//! The body's arrays are in FR-451's canonical order whatever order they were
//! built in: [`AbstractionTerm::new`] sorts them. Each Rust path is the array
//! of its segments, so a `::` of the checked spelling is a segment boundary.

use std::collections::BTreeSet;

use filament_exact::NodeKey;

use super::{NodeKeyRefusal, NodeRef};

/// An abstraction relation node's body, `{term: "abstraction_relation",
/// objects, populations, frames}` (FSpec FR-451).
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct AbstractionTerm {
    objects: Vec<ObjectEntry>,
    populations: Vec<PopulationEntry>,
    frames: Vec<FrameEntry>,
}

filament_semantic_value::debug_with_struct!(AbstractionTerm, "AbstractionTerm" { objects: with, populations: with, frames: with });

/// One object binding: `{type, rust_type, fields}`.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct ObjectEntry {
    ty: NodeRef,
    rust_type: Vec<String>,
    fields: Vec<FieldEntry>,
}

filament_semantic_value::debug_with_struct!(ObjectEntry, "ObjectEntry" { ty: with, rust_type: plain, fields: plain });

/// One field binding: `{name, rust_field}`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct FieldEntry {
    name: String,
    rust_field: String,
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
}

filament_semantic_value::debug_with_struct!(FrameEntry, "FrameEntry" { context: with, operation: plain, function: plain, receiver: plain, parameters: plain });

/// One parameter binding: `{name, rust_parameter}`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ParameterEntry {
    name: String,
    rust_parameter: String,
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

    /// Each `(field, rust_field)` pair, in field-name order.
    pub fn fields(&self) -> impl Iterator<Item = (&str, &str)> {
        self.fields
            .iter()
            .map(|field| (field.name.as_str(), field.rust_field.as_str()))
    }

    /// The binding of the object type `ty`, with each `(field, rust_field)`
    /// pair; the pairs are sorted by field name as UTF-8 bytes.
    pub(crate) fn new(
        ty: NodeKey,
        rust_type: Vec<String>,
        mut fields: Vec<(String, String)>,
    ) -> Self {
        fields.sort();
        Self {
            ty: NodeRef::Admitted(ty),
            rust_type,
            fields: fields
                .into_iter()
                .map(|(name, rust_field)| FieldEntry { name, rust_field })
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

    /// The binding of `operation` of the object type `context`, with each
    /// `(parameter, rust_parameter)` pair; the pairs are sorted by parameter
    /// name as UTF-8 bytes.
    pub(crate) fn new(
        context: NodeKey,
        operation: String,
        function: Vec<String>,
        receiver: String,
        mut parameters: Vec<(String, String)>,
    ) -> Self {
        parameters.sort();
        Self {
            context: NodeRef::Admitted(context),
            operation,
            function,
            receiver,
            parameters: parameters
                .into_iter()
                .map(|(name, rust_parameter)| ParameterEntry {
                    name,
                    rust_parameter,
                })
                .collect(),
        }
    }
}

impl AbstractionTerm {
    /// The body holding these entries, each array in FR-451's canonical
    /// order: `objects` by `type`, `populations` by `population`, and
    /// `frames` by `context` and then `operation` as UTF-8 bytes, each
    /// structural node identity compared by its component order.
    pub(crate) fn new(
        mut objects: Vec<ObjectEntry>,
        mut populations: Vec<PopulationEntry>,
        mut frames: Vec<FrameEntry>,
    ) -> Self {
        objects.sort_by(|left, right| left.ty.cmp(&right.ty));
        populations.sort_by(|left, right| left.population.cmp(&right.population));
        frames.sort_by(|left, right| {
            (&left.context, &left.operation).cmp(&(&right.context, &right.operation))
        });
        Self {
            objects,
            populations,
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

    /// The operation bindings, in canonical order.
    pub fn frames(&self) -> &[FrameEntry] {
        &self.frames
    }

    /// Every admitted `type`, `population` and `context` target in structural
    /// order. A pending target is a lowering fault and cannot be emitted.
    pub fn targets(&self) -> Result<BTreeSet<NodeKey>, NodeKeyRefusal> {
        self.objects
            .iter()
            .map(|entry| &entry.ty)
            .chain(self.populations.iter().map(|entry| &entry.population))
            .chain(self.frames.iter().map(|entry| &entry.context))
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
        }
        for entry in &self.populations {
            visit(&entry.population);
        }
        for entry in &self.frames {
            visit(&entry.context);
        }
    }

    /// Remap every node reference.
    pub(crate) fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        let objects = self
            .objects
            .iter()
            .map(|entry| ObjectEntry {
                ty: map(&entry.ty),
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
        let frames = self
            .frames
            .iter()
            .map(|entry| FrameEntry {
                context: map(&entry.context),
                ..entry.clone()
            })
            .collect();
        Self::new(objects, populations, frames)
    }
}
