// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-375 and FR-464: source facts for the complete refinement class catalog.
//!
//! The catalog is assembled from checked model and protocol subjects, not
//! from the refinement's authored step rows. Its node association remains an
//! S3 identity until S4 lowers the corresponding declaration to a node key.

use filament_semantic_value::node_table::{
    standalone, DebugTable, DebugWith, NodeKeyDebug, NodeList,
};
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_exact::{NodeKey, Stop, StorageBox, ValueType};
use filament_semantic_value::catalog::InternalFault;

use crate::check::exact_ops::Exact;
use filament_semantic_value::memory::MemoryModelName;

use super::protocol::MemoryStep;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::refinement::CheckedMemoryStepKind;

/// The checked identity that owns one declared refinement step class.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum RefinementCatalogNode {
    /// An effective operation of one of the selected model's operation
    /// owners: the owner's declaration, whose model node is the class node.
    Operation(DeclarationKey),
    /// A class declared by a static protocol control node.
    ProtocolNode {
        /// The protocol clause that declares the node.
        protocol: String,
        /// The node's declaration index in that clause.
        node: ProtocolNodeId,
    },
    /// A class declared by a protocol channel.
    Channel {
        /// The protocol clause that declares the channel.
        protocol: String,
        /// The channel's source name.
        channel: String,
    },
    /// A class declared by a replicated protocol role.
    Role {
        /// The protocol clause that declares the role.
        protocol: String,
        /// The role's source name.
        role: String,
    },
    /// The `activate` class declared by a protocol's `on each` trigger.
    Trigger(String),
    /// A node already keyed by the imported package that owns the protocol.
    Imported {
        /// The imported library identity that owns the protocol node.
        package: String,
        /// The exact structural identity from the imported checked graph.
        node: NodeKey,
    },
}

/// The unique, ordered catalog key: (`class`, `memory_model`) compared as
/// UTF-8 bytes, class first.
pub(super) type CatalogKey = (String, &'static str);

/// One source-level class of a checked model or protocol subject.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RefinementCatalogClass {
    class: String,
    node: Option<RefinementCatalogNode>,
    binder_types: StorageBox<Vec<ValueType>>,
    /// Exact checked binder type identities for dependency-owned protocol
    /// classes, when imported from the owner graph's protocol binder table.
    binder_type_nodes: Option<Vec<NodeKey>>,
    memory_model: Option<MemoryModelName>,
    memory_step: Option<CheckedMemoryStepKind>,
}

/// The sole drain operation of a `memory drain` class (FR-375-AC-23).
const STORE_BUFFER_FLUSH: &str = "store-buffer-flush";

impl RefinementCatalogClass {
    /// Alias-free class spelling, such as `Cell::increment` or `memory flush`.
    pub fn class(&self) -> &str {
        &self.class
    }

    /// The declaration identity for a declared class; memory classes have
    /// none.
    pub fn node(&self) -> Option<&RefinementCatalogNode> {
        self.node.as_ref()
    }

    /// The checked parameter or node-binder types, in declaration order.
    pub fn binder_types(&self) -> &[ValueType] {
        self.binder_types.as_slice()
    }

    /// The owner graph's exact binder type identities for an imported class.
    pub(crate) fn binder_type_nodes(&self) -> Option<&[NodeKey]> {
        self.binder_type_nodes.as_deref()
    }

    /// The sole drain operation of a `memory drain` class (FR-375-AC-23):
    /// the store-buffer flush, a no-op under `sc`. Other classes have none.
    pub fn drain(&self) -> Option<&'static str> {
        match self.memory_step? {
            CheckedMemoryStepKind::Drain => Some(STORE_BUFFER_FLUSH),
            CheckedMemoryStepKind::Flush => None,
        }
    }

    /// The memory step kind of a memory class, by construction: `drain` or
    /// `flush`. Declared classes have none.
    pub fn memory_step(&self) -> Option<CheckedMemoryStepKind> {
        self.memory_step
    }

    /// The catalog ordering key (FR-375-AC-26): the alias-free `class`
    /// spelling, then the memory model label (empty for a declared class).
    pub(super) fn catalog_key(&self) -> CatalogKey {
        (
            self.class.clone(),
            self.memory_model.map_or("", MemoryModelName::label),
        )
    }

    /// The source-default memory model for a memory class.
    pub fn memory_model(&self) -> Option<MemoryModelName> {
        self.memory_model
    }

    pub(super) fn declared(
        class: String,
        node: RefinementCatalogNode,
        binder_types: StorageBox<Vec<ValueType>>,
    ) -> Self {
        Self {
            class,
            node: Some(node),
            binder_types,
            binder_type_nodes: None,
            memory_model: None,
            memory_step: None,
        }
    }

    /// The `memory <kind>` class of `memory_model`, carrying its typed step
    /// kind (and, for `drain`, its store-buffer flush) by construction
    /// rather than by class spelling.
    /// `none` is the empty binder record a memory class has.
    pub(super) fn memory(
        kind: CheckedMemoryStepKind,
        memory_model: MemoryModelName,
        none: StorageBox<Vec<ValueType>>,
    ) -> Self {
        Self {
            class: format!("memory {}", kind.label()),
            node: None,
            binder_types: none,
            binder_type_nodes: None,
            memory_model: Some(memory_model),
            memory_step: Some(kind),
        }
    }

    pub(super) fn with_binder_type_nodes(mut self, nodes: Vec<NodeKey>) -> Self {
        self.binder_type_nodes = Some(nodes);
        self
    }
}

/// The independent checked catalog for a refinement's concrete and abstract
/// subjects. Each side is ordered by alias-free UTF-8 class spelling.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RefinementClassCatalog {
    concrete: Vec<RefinementCatalogClass>,
    abstract_side: Vec<RefinementCatalogClass>,
}

impl RefinementClassCatalog {
    /// Concrete classes, complete for the selected concrete subject.
    pub fn concrete(&self) -> &[RefinementCatalogClass] {
        &self.concrete
    }

    /// Abstract classes, complete for the selected abstract subject.
    pub fn abstract_side(&self) -> &[RefinementCatalogClass] {
        &self.abstract_side
    }

    pub(super) fn from_sides(
        concrete: Vec<RefinementCatalogClass>,
        abstract_side: Vec<RefinementCatalogClass>,
    ) -> Self {
        Self {
            concrete: canonical(concrete),
            abstract_side: canonical(abstract_side),
        }
    }
}

/// One catalog class lowered to the package graph's node keys (FR-375).
#[derive(Clone, Eq, PartialEq)]
pub enum KeyedCatalogClass {
    /// A declared class: its node and its binder types, in binder-record
    /// order.
    Declared {
        /// Alias-free class spelling.
        class: String,
        /// The class node's key.
        node: NodeKey,
        /// The binder types' node keys.
        binder_types: Vec<NodeKey>,
        /// True when the class node belongs to an imported package.
        dependency: Option<String>,
    },
    /// A source-default memory class, which has no node.
    Memory(KeyedMemoryClass),
}

impl DebugWith for KeyedCatalogClass {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Declared {
                class,
                node,
                binder_types,
                dependency,
            } => f
                .debug_struct("Declared")
                .field("class", &class)
                .field("node", &NodeKeyDebug(node, table))
                .field("binder_types", &NodeList(binder_types.iter(), table))
                .field("dependency", &dependency)
                .finish(),
            Self::Memory(value0) => f.debug_tuple("Memory").field(&value0).finish(),
        }
    }
}

impl std::fmt::Debug for KeyedCatalogClass {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// A source-default memory class of a keyed catalog.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum KeyedMemoryClass {
    /// `memory drain` of one source-default model.
    Drain(MemoryModelName),
    /// `memory flush`, a `tso` class.
    Flush,
}

impl KeyedCatalogClass {
    /// Alias-free class spelling.
    pub fn class(&self) -> &str {
        match self {
            Self::Declared { class, .. } => class,
            Self::Memory(KeyedMemoryClass::Drain(_)) => "memory drain",
            Self::Memory(KeyedMemoryClass::Flush) => "memory flush",
        }
    }
}

/// A refinement's class catalog lowered to node keys, each side in the
/// checked catalog's canonical order.
#[derive(Clone, Default, Eq, PartialEq)]
pub struct KeyedClassCatalog {
    pub(crate) concrete: Vec<KeyedCatalogClass>,
    pub(crate) abstract_side: Vec<KeyedCatalogClass>,
}

filament_semantic_value::debug_with_struct!(KeyedClassCatalog, "KeyedClassCatalog" { concrete: with, abstract_side: with });

impl KeyedClassCatalog {
    /// Concrete classes.
    pub fn concrete(&self) -> &[KeyedCatalogClass] {
        &self.concrete
    }

    /// Abstract classes.
    pub fn abstract_side(&self) -> &[KeyedCatalogClass] {
        &self.abstract_side
    }

    /// Every class node and binder-type key, ascending and once each: the
    /// catalog's share of the refinement node's local `dependencies`.
    pub fn node_keys(&self) -> Vec<&NodeKey> {
        let keys: std::collections::BTreeSet<&NodeKey> = self
            .concrete
            .iter()
            .chain(&self.abstract_side)
            .flat_map(|class| match class {
                KeyedCatalogClass::Declared {
                    node,
                    binder_types,
                    dependency,
                    ..
                } => dependency
                    .is_none()
                    .then_some(node)
                    .into_iter()
                    .chain(
                        dependency
                            .is_none()
                            .then_some(binder_types.iter())
                            .into_iter()
                            .flatten(),
                    )
                    .collect(),
                KeyedCatalogClass::Memory(_) => Vec::new(),
            })
            .collect();
        keys.into_iter().collect()
    }
}

fn canonical(mut classes: Vec<RefinementCatalogClass>) -> Vec<RefinementCatalogClass> {
    let model =
        |class: &RefinementCatalogClass| class.memory_model.map_or("", MemoryModelName::label);
    classes.sort_by(|left, right| {
        (left.class.as_bytes(), model(left).as_bytes())
            .cmp(&(right.class.as_bytes(), model(right).as_bytes()))
    });
    classes
}

/// Why a class catalog could not be built.
#[derive(Debug)]
pub(crate) enum CatalogFailure {
    /// A broken checker invariant.
    Fault(InternalFault),
    /// The kernel stop of an operation the catalog ran.
    Stopped(Stop),
}

impl From<InternalFault> for CatalogFailure {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

impl From<Stop> for CatalogFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// FR-432's attempt record of `operation` on `owner`: the owner's reference
/// type, each parameter's type, then the result type when one is declared,
/// copied under `exact`.
pub(super) fn attempt_record(
    owner: &filament_exact::EffectiveId,
    operation: &filament_checked::model::operation::OperationDeclaration,
    exact: Exact<'_>,
) -> Result<Vec<ValueType>, Stop> {
    let (bounds, storage) = (exact.bounds(), exact.storage());
    let mut record = vec![ValueType::Reference(owner.clone())];
    for (_, value_type) in operation.parameters() {
        record.push(value_type.checked_copy(bounds, storage)?);
    }
    if let Some(result) = operation.result() {
        record.push(result.checked_copy(bounds, storage)?);
    }
    Ok(record)
}

/// Add the selected model's operation classes: one per effective operation
/// of each operation owner (object type, state machine or process), named
/// `<Owner>::<operation>` and keyed by the owner's declaration, so an
/// operation an ancestor declares is a class of every owner that inherits it
/// (FSpec FR-375 "The concrete catalog covers the selected concrete model's
/// operation classes"). The binder record is FR-432's attempt record:
/// the owner's reference type, each parameter's type, then the result type
/// when one is declared.
pub(super) fn add_model_operations(
    classes: &mut BTreeMap<CatalogKey, RefinementCatalogClass>,
    alias: &str,
    model: &super::super::lowering::AdmittedModel,
    operations: &filament_checked::model::operation::OperationTable,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    exact: Exact<'_>,
) -> Result<(), CatalogFailure> {
    let fault = |invariant: &'static str| {
        filament_semantic_value::catalog::InternalFault::new(
            "check.refinement-class-catalog",
            invariant,
        )
    };
    if model.alias() != Some(alias) {
        return Err(fault("selected-model-alias-matches-catalog-subject").into());
    }
    for (owner_key, owner) in model.operation_owners() {
        if types.object_type(owner.clone()).is_none() {
            return Err(fault("selected-model-object-has-checked-type").into());
        }
        if owner_key.package != model.selection().identity {
            return Err(fault("operation-owner-belongs-to-selected-model").into());
        }
        let Some(owner_name) =
            crate::model::intake::type_identity_segment(&owner_key.package, &owner_key.node)
        else {
            return Err(fault(
                "selected-model-object-has-alias-free-identity-segment",
            )
            .into());
        };
        let effective =
            operations.effective(types, owner.clone(), exact.bounds(), exact.storage())?;
        for (_, operation) in effective {
            let class = format!("{owner_name}::{}", operation.name());
            let entry = RefinementCatalogClass::declared(
                class,
                RefinementCatalogNode::Operation(owner_key.clone()),
                exact.retain(attempt_record(&owner, operation, exact)?)?,
            );
            if classes.insert(entry.catalog_key(), entry).is_some() {
                return Err(fault("selected-model-operation-classes-are-unique").into());
            }
        }
    }
    Ok(())
}

/// Build both sides of the class catalog from the checked subjects and the
/// checked protocol clauses in the declaring package.
pub(super) struct CatalogBuildInput<'a> {
    pub(super) concrete_alias: &'a str,
    pub(super) concrete_model: &'a super::super::lowering::AdmittedModel,
    pub(super) abstract_alias: &'a str,
    pub(super) abstract_model: &'a super::super::lowering::AdmittedModel,
    pub(super) abstract_classes: Option<&'a super::ProtocolClasses>,
    pub(super) declarations: &'a crate::check::state_clause::ClauseDeclarations<'a>,
    pub(super) protocols: &'a [super::ProtocolView<'a>],
    pub(super) has_abstract_protocol: bool,
    pub(super) exact: Exact<'a>,
}

pub(super) fn build(
    input: CatalogBuildInput<'_>,
) -> Result<Option<RefinementClassCatalog>, CatalogFailure> {
    let CatalogBuildInput {
        concrete_alias,
        concrete_model,
        abstract_alias,
        abstract_model,
        abstract_classes,
        declarations,
        protocols,
        has_abstract_protocol,
        exact,
    } = input;
    if !has_abstract_protocol && protocols.is_empty() {
        return Ok(None);
    }

    let mut concrete = BTreeMap::new();
    let mut abstract_side = BTreeMap::new();
    add_model_operations(
        &mut concrete,
        concrete_alias,
        concrete_model,
        declarations.scope.operations(),
        declarations.scope.types(),
        exact,
    )?;
    if !has_abstract_protocol {
        add_model_operations(
            &mut abstract_side,
            abstract_alias,
            abstract_model,
            declarations.scope.operations(),
            declarations.scope.types(),
            exact,
        )?;
    }

    let types = declarations.scope.types();
    for view in protocols {
        let Some(checked) = view.checked else {
            continue;
        };
        let Some(over) = view
            .form
            .binders
            .iter()
            .find(|binder| binder.kind == fsl_forms::BinderKind::Input)
        else {
            return Err(InternalFault::new(
                "check.refinement-class-catalog",
                "checked-protocol-has-over-parameter",
            )
            .into());
        };
        let over = crate::check::type_form::resolve_form(
            &declarations
                .scope
                .for_declaration(&view.form.name.name, exact),
            &over.value_type,
        )
        .map_err(|error| match error.fault {
            crate::check::type_form::TypeFormFault::Stopped(stop) => CatalogFailure::Stopped(stop),
            _ => InternalFault::new(
                "check.refinement-class-catalog",
                "checked-protocol-over-type-resolves",
            )
            .into(),
        })?;
        let ValueType::Reference(context) = &over else {
            continue;
        };
        if !concrete_model
            .object_types()
            .any(|(_, object)| object == *context)
        {
            continue;
        }
        let classes = super::ProtocolClasses::of(view.form, checked, view.attempts, types, exact)?;
        for class in classes.catalog_classes(exact)? {
            insert(&mut concrete, class)?;
        }
    }

    if has_abstract_protocol {
        let Some(classes) = abstract_classes else {
            return Err(InternalFault::new(
                "check.refinement-class-catalog",
                "selected-abstract-protocol-has-checked-class-table",
            )
            .into());
        };
        for class in classes.catalog_classes(exact)? {
            insert(&mut abstract_side, class)?;
        }
    }

    let catalog = RefinementClassCatalog::from_sides(
        concrete.into_values().collect(),
        abstract_side.into_values().collect(),
    );
    let has_protocol_or_memory_class =
        catalog
            .concrete
            .iter()
            .chain(&catalog.abstract_side)
            .any(|class| {
                class.memory_model.is_some()
                    || matches!(
                        class.node,
                        Some(
                            RefinementCatalogNode::ProtocolNode { .. }
                                | RefinementCatalogNode::Channel { .. }
                                | RefinementCatalogNode::Role { .. }
                                | RefinementCatalogNode::Trigger(_)
                                | RefinementCatalogNode::Imported { .. }
                        )
                    )
            });
    Ok(has_protocol_or_memory_class.then_some(catalog))
}

fn insert(
    classes: &mut BTreeMap<CatalogKey, RefinementCatalogClass>,
    class: RefinementCatalogClass,
) -> Result<(), filament_semantic_value::catalog::InternalFault> {
    match classes.entry(class.catalog_key()) {
        std::collections::btree_map::Entry::Vacant(entry) => {
            entry.insert(class);
        }
        std::collections::btree_map::Entry::Occupied(entry) if entry.get() == &class => {}
        std::collections::btree_map::Entry::Occupied(_) => {
            return Err(filament_semantic_value::catalog::InternalFault::new(
                "check.refinement-class-catalog",
                "duplicate-subject-class-facts-agree",
            ));
        }
    }
    Ok(())
}
