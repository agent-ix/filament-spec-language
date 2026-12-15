// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-375: a refinement's authored rows lowered to the package graph's
//! node keys, which the V2 refinement body names.
//!
//! S4 builds these once every node the rows name is minted: each row
//! expression as a lowered term over its own `parameter` nodes (FR-341's
//! binder encoding, one node per binder at levels `0..n`), each declaration
//! as its node key. The package writer orders them
//! canonically and writes them.

use filament_exact::NodeKey;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug, With};

use crate::check::node_key::LeafTerm;

/// One `population A::p from C::q` row's two population nodes.
#[derive(Clone, Eq, PartialEq)]
#[non_exhaustive]
pub struct KeyedPopulationRow {
    /// The abstract population's node.
    pub abstract_population: NodeKey,
    /// The concrete population's node.
    pub concrete_population: NodeKey,
}

impl DebugWith for KeyedPopulationRow {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            abstract_population,
            concrete_population,
        } = self;
        f.debug_struct("KeyedPopulationRow")
            .field(
                "abstract_population",
                &NodeKeyDebug(abstract_population, table),
            )
            .field(
                "concrete_population",
                &NodeKeyDebug(concrete_population, table),
            )
            .finish()
    }
}

impl std::fmt::Debug for KeyedPopulationRow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// One `object A::T from C::U` row: both type nodes and each visible
/// field's name and lowered expression.
#[derive(Clone, Eq, PartialEq)]
#[non_exhaustive]
pub struct KeyedObjectRow {
    /// The abstract object type's node.
    pub abstract_type: NodeKey,
    /// The concrete object type's node.
    pub concrete_type: NodeKey,
    /// Each visible field's name and lowered expression.
    pub fields: Vec<(String, LeafTerm)>,
}

impl DebugWith for KeyedObjectRow {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            abstract_type,
            concrete_type,
            fields,
        } = self;
        f.debug_struct("KeyedObjectRow")
            .field("abstract_type", &NodeKeyDebug(abstract_type, table))
            .field("concrete_type", &NodeKeyDebug(concrete_type, table))
            .field("fields", &fields)
            .finish()
    }
}

impl std::fmt::Debug for KeyedObjectRow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// One `step` row: its class spelling and node, its target, and the
/// position of the source row it was written as among the refinement's
/// authored step rows.
#[derive(Clone, Eq, PartialEq)]
#[non_exhaustive]
pub struct KeyedStepRow {
    /// The row's class spelling.
    pub source_class: String,
    /// The class node, when the class has one.
    pub source_node: Option<NodeKey>,
    /// The row's right side.
    pub target: KeyedStepTarget,
    /// The row's position among the authored step rows.
    pub source: usize,
}

impl DebugWith for KeyedStepRow {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            source_class,
            source_node,
            target,
            source,
        } = self;
        f.debug_struct("KeyedStepRow")
            .field("source_class", &source_class)
            .field(
                "source_node",
                &source_node.as_ref().map(|key| NodeKeyDebug(key, table)),
            )
            .field("target", &With(target, table))
            .field("source", &source)
            .finish()
    }
}

impl std::fmt::Debug for KeyedStepRow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// A step row's right side, keyed. An argument `None` is `_`.
#[derive(Clone, Eq, PartialEq)]
pub enum KeyedStepTarget {
    /// An abstract operation: its `operation_anchor`, declared target type,
    /// receiver and arguments.
    Operation {
        /// The operation's declared anchor.
        operation: NodeKey,
        /// The operation's declared target type.
        target_type: NodeKey,
        /// The selected receiver term.
        receiver: LeafTerm,
        /// Argument terms in parameter order; `None` spells `_`.
        arguments: Vec<Option<LeafTerm>>,
    },
    /// An abstract protocol step: its alias-free class spelling, its node
    /// when the class has one, and the arguments.
    ProtocolStep {
        /// The alias-free abstract step-class spelling.
        class: String,
        /// The class's node identity, when it has one.
        node: Option<NodeKey>,
        /// Argument terms in class order; `None` spells `_`.
        arguments: Vec<Option<LeafTerm>>,
    },
    /// `stutter`.
    Stutter,
    /// `any`.
    Any,
}

impl DebugWith for KeyedStepTarget {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Operation {
                operation,
                target_type,
                receiver,
                arguments,
            } => f
                .debug_struct("Operation")
                .field("operation", &NodeKeyDebug(operation, table))
                .field("target_type", &NodeKeyDebug(target_type, table))
                .field("receiver", &receiver)
                .field("arguments", &arguments)
                .finish(),
            Self::ProtocolStep {
                class,
                node,
                arguments,
            } => f
                .debug_struct("ProtocolStep")
                .field("class", &class)
                .field("node", &node.as_ref().map(|key| NodeKeyDebug(key, table)))
                .field("arguments", &arguments)
                .finish(),
            Self::Stutter => f.write_str("Stutter"),
            Self::Any => f.write_str("Any"),
        }
    }
}

impl std::fmt::Debug for KeyedStepTarget {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// One `assume` or `ensure` fairness row: the operation's
/// `operation_anchor`, the kind and the granularity.
#[derive(Clone, Eq, PartialEq)]
#[non_exhaustive]
pub struct KeyedFairnessRow {
    /// The operation's `operation_anchor`.
    pub operation: NodeKey,
    /// Weak or strong.
    pub kind: FairnessKind,
    /// Each or whole.
    pub granularity: FairnessGranularity,
}

impl DebugWith for KeyedFairnessRow {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            operation,
            kind,
            granularity,
        } = self;
        f.debug_struct("KeyedFairnessRow")
            .field("operation", &NodeKeyDebug(operation, table))
            .field("kind", &kind)
            .field("granularity", &granularity)
            .finish()
    }
}

impl std::fmt::Debug for KeyedFairnessRow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// One `history` row, keyed (FSpec FR-322 "Refinement row expressions"):
/// the concrete object type's node, the field's name and declared type's
/// node, the `literal` node of its initial value, and each update's
/// concrete operation anchor with its expression.
#[derive(Clone, Eq, PartialEq)]
#[non_exhaustive]
pub struct KeyedHistoryRow {
    /// The concrete object type's node.
    pub concrete_type: NodeKey,
    /// The history field's name.
    pub name: String,
    /// The field's declared type node.
    pub type_node: NodeKey,
    /// The initial value's literal term.
    pub initial: LeafTerm,
    /// Each update's concrete operation anchor and expression.
    pub updates: Vec<(NodeKey, LeafTerm)>,
}

impl DebugWith for KeyedHistoryRow {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            concrete_type,
            name,
            type_node,
            initial,
            updates,
        } = self;
        f.debug_struct("KeyedHistoryRow")
            .field("concrete_type", &NodeKeyDebug(concrete_type, table))
            .field("name", &name)
            .field("type_node", &NodeKeyDebug(type_node, table))
            .field("initial", &initial)
            .field("updates", &updates.len())
            .finish()
    }
}

impl std::fmt::Debug for KeyedHistoryRow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// Every authored row of one refinement, keyed.
#[derive(Clone, Default, Eq, PartialEq)]
#[non_exhaustive]
pub struct KeyedRefinementRows {
    /// `population` rows.
    pub populations: Vec<KeyedPopulationRow>,
    /// `object` rows.
    pub objects: Vec<KeyedObjectRow>,
    /// `step` rows, in declaration order.
    pub steps: Vec<KeyedStepRow>,
    /// `history` rows.
    pub histories: Vec<KeyedHistoryRow>,
    /// `assume` fairness rows.
    pub assume: Vec<KeyedFairnessRow>,
    /// `ensure` fairness rows.
    pub ensure: Vec<KeyedFairnessRow>,
}

filament_semantic_value::debug_with_struct!(KeyedRefinementRows, "KeyedRefinementRows" { populations: with, objects: with, steps: with, histories: with, assume: with, ensure: with });

impl KeyedRefinementRows {
    /// Every row's leaf term: object fields, history initial values and
    /// updates, then step receivers and arguments.
    pub(crate) fn leaves(&self) -> impl Iterator<Item = &LeafTerm> {
        let fields = self
            .objects
            .iter()
            .flat_map(|row| row.fields.iter().map(|(_, expression)| expression));
        let histories = self.histories.iter().flat_map(|row| {
            std::iter::once(&row.initial)
                .chain(row.updates.iter().map(|(_, expression)| expression))
        });
        let steps = self.steps.iter().flat_map(|row| {
            let (receiver, arguments) = match &row.target {
                KeyedStepTarget::Operation {
                    receiver,
                    arguments,
                    ..
                } => (Some(receiver), arguments.as_slice()),
                KeyedStepTarget::ProtocolStep { arguments, .. } => (None, arguments.as_slice()),
                KeyedStepTarget::Stutter | KeyedStepTarget::Any => (None, &[][..]),
            };
            receiver.into_iter().chain(arguments.iter().flatten())
        });
        fields.chain(histories).chain(steps)
    }

    /// Every node of this graph the rows name, which FSpec FR-375 makes the
    /// refinement node's dependencies: each declaration key and each
    /// `reference` an expression term holds (a literal's type is not one).
    pub fn node_keys(&self) -> Vec<&NodeKey> {
        fn term<'a>(keys: &mut Vec<&'a NodeKey>, term: &'a LeafTerm) {
            if let LeafTerm::Reference { target } = term {
                if let Some(key) = target.admitted() {
                    keys.push(key);
                }
            }
        }
        let mut keys = Vec::new();
        for row in &self.populations {
            keys.extend([&row.abstract_population, &row.concrete_population]);
        }
        for row in &self.objects {
            keys.extend([&row.abstract_type, &row.concrete_type]);
            for (_, expression) in &row.fields {
                term(&mut keys, expression);
            }
        }
        for row in &self.histories {
            keys.extend([&row.concrete_type, &row.type_node]);
            term(&mut keys, &row.initial);
            for (operation, expression) in &row.updates {
                keys.push(operation);
                term(&mut keys, expression);
            }
        }
        for row in &self.steps {
            keys.extend(row.source_node.as_ref());
            match &row.target {
                KeyedStepTarget::Operation {
                    operation,
                    target_type,
                    receiver,
                    arguments,
                } => {
                    keys.push(operation);
                    keys.push(target_type);
                    term(&mut keys, receiver);
                    for argument in arguments.iter().flatten() {
                        term(&mut keys, argument);
                    }
                }
                KeyedStepTarget::ProtocolStep {
                    node, arguments, ..
                } => {
                    keys.extend(node.as_ref());
                    for argument in arguments.iter().flatten() {
                        term(&mut keys, argument);
                    }
                }
                KeyedStepTarget::Stutter | KeyedStepTarget::Any => {}
            }
        }
        keys.extend(
            self.assume
                .iter()
                .chain(&self.ensure)
                .map(|row| &row.operation),
        );
        keys
    }
}
