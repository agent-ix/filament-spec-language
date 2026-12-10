// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-338's closure certificate and FR-339's component certificate: the data
//! an EN-1 holding outcome carries and the checker reads, with the ordered
//! byte form and the traits that walk nested components on a heap stack.

use std::{convert::Infallible, fmt, marker::PhantomData};

use fsl_eval::automaton::AutomatonStateKey;
use fsl_eval::simulation::StateKey;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};
use ix_trace_rs::implements;
use serde::{ser::SerializeStruct, Serialize, Serializer};
use serde_json::ser::{CompactFormatter, Formatter};

/// One product state of a certificate: its model state's
/// `filament.simulation.state-key/v1` state key and its automaton state's
/// canonical key.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ProductStateRef {
    /// The model state's complete canonical key bytes.
    pub model_state: StateKey,
    /// The translation's canonical key of the automaton state.
    pub automaton_state: AutomatonStateKey,
}

impl Serialize for ProductStateRef {
    /// `{"model_state": <base64url key octets>, "automaton_state": <base64url
    /// key octets>}`; base64url is FR-331's transport of the octets.
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use base64::Engine as _;
        let mut object = serializer.serialize_struct("ProductStateRef", 2)?;
        object.serialize_field(
            "model_state",
            &crate::shared_wire::state_key_text(&self.model_state),
        )?;
        let octets = base64::engine::general_purpose::URL_SAFE_NO_PAD
            .encode(self.automaton_state.as_bytes());
        object.serialize_field("automaton_state", &octets)?;
        object.end()
    }
}

/// FR-338's closure certificate: the product states EN-1 explored.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct ClosureCertificate {
    /// The product states, in any order.
    pub states: Vec<ProductStateRef>,
}

/// One component of a component certificate: its product states and the
/// reason no fair accepting cycle stays inside it.
/// Refinement traversal in `Clone`, `PartialEq` and `Debug` uses a heap
/// stack; each state's own trait implementation remains the contract of `K`.
#[derive(Eq, serde::Serialize)]
pub struct Component<K = ProductStateRef> {
    /// The component's product states.
    pub states: Vec<K>,
    /// Why no fair accepting cycle stays inside it.
    pub witness: ComponentWitness<K>,
}

/// FR-339's component certificate: the closure of a liveness (TP-4) proof
/// and a partition of its states into components.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct ComponentCertificate {
    /// The closure FR-338's check reads.
    pub closure: ClosureCertificate,
    /// The components, in topological order.
    pub components: Vec<Component>,
}

impl ComponentCertificate {
    /// Deterministic ordered JSON bytes for comparing complete certificates.
    /// This representation is internal to certificate verification and is
    /// not a replay request schema.
    #[implements("FR-356-AC-14", "FR-126-AC-18")]
    pub fn canonical_bytes(&self) -> Result<Vec<u8>, serde_json::Error> {
        let mut bytes = Vec::new();
        let mut formatter = CompactFormatter;
        formatter
            .begin_object(&mut bytes)
            .map_err(serde_json::Error::io)?;
        ordered_key(&mut bytes, &mut formatter, "closure", true)?;
        serde_json::to_writer(&mut bytes, &self.closure)?;
        ordered_key(&mut bytes, &mut formatter, "components", false)?;
        let mut pending = vec![Ordered::Components(&self.components)];
        while let Some(step) = pending.pop() {
            match step {
                Ordered::Components(components) => {
                    formatter
                        .begin_array(&mut bytes)
                        .map_err(serde_json::Error::io)?;
                    pending.push(Ordered::EndArray);
                    for (index, component) in components.iter().enumerate().rev() {
                        pending.push(Ordered::Component(component));
                        pending.push(Ordered::ArrayValue(index == 0));
                    }
                }
                Ordered::ArrayValue(first) => formatter
                    .begin_array_value(&mut bytes, first)
                    .map_err(serde_json::Error::io)?,
                Ordered::EndArray => formatter
                    .end_array(&mut bytes)
                    .map_err(serde_json::Error::io)?,
                Ordered::EndObject => formatter
                    .end_object(&mut bytes)
                    .map_err(serde_json::Error::io)?,
                Ordered::Component(component) => {
                    formatter
                        .begin_object(&mut bytes)
                        .map_err(serde_json::Error::io)?;
                    ordered_key(&mut bytes, &mut formatter, "states", true)?;
                    serde_json::to_writer(&mut bytes, &component.states)?;
                    ordered_key(&mut bytes, &mut formatter, "witness", false)?;
                    pending.push(Ordered::EndObject);
                    pending.push(Ordered::Witness(&component.witness));
                }
                Ordered::Witness(witness) => {
                    formatter
                        .begin_object(&mut bytes)
                        .map_err(serde_json::Error::io)?;
                    ordered_key(&mut bytes, &mut formatter, "kind", true)?;
                    let kind = match witness {
                        ComponentWitness::Trivial => "trivial",
                        ComponentWitness::MissingAcceptance { .. } => "missing_acceptance",
                        ComponentWitness::UnfairWeak { .. } => "unfair_weak",
                        ComponentWitness::UnfairVisibility { .. } => "unfair_visibility",
                        ComponentWitness::UnfairStrong { .. } => "unfair_strong",
                    };
                    serde_json::to_writer(&mut bytes, kind)?;
                    pending.push(Ordered::EndObject);
                    match witness {
                        ComponentWitness::Trivial => {}
                        ComponentWitness::MissingAcceptance { set } => {
                            ordered_key(&mut bytes, &mut formatter, "set", false)?;
                            serde_json::to_writer(&mut bytes, set)?;
                        }
                        ComponentWitness::UnfairWeak { constraint } => {
                            ordered_key(&mut bytes, &mut formatter, "constraint", false)?;
                            serde_json::to_writer(&mut bytes, constraint)?;
                        }
                        ComponentWitness::UnfairVisibility { constraints, sub }
                        | ComponentWitness::UnfairStrong { constraints, sub } => {
                            ordered_key(&mut bytes, &mut formatter, "constraints", false)?;
                            serde_json::to_writer(&mut bytes, constraints)?;
                            ordered_key(&mut bytes, &mut formatter, "sub", false)?;
                            pending.push(Ordered::Components(sub));
                        }
                    }
                }
            }
        }
        formatter
            .end_object(&mut bytes)
            .map_err(serde_json::Error::io)?;
        Ok(bytes)
    }
}

enum Ordered<'a> {
    Components(&'a [Component]),
    Component(&'a Component),
    Witness(&'a ComponentWitness),
    ArrayValue(bool),
    EndArray,
    EndObject,
}

#[implements("FR-356-AC-14", "FR-126-AC-18")]
fn ordered_key(
    bytes: &mut Vec<u8>,
    formatter: &mut CompactFormatter,
    key: &str,
    first: bool,
) -> Result<(), serde_json::Error> {
    formatter
        .begin_object_key(bytes, first)
        .map_err(serde_json::Error::io)?;
    serde_json::to_writer(&mut *bytes, key)?;
    formatter
        .end_object_key(bytes)
        .map_err(serde_json::Error::io)?;
    formatter
        .begin_object_value(bytes)
        .map_err(serde_json::Error::io)
}

/// A closure, component or SMT proof certificate carried by an EN-1 holding
/// outcome (FR-126).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofCertificate {
    /// A closure certificate for an item checked by FR-338.
    Closure(ClosureCertificate),
    /// A component certificate for a liveness item checked by FR-339.
    Component(ComponentCertificate),
}

/// FR-339's component witness.
/// Its traits walk nested components iteratively, apart from the generic
/// Serde encoding, whose serializer controls the traversal protocol.
#[derive(Eq, serde::Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ComponentWitness<K = ProductStateRef> {
    /// One state with no edge to itself: the component holds no cycle.
    Trivial,
    /// No state of the component lies in acceptance set `set`.
    MissingAcceptance {
        /// The index of the acceptance set.
        set: u32,
    },
    /// The enablement weak constraint at `constraint` is enabled at every
    /// state of the component and taken by no edge with both ends in it.
    UnfairWeak {
        /// The index into the clause's resolved constraints.
        constraint: u32,
    },
    /// Every visibility constraint in `constraints` (ADR-025 MF-2) is
    /// loaded by an edge with both ends in the component and taken by none,
    /// and `sub` partitions the component's states over the subgraph with
    /// every edge that loads one of them removed.
    UnfairVisibility {
        /// The indices of every failing visibility constraint.
        constraints: Vec<u32>,
        /// The refinement's components, in topological order.
        sub: Vec<Component<K>>,
    },
    /// Every strong constraint in `constraints` is taken by no edge with
    /// both ends in the component, and `sub` partitions the component's
    /// states at which none of them is enabled (ADR-019 AM-7).
    UnfairStrong {
        /// The indices of every failing strong constraint.
        constraints: Vec<u32>,
        /// The refinement's components, in topological order.
        sub: Vec<Component<K>>,
    },
}

impl<K> ComponentWitness<K> {
    #[implements("FR-356-AC-14")]
    fn refinement(&self) -> &[Component<K>] {
        match self {
            Self::UnfairVisibility { sub, .. } | Self::UnfairStrong { sub, .. } => sub,
            Self::Trivial | Self::MissingAcceptance { .. } | Self::UnfairWeak { .. } => &[],
        }
    }

    #[implements("FR-356-AC-14")]
    fn copied_head(&self) -> Self {
        match self {
            Self::Trivial => Self::Trivial,
            Self::MissingAcceptance { set } => Self::MissingAcceptance { set: *set },
            Self::UnfairWeak { constraint } => Self::UnfairWeak {
                constraint: *constraint,
            },
            Self::UnfairVisibility { constraints, .. } => Self::UnfairVisibility {
                constraints: constraints.clone(),
                sub: Vec::new(),
            },
            Self::UnfairStrong { constraints, .. } => Self::UnfairStrong {
                constraints: constraints.clone(),
                sub: Vec::new(),
            },
        }
    }

    #[implements("FR-356-AC-14")]
    fn same_head(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Trivial, Self::Trivial) => true,
            (Self::MissingAcceptance { set: left }, Self::MissingAcceptance { set: right }) => {
                left == right
            }
            (Self::UnfairWeak { constraint: left }, Self::UnfairWeak { constraint: right }) => {
                left == right
            }
            (
                Self::UnfairVisibility {
                    constraints: left, ..
                },
                Self::UnfairVisibility {
                    constraints: right, ..
                },
            )
            | (
                Self::UnfairStrong {
                    constraints: left, ..
                },
                Self::UnfairStrong {
                    constraints: right, ..
                },
            ) => left == right,
            _ => false,
        }
    }
}

struct CopyComponents<K>(PhantomData<K>);

impl<'a, K: Clone + 'a> Fold for CopyComponents<&'a K> {
    type Node = &'a Component<K>;
    type Frame = Component<K>;
    type Out = Component<K>;
    type Err = Infallible;

    #[implements("FR-356-AC-14")]
    fn enter(
        &mut self,
        node: Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, Self::Out>, Infallible> {
        let copied = Component {
            states: node.states.clone(),
            witness: node.witness.copied_head(),
        };
        kids.extend(node.witness.refinement());
        Ok(Entered::Open(copied))
    }

    #[implements("FR-356-AC-14")]
    fn exit(
        &mut self,
        mut node: Self::Frame,
        kids: &mut [Self::Out],
    ) -> Result<Self::Out, Infallible> {
        if let ComponentWitness::UnfairVisibility { sub, .. }
        | ComponentWitness::UnfairStrong { sub, .. } = &mut node.witness
        {
            sub.extend(kids.iter_mut().map(|kid| {
                std::mem::replace(
                    kid,
                    Component {
                        states: Vec::new(),
                        witness: ComponentWitness::Trivial,
                    },
                )
            }));
        }
        Ok(node)
    }
}

impl<K: Clone> Clone for Component<K> {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        let Ok(copy) = fold(&mut CopyComponents(PhantomData), self);
        copy
    }
}

impl<K: Clone> Clone for ComponentWitness<K> {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        let mut copy = self.copied_head();
        if let Self::UnfairVisibility { sub, .. } | Self::UnfairStrong { sub, .. } = &mut copy {
            sub.extend(self.refinement().iter().cloned());
        }
        copy
    }
}

#[implements("FR-356-AC-14")]
fn same_components<K: PartialEq>(left: &[Component<K>], right: &[Component<K>]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut pending: Vec<_> = left.iter().zip(right).rev().collect();
    while let Some((left, right)) = pending.pop() {
        if left.states != right.states || !left.witness.same_head(&right.witness) {
            return false;
        }
        let left = left.witness.refinement();
        let right = right.witness.refinement();
        if left.len() != right.len() {
            return false;
        }
        pending.extend(left.iter().zip(right).rev());
    }
    true
}

impl<K: PartialEq> PartialEq for Component<K> {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        same_components(std::slice::from_ref(self), std::slice::from_ref(other))
    }
}

impl<K: PartialEq> PartialEq for ComponentWitness<K> {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        self.same_head(other) && same_components(self.refinement(), other.refinement())
    }
}

enum Shown<'a, K> {
    Component(&'a Component<K>),
    Witness(&'a ComponentWitness<K>),
}

#[implements("FR-356-AC-14")]
fn show_components<K: fmt::Debug>(f: &mut fmt::Formatter<'_>, root: Shown<'_, K>) -> fmt::Result {
    debug_tree(f, root, |node| match node {
        Shown::Component(component) => DebugNode::record(
            "Component",
            [
                ("states", DebugField::Value(&component.states)),
                (
                    "witness",
                    DebugField::Node(Shown::Witness(&component.witness)),
                ),
            ],
        ),
        Shown::Witness(witness) => match witness {
            ComponentWitness::Trivial => DebugNode::unit("Trivial"),
            ComponentWitness::MissingAcceptance { set } => {
                DebugNode::record("MissingAcceptance", [("set", DebugField::Value(set))])
            }
            ComponentWitness::UnfairWeak { constraint } => DebugNode::record(
                "UnfairWeak",
                [("constraint", DebugField::Value(constraint))],
            ),
            ComponentWitness::UnfairVisibility { constraints, sub }
            | ComponentWitness::UnfairStrong { constraints, sub } => DebugNode::record(
                if matches!(witness, ComponentWitness::UnfairStrong { .. }) {
                    "UnfairStrong"
                } else {
                    "UnfairVisibility"
                },
                [
                    ("constraints", DebugField::Value(constraints)),
                    (
                        "sub",
                        DebugField::Nodes(sub.iter().map(Shown::Component).collect()),
                    ),
                ],
            ),
        },
    })
}

impl<K: fmt::Debug> fmt::Debug for Component<K> {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        show_components(f, Shown::Component(self))
    }
}

impl<K: fmt::Debug> fmt::Debug for ComponentWitness<K> {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        show_components(f, Shown::Witness(self))
    }
}

#[cfg(test)]
mod stack_tests;

/// Move the nested components of `witness` onto `out`.
fn take_nested<K>(witness: &mut ComponentWitness<K>, out: &mut Vec<Component<K>>) {
    if let ComponentWitness::UnfairVisibility { sub, .. }
    | ComponentWitness::UnfairStrong { sub, .. } = witness
    {
        out.append(sub);
    }
}

impl<K> Drop for ComponentWitness<K> {
    /// Drops the nested components from a heap stack, so a refinement nested
    /// deeply does not recurse (FR-356-AC-14).
    #[implements("FR-356-AC-14")]
    fn drop(&mut self) {
        let mut pending = Vec::new();
        take_nested(self, &mut pending);
        while let Some(mut component) = pending.pop() {
            take_nested(&mut component.witness, &mut pending);
        }
    }
}
