// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828: the protocol step identity reads and their identity types.
//!
//! A temporal clause reads one identity of a protocol step with the reserved
//! intrinsics `filament::protocol::message(N)`, `delivery(N)` and `effect(N)`,
//! whose argument is a node reference `Protocol::Node`, never a value. The
//! read checks to the existing `NodeKind::StepRead` and is typed an `Option`
//! of a step identity. The identity types
//! `filament::protocol::Message`, `Delivery` and `EffectOccurrence` are
//! checker-local: a [`ValueType::Composite`] whose key is the identity type
//! node the package emits for the kind, so no `ValueType` variant exists for
//! them and a type that reaches any other composite lookup finds no
//! declaration.

use std::collections::BTreeMap;

use filament_checked::node::StepIdentityField;
use filament_exact::{NodeKey, PathSegment, ValueType};
use filament_semantic_value::protocol::ProtocolNodeKind;
use ix_trace_rs::implements;

use super::protocol_clause::{CheckedProtocol, ProtocolNodeId};

/// The reserved call spelling of a step identity read.
#[ix_trace_rs::string_edge]
pub(crate) fn field_named(name: &str) -> Option<StepIdentityField> {
    Some(match name.strip_prefix("filament::protocol::")? {
        "message" => StepIdentityField::Message,
        "delivery" => StepIdentityField::Delivery,
        "effect" => StepIdentityField::Effect,
        _ => return None,
    })
}

/// The spelling of `field` in a read carrier's node path.
pub(crate) const fn field_wire(field: StepIdentityField) -> &'static str {
    match field {
        StepIdentityField::Message => "message",
        StepIdentityField::Delivery => "delivery",
        StepIdentityField::Effect => "effect",
    }
}

/// A step identity type (FSpec FR-322 "Protocol step identity reads").
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum IdentityKind {
    /// `filament::protocol::Message`.
    Message,
    /// `filament::protocol::Delivery`.
    Delivery,
    /// `filament::protocol::EffectOccurrence`.
    EffectOccurrence,
}

impl IdentityKind {
    /// The kind a reserved type name spells.
    #[ix_trace_rs::string_edge]
    pub(crate) fn named(name: &str) -> Option<Self> {
        Some(match name.strip_prefix("filament::protocol::")? {
            "Message" => Self::Message,
            "Delivery" => Self::Delivery,
            "EffectOccurrence" => Self::EffectOccurrence,
            _ => return None,
        })
    }

    /// The kind a read of `field` yields.
    pub(crate) const fn of_field(field: StepIdentityField) -> Self {
        match field {
            StepIdentityField::Message => Self::Message,
            StepIdentityField::Delivery => Self::Delivery,
            StepIdentityField::Effect => Self::EffectOccurrence,
        }
    }

    /// The field whose reads yield this kind.
    pub(crate) const fn field(self) -> StepIdentityField {
        match self {
            Self::Message => StepIdentityField::Message,
            Self::Delivery => StepIdentityField::Delivery,
            Self::EffectOccurrence => StepIdentityField::Effect,
        }
    }

    /// The kind's wire spelling, the last segment of its node path.
    pub(crate) const fn wire(self) -> &'static str {
        match self {
            Self::Message => "message",
            Self::Delivery => "delivery",
            Self::EffectOccurrence => "effect-occurrence",
        }
    }

    /// The checker-local type of this kind in `package`.
    pub(crate) fn value_type(self, package: &str) -> Option<ValueType> {
        let key = NodeKey::new(
            package,
            vec![
                PathSegment::Text("protocol".to_owned()),
                PathSegment::Text("step_identity_type".to_owned()),
                PathSegment::Text(self.wire().to_owned()),
            ],
            0,
        )
        .ok()?;
        Some(ValueType::Composite(key))
    }

    /// The kind `value_type` is the checker-local type of, if it is one.
    pub(crate) fn of_type(value_type: &ValueType) -> Option<Self> {
        let ValueType::Composite(key) = value_type else {
            return None;
        };
        Self::of_key(key)
    }

    /// The kind whose identity type node `key` is.
    pub(crate) fn of_key(key: &NodeKey) -> Option<Self> {
        let path = key.path();
        let [PathSegment::Text(a), PathSegment::Text(b), PathSegment::Text(c)] = path.as_slice()
        else {
            return None;
        };
        if a != "protocol" || b != "step_identity_type" {
            return None;
        }
        [Self::Message, Self::Delivery, Self::EffectOccurrence]
            .into_iter()
            .find(|kind| kind.wire() == c)
    }
}

/// The step an identity read reaches, once resolved.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ResolvedStep {
    /// The protocol declaration's index among the unit's protocols.
    pub(crate) protocol: usize,
    /// The control node.
    pub(crate) node: ProtocolNodeId,
}

/// Why a read's node reference does not resolve.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum TargetRefusal {
    /// The protocol or the node names nothing of the unit
    /// (`missing_declaration`/`missing-name`).
    Missing(String),
    /// The node is not of a kind the read admits
    /// (`ill_typed`/`operator-ineligible`).
    Kind(&'static str),
}

#[derive(Clone, Debug)]
struct Control {
    path: Vec<String>,
    name: String,
    node: ProtocolNodeId,
    kind: ProtocolNodeKind,
}

/// The unit's protocols' control nodes, for resolving a read's node
/// reference (FSpec FR-828 "Surface syntax").
#[derive(Clone, Debug, Default)]
pub(crate) struct StepReadTargets {
    package: String,
    protocols: BTreeMap<String, (usize, Vec<Control>)>,
}

impl StepReadTargets {
    /// The control nodes of `protocols`, each with the declaration index
    /// `index_of` gives its name.
    pub(crate) fn of(
        package: &str,
        protocols: &[CheckedProtocol],
        index_of: impl Fn(&str) -> Option<usize>,
    ) -> Self {
        let mut table = BTreeMap::new();
        for protocol in protocols {
            let Some(index) = index_of(&protocol.name) else {
                continue;
            };
            let controls = protocol
                .controls
                .controls
                .iter()
                .map(|control| Control {
                    path: control.path.clone(),
                    name: control.name.clone(),
                    node: control.node,
                    kind: control.kind,
                })
                .collect();
            table
                .entry(protocol.name.clone())
                .or_insert((index, controls));
        }
        Self {
            package: package.to_owned(),
            protocols: table,
        }
    }

    /// The package the identity types are minted in.
    pub(crate) fn package(&self) -> &str {
        &self.package
    }

    /// The step `segments` (`Protocol::Node`, the node as the protocol's own
    /// controls name it) names, for a read of `field`.
    #[implements("FSpec-FR-828-AC-2")]
    pub(crate) fn resolve(
        &self,
        field: StepIdentityField,
        segments: &[String],
    ) -> Result<ResolvedStep, TargetRefusal> {
        let spelled = segments.join("::");
        let Some((protocol, rest)) = segments.split_first() else {
            return Err(TargetRefusal::Missing(spelled));
        };
        let Some((index, controls)) = self.protocols.get(protocol) else {
            return Err(TargetRefusal::Missing(spelled));
        };
        let mut found = controls.iter().filter(|control| match rest {
            [name] => control.name == *name,
            _ => control.path.as_slice() == rest,
        });
        let (Some(control), None) = (found.next(), found.next()) else {
            return Err(TargetRefusal::Missing(spelled));
        };
        let admitted = match field {
            StepIdentityField::Message => {
                matches!(
                    control.kind,
                    ProtocolNodeKind::Send | ProtocolNodeKind::Receive
                )
            }
            StepIdentityField::Delivery => matches!(control.kind, ProtocolNodeKind::Receive),
            StepIdentityField::Effect => matches!(control.kind, ProtocolNodeKind::Effect),
        };
        if admitted {
            Ok(ResolvedStep {
                protocol: *index,
                node: control.node,
            })
        } else {
            Err(TargetRefusal::Kind(control.kind.label()))
        }
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;
