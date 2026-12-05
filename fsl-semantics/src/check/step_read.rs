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
use filament_contract_model::StepIdentityKind;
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

/// The kind a reserved type name spells.
#[ix_trace_rs::string_edge]
pub(crate) fn identity_named(name: &str) -> Option<StepIdentityKind> {
    Some(match name.strip_prefix("filament::protocol::")? {
        "Message" => StepIdentityKind::Message,
        "Delivery" => StepIdentityKind::Delivery,
        "EffectOccurrence" => StepIdentityKind::EffectOccurrence,
        _ => return None,
    })
}

/// The kind a read of `field` yields.
pub(crate) const fn identity_of_field(field: StepIdentityField) -> StepIdentityKind {
    match field {
        StepIdentityField::Message => StepIdentityKind::Message,
        StepIdentityField::Delivery => StepIdentityKind::Delivery,
        StepIdentityField::Effect => StepIdentityKind::EffectOccurrence,
    }
}

/// The field whose reads yield `kind`.
pub(crate) const fn identity_field(kind: StepIdentityKind) -> StepIdentityField {
    match kind {
        StepIdentityKind::Message => StepIdentityField::Message,
        StepIdentityKind::Delivery => StepIdentityField::Delivery,
        StepIdentityKind::EffectOccurrence => StepIdentityField::Effect,
    }
}

/// The checker-local type of `kind` in `package`.
#[implements("FSpec-FR-828-AC-1")]
pub fn identity_value_type(kind: StepIdentityKind, package: &str) -> Option<ValueType> {
    let key = NodeKey::new(
        package,
        vec![
            PathSegment::Text("protocol".to_owned()),
            PathSegment::Text("step_identity_type".to_owned()),
            PathSegment::Text(kind.as_wire().to_owned()),
        ],
        0,
    )
    .ok()?;
    Some(ValueType::Composite(key))
}

/// The kind `value_type` is the checker-local type of, if it is one.
pub(crate) fn identity_of_type(value_type: &ValueType) -> Option<StepIdentityKind> {
    let ValueType::Composite(key) = value_type else {
        return None;
    };
    identity_of_key(key)
}

/// The kind whose identity type node `key` is.
pub(crate) fn identity_of_key(key: &NodeKey) -> Option<StepIdentityKind> {
    let path = key.path();
    let [PathSegment::Text(a), PathSegment::Text(b), PathSegment::Text(c)] = path.as_slice() else {
        return None;
    };
    if a != "protocol" || b != "step_identity_type" {
        return None;
    }
    StepIdentityKind::from_wire(c)
}

/// The operand a same-kind identity equality compares (FSpec FR-828
/// "Comparisons"): an identity value, bare or `Option`, as its `Bytes`
/// encoding with the `Option` kept. The checker types the comparison over
/// `Bytes` because the identity type has no declaration; every other value is
/// borrowed unchanged: only an identity value, a few bytes, is rebuilt.
#[must_use]
#[implements("FSpec-FR-322-AC-481")]
pub fn identity_equality_operand(
    value: &filament_exact::Value,
) -> std::borrow::Cow<'_, filament_exact::Value> {
    use filament_exact::{OptionValue, Value};
    use std::borrow::Cow;
    let bytes_of = |composite: &filament_exact::CompositeValue| match composite.slots() {
        [filament_exact::FieldValue::Present(Value::Bytes(bytes))]
            if identity_of_key(&composite.declaration()).is_some() =>
        {
            Some(Value::Bytes(bytes.clone()))
        }
        _ => None,
    };
    match value {
        Value::Composite(composite) => bytes_of(composite).map_or(Cow::Borrowed(value), Cow::Owned),
        Value::Option(option) if matches!(option.payload_type(), ValueType::Composite(key) if identity_of_key(key).is_some()) => {
            match option.payload() {
                None => Cow::Owned(OptionValue::none(ValueType::Bytes)),
                Some(Value::Composite(composite)) => bytes_of(composite)
                    .and_then(|bytes| OptionValue::present(ValueType::Bytes, bytes).ok())
                    .map_or(Cow::Borrowed(value), Cow::Owned),
                Some(_) => Cow::Borrowed(value),
            }
        }
        _ => Cow::Borrowed(value),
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
