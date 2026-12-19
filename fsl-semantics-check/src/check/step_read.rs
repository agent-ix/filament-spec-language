// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828: the protocol step identity reads and their identity types.
//!
//! A temporal clause reads one identity of a protocol step with the reserved
//! intrinsics `filament::protocol::message(N)`, `delivery(N)` and `effect(N)`,
//! whose argument is a node reference `Protocol::Node`, never a value. The
//! read checks to the existing `NodeKind::StepRead` and is typed an `Option`
//! of a step identity. The identity types
//! `filament::protocol::Message`, `Delivery` and `EffectOccurrence` are
//! represented by a [`ValueType::Composite`] whose key is the identity type
//! node the package emits for the kind. Both evaluator routes use its one
//! opaque bytes slot, declared by [`identity_declaration`].

use std::collections::BTreeMap;

use filament_checked::node::StepIdentityField;
use filament_exact::{
    Bounds, NodeKey, PathSegment, PathSegmentView, Stop, StorageBudget, ValueType,
};
use filament_semantic_value::protocol::ProtocolNodeKind;
use ix_trace_rs::implements;

use super::protocol_clause::ProtocolDraft;
use filament_checked::model::protocol::ProtocolNodeId;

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

/// The identity a reserved type name spells.
#[ix_trace_rs::string_edge]
pub(crate) fn identity_named(name: &str) -> Option<StepIdentityField> {
    Some(match name.strip_prefix("filament::protocol::")? {
        "Message" => StepIdentityField::Message,
        "Delivery" => StepIdentityField::Delivery,
        "EffectOccurrence" => StepIdentityField::Effect,
        _ => return None,
    })
}

/// The spelling of `kind` in its identity type node's path and declaration
/// name, which names the identity (`effect-occurrence`), not the read
/// intrinsic [`field_wire`] spells.
#[implements("FSpec-FR-828-AC-1")]
pub(crate) const fn identity_spelling(kind: StepIdentityField) -> &'static str {
    match kind {
        StepIdentityField::Message => "message",
        StepIdentityField::Delivery => "delivery",
        StepIdentityField::Effect => "effect-occurrence",
    }
}

/// The canonical identity type of `kind` in `package`, its key built under
/// `bounds` and `storage`.
///
/// # Errors
///
/// The [`Stop`] of building the key, a semantic one when `package` cannot
/// form an admitted node key.
#[implements("FSpec-FR-828-AC-1")]
pub fn identity_value_type(
    kind: StepIdentityField,
    package: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ValueType, Stop> {
    identity_key(kind, package, bounds, storage).map(ValueType::Composite)
}

/// The identity type node of `kind` in `package`, built under `bounds` and
/// `storage`.
fn identity_key(
    kind: StepIdentityField,
    package: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, Stop> {
    NodeKey::construct(
        package.to_owned(),
        vec![
            PathSegment::Text("protocol".to_owned()),
            PathSegment::Text("step_identity_type".to_owned()),
            PathSegment::Text(identity_spelling(kind).to_owned()),
        ],
        0,
        bounds,
        storage,
    )
}

/// The kind `value_type` is the checker-local type of, if it is one.
pub(crate) fn identity_of_type(value_type: &ValueType) -> Option<StepIdentityField> {
    let ValueType::Composite(key) = value_type else {
        return None;
    };
    identity_of_key(key)
}

/// The kind whose identity type node `key` is.
#[implements("FSpec-FR-828-AC-1")]
pub fn identity_of_key(key: &NodeKey) -> Option<StepIdentityField> {
    let mut path = key.view().path();
    let (
        Some(PathSegmentView::Text("protocol")),
        Some(PathSegmentView::Text("step_identity_type")),
        Some(PathSegmentView::Text(c)),
        None,
    ) = (path.next(), path.next(), path.next(), path.next())
    else {
        return None;
    };
    [
        StepIdentityField::Message,
        StepIdentityField::Delivery,
        StepIdentityField::Effect,
    ]
    .into_iter()
    .find(|kind| identity_spelling(*kind) == c)
}

/// The shared runtime declaration for an opaque identity: one slot holding
/// its injective, length-framed occurrence encoding. The declaration key
/// retains the identity kind, including inside options and equality plans.
#[implements("FSpec-FR-322-AC-481", "FSpec-FR-828-AC-3")]
pub fn identity_declaration(
    kind: StepIdentityField,
    package: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_semantic_value::declaration::CompositeDeclaration, Stop> {
    use filament_semantic_value::declaration::{CompositeDeclaration, CompositeShape};
    let key = identity_key(kind, package, bounds, storage)?;
    Ok(CompositeDeclaration::new(
        key,
        identity_spelling(kind),
        CompositeShape::Tuple(vec![ValueType::Bytes]),
    ))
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
        protocols: &[ProtocolDraft],
        index_of: impl Fn(&str) -> Option<usize>,
    ) -> Self {
        let mut table = BTreeMap::new();
        for protocol in protocols {
            let Some(index) = index_of(&protocol.name) else {
                continue;
            };
            let controls = protocol
                .controls
                .controls()
                .iter()
                .map(|control| Control {
                    path: control.path().to_vec(),
                    name: control.name().to_owned(),
                    node: control.node(),
                    kind: control.kind(),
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
