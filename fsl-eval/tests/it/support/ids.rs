// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural fixture identities for `fsl-eval`'s integration tests.

use filament_exact::{EffectiveId, NodeKey, PathSegment, UniverseId, VariantId};

use super::kernel;

/// A structural fixture node identity named by `seed`.
pub(crate) fn node_key(seed: impl AsRef<[u8]>) -> NodeKey {
    kernel::built(kernel::node_key(
        "fixture",
        vec![PathSegment::Text(format!("{:?}", seed.as_ref()))],
        0,
    ))
}

/// A structural fixture effective declaration identity named by `seed`.
pub(crate) fn effective_id(seed: impl AsRef<[u8]>) -> EffectiveId {
    kernel::effective_id(
        None,
        kernel::original_key("fixture", format!("{:?}", seed.as_ref())),
    )
}

/// A structural fixture universe identity named by `seed`.
pub(crate) fn universe_id(seed: impl AsRef<[u8]>) -> UniverseId {
    kernel::universe_id(node_key(seed))
}

/// A structural fixture variant identity of `seed`'s node.
pub(crate) fn variant_id(seed: impl AsRef<[u8]>) -> VariantId {
    kernel::built(kernel::variant_id(node_key(seed), "case"))
}

/// An unused record supplying one node to a hand-built fixture package.
pub(crate) fn declared_type() -> filament_semantic_value::declaration::CompositeDeclaration {
    filament_semantic_value::declaration::CompositeDeclaration::new(
        node_key(b"fixture-placeholder"),
        "FixturePlaceholder",
        filament_semantic_value::declaration::CompositeShape::Record(vec![]),
    )
}

/// A node identity as its wire JSON.
pub(crate) fn node_json(key: &NodeKey) -> serde_json::Value {
    fsl_foundation::node_wire::node_key_to_json(key, &kernel::bounds(), &kernel::storage())
        .expect("a fixture node key encodes")
}

/// An effective declaration identity as FR-201's recursive record.
pub(crate) fn effective_json(id: &EffectiveId) -> serde_json::Value {
    id.owner_chain()
        .iter()
        .fold(serde_json::Value::Null, |owner, original| {
            serde_json::json!({"original": {"node": original.node(), "package": original.package()},
                "owner_effective_type": owner})
        })
}
