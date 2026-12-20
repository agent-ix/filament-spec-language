// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural fixture identities for `fsl-eval`'s tests.

#![allow(dead_code)]

use filament_exact::{
    EffectiveId, NodeKey, OriginalDeclarationKey, PathSegment, UniverseId, VariantId,
};

/// A structural fixture node identity named by `seed`.
pub(crate) fn node_key(seed: impl AsRef<[u8]>) -> NodeKey {
    let (bounds, storage) = crate::test_support::context();
    NodeKey::construct(
        "fixture".to_owned(),
        vec![PathSegment::Text(format!("{:?}", seed.as_ref()))],
        0,
        &bounds,
        &storage,
    )
    .expect("a fixture node identity is well formed")
}

/// A structural fixture effective declaration identity named by `seed`.
pub(crate) fn effective_id(seed: impl AsRef<[u8]>) -> EffectiveId {
    let (bounds, storage) = crate::test_support::context();
    let original = OriginalDeclarationKey::construct(
        "fixture".to_owned(),
        format!("{:?}", seed.as_ref()),
        &bounds,
        &storage,
    )
    .expect("a fixture declaration key is admitted");
    EffectiveId::construct(None, original, &bounds, &storage)
        .expect("a fixture effective identity is admitted")
}

/// A structural fixture universe identity named by `seed`.
pub(crate) fn universe_id(seed: impl AsRef<[u8]>) -> UniverseId {
    let (bounds, storage) = crate::test_support::context();
    UniverseId::construct(node_key(seed), &bounds, &storage)
        .expect("a fixture universe identity is admitted")
}

/// A structural fixture variant identity of `seed`'s node.
pub(crate) fn variant_id(seed: impl AsRef<[u8]>) -> VariantId {
    let (bounds, storage) = crate::test_support::context();
    VariantId::construct(node_key(seed), "case".to_owned(), &bounds, &storage)
        .expect("a fixture variant case is non-empty")
}

/// An unused record supplying one node to a hand-built fixture package.
pub(crate) fn declared_type() -> filament_semantic_value::declaration::CompositeDeclaration {
    filament_semantic_value::declaration::CompositeDeclaration::new(
        node_key(b"fixture-placeholder"),
        "FixturePlaceholder",
        filament_semantic_value::declaration::CompositeShape::Record(vec![]),
    )
}

/// The origin `role`#`ordinal`, built under the fixture limits.
pub(crate) fn origin(role: &str, ordinal: u64) -> filament_exact::Origin {
    let (bounds, storage) = crate::test_support::context();
    let role = filament_exact::Role::construct(role.to_owned(), &bounds, &storage)
        .expect("a fixture role fits");
    filament_exact::Origin::construct(role, ordinal, &bounds, &storage)
        .expect("a fixture origin fits")
}
