// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural fixture identities for `fsl-engine-statistical`'s tests.

#![allow(dead_code)]

use filament_exact::{
    Bounds, Cancel, EffectiveId, NodeKey, OriginalDeclarationKey, PathSegment, StorageBudget,
    StorageClass, UniverseId, VariantId,
};

use crate::statistical::numbers::fixture::limits;

/// Generous value limits and a builder owner, never cancelled, for fixtures
/// that construct kernel values outside a route.
fn context() -> (Bounds, StorageBudget) {
    (
        Bounds::new(limits(), Cancel::new()),
        StorageBudget::new(StorageClass::Builder, 1 << 24),
    )
}

/// A structural fixture node identity named by `seed`.
pub(crate) fn node_key(seed: impl AsRef<[u8]>) -> NodeKey {
    let (bounds, storage) = context();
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
    let (bounds, storage) = context();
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
    let (bounds, storage) = context();
    UniverseId::construct(node_key(seed), &bounds, &storage)
        .expect("a fixture universe identity is admitted")
}

/// A structural fixture variant identity of `seed`'s node.
pub(crate) fn variant_id(seed: impl AsRef<[u8]>) -> VariantId {
    let (bounds, storage) = context();
    VariantId::construct(node_key(seed), "case".to_owned(), &bounds, &storage)
        .expect("a fixture variant case is non-empty")
}
