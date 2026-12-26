// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural fixture identities for `fsl-analyze`'s tests.

#![allow(dead_code)]

use filament_exact::{
    EffectiveId, NodeKey, OriginalDeclarationKey, PathSegment, UniverseId, VariantId,
};

/// A structural fixture node identity named by `seed`.
pub(crate) fn node_key(seed: impl AsRef<[u8]>) -> NodeKey {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    NodeKey::construct(
        "fixture".to_owned(),
        vec![PathSegment::Text(format!("{:?}", seed.as_ref()))],
        0,
        bounds,
        storage,
    )
    .expect("a fixture node identity is well formed")
}

/// A structural fixture effective declaration identity named by `seed`.
pub(crate) fn effective_id(seed: impl AsRef<[u8]>) -> EffectiveId {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    let original = OriginalDeclarationKey::construct(
        "fixture".to_owned(),
        format!("{:?}", seed.as_ref()),
        bounds,
        storage,
    )
    .expect("a fixture declaration identity is well formed");
    EffectiveId::construct(
        None,
        original,
        bounds,
        storage,
    )
    .expect("a fixture effective identity is well formed")
}

/// A structural fixture universe identity named by `seed`.
pub(crate) fn universe_id(seed: impl AsRef<[u8]>) -> UniverseId {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    UniverseId::construct(node_key(seed), bounds, storage)
        .expect("a fixture universe identity is well formed")
}

/// A structural fixture variant identity of `seed`'s node.
pub(crate) fn variant_id(seed: impl AsRef<[u8]>) -> VariantId {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    VariantId::construct(node_key(seed), "case".to_owned(), bounds, storage)
        .expect("a fixture variant identity is well formed")
}
