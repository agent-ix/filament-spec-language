// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kernel identities for tests, built under the test route's finite limits.

use filament_exact::{
    Bounds, Identifier, NodeKey, Origin, PathSegment, Role, StorageBudget, StorageClass,
};

/// The finite, never-cancelled bounds and roomy storage every fixture builds under.
fn context() -> (Bounds, StorageBudget) {
    (
        fsl_replay_spine::route::test_bounds(),
        StorageBudget::new(StorageClass::Builder, 1 << 24),
    )
}

/// The lexical identifier `text`.
pub(crate) fn identifier(text: &str) -> Identifier {
    let (bounds, storage) = context();
    Identifier::construct(text.to_owned(), &bounds, &storage).expect("an identifier")
}

/// The node key of `package`, `path` and `ordinal`.
pub(crate) fn node_key(package: &str, path: Vec<PathSegment>, ordinal: u64) -> NodeKey {
    let (bounds, storage) = context();
    NodeKey::construct(package.to_owned(), path, ordinal, &bounds, &storage).expect("a node key")
}

/// The origin of `role` at `ordinal`.
pub(crate) fn origin(role: &str, ordinal: u64) -> Origin {
    let (bounds, storage) = context();
    let role = Role::construct(role.to_owned(), &bounds, &storage).expect("a role");
    Origin::construct(role, ordinal, &bounds, &storage).expect("an origin")
}

/// `origin` with its ordinal moved one on.
pub(crate) fn next_origin(origin: &Origin) -> Origin {
    let (bounds, storage) = context();
    Origin::construct(origin.role().clone(), origin.ordinal() + 1, &bounds, &storage)
        .expect("an origin")
}

/// The declaration identity of `name` in `package`, owned by nothing.
pub(crate) fn effective_id(package: &str, name: &str) -> filament_exact::EffectiveId {
    let (bounds, storage) = context();
    let original = filament_exact::OriginalDeclarationKey::construct(
        package.to_owned(),
        name.to_owned(),
        &bounds,
        &storage,
    )
    .expect("an original declaration key");
    filament_exact::EffectiveId::construct(None, original, &bounds, &storage)
        .expect("an effective identity")
}

/// The object identity `text`.
pub(crate) fn object_id(text: &str) -> filament_exact::ObjectId {
    let (bounds, storage) = context();
    filament_exact::ObjectId::construct(text.to_owned(), &bounds, &storage)
        .expect("an object identity")
}
