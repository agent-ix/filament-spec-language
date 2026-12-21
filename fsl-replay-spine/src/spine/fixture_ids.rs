// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural identity fixtures for the spine tests: distinct, well-formed
//! ids for tests that need an id value and no particular declaration.

use filament_exact::{EffectiveId, ObjectId, ObjectReference, OriginalDeclarationKey, UniverseId};

include!("fixture_node_ids.rs");

/// A distinct fixture effective type.
pub(crate) fn effective(seed: u8) -> EffectiveId {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let original = OriginalDeclarationKey::construct(
        "fixture".to_owned(),
        format!("e{seed}"),
        exec.bounds(),
        exec.storage().budget(),
    )
    .expect("a fixture declaration key is well formed");
    EffectiveId::construct(None, original, exec.bounds(), exec.storage().budget())
        .expect("a fixture effective id is well formed")
}

/// The effective type declared by `node` of `package`.
pub(crate) fn effective_of(package: &str, node: &str) -> EffectiveId {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let original = OriginalDeclarationKey::construct(
        package.to_owned(),
        node.to_owned(),
        exec.bounds(),
        exec.storage().budget(),
    )
    .expect("a fixture declaration key is well formed");
    EffectiveId::construct(None, original, exec.bounds(), exec.storage().budget())
        .expect("a fixture effective id is well formed")
}

/// The universe rooted at `root`.
pub(crate) fn universe_of(root: filament_exact::NodeKey) -> UniverseId {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    UniverseId::construct(root, exec.bounds(), exec.storage().budget())
        .expect("a fixture universe is well formed")
}

/// The reference to the object `object` of `object_type` in `universe`.
pub(crate) fn object_reference(
    universe: UniverseId,
    object_type: EffectiveId,
    object: &str,
) -> ObjectReference {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let object = ObjectId::construct(object.to_owned(), exec.bounds(), exec.storage().budget())
        .expect("a fixture object identity is nonempty");
    ObjectReference::construct(
        universe,
        object_type,
        object,
        exec.bounds(),
        exec.storage().budget(),
    )
    .expect("a fixture object reference is well formed")
}

/// The node of `package` named by the single text segment `text`.
pub(crate) fn node_of(package: &str, text: &str) -> filament_exact::NodeKey {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    filament_exact::NodeKey::construct(
        package.to_owned(),
        vec![filament_exact::PathSegment::Text(text.to_owned())],
        0,
        exec.bounds(),
        exec.storage().budget(),
    )
    .expect("a fixture node key is well formed")
}
