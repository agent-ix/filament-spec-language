// SPDX-License-Identifier: AGPL-3.0-or-later
// Structural node and universe identities for native Spine and Replay fixtures.

use filament_exact::{NodeKey, PathSegment};

/// A distinct fixture node under the package `fixture`.
pub(crate) fn node(seed: u8) -> NodeKey {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    NodeKey::construct(
        "fixture".to_owned(),
        vec![PathSegment::Text(format!("n{seed}"))],
        0,
        exec.bounds(),
        exec.storage().budget(),
    )
    .expect("a fixture node key is well formed")
}

/// A distinct fixture universe.
pub(crate) fn universe(seed: u8) -> UniverseId {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    UniverseId::construct(node(seed), exec.bounds(), exec.storage().budget())
        .expect("a fixture universe is well formed")
}
