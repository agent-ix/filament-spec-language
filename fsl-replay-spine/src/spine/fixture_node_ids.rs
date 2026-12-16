// SPDX-License-Identifier: AGPL-3.0-or-later
// Structural node and universe identities for native Spine and Replay fixtures.

use filament_exact::{NodeKey, PathSegment, UniverseId};

/// A distinct fixture node under the package `fixture`.
pub(crate) fn node(seed: u8) -> NodeKey {
    NodeKey::new("fixture", vec![PathSegment::Text(format!("n{seed}"))], 0)
        .expect("a fixture node key is well formed")
}

/// A distinct fixture universe.
pub(crate) fn universe(seed: u8) -> UniverseId {
    UniverseId::new(node(seed))
}
