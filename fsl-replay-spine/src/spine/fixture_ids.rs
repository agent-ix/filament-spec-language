// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural identity fixtures for the spine tests: distinct, well-formed
//! ids for tests that need an id value and no particular declaration.

use filament_exact::{EffectiveId, OriginalDeclarationKey};

include!("fixture_node_ids.rs");

/// A distinct fixture effective type.
pub(crate) fn effective(seed: u8) -> EffectiveId {
    EffectiveId::new(
        None,
        OriginalDeclarationKey::new("fixture".to_owned(), format!("e{seed}")),
    )
}
