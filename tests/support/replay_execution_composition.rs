// SPDX-License-Identifier: AGPL-3.0-or-later
//! Composition and declaration lookup shared by replay execution tests.

include!("../../fsl-replay-spine/src/spine/composition_fixture.rs");

/// The `declaration` occurrence of the callable `callable` in a package
/// [`compose`]d on this thread.
pub fn composed_declaration(
    callable: &filament_exact::NodeKey,
) -> Option<filament_semantic_value::provenance::OccurrenceKey> {
    DECLARATIONS.with(|declarations| declarations.borrow().get(callable).cloned())
}
