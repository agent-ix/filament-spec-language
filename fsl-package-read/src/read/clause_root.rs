// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared refusal for temporal-clause root lookup.

use filament_semantic_value::provenance::OccurrenceKey;

/// A looked-up triple that names no temporal clause root in the package.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("clause root {root_text} names no temporal clause of the package", root_text = fsl_foundation::identity_text::occurrence_for_message(.root))]
pub struct ClauseRootUnresolved {
    /// The looked-up triple.
    pub root: OccurrenceKey,
}

impl ClauseRootUnresolved {
    /// The lookup refusal's tag.
    pub const TAG: &'static str = "clause-root-unresolved";
}
