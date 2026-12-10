// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of semantic-core fault identities.

use filament_semantic_value::catalog::InternalFault;

/// Builds the shared in-memory fault identity for a stage and invariant.
pub(crate) fn internal(stage: &'static str, invariant: &'static str) -> InternalFault {
    InternalFault::new(stage, invariant)
}
