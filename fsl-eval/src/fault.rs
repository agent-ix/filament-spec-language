// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of evaluator fault identities.

use filament_semantic_value::catalog::InternalFault;

/// Builds one stable internal-fault identity.
pub(crate) fn identity(stage: &'static str, invariant: &'static str) -> InternalFault {
    InternalFault::new(stage, invariant)
}

/// Builds the temporal scan planner's stable fault.
pub(crate) fn temporal_plan(invariant: &'static str) -> InternalFault {
    identity("eval.temporal", invariant)
}
