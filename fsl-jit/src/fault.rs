// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of JIT backend faults.

use filament_semantic_value::catalog::InternalFault;
use fsl_eval::execution::PrepareFailure;

use crate::translate::Failure;

/// Builds the fault returned while preparing executable entries.
pub(crate) fn prepare(invariant: &'static str) -> PrepareFailure {
    PrepareFailure::Fault(InternalFault::new("FR-560", invariant))
}

/// Builds a fault returned while translating a checked entry.
pub(crate) fn translate(invariant: &'static str) -> Failure {
    Failure::Prepare(PrepareFailure::Fault(InternalFault::new(
        "FR-560", invariant,
    )))
}
