// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of conformance fault outcomes.

use filament_eval::CallFailure;
use filament_semantic_value::catalog::InternalFault;

/// Builds the controlled backend fault used by the conformance matrix.
pub(crate) fn backend() -> CallFailure {
    CallFailure::Fault(InternalFault::new(
        "fsl-conformance",
        "the fault-injecting backend faults on every call",
    ))
}
