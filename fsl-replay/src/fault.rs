// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of replay's internal faults.

use filament_semantic_value::catalog::InternalFault as FaultIdentity;

use crate::execute::ReplayRefusal;

/// Builds a source-free replay fault with the stable SV identity.
pub(crate) fn fault(invariant: &'static str) -> ReplayRefusal {
    ReplayRefusal::Fault(FaultIdentity::new("replay", invariant))
}

