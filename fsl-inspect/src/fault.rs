// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of inspection faults.

use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::StageFailure;

use crate::render::RenderCause;

/// Builds a fault raised while rendering an inspected value.
pub(crate) fn render(message: &'static str) -> StageFailure<RenderCause> {
    StageFailure::Fault(InternalFault::new("P", message))
}
