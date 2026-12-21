// SPDX-License-Identifier: AGPL-3.0-or-later
//! [`AdmissionFailure`]'s accessors and its internal-fault constructor.

use fsl_foundation::diagnostic::ALLOCATION_FAILED;
use ix_trace_rs::implements;

use super::AdmissionFailure;

impl AdmissionFailure {
    /// The original physical allocator request, when this failure carries one.
    /// Configured limits and semantic admission refusals have no such request.
    #[implements("FR-1040-AC-13")]
    pub fn allocation_requested(&self) -> Option<usize> {
        let record = match self {
            Self::Refused(record) | Self::Incomplete(record) => record,
            Self::Stopped(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::Allocation { requested_bytes },
            )) => return Some(*requested_bytes),
            Self::Fault(_) | Self::Stopped(_) => return None,
        };
        if record.catalog != ALLOCATION_FAILED {
            return None;
        }
        record.fields.get("requested")?.parse().ok()
    }
}

/// Builds the observation-admission fault.
pub fn observation_admission(invariant: &'static str) -> AdmissionFailure {
    AdmissionFailure::Fault(fsl_semantics_value::fault::internal(
        "observation-admission",
        invariant,
    ))
}
