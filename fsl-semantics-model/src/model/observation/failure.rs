// SPDX-License-Identifier: AGPL-3.0-or-later
//! [`AdmissionFailure`]'s accessors and its internal-fault constructor.

use fsl_foundation::diagnostic::ALLOCATION_FAILED;
use fsl_foundation::stop_record::{storage_setting, StopRecord};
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
            Self::Fault(_) | Self::Stopped(_) | Self::Recorded(_) => return None,
        };
        if record.catalog != ALLOCATION_FAILED {
            return None;
        }
        record.fields.get("requested")?.parse().ok()
    }

    /// The canonical FR-286 record of the bound or interruption this failure
    /// carries. `None` for a refusal, a fault and a kernel failure that is no
    /// stop. A storage stop names the generic setting of its budget's class,
    /// which the owning route replaces with its own.
    #[implements("FR-226-AC-13", "FR-286-AC-5")]
    pub fn stop_record(&self) -> Option<StopRecord> {
        match self {
            Self::Recorded(record) => Some(record.clone()),
            Self::Stopped(stop) => {
                let class = match stop {
                    filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::WorkspaceLimit { class, .. },
                    ) => *class,
                    // No other stop takes the storage setting.
                    _ => filament_exact::StorageClass::Builder,
                };
                StopRecord::from_kernel(stop.clone(), storage_setting(class)).ok()
            }
            Self::Refused(_) | Self::Incomplete(_) | Self::Fault(_) => None,
        }
    }
}

/// Builds the observation-admission fault.
pub fn observation_admission(invariant: &'static str) -> AdmissionFailure {
    AdmissionFailure::Fault(fsl_semantics_value::fault::internal(
        "observation-admission",
        invariant,
    ))
}
