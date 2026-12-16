// SPDX-License-Identifier: AGPL-3.0-or-later
//! Wire admission and replay entry adapters over the base request.
pub mod decoder;
pub use decoder::{DependencyEntry, ReplayRequest};
pub use fsl_replay_base::request::{
    ByteProvision, DependencyEntryWire, InvocationIdentityCause, ObjectEnvironmentRef,
    PackageMemberCause, ReplayPackage, ReplayPackageAdmissionRefusal, ReplayRequestRefusal,
    StateEnvironment,
};
pub(crate) use fsl_replay_base::request::FunctionRecord;
pub(crate) use fsl_replay_base::limits::spine_limits::StageLimits;

#[cfg(test)]
mod host_allocation_tests {
    use super::ReplayPackageAdmissionRefusal;
    use ix_trace_rs::trace;

    /// FR-096-AC-24: a host allocation failure is an internal tool fault,
    /// with its stage and requested size and no package pointer.
    #[trace("FR-096-AC-24")]
    #[test]
    fn a_host_allocation_failure_is_internal_and_unattributed_to_the_package() {
        // Supplied native payloads: transport controls, not allocator injection.
        for (stage, ordinal, form, requested, consumed, stage_name) in [
            (
                filament_contract_model::PackageReadStage::Envelope,
                0,
                "package_bytes",
                32,
                64,
                "bytes",
            ),
            (
                filament_contract_model::PackageReadStage::Graph,
                7,
                "model_correspondence_node_ref_order",
                128,
                512,
                "semantic graph",
            ),
        ] {
            let refusal = ReplayPackageAdmissionRefusal::HostAllocationFailed(
                filament_contract_model::CheckedPackageHostAllocationFailed {
                    stage,
                    locus: filament_contract_model::NativeJoinLocus {
                        source: filament_contract_model::NativeJoinLocusSource::PackageRead(
                            stage, ordinal,
                        ),
                        form,
                    },
                    requested,
                    consumed,
                },
            );
            assert_eq!(refusal.code(), fsl_foundation::Code::RuntimeInvariant);
            assert_eq!(refusal.cause(), None);
            assert_eq!(refusal.pointer(), "/package");
            let message = refusal.to_string();
            let expected_stage_context = format!("{stage_name}: requested {requested} bytes");
            assert!(
                message.contains(&expected_stage_context),
                "expected stage and request context {expected_stage_context:?} in {message:?}"
            );
            assert_eq!(
                crate::ReplayRefusal::Package(refusal).pointer(),
                None,
                "host faults do not claim an artifact locus"
            );
        }
    }
}
#[cfg(test)]
pub(crate) mod fixture;
#[cfg(test)]
mod stage_limit_fixture;
