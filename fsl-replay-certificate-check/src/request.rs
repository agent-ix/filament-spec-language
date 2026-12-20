// SPDX-License-Identifier: AGPL-3.0-or-later
//! Wire admission and replay entry adapters over the base request.
pub mod decoder;
pub use decoder::{DependencyEntry, ReplayRequest};
pub(crate) use fsl_replay_base::limits::spine_limits::StageLimits;
pub(crate) use fsl_replay_base::request::FunctionRecord;
pub use fsl_replay_base::request::{
    ByteProvision, DependencyEntryWire, InvocationIdentityCause, ObjectEnvironmentRef,
    PackageMemberCause, ReplayPackage, ReplayPackageAdmissionRefusal, ReplayRequestRefusal,
    StateEnvironment,
};

#[cfg(test)]
mod host_allocation_tests {
    use super::ReplayPackageAdmissionRefusal;
    use ix_trace_rs::trace;

    /// FR-096-AC-24: a bounded host allocation stop is an internal tool fault,
    /// with no package pointer and the original stop retained.
    #[trace("FR-096-AC-24")]
    #[test]
    fn a_host_allocation_stop_is_internal_and_unattributed_to_the_package() {
        for requested_bytes in [32, 128] {
            let stop = filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes,
            });
            let refusal = ReplayPackageAdmissionRefusal::Budget(Box::new(
                fsl_package_read::internal::package_admission::stopped_refusal(stop.clone()),
            ));
            assert_eq!(refusal.code(), fsl_foundation::Code::RuntimeInvariant);
            assert_eq!(refusal.cause(), None);
            assert_eq!(refusal.pointer(), "/package");
            assert!(
                matches!(
                    &refusal,
                    ReplayPackageAdmissionRefusal::Budget(budget)
                        if matches!(
                            budget.reader_failure.as_deref(),
                            Some(fsl_package_read::internal::package_admission::PackageAdmissionReaderFailure::Stopped(found))
                                if found == &stop
                        )
                ),
                "the original bounded stop is retained"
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
