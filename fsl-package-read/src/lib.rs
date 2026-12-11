// SPDX-License-Identifier: AGPL-3.0-or-later
#![deny(unreachable_pub)]
//! ADR-043 rank 1: the I2 reader and byte-only package views.

extern crate alloc;

mod abstraction_bindings;
pub use abstraction_bindings::{AbstractionBindingRefusal, PackageAbstractionBindings};

mod semantic_reference;
pub use semantic_reference::{
    consume_semantic_reference, SemanticReferenceError, SemanticReferenceErrorCode,
    SemanticReferenceSupport,
};

#[cfg(feature = "std")]
#[cfg(feature = "std")]
mod package_admission;
#[cfg(feature = "std")]
mod plan_candidate;
#[cfg(feature = "std")]
mod read;

#[cfg(feature = "std")]
mod protocol_selection;
#[cfg(feature = "std")]
pub use protocol_selection::{ProtocolSlotDescriptor, SlotSelectionFailure};
#[cfg(feature = "std")]
mod source_operation;
#[cfg(feature = "std")]
pub use source_operation::SourceOperationClause;

#[cfg(feature = "std")]
pub use fsl_package_base::{
    ClosureProvision, NativeJoinLimits, ObligationIdentity, ObligationIdentityError,
    SourceMapDefect, UnsupportedWire, V2ReadLimits, V2ReadRefusal,
};

#[cfg(feature = "std")]
#[cfg(feature = "std")]
pub use read::*;

#[cfg(feature = "std")]
pub(crate) use fsl_package_base::internal::native_row;
#[cfg(feature = "std")]
pub(crate) use fsl_package_base::internal::native_row::NativeRowError;
#[cfg(feature = "std")]
pub(crate) use fsl_package_base::internal::term_scan;
#[cfg(feature = "std")]
pub(crate) use fsl_package_base::wire_id;

#[cfg(feature = "std")]
#[doc(hidden)]
pub mod internal {
    pub mod package_admission {
        #[cfg(any(test, feature = "test-support"))]
        pub use crate::package_admission::{
            admit_checked_package, admit_checked_package_with_budget,
            admit_checked_package_with_dependencies,
        };
        pub use crate::package_admission::{
            admit_checked_package_with_catalog, admit_checked_package_with_evidence,
            checked_package_evidence, incomplete_limit, read_checked_package_with_extensions,
            PackageAdmissionReaderFailure, PackageAdmissionRefusal,
        };
    }
    pub mod plan_candidate {
        pub use crate::plan_candidate::{binding, reference};
    }
    pub mod source_operation {
        pub fn is_declared_by<'a>(
            clause: &crate::SourceOperationClause,
            type_name: &str,
            operation_name: &str,
            declaration: impl IntoIterator<Item = &'a str>,
        ) -> bool {
            clause.is_declared_by(type_name, operation_name, declaration)
        }
    }
    #[cfg(any(test, feature = "test-support"))]
    #[doc(hidden)]
    pub mod test_support {
        #[cfg(feature = "test-support")]
        pub mod package_admission {
            pub use crate::package_admission::{cause_spelling, CauseSpellingSerializer};
        }
    }
    pub use crate::plan_candidate::{locate_plan_candidate_refusal, plan_candidate_refusal};
    #[doc(hidden)]
    pub mod read {
        #[cfg(any(test, feature = "test-support"))]
        pub use crate::read::{
            read_checked_package_v2, read_v2, reset_wire_graph_build_count, strict_read_count,
            wire_graph_build_count, Read, V2ReadOutcome,
        };
        pub use crate::read::{read_checked_package_v2_at, V2Read};

        pub fn admitted_packages_from_map(
            packages: alloc::collections::BTreeMap<
                fsl_semantics::library::LibraryName,
                alloc::sync::Arc<filament_contract_model::CheckedPackageV2>,
            >,
        ) -> crate::AdmittedPackages {
            crate::AdmittedPackages(packages)
        }

        pub fn read_import_view_with_evidence(
            package: &fsl_package_base::EmittedPackage,
            artifact_identity: fsl_foundation::source::provenance::RawSourceRef,
            identity: fsl_semantics::library::LibraryName,
            domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
            admitted: &mut crate::AdmittedPackages,
            limits: fsl_package_base::V2ReadLimits,
            closure: &fsl_package_base::ClosureProvision,
            evidence: &filament_contract_model::CheckedPackageEvidence,
        ) -> Result<fsl_semantics::library::ImportView, crate::ImportViewRefusal> {
            crate::read::read_import_view_with_evidence(
                package,
                artifact_identity,
                identity,
                domain_packages,
                admitted,
                limits,
                closure,
                evidence,
            )
        }

        pub fn project_clock_place(
            node: &filament_contract_model::CheckedSemanticNodeV2,
        ) -> Result<crate::CheckedClockPlace, crate::TimedModelError> {
            crate::read::project_clock_place(node)
        }

        pub fn direct_union_presence_path(
            node: &filament_contract_model::CheckedSemanticNodeV2,
        ) -> Result<Option<(String, String)>, crate::TimedModelError> {
            crate::read::direct_union_presence_path(node)
        }

        pub fn wire_graph(
            package: &filament_contract_model::CheckedPackageV2,
        ) -> Result<fsl_package_base::wire_id::WireGraph, fsl_package_base::wire_id::WireIdError>
        {
            crate::read::wire_graph(package)
        }

        pub fn wire_graph_with(
            package: &filament_contract_model::CheckedPackageV2,
            budget: &mut (impl fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized),
        ) -> Result<
            fsl_package_base::wire_id::WireGraph,
            fsl_package_base::wire_id::WireGraphPreparationError,
        > {
            crate::read::wire_graph_with(package, budget)
        }

        pub fn raw_source_ref(
            source: &filament_contract_model::CheckedSourceRef,
        ) -> Result<
            fsl_foundation::source::provenance::RawSourceRef,
            fsl_package_base::SourceMapDefect,
        > {
            crate::read::raw_source_ref(source)
        }

        pub fn source_region(
            region: &filament_contract_model::CheckedSourceRegion,
        ) -> Result<
            fsl_foundation::source::provenance::SourceRegion,
            fsl_package_base::SourceMapDefect,
        > {
            crate::read::source_region(region)
        }

        pub fn emitted_state_graph_identity(
            graph: &fsl_package_base::wire_id::WireGraph,
            holder: usize,
            node: &filament_contract_model::CheckedSemanticNodeV2,
        ) -> Result<
            Option<fsl_package_base::EmissionIdentity>,
            filament_semantic_value::catalog::InternalFault,
        > {
            crate::read::emitted_state_graph_identity(graph, holder, node)
        }

        pub fn emitted_hyper_wrapper(
            graph: &fsl_package_base::wire_id::WireGraph,
            holder: usize,
            node: &filament_contract_model::CheckedSemanticNodeV2,
        ) -> Result<Option<filament_exact::NodeKey>, filament_semantic_value::catalog::InternalFault>
        {
            crate::read::emitted_hyper_wrapper(graph, holder, node)
        }

        pub fn emitted_hyper_identity(
            node: &filament_contract_model::CheckedSemanticNodeV2,
        ) -> Option<fsl_package_base::EmissionIdentity> {
            crate::read::emitted_hyper_identity(node)
        }

        pub fn hyper_wrappers(
            package: &filament_contract_model::CheckedPackageV2,
        ) -> alloc::collections::BTreeSet<filament_contract_model::CheckedNodeId> {
            crate::read::hyper_wrappers(package)
        }
    }
}
