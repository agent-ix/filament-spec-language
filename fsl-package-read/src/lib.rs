// SPDX-License-Identifier: AGPL-3.0-or-later
#![deny(unreachable_pub)]
//! ADR-043 rank 1: the I2 reader and byte-only package views.

extern crate alloc;
#[cfg(feature = "std")]
pub mod input_preparation;
#[cfg(feature = "std")]
pub mod source_model_availability;

/// FR-286: the typed refusal pairs emitted by checked-package admission.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[
    fsl_foundation::diagnostic::CatalogCode::new("unknown_wire", "unsupported-wire"),
    fsl_foundation::diagnostic::CatalogCode::new("unknown_required_feature", "unsupported-feature"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
];

#[cfg(feature = "std")]
pub mod refusal_text;

#[cfg(feature = "std")]
pub(crate) mod exact;

#[cfg(feature = "std")]
#[doc(hidden)]
pub(crate) mod checked {
    pub(crate) use fsl_package_base::CheckedPackage;
}

#[cfg(feature = "std")]
#[doc(hidden)]
pub mod analysis_view;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod bare;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod bare_probability;
#[cfg(feature = "std")]
pub use bare_probability::{ProbabilityPolicyRefusal, ProbabilityReadFailure};
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod bare_slot;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod bare_state_graph;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod bare_synthesis;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod bare_term;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod bare_terminal;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod bare_timed;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod bare_type_invariant;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod bare_units;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod bare_world;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod checked_views;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod term_scan;

#[cfg(feature = "std")]
#[doc(hidden)]
pub mod clock_authority;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod composition_context;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod composition_view;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod dependency_artifact;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod equality_file;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod evaluation_view;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod export;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod introduced_binders;
#[cfg(feature = "std")]
pub use introduced_binders::{original_query_binder, original_query_binders};
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod model_input_form;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod model_relation_form;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod occurrence_source;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod probabilistic_read;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod protocol_activation;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod protocol_occurrence;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod protocol_occurrence_key;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod protocol_view;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod reader_protocol_projection;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod reference_catalog;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod refinement_view;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod source_model_read;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod verification_plan;

#[cfg(feature = "std")]
pub use bare::{
    BareCallRequirement, BarePackage, BareSupply, IdentityFileRefusal, IdentityJoinFailure,
    IdentityMember, IdentityWitnessRefusal, ModelDocuments, ObservedDeclarations,
    ObservedProofMember, PreparedProtocolModel, ProofObservation, ProofPopulationField, ProofPopulationScope,
    ProofPopulationSnapshot, ProofSnapshotCandidate, ReadIdentityRows, SnapshotProvision,
    IDENTITIES_FORMAT,
};
#[cfg(feature = "std")]
pub use fsl_semantics::model::observation::{
    AdmissionFailure as ProofFieldLookupFailure, EnvironmentRelationship,
    EnvironmentRelationshipEnd, EnvironmentRelationshipInstance, NativeFieldReference,
    NativeSnapshotCandidate, NativeSnapshotField, NativeSnapshotObject, NativeSnapshotPopulation,
    PathStep as ProofFieldPathStep,
};
#[cfg(feature = "std")]
pub use filament_semantic_value::admission::ObservationAdmission as ProofSnapshotAdmission;
#[cfg(feature = "std")]
pub use bare_slot::{
    BareProtocolPreparationError, BareProtocolProof, BareSelectionFailure, BareSlot, BareSource,
    BareSourceOperationFailure, CallableReadFailure, ProtocolProofKind,
};
#[cfg(feature = "std")]
pub use bare_state_graph::BareStatePredicate;
#[cfg(feature = "std")]
pub use bare_synthesis::{is_plan_synthesis, BareSynthesis, BareSynthesisObjective};
#[cfg(feature = "std")]
pub use bare_term::BareUseProjectionRefusal;
#[cfg(feature = "std")]
pub use bare_term::{
    BareClauseConstraints, BareClauseFormRefusal, BareClauseRefusal, BareClauseTerm,
    BareFairnessRefusal, BareFrameOperation, BareImportedOperationClause, BareStateClause,
    BareStateClauseDeclaration, ClauseBinder, DeclaredComposite, DeclaredShape,
    ImportedClauseFailure,
};
#[cfg(feature = "std")]
pub use bare_terminal::{BareTerminal, BareTerminalDeclaration, BareTerminalPredicate};
#[cfg(feature = "std")]
pub use bare_timed::BareTimedModelFailure;
#[cfg(feature = "std")]
pub use bare_type_invariant::{BareFundingFailure, BareTypeInvariant, BareTypeInvariantFailure};
#[cfg(feature = "std")]
pub use bare_world::{BareStateObjectFailure, BareWorld};
#[cfg(feature = "std")]
pub use checked_views::BareHyperTerm;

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
pub use package_admission::{CanonicalPackageBinding, CanonicalPackageRead};
#[cfg(feature = "std")]
mod plan_candidate;
#[cfg(feature = "std")]
mod read;
#[cfg(feature = "std")]
mod row_ledger;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod source_enum_catalog;
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod source_read;

/// Borrowed proof selections over one admitted package.
#[cfg(feature = "std")]
pub mod proof;

#[cfg(feature = "std")]
#[doc(hidden)]
pub mod protocol_selection;
#[cfg(feature = "std")]
pub use protocol_selection::{ProtocolSlotDescriptor, SlotSelectionFailure};
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod source_operation;
#[cfg(feature = "std")]
pub use source_operation::SourceOperationClause;

#[cfg(feature = "std")]
pub use fsl_package_base::{
    ClosureProvision, ObligationIdentity, ObligationIdentityError,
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
pub(crate) use fsl_package_base::wire_id;

#[cfg(feature = "std")]
pub(crate) use analysis_view::*;
#[cfg(feature = "std")]
pub(crate) use clock_authority::*;
#[cfg(feature = "std")]
pub(crate) use composition_view::*;
#[cfg(feature = "std")]
pub(crate) use dependency_artifact::*;
#[cfg(feature = "std")]
pub(crate) use equality_file::*;
#[cfg(feature = "std")]
pub(crate) use evaluation_view::*;
#[cfg(feature = "std")]
pub(crate) use filament_contract_model::*;
#[cfg(feature = "std")]
pub(crate) use fsl_package_base::*;
#[cfg(feature = "std")]
pub(crate) use model_relation_form::*;
#[cfg(feature = "std")]
pub(crate) use occurrence_source::*;
#[cfg(feature = "std")]
pub(crate) use protocol_occurrence::*;
#[cfg(feature = "std")]
pub(crate) use reader_protocol_projection::*;
#[cfg(feature = "std")]
pub(crate) use refinement_view::*;
#[cfg(feature = "std")]
pub(crate) use source_enum_catalog::SourceEnumCatalog;
#[cfg(feature = "std")]
#[doc(hidden)]
pub use source_read::{
    emitted_hyper_identity, emitted_hyper_wrapper, emitted_state_graph_identity, raw_source_ref,
    source_region, wire_graph, wire_graph_with,
};
#[cfg(feature = "std")]
#[doc(hidden)]
pub use source_read::*;
#[cfg(all(feature = "std", feature = "test-support"))]
#[doc(hidden)]
pub use source_read::tests;

#[cfg(feature = "std")]
#[doc(hidden)]
pub mod internal {
    pub mod package_admission {
        #[cfg(any(test, feature = "test-support"))]
        pub use crate::package_admission::{
            admit_checked_package, admit_checked_package_with_dependencies,
        };
        pub use crate::package_admission::{
            admit_checked_package_with_catalog, admit_checked_package_with_evidence_bounded,
            checked_package_evidence, incomplete_limit, read_checked_package_with_extensions_bounded,
            stopped_refusal, PackageAdmissionReaderFailure, PackageAdmissionRefusal,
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
            pub use crate::package_admission::{
                admit_checked_package, admit_checked_package_with_dependencies, cause_spelling,
                CauseSpellingSerializer,
                PackageDocumentSource,
            };
        }
        #[cfg(feature = "test-support")]
        pub mod reader_fixtures {
            pub use crate::read::test_support::{
                admitted_fixture_bytes, admitted_fixture_graph, admitted_guard_family_witness,
                apply_json_patch, fspec_directory, read_fixture_graph, FixtureSupportError,
            };
        }
    }
    pub use crate::plan_candidate::{
        locate_plan_candidate_refusal_bounded, plan_candidate_refusal_bounded,
    };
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
            crate::read::admitted_packages_from_map(packages)
        }

        pub fn project_clock_place(
            node: &filament_contract_model::CheckedSemanticNodeV2,
            bounds: &filament_exact::Bounds,
            storage: &filament_exact::StorageBudget,
        ) -> Result<crate::CheckedClockPlace, crate::TimedModelReadFailure> {
            crate::read::project_clock_place(node, bounds, storage)
        }

        pub fn direct_union_presence_path(
            node: &filament_contract_model::CheckedSemanticNodeV2,
        ) -> Result<Option<(String, String)>, crate::TimedModelError> {
            crate::read::direct_union_presence_path(node)
        }

        pub fn wire_graph(
            package: &filament_contract_model::CheckedPackageV2,
            bounds: &filament_exact::Bounds,
            storage: &filament_exact::StorageBudget,
        ) -> Result<fsl_package_base::wire_id::WireGraph, fsl_package_base::wire_id::WireIdError>
        {
            crate::read::wire_graph(package, bounds, storage)
        }

        pub fn wire_graph_with(
            package: &filament_contract_model::CheckedPackageV2,
            budget: &mut (impl filament_contract_model::CheckedTraversalBudget + ?Sized),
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
            bounds: &filament_exact::Bounds,
            storage: &filament_exact::StorageBudget,
        ) -> Result<
            Result<
                Option<fsl_package_base::EmissionIdentity>,
                filament_semantic_value::catalog::InternalFault,
            >,
            filament_exact::Stop,
        > {
            crate::read::emitted_state_graph_identity(graph, holder, node, bounds, storage)
        }

        pub fn emitted_hyper_wrapper(
            graph: &fsl_package_base::wire_id::WireGraph,
            holder: usize,
            node: &filament_contract_model::CheckedSemanticNodeV2,
            bounds: &filament_exact::Bounds,
            storage: &filament_exact::StorageBudget,
        ) -> Result<
            Result<Option<filament_exact::NodeKey>, filament_semantic_value::catalog::InternalFault>,
            filament_exact::Stop,
        > {
            crate::read::emitted_hyper_wrapper(graph, holder, node, bounds, storage)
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
