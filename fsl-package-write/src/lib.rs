// SPDX-License-Identifier: AGPL-3.0-or-later
#![deny(unreachable_pub)]
//! ADR-043 rank 2: checked-package writers and emission operations.

extern crate alloc;

#[cfg(feature = "std")]
mod analysis_emission;
#[cfg(feature = "std")]
mod checked;
#[cfg(feature = "std")]
pub use checked::{Import, LinkRefusal};
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod emit;
#[cfg(feature = "std")]
pub use emit::*;
#[cfg(feature = "std")]
mod operation_rows;
#[cfg(feature = "std")]
mod refinement_body;
#[cfg(feature = "std")]
mod source_supply;
#[cfg(feature = "std")]
pub use source_supply::{source_supply, SourceSupply, SourceSupplyRefusal};
#[cfg(feature = "std")]
#[doc(hidden)]
pub mod source_operation;
#[cfg(feature = "std")]
pub use source_operation::select_source_operation_clause;
#[cfg(feature = "std")]
mod verification_plan_write;
#[cfg(feature = "std")]
pub use verification_plan_write::{clock_claim_unnamed, emit_verification_plans, write_verification_plan};

#[cfg(test)]
mod reader_tests;
#[cfg(all(test, feature = "std"))]
pub(crate) const TEST_PACKAGE_NAME: &str = "pkg";
#[cfg(test)]
mod test_support;
#[cfg(test)]
mod heavy_test;
#[cfg(test)]
pub(crate) use fsl_package_read::{equality_file, reader_protocol_projection};
#[cfg(test)]
pub(crate) use fsl_package_base::internal::term_scan::step_identity_field;
#[cfg(test)]
pub(crate) use fsl_package_read::analysis_view::AnalysisView;
#[cfg(test)]
pub(crate) use fsl_package_read::{composition_context, occurrence_source};
#[cfg(test)]
pub(crate) use fsl_package_base::V2ReadLimits;
#[cfg(test)]
pub(crate) use fsl_package_base::{AnalysisEmission, EmissionGraph, EmissionIdentityKind};
#[cfg(test)]
pub(crate) use fsl_package_read::{
    BareClauseFormRefusal, BareClauseRefusal, BareFairnessRefusal, BareSelectionFailure,
    IdentityJoinFailure, IdentityMember, IdentityWitnessRefusal, ImportViewRefusal,
    ProtocolProofKind, ProtocolSlotDescriptor, V2ReadRefusal,
};
#[cfg(test)]
pub(crate) use fsl_package_read::reader_protocol_projection::{
    MissingLocation, ReaderProtocolProjection,
};
#[cfg(test)]
pub(crate) use fsl_package_read::source_read::{EvaluationWitnesses, WitnessSupplyFailure};
#[cfg(test)]
pub(crate) use fsl_package_read::{
    clause_roots, hyper_roots, state_graph_roots, IDENTITIES_FORMAT,
};
#[cfg(test)]
pub(crate) use fsl_package_read::protocol_occurrence::OccurrenceRefusal;
#[cfg(test)]
pub(crate) use fsl_package_read::internal::package_admission::admit_checked_package;
#[cfg(test)]
pub(crate) use fsl_package_read::composition_context::CompositionModelContextRefusal;
#[cfg(test)]
pub(crate) use fsl_package_read::composition_view::{CompositionMemberValue, CompositionViewRefusal};
#[cfg(test)]
pub(crate) use fsl_package_read::evaluation_view::ViewFailure;
#[cfg(test)]
pub(crate) mod package_admission {
    pub(crate) use fsl_package_read::internal::package_admission::*;
    pub(crate) use fsl_package_read::internal::test_support::package_admission::*;
}
#[cfg(test)]
pub(crate) use fsl_package_read::internal::package_admission::PackageAdmissionRefusal;
#[cfg(test)]
pub(crate) use fsl_package_read::protocol_occurrence::{
    protocol_occurrence_schemas_from_read, ControlEntry, ControlOperator, ControlOwner,
    ProtocolOccurrence, RepeatDimension, RoleLifetime, RoleReplication,
    RuntimeBindingRequirement, SubjectKind,
};
#[cfg(test)]
pub(crate) use fsl_package_read::protocol_occurrence_key::{OccurrenceKeyError, WorkflowInstanceIdentity};
#[cfg(test)]
pub(crate) use fsl_package_read::protocol_view;
#[cfg(test)]
pub(crate) use fsl_package_read::reader_protocol_projection::{ReaderSlot, UnsupportedReason};
#[cfg(test)]
pub(crate) use fsl_package_read::source_enum_catalog::EnumScope;
#[cfg(test)]
pub(crate) use fsl_package_base::internal::native_row::NativeRowErrorCode;
#[cfg(test)]
pub(crate) use filament_contract_model::{
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocusSource, SelectedExactIdentities,
};

#[cfg(feature = "std")]
pub use fsl_package_base::{CheckedPackage, EmitLimits, EmittedPackage, ResolvedDependency};
#[cfg(feature = "std")]
pub(crate) use fsl_package_base::{
    SourceObjectMemberFacts, SourceObjectOperationFacts, TemporalClockSelection,
};
#[cfg(feature = "std")]
pub(crate) use fsl_package_base::internal::native_row;
#[cfg(feature = "std")]
pub(crate) use fsl_package_base::internal::native_row::NativeRowError;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::source_model_read;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::source_read::{
    AdmittedPackageRead, ClockPlaces, EvaluationWitnessSupplier, SourceWitnessSupplier,
};
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare::{BarePackage, BareSupply, IdentityFileRefusal};
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare::ReadIdentityRows;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::equality_file::ReadEqualityRows;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::dependency_artifact::DependencyArtifact;
#[cfg(feature = "std")]
pub(crate) use fsl_package_base::{DependencyJoinRefusal, NativeJoinFailure};
#[cfg(feature = "std")]
pub(crate) mod verification_plan {
    pub(crate) use fsl_package_base::{
        VerificationPlan, VerificationPlanClaim, VerificationPlanDeclarationKey,
        VerificationPlanEdge, VerificationPlanIdentity, VerificationPlanMethod,
        VerificationPlanNode, VerificationPlanNodeIdentity, VerificationPlanPathSegment,
        VerificationPlanSource, VerificationPlanSourceLocation, VERIFICATION_PLAN_FORMAT,
    };
}
#[cfg(feature = "std")]
pub(crate) use filament_contract_model::{CheckedPackageEvidence, CheckedPackageLockV2};
#[cfg(feature = "std")]
pub use fsl_package_read as read;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::{
    bare, bare_probability, bare_slot, bare_state_graph, bare_synthesis, bare_term,
    bare_terminal, bare_timed, bare_type_invariant, bare_units, bare_world,
    checked_views, term_scan,
    protocol_selection,
};
#[cfg(feature = "std")]
pub use fsl_package_base::wire_id;

