// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(feature = "std"), no_std)]
#![cfg_attr(not(test), deny(unreachable_pub))]
//! ADR-043 rank 0: shared checked-package values and records exchanged by the
//! package reader and writer.

extern crate alloc;

#[cfg(feature = "std")]
mod analysis_emission;
#[cfg(feature = "std")]
pub use analysis_emission::{AnalysisEmission, EmissionGraph};

#[cfg(feature = "std")]
mod base;
#[cfg(feature = "std")]
pub use base::{
    ClockSelectionCause, ClockSelectionDeclaration, ClockSelectionRefusal, Emission,
    EmissionIdentity, EmissionIdentityKind, EmitRefusal, NativeJoinLimitError, OmissionCause,
    OmittedNode, OrderFault, OrderFault as TimedOrderFault, SelectedModelEnumShapeCaseRow,
    SelectedModelEnumShapeRow, SelectedSourceCollectionRow, SelectedSourceRecordMemberRow,
    SelectedSourceRecordRow, SourceMapDefect, SourceObjectMemberFacts, SourceObjectOperationFacts,
    TemporalBindingRows, TemporalClauseRef, TemporalClockSelection, TemporalRows, UnsupportedWire,
    V2ReadRefusal,
};
#[cfg(feature = "std")]
#[doc(hidden)]
pub use base::{
    EqualityFactWitness, EqualityFactWitnessRow, EqualityOperandTypeRole,
    EqualityProducerEmissionRow, EqualityUnitRole,
};

#[cfg(feature = "std")]
mod checked;
#[cfg(feature = "std")]
pub use checked::{EmitLimits, EmittedPackage};

#[cfg(feature = "std")]
mod clock_selection;
#[cfg(feature = "std")]
pub use clock_selection::{
    clock_configuration_invalid_field, clock_kind, is_model_binding_name, profile_clock_kind,
};

#[cfg(feature = "std")]
mod link;
#[cfg(feature = "std")]
pub use link::{Import, LinkRefusal};

mod checked_package;
pub use checked_package::{CheckedPackage, DependencyPath, ResolvedDependency};

#[cfg(feature = "std")]
mod closure_provision;
#[cfg(feature = "std")]
pub use closure_provision::ClosureProvision;

#[cfg(feature = "std")]
mod native_join_failure;
#[cfg(feature = "std")]
pub use native_join_failure::{DependencyJoinRefusal, NativeJoinCause, NativeJoinFailure};

#[cfg(feature = "std")]
mod package_provision;
#[cfg(feature = "std")]
pub use package_provision::PackageProvision;

#[cfg(feature = "std")]
mod native_row;
#[cfg(feature = "std")]
pub use native_row::{
    NativeChargeKind, NativeDeniedCharge, NativeLedger, NativeRowError, NativeRowErrorCode,
    NativeRowFunding,
};
#[cfg(all(feature = "std", any(test, feature = "test-support")))]
pub use native_row::selected_source_collection_row_to_ir;

#[cfg(feature = "std")]
#[doc(hidden)]
pub mod obligation_identity;
#[cfg(feature = "std")]
pub use obligation_identity::{
    ObligationIdentity, ObligationIdentityCodecError, ObligationIdentityError,
};

#[cfg(feature = "std")]
mod read_limits;
#[cfg(feature = "std")]
pub use read_limits::{NativeJoinLimits, V2ReadLimits};

#[cfg(feature = "std")]
mod use_emission_budget;
#[cfg(feature = "std")]
#[doc(hidden)]
pub use use_emission_budget::UseEmissionBudgetState;

#[cfg(feature = "std")]
mod verification_plan;
#[cfg(feature = "std")]
pub use verification_plan::{
    VerificationPlan, VerificationPlanClaim, VerificationPlanDeclarationKey, VerificationPlanEdge,
    VerificationPlanIdentity, VerificationPlanMethod, VerificationPlanNode,
    VerificationPlanNodeIdentity, VerificationPlanPathSegment, VerificationPlanSource,
    VerificationPlanSourceLocation, VERIFICATION_PLAN_FORMAT,
};

#[cfg(feature = "std")]
mod source_enum_error;
#[cfg(feature = "std")]
pub use source_enum_error::{
    SourceEnumCatalogData, SourceEnumCatalogError, SourceEnumRowKind, SourceEnumUnsupportedScope,
};

#[cfg(feature = "std")]
mod term_scan;

#[cfg(feature = "std")]
#[doc(hidden)]
pub mod number;
#[cfg(feature = "std")]
pub use number::*;

#[cfg(feature = "std")]
pub mod wire_id;

/// Construction and field access needed by the writer and reader crates.
///
/// These helpers are visible only because Rust crate privacy does not grant a
/// dependent crate access to private fields or methods. They exist for the
/// package implementation crates and are not re-exported by the facade.
#[doc(hidden)]
#[cfg(feature = "std")]
pub mod internal;
