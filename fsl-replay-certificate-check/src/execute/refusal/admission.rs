// SPDX-License-Identifier: AGPL-3.0-or-later
//! Map recompile refusals into the admission vocabulary.

use super::ReplayRefusal;
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::FaultEnvelope;
use fsl_replay_spine::admitted::{classify, AdmittedRefusal, AdmittedResource};
use fsl_replay_spine::spine::CompileRefusal;

impl From<ReplayRefusal> for AdmittedRefusal {
    fn from(refusal: ReplayRefusal) -> Self {
        match refusal {
            ReplayRefusal::Recompile { refusal, .. } => classify(*refusal),
            ReplayRefusal::RecompileWithProtocolResults { refusal, .. }
            | ReplayRefusal::RefinementInternals { refusal, .. } => classify(*refusal),
            ReplayRefusal::DependencyInput(refusal) => {
                classify(CompileRefusal::DependencyInput(refusal))
            }
            ReplayRefusal::LimitAboveReader(limit) => {
                Self::Resource(AdmittedResource::AboveReader(limit))
            }
            ReplayRefusal::Fault(fault) => Self::Fault(FaultEnvelope::new(fault)),
            ReplayRefusal::RuntimeInvariant(code) => Self::Fault(FaultEnvelope::new(
                InternalFault::new("replay", code.cause()),
            )),
            // The compile path raises no replay-only refusal; one here is a
            // broken invariant, not a caller error. Each is named so that a
            // new variant forces a decision.
            ReplayRefusal::NativeProtocolKey(_)
            | ReplayRefusal::NativeClause(_)
            | ReplayRefusal::NativeClausePreparation(_)
            | ReplayRefusal::InitialMapping(_)
            | ReplayRefusal::NativeExpansion(_)
            | ReplayRefusal::Provision(_)
            | ReplayRefusal::ConsumingUse { .. }
            | ReplayRefusal::RuntimeValuePathComparison(_)
            | ReplayRefusal::ValueMaterialization(_)
            | ReplayRefusal::WitnessCodec(_)
            | ReplayRefusal::CertificateRetention { .. }
            | ReplayRefusal::OutputAdmission(_)
            | ReplayRefusal::ReplayMaterializationHostAllocationFailed { .. }
            | ReplayRefusal::ReplayMaterializationReservationSizeOverflow
            | ReplayRefusal::FamilyIncomplete(_)
            | ReplayRefusal::Request(_)
            | ReplayRefusal::Package(_)
            | ReplayRefusal::PackageWithIdentity { .. }
            | ReplayRefusal::PackageEvidence(_)
            | ReplayRefusal::DomainPackages(_)
            | ReplayRefusal::SourceCount(_)
            | ReplayRefusal::PackageSources(_)
            | ReplayRefusal::PackageRead(_)
            | ReplayRefusal::PackageWireRead(_)
            | ReplayRefusal::CatalogPackage(_)
            | ReplayRefusal::CatalogUnavailable(_)
            | ReplayRefusal::HostAllocationFailed(_)
            | ReplayRefusal::DependencySources { .. }
            | ReplayRefusal::DependencySelections(_)
            | ReplayRefusal::InvalidPackageName(_)
            | ReplayRefusal::UnknownFunction { .. }
            | ReplayRefusal::UnknownOwner { .. }
            | ReplayRefusal::NotImportable { .. }
            | ReplayRefusal::ImportedFunctionTarget { .. }
            | ReplayRefusal::ClaimOccurrence { .. }
            | ReplayRefusal::UnknownParameter(_)
            | ReplayRefusal::DuplicateArgument(_)
            | ReplayRefusal::UnboundParameter(_)
            | ReplayRefusal::Witness { .. }
            | ReplayRefusal::Input(_)
            | ReplayRefusal::NativePayload { .. }
            | ReplayRefusal::Storage { .. }
            | ReplayRefusal::Supplied(_)
            | ReplayRefusal::UnsupportedHelper(_)
            | ReplayRefusal::Cancelled(_)
            | ReplayRefusal::NotAPredicate { .. }
            | ReplayRefusal::NotAValueFunction { .. }
            | ReplayRefusal::ScalarIdentity(_)
            | ReplayRefusal::ParityBound(_)
            | ReplayRefusal::UnknownOperation { .. }
            | ReplayRefusal::WrongReplayTarget { .. }
            | ReplayRefusal::WrongObservedTemporalTarget { .. }
            | ReplayRefusal::WrongObservedTemporalSource
            | ReplayRefusal::WrongModelGraphEntry
            | ReplayRefusal::ModelGraphMismatch { .. }
            | ReplayRefusal::ModelGraphEvidence { .. }
            | ReplayRefusal::WrongModelGraphSource
            | ReplayRefusal::WrongProtocolAnalysisEntry
            | ReplayRefusal::TargetMismatch { .. }
            | ReplayRefusal::MalformedOperationTarget { .. }
            | ReplayRefusal::AmbiguousOperation { .. }
            | ReplayRefusal::FrameIdentity(_)
            | ReplayRefusal::UnknownClause { .. }
            | ReplayRefusal::UnknownRefinement { .. }
            | ReplayRefusal::RefinementSubject(_)
            | ReplayRefusal::MissingFairnessPremise { .. }
            | ReplayRefusal::ObservedTemporalMismatch { .. }
            | ReplayRefusal::ObservedTemporalInput(_)
            | ReplayRefusal::ObservedTemporalRefusal(_)
            | ReplayRefusal::ClauseIdentity(_)
            | ReplayRefusal::WrongObservation { .. }
            | ReplayRefusal::Admission(_)
            | ReplayRefusal::UnusedObjectEnvironment
            | ReplayRefusal::UnusedProfileSelections { .. }
            | ReplayRefusal::ForeignReference { .. }
            | ReplayRefusal::UnitBound { .. }
            | ReplayRefusal::ObjectEnvironment(_)
            | ReplayRefusal::ModelTrace(_)
            | ReplayRefusal::HybridTrace(_)
            | ReplayRefusal::HybridCertificate(_)
            | ReplayRefusal::UnfairLasso { .. } => Self::Fault(FaultEnvelope::new(
                InternalFault::new("replay", "compile-refuses-only-compile-refusals"),
            )),
        }
    }
}
