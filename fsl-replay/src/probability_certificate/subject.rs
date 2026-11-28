// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's own subject (FR-1051 "No producer objects", FR-282): the
//! `ModelSystem` the checker builds from the checked package, held privately.
//! Its methods are the check entries of the in-process EN-5 route, so a
//! caller supplies the package and never a `ModelSystem`.

use filament_exact::{Cancel, ScalarLimits};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_package::CheckedPackage;
use fsl_package::ObligationIdentity;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::PackageInput;
use fsl_semantics::model::observation::{
    AdmissionFailure, DocumentProvision, DocumentRef, ObservationLimits,
};
use ix_trace_rs::implements;

use super::{
    bind_claim, instancing_outcome, CertificateRole, ExactProbabilityCertificateCheck,
    ProbabilityDocumentError, ProbabilityDocumentLimits,
};
use fsl_semantics::check::CheckedProbabilisticClaim;

/// What a subject is built from besides the checked package.
pub struct ProbabilitySubjectInput<'a> {
    /// FR-056's package input.
    pub packages: &'a PackageInput,
    /// The FR-106 normalization limits.
    pub normalization: ModelNormalizationLimits,
    /// The snapshot provision.
    pub snapshots: &'a DocumentProvision,
    /// The initial documents.
    pub initial: Vec<DocumentRef>,
    /// The finite universes.
    pub universes: Vec<PopulationUniverse>,
    /// The document limits.
    pub observation: ObservationLimits,
    /// The per-expansion bound.
    pub expansion: ExpansionLimits,
    /// The evaluation meter budget.
    pub meter: ScalarLimits,
    /// The package emission ceiling.
    pub emit: fsl_package::EmitLimits,
}

/// The `ModelSystem` of one checked package, built by the checker.
pub struct ProbabilityCheckSubject<'p> {
    system: ModelSystem<'p>,
}

impl<'p> ProbabilityCheckSubject<'p> {
    /// The subject constructor: builds the system from `package` itself.
    ///
    /// # Errors
    /// The admission failure of the state or model.
    #[implements("FR-1051-AC-4")]
    pub fn from_checked(
        package: &'p CheckedPackage,
        input: ProbabilitySubjectInput<'p>,
        cancel: &Cancel,
    ) -> Result<Self, AdmissionFailure> {
        let request = ModelSimulationRequest {
            input: ModelCheckInput::source(package),
            packages: input.packages,
            normalization: input.normalization,
            snapshots: input.snapshots,
            initial: input.initial,
            universes: input.universes,
            observation: input.observation,
            expansion: input.expansion,
            meter: input.meter,
            emit: input.emit,
        };
        ModelSystem::new_with_cancel(request, cancel).map(|system| Self { system })
    }

    /// [`super::check_probability_certificate_document_as`] over this subject.
    ///
    /// # Errors
    /// The checker's document refusals.
    #[implements("FR-1042-AC-1")]
    pub fn check_document_as(
        &self,
        claims: &[CheckedProbabilisticClaim],
        item: &ObligationIdentity,
        bytes: &[u8],
        role: CertificateRole,
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
    ) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
        super::check_probability_certificate_document_as(
            &self.system,
            claims,
            item,
            bytes,
            role,
            limits,
            cancel,
        )
    }

    /// The instancing outcome of the claim `item` binds, if its `over` types
    /// have none.
    ///
    /// # Errors
    /// The claim does not bind, or the run stopped.
    #[implements("FR-201-AC-85")]
    pub fn instancing(
        &self,
        claims: &[CheckedProbabilisticClaim],
        item: &ObligationIdentity,
        cancel: &Cancel,
    ) -> Result<Option<ExactProbabilityCertificateCheck>, ProbabilityDocumentError> {
        let claim = bind_claim(claims, item, cancel).map_err(ProbabilityDocumentError::from)?;
        instancing_outcome(&self.system, claim).map_err(ProbabilityDocumentError::from)
    }
}
