// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-282 source-backed probability certificate checking without an analyzer.

use super::document::{ProbabilityDocumentError, ProbabilityDocumentLimits};
use super::{
    CertificateRole, ExactProbabilityCertificateCheck, ObligationIdentity, ProbabilityCheckSubject,
    ProbabilitySubjectInput,
};
use crate::spine::{FrontEndFailure, SourceComponent, SpineLimits};
use crate::{ByteProvision, DefinitionSourceRef};
use filament_exact::{Cancel, ScalarLimits};
use fsl_eval::simulation::model::{ExpansionLimits, PopulationUniverse};
use fsl_foundation::source::{SourceReadCause, SourceReadError};
use fsl_replay_base::request::ByteProvisionExt as _;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{AdmissionFailure, DocumentRef, ObservationLimits};
use ix_trace_rs::implements;

/// All source and subject data needed to recheck one native-source certificate.
/// Imported library configurations are outside this initial source facade.
pub struct ProbabilitySourceRequest<'a> {
    /// Authored source identity, looked up only through the byte provision.
    pub source: &'a DefinitionSourceRef,
    /// Exact expected source component, including admitted UTF-8 content.
    pub expected_source: &'a SourceComponent,
    /// Native package name supplied to the checking stage.
    pub package_name: &'a str,
    /// Complete source, domain-package and snapshot provision.
    pub provision: &'a ByteProvision,
    /// Neutral FSL model packages validated by the outer intake adapter.
    pub packages: &'a ModelPackageInput,
    /// Requested structural claim identity, independent of the certificate.
    pub item: &'a ObligationIdentity,
    /// Initial document identities; exactly one is admitted by the profile.
    pub initial: Vec<DocumentRef>,
    /// Finite universes keyed by original declaration identities.
    pub universes: Vec<PopulationUniverse>,
    /// Exact canonical certificate bytes.
    pub certificate: &'a [u8],
    /// Whether the certificate is the claim side or a value-bounds
    /// counterpart (FR-1042).
    pub role: CertificateRole,
}

/// Caller-owned stage, admission and certificate ceilings.
#[derive(Clone, Copy)]
pub struct ProbabilitySourceLimits {
    /// Compiler and package-emission ceilings.
    pub spine: SpineLimits,
    /// Snapshot admission ceilings.
    pub observation: ObservationLimits,
    /// Per-state expansion ceiling.
    pub expansion: ExpansionLimits,
    /// Per-evaluation scalar ceilings.
    pub scalar: ScalarLimits,
    /// Document and independent graph ceilings.
    pub document: ProbabilityDocumentLimits,
}

/// Source checking never fabricates a truth value on refusal or stop.
#[derive(Debug, thiserror::Error)]
pub enum ProbabilitySourceError {
    /// A provision document exceeded its caller-owned admission ceiling.
    #[error("probability certificate provision limit: {setting} ({actual} > {bound})")]
    ProvisionLimit {
        /// Shared limit setting name.
        setting: &'static str,
        /// Caller ceiling.
        bound: u64,
        /// Actual offered bytes.
        actual: u64,
    },
    /// A referenced source is absent or differs from the expected component.
    #[error("conflicting_identity: probability certificate source")]
    SourceMismatch,
    /// Source bytes failed the shared source admission rules.
    #[error("probability certificate source refused: {cause:?}")]
    Source {
        /// Shared source admission condition.
        cause: SourceReadCause,
        /// Exact source provenance and diagnostic.
        error: Box<SourceReadError>,
        /// Caller source byte ceiling.
        byte_bound: usize,
        /// Offered source byte length.
        byte_length: usize,
    },
    /// A compiler stage refused, stopped or was cancelled.
    #[error("probability certificate compilation stopped: {0:?}")]
    Compile(Box<FrontEndFailure>),
    /// Domain package intake failed.
    #[error("probability certificate domain intake failed: {0:?}")]
    Packages(Box<fsl_semantics::model::normalize::ModelRefusal>),
    /// State/model admission failed with its original typed cause.
    #[error("probability certificate subject refused: {0:?}")]
    Subject(AdmissionFailure),
    /// The emitted package bytes are not a readable document.
    #[error("probability certificate package unreadable: {0}")]
    PackageRead(filament_canonical::ReadError),
    /// The emitted package does not describe its name and sources.
    #[error("probability certificate package refused: {0}")]
    Package(Box<crate::ReplayRequestRefusal>),
    /// The emitted package does not name exactly one source.
    #[error("probability certificate package names {0} sources, not one")]
    PackageSources(usize),
    /// The request names a package name other than the emitted package's.
    #[error(
        "conflicting_identity: probability certificate package name {requested:?} is not {actual:?}"
    )]
    PackageName {
        /// The name the request stated.
        requested: String,
        /// The name the emitted package carries.
        actual: String,
    },
    /// The package the byte provision recompiles to differs from the
    /// emitted package the request names.
    #[error("conflicting_identity: probability certificate package")]
    PackageMismatch,
    /// Certificate admission or independent checking stopped.
    #[error(transparent)]
    Document(#[from] ProbabilityDocumentError),
}

/// A certificate checked over the package S4 emitted for its source. The
/// package names the source and the package name; the byte provision
/// supplies the source and the documents.
pub struct ProbabilityPackageRequest<'a> {
    /// The emitted `filament.checked-package/v2` bytes.
    pub package: &'a [u8],
    /// The package name the request states, which must be the package's own.
    pub package_name: Option<&'a str>,
    /// Complete source, domain-package and snapshot provision.
    pub provision: &'a ByteProvision,
    /// Neutral FSL model packages validated by the outer intake adapter.
    pub packages: &'a ModelPackageInput,
    /// Requested structural claim identity, independent of the certificate.
    pub item: &'a ObligationIdentity,
    /// Initial document identities; exactly one is admitted by the profile.
    pub initial: Vec<DocumentRef>,
    /// Finite universes keyed by original declaration identities.
    pub universes: Vec<PopulationUniverse>,
    /// Exact canonical certificate bytes.
    pub certificate: &'a [u8],
    /// Whether the certificate is the claim side or a value-bounds
    /// counterpart (FR-1042).
    pub role: CertificateRole,
}

/// Independent probability evidence after source identity and held IDs have
/// been resolved. No writer, source request or emitted bytes are accepted.
pub struct ProbabilityClaimInput<'a> {
    /// Selected document and snapshot provision.
    pub provision: &'a ByteProvision,
    /// Admitted model packages.
    pub packages: &'a ModelPackageInput,
    /// The resolved claim being checked.
    pub item: ObligationIdentity,
    /// Initial document identities.
    pub initial: Vec<DocumentRef>,
    /// Finite populations.
    pub universes: Vec<PopulationUniverse>,
    /// Resolved certificate document.
    pub certificate: &'a [u8],
    /// Claim side or counterpart.
    pub role: CertificateRole,
}

/// Independently bind the selected claim, build the subject and check the document.
#[implements("FR-282-AC-1", "FR-282-AC-11", "FR-201-AC-85", "FR-201-AC-86")]
#[implements("FR-282-AC-20")]
pub fn check_probability_claim(
    package: &fsl_package_base::CheckedPackage,
    request: ProbabilityClaimInput<'_>,
    limits: ProbabilitySourceLimits,
    cancel: &Cancel,
) -> Result<ExactProbabilityCertificateCheck, ProbabilitySourceError> {
    let several_initial = request.initial.len() > 1;
    let claims = package.checked().probabilistic_model().claims();
    super::bind_claim(claims, &request.item, cancel).map_err(ProbabilityDocumentError::from)?;
    let snapshots = request.provision.snapshots();
    let subject = ProbabilityCheckSubject::from_checked(
        package,
        ProbabilitySubjectInput {
            packages: request.packages,
            normalization: limits.spine.model,
            snapshots: &snapshots,
            initial: request.initial,
            universes: request.universes,
            observation: limits.observation,
            expansion: limits.expansion,
            meter: limits.scalar,
            emit: limits.spine.package.emit(),
        },
        cancel,
    );
    super::poll_cancel(cancel).map_err(ProbabilityDocumentError::from)?;
    let subject = subject.map_err(ProbabilitySourceError::Subject)?;
    if several_initial {
        if let Some(outcome) = subject.instancing(claims, &request.item, cancel)? {
            return Ok(outcome);
        }
        return Err(ProbabilityDocumentError::Unsupported.into());
    }
    subject
        .check_document_as(
            claims,
            &request.item,
            request.certificate,
            request.role,
            limits.document,
            cancel,
        )
        .map_err(Into::into)
}

/// Refuse a certificate that names a claim other than the requested one.
pub fn refuse_foreign_claim(
    certificate: &[u8],
    item: &ObligationIdentity,
    limits: ProbabilitySourceLimits,
    cancel: &Cancel,
) -> Result<(), ProbabilitySourceError> {
    let identity = match super::document::certificate_identity(certificate, limits.document, cancel)
    {
        Ok(identity) => identity,
        Err(error) => {
            return super::document::document_admission_error(error)
                .map(|_| ())
                .map_err(Into::into);
        }
    };
    if &identity != item {
        return Err(ProbabilityDocumentError::IdentityMismatch.into());
    }
    Ok(())
}
