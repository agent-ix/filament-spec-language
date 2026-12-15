// SPDX-License-Identifier: AGPL-3.0-or-later
//! The strict `filament.checked-package/v2` admission a request that selects a
//! package by its bytes uses (FR-027, FR-850): the bytes are read by IR's
//! reader with the request's supplied domain package documents as evidence,
//! with no fallback to source compilation.

use std::collections::BTreeMap;
use std::sync::Arc;

#[cfg(any(test, feature = "test-support"))]
use filament_contract_model::{read_checked_package, CheckedPackageDispatchResult};
use filament_contract_model::{
    CheckedArtifactRef, CheckedPackageEvidence, CheckedPackageRefusal, CheckedPackageRefusalCause,
    CheckedPackageRefusalCode, CheckedPackageV2,
};
use fsl_foundation::diagnostic::{Code, StageFailure};
use fsl_semantics::value::{DefinitionRole, ModelRole, TemporalRole};
use ix_trace_rs::implements;

use crate::read::{ImportViewRefusal, V2ReadRefusal};
use fsl_package_base::V2ReadLimits;

/// A test fixture's package documents, either before or after intake.
#[cfg(any(test, feature = "test-support"))]
pub trait PackageDocumentSource {
    /// Materializes the documents in the admission reader's owned form.
    fn package_documents(&self) -> BTreeMap<String, Vec<u8>>;
}

#[cfg(any(test, feature = "test-support"))]
impl PackageDocumentSource for BTreeMap<String, Vec<u8>> {
    fn package_documents(&self) -> BTreeMap<String, Vec<u8>> {
        self.clone()
    }
}

#[cfg(any(test, feature = "test-support"))]
impl PackageDocumentSource for fsl_semantics::model::intake::ModelPackageInput {
    fn package_documents(&self) -> BTreeMap<String, Vec<u8>> {
        self.iter()
            .map(|(identity, document)| (identity.clone(), document.to_json_bytes()))
            .collect()
    }
}

/// Admit fixture package documents without an extension catalog. Test-only.
#[cfg(any(test, feature = "test-support"))]
pub fn admit_checked_package<D: PackageDocumentSource + ?Sized>(
    bytes: &[u8],
    documents: &D,
    limits: V2ReadLimits,
) -> Result<CheckedPackageV2, PackageAdmissionRefusal> {
    admit_checked_package_with_dependencies(bytes, documents, &BTreeMap::new(), limits)
}

/// Admit fixture package documents with dependency evidence. Test-only.
#[cfg(any(test, feature = "test-support"))]
pub fn admit_checked_package_with_dependencies<D: PackageDocumentSource + ?Sized>(
    bytes: &[u8],
    documents: &D,
    dependencies: &BTreeMap<String, Arc<CheckedPackageV2>>,
    limits: V2ReadLimits,
) -> Result<CheckedPackageV2, PackageAdmissionRefusal> {
    admit_checked_package_with_dependencies_from_map(
        bytes,
        &documents.package_documents(),
        dependencies,
        limits,
    )
}

/// Admit fixture package documents against evidence and a shared read budget.
/// Test-only.
#[cfg(any(test, feature = "test-support"))]
pub fn admit_checked_package_with_budget<D: PackageDocumentSource + ?Sized>(
    bytes: &[u8],
    documents: &D,
    dependencies: &BTreeMap<String, Arc<CheckedPackageV2>>,
    limits: V2ReadLimits,
    budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<CheckedPackageV2, PackageAdmissionRefusal> {
    admit_checked_package_with_budget_from_map(
        bytes,
        &documents.package_documents(),
        dependencies,
        limits,
        budget,
    )
}

/// A package the strict reader refused.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageAdmissionRefusal {
    /// Original cumulative read-budget denial, when admission exhausted it.
    pub limit: Option<Box<fsl_foundation::diagnostic::LimitExceeded>>,
    /// The catalogued code: `missing_import` where no document is supplied
    /// under a selected domain package identity, `resource_exhausted` where
    /// a read ceiling was reached, `stage_limit_exceeded` for a shared-budget
    /// denial, and `invalid_package` for every other refusal.
    pub code: Code,
    /// The reader's typed cause tag, such as `missing-selection`.
    pub cause: Option<CheckedPackageRefusalCause>,
    /// The RFC 6901 pointer the reader names, absent for a byte-stream defect.
    pub pointer: Option<String>,
    /// The domain or library identity a `missing-selection` refusal names.
    pub identity: Option<String>,
    /// The reader outcome that was not an input judgement, retained as a
    /// typed failure through request and replay routing.
    pub reader_failure: Option<Box<PackageAdmissionReaderFailure>>,
}

/// A non-refusal outcome from the checked-package reader.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PackageAdmissionReaderFailure {
    /// The authoritative operation catalog could not be read.
    CatalogUnavailable(filament_contract_model::CatalogReadError),
    /// A reader ceiling stopped the read before a conclusion.
    Incomplete(filament_contract_model::CheckedPackageIncomplete),
    /// The shared work budget stopped the read before a conclusion.
    BudgetIncomplete(filament_contract_model::CheckedPackageBudgetIncomplete),
    /// The shared budget could not fund the reader's own diagnostic.
    Exhausted(filament_contract_model::CheckedPackageReadExhausted),
    /// The host refused an allocation admitted by the reader.
    HostAllocationFailed(filament_contract_model::CheckedPackageHostAllocationFailed),
}

/// Read `bytes` as a `filament.checked-package/v2` artifact, with `documents`
/// (domain package documents by their declared identity) as the evidence its
/// model selections are read against.
///
/// # Errors
///
/// [`PackageAdmissionRefusal`] for bytes the reader refuses, an unsupplied
/// selected domain package, a supplied document its selection does not admit,
/// or a read ceiling reached.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn admit_checked_package_from_map(
    bytes: &[u8],
    documents: &BTreeMap<String, Vec<u8>>,
    limits: V2ReadLimits,
) -> Result<CheckedPackageV2, PackageAdmissionRefusal> {
    admit_checked_package_with_dependencies_from_map(bytes, documents, &BTreeMap::new(), limits)
}

/// Admit a package with authenticated direct library artifacts. The strict
/// reader verifies the supplied identities and retains their shared closure.
///
/// # Errors
/// Returns the original strict reader refusal or a conflicting evidence refusal.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn admit_checked_package_with_dependencies_from_map(
    bytes: &[u8],
    documents: &BTreeMap<String, Vec<u8>>,
    dependencies: &BTreeMap<String, Arc<CheckedPackageV2>>,
    limits: V2ReadLimits,
) -> Result<CheckedPackageV2, PackageAdmissionRefusal> {
    let evidence = checked_package_evidence_for_tests(documents, dependencies)?;
    match read_checked_package(bytes, limits.for_ir(), &evidence) {
        CheckedPackageDispatchResult::AdmittedV2(package) => {
            if let Some(refusal) = crate::internal::plan_candidate_refusal(&package) {
                return Err(of_reader_refusal(&refusal));
            }
            Ok(*package)
        }
        CheckedPackageDispatchResult::Refused(mut refusal) => {
            crate::internal::locate_plan_candidate_refusal(bytes, &mut refusal);
            Err(of_reader_refusal(&refusal).naming_identity_in(Some(bytes)))
        }
        CheckedPackageDispatchResult::Incomplete(incomplete) => {
            Err(reader_ceiling_refusal(incomplete))
        }
        CheckedPackageDispatchResult::CatalogUnavailable(error) => {
            Err(unavailable_catalog_refusal(error))
        }
        CheckedPackageDispatchResult::HostAllocationFailed(failure) => {
            Err(host_allocation_failed(failure))
        }
    }
}

/// The stage limit a reader ceiling is: the `i2.*` setting that raises it,
/// its configured bound and the count the refused charge reached (FR-255
/// Behavior 1, FR-255-AC-58).
#[must_use]
pub fn incomplete_limit(
    incomplete: &filament_contract_model::CheckedPackageIncomplete,
) -> fsl_foundation::diagnostic::LimitExceeded {
    fsl_foundation::diagnostic::LimitExceeded::new(
        crate::read::limit_setting(incomplete.limit_kind),
        incomplete.limit,
        u128::from(incomplete.consumed),
    )
}

/// A read ceiling the strict reader reached: `resource_exhausted` at the
/// node it stopped on, naming the limit, its bound, the count reached and the
/// `i2.*` setting that raises it (FR-255 Behavior 1, QSL-3543).
fn reader_ceiling_refusal(
    incomplete: filament_contract_model::CheckedPackageIncomplete,
) -> PackageAdmissionRefusal {
    PackageAdmissionRefusal {
        limit: Some(Box::new(incomplete_limit(&incomplete))),
        code: Code::ResourceExhausted,
        cause: None,
        pointer: incomplete
            .path
            .as_ref()
            .map(|path| path.as_str().to_owned()),
        identity: None,
        reader_failure: Some(Box::new(PackageAdmissionReaderFailure::Incomplete(
            incomplete,
        ))),
    }
}

/// The host refused an allocation the strict read had admitted: no judgement
/// of the package.
fn host_allocation_failed(
    failure: filament_contract_model::CheckedPackageHostAllocationFailed,
) -> PackageAdmissionRefusal {
    PackageAdmissionRefusal {
        limit: None,
        code: Code::RuntimeInvariant,
        cause: None,
        pointer: None,
        identity: None,
        reader_failure: Some(Box::new(
            PackageAdmissionReaderFailure::HostAllocationFailed(failure),
        )),
    }
}

/// Strict admission consuming the invocation's shared work allowance.
///
/// # Errors
/// Preserves strict-reader refusals and cumulative typed budget denials.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn admit_checked_package_with_budget_from_map(
    bytes: &[u8],
    documents: &BTreeMap<String, Vec<u8>>,
    dependencies: &BTreeMap<String, Arc<CheckedPackageV2>>,
    limits: V2ReadLimits,
    budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<CheckedPackageV2, PackageAdmissionRefusal> {
    let evidence = checked_package_evidence_for_tests(documents, dependencies)?;
    admit_checked_package_with_evidence(bytes, &evidence, limits, budget)
}

/// Read against invocation-owned evidence without copying domain documents or
/// dependency graphs at each package boundary. The strict reader retains only
/// the dependencies its lock selects.
///
/// # Errors
/// Preserves strict-reader refusals and cumulative typed budget denials.
#[implements("FR-255-AC-16")]
pub fn admit_checked_package_with_evidence(
    bytes: &[u8],
    evidence: &CheckedPackageEvidence,
    limits: V2ReadLimits,
    budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<CheckedPackageV2, PackageAdmissionRefusal> {
    use filament_contract_model::CheckedPackageBudgetedDispatchResult as Read;
    match filament_contract_model::read_checked_package_with_budget(
        bytes,
        limits.for_ir(),
        evidence,
        budget,
    ) {
        Read::AdmittedV2(package) => {
            if let Some(refusal) = crate::internal::plan_candidate_refusal(&package) {
                return Err(of_reader_refusal(&refusal));
            }
            Ok(*package)
        }
        Read::Refused(mut refusal) => {
            crate::internal::locate_plan_candidate_refusal(bytes, &mut refusal);
            Err(of_reader_refusal(&refusal).naming_identity_in(Some(bytes)))
        }
        Read::BudgetIncomplete(incomplete) => Err(budget_incomplete_refusal(incomplete)),
        Read::Exhausted(exhausted) => Err(budget_exhausted_refusal(exhausted, budget)),
        Read::Incomplete(incomplete) => Err(reader_ceiling_refusal(incomplete)),
        Read::CatalogUnavailable(error) => Err(unavailable_catalog_refusal(error)),
        Read::HostAllocationFailed(failure) => Err(host_allocation_failed(failure)),
    }
}

/// The strict read bound to an extension catalog, charging the catalog
/// fallback to the caller-owned budget, with Contract IR's typed outcome.
#[implements("FR-110-AC-16")]
pub fn read_checked_package_with_extensions(
    bytes: &[u8],
    evidence: &CheckedPackageEvidence,
    extensions: &fsl_semantics::library::bundle::DefinitionCatalog,
    limits: V2ReadLimits,
    budget: &mut filament_contract_model::NativeJoinBudget,
) -> filament_contract_model::CheckedPackageBudgetedDispatchResult {
    use filament_contract_model::CheckedPackageBudgetedDispatchResult as Read;
    let catalog = checked_package_definition_catalog(extensions);
    match filament_contract_model::read_checked_package_with_catalog_and_budget(
        bytes,
        limits.for_ir(),
        evidence,
        &catalog,
        budget,
    ) {
        Read::AdmittedV2(package) => match crate::internal::plan_candidate_refusal(&package) {
            Some(refusal) => Read::Refused(refusal),
            None => Read::AdmittedV2(package),
        },
        Read::Refused(mut refusal) => {
            crate::internal::locate_plan_candidate_refusal(bytes, &mut refusal);
            Read::Refused(refusal)
        }
        outcome @ (Read::BudgetIncomplete(_)
        | Read::Exhausted(_)
        | Read::Incomplete(_)
        | Read::CatalogUnavailable(_)
        | Read::HostAllocationFailed(_)) => outcome,
    }
}

/// Strict admission against invocation-owned evidence and an extension
/// catalog ([`read_checked_package_with_extensions`]).
///
/// # Errors
/// Preserves strict-reader refusals and cumulative typed budget denials.
#[implements("FR-110-AC-16")]
pub fn admit_checked_package_with_catalog(
    bytes: &[u8],
    evidence: &CheckedPackageEvidence,
    extensions: &fsl_semantics::library::bundle::DefinitionCatalog,
    limits: V2ReadLimits,
    budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<CheckedPackageV2, PackageAdmissionRefusal> {
    use filament_contract_model::CheckedPackageBudgetedDispatchResult as Read;
    match read_checked_package_with_extensions(bytes, evidence, extensions, limits, budget) {
        Read::AdmittedV2(package) => Ok(*package),
        Read::Refused(refusal) => Err(of_reader_refusal(&refusal).naming_identity_in(Some(bytes))),
        Read::BudgetIncomplete(incomplete) => Err(budget_incomplete_refusal(incomplete)),
        Read::Exhausted(exhausted) => Err(budget_exhausted_refusal(exhausted, budget)),
        Read::Incomplete(incomplete) => Err(reader_ceiling_refusal(incomplete)),
        Read::CatalogUnavailable(error) => Err(unavailable_catalog_refusal(error)),
        Read::HostAllocationFailed(failure) => Err(host_allocation_failed(failure)),
    }
}

#[implements("FR-110-AC-16")]
#[implements("FR-940-AC-39")]
fn checked_package_definition_catalog(
    extensions: &fsl_semantics::library::bundle::DefinitionCatalog,
) -> filament_contract_model::DefinitionCatalog {
    let mut catalog = filament_contract_model::DefinitionCatalog::new();
    // These built-in selections are already classified by FSL's header and
    // qualification rules. Keep them out of IR's unknown/profile law check;
    // operation-specific value laws are admitted from the checked graph.
    for layer in fsl_semantics::value::layer::HeaderLayer::ALL {
        catalog.insert_selection(CheckedArtifactRef {
            authority: "agent-ix".into(),
            identity: layer.identity().into(),
        });
    }
    for role in fsl_semantics::value::always_roles()
        .into_iter()
        .chain([DefinitionRole::TextProfile, DefinitionRole::IeeeProfile])
    {
        catalog.insert_selection(CheckedArtifactRef {
            authority: "agent-ix".into(),
            identity: role.identity().into(),
        });
    }
    // The model header emits this closed role set as lock selections.
    for identity in ModelRole::ALL.into_iter().map(ModelRole::identity) {
        if fsl_semantics::value::layer::HeaderLayer::ALL
            .into_iter()
            .any(|layer| layer.identity() == identity)
        {
            continue;
        }
        catalog.insert_selection(CheckedArtifactRef {
            authority: "agent-ix".into(),
            identity: identity.into(),
        });
    }
    // Temporal headers emit this separate closed role set as lock selections.
    for identity in TemporalRole::ALL.into_iter().map(TemporalRole::identity) {
        if fsl_semantics::value::layer::HeaderLayer::ALL
            .into_iter()
            .any(|layer| layer.identity() == identity)
        {
            continue;
        }
        catalog.insert_selection(CheckedArtifactRef {
            authority: "agent-ix".into(),
            identity: identity.into(),
        });
    }
    for definition in extensions.iter() {
        if !definition.is_extension() {
            continue;
        }
        let reference = CheckedArtifactRef {
            authority: definition.exact().authority().into(),
            identity: definition.exact().identity().into(),
        };
        catalog.insert_extension(reference);
    }
    catalog
}

fn unavailable_catalog_refusal(
    error: filament_contract_model::CatalogReadError,
) -> PackageAdmissionRefusal {
    PackageAdmissionRefusal {
        limit: None,
        code: Code::RuntimeInvariant,
        cause: None,
        pointer: None,
        identity: None,
        reader_failure: Some(Box::new(PackageAdmissionReaderFailure::CatalogUnavailable(
            error,
        ))),
    }
}

#[implements("FR-255-AC-51")]
/// Preserve the native caller-budget stop and its exact configured setting.
pub fn budget_incomplete_refusal(
    incomplete: filament_contract_model::CheckedPackageBudgetIncomplete,
) -> PackageAdmissionRefusal {
    let setting = match incomplete.denied.resource {
        filament_contract_model::PackageReadResource::Work => fsl_foundation::Setting::I2WorkUnits,
        filament_contract_model::PackageReadResource::ReadStorage => {
            fsl_foundation::Setting::I2ReadStorageBytes
        }
    };
    PackageAdmissionRefusal {
        limit: Some(Box::new(fsl_foundation::diagnostic::LimitExceeded::new(
            setting,
            incomplete.limit,
            u128::from(incomplete.consumed),
        ))),
        code: Code::StageLimitExceeded,
        cause: Some(CheckedPackageRefusalCause::InsufficientNextCharge),
        pointer: incomplete
            .path
            .as_ref()
            .map(|path| path.as_str().to_owned()),
        identity: None,
        reader_failure: Some(Box::new(PackageAdmissionReaderFailure::BudgetIncomplete(
            incomplete,
        ))),
    }
}

#[implements("FR-255-AC-51")]
/// Preserve a native caller-budget stop whose diagnostic could not be funded.
pub fn budget_exhausted_refusal(
    exhausted: filament_contract_model::CheckedPackageReadExhausted,
    budget: &filament_contract_model::NativeJoinBudget,
) -> PackageAdmissionRefusal {
    let (setting, consumed) = match exhausted.denied.resource {
        filament_contract_model::PackageReadResource::Work => {
            (fsl_foundation::Setting::I2WorkUnits, budget.consumed().work)
        }
        filament_contract_model::PackageReadResource::ReadStorage => (
            fsl_foundation::Setting::I2ReadStorageBytes,
            budget.read_storage_consumed(),
        ),
    };
    PackageAdmissionRefusal {
        limit: Some(Box::new(fsl_foundation::diagnostic::LimitExceeded::new(
            setting,
            exhausted.configured_bound,
            u128::from(consumed).saturating_add(exhausted.denied.amount),
        ))),
        code: Code::StageLimitExceeded,
        cause: Some(CheckedPackageRefusalCause::InsufficientNextCharge),
        pointer: None,
        identity: None,
        reader_failure: Some(Box::new(PackageAdmissionReaderFailure::Exhausted(
            exhausted,
        ))),
    }
}

/// Own the invocation's domain documents once and supply authenticated library
/// values by shared ownership. Additional admitted libraries can be inserted
/// through IR's existing evidence API before subsequent reads.
///
/// # Errors
/// Refuses conflicting documents or library identities through IR's insertion API.
pub fn checked_package_evidence(
    documents: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &BTreeMap<String, Arc<CheckedPackageV2>>,
) -> Result<CheckedPackageEvidence, PackageAdmissionRefusal> {
    checked_package_evidence_with_documents(
        |visit| {
            for (identity, document) in documents.iter() {
                if !visit(identity, &document.to_json_bytes()) {
                    break;
                }
            }
        },
        dependencies,
    )
}

#[cfg(any(test, feature = "test-support"))]
fn checked_package_evidence_for_tests(
    documents: &BTreeMap<String, Vec<u8>>,
    dependencies: &BTreeMap<String, Arc<CheckedPackageV2>>,
) -> Result<CheckedPackageEvidence, PackageAdmissionRefusal> {
    checked_package_evidence_with_documents(
        |visit| {
            for (identity, document) in documents {
                if !visit(identity, document) {
                    break;
                }
            }
        },
        dependencies,
    )
}

fn checked_package_evidence_with_documents(
    visit_documents: impl FnOnce(&mut dyn FnMut(&str, &[u8]) -> bool),
    dependencies: &BTreeMap<String, Arc<CheckedPackageV2>>,
) -> Result<CheckedPackageEvidence, PackageAdmissionRefusal> {
    let mut evidence = CheckedPackageEvidence::new();
    // The one feature FSL emits and so the one it reads: a package that
    // requires another is refused by the reader.
    evidence.support_feature(DefinitionRole::Root.identity());
    let mut conflicting_identity = None;
    visit_documents(&mut |identity, document| {
        if evidence
            .insert_domain_package_document(identity, document)
            .is_err()
        {
            conflicting_identity = Some(identity.to_owned());
            false
        } else {
            true
        }
    });
    if let Some(identity) = conflicting_identity {
        return Err(PackageAdmissionRefusal {
            limit: None,
            code: Code::InvalidPackage,
            cause: Some(CheckedPackageRefusalCause::ConflictingDefinition),
            pointer: None,
            identity: Some(identity),
            reader_failure: None,
        });
    }
    for (identity, dependency) in dependencies {
        evidence
            .insert_dependency_package(identity.as_str(), Arc::clone(dependency))
            .map_err(|_| PackageAdmissionRefusal {
                limit: None,
                code: Code::InvalidPackage,
                cause: Some(CheckedPackageRefusalCause::ConflictingDefinition),
                pointer: None,
                identity: Some(identity.clone()),
                reader_failure: None,
            })?;
    }
    Ok(evidence)
}

/// The refusal IR's reader raised, with its pointer and typed cause. The
/// identity at fault is the caller's to read from the bytes.
#[ix_trace_rs::string_edge]
#[implements("FR-110-AC-16")]
fn of_reader_refusal(refusal: &CheckedPackageRefusal) -> PackageAdmissionRefusal {
    let pointer = refusal
        .loci
        .first()
        .and_then(|locus| locus.path.as_ref())
        .map(|path| path.as_str().to_owned());
    let cause = refusal.cause;
    // FR-940 "Claim names": a name shared by two `claim_names` rows is the one
    // ambiguous declaration, whichever reader found it. QSL-2545: the
    // contract-ir reader still reports `invalid_package` here; delete this
    // remap once the reader returns `ambiguous_declaration` itself.
    let ambiguous_claim = cause == Some(CheckedPackageRefusalCause::AmbiguousName)
        && pointer
            .as_deref()
            .is_some_and(|pointer| pointer.starts_with("/claim_names/"));
    let code = if refusal.code == CheckedPackageRefusalCode::MissingImport {
        Code::MissingImport
    } else if refusal.code == CheckedPackageRefusalCode::UnknownProfile {
        Code::UnknownProfile
    } else if ambiguous_claim {
        Code::AmbiguousDeclaration
    } else {
        Code::InvalidPackage
    };
    PackageAdmissionRefusal {
        limit: None,
        code,
        cause,
        pointer,
        identity: None,
        reader_failure: None,
    }
}

impl PackageAdmissionRefusal {
    /// The strict reader's cause, when the reader supplied one.
    #[must_use]
    #[implements("FR-110-AC-16")]
    pub fn reader_cause(&self) -> Option<&'static str> {
        self.cause
            .and_then(|cause| cause_spelling(cause).ok())
            .or_else(|| {
                matches!(
                    self.reader_failure.as_deref(),
                    Some(PackageAdmissionReaderFailure::CatalogUnavailable(_))
                )
                .then_some("operation-catalog-unavailable")
            })
    }

    /// The refusal spelled `code/cause for identity at pointer`, each part
    /// when present.
    #[must_use]
    #[implements("FR-110-AC-16")]
    pub fn label(&self) -> String {
        if let Some(PackageAdmissionReaderFailure::HostAllocationFailed(failure)) =
            self.reader_failure.as_deref()
        {
            return format!(
                "host allocation failed at {:?}, requested {} bytes (consumed {})",
                failure.stage, failure.requested, failure.consumed
            );
        }
        if let Some(PackageAdmissionReaderFailure::CatalogUnavailable(error)) =
            self.reader_failure.as_deref()
        {
            return format!("operation-catalog-unavailable: {error}");
        }
        let mut label = self.code.as_str().to_owned();
        if let Some(cause) = self.cause {
            if let Ok(spelling) = cause_spelling(cause) {
                label.push('/');
                label.push_str(spelling);
            }
        }
        if let Some(identity) = &self.identity {
            label.push_str(" for ");
            label.push_str(identity);
        }
        if let Some(pointer) = &self.pointer {
            label.push_str(" at ");
            label.push_str(pointer);
        }
        label
    }

    /// The cause as a catalog spelling: the reader's own cause, else the
    /// catalog default of the code (`insufficient-next-charge` for a reached
    /// ceiling, `missing-selection` for a missing import, `invalid-value`
    #[must_use]
    #[implements("FR-110-AC-16")]
    pub fn catalog_cause(&self) -> &'static str {
        let default = match self.code {
            Code::ResourceExhausted => "insufficient-next-charge",
            Code::MissingImport => "missing-selection",
            _ => "invalid-value",
        };
        self.reader_cause().unwrap_or(default)
    }
    /// The strict reader's refusal inside a failed evaluation read of a
    /// package the run compiled, with the reader's code, cause and pointer;
    /// `bytes` are the package bytes the read refused, from which a missing
    /// import names its identity. `None` for a failure that is no admission
    /// refusal: an emission that did not complete, a broken invariant, a
    /// cancellation.
    #[must_use]
    pub fn of_import_view(refusal: &ImportViewRefusal, bytes: Option<&[u8]>) -> Option<Self> {
        let ImportViewRefusal::Read { refusal, .. } = refusal else {
            return None;
        };
        let reader = |refusal: &V2ReadRefusal| match refusal {
            fsl_package_base::V2ReadRefusal::Envelope { refusal, .. } => {
                Some(of_reader_refusal(refusal))
            }
            fsl_package_base::V2ReadRefusal::HostAllocationFailed(failure) => {
                Some(host_allocation_failed(*failure))
            }
            fsl_package_base::V2ReadRefusal::Fault(_) => None,
            other => Some(Self {
                limit: None,
                code: other.code(),
                cause: None,
                pointer: None,
                identity: None,
                reader_failure: None,
            }),
        };
        let exhausted = |limit: &fsl_foundation::diagnostic::LimitExceeded| Self {
            limit: Some(Box::new(limit.clone())),
            code: Code::ResourceExhausted,
            cause: None,
            pointer: None,
            identity: None,
            reader_failure: None,
        };
        let found = match refusal.as_ref() {
            StageFailure::Refused(refusal) => reader(refusal),
            StageFailure::RefusedWithPayload(refusal, _) => reader(refusal),
            StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => {
                Some(exhausted(limit))
            }
            StageFailure::Cancelled(_) | StageFailure::Fault(_) => None,
        };
        found.map(|found| found.naming_identity_in(bytes))
    }

    /// This refusal, with the identity a missing import names read from the
    /// package `bytes` at its pointer.
    fn naming_identity_in(mut self, bytes: Option<&[u8]>) -> Self {
        if self.code == Code::MissingImport {
            self.identity = self
                .pointer
                .as_deref()
                .zip(bytes)
                .and_then(|(pointer, bytes)| identity_at(bytes, pointer));
        }
        self
    }
}

/// Serializer that extracts the spelling of an upstream unit variant.
#[cfg(feature = "test-support")]
pub struct CauseSpellingSerializer;
/// The internal serializer when test-support is disabled.
#[cfg(not(feature = "test-support"))]
pub(crate) struct CauseSpellingSerializer;

macro_rules! reject_non_unit_variant_methods {
    ($(fn $name:ident($($argument:ident: $kind:ty),*);)+) => {
        $(
            fn $name(self, $($argument: $kind),*) -> Result<Self::Ok, Self::Error> {
                Err(serde::ser::Error::custom("expected a unit variant"))
            }
        )+
    };
}

impl serde::Serializer for CauseSpellingSerializer {
    type Ok = &'static str;
    type Error = serde_json::Error;
    type SerializeSeq = serde::ser::Impossible<Self::Ok, Self::Error>;
    type SerializeTuple = serde::ser::Impossible<Self::Ok, Self::Error>;
    type SerializeTupleStruct = serde::ser::Impossible<Self::Ok, Self::Error>;
    type SerializeTupleVariant = serde::ser::Impossible<Self::Ok, Self::Error>;
    type SerializeMap = serde::ser::Impossible<Self::Ok, Self::Error>;
    type SerializeStruct = serde::ser::Impossible<Self::Ok, Self::Error>;
    type SerializeStructVariant = serde::ser::Impossible<Self::Ok, Self::Error>;

    reject_non_unit_variant_methods! {
        fn serialize_bool(_value: bool);
        fn serialize_i8(_value: i8);
        fn serialize_i16(_value: i16);
        fn serialize_i32(_value: i32);
        fn serialize_i64(_value: i64);
        fn serialize_u8(_value: u8);
        fn serialize_u16(_value: u16);
        fn serialize_u32(_value: u32);
        fn serialize_u64(_value: u64);
        fn serialize_f32(_value: f32);
        fn serialize_f64(_value: f64);
        fn serialize_char(_value: char);
        fn serialize_str(_value: &str);
        fn serialize_bytes(_value: &[u8]);
    }

    fn serialize_none(self) -> Result<Self::Ok, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_some<T: ?Sized + serde::Serialize>(
        self,
        _value: &T,
    ) -> Result<Self::Ok, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_unit(self) -> Result<Self::Ok, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_unit_struct(self, _name: &'static str) -> Result<Self::Ok, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_unit_variant(
        self,
        _name: &'static str,
        _index: u32,
        variant: &'static str,
    ) -> Result<Self::Ok, Self::Error> {
        Ok(variant)
    }

    fn serialize_newtype_struct<T: ?Sized + serde::Serialize>(
        self,
        _name: &'static str,
        _value: &T,
    ) -> Result<Self::Ok, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_newtype_variant<T: ?Sized + serde::Serialize>(
        self,
        _name: &'static str,
        _index: u32,
        _variant: &'static str,
        _value: &T,
    ) -> Result<Self::Ok, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_seq(self, _len: Option<usize>) -> Result<Self::SerializeSeq, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_tuple(self, _len: usize) -> Result<Self::SerializeTuple, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_tuple_struct(
        self,
        _name: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeTupleStruct, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_tuple_variant(
        self,
        _name: &'static str,
        _index: u32,
        _variant: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeTupleVariant, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_map(self, _len: Option<usize>) -> Result<Self::SerializeMap, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_struct(
        self,
        _name: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeStruct, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }

    fn serialize_struct_variant(
        self,
        _name: &'static str,
        _index: u32,
        _variant: &'static str,
        _len: usize,
    ) -> Result<Self::SerializeStructVariant, Self::Error> {
        Err(serde::ser::Error::custom("expected a unit variant"))
    }
}

/// Returns the serde spelling of an upstream unit-variant cause.
#[cfg(feature = "test-support")]
pub fn cause_spelling(
    cause: CheckedPackageRefusalCause,
) -> Result<&'static str, serde_json::Error> {
    serde::Serialize::serialize(&cause, CauseSpellingSerializer)
}

/// Internal implementation used by admission in production builds.
#[cfg(not(feature = "test-support"))]
pub(crate) fn cause_spelling(
    cause: CheckedPackageRefusalCause,
) -> Result<&'static str, serde_json::Error> {
    serde::Serialize::serialize(&cause, CauseSpellingSerializer)
}

/// The domain package identity the value at `pointer` of the package JSON
/// names: the value itself when it is a string, else its `identity` member.
fn identity_at(bytes: &[u8], pointer: &str) -> Option<String> {
    let document: serde_json::Value = serde_json::from_slice(bytes).ok()?;
    let value = document.pointer(pointer)?;
    value
        .as_str()
        .or_else(|| value.get("identity").and_then(serde_json::Value::as_str))
        .map(str::to_owned)
}

#[cfg(test)]
mod host_allocation_tests {
    use super::*;
    use ix_trace_rs::trace;

    /// A host allocation failure during the strict read says nothing about the
    /// package: it is the catalogued `resource_exhausted`/`allocation-failed`
    /// host failure, with its stage and charged size and no package locus.
    #[trace("FR-096-AC-24")]
    #[test]
    fn a_host_allocation_failure_is_an_internal_failure_not_a_package_refusal() {
        // Supplied native payloads: transport controls, not allocator injection.
        for (stage, ordinal, form, requested, consumed, stage_name) in [
            (
                filament_contract_model::PackageReadStage::Envelope,
                0,
                "package_bytes",
                32,
                64,
                "Envelope",
            ),
            (
                filament_contract_model::PackageReadStage::Graph,
                7,
                "model_correspondence_node_ref_order",
                128,
                512,
                "Graph",
            ),
        ] {
            let failure = filament_contract_model::CheckedPackageHostAllocationFailed {
                stage,
                locus: filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::PackageRead(
                        stage, ordinal,
                    ),
                    form,
                },
                requested,
                consumed,
            };
            let refusal = host_allocation_failed(failure);
            assert_eq!(refusal.code, Code::RuntimeInvariant,);
            assert_eq!(refusal.cause, None);
            assert_eq!(refusal.pointer, None);
            assert_eq!(refusal.identity, None);
            assert_eq!(
                refusal.reader_failure,
                Some(Box::new(
                    PackageAdmissionReaderFailure::HostAllocationFailed(failure)
                ))
            );
            assert!(refusal.label().contains(stage_name));
            assert!(refusal.label().contains(&format!("{requested} bytes")));
        }
    }

    /// FR-255-AC-51: the strict-read storage denial keeps its own setting.
    #[trace("FR-255-AC-51", "TC-721")]
    #[test]
    fn strict_read_storage_denial_names_the_byte_setting() {
        let refusal =
            budget_incomplete_refusal(filament_contract_model::CheckedPackageBudgetIncomplete {
                denied: filament_contract_model::PackageReadDeniedCharge {
                    resource: filament_contract_model::PackageReadResource::ReadStorage,
                    amount: 5,
                },
                limit: 4,
                consumed: 9,
                path: None,
            });
        let limit = refusal.limit.expect("the budget denial has a limit");
        assert_eq!(limit.setting(), fsl_foundation::Setting::I2ReadStorageBytes);
        assert_eq!(limit.configured_bound(), 4);
        assert_eq!(limit.actual(), 9);
        assert_eq!(refusal.code, Code::StageLimitExceeded);
    }
}
