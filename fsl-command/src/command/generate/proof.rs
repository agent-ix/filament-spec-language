// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof metadata for the original checked generation requirement.

use ix_trace_rs::implements;

use filament_contract_model::{CheckedNodeId, CheckedOccurrence, CheckedOccurrenceRole};
use filament_exact::{Bounds, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::RequestIndex;
use fsl_package::proof::{Occurrence, ProofJob, ProofSelectionRefusal, ProofTarget};
use fsl_package::{
    BarePackage, BareSupply, DependencyArtifact, IdentityFileRefusal, ReadEqualityRows,
    ReadIdentityRows,
};
use std::sync::Arc;

use super::{
    capability_from_row, source_invariant, GenerateAdmittedInputs, GeneratePackageRequirementRows,
    GeneratePrepared, GenerateRequestItem, GenerateRunFailure, GenerateSelection, GenerateTarget,
    NativeInvariantMembers,
};

/// Authenticated source identity for one selected generate item.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenerateClaimContext {
    occurrence: OccurrenceKey,
    function: Option<fsl_package::ValueFunction>,
}

impl GenerateClaimContext {
    /// The exact admitted occurrence selected by FR-290.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    pub(super) fn value_function_node(&self) -> Option<&CheckedNodeId> {
        self.function.as_ref().map(|function| &function.node)
    }

    pub(super) fn from_occurrence(occurrence: OccurrenceKey) -> Self {
        Self {
            occurrence,
            function: None,
        }
    }

    pub(super) fn record_function(&mut self, function: fsl_package::ValueFunction) {
        self.function = Some(function);
    }
}

/// The single proof target prepared for the selected Generate request item.
#[non_exhaustive]
pub enum GenerateProofTarget<'a> {
    /// The target and members retained by the strict checked package.
    Checked(ProofTarget<'a>),
    /// The native invariant with its original ordered preservation census.
    NativeInvariant(NativeInvariantMembers<'a>),
}

pub(super) enum GenerateProofAuthority {
    Source(Option<fsl_foundation::Source>),
    Package {
        checked: Arc<filament_contract_model::CheckedPackageV2>,
        identities: Arc<ReadIdentityRows>,
        equality: Option<Arc<ReadEqualityRows>>,
        dependencies: Arc<[DependencyArtifact]>,
    },
}

#[derive(Clone, Copy)]
pub(super) enum GenerateProofAcquisition<'a> {
    Source(&'a super::GenerateSourceHandoff),
    Package(BareSupply<'a>, &'a [DependencyArtifact]),
}

impl GenerateProofAuthority {
    /// Retain the original route and proof owner before preparation can take the parse.
    pub(super) fn capture(inputs: &GenerateAdmittedInputs) -> Self {
        match inputs {
            GenerateAdmittedInputs::Source(source) => Self::Source(
                source
                    .parsed_program()
                    .and_then(Result::ok)
                    .map(|parsed| parsed.source().clone()),
            ),
            GenerateAdmittedInputs::Package(package) => Self::Package {
                checked: Arc::clone(package.shared_package()),
                identities: Arc::clone(&package.identity_rows),
                equality: package.equality_rows.clone(),
                dependencies: Arc::clone(&package.dependencies),
            },
        }
    }

    /// Authenticate the checked package before resolving the selected proof items.
    #[implements("FSpec-FR-840-AC-6")]
    pub(super) fn proof_source<'a>(
        &'a self,
        prepared: &'a impl GeneratePrepared,
        selected: &filament_contract_model::CheckedPackageV2,
        items: &[GenerateRequestItem],
        selections: &[GenerateSelection],
    ) -> Result<Option<GenerateProofAcquisition<'a>>, ProofSelectionRefusal> {
        if !items.iter().zip(selections).any(|(item, selection)| {
            item.target == GenerateTarget::ProofHarness
                && matches!(selection, GenerateSelection::Selected { .. })
        }) {
            return Ok(None);
        }
        let handoff = prepared.source_handoff();
        match (self, handoff) {
            (Self::Source(Some(original)), Some(handoff))
                if handoff.source_unit().source().same_document(original)
                    && std::ptr::eq(handoff.checked_package().as_ref(), selected) =>
            {
                Ok(Some(GenerateProofAcquisition::Source(handoff)))
            }
            (
                Self::Package {
                    checked,
                    identities,
                    equality,
                    dependencies,
                },
                None,
            ) if std::ptr::eq(checked.as_ref(), selected) => {
                Ok(Some(GenerateProofAcquisition::Package(
                    BareSupply {
                        identities,
                        equality: equality.as_deref(),
                    },
                    dependencies,
                )))
            }
            _ => Err(ProofSelectionRefusal::ForeignPackage),
        }
    }
}

fn prepare_proof_target<'a>(
    source: Option<GenerateProofAcquisition<'a>>,
    job: &ProofJob<'a>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<GenerateProofTarget<'a>, ProofSelectionRefusal> {
    match source_invariant::select(source, job, bounds, storage)? {
        Some(members) => Ok(GenerateProofTarget::NativeInvariant(members)),
        None => job
            .target(bounds, storage)
            .map(GenerateProofTarget::Checked),
    }
}

pub(super) fn prepare_dispatch<'a>(
    request: RequestIndex,
    item: &'a GenerateRequestItem,
    backend: &'a str,
    claim: &'a GenerateClaimContext,
    rows: &GeneratePackageRequirementRows<'a>,
    source: Option<GenerateProofAcquisition<'a>>,
    limits: Option<&'a crate::command::limits::CommandLimits>,
) -> Result<GenerateDispatch<'a>, GenerateRunFailure> {
    let proof = if item.target == GenerateTarget::ProofHarness {
        let kind = fsl_semantics::check::capability_from_wire(&item.kind)
            .map_err(|_| GenerateRunFailure::SelectionPlan)?;
        Some(rows.proof_job(claim, kind)?)
    } else {
        None
    };
    let proof_target = proof
        .as_ref()
        .map(|job| prepare_proof_target(source, job, rows.bounds, rows.storage))
        .transpose()?;
    Ok(GenerateDispatch {
        request,
        item,
        backend,
        claim,
        proof,
        proof_target,
        proof_source: source,
        bounds: rows.bounds,
        storage: rows.storage,
        limits,
    })
}

/// The original request item and its checked source, lent by the FSL dispatch.
///
/// The request index and resource owners come from the original dispatch.
///
/// ```compile_fail,E0616
/// use fsl_command::command::GenerateDispatch;
/// fn replace_request(dispatch: &mut GenerateDispatch<'_>) {
///     dispatch.request = fsl_foundation::RequestIndex::new(1);
/// }
/// ```
pub struct GenerateDispatch<'a> {
    pub(super) request: RequestIndex,
    pub(super) item: &'a GenerateRequestItem,
    pub(super) backend: &'a str,
    pub(super) claim: &'a GenerateClaimContext,
    pub(super) proof: Option<ProofJob<'a>>,
    pub(super) proof_target: Option<GenerateProofTarget<'a>>,
    proof_source: Option<GenerateProofAcquisition<'a>>,
    pub(super) bounds: &'a Bounds,
    pub(super) storage: &'a StorageBudget,
    pub(super) limits: Option<&'a crate::command::limits::CommandLimits>,
}

impl<'a> GenerateDispatch<'a> {
    /// Position in the original admitted request.
    pub const fn request(&self) -> RequestIndex {
        self.request
    }

    /// The original admitted item.
    pub const fn item(&self) -> &'a GenerateRequestItem {
        self.item
    }

    /// The backend selected during the original item's preparation.
    pub const fn backend(&self) -> &'a str {
        self.backend
    }

    /// The selected occurrence and source attribution.
    pub const fn claim(&self) -> &'a GenerateClaimContext {
        self.claim
    }

    /// The original reader-owned proof subject for a proof-harness request.
    pub const fn proof(&self) -> Option<&ProofJob<'a>> {
        self.proof.as_ref()
    }

    /// The proof target selected from the original admitted package.
    pub const fn proof_target(&self) -> Option<&GenerateProofTarget<'a>> {
        self.proof_target.as_ref()
    }

    /// Lend the selected proof's original reader and its authenticated witnesses.
    /// The source route uses the retained E4 emission. The package route uses
    /// the witness rows originally admitted with the request.
    #[implements("FSpec-FR-840-AC-6", "FSpec-FR-834-AC-6")]
    pub fn with_proof_reader<T>(
        &self,
        read: impl for<'reader> FnOnce(BarePackage<'reader>) -> T,
    ) -> Result<T, ProofSelectionRefusal> {
        let proof = self.proof.as_ref().ok_or(ProofSelectionRefusal::Target)?;
        let package = proof.original().package();
        let source = self.proof_source.ok_or(ProofSelectionRefusal::Target)?;
        let (bounds, storage) = self.owner();
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        match source {
            GenerateProofAcquisition::Source(handoff) => {
                let unit = handoff.source_unit();
                fsl_package::SourceSupply::with_import_artifacts(
                    unit.package(),
                    unit.admitted_libraries(),
                    bounds,
                    storage,
                    |imports| {
                        let emission = handoff.emitted().emission();
                        let identities =
                            fsl_package::identity_rows(emission, package, bounds, storage)
                                .map_err(|failure| match failure {
                                    IdentityFileRefusal::Stopped(stop) => {
                                        ProofSelectionRefusal::Stopped(stop)
                                    }
                                    IdentityFileRefusal::Rows(rows) => {
                                        proof_join_refusal(rows.into())
                                    }
                                    IdentityFileRefusal::Native(failure) => {
                                        proof_join_refusal((*failure).into())
                                    }
                                    _ => ProofSelectionRefusal::ForeignPackage,
                                })?;
                        let equality =
                            fsl_package::equality_witness(emission, package, bounds, storage)
                                .map_err(|rows| proof_join_refusal(rows.into()))?;
                        let supply = BareSupply {
                            identities: &identities,
                            equality: Some(&equality),
                        };
                        join_proof_reader(package, supply, imports, (bounds, storage)).map(read)
                    },
                )
                .map_err(|failure| match failure {
                    fsl_package::SourceSupplyRefusal::Native(failure) => {
                        proof_join_refusal(failure)
                    }
                    fsl_package::SourceSupplyRefusal::Incomplete(_) => {
                        ProofSelectionRefusal::Target
                    }
                })?
            }
            GenerateProofAcquisition::Package(supply, dependencies) => {
                join_proof_reader(package, supply, dependencies, (bounds, storage)).map(read)
            }
        }
    }

    /// The live owners of the original selected request.
    pub const fn owner(&self) -> (&'a Bounds, &'a StorageBudget) {
        (self.bounds, self.storage)
    }

    /// The originally supplied command settings, when invoked from command intake.
    pub const fn limits(&self) -> Option<&'a crate::command::limits::CommandLimits> {
        self.limits
    }
}

fn join_proof_reader<'a>(
    package: &'a filament_contract_model::CheckedPackageV2,
    supply: BareSupply<'a>,
    dependencies: &'a [DependencyArtifact],
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<BarePackage<'a>, ProofSelectionRefusal> {
    let reader = BarePackage::new(package)
        .with_dependency_artifacts(dependencies, bounds, storage)
        .map_err(|failure| match failure {
            fsl_package_base::DependencyJoinRefusal::Native(failure) => proof_join_refusal(failure),
            fsl_package_base::DependencyJoinRefusal::Name { .. } => {
                ProofSelectionRefusal::ForeignPackage
            }
        })?
        .with_supply(supply, bounds, storage)
        .map_err(proof_join_refusal)?;
    if reader.identities().is_none() {
        return Err(ProofSelectionRefusal::ForeignPackage);
    }
    Ok(reader)
}

fn proof_join_refusal(failure: fsl_package_base::NativeJoinFailure) -> ProofSelectionRefusal {
    failure.into_stop().map_or(
        ProofSelectionRefusal::Target,
        ProofSelectionRefusal::Stopped,
    )
}

impl<'a> GeneratePackageRequirementRows<'a> {
    /// Borrow the exact requirement already selected for this checked occurrence.
    #[implements("FSpec-FR-840-AC-6", "FSpec-FR-834-AC-6")]
    pub(super) fn proof_job(
        &self,
        claim: &GenerateClaimContext,
        kind: filament_checked::model::capability::Capability,
    ) -> Result<ProofJob<'a>, ProofSelectionRefusal> {
        self.bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        let occurrence = claim.occurrence();
        let role = CheckedOccurrenceRole::from_wire(occurrence.origin().role().as_str())
            .ok_or(ProofSelectionRefusal::WrongRequirement)?;
        let site = CheckedOccurrence {
            role,
            ordinal: occurrence.origin().ordinal(),
        };
        let key = fsl_package::wire_id::try_structural_id_bounded(
            occurrence.node(),
            self.bounds,
            self.storage,
        )
        .map_err(|error| match error {
            fsl_package::wire_id::BoundedStructuralIdError::Stopped(stop) => {
                ProofSelectionRefusal::Stopped(stop)
            }
            fsl_package::wire_id::BoundedStructuralIdError::Allocation(source) => {
                ProofSelectionRefusal::Allocation(source)
            }
        })?;
        let original = Occurrence::from_checked(self.package, &key, &site)
            .ok_or(ProofSelectionRefusal::WrongRequirement)?;
        if let Some(function) = &claim.function {
            if kind != filament_checked::model::capability::Capability::ValueValidity {
                return Err(ProofSelectionRefusal::WrongRequirement);
            }
            return ProofJob::for_function_value_validity(
                original,
                function,
                self.bounds,
                self.storage,
            );
        }
        let structural = self.package.structural_key(original.node());
        let mut selected = None;
        for (index, row) in self.rows() {
            self.bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if capability_from_row(row.kind) != kind || row.occurrence != site {
                continue;
            }
            if self.package.structural_key(&row.claim) == structural
                && selected.replace((index, row.kind)).is_some()
            {
                return Err(ProofSelectionRefusal::WrongRequirement);
            }
        }
        let (row, capability) = selected.ok_or(ProofSelectionRefusal::WrongRequirement)?;
        ProofJob::select(self.package, original, row, capability, self.bounds)
    }
}
