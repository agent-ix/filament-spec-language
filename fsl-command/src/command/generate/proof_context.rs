// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original checked target retained for selected proof generation.

use super::semantic_value;

/// Authenticated source identity for one selected generate item.
#[derive(Clone, Debug)]
pub struct GenerateClaimContext<'p> {
    package: &'p filament_contract_model::CheckedPackageV2,
    occurrence: semantic_value::provenance::OccurrenceKey,
    pub(super) request_index: Option<fsl_foundation::RequestIndex>,
    pub(super) function: Option<String>,
    pub(super) identities: Option<&'p fsl_package::ReadIdentityRows>,
    pub(super) source_emission: Option<&'p fsl_package_base::Emission>,
}

impl<'p> GenerateClaimContext<'p> {
    /// The exact admitted occurrence selected by FR-290.
    pub fn occurrence(&self) -> &semantic_value::provenance::OccurrenceKey {
        &self.occurrence
    }

    /// The original item index when this context is passed to the selected callback.
    pub fn request_index(&self) -> Option<fsl_foundation::RequestIndex> {
        self.request_index
    }

    /// Verify that preparation borrows the exact checked package and requested occurrence.
    pub fn owns_prepared_proof(&self, proof: &fsl_package::PreparedProof<'_>) -> bool {
        let job = proof.job();
        std::ptr::eq(self.package, job.package())
            && std::ptr::eq(&self.occurrence, job.occurrence())
    }

    /// Prepare the checked proof of this exact selected generate occurrence.
    pub fn prepare_proof(
        &self,
        kind: filament_contract_model::CapabilityKind,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<fsl_package::PreparedProof<'_>, fsl_package::ProofSelectionRefusal> {
        if let Some(function) = &self.function {
            if kind != filament_contract_model::CapabilityKind::ValueValidity {
                return Err(fsl_package::ProofSelectionRefusal::Form);
            }
            return fsl_package::PreparedProof::select_boolean_function(
                self.package,
                &self.occurrence,
                function,
                self.source_emission.map_or(
                    fsl_package::ProofSource::Admitted(self.identities),
                    fsl_package::ProofSource::Emitted,
                ),
                bounds,
                storage,
            );
        }
        if let Some(emission) = self.source_emission {
            return fsl_package::PreparedProof::select_from_source(
                self.package,
                emission,
                &self.occurrence,
                kind,
                bounds,
                storage,
            );
        }
        fsl_package::PreparedProof::select(
            self.package,
            &self.occurrence,
            kind,
            self.identities,
            bounds,
            storage,
        )
    }

    pub(super) fn from_occurrence(
        package: &'p filament_contract_model::CheckedPackageV2,
        occurrence: semantic_value::provenance::OccurrenceKey,
    ) -> Self {
        Self {
            package,
            occurrence,
            request_index: None,
            function: None,
            identities: None,
            source_emission: None,
        }
    }
}

/// Strict package produced by the driver's prepare phase. FSL uses this
/// reader-owned view to resolve each requested claim before dispatch.
pub trait GeneratePrepared {
    /// The exact checked package returned by FSL's strict read in preparation.
    fn checked_package(&self) -> &filament_contract_model::CheckedPackageV2;

    /// The original emission the strict reader admitted for a source request.
    fn source_emission(&self) -> Option<&fsl_package_base::Emission> {
        None
    }
}
