// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof metadata for the original checked generation requirement.

use ix_trace_rs::implements;

use filament_contract_model::{CheckedOccurrence, CheckedOccurrenceRole};
use filament_exact::{Bounds, StorageBudget};
use fsl_foundation::RequestIndex;
use fsl_package::proof::{Occurrence, ProofJob, ProofSelectionRefusal, ProofTarget};

use super::{
    capability_from_row, GenerateAdmittedInputs, GenerateClaimContext,
    GeneratePackageRequirementRows, GeneratePrepared, GenerateRequestItem,
};

impl GenerateAdmittedInputs {
    /// Ensure the optional source loan belongs to the original native request.
    #[implements("FSpec-FR-840-AC-6")]
    pub(super) fn proof_source<'a>(
        &self,
        prepared: &'a impl GeneratePrepared,
        bounds: &Bounds,
    ) -> Result<Option<&'a fsl_replay_spine::spine::CheckedUnit>, ProofSelectionRefusal> {
        let Some(unit) = prepared.source_unit() else {
            return Ok(None);
        };
        let Self::Source(inputs) = self else {
            return Err(ProofSelectionRefusal::ForeignPackage);
        };
        let source = unit.source();
        let original = inputs.program.source();
        if source.identity() != original.identity()
            || source.path() != original.path()
            || source.text().len() != original.text().len()
        {
            return Err(ProofSelectionRefusal::ForeignPackage);
        }
        for (actual, original) in source
            .text()
            .as_bytes()
            .chunks(64 * 1024)
            .zip(original.text().as_bytes().chunks(64 * 1024))
        {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if actual != original {
                return Err(ProofSelectionRefusal::ForeignPackage);
            }
        }
        for imported in prepared.checked_package().direct_dependencies() {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            let identity = fsl_semantics::library::LibraryName::new(imported.name())
                .map_err(|_| ProofSelectionRefusal::ForeignPackage)?;
            let original = unit
                .admitted_libraries()
                .shared_package(&identity)
                .ok_or(ProofSelectionRefusal::ForeignPackage)?;
            if imported != original.as_ref() {
                return Err(ProofSelectionRefusal::ForeignPackage);
            }
        }
        Ok(Some(unit))
    }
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
    pub(super) proof_target: Option<ProofTarget<'a>>,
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

    /// The target and complete member census selected from the original source.
    pub const fn proof_target(&self) -> Option<&ProofTarget<'a>> {
        self.proof_target.as_ref()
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
            return ProofJob::for_function(original, function, self.bounds, self.storage);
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
