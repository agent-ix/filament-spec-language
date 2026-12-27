// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof metadata for the original checked generation requirement.

use ix_trace_rs::implements;

use super::{capability_from_row, GeneratePackageRequirementRows};

impl<'a> GeneratePackageRequirementRows<'a> {
    /// Borrow the exact requirement already selected for this checked occurrence.
    #[implements("FSpec-FR-840-AC-6", "FSpec-FR-834-AC-6")]
    pub fn proof_job(
        &self,
        node: &filament_contract_model::CheckedNodeId,
        site: &filament_contract_model::CheckedOccurrence,
        kind: filament_checked::model::capability::Capability,
        request: fsl_foundation::RequestIndex,
    ) -> Result<fsl_package::proof::ProofJob<'a>, fsl_package::proof::ProofSelectionRefusal> {
        use fsl_package::proof::{Occurrence, ProofJob, ProofSelectionRefusal};

        self.bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        let original = Occurrence::from_checked(self.package, node, site)
            .ok_or(ProofSelectionRefusal::WrongRequirement)?;
        let key = self
            .package
            .structural_key(original.node())
            .ok_or(ProofSelectionRefusal::WrongRequirement)?;
        let mut selected = None;
        for (index, row) in self.rows() {
            self.bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if capability_from_row(row.kind) != kind || &row.occurrence != site {
                continue;
            }
            if self.package.structural_key(&row.claim) == Some(key)
                && selected.replace((index, row.kind)).is_some()
            {
                return Err(ProofSelectionRefusal::WrongRequirement);
            }
        }
        let (row, capability) = selected.ok_or(ProofSelectionRefusal::WrongRequirement)?;
        ProofJob::select(
            self.package,
            original,
            row,
            capability,
            request,
            (self.bounds, self.storage),
        )
    }
}
