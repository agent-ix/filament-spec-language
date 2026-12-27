// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepare the linked proof of the original negotiated item.

use super::{
    AdmittedProviderPackage, Capability, ProviderRequest, ProviderTarget, RequestIndex,
    RequirementItem,
};

impl<'p> AdmittedProviderPackage<'p> {
    pub(crate) fn new(
        checked: &'p filament_contract_model::CheckedPackageV2,
        identities: Option<&'p fsl_package::ReadIdentityRows>,
        bytes: &[u8],
        dependencies: &[fsl_package::DependencyArtifact],
    ) -> Self {
        Self {
            checked,
            identities,
            bytes: bytes.to_vec(),
            dependencies: dependencies
                .iter()
                .map(|dependency| fsl_replay::HybridProcessDependency {
                    identity: dependency.identity.clone(),
                    package: dependency.bytes.to_vec(),
                })
                .collect(),
        }
    }
}

impl<'r> ProviderRequest<'r> {
    /// The routed request items, in request order (FR-331 `request.items`),
    /// each at its position in this request; [`Self::targets`] keeps their
    /// order, and `analyze` joins each verdict back to its own item by it.
    pub fn items(&self) -> &[RequirementItem] {
        &self.items
    }

    /// The claim target of each item, in [`Self::items`] order.
    pub fn targets(&self) -> &[ProviderTarget<'r>] {
        &self.targets
    }

    /// Prepare the exact negotiated item under the provided live proof bounds.
    pub fn prepare_proof(
        &self,
        index: RequestIndex,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<fsl_package::PreparedProof<'_>, fsl_package::ProofSelectionRefusal> {
        use filament_contract_model::CapabilityKind;
        use fsl_package::ProofSelectionRefusal;

        let (item, target) = self.proof_item(index).ok_or(ProofSelectionRefusal::Requirement)?;
        let kind = match item.kind() {
            Capability::ValueValidity => CapabilityKind::ValueValidity,
            Capability::OperationContract => CapabilityKind::OperationContract,
            Capability::FiniteReplay => CapabilityKind::FiniteReplay,
            Capability::TemporalSatisfaction => CapabilityKind::TemporalSatisfaction,
            Capability::GlobalConformance => CapabilityKind::GlobalConformance,
            Capability::Monitorability => CapabilityKind::Monitorability,
            Capability::LocalProjection => CapabilityKind::LocalProjection,
            Capability::Refinement => CapabilityKind::Refinement,
            Capability::Realizability => CapabilityKind::Realizability,
            Capability::Composition => CapabilityKind::Composition,
            Capability::ProbabilisticSatisfaction => CapabilityKind::ProbabilisticSatisfaction,
            Capability::Schedulability => CapabilityKind::Schedulability,
        };
        if let ProviderTarget::Value(target) = target {
            if target.form() == fsl_replay::value_check::ClaimForm::Clause {
                return fsl_package::PreparedProof::select_boolean_function(
                    self.checked,
                    item.occurrence(),
                    &target.function_name().render_dotted(),
                    self.source_emission.map_or(
                        fsl_package::ProofSource::Admitted(self.identities),
                        fsl_package::ProofSource::Emitted,
                    ),
                    bounds,
                    storage,
                );
            }
        }
        if let Some(emission) = self.source_emission {
            return fsl_package::PreparedProof::select_from_source(
                self.checked,
                emission,
                item.occurrence(),
                kind,
                bounds,
                storage,
            );
        }
        fsl_package::PreparedProof::select(
            self.checked,
            item.occurrence(),
            kind,
            self.identities,
            bounds,
            storage,
        )
    }

    /// Verify that a prepared proof still borrows the original negotiated item.
    pub fn owns_prepared_proof(
        &self,
        index: RequestIndex,
        proof: &fsl_package::PreparedProof<'_>,
    ) -> bool {
        let job = proof.job();
        std::ptr::eq(self.checked, job.package())
            && self.proof_item(index).is_some_and(|(item, _)| {
                std::ptr::eq(item.occurrence(), job.occurrence())
            })
    }

    fn proof_item(&self, index: RequestIndex) -> Option<(&RequirementItem, &ProviderTarget<'r>)> {
        let mut matching = self
            .items
            .iter()
            .enumerate()
            .filter(|(_, item)| item.index() == index);
        let (position, item) = matching.next()?;
        let target = self.targets.get(position)?;
        (matching.next().is_none() && target.claim() == item.occurrence()).then_some((item, target))
    }
}
