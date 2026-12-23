// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original admitted package simulation input, retained once for routing
//! and execution. Its private fields cannot be replaced by prepared caller data.

mod fact;
mod simulation;
pub(crate) use fact::OperationContractFact;
use simulation::{simulation_facts, SimulationFacts};

use filament_contract_model::{CapabilityKind, CheckedNodeId, CheckedOccurrenceRole};
use filament_exact::{Bounds, NodeKey, Stop, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_engine_kernel::model_check::refinement_kernel::read::step_mappings;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package::{AnalysisView, BarePackage};
use fsl_replay_base::contract_check::vocabulary::ContractSimulationData;
use fsl_replay_base::refinement::package::vocabulary::{OpenArgumentRows, PackageRefinement};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

/// A missing admitted fact or a bounded stop while reading package input.
#[derive(Debug, thiserror::Error)]
pub(crate) enum PackageInputError {
    /// The package did not provide a required fact.
    #[error(transparent)]
    Fact(#[from] OperationContractFact),
    /// A bounded read stopped under the route context.
    #[error("package input read stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for PackageInputError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// A package's original generated simulation family. Only the native reader
/// below constructs it; neither the owner nor the prepared rows are mutable.
pub(crate) struct PackageSimulationInput<'r, 'p> {
    family: NodeKey,
    ordinal: u64,
    refinement: PackageRefinement<'r>,
    facts: SimulationFacts,
    input: &'r PackageModelInput<'p>,
    abstract_initial: Vec<DocumentRef>,
}

impl<'r, 'p> PackageSimulationInput<'r, 'p> {
    /// Read the same package body once, preserving its original owner and
    /// type-walk limit. The acquired input is shared by routing and execution.
    #[implements("FR-940-AC-54", "FR-146-AC-8")]
    pub(crate) fn from_package(
        package: &'r BarePackage<'p>,
        input: &'r PackageModelInput<'p>,
        declaration: &CheckedNodeId,
        occurrence: &OccurrenceKey,
        abstract_initial: Vec<DocumentRef>,
        position_limit: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, PackageInputError> {
        if occurrence.origin().role().as_str() != CheckedOccurrenceRole::Generated.as_wire() {
            { eprintln!("TEMPDBG site {}", line!()); return Err(OperationContractFact::GeneratedRefinementOccurrenceIdentity.into()); }
        }
        let family = package
            .node_key(declaration, bounds, storage)?
            .ok_or_else(|| { eprintln!("TEMPDBG site {}", line!()); OperationContractFact::GeneratedRefinementOccurrenceIdentity })?;
        if &family != occurrence.node() {
            { eprintln!("TEMPDBG site {}", line!()); return Err(OperationContractFact::GeneratedRefinementOccurrenceIdentity.into()); }
        }
        if !package.package().requirement_items().iter().any(|row| {
            row.kind == CapabilityKind::OperationContract
                && row.claim == *declaration
                && row.occurrence.role == CheckedOccurrenceRole::Generated
                && row.occurrence.ordinal == occurrence.origin().ordinal()
        }) {
            { eprintln!("TEMPDBG site {} ordinal {} rows {:?}", line!(), occurrence.origin().ordinal(), package.package().requirement_items().iter().filter(|r| r.kind == CapabilityKind::OperationContract).map(|r| (r.claim == *declaration, r.occurrence.role.clone(), r.occurrence.ordinal)).collect::<Vec<_>>()); return Err(OperationContractFact::GeneratedRefinementOccurrenceIdentity.into()); }
        }
        if !std::ptr::eq(input.package(), package) {
            return Err(OperationContractFact::RefinementModelInputOwner.into());
        }
        let view = package
            .operation_contract_refinement_view(declaration)
            .map_err(|_| OperationContractFact::AdmittedRefinementView)?;
        let refinement = super::refinement_item::read_package_refinement(
            view,
            package,
            input,
            OpenArgumentRows::Admit,
            bounds,
            storage,
        )
        .map_err(|_| OperationContractFact::AdmittedPackageRefinement)?;
        if refinement
            .objects
            .iter()
            .any(|object| !object.hidden.is_empty())
            || refinement.steps.iter().any(|step| {
                matches!(
                    step.target,
                    fsl_replay_base::refinement::package::vocabulary::Target::Any
                )
            })
        {
            { eprintln!("TEMPDBG site {}", line!()); return Err(OperationContractFact::GeneratedRefinementOccurrenceIdentity.into()); }
        }
        let facts = simulation_facts(view, input, &refinement, position_limit, bounds, storage)?;
        let ordinal = usize::try_from(occurrence.origin().ordinal())
            .map_err(|_| OperationContractFact::GeneratedRefinementOrdinal)?;
        if ordinal > step_mappings(&refinement).count() {
            return Err(OperationContractFact::GeneratedRefinementOrdinalIsOutsideItsStepFamily.into());
        }
        if facts.extents.get(ordinal).is_none() {
            return Err(OperationContractFact::GeneratedRefinementExtent.into());
        }
        Ok(Self {
            family,
            ordinal: occurrence.origin().ordinal(),
            refinement,
            facts,
            input,
            abstract_initial,
        })
    }

    /// Borrow the original typed rows without making another family or owner.
    #[implements("FR-940-AC-54")]
    pub(crate) fn data(&self) -> ContractSimulationData<'_> {
        ContractSimulationData {
            refinement: &self.refinement,
            proof_eligible: true,
            world: self.input,
            operations: &self.facts.operations,
            abstract_initial: &self.abstract_initial,
        }
    }

    pub(super) fn owner(&self) -> &'r PackageModelInput<'p> {
        self.input
    }
    pub(super) fn family(&self) -> &NodeKey {
        &self.family
    }
    pub(super) fn ordinal(&self) -> u64 {
        self.ordinal
    }

    /// The acquired query's original domain extent, before route classification.
    pub(crate) fn extent(&self) -> &fsl_semantics::family::ClaimExtent {
        &self.facts.extents[self.ordinal as usize]
    }
}

/// The extent of each admitted generated refinement query in row order.
#[cfg(feature = "test-support")]
pub(crate) fn simulation_extents(
    view: fsl_package::RefinementView<'_>,
    input: &PackageModelInput<'_>,
    refinement: &PackageRefinement<'_>,
    position_limit: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<fsl_semantics::family::ClaimExtent>, PackageInputError> {
    simulation_facts(view, input, refinement, position_limit, bounds, storage)
        .map(|facts| facts.extents)
}
