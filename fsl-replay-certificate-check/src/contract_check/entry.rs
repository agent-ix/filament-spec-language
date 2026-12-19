// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked-package admission for operation-contract replay.

use filament_contract_model::CheckedOccurrenceRole;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
use fsl_foundation::exec::Exec;
use fsl_package_base::CheckedPackage;
use fsl_package_read::analysis_view::AnalysisView;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

use super::{
    contract_claim_refusal, contract_target_new, contract_target_read_document,
    contract_target_replay, select_contract, ContractClaim, ContractCounterexample,
    ContractCounterexampleDocument, ContractForm, ContractOperationIdentity, ContractRefusal,
    ContractReplayRequest, ContractSelection, ContractSimulationData, ContractSubject,
    ContractTargetData, ReadDocument, ReproducedContractViolation,
};
use crate::{refinement::read_package_refinement, RefinementRead, RefinementWorld, SubjectPackage};

fn fault(invariant: &'static str) -> ContractRefusal {
    ContractRefusal::Fault(InternalFault::new("contract-check", invariant))
}

pub(super) fn selection(error: ContractSelection) -> ContractRefusal {
    match error {
        ContractSelection::Fault(error) => ContractRefusal::Fault(error),
        ContractSelection::NoForm
        | ContractSelection::MissingNode
        | ContractSelection::Unbound(_) => fault("contract-claim-is-declared"),
    }
}

/// Reproduce a native counterexample against the checked package's own
/// contract and freshly admitted systems.
///
/// # Errors
/// Returns the original contract admission, unsupported or invariant refusal.
#[implements("FSpec-FR-485-AC-18")]
#[implements("FR-1051-AC-4")]
pub fn replay_contract_counterexample(
    request: &ContractReplayRequest<'_>,
    counterexample: &ContractCounterexample,
    exec: &Exec<'_>,
) -> Result<Option<ReproducedContractViolation>, ContractRefusal> {
    with_target(request, exec, |target| {
        contract_target_replay(target, counterexample)
    })
}

/// Read and reproduce a received contract document against its checked owner.
///
/// # Errors
/// Returns the original contract admission, unsupported or invariant refusal.
#[implements("FSpec-FR-485-AC-18")]
#[implements("FSpec-FR-485-AC-19")]
#[implements("FR-1051-AC-4")]
pub fn read_contract_counterexample_document(
    request: &ContractReplayRequest<'_>,
    document: &ContractCounterexampleDocument,
    exec: &Exec<'_>,
) -> Result<ReadDocument, ContractRefusal> {
    if document.bound {
        return Ok(ReadDocument::ReplayRefused);
    }
    with_target(request, exec, |target| {
        contract_target_read_document(target, document)
    })
}

#[implements("FR-940-AC-28")]
fn contract_system<'a>(
    request: &ContractReplayRequest<'a>,
) -> Result<ModelSystem<'a>, ContractRefusal> {
    ModelSystem::new(crate::certificate::subject::subject_simulation(
        &request.subject,
    ))
    .map_err(|_| ContractRefusal::Admission)
}

struct Simulation<'a> {
    refinement: &'a dyn RefinementRead,
    world: &'a dyn RefinementWorld,
    operations: Vec<Option<ContractOperationIdentity>>,
    initial: &'a [DocumentRef],
}

impl Simulation<'_> {
    #[implements("FR-940-AC-54")]
    fn data(&self) -> ContractSimulationData<'_> {
        ContractSimulationData {
            refinement: self.refinement,
            proof_eligible: true,
            world: self.world,
            operations: &self.operations,
            abstract_initial: self.initial,
        }
    }
}

#[implements("FR-1051-AC-4")]
fn with_target<R>(
    request: &ContractReplayRequest<'_>,
    exec: &Exec<'_>,
    read: impl FnOnce(&ContractTargetData<'_, '_>) -> Result<R, super::ContractCheckError>,
) -> Result<R, ContractRefusal> {
    match request.subject.package {
        SubjectPackage::Source { package, .. } => {
            let claim = select_contract(package, &request.claim, exec).map_err(selection)?;
            if let Some(reason) = contract_claim_refusal(&claim) {
                return Err(ContractRefusal::Unsupported(claim.form, reason));
            }
            if matches!(claim.target, ContractSubject::Simulation { .. }) {
                let (refinement, refinement_facts) = package
                    .checker_record()
                    .refinement_emitting(request.claim.node())
                    .ok_or_else(|| fault("simulation-claim-refinement-is-declared"))?;
                let operations = refinement
                    .steps()
                    .iter()
                    .enumerate()
                    .map(|(index, _)| {
                        let (declaring, name) =
                            refinement_facts.step(index)?.concrete_operation()?;
                        let anchor = package
                            .checker_record()
                            .operation_anchor_of(declaring.clone(), name)?;
                        Some(ContractOperationIdentity {
                            declaring,
                            name: name.to_owned(),
                            anchor,
                        })
                    })
                    .collect();
                let refinement =
                    fsl_semantics::source::SourceRefinement::new(refinement, refinement_facts);
                let simulation = Simulation {
                    refinement: &refinement,
                    world: package,
                    operations,
                    initial: &request.abstract_initial,
                };
                return with_simulation(request, claim, Some(package), &simulation, read);
            }
            let concrete = contract_system(request)?;
            let target = contract_target_new(claim, Some(package), &concrete, None)
                .map_err(ContractRefusal::Fault)?
                .map_err(|reason| {
                    ContractRefusal::Unsupported(
                        select_contract(package, &request.claim, exec)
                            .map(|claim| claim.form)
                            .unwrap_or(ContractForm::Clause),
                        reason,
                    )
                })?;
            read(&target).map_err(ContractRefusal::from)
        }
        SubjectPackage::Package(owner) => with_package(request, owner, exec, read),
    }
}

#[implements("FR-940-AC-54")]
#[implements("FR-1051-AC-4")]
#[implements("FR-940-AC-28")]
fn with_package<R>(
    request: &ContractReplayRequest<'_>,
    owner: &PackageModelInput<'_>,
    exec: &Exec<'_>,
    read: impl FnOnce(&ContractTargetData<'_, '_>) -> Result<R, super::ContractCheckError>,
) -> Result<R, ContractRefusal> {
    let package = owner.package();
    if request.claim.origin().role().as_str() == CheckedOccurrenceRole::Claim.as_wire() {
        let claim = super::select_package_contract(owner, &request.claim).map_err(selection)?;
        let form = claim.form();
        let concrete = contract_system(request)?;
        let target = contract_target_new(claim, None, &concrete, None)
            .map_err(ContractRefusal::Fault)?
            .map_err(|reason| ContractRefusal::Unsupported(form, reason))?;
        return read(&target).map_err(ContractRefusal::from);
    }
    if filament_contract_model::CheckedOccurrenceRole::from_wire(
        request.claim.origin().role().as_str(),
    ) != Some(CheckedOccurrenceRole::Generated)
    {
        return Err(fault("package-simulation-claim-is-generated"));
    }
    let declaration = package
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| package.node_key(&node.node_id).as_ref() == Some(request.claim.node()))
        .ok_or_else(|| fault("package-simulation-claim-is-declared"))?;
    let view = package
        .operation_contract_refinement_view(&declaration.node_id)
        .map_err(|_| fault("package-simulation-refinement-is-readable"))?;
    let refinement = read_package_refinement(view, package, owner, crate::OpenArgumentRows::Admit, exec)
        .map_err(|_| fault("package-simulation-refinement-is-readable"))?;
    let ordinal = usize::try_from(request.claim.origin().ordinal())
        .map_err(|_| fault("package-simulation-ordinal-is-in-range"))?;
    if ordinal > view.steps().len() {
        return Err(fault("package-simulation-ordinal-is-in-range"));
    }
    let model = owner.refinement_model();
    let operations = view
        .steps()
        .iter()
        .map(|row| {
            let node = row.source_node.as_ref()?;
            let (context, name) = package.operation_anchor(node)?;
            let key = package.object_declaration_key(context)?;
            let declaring = model.type_identity(&key)?;
            let anchor = package.node_key(node)?;
            Some(ContractOperationIdentity {
                declaring,
                name,
                anchor,
            })
        })
        .collect();
    let claim = ContractClaim {
        claim: request.claim.clone(),
        form: ContractForm::Simulation,
        target: ContractSubject::Simulation {
            row: ordinal.checked_sub(1),
        },
        bound: false,
    };
    let simulation = Simulation {
        refinement: &refinement,
        world: owner,
        operations,
        initial: &request.abstract_initial,
    };
    with_simulation(request, claim, None, &simulation, read)
}

#[implements("FR-940-AC-54")]
#[implements("FR-1051-AC-4")]
fn with_simulation<R>(
    request: &ContractReplayRequest<'_>,
    claim: ContractClaim,
    package: Option<&CheckedPackage>,
    simulation: &Simulation<'_>,
    read: impl FnOnce(&ContractTargetData<'_, '_>) -> Result<R, super::ContractCheckError>,
) -> Result<R, ContractRefusal> {
    let data = simulation.data();
    let systems = crate::refinement::open_systems(
        data.refinement,
        &crate::certificate::subject::subject_simulation(&request.subject),
        data.world,
        data.abstract_initial.to_vec(),
    )
    .map_err(|refusal| match refusal {
        crate::SubjectRefusal::Admission(_) => ContractRefusal::Admission,
        _ => fault("the-subjects-of-a-refinement-open"),
    })?;
    let target = ContractTargetData {
        claim,
        package,
        simulation: Some(&data),
        concrete: &systems.concrete,
        abstract_system: Some(&systems.abstract_system),
    };
    read(&target).map_err(ContractRefusal::from)
}

impl From<super::ContractCheckError> for ContractRefusal {
    fn from(error: super::ContractCheckError) -> Self {
        match error {
            super::ContractCheckError::Expansion(stop) => Self::Expansion(stop),
            super::ContractCheckError::Fault(fault) => Self::Fault(fault),
        }
    }
}
