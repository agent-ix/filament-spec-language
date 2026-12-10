// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked-package admission for operation-contract replay.

use filament_contract_model::CheckedOccurrenceRole;
use filament_exact::Value;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
use fsl_package::{AnalysisView, CheckedPackage};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

use super::{
    select_contract, ContractCheckUnsupported, ContractClaim, ContractCounterexample,
    ContractCounterexampleDocument, ContractForm, ContractOperationIdentity, ContractSelection,
    ContractSimulationInput, ContractSubject, ContractTarget, ReadDocument,
    ReproducedContractViolation,
};
use crate::{CheckedSubject, PackageRefinement, RefinementRead, RefinementWorld, SubjectPackage};

/// The checked package and native subject bindings for an operation-contract
/// claim. Replay derives its selected clause and model systems from these inputs.
pub struct ContractReplayRequest<'p> {
    /// The original checked package, subject bindings and resource ledger.
    pub subject: CheckedSubject<'p>,
    /// The exact contract claim occurrence.
    pub claim: OccurrenceKey,
    /// The abstract subject's admitted initial snapshots for a simulation item.
    pub abstract_initial: Vec<DocumentRef>,
}

/// Why an operation-contract item settles without a check.
#[derive(Debug)]
pub enum ContractRefusal {
    /// Preserve the original native construction stop before evidence exists.
    Expansion(fsl_eval::simulation::ExpansionStop),
    /// The form or an element it reads lies outside the supported reading.
    Unsupported(ContractForm, ContractCheckUnsupported),
    /// The item reads populations another model's state record cannot carry.
    CrossModelState(ContractForm, Vec<String>),
    /// The subject's model system does not admit.
    Admission,
    /// A broken invariant.
    Fault(InternalFault),
}

fn fault(invariant: &'static str) -> ContractRefusal {
    ContractRefusal::Fault(InternalFault::new("contract-check", invariant))
}

fn selection(error: ContractSelection) -> ContractRefusal {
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
) -> Result<Option<ReproducedContractViolation>, ContractRefusal> {
    with_target(request, |target| target.replay(counterexample))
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
) -> Result<ReadDocument, ContractRefusal> {
    with_target(request, |target| target.read_document(document))
}

struct Simulation<'a> {
    refinement: &'a dyn RefinementRead,
    world: &'a dyn RefinementWorld,
    operations: Vec<Option<ContractOperationIdentity>>,
    initial: &'a [DocumentRef],
}

impl ContractSimulationInput for Simulation<'_> {
    fn refinement(&self) -> &dyn RefinementRead {
        self.refinement
    }
    fn proof_eligible(&self) -> bool {
        true
    }
    fn operation(&self, row: usize) -> Option<ContractOperationIdentity> {
        self.operations.get(row).cloned().flatten()
    }
    fn world(&self) -> &dyn RefinementWorld {
        self.world
    }
    fn abstract_initial(&self) -> &[DocumentRef] {
        self.initial
    }
    fn typed_value_json(&self, value: &Value) -> Option<serde_json::Value> {
        let input = self.world.refinement_input();
        fsl_eval::simulation::model::typed_value_json(
            value,
            input.types,
            input.variant_types,
            input.enums,
        )
    }
}

#[implements("FR-1051-AC-4")]
fn with_target<R>(
    request: &ContractReplayRequest<'_>,
    read: impl FnOnce(&ContractTarget<'_, '_>) -> Result<R, super::ContractCheckError>,
) -> Result<R, ContractRefusal> {
    match request.subject.package {
        SubjectPackage::Source { package, .. } => {
            let claim = select_contract(package, &request.claim).map_err(selection)?;
            if let Some(reason) = claim.refusal() {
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
            let concrete = ModelSystem::new(request.subject.simulation())
                .map_err(|_| ContractRefusal::Admission)?;
            let target = ContractTarget::new(claim, package, &concrete, None)
                .map_err(ContractRefusal::Fault)?
                .map_err(|reason| {
                    ContractRefusal::Unsupported(
                        select_contract(package, &request.claim)
                            .map(|claim| claim.form)
                            .unwrap_or(ContractForm::Clause),
                        reason,
                    )
                })?;
            read(&target).map_err(ContractRefusal::from)
        }
        SubjectPackage::Package(owner) => with_package(request, owner, read),
    }
}

#[implements("FR-940-AC-54")]
#[implements("FR-1051-AC-4")]
fn with_package<R>(
    request: &ContractReplayRequest<'_>,
    owner: &PackageModelInput<'_>,
    read: impl FnOnce(&ContractTarget<'_, '_>) -> Result<R, super::ContractCheckError>,
) -> Result<R, ContractRefusal> {
    let package = owner.package();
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
    let refinement = PackageRefinement::read(view, package, owner, crate::OpenArgumentRows::Admit)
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
    read: impl FnOnce(&ContractTarget<'_, '_>) -> Result<R, super::ContractCheckError>,
) -> Result<R, ContractRefusal> {
    let systems = crate::refinement::open_systems(
        simulation.refinement,
        &request.subject.simulation(),
        simulation.world,
        request.abstract_initial.clone(),
    )
    .map_err(|refusal| match refusal {
        crate::SubjectRefusal::Admission(_) => ContractRefusal::Admission,
        _ => fault("the-subjects-of-a-refinement-open"),
    })?;
    let target = ContractTarget {
        claim,
        package,
        simulation: Some(simulation),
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
impl From<fsl_eval::simulation::ExpansionStop> for ContractRefusal {
    fn from(stop: fsl_eval::simulation::ExpansionStop) -> Self {
        Self::Expansion(stop)
    }
}
