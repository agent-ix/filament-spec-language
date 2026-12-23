// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked-package admission for operation-contract replay.

use filament_contract_model::CheckedOccurrenceRole;
use filament_exact::Stop;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
use fsl_eval::simulation::ExpansionFailure;
use fsl_package_base::CheckedPackage;
use fsl_package_read::analysis_view::AnalysisView;
use fsl_semantics::model::observation::{AdmissionFailure, DocumentRef};
use ix_trace_rs::implements;

use super::{
    contract_claim_refusal, contract_target_new, contract_target_read_document,
    contract_target_replay, select_contract, ContractClaim, ContractCounterexample,
    ContractCounterexampleDocument, ContractForm, ContractOperationIdentity, ContractRefusal,
    ContractReplayRequest, ContractSelection, ContractSimulationData, ContractSubject,
    ContractTargetData, ReadDocument, ReproducedContractViolation, Selected,
};
use crate::{refinement::read_package_refinement, RefinementRead, RefinementWorld, SubjectPackage};

fn fault(invariant: &'static str) -> ContractRefusal {
    ContractRefusal::Fault(InternalFault::new("contract-check", invariant))
}

/// A kernel stop of the route, carried whole.
fn stopped(stop: Stop) -> ContractRefusal {
    ContractRefusal::Expansion(ExpansionFailure::from_stop(stop))
}

pub(super) fn selection(error: ContractSelection) -> ContractRefusal {
    match error {
        ContractSelection::Fault(error) => ContractRefusal::Fault(error),
        ContractSelection::NoForm
        | ContractSelection::MissingNode
        | ContractSelection::Unbound(_) => fault("contract-claim-is-declared"),
    }
}

/// A selection that selected nothing: its refusal, or its carried stop.
pub(super) fn selected(error: Selected) -> ContractRefusal {
    match error {
        Selected::Refused(selection) => self::selection(selection),
        Selected::Stopped(stop) => ContractRefusal::Expansion(ExpansionFailure::Stopped(stop)),
        Selected::Failure(failure) => ContractRefusal::Expansion(failure),
    }
}

/// Reproduce a native counterexample against the checked package's own
/// contract and freshly admitted systems, under the caller's route `ctx`.
///
/// # Errors
/// Returns the original contract admission, unsupported or invariant refusal;
/// a stop of the route is carried as [`ContractRefusal::Expansion`].
#[implements("FSpec-FR-485-AC-18")]
#[implements("FR-1051-AC-4")]
pub fn replay_contract_counterexample(
    request: &ContractReplayRequest<'_>,
    counterexample: &ContractCounterexample,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ReproducedContractViolation>, ContractRefusal> {
    with_target(request, ctx, |target, ctx| {
        contract_target_replay(target, counterexample, ctx)
    })
}

/// Read and reproduce a received contract document against its checked
/// owner, under the caller's route `ctx`.
///
/// # Errors
/// Returns the original contract admission, unsupported or invariant refusal;
/// a stop of the route is carried as [`ContractRefusal::Expansion`].
#[implements("FSpec-FR-485-AC-18")]
#[implements("FSpec-FR-485-AC-19")]
#[implements("FR-1051-AC-4")]
pub fn read_contract_counterexample_document(
    request: &ContractReplayRequest<'_>,
    document: &ContractCounterexampleDocument,
    ctx: &mut EvalContext<'_>,
) -> Result<ReadDocument, ContractRefusal> {
    if document.bound {
        return Ok(ReadDocument::ReplayRefused);
    }
    with_target(request, ctx, |target, ctx| {
        contract_target_read_document(target, document, ctx)
    })
}

#[implements("FR-940-AC-28")]
fn contract_system<'a>(
    request: &ContractReplayRequest<'a>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelSystem<'a>, ContractRefusal> {
    ModelSystem::new(
        crate::certificate::subject::subject_simulation(&request.subject),
        ctx,
    )
    .map_err(|failure| match failure {
        AdmissionFailure::Stopped(stop) => {
            ContractRefusal::Expansion(ExpansionFailure::from_stop(stop))
        }
        AdmissionFailure::Recorded(record) => {
            ContractRefusal::Expansion(ExpansionFailure::Stopped(record))
        }
        AdmissionFailure::Refused(_)
        | AdmissionFailure::Incomplete(_)
        | AdmissionFailure::Fault(_) => ContractRefusal::Admission,
    })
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
    ctx: &mut EvalContext<'_>,
    read: impl FnOnce(
        &ContractTargetData<'_, '_>,
        &mut EvalContext<'_>,
    ) -> Result<R, super::ContractCheckError>,
) -> Result<R, ContractRefusal> {
    match request.subject.package {
        SubjectPackage::Source { package, .. } => {
            let claim = select_contract(package, &request.claim, ctx.route())
                .map_err(ContractRefusal::Expansion)?
                .map_err(selection)?;
            if let Some(reason) = contract_claim_refusal(&claim) {
                return Err(ContractRefusal::Unsupported(claim.form, reason));
            }
            if matches!(claim.target, ContractSubject::Simulation { .. }) {
                let (refinement, refinement_facts) = package
                    .checker_record()
                    .refinement_emitting(request.claim.node())
                    .ok_or_else(|| fault("simulation-claim-refinement-is-declared"))?;
                let mut operations = Vec::new();
                crate::certificate::exact_ops::growth(
                    &mut operations,
                    refinement.steps().len(),
                    &*ctx,
                )
                .map_err(stopped)?;
                operations.extend(refinement.steps().iter().enumerate().map(|(index, _)| {
                    let (declaring, name) = refinement_facts.step(index)?.concrete_operation()?;
                    let anchor = package
                        .checker_record()
                        .operation_anchor_of(declaring.clone(), name)?;
                    Some(ContractOperationIdentity {
                        declaring,
                        name: name.to_owned(),
                        anchor,
                    })
                }));
                let refinement =
                    fsl_semantics::source::SourceRefinement::new(refinement, refinement_facts);
                let simulation = Simulation {
                    refinement: &refinement,
                    world: package,
                    operations,
                    initial: &request.abstract_initial,
                };
                return with_simulation(request, claim, Some(package), &simulation, ctx, read);
            }
            let form = claim.form;
            let concrete = contract_system(request, ctx)?;
            let target = contract_target_new(claim, Some(package), &concrete, None, ctx)
                .map_err(ContractRefusal::from)?
                .map_err(|reason| ContractRefusal::Unsupported(form, reason))?;
            read(&target, ctx).map_err(ContractRefusal::from)
        }
        SubjectPackage::Package(owner) => with_package(request, owner, ctx, read),
    }
}

/// The operation identity of the package simulation row whose source node
/// is `node`, `None` when the row names no operation.
fn package_operation(
    owner: &PackageModelInput<'_>,
    node: Option<&filament_contract_model::CheckedNodeId>,
    ctx: &EvalContext<'_>,
) -> Result<Option<ContractOperationIdentity>, ContractRefusal> {
    let Some(node) = node else {
        return Ok(None);
    };
    let package = owner.package();
    let Some((context, name)) = package
        .operation_anchor(node, ctx.bounds(), ctx.builder())
        .map_err(stopped)?
    else {
        return Ok(None);
    };
    let Some(declaring) = package
        .object_declaration_key(context)
        .and_then(|key| owner.refinement_model().type_identity(&key))
    else {
        return Ok(None);
    };
    let Some(anchor) = package
        .node_key(node, ctx.bounds(), ctx.builder())
        .map_err(stopped)?
    else {
        return Ok(None);
    };
    Ok(Some(ContractOperationIdentity {
        declaring,
        name,
        anchor,
    }))
}

#[implements("FR-940-AC-54")]
#[implements("FR-1051-AC-4")]
#[implements("FR-940-AC-28")]
fn with_package<R>(
    request: &ContractReplayRequest<'_>,
    owner: &PackageModelInput<'_>,
    ctx: &mut EvalContext<'_>,
    read: impl FnOnce(
        &ContractTargetData<'_, '_>,
        &mut EvalContext<'_>,
    ) -> Result<R, super::ContractCheckError>,
) -> Result<R, ContractRefusal> {
    let package = owner.package();
    if request.claim.origin().role().as_str() == CheckedOccurrenceRole::Claim.as_wire() {
        let claim =
            super::select_package_contract(owner, &request.claim, ctx.route()).map_err(selected)?;
        let form = claim.form();
        let concrete = contract_system(request, ctx)?;
        let target = contract_target_new(claim, None, &concrete, None, ctx)
            .map_err(ContractRefusal::from)?
            .map_err(|reason| ContractRefusal::Unsupported(form, reason))?;
        return read(&target, ctx).map_err(ContractRefusal::from);
    }
    if filament_contract_model::CheckedOccurrenceRole::from_wire(
        request.claim.origin().role().as_str(),
    ) != Some(CheckedOccurrenceRole::Generated)
    {
        return Err(fault("package-simulation-claim-is-generated"));
    }
    let mut declaration = None;
    for node in &package.package().resolved_graph().nodes {
        let key = package
            .node_key(&node.node_id, ctx.bounds(), ctx.builder())
            .map_err(stopped)?;
        if key.as_ref() == Some(request.claim.node()) {
            declaration = Some(node);
            break;
        }
    }
    let declaration = declaration.ok_or_else(|| fault("package-simulation-claim-is-declared"))?;
    let view = package
        .operation_contract_refinement_view(&declaration.node_id)
        .map_err(|_| fault("package-simulation-refinement-is-readable"))?;
    let refinement = read_package_refinement(
        view,
        package,
        owner,
        crate::OpenArgumentRows::Admit,
        ctx.route(),
    )
    .map_err(|refusal| match refusal {
        crate::refinement::PackageRefinementRefusal::Preparation(failure) => match *failure {
            fsl_package_read::input_preparation::InputPreparationFailure::Stop(stop) => {
                stopped(stop)
            }
            _ => fault("package-simulation-refinement-is-readable"),
        },
        _ => fault("package-simulation-refinement-is-readable"),
    })?;
    let ordinal = usize::try_from(request.claim.origin().ordinal())
        .map_err(|_| fault("package-simulation-ordinal-is-in-range"))?;
    if ordinal > view.steps().len() {
        return Err(fault("package-simulation-ordinal-is-in-range"));
    }
    let mut operations = Vec::new();
    crate::certificate::exact_ops::growth(&mut operations, view.steps().len(), &*ctx)
        .map_err(stopped)?;
    for row in view.steps() {
        operations.push(package_operation(owner, row.source_node.as_ref(), ctx)?);
    }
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
    with_simulation(request, claim, None, &simulation, ctx, read)
}

#[implements("FR-940-AC-54")]
#[implements("FR-1051-AC-4")]
fn with_simulation<R>(
    request: &ContractReplayRequest<'_>,
    claim: ContractClaim,
    package: Option<&CheckedPackage>,
    simulation: &Simulation<'_>,
    ctx: &mut EvalContext<'_>,
    read: impl FnOnce(
        &ContractTargetData<'_, '_>,
        &mut EvalContext<'_>,
    ) -> Result<R, super::ContractCheckError>,
) -> Result<R, ContractRefusal> {
    let data = simulation.data();
    let systems = crate::refinement::open_systems(
        data.refinement,
        &crate::certificate::subject::subject_simulation(&request.subject),
        data.world,
        data.abstract_initial.to_vec(),
        ctx,
    )
    .map_err(|refusal| match refusal {
        crate::SubjectRefusal::Admission(failure) => match *failure {
            AdmissionFailure::Stopped(stop) => {
                ContractRefusal::Expansion(ExpansionFailure::from_stop(stop))
            }
            AdmissionFailure::Recorded(record) => {
                ContractRefusal::Expansion(ExpansionFailure::Stopped(record))
            }
            AdmissionFailure::Refused(_)
            | AdmissionFailure::Incomplete(_)
            | AdmissionFailure::Fault(_) => ContractRefusal::Admission,
        },
        crate::SubjectRefusal::Stopped(stop) => ContractRefusal::Expansion(stop),
        _ => fault("the-subjects-of-a-refinement-open"),
    })?;
    let target = ContractTargetData {
        claim,
        package,
        simulation: Some(&data),
        concrete: &systems.concrete,
        abstract_system: Some(&systems.abstract_system),
    };
    read(&target, ctx).map_err(ContractRefusal::from)
}

impl From<super::ContractCheckError> for ContractRefusal {
    fn from(error: super::ContractCheckError) -> Self {
        match error {
            super::ContractCheckError::Expansion(stop) => Self::Expansion(stop),
            super::ContractCheckError::Fault(fault) => Self::Fault(fault),
        }
    }
}
