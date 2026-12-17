// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native contract results retain the actual checked query that executed.

use filament_exact::Cancel;
use filament_semantic_value::catalog::InternalFault;
use fsl_package::AnalysisView;
use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
use fsl_replay_base::contract_check::vocabulary::{ContractClaim, ContractReplayRequest};
use fsl_replay_base::proof_result::certificate_locus::QueryPart;
use fsl_replay_certificate_check::contract_check::ReproducedContractViolation;
use ix_trace_rs::implements;

use super::package_input::PackageSimulationInput;
use super::{ContractOutcome, ContractRefusal};

/// One execution of an original checked operation-contract request. Result
/// data alone cannot construct or relabel this record.
///
/// ```compile_fail,E0599
/// use fsl_replay_engine::contract_execution::{ContractOutcome, ContractReport};
/// use fsl_replay_certificate_check::contract_check::ReproducedContractViolation;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-146-AC-3")]
/// fn raw<'r, 'p>() -> ContractReport<'r, 'p> {
///     ContractReport::Found(ContractOutcome::<ReproducedContractViolation>::Proved { cases: 0 })
/// }
/// ```
///
/// The real execution retains its original checked request.
///
/// ```
/// use fsl_replay_engine::contract_execution::{check_contract_record, ContractReport};
/// use fsl_replay_base::contract_check::vocabulary::ContractReplayRequest;
/// use filament_exact::Cancel;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-146-AC-3")]
/// fn native<'r, 'p>(request: &'r ContractReplayRequest<'p>, cancel: &Cancel,
///     output: &mut fsl_foundation::budget::OutputAdmission)
///     -> Result<ContractReport<'r, 'p>, fsl_replay_engine::contract_execution::ContractRefusal>
/// {
///     check_contract_record(request, None, std::num::NonZeroU64::new(10).unwrap(), cancel, output)
/// }
/// ```
pub struct ContractReport<'r, 'p> {
    outcome: Result<ContractOutcome<ReproducedContractViolation>, ContractRefusal>,
    request: &'r ContractReplayRequest<'p>,
    selected: ContractClaim,
    query: Option<QueryPart>,
}

impl<'r, 'p> ContractReport<'r, 'p> {
    /// Read the native outcome without replacing it.
    #[implements("FR-289-AC-3")]
    pub fn outcome(
        &self,
    ) -> &Result<ContractOutcome<ReproducedContractViolation>, ContractRefusal> {
        &self.outcome
    }

    /// The immutable checked request that actually produced this completion.
    #[implements("FR-289-AC-3")]
    pub fn request(&self) -> &'r ContractReplayRequest<'p> {
        self.request
    }

    /// Consume observations together with their actual original request.
    #[implements("FR-289-AC-3", "FR-146-AC-8")]
    pub fn into_parts(
        self,
    ) -> (
        Result<ContractOutcome<ReproducedContractViolation>, ContractRefusal>,
        &'r ContractReplayRequest<'p>,
        ContractClaim,
        Option<QueryPart>,
    ) {
        (self.outcome, self.request, self.selected, self.query)
    }
}

/// Execute the native kernel against the independently selected checked
/// request. No caller replay result, builder or semantic callback is accepted.
#[implements("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8")]
pub fn check_contract_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    simulation: Option<&PackageSimulationInput<'_, 'p>>,
    max_cases: std::num::NonZeroU64,
    cancel: &Cancel,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    native_record(request, simulation, None, max_cases, cancel, output)
}

/// Read one supplied contract counterexample through the same native selected
/// query and original subject. The caller supplies data, never replay behavior.
#[implements("FR-289-AC-3", "FR-968-AC-3", "FSpec-FR-483-AC-3")]
pub fn read_contract_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    simulation: Option<&PackageSimulationInput<'_, 'p>>,
    received: &fsl_replay_base::contract_check::vocabulary::ContractCounterexampleDocument,
    max_cases: std::num::NonZeroU64,
    cancel: &Cancel,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    native_record(
        request,
        simulation,
        Some(received),
        max_cases,
        cancel,
        output,
    )
}

#[implements("FR-289-AC-3", "FR-146-AC-8")]
fn native_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    simulation: Option<&PackageSimulationInput<'_, 'p>>,
    received: Option<&fsl_replay_base::contract_check::vocabulary::ContractCounterexampleDocument>,
    max_cases: std::num::NonZeroU64,
    cancel: &Cancel,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    let run = |native: super::ContractRequest<'_>| {
        let query = query_part(&native.claim)?;
        let outcome = if let Some(received) = received {
            super::read_received_inner(&native, received, Some(request), |replay, candidate, wire| {
                use fsl_replay_certificate_check::contract_check::ReadDocument;
                fsl_replay_certificate_check::contract_check::read_contract_counterexample_document(replay, candidate)
                    .map(|read| match read {
                        ReadDocument::Reproduced(found) => {
                            let document = wire(found.counterexample());
                            super::ReceivedContract::Reproduced(found, Box::new(document))
                        },
                        ReadDocument::NotReproduced(_) => super::ReceivedContract::NotReproduced,
                        ReadDocument::ReplayRefused => super::ReceivedContract::ReplayRefused,
                    })
            }).map(|read| match read {
                super::ReceivedContract::Reproduced(found, wire) => ContractOutcome::Refuted(found, wire),
                super::ReceivedContract::NotReproduced => ContractOutcome::ReplayParity,
                super::ReceivedContract::ReplayRefused => ContractOutcome::ReplayRefused,
            })
        } else {
            super::evaluate_contract(&native, cancel, Some(request), |replay, candidate, wire| {
                fsl_replay_certificate_check::contract_check::replay_contract_counterexample(
                    replay, candidate,
                )
                .map(|found| {
                    found.map(|found| {
                        let document = wire(found.counterexample());
                        (found, document)
                    })
                })
            })
        };
        let selected = native.claim;
        Ok(ContractReport {
            outcome,
            request,
            selected,
            query,
        })
    };
    match request.subject.package {
        SubjectPackage::Source { package, .. } => {
            if simulation.is_some() {
                return Err(ContractRefusal::Admission);
            }
            let selected =
                super::select_contract(package, &request.claim).map_err(selection_refusal)?;
            if let Some(
                reason
                    @ fsl_replay_base::proof_result::claim_forms::ContractCheckUnsupported::NoContractLevelReading,
            ) = super::refusal(&selected)
            {
                return issued_refusal(request, selected, reason);
            }
            use filament_checked::model::capability::Capability;
            if package
                .checker_record()
                .requirements()
                .get_kind(&request.claim, Capability::OperationContract)
                .is_none()
            {
                return Err(ContractRefusal::Admission);
            }
            let simulation_selected = matches!(
                selected.target,
                fsl_replay_base::contract_check::vocabulary::ContractSubject::Simulation { .. }
            );
            if simulation_selected {
                admit_documents(&request.abstract_initial, output)
                    .map_err(ContractRefusal::OutputAdmission)?;
            }
            let abstract_subject = simulation_selected.then(|| super::AbstractSubject {
                package,
                initial: request.abstract_initial.clone(),
            });
            run(super::ContractRequest {
                package: Some(package),
                input: Some(super::ContractInput::SourcePackage(package)),
                claim: selected,
                subject: prepared_subject(request, output)?,
                abstract_subject,
                max_cases: Some(max_cases),
            })
        }
        SubjectPackage::Package(owner) => {
            package_record(request, owner, simulation, max_cases, output, run)
        }
    }
}

fn selection_refusal(selection: super::ContractSelection) -> ContractRefusal {
    match selection {
        super::ContractSelection::Fault(fault) => ContractRefusal::Fault(fault),
        super::ContractSelection::NoForm
        | super::ContractSelection::MissingNode
        | super::ContractSelection::Unbound(_) => ContractRefusal::Admission,
    }
}

#[implements("FR-146-AC-8", "FR-940-AC-54")]
fn package_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    owner: &fsl_eval::simulation::model::PackageModelInput<'p>,
    simulation: Option<&PackageSimulationInput<'_, 'p>>,
    max_cases: std::num::NonZeroU64,
    output: &mut fsl_foundation::budget::OutputAdmission,
    run: impl FnOnce(super::ContractRequest<'_>) -> Result<ContractReport<'r, 'p>, ContractRefusal>,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    use filament_contract_model::CheckedOccurrenceRole;
    use fsl_replay_base::contract_check::vocabulary::ContractSubject;
    use fsl_replay_base::proof_result::claim_forms::ContractForm;
    if request.claim.origin().role().as_str() != CheckedOccurrenceRole::Generated.as_wire() {
        if simulation.is_some() {
            return Err(ContractRefusal::Admission);
        }
        let selected =
            super::select_package_contract(owner, &request.claim).map_err(selection_refusal)?;
        if let Some(reason) = super::refusal(&selected) {
            return issued_refusal(request, selected, reason);
        }
        return run(super::ContractRequest {
            package: None,
            input: None,
            claim: selected,
            subject: prepared_subject(request, output)?,
            abstract_subject: None,
            max_cases: Some(max_cases),
        });
    }
    let simulation = simulation.ok_or(ContractRefusal::Admission)?;
    if !std::ptr::eq(owner, simulation.owner())
        || simulation.family() != request.claim.node()
        || simulation.ordinal() != request.claim.origin().ordinal()
    {
        return Err(ContractRefusal::Admission);
    }
    let ordinal = usize::try_from(request.claim.origin().ordinal())
        .map_err(|_| ContractRefusal::Admission)?;
    let data = simulation.data();
    if ordinal > data.operations.len() || data.abstract_initial != request.abstract_initial {
        return Err(ContractRefusal::Admission);
    }
    let selected = ContractClaim {
        claim: request.claim.clone(),
        form: ContractForm::Simulation,
        target: ContractSubject::Simulation {
            row: ordinal.checked_sub(1),
        },
        bound: false,
    };
    run(super::ContractRequest {
        package: None,
        input: Some(super::ContractInput::Simulation(&data)),
        claim: selected,
        subject: prepared_subject(request, output)?,
        abstract_subject: None,
        max_cases: Some(max_cases),
    })
}

#[implements("FR-146-AC-8")]
fn query_part(selected: &ContractClaim) -> Result<Option<QueryPart>, ContractRefusal> {
    Ok(match &selected.target {
        fsl_replay_base::contract_check::vocabulary::ContractSubject::Simulation { row } => {
            Some(match row {
                None => QueryPart::Base,
                Some(row) => QueryPart::Step {
                    row: Some(u64::try_from(*row).map_err(|_| ContractRefusal::Admission)?),
                },
            })
        }
        _ => None,
    })
}

#[implements("FR-289-AC-3", "FSpec-FR-485-AC-6")]
fn issued_refusal<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    selected: ContractClaim,
    reason: fsl_replay_base::proof_result::claim_forms::ContractCheckUnsupported,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    let query = query_part(&selected)?;
    let outcome = Err(ContractRefusal::Unsupported(selected.form(), reason));
    Ok(ContractReport {
        outcome,
        request,
        selected,
        query,
    })
}

#[implements("FSpec-FR-331-AC-87")]
fn admit_documents(
    documents: &[fsl_semantics::model::observation::DocumentRef],
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(), fsl_foundation::budget::OutputAdmissionFailure> {
    let mut bytes = 0usize;
    for document in documents {
        output.admit_work(1)?;
        bytes = bytes
            .saturating_add(std::mem::size_of_val(document))
            .saturating_add(document.authority.len())
            .saturating_add(document.identity.len());
    }
    output.admit_output_materialization(bytes)
}

// Only the newly prepared held-binding copies are funded here. The existing
// source/package input constructors and native model accounting stay unchanged.
#[implements("FSpec-FR-331-AC-87")]
fn prepared_subject<'p>(
    request: &ContractReplayRequest<'p>,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<fsl_eval::simulation::model::ModelSimulationRequest<'p>, ContractRefusal> {
    admit_documents(&request.subject.binding.initial, output)
        .map_err(ContractRefusal::OutputAdmission)?;
    let mut bytes = 0usize;
    for universe in &request.subject.binding.universes {
        output
            .admit_work(1)
            .map_err(ContractRefusal::OutputAdmission)?;
        bytes = bytes
            .saturating_add(std::mem::size_of_val(universe))
            .saturating_add(universe.population.package.len())
            .saturating_add(universe.population.node.len());
        for key in &universe.keys {
            output
                .admit_work(1)
                .map_err(ContractRefusal::OutputAdmission)?;
            bytes = bytes
                .saturating_add(std::mem::size_of_val(key))
                .saturating_add(key.len());
        }
    }
    output
        .admit_output_materialization(bytes)
        .map_err(ContractRefusal::OutputAdmission)?;
    Ok(fsl_replay_certificate_check::certificate::subject::subject_simulation(&request.subject))
}
