// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native contract results retain the actual checked query that executed.

use filament_exact::Cancel;
use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
use fsl_replay_base::contract_check::vocabulary::{ContractClaim, ContractReplayRequest};
use fsl_replay_base::outcome::counterexample::CounterexampleWireError;
use fsl_replay_base::proof_result::certificate_locus::QueryPart;
use fsl_replay_certificate_check::contract_check::ReproducedContractViolation;
use ix_trace_rs::implements;

use super::bound_output::{Admission as BoundAdmission, Stop as BoundStop};
use super::{ContractOutcome, ContractRefusal};
use fsl_replay_base::contract_check::vocabulary::ContractSimulationData;

/// Whether a linked provider document for `claim` must be read by the
/// implementation-contract reader. Invariant preservation is a bound
/// operation execution even though the invariant claim itself is unbound;
/// invariant initial-state documents also go through that reader so it can
/// return its named refusal.
pub fn routes_to_implementation_contract(
    claim: &ContractClaim,
    document: &fsl_replay_base::contract_check::vocabulary::ContractCounterexampleDocument,
) -> bool {
    matches!(
        claim.subject(),
        fsl_replay_base::contract_check::vocabulary::ContractSubject::Invariant { .. }
    ) && matches!(
        document.obligation,
        fsl_replay_base::contract_check::vocabulary::ContractObligation::Preservation
            | fsl_replay_base::contract_check::vocabulary::ContractObligation::InitialState
    )
}

/// One execution of an original checked operation-contract request. Result
/// data alone cannot construct or relabel this record.
///
/// ```compile_fail,E0624
/// use fsl_engine_arms::contract_check::{ContractOutcome, ContractRefusal, ContractReport};
/// use fsl_replay_base::contract_check::vocabulary::{ContractClaim, ContractReplayRequest};
/// use fsl_replay_base::proof_result::certificate_locus::QueryPart;
/// use fsl_replay_certificate_check::contract_check::ReproducedContractViolation;
/// fn fabricate<'r, 'p>(
///     outcome: Result<ContractOutcome<ReproducedContractViolation>, ContractRefusal>,
///     request: &'r ContractReplayRequest<'p>,
///     selected: ContractClaim,
///     query: Option<QueryPart>,
/// ) {
///     let _ = ContractReport::new(outcome, request, selected, query);
/// }
/// ```
///
/// An authentic completion cannot be rebound to a different request by a
/// downstream caller; the report issuer retains that authority.
///
/// ```compile_fail,E0624
/// use fsl_engine_arms::contract_check::{ContractReport, ContractRefusal};
/// use fsl_replay_base::contract_check::vocabulary::ContractReplayRequest;
/// use fsl_replay_base::proof_result::certificate_locus::QueryPart;
/// fn rebind<'r, 'p>(
///     original: ContractReport<'r, 'p>,
///     foreign: &'r ContractReplayRequest<'p>,
/// ) {
///     let (outcome, _, selected, query) = original.into_parts();
///     let _ = ContractReport::new(outcome, foreign, selected, query);
/// }
/// ```
///
/// The real execution retains its original checked request.
///
/// ```
/// use fsl_engine_arms::contract_check::{check_contract_record, ContractReport};
/// use fsl_replay_base::contract_check::vocabulary::ContractReplayRequest;
/// use filament_exact::Cancel;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-146-AC-3")]
/// fn native<'r, 'p>(request: &'r ContractReplayRequest<'p>, cancel: &Cancel,
///     output: &mut fsl_foundation::budget::OutputAdmission)
///     -> Result<ContractReport<'r, 'p>, fsl_engine_arms::contract_check::ContractRefusal>
/// {
///     check_contract_record(request, None, std::num::NonZeroU64::new(10).unwrap(), cancel, output)
/// }
/// ```
/// The concrete report returned by the operation-contract producer.
pub struct ContractReport<'r, 'p> {
    inner: fsl_replay_base::contract_check::vocabulary::ContractReportData<
        'r,
        'p,
        ReproducedContractViolation,
    >,
}

impl<'r, 'p> ContractReport<'r, 'p> {
    fn new(
        outcome: Result<ContractOutcome<ReproducedContractViolation>, ContractRefusal>,
        request: &'r ContractReplayRequest<'p>,
        selected: ContractClaim,
        query: Option<QueryPart>,
    ) -> Self {
        Self {
            inner: fsl_replay_base::contract_check::vocabulary::ContractReportData::new(
                outcome, request, selected, query,
            ),
        }
    }

    /// Read the native outcome without replacing it.
    #[ix_trace_rs::implements("FR-289-AC-3")]
    pub fn outcome(
        &self,
    ) -> &Result<ContractOutcome<ReproducedContractViolation>, ContractRefusal> {
        self.inner.outcome()
    }

    /// The immutable checked request that actually produced this completion.
    #[ix_trace_rs::implements("FR-289-AC-3")]
    pub fn request(&self) -> &'r ContractReplayRequest<'p> {
        self.inner.request()
    }

    /// Consume observations together with their actual original request.
    #[ix_trace_rs::implements("FR-289-AC-3", "FR-146-AC-8")]
    pub fn into_parts(
        self,
    ) -> (
        Result<ContractOutcome<ReproducedContractViolation>, ContractRefusal>,
        &'r ContractReplayRequest<'p>,
        ContractClaim,
        Option<QueryPart>,
    ) {
        self.inner.into_parts()
    }
}

/// Execute the native kernel against the independently selected checked
/// request. No caller replay result, builder or semantic callback is accepted.
#[implements("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8")]
pub fn check_contract_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    simulation: Option<ContractSimulationData<'_>>,
    max_cases: std::num::NonZeroU64,
    cancel: &Cancel,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    native_record(request, simulation, None, max_cases, cancel, output)
}

/// Read one supplied contract counterexample through the same native selected
/// query and original subject. The caller supplies data, never replay behavior.
#[implements(
    "FR-289-AC-3",
    "FR-968-AC-3",
    "FSpec-FR-483-AC-3",
    "FSpec-FR-485-AC-13"
)]
pub fn read_contract_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    simulation: Option<ContractSimulationData<'_>>,
    received: &fsl_replay_base::contract_check::vocabulary::ContractCounterexampleDocument,
    max_cases: std::num::NonZeroU64,
    cancel: &Cancel,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    use fsl_replay_base::contract_check::vocabulary::ContractSubject;

    if simulation.is_none() && request.claim.origin().role().as_str() == "claim" {
        let selected = match request.subject.package {
            SubjectPackage::Source { package, .. } => {
                fsl_engine_kernel::contract_selection::select_contract(package, &request.claim)
            }
            SubjectPackage::Package(owner) => super::select_package_contract(owner, &request.claim),
        }
        .map_err(selection_refusal)?;
        if (selected.bound()
            && matches!(
                selected.subject(),
                ContractSubject::Precondition { .. } | ContractSubject::Postcondition { .. }
            ))
            || routes_to_implementation_contract(&selected, received)
        {
            return read_bound_record(request, selected, received, cancel, output);
        }
    }
    native_record(
        request,
        simulation,
        Some(received),
        max_cases,
        cancel,
        output,
    )
}

fn read_bound_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    selected: ContractClaim,
    received: &fsl_replay_base::contract_check::vocabulary::ContractCounterexampleDocument,
    cancel: &Cancel,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    use fsl_replay_certificate_check::contract_check::{
        read_implementation_contract, DriverContractReplay, ImplementationContractRefusal,
        ReadDocument,
    };

    let query = query_part(&selected)?;
    let mut admission = BoundAdmission { output, cancel };
    let prepared = (|| {
        admission.poll()?;
        admit_subject_bindings(request, admission.output)?;
        admission.document(received, false)?;
        Ok(DriverContractReplay::from_authenticated_execution(
            received.clone(),
        ))
    })();
    let outcome = match prepared {
        Ok(replay) => read_implementation_contract(request, replay, cancel),
        Err(BoundStop::Cancelled(cause)) => Err(ImplementationContractRefusal::Cancelled(cause)),
        Err(stop) => return Err(bound_admission_refusal(stop)),
    };
    let outcome = match outcome {
        Ok(ReadDocument::Reproduced(found)) => {
            let unspelled =
                || CounterexampleWireError::Unspelled("implementation contract counterexample");
            let document = if let Some(document) = found.implementation_document() {
                let prepared = admission.document(document, true).and_then(|()| {
                    admission
                        .output
                        .admit_output_materialization(std::mem::size_of::<super::ContractWire>())?;
                    admission.poll()
                });
                match prepared {
                    Ok(()) => serde_json::to_value(document).map_err(|_| unspelled()),
                    Err(BoundStop::Cancelled(cause)) => {
                        return Ok(ContractReport::new(
                            Ok(ContractOutcome::Cancelled(cause)),
                            request,
                            selected,
                            query,
                        ));
                    }
                    Err(stop) => return Err(bound_admission_refusal(stop)),
                }
            } else {
                Err(unspelled())
            };
            match cancel.cause() {
                Some(cause) => Ok(ContractOutcome::Cancelled(cause)),
                None => Ok(ContractOutcome::Refuted(found, Box::new(document))),
            }
        }
        Ok(ReadDocument::NotReproduced(_))
        | Err(
            ImplementationContractRefusal::Member(_)
            | ImplementationContractRefusal::StateRecord { .. }
            | ImplementationContractRefusal::Restore(_),
        ) => Ok(ContractOutcome::ReplayParity),
        Ok(ReadDocument::ReplayRefused) => Ok(ContractOutcome::ReplayRefused),
        Err(ImplementationContractRefusal::Cancelled(cause)) => {
            Ok(ContractOutcome::Cancelled(cause))
        }
        Err(
            ImplementationContractRefusal::EvaluationUndecided(_)
            | ImplementationContractRefusal::Evaluation(_),
        ) => Ok(ContractOutcome::Undecided),
        Err(ImplementationContractRefusal::Contract(refusal)) => Err(refusal),
    };
    Ok(ContractReport::new(outcome, request, selected, query))
}

fn bound_admission_refusal(stop: BoundStop) -> ContractRefusal {
    match stop {
        BoundStop::Denied(failure) => ContractRefusal::OutputAdmission(failure),
        BoundStop::Allocation => {
            ContractRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
                "contract-check",
                "bound-output-capacity",
            ))
        }
        BoundStop::Cancelled(_) => unreachable!("cancellation settles as a contract outcome"),
    }
}

#[implements("FR-289-AC-3", "FR-146-AC-8")]
fn native_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    simulation: Option<ContractSimulationData<'_>>,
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
                let read = fsl_replay_certificate_check::contract_check::read_contract_counterexample_document(replay, candidate);
                read.map(|read| match read {
                    ReadDocument::Reproduced(found) => {
                        let document = wire(found.counterexample());
                        super::ReceivedContract::Reproduced(found, Box::new(document))
                    }
                    ReadDocument::NotReproduced(_) => super::ReceivedContract::NotReproduced,
                    ReadDocument::ReplayRefused => super::ReceivedContract::ReplayRefused,
                })
            }).map(|read| match read {
                super::ReceivedContract::Reproduced(found, wire) => ContractOutcome::Refuted(found, wire),
                super::ReceivedContract::NotReproduced => ContractOutcome::ReplayParity,
                super::ReceivedContract::ReplayRefused => ContractOutcome::ReplayRefused,
                super::ReceivedContract::Undecided => ContractOutcome::Undecided,
                super::ReceivedContract::Cancelled(cause) => ContractOutcome::Cancelled(cause),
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
        Ok(ContractReport::new(outcome, request, selected, query))
    };
    match request.subject.package {
        SubjectPackage::Source { package, .. } => {
            if simulation.is_some() {
                return Err(ContractRefusal::Admission);
            }
            let selected =
                fsl_engine_kernel::contract_selection::select_contract(package, &request.claim)
                    .map_err(selection_refusal)?;
            if let Some(reason) = super::refusal(&selected) {
                return issued_refusal(request, selected, reason);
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
    simulation: Option<ContractSimulationData<'_>>,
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
    let ordinal = usize::try_from(request.claim.origin().ordinal())
        .map_err(|_| ContractRefusal::Admission)?;
    let data = simulation;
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
        input: Some(super::ContractInput::Simulation(&simulation)),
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
    Ok(ContractReport::new(outcome, request, selected, query))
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
    admit_subject_bindings(request, output).map_err(ContractRefusal::OutputAdmission)?;
    Ok(fsl_replay_certificate_check::certificate::subject::subject_simulation(&request.subject))
}

fn admit_subject_bindings(
    request: &ContractReplayRequest<'_>,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(), fsl_foundation::budget::OutputAdmissionFailure> {
    admit_documents(&request.subject.binding.initial, output)?;
    let mut bytes = 0usize;
    for universe in &request.subject.binding.universes {
        output.admit_work(1)?;
        bytes = bytes
            .saturating_add(std::mem::size_of_val(universe))
            .saturating_add(universe.population.package.len())
            .saturating_add(universe.population.node.len());
        for key in &universe.keys {
            output.admit_work(1)?;
            bytes = bytes
                .saturating_add(std::mem::size_of_val(key))
                .saturating_add(key.len());
        }
    }
    output.admit_output_materialization(bytes)
}
