// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native contract results retain the actual checked query that executed.

use filament_exact::{length_amount, Needed, PhysicalStop, Stop, StorageLease};
use fsl_eval::context::EvalContext;
use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
use fsl_replay_base::contract_check::vocabulary::{ContractClaim, ContractReplayRequest};
use fsl_replay_base::proof_result::certificate_locus::QueryPart;
use fsl_replay_certificate_check::contract_check::ReproducedContractViolation;
use ix_trace_rs::implements;

use super::{ContractOutcome, ContractRefusal};
use fsl_replay_base::contract_check::vocabulary::ContractSimulationData;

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
/// use fsl_eval::context::EvalContext;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-146-AC-3")]
/// fn native<'r, 'p>(request: &'r ContractReplayRequest<'p>, ctx: &mut EvalContext<'_>)
///     -> Result<ContractReport<'r, 'p>, fsl_engine_arms::contract_check::ContractRefusal>
/// {
///     check_contract_record(request, None, std::num::NonZeroU64::new(10).unwrap(), ctx)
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
    ctx: &mut EvalContext<'_>,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    native_record(request, simulation, None, max_cases, ctx)
}

/// Read one supplied contract counterexample through the same native selected
/// query and original subject. The caller supplies data, never replay behavior.
#[implements("FR-289-AC-3", "FR-968-AC-3", "FSpec-FR-483-AC-3")]
pub fn read_contract_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    simulation: Option<ContractSimulationData<'_>>,
    received: &fsl_replay_base::contract_check::vocabulary::ContractCounterexampleDocument,
    max_cases: std::num::NonZeroU64,
    ctx: &mut EvalContext<'_>,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    native_record(request, simulation, Some(received), max_cases, ctx)
}

#[implements("FR-289-AC-3", "FR-146-AC-8")]
fn native_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    simulation: Option<ContractSimulationData<'_>>,
    received: Option<&fsl_replay_base::contract_check::vocabulary::ContractCounterexampleDocument>,
    max_cases: std::num::NonZeroU64,
    ctx: &mut EvalContext<'_>,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    let run = |native: super::ContractRequest<'_>, ctx: &mut EvalContext<'_>| {
        let query = query_part(&native.claim)?;
        let outcome = if let Some(received) = received {
            super::read_received_inner(
                &native,
                received,
                Some(request),
                ctx,
                |replay, candidate, wire, ctx| {
                    use fsl_replay_certificate_check::contract_check::ReadDocument;
                    fsl_replay_certificate_check::contract_check::read_contract_counterexample_document(
                        replay, candidate, ctx,
                    )
                    .map(|read| match read {
                        ReadDocument::Reproduced(found) => {
                            let document = wire(found.counterexample(), ctx);
                            super::ReceivedContract::Reproduced(found, Box::new(document))
                        }
                        ReadDocument::NotReproduced(_) => super::ReceivedContract::NotReproduced,
                        ReadDocument::ReplayRefused => super::ReceivedContract::ReplayRefused,
                    })
                },
            )
            .map(|read| match read {
                super::ReceivedContract::Reproduced(found, wire) => {
                    ContractOutcome::Refuted(found, wire)
                }
                super::ReceivedContract::NotReproduced => ContractOutcome::ReplayParity,
                super::ReceivedContract::ReplayRefused => ContractOutcome::ReplayRefused,
            })
        } else {
            super::evaluate_contract(
                &native,
                ctx,
                Some(request),
                |replay, candidate, wire, ctx| {
                    fsl_replay_certificate_check::contract_check::replay_contract_counterexample(
                        replay, candidate, ctx,
                    )
                    .map(|found| {
                        found.map(|found| {
                            let document = wire(found.counterexample(), ctx);
                            (found, document)
                        })
                    })
                },
            )
        };
        let selected = native.claim;
        Ok(ContractReport::new(outcome, request, selected, query))
    };
    match request.subject.package {
        SubjectPackage::Source { package, .. } => {
            if simulation.is_some() {
                return Err(ContractRefusal::Admission);
            }
            let selected = fsl_engine_kernel::contract_selection::select_contract(
                package,
                &request.claim,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|stop| {
                ContractRefusal::Expansion(fsl_eval::simulation::ExpansionFailure::from_stop(
                    stop,
                ))
            })?
            .map_err(selection_refusal)?;
            if let Some(reason) = super::refusal(&selected) {
                return issued_refusal(request, selected, reason);
            }
            let simulation_selected = matches!(
                selected.target,
                fsl_replay_base::contract_check::vocabulary::ContractSubject::Simulation { .. }
            );
            let _abstract_storage = simulation_selected
                .then(|| reserve_documents(&request.abstract_initial, ctx))
                .transpose()
                .map_err(|stop| ContractRefusal::Expansion(stop.into()))?;
            let abstract_subject = simulation_selected.then(|| super::AbstractSubject {
                package,
                initial: request.abstract_initial.clone(),
            });
            let (subject, _subject_storage) = prepared_subject(request, ctx)?;
            run(
                super::ContractRequest {
                    package: Some(package),
                    input: Some(super::ContractInput::SourcePackage(package)),
                    claim: selected,
                    subject,
                    abstract_subject,
                    max_cases: Some(max_cases),
                },
                ctx,
            )
        }
        SubjectPackage::Package(owner) => {
            package_record(request, owner, simulation, max_cases, ctx, run)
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
    ctx: &mut EvalContext<'_>,
    run: impl FnOnce(
        super::ContractRequest<'_>,
        &mut EvalContext<'_>,
    ) -> Result<ContractReport<'r, 'p>, ContractRefusal>,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    use filament_contract_model::CheckedOccurrenceRole;
    use fsl_replay_base::contract_check::vocabulary::ContractSubject;
    use fsl_replay_base::proof_result::claim_forms::ContractForm;
    if request.claim.origin().role().as_str() != CheckedOccurrenceRole::Generated.as_wire() {
        if simulation.is_some() {
            return Err(ContractRefusal::Admission);
        }
        let selected =
            super::select_package_contract(owner, &request.claim, ctx.bounds(), ctx.builder())
                .map_err(|stop| ContractRefusal::Expansion(stop.into()))?
                .map_err(selection_refusal)?;
        if let Some(reason) = super::refusal(&selected) {
            return issued_refusal(request, selected, reason);
        }
        let (subject, _subject_storage) = prepared_subject(request, ctx)?;
        return run(
            super::ContractRequest {
                package: None,
                input: None,
                claim: selected,
                subject,
                abstract_subject: None,
                max_cases: Some(max_cases),
            },
            ctx,
        );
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
    let (subject, _subject_storage) = prepared_subject(request, ctx)?;
    run(
        super::ContractRequest {
            package: None,
            input: Some(super::ContractInput::Simulation(&simulation)),
            claim: selected,
            subject,
            abstract_subject: None,
            max_cases: Some(max_cases),
        },
        ctx,
    )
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
fn reserve_documents(
    documents: &[fsl_semantics::model::observation::DocumentRef],
    ctx: &EvalContext<'_>,
) -> Result<StorageLease, Stop> {
    let mut bytes = 0usize;
    for document in documents {
        ctx.bounds().poll()?;
        add_copy_bytes(&mut bytes, std::mem::size_of_val(document))?;
        add_copy_bytes(&mut bytes, document.authority.len())?;
        add_copy_bytes(&mut bytes, document.identity.len())?;
    }
    ctx.builder().reserve(length_amount(bytes))
}

fn add_copy_bytes(bytes: &mut usize, amount: usize) -> Result<(), Stop> {
    *bytes = bytes
        .checked_add(amount)
        .ok_or(Stop::Physical(PhysicalStop::Capacity {
            requested: Needed::Unrepresentable,
        }))?;
    Ok(())
}

// Only the newly prepared held-binding copies are funded here. The existing
// source/package input constructors and native model accounting stay unchanged.
#[implements("FSpec-FR-331-AC-87")]
fn prepared_subject<'p>(
    request: &ContractReplayRequest<'p>,
    ctx: &EvalContext<'_>,
) -> Result<
    (
        fsl_eval::simulation::model::ModelSimulationRequest<'p>,
        [StorageLease; 2],
    ),
    ContractRefusal,
> {
    let storage = (|| {
        let documents = reserve_documents(&request.subject.binding.initial, ctx)?;
        let mut bytes = 0usize;
        for universe in &request.subject.binding.universes {
            ctx.bounds().poll()?;
            add_copy_bytes(&mut bytes, std::mem::size_of_val(universe))?;
            add_copy_bytes(&mut bytes, universe.population.package.len())?;
            add_copy_bytes(&mut bytes, universe.population.node.len())?;
            for key in &universe.keys {
                ctx.bounds().poll()?;
                add_copy_bytes(&mut bytes, std::mem::size_of_val(key))?;
                add_copy_bytes(&mut bytes, key.len())?;
            }
        }
        Ok::<_, Stop>([documents, ctx.builder().reserve(length_amount(bytes))?])
    })()
    .map_err(|stop| ContractRefusal::Expansion(stop.into()))?;
    let subject =
        fsl_replay_certificate_check::certificate::subject::subject_simulation(&request.subject);
    Ok((subject, storage))
}
