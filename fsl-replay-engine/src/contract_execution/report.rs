// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native contract results retain the actual checked query that executed.

use filament_exact::Cancel;
use filament_semantic_value::catalog::InternalFault;
use fsl_replay_base::contract_check::vocabulary::{ContractClaim, ContractReplayRequest};
use fsl_replay_base::proof_result::certificate_locus::QueryPart;
use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
use fsl_replay_certificate_check::contract_check::ReproducedContractViolation;
use fsl_package::AnalysisView;
use ix_trace_rs::implements;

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
/// fn native<'r, 'p>(request: &'r ContractReplayRequest<'p>, cancel: &Cancel)
///     -> Result<ContractReport<'r, 'p>, fsl_replay_engine::contract_execution::ContractRefusal>
/// {
///     check_contract_record(request, std::num::NonZeroU64::new(10).unwrap(), cancel)
/// }
/// ```
pub struct ContractReport<'r, 'p> {
    outcome: ContractOutcome<ReproducedContractViolation>,
    request: &'r ContractReplayRequest<'p>,
    selected: ContractClaim,
    query: Option<QueryPart>,
}

impl<'r, 'p> ContractReport<'r, 'p> {
    /// Read the native outcome without replacing it.
    #[implements("FR-289-AC-3")]
    pub fn outcome(&self) -> &ContractOutcome<ReproducedContractViolation> {
        &self.outcome
    }

    /// Consume observations together with their actual original request.
    #[implements("FR-289-AC-3", "FR-146-AC-8")]
    pub fn into_parts(self) -> (
        ContractOutcome<ReproducedContractViolation>, &'r ContractReplayRequest<'p>,
        ContractClaim, Option<QueryPart>,
    ) {
        (self.outcome, self.request, self.selected, self.query)
    }
}

/// Execute the native kernel against the independently selected checked
/// request. No caller replay result, builder or semantic callback is accepted.
#[implements("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8")]
pub fn check_contract_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    max_cases: std::num::NonZeroU64,
    cancel: &Cancel,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    let run = |selected: ContractClaim, native: super::ContractRequest<'_>| {
        let query = match &selected.target {
            fsl_replay_base::contract_check::vocabulary::ContractSubject::Simulation { row } =>
                Some(match row {
                    None => QueryPart::Base,
                    Some(row) => QueryPart::Step { row: Some(u64::try_from(*row).map_err(|_| ContractRefusal::Admission)?) },
                }),
            _ => None,
        };
        let outcome = super::check_contract(native, cancel, |replay, candidate, wire| {
            fsl_replay_certificate_check::contract_check::replay_contract_counterexample(replay, candidate)
                .map(|found| found.map(|found| {
                    let document = wire(found.counterexample());
                    (found, document)
                }))
        })?;
        Ok(ContractReport { outcome, request, selected, query })
    };
    match request.subject.package {
        SubjectPackage::Source { package, .. } => {
            use filament_checked::model::capability::Capability;
            if package.checker_record().requirements()
                .get_kind(&request.claim, Capability::OperationContract).is_none()
            {
                return Err(ContractRefusal::Admission);
            }
            let selected = super::select_contract(package, &request.claim)
                .map_err(selection_refusal)?;
            let abstract_subject = matches!(selected.target,
                fsl_replay_base::contract_check::vocabulary::ContractSubject::Simulation { .. })
                .then(|| super::AbstractSubject { package, initial: request.abstract_initial.clone() });
            run(selected.clone(), super::ContractRequest {
                package: Some(package), input: Some(super::ContractInput::SourcePackage(package)),
                claim: selected,
                subject: fsl_replay_certificate_check::certificate::subject::subject_simulation(&request.subject),
                abstract_subject, max_cases: Some(max_cases),
            })
        }
        SubjectPackage::Package(owner) => package_record(request, owner, max_cases, run),
    }
}

fn selection_refusal(selection: super::ContractSelection) -> ContractRefusal {
    match selection {
        super::ContractSelection::Fault(fault) => ContractRefusal::Fault(fault),
        super::ContractSelection::NoForm | super::ContractSelection::MissingNode
        | super::ContractSelection::Unbound(_) => ContractRefusal::Admission,
    }
}

#[implements("FR-146-AC-8", "FR-940-AC-54")]
fn package_record<'r, 'p>(
    request: &'r ContractReplayRequest<'p>,
    owner: &fsl_eval::simulation::model::PackageModelInput<'p>,
    max_cases: std::num::NonZeroU64,
    run: impl FnOnce(ContractClaim, super::ContractRequest<'_>) -> Result<ContractReport<'r, 'p>, ContractRefusal>,
) -> Result<ContractReport<'r, 'p>, ContractRefusal> {
    use filament_contract_model::{CapabilityKind, CheckedOccurrenceRole};
    use fsl_replay_base::contract_check::vocabulary::{ContractOperationIdentity, ContractSimulationData, ContractSubject};
    use fsl_replay_base::proof_result::claim_forms::ContractForm;
    let package = owner.package();
    if !package.package().requirement_items().iter().any(|row| {
        row.kind == CapabilityKind::OperationContract
            && row.occurrence.role.as_wire() == request.claim.origin().role().as_str()
            && row.occurrence.ordinal == request.claim.origin().ordinal()
            && package.node_key(&row.claim).as_ref() == Some(request.claim.node())
    }) {
        return Err(ContractRefusal::Admission);
    }
    if request.claim.origin().role().as_str() != CheckedOccurrenceRole::Generated.as_wire() {
        let selected = super::select_package_contract(owner, &request.claim).map_err(selection_refusal)?;
        return run(selected.clone(), super::ContractRequest {
            package: None, input: None, claim: selected,
            subject: fsl_replay_certificate_check::certificate::subject::subject_simulation(&request.subject),
            abstract_subject: None, max_cases: Some(max_cases),
        });
    }
    let fault = || ContractRefusal::Fault(InternalFault::new("contract-check", "package-simulation-refinement-is-readable"));
    let declaration = package.package().resolved_graph().nodes.iter()
        .find(|node| package.node_key(&node.node_id).as_ref() == Some(request.claim.node()))
        .ok_or_else(fault)?;
    let view = package.operation_contract_refinement_view(&declaration.node_id).map_err(|_| fault())?;
    let refinement = super::refinement_kernel::read_package_refinement(
        view, package, owner, fsl_replay_base::refinement::package::vocabulary::OpenArgumentRows::Admit,
    ).map_err(|_| fault())?;
    let ordinal = usize::try_from(request.claim.origin().ordinal()).map_err(|_| fault())?;
    if ordinal > view.steps().len() { return Err(ContractRefusal::Admission); }
    let model = owner.refinement_model();
    let operations: Vec<_> = view.steps().iter().map(|row| {
        let source = row.source_node.as_ref()?;
        let (context, name) = package.operation_anchor(source)?;
        let key = package.object_declaration_key(context)?;
        Some(ContractOperationIdentity { declaring: model.type_identity(&key)?, name, anchor: package.node_key(source)? })
    }).collect();
    let simulation = ContractSimulationData {
        refinement: &refinement, proof_eligible: true, world: owner,
        operations: &operations, abstract_initial: &request.abstract_initial,
    };
    let selected = ContractClaim {
        claim: request.claim.clone(), form: ContractForm::Simulation,
        target: ContractSubject::Simulation { row: ordinal.checked_sub(1) }, bound: false,
    };
    run(selected.clone(), super::ContractRequest {
        package: None, input: Some(super::ContractInput::Simulation(&simulation)), claim: selected,
        subject: fsl_replay_certificate_check::certificate::subject::subject_simulation(&request.subject),
        abstract_subject: None, max_cases: Some(max_cases),
    })
}
