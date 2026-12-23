use filament_contract_model::CheckedOccurrenceRole;
use filament_exact::{Bounds, NodeKey, Stop, StorageBudget};
use fsl_foundation::stop_record::StopRecord;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package::AnalysisView;
use fsl_replay_base::contract_check::vocabulary::{
    ContractClaim, ContractSelection, ContractSubject,
};
use fsl_replay_base::proof_result::claim_forms::ContractForm;
use fsl_semantics::check::AbstractionKey;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;
type Target = ContractSubject;

/// Why selection ended without a claim: a refusal of the input, or a stop of
/// the caller's bounds that is carried, never read as a refusal.
enum Failure {
    Refused(ContractSelection),
    Stopped(StopRecord),
}

fn stop_failure(stop: Stop, _storage: &StorageBudget) -> Failure {
    match fsl_foundation::stop_record::StopRecord::from_kernel(
        stop,
        "contract_selection.storage_bytes",
    ) {
        Ok(record) => Failure::Stopped(record),
        Err(filament_exact::NotAStop(_)) => Failure::Refused(ContractSelection::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "contract-selection",
                "kernel-stop-is-portable",
            ),
        )),
    }
}

impl From<ContractSelection> for Failure {
    fn from(refusal: ContractSelection) -> Self {
        Self::Refused(refusal)
    }
}

/// The key of `node` in the owner's package, read under the caller's bounds.
fn node_key(
    owner: &PackageModelInput<'_>,
    node: &filament_contract_model::CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<NodeKey>, Failure> {
    owner
        .package()
        .node_key(node, bounds, storage)
        .map_err(|stop| stop_failure(stop, storage))
}

/// An admission failure of the owner's input: a stop is carried, a fault
/// stays a fault, and any other failure leaves the claim's operation unread.
fn admission(failure: AdmissionFailure) -> Failure {
    match failure {
        AdmissionFailure::Stopped(stop) => Failure::Stopped(stop),
        AdmissionFailure::Fault(fault) => ContractSelection::Fault(fault).into(),
        AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_) => {
            ContractSelection::MissingNode.into()
        }
    }
}

/// Select a producer contract target from the original admitted clause and row.
///
/// # Errors
/// The outer error is the kernel stop that interrupted the selection under the
/// caller's bounds. The inner error refuses an absent claim, inconsistent
/// owner facts or missing implementation provenance, as the checked-source
/// selector does.
#[implements("FR-940-AC-28", "FR-940-AC-33")]
pub fn select_package_contract(
    owner: &PackageModelInput<'_>,
    claim: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<ContractClaim, ContractSelection>, fsl_eval::simulation::ExpansionFailure> {
    match select_in(owner, claim, bounds, storage) {
        Ok(claim) => Ok(Ok(claim)),
        Err(Failure::Refused(refusal)) => Ok(Err(refusal)),
        Err(Failure::Stopped(stop)) => {
            Err(fsl_eval::simulation::ExpansionFailure::Stopped(stop))
        }
    }
}

fn select_in(
    owner: &PackageModelInput<'_>,
    claim: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ContractClaim, Failure> {
    use filament_checked::model::observation::Observation;
    use filament_contract_model::{CapabilityKind, RequirementRecord};

    let input = owner.input();
    let mut selected_clause = None;
    for candidate in &input.state_clauses {
        bounds.poll().map_err(|stop| stop_failure(stop, storage))?;
        if &candidate.identity == claim.node() && &candidate.claim == claim.origin() {
            selected_clause = Some(candidate);
            break;
        }
    }
    let clause = selected_clause.ok_or(ContractSelection::NoForm)?;
    let target = if clause.invariant {
        Target::Invariant {
            clause: clause.identity.clone(),
            context: clause.context.clone(),
        }
    } else {
        match (clause.observation, clause.operation.as_ref()) {
            (Observation::Pre, Some(_)) => Target::Precondition {
                clause: clause.identity.clone(),
                context: clause.context.clone(),
            },
            (Observation::Post, Some(operation)) => Target::Postcondition {
                clause: clause.identity.clone(),
                context: clause.context.clone(),
                operation: operation.clone(),
            },
            _ => return Err(ContractSelection::NoForm.into()),
        }
    };
    let package = owner.package();
    if claim.origin().role().as_str() != CheckedOccurrenceRole::Claim.as_wire() {
        return Err(ContractSelection::NoForm.into());
    }
    let mut row = None;
    for candidate in package.package().requirement_items() {
        bounds.poll().map_err(|stop| stop_failure(stop, storage))?;
        if candidate.kind == CapabilityKind::OperationContract
            && candidate.occurrence.role == CheckedOccurrenceRole::Claim
            && candidate.occurrence.ordinal == claim.origin().ordinal()
            && node_key(owner, &candidate.claim, bounds, storage)?.as_ref() == Some(claim.node())
        {
            row = Some(candidate);
            break;
        }
    }
    let row = row.ok_or(ContractSelection::NoForm)?;
    let Some(RequirementRecord::OperationContract(record)) = &row.record else {
        return Err(ContractSelection::MissingNode.into());
    };
    if record.invariant != clause.invariant {
        return Err(ContractSelection::MissingNode.into());
    }
    let bound = if let Some((declaring, operation)) = &clause.operation {
        let (anchor, bound) = input
            .contract_operation(declaring, operation, bounds, storage)
            .map_err(admission)?
            .ok_or(ContractSelection::MissingNode)?;
        let recorded = match record.operation.as_ref() {
            Some(node) => node_key(owner, node, bounds, storage)?,
            None => None,
        };
        if recorded.as_ref() != Some(&anchor) {
            return Err(ContractSelection::MissingNode.into());
        }
        bound
    } else {
        false
    };
    if bound {
        package_bindings(owner, record, bounds, storage)?;
    }
    Ok(ContractClaim {
        claim: claim.clone(),
        form: if clause.invariant {
            ContractForm::Invariant
        } else {
            ContractForm::Clause
        },
        target,
        bound,
    })
}

#[implements("FR-940-AC-28")]
fn package_bindings(
    owner: &PackageModelInput<'_>,
    record: &filament_contract_model::OperationContractRecord,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), Failure> {
    let package = owner.package();
    let bindings = package.abstraction_bindings().map_err(
        |fsl_package::AbstractionBindingRefusal::MalformedNode(_)| ContractSelection::MissingNode,
    )?;
    for object in &record.model_objects {
        bounds.poll().map_err(|stop| stop_failure(stop, storage))?;
        if !bindings.binds_object(object) {
            return Err(ContractSelection::Unbound(AbstractionKey::Object(
                package
                    .object_declaration_key(object)
                    .ok_or(ContractSelection::MissingNode)?,
            ))
            .into());
        }
    }
    for population in &record.populations {
        bounds.poll().map_err(|stop| stop_failure(stop, storage))?;
        let declaration = fsl_eval::simulation::model::ModelCheckInput::contract_population(
            &owner.input(),
            &population.member_type,
            population.ordinal,
        )
        .ok_or(ContractSelection::MissingNode)?;
        let mut bound = false;
        for node in &package.package().resolved_graph().nodes {
            bounds.poll().map_err(|stop| stop_failure(stop, storage))?;
            let Some(key) = node_key(owner, &node.node_id, bounds, storage)? else {
                continue;
            };
            if package.population_types(&key).is_some_and(|(found, _)| {
                found == &declaration && bindings.binds_population(&node.node_id)
            }) {
                bound = true;
                break;
            }
        }
        if !bound {
            return Err(ContractSelection::Unbound(AbstractionKey::Population(declaration)).into());
        }
    }
    Ok(())
}
