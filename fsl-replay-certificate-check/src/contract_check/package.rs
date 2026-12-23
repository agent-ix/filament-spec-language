// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored operation-contract selection from original admitted requirement rows.

use filament_contract_model::{CapabilityKind, CheckedOccurrenceRole, RequirementRecord};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_foundation::exec::Exec;
use fsl_package_read::analysis_view::AnalysisView;
use fsl_semantics::check::AbstractionKey;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use super::{ContractClaim, ContractForm, ContractSelection, ContractSubject, Selected};

/// The key of `node` in the owner's package, read under the route's bounds.
fn node_key(
    owner: &PackageModelInput<'_>,
    node: &filament_contract_model::CheckedNodeId,
    exec: &Exec<'_>,
) -> Result<Option<filament_exact::NodeKey>, Selected> {
    owner
        .package()
        .node_key(node, exec.bounds(), exec.storage().budget())
        .map_err(|stop| match exec.stop_record(stop) {
            Ok(record) => Selected::Stopped(*record),
            Err(filament_exact::NotAStop(stop)) => {
                Selected::Failure(fsl_eval::simulation::ExpansionFailure::from_stop(stop))
            }
        })
}

/// Select an authored contract from its admitted row and original model input.
///
/// # Errors
/// Missing or mismatched owner facts select no form; incomplete implementation
/// bindings preserve the same unbound-element refusal as source selection. A
/// stop of the route is carried as [`Selected::Stopped`].
#[implements("FR-940-AC-28", "FR-940-AC-33")]
pub(super) fn select_package_contract(
    owner: &PackageModelInput<'_>,
    claim: &OccurrenceKey,
    exec: &Exec<'_>,
) -> Result<ContractClaim, Selected> {
    let package = owner.package();
    if claim.origin().role().as_str() != CheckedOccurrenceRole::Claim.as_wire() {
        return Err(ContractSelection::NoForm.into());
    }
    let mut row = None;
    for candidate in package.package().requirement_items() {
        if candidate.kind == CapabilityKind::OperationContract
            && candidate.occurrence.role == CheckedOccurrenceRole::Claim
            && candidate.occurrence.ordinal == claim.origin().ordinal()
            && node_key(owner, &candidate.claim, exec)?.as_ref() == Some(claim.node())
        {
            row = Some(candidate);
            break;
        }
    }
    let row = row.ok_or(ContractSelection::NoForm)?;
    let Some(RequirementRecord::OperationContract(record)) = row.record.as_ref() else {
        return Err(ContractSelection::MissingNode.into());
    };
    let input = owner.input();
    let clause = input
        .state_clauses
        .iter()
        .find(|clause| &clause.identity == claim.node() && &clause.claim == claim.origin())
        .ok_or(ContractSelection::NoForm)?;
    if record.invariant != clause.invariant {
        return Err(ContractSelection::MissingNode.into());
    }
    if clause.invariant {
        return Ok(ContractClaim {
            claim: claim.clone(),
            form: ContractForm::Invariant,
            target: ContractSubject::Invariant {
                clause: clause.identity.clone(),
                context: clause.context.clone(),
            },
            bound: false,
        });
    }
    let (declaring, name) = clause
        .operation
        .as_ref()
        .ok_or(ContractSelection::MissingNode)?;
    let (anchor, bound) = input
        .contract_operation(declaring, name, exec.bounds(), exec.storage().budget())
        .map_err(admission)?
        .ok_or(ContractSelection::MissingNode)?;
    let recorded = match record.operation.as_ref() {
        Some(node) => node_key(owner, node, exec)?,
        None => None,
    };
    if recorded.as_ref() != Some(&anchor) {
        return Err(ContractSelection::MissingNode.into());
    }
    if bound {
        require_bindings(owner, record, exec)?;
    }
    let target = match clause.observation {
        filament_checked::model::observation::Observation::Pre => ContractSubject::Precondition {
            clause: clause.identity.clone(),
            context: clause.context.clone(),
        },
        filament_checked::model::observation::Observation::Post => ContractSubject::Postcondition {
            clause: clause.identity.clone(),
            context: clause.context.clone(),
            operation: (declaring.clone(), name.clone()),
        },
        _ => return Err(ContractSelection::NoForm.into()),
    };
    Ok(ContractClaim {
        claim: claim.clone(),
        form: ContractForm::Clause,
        target,
        bound,
    })
}

/// An admission failure of the owner's input: a stop is carried, any other
/// failure leaves the claim's operation unread.
fn admission(failure: AdmissionFailure) -> Selected {
    match failure {
        AdmissionFailure::Stopped(stop) => {
            Selected::Failure(fsl_eval::simulation::ExpansionFailure::from_stop(stop))
        }
        AdmissionFailure::Recorded(record) => Selected::Stopped(record),
        AdmissionFailure::Fault(fault) => ContractSelection::Fault(fault).into(),
        AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_) => {
            ContractSelection::MissingNode.into()
        }
    }
}

#[implements("FR-940-AC-28")]
fn require_bindings(
    owner: &PackageModelInput<'_>,
    record: &filament_contract_model::OperationContractRecord,
    exec: &Exec<'_>,
) -> Result<(), Selected> {
    let package = owner.package();
    let bindings = package.abstraction_bindings().map_err(
        |fsl_package_read::AbstractionBindingRefusal::MalformedNode(_)| {
            ContractSelection::MissingNode
        },
    )?;
    for object in &record.model_objects {
        if !bindings.binds_object(object) {
            let key = package
                .object_declaration_key(object)
                .ok_or(ContractSelection::MissingNode)?;
            return Err(ContractSelection::Unbound(AbstractionKey::Object(key)).into());
        }
    }
    for population in &record.populations {
        let declaration = fsl_eval::simulation::model::ModelCheckInput::contract_population(
            &owner.input(),
            &population.member_type,
            population.ordinal,
        )
        .ok_or(ContractSelection::MissingNode)?;
        let mut bound = false;
        for node in &package.package().resolved_graph().nodes {
            let Some(key) = node_key(owner, &node.node_id, exec)? else {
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
