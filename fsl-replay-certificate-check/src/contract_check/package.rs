// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored operation-contract selection from original admitted requirement rows.

use filament_contract_model::{CapabilityKind, CheckedOccurrenceRole, RequirementRecord};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package_read::analysis_view::AnalysisView;
use fsl_semantics::check::AbstractionKey;
use ix_trace_rs::implements;

use super::{ContractClaim, ContractForm, ContractSelection, ContractSubject};

/// Select an authored contract from its admitted row and original model input.
///
/// # Errors
/// Missing or mismatched owner facts select no form; incomplete implementation
/// bindings preserve the same unbound-element refusal as source selection.
#[implements("FR-940-AC-28", "FR-940-AC-33")]
pub(super) fn select_package_contract(
    owner: &PackageModelInput<'_>,
    claim: &OccurrenceKey,
) -> Result<ContractClaim, ContractSelection> {
    let package = owner.package();
    let row = package
        .package()
        .requirement_items()
        .iter()
        .find(|row| {
            row.kind == CapabilityKind::OperationContract
                && row.occurrence.role == CheckedOccurrenceRole::Claim
                && claim.origin().role().as_str() == CheckedOccurrenceRole::Claim.as_wire()
                && row.occurrence.ordinal == claim.origin().ordinal()
                && package.node_key(&row.claim).as_ref() == Some(claim.node())
        })
        .ok_or(ContractSelection::NoForm)?;
    let Some(RequirementRecord::OperationContract(record)) = row.record.as_ref() else {
        return Err(ContractSelection::MissingNode);
    };
    let input = owner.input();
    let clause = input
        .state_clauses
        .iter()
        .find(|clause| &clause.identity == claim.node() && &clause.claim == claim.origin())
        .ok_or(ContractSelection::NoForm)?;
    if record.invariant != clause.invariant {
        return Err(ContractSelection::MissingNode);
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
        .contract_operation(declaring, name)
        .map_err(ContractSelection::Fault)?
        .ok_or(ContractSelection::MissingNode)?;
    if record
        .operation
        .as_ref()
        .and_then(|node| package.node_key(node))
        .as_ref()
        != Some(&anchor)
    {
        return Err(ContractSelection::MissingNode);
    }
    if bound {
        require_bindings(owner, record)?;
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
        _ => return Err(ContractSelection::NoForm),
    };
    Ok(ContractClaim {
        claim: claim.clone(),
        form: ContractForm::Clause,
        target,
        bound,
    })
}

#[implements("FR-940-AC-28")]
fn require_bindings(
    owner: &PackageModelInput<'_>,
    record: &filament_contract_model::OperationContractRecord,
) -> Result<(), ContractSelection> {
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
            return Err(ContractSelection::Unbound(AbstractionKey::Object(key)));
        }
    }
    for population in &record.populations {
        let declaration = fsl_eval::simulation::model::ModelCheckInput::contract_population(
            &owner.input(),
            &population.member_type,
            population.ordinal,
        )
        .ok_or(ContractSelection::MissingNode)?;
        let bound = package.package().resolved_graph().nodes.iter().any(|node| {
            package
                .node_key(&node.node_id)
                .and_then(|key| {
                    package.population_types(&key).map(|(found, _)| {
                        found == &declaration && bindings.binds_population(&node.node_id)
                    })
                })
                .unwrap_or(false)
        });
        if !bound {
            return Err(ContractSelection::Unbound(AbstractionKey::Population(
                declaration,
            )));
        }
    }
    Ok(())
}
