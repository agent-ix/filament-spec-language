use filament_contract_model::CheckedOccurrenceRole;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package::AnalysisView;
use fsl_replay_base::contract_check::vocabulary::{
    ContractClaim, ContractSelection, ContractSubject,
};
use fsl_replay_base::proof_result::claim_forms::ContractForm;
use fsl_semantics::check::AbstractionKey;
use ix_trace_rs::implements;
type Target = ContractSubject;

/// Select a producer contract target from the original admitted clause and row.
///
/// # Errors
/// Refuses an absent claim, inconsistent owner facts or missing implementation
/// provenance, as the checked-source selector does.
#[implements("FR-940-AC-28", "FR-940-AC-33")]
pub fn select_package_contract(
    owner: &fsl_eval::simulation::model::PackageModelInput<'_>,
    claim: &OccurrenceKey,
) -> Result<ContractClaim, ContractSelection> {
    use filament_checked::model::observation::Observation;
    use filament_contract_model::{CapabilityKind, RequirementRecord};

    let input = owner.input();
    let clause = input
        .state_clauses
        .iter()
        .find(|clause| &clause.identity == claim.node() && &clause.claim == claim.origin())
        .ok_or(ContractSelection::NoForm)?;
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
            _ => return Err(ContractSelection::NoForm),
        }
    };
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
    let Some(RequirementRecord::OperationContract(record)) = &row.record else {
        return Err(ContractSelection::MissingNode);
    };
    if record.invariant != clause.invariant {
        return Err(ContractSelection::MissingNode);
    }
    let bound = if let Some((declaring, operation)) = &clause.operation {
        let (anchor, bound) = fsl_eval::simulation::model::ModelCheckInput::contract_operation(
            &input, declaring, operation,
        )
        .map_err(ContractSelection::Fault)?
        .ok_or(ContractSelection::MissingNode)?;
        if record
            .operation
            .as_ref()
            .and_then(|operation| package.node_key(operation))
            .as_ref()
            != Some(&anchor)
        {
            return Err(ContractSelection::MissingNode);
        }
        bound
    } else {
        false
    };
    if bound {
        package_bindings(owner, record)?;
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
    owner: &fsl_eval::simulation::model::PackageModelInput<'_>,
    record: &filament_contract_model::OperationContractRecord,
) -> Result<(), ContractSelection> {
    let package = owner.package();
    let bindings = package.abstraction_bindings().map_err(
        |fsl_package::AbstractionBindingRefusal::MalformedNode(_)| ContractSelection::MissingNode,
    )?;
    for object in &record.model_objects {
        if !bindings.binds_object(object) {
            return Err(ContractSelection::Unbound(AbstractionKey::Object(
                package
                    .object_declaration_key(object)
                    .ok_or(ContractSelection::MissingNode)?,
            )));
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
