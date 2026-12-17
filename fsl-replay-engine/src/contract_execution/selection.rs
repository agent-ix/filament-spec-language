// SPDX-License-Identifier: AGPL-3.0-or-later
//! Operation-contract selection for producer derivation.

use filament_checked::model::capability::Capability;
use filament_checked::model::operation::OperationKey;
use filament_contract_model::CheckedOccurrenceRole;
use filament_exact::{EffectiveId, Identifier, NodeKey};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::step_simulation::StepObligation;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_package::AnalysisView;
use fsl_package::CheckedPackage;
use fsl_replay_base::contract_check::vocabulary::{
    ContractClaim, ContractSelection, ContractSubject,
};
use fsl_replay_base::proof_result::claim_forms::ContractForm;
use fsl_semantics::check::{AbstractionKey, CheckedAbstractionRelation};
use ix_trace_rs::implements;
type Target = ContractSubject;
fn fault(invariant: &'static str) -> InternalFault {
    InternalFault::new("contract-check", invariant)
}
fn operation_key(
    package: &CheckedPackage,
    declaring: EffectiveId,
    name: &str,
) -> Result<OperationKey, ContractSelection> {
    let graph = package.checker_record();
    Ok(OperationKey {
        declaring: graph
            .checked()
            .object_type_key(&declaring)
            .cloned()
            .ok_or_else(|| ContractSelection::Fault(fault("operation-owner-is-admitted")))?,
        operation: Identifier::new(name)
            .map_err(|_| ContractSelection::Fault(fault("operation-name-is-an-identifier")))?,
    })
}

/// Whether `relation` binds the operation `key`, and, when it does, the
/// first of `elements` it leaves unbound.
fn binding(
    relation: Option<&CheckedAbstractionRelation>,
    key: &OperationKey,
    elements: impl IntoIterator<Item = AbstractionKey>,
) -> Result<bool, ContractSelection> {
    let Some(relation) = relation else {
        return Ok(false);
    };
    if relation.get(&AbstractionKey::Frame(key.clone())).is_none() {
        return Ok(false);
    }
    for element in elements {
        if relation.get(&element).is_none() {
            return Err(ContractSelection::Unbound(element));
        }
    }
    Ok(true)
}

/// The form and target of the claim at `claim` over `package` (FSpec
/// FR-485 "Forms").
///
/// # Errors
///
/// [`ContractSelection`] names why the claim selects no checkable target.
#[implements("FR-940-AC-55")]
#[implements("FR-940-AC-57")]
pub fn select_contract(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
) -> Result<ContractClaim, ContractSelection> {
    let graph = package.checker_record();
    // The roles that select a contract form; every other role selects none.
    let role = [
        CheckedOccurrenceRole::Declaration,
        CheckedOccurrenceRole::Claim,
        CheckedOccurrenceRole::Anchor,
        CheckedOccurrenceRole::Generated,
    ]
    .into_iter()
    .find(|role| role.as_wire() == claim.origin().role().as_str())
    .ok_or(ContractSelection::NoForm)?;
    // A refinement node is minted beside the semantic graph (FR-375), so a
    // `generated` claim is matched by occurrence, not resolved.
    let refinement = graph.refinement_emitting(claim.node());
    let node = if role == CheckedOccurrenceRole::Generated
        || (role == CheckedOccurrenceRole::Declaration && refinement.is_some())
    {
        None
    } else {
        Some(
            graph
                .semantic_graph()
                .node(claim.node().clone())
                .ok_or(ContractSelection::NoForm)?
                .key(),
        )
    };
    let relation = package.abstraction();
    let selected = |form, target, bound| ContractClaim {
        claim: claim.clone(),
        form,
        target,
        bound,
    };
    match (role, node.as_ref()) {
        (CheckedOccurrenceRole::Declaration, None) => {
            // A declaration-owned refinement item names the hidden contract,
            // not one of the generated simulation obligations. The source
            // route cannot read that contract at contract level, regardless
            // of whether the refinement itself is proof-eligible.
            let _ = refinement.ok_or(ContractSelection::NoForm)?;
            Ok(selected(
                ContractForm::Simulation,
                Target::NotStepSimulable,
                false,
            ))
        }
        (CheckedOccurrenceRole::Claim, Some(node))
            if graph
                .checked()
                .step_relations()
                .iter()
                .any(|relation| relation.identity() == Some(node)) =>
        {
            step_relation(package, claim, node.clone())
        }
        (CheckedOccurrenceRole::Claim, Some(node)) => {
            let clause = graph
                .checked()
                .state_clauses()
                .iter()
                .find(|clause| clause.identity() == node && clause.claim() == claim.origin())
                .ok_or(ContractSelection::NoForm)?;
            let context = clause.context().clone();
            if clause.kind() == StateClauseKind::Constraint {
                return Err(ContractSelection::NoForm);
            }
            if clause.kind() == StateClauseKind::Invariant {
                return Ok(selected(
                    ContractForm::Invariant,
                    Target::Invariant {
                        clause: node.clone(),
                        context,
                    },
                    false,
                ));
            }
            let operation = clause.operation().ok_or(ContractSelection::MissingNode)?;
            let name = operation.declaration().name().to_owned();
            let key = operation_key(package, operation.declaring().clone(), &name)?;
            let elements = graph
                .item_elements(claim)
                .transpose()
                .map_err(ContractSelection::Fault)?
                .unwrap_or_default();
            let bound = binding(relation, &key, elements)?;
            let target = if clause.kind() == StateClauseKind::Precondition {
                Target::Precondition {
                    clause: node.clone(),
                    context,
                }
            } else {
                Target::Postcondition {
                    clause: node.clone(),
                    context,
                    operation: (operation.declaring().clone(), name),
                }
            };
            Ok(selected(ContractForm::Clause, target, bound))
        }
        (CheckedOccurrenceRole::Anchor, Some(node)) => {
            let frame = graph
                .operation_frame_by_anchor(node.clone())
                .ok_or(ContractSelection::NoForm)?;
            if claim.origin().ordinal() != 0 {
                return Err(ContractSelection::NoForm);
            }
            let operation = frame.operation();
            if operation.declaration().effect().is_empty() {
                return Err(ContractSelection::NoForm);
            }
            let key = operation_key(
                package,
                operation.declaring().clone(),
                operation.declaration().name(),
            )?;
            let elements = [AbstractionKey::Object(key.declaring.clone())];
            let bound = binding(relation, &key, elements)?;
            Ok(selected(ContractForm::Frame, Target::Frame, bound))
        }
        (CheckedOccurrenceRole::Generated, _) => {
            let entry =
                graph
                    .refinements_with_facts()
                    .enumerate()
                    .find_map(|(index, (_, facts))| {
                        facts
                            .step_simulations()
                            .iter()
                            .find(|entry| entry.occurrence() == claim)
                            .map(|entry| (index, entry))
                    });
            let Some((refinement, entry)) = entry else {
                not_step_simulable(package, claim)?;
                return Ok(selected(
                    ContractForm::Simulation,
                    Target::NotStepSimulable,
                    false,
                ));
            };
            let row = match entry.record().obligation {
                StepObligation::Initial => None,
                StepObligation::Step { row } => {
                    // A row is named by its declaration position.
                    let source = usize::try_from(row.index())
                        .ok()
                        .filter(|source| {
                            *source < graph.checked().refinements()[refinement].steps().len()
                        })
                        .ok_or(ContractSelection::MissingNode)?;
                    Some(source)
                }
            };
            Ok(selected(
                ContractForm::Simulation,
                Target::Simulation { row },
                false,
            ))
        }
        _ => Err(ContractSelection::NoForm),
    }
}

/// The `step-relation` form of `claim` on the step-relation node `node`
/// (FSpec FR-485 "Forms"): the node's operation-contract code claim, which
/// FSL writes only when every execution's operation is bound (ADR-023 XC-1).
/// The node's model claim, a `temporal-satisfaction` item, selects no form;
/// a bound item that reads an element with no abstraction binding is
/// [`ContractSelection::Unbound`].
fn step_relation(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    node: NodeKey,
) -> Result<ContractClaim, ContractSelection> {
    let graph = package.checker_record();
    let relation = graph
        .checked()
        .step_relations()
        .iter()
        .find(|relation| relation.identity() == Some(&node))
        .ok_or(ContractSelection::NoForm)?;
    let code = graph
        .requirements()
        .get_kind(claim, Capability::OperationContract)
        .is_some();
    if !code {
        return Err(ContractSelection::NoForm);
    }
    let elements = graph
        .item_elements(claim)
        .transpose()
        .map_err(ContractSelection::Fault)?
        .unwrap_or_default();
    let relation_bindings = package.abstraction();
    let mut bound = true;
    for execution in relation.executions() {
        bound &= binding(
            relation_bindings,
            execution.operation(),
            elements.iter().cloned(),
        )?;
    }
    if !bound {
        // FSL writes the code claim only over bound executions.
        return Err(ContractSelection::Fault(fault(
            "a-step-relation-code-claim-is-bound",
        )));
    }
    Ok(ContractClaim {
        claim: claim.clone(),
        form: ContractForm::StepRelation,
        target: Target::StepRelation,
        bound,
    })
}

/// A `generated` claim with no step-simulation entry: `Ok` when it names a
/// rule of a refinement that is not proof-eligible (ordinal 0, or k + 1 for
/// one of its step rows), else no form.
fn not_step_simulable(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
) -> Result<(), ContractSelection> {
    let ordinal = claim.origin().ordinal();
    let names = package
        .checker_record()
        .refinements_with_facts()
        .any(|(refinement, facts)| {
            !facts.proof_eligible()
                && usize::try_from(ordinal).is_ok_and(|ordinal| ordinal <= refinement.steps().len())
                && refinement.identity() == Some(claim.node())
        });
    if names {
        Ok(())
    } else {
        Err(ContractSelection::NoForm)
    }
}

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
