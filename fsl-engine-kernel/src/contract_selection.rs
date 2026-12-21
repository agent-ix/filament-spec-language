// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared contract claim selection used by producer engines.

use filament_checked::model::capability::Capability;
use filament_checked::model::operation::OperationKey;
use filament_contract_model::CheckedOccurrenceRole;
use filament_exact::{Bounds, EffectiveId, Identifier, NodeKey, Stop, StorageBudget};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::step_simulation::StepObligation;
use filament_semantic_value::temporal::StateClauseKind;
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
/// A selection refusal, or the kernel stop that interrupted the selection.
enum Failure {
    Refused(ContractSelection),
    Stopped(Stop),
}

impl From<ContractSelection> for Failure {
    fn from(refusal: ContractSelection) -> Self {
        Self::Refused(refusal)
    }
}

impl From<Stop> for Failure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

fn operation_key(
    package: &CheckedPackage,
    declaring: EffectiveId,
    name: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<OperationKey, Failure> {
    let graph = package.checker_record();
    Ok(OperationKey {
        declaring: graph
            .checked()
            .object_type_key(&declaring)
            .cloned()
            .ok_or_else(|| ContractSelection::Fault(fault("operation-owner-is-admitted")))?,
        operation: match Identifier::construct(name.to_owned(), bounds, storage) {
            Ok(identifier) => identifier,
            Err(Stop::Semantic(filament_exact::SemanticStop::InvalidIdentifier)) => {
                return Err(
                    ContractSelection::Fault(fault("operation-name-is-an-identifier")).into(),
                )
            }
            Err(stop) => return Err(stop.into()),
        },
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
///
/// The outer error is the kernel stop that interrupted the selection under
/// the caller's bounds.
#[implements("FR-940-AC-57")]
pub fn select_contract(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<ContractClaim, ContractSelection>, Stop> {
    match select_in(package, claim, bounds, storage) {
        Ok(claim) => Ok(Ok(claim)),
        Err(Failure::Refused(refusal)) => Ok(Err(refusal)),
        Err(Failure::Stopped(stop)) => Err(stop),
    }
}

fn select_in(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ContractClaim, Failure> {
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
            step_relation(package, claim, node.clone(), bounds, storage)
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
                return Err(ContractSelection::NoForm.into());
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
            let key = operation_key(
                package,
                operation.declaring().clone(),
                &name,
                bounds,
                storage,
            )?;
            let elements = graph
                .item_elements(claim, bounds, storage)?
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
                return Err(ContractSelection::NoForm.into());
            }
            let operation = frame.operation();
            if operation.declaration().effect().is_empty() {
                return Err(ContractSelection::NoForm.into());
            }
            let key = operation_key(
                package,
                operation.declaring().clone(),
                operation.declaration().name(),
                bounds,
                storage,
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
        _ => Err(ContractSelection::NoForm.into()),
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ContractClaim, Failure> {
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
        return Err(ContractSelection::NoForm.into());
    }
    let elements = graph
        .item_elements(claim, bounds, storage)?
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
        return Err(ContractSelection::Fault(fault("a-step-relation-code-claim-is-bound")).into());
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
