// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check the model images of an implementation execution supplied by the Driver.

use filament_exact::Value;
use fsl_eval::simulation::model::{
    rows_of, verdict, ClauseEvaluationVerdict, ClauseOutcome, ContractEntryOutcome,
    ContractRootObservation, ModelKeyError, ModelRestoreError, StateClauseEntry, StateRecordShape,
};
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::QualifiedName;
use fsl_semantics::model::observation::{AdmittedObservations, SelfKind};
use ix_trace_rs::implements;
use serde_json::Value as Json;

use super::*;

/// A failure to admit or check an implementation execution.
#[derive(Debug)]
pub enum ImplementationContractRefusal {
    /// The named member of the supplied execution does not fit the model.
    Member(String),
    /// The strict state-record reader refused this member.
    StateRecord {
        /// The execution member naming the state.
        member: &'static str,
        /// The first state-record rule it broke.
        refusal: state_read::StateRecordRefusal,
    },
    /// A state or value reader stopped under its existing limits.
    Restore(Box<ModelRestoreError>),
    /// Checked selection or native premise evaluation failed.
    Contract(ContractRefusal),
    /// The selected rule's evaluator stopped before giving a reading.
    Evaluation(Box<filament_eval::CallFailure>),
    /// A checked premise or selected clause returned a typed undecided outcome.
    EvaluationUndecided(std::sync::Arc<ClauseOutcome>),
    /// A cancel, deadline or storage stop ended replay; it establishes
    /// nothing about the contract.
    Stopped(Box<StopRecord>),
}

impl From<Box<StopRecord>> for ImplementationContractRefusal {
    fn from(record: Box<StopRecord>) -> Self {
        Self::Stopped(record)
    }
}

impl From<ContractRefusal> for ImplementationContractRefusal {
    fn from(error: ContractRefusal) -> Self {
        Self::Contract(error)
    }
}

impl From<ContractCheckError> for ImplementationContractRefusal {
    fn from(error: ContractCheckError) -> Self {
        ContractRefusal::from(error).into()
    }
}

impl From<InternalFault> for ImplementationContractRefusal {
    fn from(error: InternalFault) -> Self {
        ContractRefusal::Fault(error).into()
    }
}

impl From<ExpansionStop> for ImplementationContractRefusal {
    fn from(error: ExpansionStop) -> Self {
        ContractRefusal::Expansion(error).into()
    }
}

/// A FR-485 document carrying the images and concrete values of a run the
/// Driver has authenticated and completed.
pub struct DriverContractReplay {
    document: Box<ContractCounterexampleDocument>,
}

impl DriverContractReplay {
    /// Hand over the Driver's record of the actual bound execution. The
    /// Driver owns re-execution and the concrete-to-model abstraction before
    /// constructing this argument. The provider document reader does not
    /// construct this type.
    #[implements("FR-1051-AC-4")]
    pub fn from_authenticated_execution(document: ContractCounterexampleDocument) -> Self {
        Self {
            document: Box::new(document),
        }
    }
}

impl ImplementationContractRefusal {
    fn member(name: &str) -> Self {
        Self::Member(name.to_owned())
    }

    fn restore(exec: &Exec<'_>, member: &str, error: ModelRestoreError) -> Self {
        match error {
            ModelRestoreError::Malformed(_) => Self::member(member),
            ModelRestoreError::Key(ModelKeyError::Cancelled(_)) => match exec.poll() {
                Err(record) => Self::Stopped(record),
                Ok(()) => fault("a-cancelled-key-read-leaves-the-route-stopped").into(),
            },
            other => Self::Restore(Box::new(other)),
        }
    }
}

/// Evaluate the checked clause on the Driver's actual bound execution
/// (FSpec FR-485 "Replay"). The selected claim and operation are resolved
/// from the checked request, and the model images are read at their checked
/// declaration types.
///
/// # Errors
/// A named input refusal, the original evaluation stop, or a checked fault.
#[implements("FSpec-FR-485-AC-13", "FR-1051-AC-4", "FR-940-AC-34")]
pub fn read_implementation_contract(
    request: &ContractReplayRequest<'_>,
    replay: DriverContractReplay,
    exec: &Exec<'_>,
) -> Result<ReadDocument, ImplementationContractRefusal> {
    use crate::certificate::subject::{subject_simulation, SubjectPackage};

    poll_route(exec)?;
    let document = replay.document;
    let (claim, package) = match request.subject.package {
        SubjectPackage::Source { package, .. } => {
            (select_contract(package, &request.claim, exec), Some(package))
        }
        SubjectPackage::Package(owner) => (select_package_contract(owner, &request.claim), None),
    };
    let claim = claim.map_err(entry::selection)?;
    let preservation = matches!(claim.subject(), Target::Invariant { .. })
        && document.obligation == ContractObligation::Preservation;
    if (!claim.bound() && !preservation) || !document.bound {
        return Ok(ReadDocument::ReplayRefused);
    }
    let obligation = match claim.subject() {
        Target::Precondition { .. } => ContractObligation::Definedness,
        Target::Postcondition { .. } => ContractObligation::Postcondition,
        Target::Invariant { .. } if preservation => ContractObligation::Preservation,
        _ => return Ok(ReadDocument::ReplayRefused),
    };
    if document.obligation != obligation
        || document.violated != DocumentLocus::new(claim.claim().node(), claim.claim().origin())
    {
        return Ok(ReadDocument::NotReproduced(None));
    }
    let [execution] = document.executions.as_slice() else {
        return Err(ImplementationContractRefusal::member("executions"));
    };
    if execution.concrete.is_none() {
        return Err(ImplementationContractRefusal::member("concrete"));
    }
    if execution.abstract_arguments.is_some() {
        return Err(ImplementationContractRefusal::member("abstract_arguments"));
    }

    let concrete = ModelSystem::new_with_cancel(
        subject_simulation(&request.subject),
        exec.bounds().cancel(),
    );
    poll_route(exec)?;
    let concrete = concrete.map_err(|_| ContractRefusal::Admission)?;
    let target = ContractTargetData {
        claim,
        package,
        simulation: None,
        concrete: &concrete,
        abstract_system: None,
    };
    let mut reading = read_execution(&target, execution, obligation, exec)?;
    if let ReadDocument::Reproduced(found) = &mut reading {
        found.implementation_document = Some(document);
    }
    Ok(reading)
}

fn poll_route(exec: &Exec<'_>) -> Result<(), ImplementationContractRefusal> {
    Ok(exec.poll()?)
}

struct Invocation {
    anchor: NodeKey,
    context: DeclarationKey,
    declaring: EffectiveId,
    operation: String,
    arguments: Vec<(String, Value)>,
    result: Option<Value>,
}

#[implements("FSpec-FR-485-AC-18")]
fn read_invocation(
    system: &ModelSystem<'_>,
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    clause: &StateClauseEntry,
    execution: &ContractExecutionDocument,
    operation_override: Option<(&EffectiveId, &str)>,
    exec: &Exec<'_>,
) -> Result<Invocation, ImplementationContractRefusal> {
    let (declaring, operation) = clause
        .operation
        .as_ref()
        .map(|(declaring, operation)| (declaring, operation.as_str()))
        .or(operation_override)
        .ok_or_else(|| fault("the-bound-clause-has-an-operation"))?;
    let (anchor, bound) = input
        .contract_operation(declaring, operation)?
        .ok_or_else(|| fault("the-bound-operation-has-an-anchor"))?;
    if !bound || execution.operation.as_ref().map(|node| &node.0) != Some(&anchor) {
        return Err(ImplementationContractRefusal::member("operation"));
    }
    let context = system
        .declaration_key_of_type(&clause.context)
        .ok_or_else(|| fault("a-context-type-has-a-declaration-key"))?;
    let declaration = input
        .operations
        .declared_by(declaring.clone())
        .iter()
        .find(|declaration| declaration.name() == operation)
        .ok_or_else(|| fault("the-bound-operation-has-a-declaration"))?;
    let identities = system
        .operation_parameter_identities(declaring, operation)
        .ok_or_else(|| fault("the-bound-operation-has-parameter-identities"))?;
    let parameters = declaration.parameters();
    if parameters.len() != identities.len() {
        return Err(fault("the-bound-operation-parameter-identities-match").into());
    }
    if execution.arguments.len() != parameters.len() {
        let name = parameters
            .get(execution.arguments.len())
            .map_or("arguments", |(name, _)| name.as_str());
        return Err(ImplementationContractRefusal::member(name));
    }
    let arguments = parameters
        .iter()
        .zip(&identities)
        .zip(&execution.arguments)
        .map(|(((name, ty), identity), wire)| {
            if &wire.parameter != identity {
                return Err(ImplementationContractRefusal::member(name));
            }
            let value = system
                .contract_value_of_with_cancel(&wire.value, ty, exec.bounds().cancel())
                .map_err(|error| ImplementationContractRefusal::restore(exec, name, error))?;
            Ok((name.clone(), value))
        })
        .collect::<Result<_, ImplementationContractRefusal>>()?;
    let result = match (declaration.result(), execution.result.as_ref()) {
        (Some(ty), Some(value)) => Some(
            system
                .contract_value_of_with_cancel(value, ty, exec.bounds().cancel())
                .map_err(|error| ImplementationContractRefusal::restore(exec, "result", error))?,
        ),
        (None, None) => None,
        _ => return Err(ImplementationContractRefusal::member("result")),
    };

    Ok(Invocation {
        anchor,
        context,
        declaring: declaring.clone(),
        operation: operation.to_owned(),
        arguments,
        result,
    })
}

struct ExecutionImage {
    state: ModelState,
    root: Option<ContractRootObservation>,
}

#[implements("FSpec-FR-485-AC-18", "FSpec-FR-485-AC-19")]
fn read_state(
    system: &ModelSystem<'_>,
    shape: &StateRecordShape,
    context: &DeclarationKey,
    receiver: Option<&Json>,
    member: &'static str,
    record: &Json,
    exec: &Exec<'_>,
) -> Result<ExecutionImage, ImplementationContractRefusal> {
    poll_route(exec)?;
    let read = state_read::read_state_record(record, shape)
        .map_err(|refusal| ImplementationContractRefusal::StateRecord { member, refusal })?;
    poll_route(exec)?;
    let mut bad_field = None;
    let state = system
        .contract_state_of_record_with_cancel(&read, context, exec.bounds().cancel(), |name| {
            bad_field = Some(name.to_owned())
        })
        .map_err(|error| {
            ImplementationContractRefusal::restore(exec, bad_field.as_deref().unwrap_or(member), error)
        })?;
    if shape.populations.is_empty() {
        if receiver.is_some() {
            return Err(ImplementationContractRefusal::member("context_object"));
        }
        let root = system
            .contract_root_observation(&state, context, &read.first_part, exec.bounds().cancel(), |name| {
                bad_field = Some(name.to_owned())
            })
            .map_err(|error| {
                ImplementationContractRefusal::restore(
                    exec,
                    bad_field.as_deref().unwrap_or(member),
                    error,
                )
            })?;
        return Ok(ExecutionImage {
            state,
            root: Some(root),
        });
    }
    let receiver =
        receiver.ok_or_else(|| ImplementationContractRefusal::member("context_object"))?;
    let mut matching = read
        .populations
        .iter()
        .flatten()
        .filter(|(key, _)| key == receiver);
    match matching.next() {
        Some((_, object))
            if matching.next().is_none()
                && object.get("fields").and_then(Json::as_array) == Some(&read.first_part) =>
        {
            Ok(ExecutionImage { state, root: None })
        }
        None if member == "post_state" && read.first_part.is_empty() => {
            Ok(ExecutionImage { state, root: None })
        }
        _ => Err(ImplementationContractRefusal::member(member)),
    }
}

fn observe(
    system: &ModelSystem<'_>,
    state: &ModelState,
    root: Option<ContractRootObservation>,
) -> Result<fsl_semantics::model::observation::Observation, ImplementationContractRefusal> {
    if let Some(root) = root {
        return Ok(root.into_observation());
    }
    let state = system.observe(state)?;
    system
        .admitted_state_observation(&state)
        .cloned()
        .ok_or_else(|| fault("the-replay-observes-its-own-state").into())
}

#[implements("FR-940-AC-34")]
fn read_execution(
    target: &ContractTargetData<'_, '_>,
    execution: &ContractExecutionDocument,
    obligation: ContractObligation,
    exec: &Exec<'_>,
) -> Result<ReadDocument, ImplementationContractRefusal> {
    let system = target.concrete;
    let input = system.input();
    let claim = target.claim.claim();
    let clause = input
        .state_clauses
        .iter()
        .find(|clause| &clause.identity == claim.node() && &clause.claim == claim.origin())
        .ok_or_else(|| fault("the-selected-clause-has-a-checked-body"))?;
    let preservation = obligation == ContractObligation::Preservation;
    let operation_override = if preservation {
        let anchor = execution
            .operation
            .as_ref()
            .ok_or_else(|| ImplementationContractRefusal::member("operation"))?;
        let mut matched = None;
        for (declaring, operation) in system.context_operations(clause.context.clone()) {
            if let Some((candidate, bound)) = input.contract_operation(&declaring, &operation)? {
                if candidate == anchor.0 {
                    if !bound {
                        return Err(ImplementationContractRefusal::member("operation"));
                    }
                    if matched.replace((declaring, operation)).is_some() {
                        return Err(ImplementationContractRefusal::member("operation"));
                    }
                }
            }
        }
        Some(matched.ok_or_else(|| ImplementationContractRefusal::member("operation"))?)
    } else {
        None
    };
    let invocation = read_invocation(
        system,
        input,
        clause,
        execution,
        operation_override
            .as_ref()
            .map(|(declaring, operation)| (declaring, operation.as_str())),
        exec,
    )?;
    let shape = system
        .contract_state_shape(&invocation.context)
        .ok_or_else(|| fault("a-context-has-a-state-record-shape"))?;
    let receiver = execution.context_object.as_ref();
    let pre = read_state(
        system,
        &shape,
        &invocation.context,
        receiver,
        "pre_state",
        &execution.pre_state,
        exec,
    )?;
    let post = execution
        .post_state
        .as_ref()
        .map(|record| {
            read_state(
                system,
                &shape,
                &invocation.context,
                receiver,
                "post_state",
                record,
                exec,
            )
        })
        .transpose()?;
    let is_postcondition = obligation == ContractObligation::Postcondition;
    if (is_postcondition || preservation) && post.is_none() {
        return Err(ImplementationContractRefusal::member("post_state"));
    }
    poll_route(exec)?;

    let ExecutionImage { state, root } = pre;
    let receiver = match &root {
        Some(root) => root.receiver().clone(),
        None => receiver
            .and_then(|value| system.contract_reference_of(value))
            .filter(|object| system.conforms(object.object_type().clone(), clause.context.clone()))
            .ok_or_else(|| ImplementationContractRefusal::member("context_object"))?,
    };
    let pre = system.pre_state(state, system.declared_anchor());
    let premises = if root.is_some() {
        true
    } else {
        match super::contract_target_premise_outcome(target, &pre, |premise| {
            premise.context == clause.context
        })? {
            super::ContractPremiseOutcome::Holds => true,
            super::ContractPremiseOutcome::DoesNotHold => false,
            super::ContractPremiseOutcome::Undecided(evaluation) => {
                return Err(ImplementationContractRefusal::EvaluationUndecided(
                    evaluation,
                ));
            }
        }
    };
    poll_route(exec)?;
    if !premises {
        return Ok(ReadDocument::NotReproduced(None));
    }
    if is_postcondition || preservation || root.is_some() {
        match system.contract_entry_outcome(
            &pre,
            root.as_ref(),
            (is_postcondition || preservation)
                .then_some((&invocation.declaring, invocation.operation.as_str())),
            &clause.context,
            (&receiver, &invocation.arguments),
            exec.bounds().cancel(),
        )? {
            ContractEntryOutcome::Holds => {}
            ContractEntryOutcome::DoesNotHold => {
                poll_route(exec)?;
                return Ok(ReadDocument::NotReproduced(None));
            }
            ContractEntryOutcome::Undecided(evaluation) => {
                return Err(ImplementationContractRefusal::EvaluationUndecided(
                    evaluation,
                ));
            }
        }
    }

    let is_root = root.is_some();
    let pre_observation = observe(system, pre.state(), root)?;
    let (post, post_observation) = match post {
        Some(ExecutionImage { state, root }) => {
            let observation = observe(system, &state, root)?;
            (Some(state), Some(observation))
        }
        None => (None, None),
    };
    let self_population = rows_of(system, pre.state())?
        .iter()
        .find(|row| row.reference == receiver)
        .and_then(|row| {
            pre_observation.environment.population_node(
                &fsl_semantics::model::key::PopulationKey::from_declaration(&row.population),
            )
        })
        .cloned();
    let observations = AdmittedObservations {
        usage: Default::default(),
        clause: clause.identity.clone(),
        current: if preservation {
            post_observation.clone()
        } else {
            None
        },
        pre: Some(pre_observation),
        post: post_observation,
        self_object: receiver.clone(),
        self_population,
        invocation: None,
        self_kind: if is_root {
            SelfKind::Context
        } else {
            SelfKind::Object
        },
        receiver_pre: None,
        receiver_post: None,
        parameters: invocation.arguments,
        value_origins: Default::default(),
        result: invocation.result,
        created: Vec::new(),
        deleted: Vec::new(),
    };
    let name = QualifiedName::unqualified(&clause.name, exec.bounds(), exec.storage().budget())
        .map_err(|_| fault("the-selected-clause-has-a-qualified-name"))?;
    let evaluated = input
        .evaluator
        .evaluate_clause(&name, &observations, input.types, exec);
    poll_route(exec)?;
    let evaluated =
        evaluated.map_err(|error| ImplementationContractRefusal::Evaluation(Box::new(error)))?;
    let undefined = match verdict(
        evaluated.evaluation.outcome,
        evaluated.evaluation.location.as_ref(),
    ) {
        ClauseEvaluationVerdict::False if is_postcondition || preservation => None,
        ClauseEvaluationVerdict::Undecided(outcome) => match outcome.undefined_cause() {
            Some(cause) => Some(cause),
            None => {
                return Err(ImplementationContractRefusal::EvaluationUndecided(
                    std::sync::Arc::new(outcome),
                ));
            }
        },
        ClauseEvaluationVerdict::False | ClauseEvaluationVerdict::True => {
            return Ok(ReadDocument::NotReproduced(None));
        }
    };

    Ok(ReadDocument::Reproduced(Box::new(
        ReproducedContractViolation {
            implementation_document: None,
            counterexample: ContractCounterexample {
                obligation,
                violated: claim.clone(),
                bound: true,
                executions: vec![ContractExecution {
                    operation: Some(invocation.anchor),
                    transition: None,
                    subject: (!is_root).then_some(receiver),
                    context: invocation.context,
                    abstract_arguments: None,
                    pre_state: pre.state().clone(),
                    arguments: observations
                        .parameters
                        .into_iter()
                        .map(|(_, value)| value)
                        .collect(),
                    result: observations.result,
                    post_state: post,
                }],
                undefined,
            },
        },
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exec_fixture::Root;
    use filament_exact::{Cancel, CancelCause};
    use fsl_foundation::stop_record::StopCause;

    /// A deadline observed by a key read is a stop of the route, not a
    /// refusal of the contract.
    #[test]
    fn a_cancelled_key_read_is_the_routes_stop() {
        let cancel = Cancel::new();
        let root = Root::with_cancel(&cancel);
        let exec = root.exec();
        cancel.cancel(CancelCause::Deadline);
        let refusal = ImplementationContractRefusal::restore(
            &exec,
            "pre_state",
            ModelRestoreError::Key(ModelKeyError::Cancelled(CancelCause::Deadline)),
        );
        match refusal {
            ImplementationContractRefusal::Stopped(record) => {
                assert_eq!(record.cause, StopCause::Deadline);
            }
            other => panic!("expected a stop, got {other:?}"),
        }
        assert!(matches!(
            poll_route(&exec),
            Err(ImplementationContractRefusal::Stopped(_))
        ));
    }
}
