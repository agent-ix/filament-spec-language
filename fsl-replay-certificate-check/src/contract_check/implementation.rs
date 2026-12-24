// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check the model images of an implementation execution supplied by the Driver.

use filament_exact::Value;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    rows_of, verdict, ClauseEvaluationVerdict, ClauseOutcome, ContractEntryOutcome,
    ContractRootObservation, ModelKeyError, ModelRestoreError, StateClauseEntry, StateRecordShape,
};
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::{NotAStop, StopRecord};
use fsl_foundation::QualifiedName;
use fsl_semantics::model::observation::{AdmissionFailure, AdmittedObservations, SelfKind};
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
    /// A state or value reader refused under its existing limits.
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
        match error {
            // A bound stop met in selection or evaluation is the replay's stop.
            ContractRefusal::Expansion(ExpansionFailure::Stopped(record)) => {
                Self::Stopped(Box::new(record))
            }
            error => Self::Contract(error),
        }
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

impl From<ExpansionFailure> for ImplementationContractRefusal {
    fn from(error: ExpansionFailure) -> Self {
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

    /// A kernel stop of the route: a bound stop is the route's stop record,
    /// any other stop is carried whole as an expansion stop.
    fn stop(exec: &Exec<'_>, stop: Stop) -> Self {
        match exec.stop_record(stop) {
            Ok(record) => Self::Stopped(record),
            Err(NotAStop(stop)) => ExpansionFailure::from_stop(stop).into(),
        }
    }

    fn restore(exec: &Exec<'_>, member: &str, error: ModelRestoreError) -> Self {
        match error {
            ModelRestoreError::Malformed(_) => Self::member(member),
            ModelRestoreError::Key(ModelKeyError::Stopped(stop)) => Self::Stopped(Box::new(stop)),
            other => Self::Restore(Box::new(other)),
        }
    }

    /// An admission failure of the concrete input: a stop is the route's,
    /// a fault is the checker's, and a refusal leaves the operation unread.
    fn admission(exec: &Exec<'_>, failure: AdmissionFailure) -> Self {
        match failure {
            AdmissionFailure::Stopped(stop) => Self::stop(exec, stop),
            AdmissionFailure::Recorded(record) => Self::Stopped(Box::new(record)),
            AdmissionFailure::Fault(fault) => fault.into(),
            AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_) => {
                fault("the-bound-operation-is-admitted").into()
            }
        }
    }
}

/// Evaluate the checked clause on the Driver's actual bound execution
/// (FSpec FR-485 "Replay"), under the caller's route `ctx`. The selected
/// claim and operation are resolved from the checked request, and the model
/// images are read at their checked declaration types.
///
/// # Errors
/// A named input refusal, the original evaluation stop, or a checked fault.
#[implements("FSpec-FR-485-AC-13", "FR-1051-AC-4", "FR-940-AC-34")]
pub fn read_implementation_contract(
    request: &ContractReplayRequest<'_>,
    replay: DriverContractReplay,
    ctx: &mut EvalContext<'_>,
) -> Result<ReadDocument, ImplementationContractRefusal> {
    use crate::certificate::subject::{subject_simulation, SubjectPackage};

    poll_route(ctx.route())?;
    let document = replay.document;
    let (claim, package) = match request.subject.package {
        SubjectPackage::Source { package, .. } => (
            select_contract(package, &request.claim, ctx.route())
                .map_err(|failure| {
                    ImplementationContractRefusal::from(ContractRefusal::Expansion(failure))
                })?
                .map_err(entry::selection)?,
            Some(package),
        ),
        SubjectPackage::Package(owner) => (
            select_package_contract(owner, &request.claim, ctx.route()).map_err(|selected| {
                match selected {
                    Selected::Refused(selection) => entry::selection(selection).into(),
                    Selected::Stopped(stop) => {
                        ImplementationContractRefusal::Stopped(Box::new(stop))
                    }
                    Selected::Failure(failure) => {
                        ImplementationContractRefusal::from(ContractRefusal::Expansion(failure))
                    }
                }
            })?,
            None,
        ),
    };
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

    let concrete = ModelSystem::new(subject_simulation(&request.subject), ctx);
    poll_route(ctx.route())?;
    let concrete = concrete.map_err(|failure| match failure {
        AdmissionFailure::Stopped(stop) => ImplementationContractRefusal::stop(ctx.route(), stop),
        AdmissionFailure::Recorded(record) => {
            ImplementationContractRefusal::Stopped(Box::new(record))
        }
        AdmissionFailure::Refused(_)
        | AdmissionFailure::Incomplete(_)
        | AdmissionFailure::Fault(_) => ContractRefusal::Admission.into(),
    })?;
    let target = ContractTargetData {
        claim,
        package,
        simulation: None,
        concrete: &concrete,
        abstract_system: None,
    };
    let mut reading = read_execution(&target, execution, obligation, ctx)?;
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
    ctx: &EvalContext<'_>,
) -> Result<Invocation, ImplementationContractRefusal> {
    let exec = ctx.route();
    let (declaring, operation) = clause
        .operation
        .as_ref()
        .map(|(declaring, operation)| (declaring, operation.as_str()))
        .or(operation_override)
        .ok_or_else(|| fault("the-bound-clause-has-an-operation"))?;
    let (anchor, bound) = input
        .contract_operation(declaring, operation, ctx.bounds(), ctx.builder())
        .map_err(|failure| ImplementationContractRefusal::admission(exec, failure))?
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
    let mut arguments = Vec::new();
    crate::certificate::exact_ops::growth(&mut arguments, parameters.len(), ctx)
        .map_err(|stop| ImplementationContractRefusal::stop(exec, stop))?;
    for (((name, ty), identity), wire) in
        parameters.iter().zip(&identities).zip(&execution.arguments)
    {
        if &wire.parameter != identity {
            return Err(ImplementationContractRefusal::member(name));
        }
        let value = system
            .contract_value_of(&wire.value, ty, ctx)
            .map_err(|error| ImplementationContractRefusal::restore(exec, name, error))?;
        arguments.push((name.clone(), value));
    }
    let result = match (declaration.result(), execution.result.as_ref()) {
        (Some(ty), Some(value)) => Some(
            system
                .contract_value_of(value, ty, ctx)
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
    (context, receiver): (&DeclarationKey, Option<&Json>),
    member: &'static str,
    record: &Json,
    ctx: &EvalContext<'_>,
) -> Result<ExecutionImage, ImplementationContractRefusal> {
    let exec = ctx.route();
    poll_route(exec)?;
    let read = state_read::read_state_record(record, shape)
        .map_err(|refusal| ImplementationContractRefusal::StateRecord { member, refusal })?;
    poll_route(exec)?;
    let mut bad_field = None;
    let state = system
        .contract_state_of_record_with(&read, context, ctx, |name| {
            bad_field = Some(name.to_owned());
        })
        .map_err(|error| {
            ImplementationContractRefusal::restore(
                exec,
                bad_field.as_deref().unwrap_or(member),
                error,
            )
        })?;
    if shape.populations.is_empty() {
        if receiver.is_some() {
            return Err(ImplementationContractRefusal::member("context_object"));
        }
        let root = system
            .contract_root_observation(&state, context, &read.first_part, ctx, |name| {
                bad_field = Some(name.to_owned());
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
    ctx: &EvalContext<'_>,
) -> Result<fsl_semantics::model::observation::Observation, ImplementationContractRefusal> {
    if let Some(root) = root {
        return Ok(root.into_observation());
    }
    let state = system.observe(state, ctx)?;
    system
        .admitted_state_observation(&state)
        .cloned()
        .ok_or_else(|| fault("the-replay-observes-its-own-state").into())
}

/// The one operation of the clause's context whose anchor is `anchor`, when
/// it is bound.
fn preservation_operation(
    system: &ModelSystem<'_>,
    context: &EffectiveId,
    anchor: &NodeKey,
    ctx: &EvalContext<'_>,
) -> Result<(EffectiveId, String), ImplementationContractRefusal> {
    let exec = ctx.route();
    let input = system.input();
    let mut matched = None;
    let operations = system
        .context_operations(context, ctx)
        .map_err(|stop| ImplementationContractRefusal::stop(exec, stop))?;
    for (declaring, operation) in operations {
        let admitted = input
            .contract_operation(&declaring, &operation, ctx.bounds(), ctx.builder())
            .map_err(|failure| ImplementationContractRefusal::admission(exec, failure))?;
        if let Some((candidate, bound)) = admitted {
            if &candidate == anchor {
                if !bound {
                    return Err(ImplementationContractRefusal::member("operation"));
                }
                if matched.replace((declaring, operation)).is_some() {
                    return Err(ImplementationContractRefusal::member("operation"));
                }
            }
        }
    }
    matched.ok_or_else(|| ImplementationContractRefusal::member("operation"))
}

/// The receiver a population-backed execution names: the object of the
/// context type `context` its `context_object` spells.
fn execution_receiver(
    system: &ModelSystem<'_>,
    receiver: Option<&Json>,
    context: &EffectiveId,
    ctx: &EvalContext<'_>,
) -> Result<ObjectReference, ImplementationContractRefusal> {
    let exec = ctx.route();
    let refused = || ImplementationContractRefusal::member("context_object");
    let value = receiver.ok_or_else(refused)?;
    let object = system
        .contract_reference_of(value, ctx.bounds(), ctx.builder())
        .map_err(|stop| ImplementationContractRefusal::stop(exec, stop))?
        .ok_or_else(refused)?;
    if system
        .conforms(object.object_type(), context, ctx)
        .map_err(|stop| ImplementationContractRefusal::stop(exec, stop))?
    {
        Ok(object)
    } else {
        Err(refused())
    }
}

#[implements("FR-940-AC-34")]
fn read_execution(
    target: &ContractTargetData<'_, '_>,
    execution: &ContractExecutionDocument,
    obligation: ContractObligation,
    ctx: &mut EvalContext<'_>,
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
        Some(preservation_operation(
            system,
            &clause.context,
            &anchor.0,
            ctx,
        )?)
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
        ctx,
    )?;
    let shape = system
        .contract_state_shape(&invocation.context, ctx)
        .map_err(|stop| ImplementationContractRefusal::stop(ctx.route(), stop))?
        .ok_or_else(|| fault("a-context-has-a-state-record-shape"))?;
    let receiver = execution.context_object.as_ref();
    let pre = read_state(
        system,
        &shape,
        (&invocation.context, receiver),
        "pre_state",
        &execution.pre_state,
        ctx,
    )?;
    let post = match execution.post_state.as_ref() {
        Some(record) => Some(read_state(
            system,
            &shape,
            (&invocation.context, receiver),
            "post_state",
            record,
            ctx,
        )?),
        None => None,
    };
    let is_postcondition = obligation == ContractObligation::Postcondition;
    if (is_postcondition || preservation) && post.is_none() {
        return Err(ImplementationContractRefusal::member("post_state"));
    }
    poll_route(ctx.route())?;

    let ExecutionImage { state, root } = pre;
    let receiver = match &root {
        Some(root) => root.receiver().clone(),
        None => execution_receiver(system, receiver, &clause.context, ctx)?,
    };
    let pre = system.pre_state(state, system.declared_anchor());
    let premises = if root.is_some() {
        true
    } else {
        match super::contract_target_premise_outcome(
            target,
            &pre,
            |premise| premise.context == clause.context,
            ctx,
        )? {
            super::ContractPremiseOutcome::Holds => true,
            super::ContractPremiseOutcome::DoesNotHold => false,
            super::ContractPremiseOutcome::Undecided(evaluation) => {
                return Err(ImplementationContractRefusal::EvaluationUndecided(
                    evaluation,
                ));
            }
        }
    };
    poll_route(ctx.route())?;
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
            ctx,
        )? {
            ContractEntryOutcome::Holds => {}
            ContractEntryOutcome::DoesNotHold => {
                poll_route(ctx.route())?;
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
    let pre_observation = observe(system, pre.state(), root, ctx)?;
    let (post, post_observation) = match post {
        Some(ExecutionImage { state, root }) => {
            let observation = observe(system, &state, root, ctx)?;
            (Some(state), Some(observation))
        }
        None => (None, None),
    };
    let self_population = rows_of(system, pre.state(), ctx)?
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
    let name = QualifiedName::unqualified(&clause.name, ctx.bounds(), ctx.builder())
        .map_err(|_| fault("the-selected-clause-has-a-qualified-name"))?;
    let evaluated = input.evaluator.evaluate_clause(
        &name,
        &observations,
        input.types,
        input.session_limits(),
        ctx,
    );
    poll_route(ctx.route())?;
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

    let mut arguments = Vec::new();
    crate::certificate::exact_ops::growth(&mut arguments, observations.parameters.len(), &*ctx)
        .map_err(|stop| ImplementationContractRefusal::stop(ctx.route(), stop))?;
    arguments.extend(observations.parameters.into_iter().map(|(_, value)| value));
    let mut executions = Vec::new();
    crate::certificate::exact_ops::growth(&mut executions, 1, &*ctx)
        .map_err(|stop| ImplementationContractRefusal::stop(ctx.route(), stop))?;
    executions.push(ContractExecution {
        operation: Some(invocation.anchor),
        transition: None,
        subject: (!is_root).then_some(receiver),
        context: invocation.context,
        abstract_arguments: None,
        pre_state: pre.state().clone(),
        arguments,
        result: observations.result,
        post_state: post,
    });
    Ok(ReadDocument::Reproduced(Box::new(
        ReproducedContractViolation {
            implementation_document: None,
            counterexample: ContractCounterexample {
                obligation,
                violated: claim.clone(),
                bound: true,
                executions,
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
            ModelRestoreError::Key(ModelKeyError::Stopped(
                fsl_foundation::stop_record::StopRecord::interruption(CancelCause::Deadline),
            )),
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
