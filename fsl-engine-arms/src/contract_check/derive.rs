// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent operation-contract case derivation (FSpec FR-485).
//!
//! The arm evaluates each declared case and constructs its own evidence.
//! The replay checker reconstructs the recorded application independently.

use filament_checked::key::DeclarationKey;
use filament_exact::{EffectiveId, NodeKey, ObjectReference, Stop, Value, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_engine_kernel::model_check::refinement_kernel::{
    history::initial_history,
    map::{lift_value, map_state},
    read::step_target,
    step::{check_initial, check_step, evaluate_arguments, step_row},
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ClauseOutcome, ContractClause, ContractClauseKind, ContractExecutionSource, ContractStateError,
    DeclaredStates, ModelCheckInput, ModelFinding, ModelSimState, ModelSystem, OperationCases,
    OperationStep,
};
use fsl_eval::simulation::ExpansionFailure;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::node_wire::WireNodeId;
use fsl_package::CheckedPackage;
use fsl_replay_base::certificate::simulation::vocabulary::ConcreteTransition;
use fsl_replay_base::contract_check::vocabulary::{
    CaseVerdict, ContractCase, ContractCaseExt, ContractClaim, ContractCounterexample,
    ContractCounterexampleDocument, ContractCounterexampleTag, ContractExecution,
    ContractExecutionDocument, ContractObligation, ContractRefusal, ContractSubject,
    ContractTargetData, DocumentArgument, DocumentLocus,
};
use fsl_replay_base::outcome::counterexample::CounterexampleWireError;
use fsl_replay_base::proof_result::claim_forms::{ContractCheckUnsupported, ContractForm};
use fsl_replay_base::proof_result::refinement_values::Undetermined;
use fsl_replay_base::refinement::failure::vocabulary::StepVerdict;
use fsl_replay_base::refinement::map::vocabulary::MappingFailure;
use fsl_replay_base::refinement::read::vocabulary::{
    MappingTarget, RefinementRead, RefinementWorldView,
};
use fsl_replay_base::refinement::step::vocabulary::{ConcreteStep, RefinementPosition};
use fsl_replay_certificate_check::contract_check::ContractCheckError;
use fsl_semantics::model::{observation::AdmissionFailure, state::ModelState};
use ix_trace_rs::implements;

/// The step-dependent parts of a [`ContractExecution`]; absent for an initial
/// state.
#[derive(Default)]
struct ExecutionStep {
    transition: Option<ModelTransition>,
    arguments: Vec<Value>,
    result: Option<Value>,
    post: Option<ModelState>,
}

type Target = ContractSubject;

/// The violations, checks and open readings of one case.
#[derive(Default)]
struct Evaluated {
    violations: Vec<ContractCounterexample>,
    checks: usize,
    undecided: bool,
}

/// A clause outcome as a goal reading: `Some(cause)` undefined,
/// `None` refused or not Boolean.
fn undefined_of(outcome: &ClauseOutcome) -> Option<UndefinedCause> {
    outcome.undefined_cause()
}

type GoalReading = Result<Option<Failing>, ()>;
type Failing = (Option<UndefinedCause>, ObjectReference);

/// Producer-owned enumeration and evaluation of a contract claim.
pub struct ContractTarget<'s, 'a>(pub ContractTargetData<'s, 'a>);

impl<'s, 'a> std::ops::Deref for ContractTarget<'s, 'a> {
    type Target = ContractTargetData<'s, 'a>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

fn fault(invariant: &'static str) -> InternalFault {
    InternalFault::new("contract-check", invariant)
}

impl<'s, 'a> ContractTarget<'s, 'a> {
    /// The target of `claim` over `package`'s concrete system.
    ///
    /// # Errors
    ///
    /// A stop of the caller's route, carried, and a fault when `concrete`
    /// was not admitted from `package`.
    #[implements("FSpec-FR-485-AC-2")]
    pub fn new(
        claim: ContractClaim,
        package: &'s CheckedPackage,
        concrete: &'s ModelSystem<'a>,
        abstract_system: Option<&'s ModelSystem<'a>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Result<Self, ContractCheckUnsupported>, ContractCheckError> {
        if !concrete
            .input()
            .source_package()
            .is_some_and(|owner| std::ptr::eq(owner, package))
        {
            return Err(fault("contract-input-owner-is-admitted").into());
        }
        Self::from_input(claim, concrete, abstract_system, ctx)
    }

    /// Derive the target from the concrete system's original source or package input.
    #[implements("FSpec-FR-485-AC-5")]
    #[implements("FR-940-AC-28")]
    pub(crate) fn from_input(
        claim: ContractClaim,
        concrete: &'s ModelSystem<'a>,
        abstract_system: Option<&'s ModelSystem<'a>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Result<Self, ContractCheckUnsupported>, ContractCheckError> {
        if let Some(reason) = super::refusal(&claim) {
            return Ok(Err(reason));
        }
        match &claim.target {
            ContractSubject::Invariant { context, .. } => {
                for (declaring, name) in
                    concrete.context_operations(context, ctx).map_err(stopped)?
                {
                    if concrete
                        .input()
                        .contract_operation(&declaring, &name, ctx.bounds(), ctx.builder())
                        .map_err(admission)?
                        .is_some_and(|(_, bound)| bound)
                    {
                        return Ok(Err(ContractCheckUnsupported::NoImplementationEngine));
                    }
                }
            }
            ContractSubject::Simulation { .. } => {
                return Err(fault("simulation-uses-typed-input-constructor").into());
            }
            _ => {}
        }
        Ok(Ok(Self(ContractTargetData {
            claim,
            package: concrete.input().source_package(),
            simulation: None,
            concrete,
            abstract_system,
        })))
    }

    /// The FR-286 wire spelling of `counterexample`.
    ///
    /// # Errors
    ///
    /// [`CounterexampleWireError`] when the document has no spelling.
    pub fn wire(
        &self,
        counterexample: &ContractCounterexample,
        ctx: &EvalContext<'_>,
    ) -> Result<serde_json::Value, CounterexampleWireError> {
        serde_json::to_value(self.document(counterexample, ctx)?)
            .map_err(|_| CounterexampleWireError::Unspelled("contract counterexample"))
    }

    /// `counterexample` as its FSpec FR-485 document.
    ///
    /// # Errors
    ///
    /// [`CounterexampleWireError`] when a node, state or value has no
    /// encoding.
    #[implements("FR-940-AC-28")]
    pub fn document(
        &self,
        counterexample: &ContractCounterexample,
        ctx: &EvalContext<'_>,
    ) -> Result<ContractCounterexampleDocument, CounterexampleWireError> {
        contract_target_document(&self.0, counterexample, ctx)
    }

    /// The claim's contract form.
    pub fn form(&self) -> ContractForm {
        self.claim.form
    }

    /// The claim's `{node, occurrence}`.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.claim.claim
    }

    /// The initial-state cases the claim reads: none unless it is an
    /// invariant or a simulation's initial row.
    ///
    /// # Errors
    ///
    /// The [`ExpansionFailure`] that stopped building the initial states.
    #[implements("FSpec-FR-485-AC-2")]
    pub fn initial_cases(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<impl Iterator<Item = ContractCase> + 's, ExpansionFailure> {
        let reads = match &self.claim.target {
            ContractSubject::Invariant { .. } => true,
            ContractSubject::Simulation { row, .. } => row.is_none(),
            _ => false,
        };
        let concrete: &'s ModelSystem<'a> = self.0.concrete;
        let states: &'s [ModelSimState] = if reads {
            concrete.initial_states(ctx)?
        } else {
            &[]
        };
        Ok(states
            .iter()
            .enumerate()
            .map(|(index, state)| ContractCase::Initial(index, state.clone())))
    }

    /// The declared pre-states the claim reads, built one at a time under
    /// the caller's route; `None` for a simulation's initial row.
    ///
    /// # Errors
    ///
    /// [`ContractRefusal::Unsupported`] when a declared field has no finite
    /// enumeration; a stop of the route before the enumeration began is
    /// carried as [`ContractRefusal::Expansion`].
    #[implements("FSpec-FR-485-AC-2")]
    pub fn declared_cases(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<DeclaredStates<'s, 'a>>, ContractRefusal> {
        if matches!(
            self.claim.target,
            ContractSubject::Simulation { row: None, .. }
        ) {
            return Ok(None);
        }
        let form = self.form();
        self.concrete
            .declared_states(ctx)
            .map(Some)
            .map_err(|refusal| {
                use fsl_eval::simulation::model::DeclaredStatesRefusal as Refusal;
                let reason = match refusal {
                    Refusal::Relationship => ContractCheckUnsupported::RelationshipState,
                    Refusal::ClockMember => ContractCheckUnsupported::ClockMember,
                    Refusal::Field { .. } => ContractCheckUnsupported::FieldDomain,
                    Refusal::Stopped(stop) => return ContractRefusal::Expansion(stop),
                };
                ContractRefusal::Unsupported(form, reason)
            })
    }

    /// The verdict at `case`. A stop of the route is the case's
    /// [`CaseVerdict::Stopped`], never a verdict about the claim.
    ///
    /// # Errors
    ///
    /// A broken invariant of the evaluator.
    #[implements("FSpec-FR-485-AC-2")]
    pub fn evaluate(
        &self,
        case: &ContractCase,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CaseVerdict, InternalFault> {
        match evaluate_contract_case(&self.0, case, ctx) {
            Ok(verdict) => Ok(verdict),
            Err(ContractCheckError::Expansion(stop))
                if stop.allocation_requested().is_none() && stop.is_internal_failure() =>
            {
                Err(fault("contract-evaluation-invariant"))
            }
            Err(ContractCheckError::Expansion(stop)) => Ok(CaseVerdict::Stopped(stop)),
            Err(ContractCheckError::Fault(fault)) => Err(fault),
        }
    }
}

/// Spell a producer witness using the operation's admitted argument identities
/// and the state populations the claim reads.
#[implements("FSpec-FR-485-AC-15")]
#[implements("FSpec-FR-485-AC-16")]
#[implements("FSpec-FR-485-AC-20")]
#[implements("FSpec-FR-485-AC-21")]
fn contract_target_document(
    target: &ContractTargetData<'_, '_>,
    counterexample: &ContractCounterexample,
    ctx: &EvalContext<'_>,
) -> Result<ContractCounterexampleDocument, CounterexampleWireError> {
    use CounterexampleWireError::Unspelled;
    let value = |value: &Value| {
        let encoded = match (target.package, target.simulation) {
            (Some(package), _) => {
                let scope = package.checked().scope();
                fsl_eval::simulation::model::typed_value_json(
                    value,
                    scope.types(),
                    scope.variant_types(),
                    scope.enums(),
                )
            }
            (None, Some(simulation)) => {
                let input = match simulation.world.member_view() {
                    RefinementWorldView::Source(package) => ModelCheckInput::source(package),
                    RefinementWorldView::Package(input) => input.input(),
                };
                fsl_eval::simulation::model::typed_value_json(
                    value,
                    input.types,
                    input.variant_types,
                    input.enums,
                )
            }
            (None, None) => {
                let input = target.concrete.input();
                input.enum_members.and_then(|members| {
                    fsl_eval::simulation::model::typed_value_json_with_enum_members(
                        value,
                        input.types,
                        input.variant_types,
                        members,
                    )
                })
            }
        };
        encoded.ok_or(Unspelled("contract value"))
    };
    // FR-485-AC-20: the cross-model refusal follows what the item reads.
    let reads = target
        .concrete
        .contract_item_reads(&target.claim.claim, ctx)
        .map_err(|error| match error {
            ContractStateError::Stopped(stop) => CounterexampleWireError::Stopped(stop),
            _ => Unspelled("contract item reads"),
        })?;
    let executions = counterexample
        .executions
        .iter()
        .map(|execution| {
            // FR-485-AC-21: a `simulation-step` execution always records its
            // abstract arguments; one whose row has none is not written
            // without the member.
            if counterexample.obligation == ContractObligation::SimulationStep
                && execution.abstract_arguments.is_none()
            {
                return Err(Unspelled("contract abstract arguments"));
            }
            let parameters = contract_target_parameters(target, execution)?;
            if parameters.len() != execution.arguments.len() {
                return Err(Unspelled("contract argument"));
            }
            let arguments = parameters
                .into_iter()
                .zip(&execution.arguments)
                .map(|(parameter, argument)| Ok((parameter, value(argument)?)))
                .collect::<Result<Vec<_>, CounterexampleWireError>>()?;
            let abstract_arguments = execution
                .abstract_arguments
                .as_ref()
                .map(|(operation, values)| {
                    let parameters = target
                        .abstract_system
                        .and_then(|system| system.operation_key_parameters(operation))
                        .ok_or(Unspelled("contract abstract parameter"))?;
                    if parameters.len() != values.len() {
                        return Err(Unspelled("contract abstract argument"));
                    }
                    parameters
                        .into_iter()
                        .zip(values)
                        .map(|(parameter, argument)| Ok((parameter, value(argument)?)))
                        .collect::<Result<Vec<_>, CounterexampleWireError>>()
                })
                .transpose()?;
            // The one assembly of an execution, shared with the
            // model-based test's evidence.
            let parts = target
                .concrete
                .contract_execution(
                    ContractExecutionSource {
                        context: &execution.context,
                        receiver: execution.subject.as_ref(),
                        pre_state: &execution.pre_state,
                        post_state: execution.post_state.as_ref(),
                        arguments,
                        result: execution.result.as_ref().map(value).transpose()?,
                        abstract_arguments,
                        reads: &reads,
                    },
                    ctx,
                )
                .map_err(|error| match error {
                    ContractStateError::OtherModel { context, others } => {
                        CounterexampleWireError::CrossModelState {
                            models: std::iter::once(context).chain(others).collect(),
                        }
                    }
                    ContractStateError::Unspelled => Unspelled("contract state"),
                    ContractStateError::Allocation { requested_bytes } => {
                        CounterexampleWireError::KernelFailure(filament_exact::NotAStop(
                            filament_exact::Stop::Physical(
                                filament_exact::PhysicalStop::Allocation { requested_bytes },
                            ),
                        ))
                    }
                    ContractStateError::Stopped(stop) => CounterexampleWireError::Stopped(stop),
                })?;
            let document_arguments = |arguments: Vec<(String, serde_json::Value)>| {
                arguments
                    .into_iter()
                    .map(|(parameter, value)| DocumentArgument { parameter, value })
                    .collect::<Vec<_>>()
            };
            Ok(ContractExecutionDocument {
                operation: execution.operation.clone().map(WireNodeId),
                context_object: parts.context_object,
                pre_state: parts.pre_state,
                arguments: document_arguments(parts.arguments),
                result: parts.result,
                post_state: parts.post_state,
                concrete: None,
                abstract_arguments: parts.abstract_arguments.map(document_arguments),
            })
        })
        .collect::<Result<Vec<_>, CounterexampleWireError>>()?;
    let violated = &counterexample.violated;
    Ok(ContractCounterexampleDocument {
        kind: ContractCounterexampleTag::ContractCounterexample,
        obligation: counterexample.obligation,
        violated: DocumentLocus::new(violated.node(), violated.origin()),
        bound: counterexample.bound,
        executions,
    })
}

/// The declaration identity text of each parameter of the operation
/// `execution` applied; empty with no transition.
#[implements("FSpec-FR-485-AC-10")]
fn contract_target_parameters(
    target: &ContractTargetData<'_, '_>,
    execution: &ContractExecution,
) -> Result<Vec<String>, CounterexampleWireError> {
    let Some(transition) = &execution.transition else {
        return Ok(Vec::new());
    };
    target
        .concrete
        .operations()
        .into_iter()
        .find(|(_, _, text)| *text == transition.operation())
        .and_then(|(declaring, name, _)| {
            target
                .concrete
                .operation_parameter_identities(&declaring, name)
        })
        .ok_or(CounterexampleWireError::Unspelled("contract parameter"))
}

/// The producer's verdict at `case`: every application of the claim's
/// operations is evaluated, none is recorded, and the first violation found
/// is the case's (FSpec FR-485).
///
/// # Errors
///
/// A stop of the route, carried as [`ContractCheckError::Expansion`], and a
/// broken evaluator invariant as [`ContractCheckError::Fault`].
#[implements("FSpec-FR-485-AC-2")]
fn evaluate_contract_case(
    target: &ContractTargetData<'_, '_>,
    case: &ContractCase,
    ctx: &mut EvalContext<'_>,
) -> Result<CaseVerdict, ContractCheckError> {
    let Evaluated {
        violations,
        checks,
        undecided,
    } = contract_target_violations(target, case, ctx)?;
    Ok(match violations.into_iter().next() {
        Some(violation) => CaseVerdict::Violated(Box::new(violation)),
        None if undecided => CaseVerdict::Undecided,
        None if checks == 0 => CaseVerdict::Inapplicable,
        None => CaseVerdict::Holds,
    })
}

/// Read every application of the claim at this producer-selected case.
fn contract_target_violations(
    target: &ContractTargetData<'_, '_>,
    case: &ContractCase,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluated, ContractCheckError> {
    match &target.claim.target {
        Target::Invariant { clause, context } => {
            contract_target_invariant(target, case, (clause.clone(), context.clone()), ctx)
        }
        Target::Precondition { clause, context } => contract_target_precondition(
            target,
            case.state(),
            (clause.clone(), context.clone()),
            ctx,
        ),
        Target::Postcondition {
            clause,
            context,
            operation,
        } => contract_target_postcondition(
            target,
            case.state(),
            (clause.clone(), context.clone()),
            operation,
            ctx,
        ),
        Target::Frame | Target::NotStepSimulable | Target::StepRelation => Err(
            ContractCheckError::Fault(fault("an-unsupported-item-is-not-evaluated")),
        ),
        Target::Simulation { row } => {
            let refinement = target
                .simulation
                .ok_or_else(|| ContractCheckError::Fault(fault("simulation-input-exists")))?
                .refinement;
            match (row, case) {
                (None, ContractCase::Initial(index, state)) => {
                    contract_target_simulation_initial(target, refinement, *index, state, ctx)
                }
                (Some(source), ContractCase::Declared(state)) => {
                    contract_target_simulation_step(target, refinement, *source, state, ctx)
                }
                _ => Ok(Evaluated::default()),
            }
        }
    }
}

/// The `state`/`operation_anchor` node of the operation `name` that
/// `declaring` declares, from the concrete system's admitted input.
///
/// # Errors
///
/// A stop of the route, carried, and a fault when the admitted input
/// refuses the operation.
#[implements("FR-940-AC-28")]
fn contract_target_anchor_of(
    target: &ContractTargetData<'_, '_>,
    declaring: &EffectiveId,
    name: &str,
    ctx: &EvalContext<'_>,
) -> Result<Option<NodeKey>, ContractCheckError> {
    Ok(target
        .concrete
        .input()
        .contract_operation(declaring, name, ctx.bounds(), ctx.builder())
        .map_err(admission)?
        .map(|(anchor, _)| anchor))
}

fn contract_target_clause(
    target: &ContractTargetData<'_, '_>,
    identity: NodeKey,
) -> Result<ContractClause, ContractCheckError> {
    target
        .concrete
        .contract_clauses()
        .into_iter()
        .find(|clause| clause.identity == identity)
        .ok_or_else(|| ContractCheckError::Fault(fault("the-claim-clause-is-evaluated")))
}

/// FSpec FR-485 "Common premises" 1 and 3 at `state`: every unit bound
/// holds and every invariant whose context `holds_for` admits holds.
/// `Ok(Some(false))` when one is false or undefined, `Ok(None)` when one
/// decided nothing else.
#[implements("FSpec-FR-485-AC-2")]
#[implements("FSpec-FR-485-AC-4")]
fn contract_target_premises(
    target: &ContractTargetData<'_, '_>,
    state: &ModelSimState,
    holds_for: impl Fn(&ContractClause) -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<bool>, ContractCheckError> {
    let clauses = target.concrete.contract_clauses();
    let mut undecided = false;
    for finding in target.concrete.invariant_findings_at(state, ctx)? {
        let (name, outcome) = match &finding {
            ModelFinding::InvariantViolated { clause, .. } => (clause, None),
            ModelFinding::InvariantUndetermined {
                clause, evaluation, ..
            } => (clause, Some(evaluation)),
            _ => continue,
        };
        if clauses
            .iter()
            .find(|clause| &clause.name == name)
            .is_some_and(|clause| !holds_for(clause))
        {
            continue;
        }
        match outcome {
            None => return Ok(Some(false)),
            Some(outcome) if undefined_of(outcome).is_some() => return Ok(Some(false)),
            Some(_) => undecided = true,
        }
    }
    Ok((!undecided).then_some(true))
}

fn contract_target_context_key(
    target: &ContractTargetData<'_, '_>,
    context: &EffectiveId,
) -> Result<DeclarationKey, ContractCheckError> {
    target
        .concrete
        .declaration_key_of_type(context)
        .ok_or_else(|| ContractCheckError::Fault(fault("a-context-type-has-a-declaration-key")))
}

#[implements("FSpec-FR-485-AC-10")]
#[implements("FR-940-AC-28")]
fn contract_target_execution(
    target: &ContractTargetData<'_, '_>,
    (context, operation): (DeclarationKey, Option<(EffectiveId, &str)>),
    pre: &ModelSimState,
    step: ExecutionStep,
    ctx: &EvalContext<'_>,
) -> Result<ContractExecution, ContractCheckError> {
    let operation = match operation {
        Some((declaring, name)) => contract_target_anchor_of(target, &declaring, name, ctx)?,
        None => None,
    };
    contract_target_execution_anchor(context, operation, pre, step, ctx)
}

#[implements("FSpec-FR-485-AC-10")]
fn contract_target_execution_anchor(
    context: DeclarationKey,
    operation: Option<NodeKey>,
    pre: &ModelSimState,
    step: ExecutionStep,
    ctx: &EvalContext<'_>,
) -> Result<ContractExecution, ContractCheckError> {
    let ExecutionStep {
        transition,
        arguments,
        result,
        post,
    } = step;
    let subject = match transition.as_ref() {
        Some(transition) => {
            ModelSystem::transition_receiver(transition, ctx.bounds(), ctx.builder())
                .map_err(stopped)?
        }
        None => None,
    };
    Ok(ContractExecution {
        subject,
        context,
        abstract_arguments: None,
        operation,
        transition,
        pre_state: pre.state().clone(),
        arguments,
        result,
        post_state: post,
    })
}

#[implements("FSpec-FR-485-AC-10")]
fn contract_target_violation(
    target: &ContractTargetData<'_, '_>,
    obligation: ContractObligation,
    execution: ContractExecution,
    undefined: Option<UndefinedCause>,
    ctx: &EvalContext<'_>,
) -> Result<ContractCounterexample, ContractCheckError> {
    let mut executions = Vec::new();
    growth(&mut executions, 1, ctx).map_err(stopped)?;
    executions.push(execution);
    Ok(ContractCounterexample {
        obligation,
        violated: target.claim.claim.clone(),
        bound: false,
        executions,
        undefined,
    })
}

/// The invariant `name`'s reading at `state` over every object of its
/// context: `Ok(Some((None, object)))` false for `object`,
/// `Ok(Some((Some(cause), object)))` undefined for it, `Ok(None)` true,
/// `Err(())` decided nothing.
fn contract_target_goal(
    target: &ContractTargetData<'_, '_>,
    state: &ModelSimState,
    name: &str,
    ctx: &mut EvalContext<'_>,
) -> Result<GoalReading, ContractCheckError> {
    Ok(contract_target_goals(target, state, name, ctx)?.map(|failing| failing.into_iter().next()))
}

/// The invariant `name`'s reading at every object of its context at
/// `state`: each object it is false (`None`) or undefined for, in the
/// order the evaluator finds them; `Err(())` when it fails for none and
/// decided nothing at one.
#[implements("FSpec-FR-485-AC-2")]
fn contract_target_goals(
    target: &ContractTargetData<'_, '_>,
    state: &ModelSimState,
    name: &str,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<Vec<Failing>, ()>, ContractCheckError> {
    let mut open = false;
    let mut failing = Vec::new();
    for finding in target.concrete.invariant_findings_at(state, ctx)? {
        let found = match finding {
            ModelFinding::InvariantViolated {
                clause,
                self_object,
                ..
            } if clause == name => (None, self_object),
            ModelFinding::InvariantUndetermined {
                clause,
                self_object,
                evaluation,
                ..
            } if clause == name => match undefined_of(&evaluation) {
                Some(cause) => (Some(cause), self_object),
                None => {
                    open = true;
                    continue;
                }
            },
            _ => continue,
        };
        growth(&mut failing, 1, ctx).map_err(stopped)?;
        failing.push(found);
    }
    Ok(if failing.is_empty() && open {
        Err(())
    } else {
        Ok(failing)
    })
}

/// Record `violation` in `evaluated`, its storage admitted first.
fn record_violation(
    evaluated: &mut Evaluated,
    violation: ContractCounterexample,
    ctx: &EvalContext<'_>,
) -> Result<(), ContractCheckError> {
    growth(&mut evaluated.violations, 1, ctx).map_err(stopped)?;
    evaluated.violations.push(violation);
    Ok(())
}

#[implements("FSpec-FR-485-AC-2")]
#[implements("FSpec-FR-485-AC-3")]
fn contract_target_invariant(
    target: &ContractTargetData<'_, '_>,
    case: &ContractCase,
    (clause, context): (NodeKey, EffectiveId),
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluated, ContractCheckError> {
    let name = contract_target_clause(target, clause)?.name;
    let mut evaluated = Evaluated::default();
    match case {
        ContractCase::Initial(_, state) => {
            evaluated.checks = 1;
            // One violation per object the clause fails at: the arm
            // reports the first, and a replay evaluates the obligation
            // at the object the counterexample names (FR-485-AC-18).
            match contract_target_goals(target, state, &name, ctx)? {
                Ok(failing) => {
                    for (undefined, object) in failing {
                        let mut execution = contract_target_execution(
                            target,
                            (contract_target_context_key(target, &context)?, None),
                            state,
                            ExecutionStep::default(),
                            ctx,
                        )?;
                        execution.subject = Some(object);
                        let violation = contract_target_violation(
                            target,
                            ContractObligation::InitialState,
                            execution,
                            undefined,
                            ctx,
                        )?;
                        record_violation(&mut evaluated, violation, ctx)?;
                    }
                }
                Err(()) => evaluated.undecided = true,
            }
        }
        ContractCase::Declared(state) => {
            match contract_target_premises(
                target,
                state,
                |premise| premise.context == context,
                ctx,
            )? {
                Some(true) => {}
                Some(false) => return Ok(evaluated),
                None => {
                    evaluated.undecided = true;
                    return Ok(evaluated);
                }
            }
            let operations = target
                .concrete
                .context_operations(&context, ctx)
                .map_err(stopped)?;
            for (declaring, operation) in operations {
                contract_target_anchor_of(target, &declaring, &operation, ctx)?;
                let cases = target.concrete.operation_cases(
                    state,
                    declaring.clone(),
                    &operation,
                    context.clone(),
                    &|_| true,
                    ctx,
                )?;
                open_contracts(&cases, &mut evaluated);
                for step in cases.steps {
                    evaluated.checks += 1;
                    match contract_target_goal(target, &step.post, &name, ctx)? {
                        Ok(None) => {}
                        Ok(Some((undefined, _))) => {
                            let execution = contract_target_execution(
                                target,
                                (
                                    contract_target_context_key(target, &context)?,
                                    Some((declaring.clone(), &operation)),
                                ),
                                state,
                                ExecutionStep {
                                    transition: Some(step.transition),
                                    arguments: step.arguments,
                                    result: step.result,
                                    post: Some(step.post.state().clone()),
                                },
                                ctx,
                            )?;
                            let violation = contract_target_violation(
                                target,
                                ContractObligation::Preservation,
                                execution,
                                undefined,
                                ctx,
                            )?;
                            record_violation(&mut evaluated, violation, ctx)?;
                        }
                        Err(()) => evaluated.undecided = true,
                    }
                }
            }
        }
    }
    Ok(evaluated)
}

fn contract_target_precondition(
    target: &ContractTargetData<'_, '_>,
    state: &ModelSimState,
    (clause, context): (NodeKey, EffectiveId),
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluated, ContractCheckError> {
    let mut evaluated = Evaluated::default();
    match contract_target_premises(target, state, |premise| premise.context == context, ctx)? {
        Some(true) => {}
        Some(false) => return Ok(evaluated),
        None => {
            evaluated.undecided = true;
            return Ok(evaluated);
        }
    }
    let operation = contract_target_clause(target, clause.clone())?.operation;
    let cases = target.concrete.precondition_cases(state, clause, ctx)?;
    for case in cases {
        evaluated.checks += 1;
        let Some(outcome) = case.undecided else {
            continue;
        };
        match undefined_of(&outcome) {
            Some(cause) => {
                let execution = contract_target_execution(
                    target,
                    (
                        contract_target_context_key(target, &context)?,
                        operation
                            .as_ref()
                            .map(|(declaring, name)| (declaring.clone(), name.as_str())),
                    ),
                    state,
                    ExecutionStep {
                        transition: Some(case.transition),
                        arguments: case.arguments,
                        ..ExecutionStep::default()
                    },
                    ctx,
                )?;
                let violation = contract_target_violation(
                    target,
                    ContractObligation::Definedness,
                    execution,
                    Some(cause),
                    ctx,
                )?;
                record_violation(&mut evaluated, violation, ctx)?;
            }
            None => evaluated.undecided = true,
        }
    }
    Ok(evaluated)
}

#[implements("FSpec-FR-485-AC-4")]
fn contract_target_postcondition(
    target: &ContractTargetData<'_, '_>,
    state: &ModelSimState,
    (clause, context): (NodeKey, EffectiveId),
    (declaring, operation): &(EffectiveId, String),
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluated, ContractCheckError> {
    let mut evaluated = Evaluated::default();
    match contract_target_premises(target, state, |premise| premise.context == context, ctx)? {
        Some(true) => {}
        Some(false) => return Ok(evaluated),
        None => {
            evaluated.undecided = true;
            return Ok(evaluated);
        }
    }
    let name = contract_target_clause(target, clause.clone())?.name;
    let clauses = target.concrete.contract_clauses();
    let select = |identity: NodeKey| {
        identity == clause
            || clauses.iter().any(|known| {
                known.identity == identity && known.kind == ContractClauseKind::Precondition
            })
    };
    contract_target_anchor_of(target, declaring, operation, ctx)?;
    let cases = target.concrete.operation_cases(
        state,
        declaring.clone(),
        operation,
        context.clone(),
        &select,
        ctx,
    )?;
    evaluated.checks = cases.enabled;
    for contract in cases.undecided {
        let undefined = undefined_of(&contract.evaluation);
        match (contract.clause == name, contract.post, undefined) {
            (true, Some((post, result)), Some(cause)) => {
                let execution = contract_target_execution(
                    target,
                    (
                        contract_target_context_key(target, &context)?,
                        Some((declaring.clone(), operation)),
                    ),
                    state,
                    ExecutionStep {
                        transition: Some(contract.transition),
                        arguments: contract.arguments,
                        result,
                        post: Some(post),
                    },
                    ctx,
                )?;
                let violation = contract_target_violation(
                    target,
                    ContractObligation::Definedness,
                    execution,
                    Some(cause),
                    ctx,
                )?;
                record_violation(&mut evaluated, violation, ctx)?;
            }
            // An undefined precondition is a premise that does not hold.
            (_, _, Some(_)) => {}
            (_, _, None) => evaluated.undecided = true,
        }
    }
    Ok(evaluated)
}

fn contract_target_systems<'s, 'a>(
    target: &ContractTargetData<'s, 'a>,
) -> Result<&'s ModelSystem<'a>, ContractCheckError> {
    target.abstract_system.ok_or_else(|| {
        ContractCheckError::Fault(fault("a-simulation-item-has-its-abstract-system"))
    })
}

#[implements("FSpec-FR-485-AC-16")]
#[implements("FSpec-FR-485-AC-9")]
fn contract_target_simulation_initial(
    target: &ContractTargetData<'_, '_>,
    refinement: &dyn RefinementRead,
    index: usize,
    state: &ModelSimState,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluated, ContractCheckError> {
    let abstract_system = contract_target_systems(target)?;
    let mut evaluated = Evaluated::default();
    match contract_target_premises(target, state, |_| true, ctx)? {
        Some(true) => {}
        Some(false) => return Ok(evaluated),
        None => {
            evaluated.undecided = true;
            return Ok(evaluated);
        }
    }
    evaluated.checks = 1;
    let initial_context = target
        .concrete
        .simulation_initial_context()
        .ok_or_else(|| ContractCheckError::Fault(fault("a-simulation-initial-has-a-context")))?;
    let verdict = check_initial(
        refinement,
        target.concrete,
        abstract_system,
        index,
        state.state(),
        ctx,
    );
    contract_target_judge(
        target,
        verdict,
        ContractObligation::SimulationInitial,
        |ctx| {
            contract_target_execution(
                target,
                (initial_context, None),
                state,
                ExecutionStep::default(),
                ctx,
            )
        },
        (&mut evaluated, ctx),
    )?;
    Ok(evaluated)
}

/// The concrete step `step` of `transition` to `post`, at position 1.
fn concrete_step<'s>(
    transition: &'s ConcreteTransition,
    post: &'s ModelSimState,
) -> ConcreteStep<'s> {
    ConcreteStep {
        position: 1,
        transition: Some(transition),
        post,
    }
}

#[implements("FSpec-FR-485-AC-21")]
#[implements("FSpec-FR-485-AC-9")]
fn contract_target_simulation_step(
    target: &ContractTargetData<'_, '_>,
    refinement: &dyn RefinementRead,
    source: usize,
    state: &ModelSimState,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluated, ContractCheckError> {
    let abstract_system = contract_target_systems(target)?;
    let mut evaluated = Evaluated::default();
    let operation = target
        .simulation
        .and_then(|simulation| simulation.operations.get(source).cloned().flatten())
        .ok_or_else(|| ContractCheckError::Fault(fault("a-simulation-row-is-an-operation-row")))?;
    match contract_target_premises(target, state, |_| true, ctx)? {
        Some(true) => {}
        Some(false) => return Ok(evaluated),
        None => {
            evaluated.undecided = true;
            return Ok(evaluated);
        }
    }
    let cases = target.concrete.operation_cases(
        state,
        operation.declaring.clone(),
        &operation.name,
        operation.declaring.clone(),
        &|_| true,
        ctx,
    )?;
    open_contracts(&cases, &mut evaluated);
    let mut steps = cases.steps.into_iter();
    let Some(first) = steps.next() else {
        return Ok(evaluated);
    };
    let context = contract_target_context_key(target, &operation.declaring)?;
    let history =
        initial_history(refinement, target.concrete, state.state(), ctx).map_err(stopped)?;
    let mapped = map_state(
        refinement,
        target.concrete,
        abstract_system,
        state.state(),
        &history,
        ctx,
    )?;
    let position = match mapped {
        Ok(mapped) => {
            let mut abstract_states = Vec::new();
            let mut candidate_clock_blocks = Vec::new();
            growth(&mut abstract_states, 1, ctx)
                .and_then(|()| growth(&mut candidate_clock_blocks, 1, ctx))
                .map_err(stopped)?;
            abstract_states.push(mapped.visible);
            candidate_clock_blocks.push(0);
            RefinementPosition {
                concrete_protocol: None,
                concrete: state.state().clone(),
                history,
                abstract_states,
                candidate_clock_blocks,
                abstract_protocol_states: Vec::new(),
            }
        }
        Err(failure) => {
            evaluated.checks += 1;
            let undefined = match failure {
                MappingFailure::Undefined { cause, .. } => Some(*cause),
                MappingFailure::Undetermined(_) => None,
                MappingFailure::WrongSystem(_) | MappingFailure::Fault(_) => {
                    return Err(ContractCheckError::Fault(fault(
                        "the-refinements-own-systems-map",
                    )));
                }
            };
            let unmapped = RefinementPosition {
                concrete_protocol: None,
                concrete: state.state().clone(),
                history,
                abstract_states: Vec::new(),
                candidate_clock_blocks: Vec::new(),
                abstract_protocol_states: Vec::new(),
            };
            let transition = ConcreteTransition::Model(first.transition.clone());
            let abstract_arguments = abstract_step_arguments(
                refinement,
                (target.concrete, abstract_system),
                &unmapped,
                &concrete_step(&transition, &first.post),
                ctx,
            )?;
            let OperationStepParts {
                transition,
                arguments,
                result,
                post,
            } = OperationStepParts::from(first);
            let mut execution = contract_target_execution_anchor(
                context,
                Some(operation.anchor.clone()),
                state,
                ExecutionStep {
                    transition: Some(transition),
                    arguments,
                    result,
                    post: Some(post),
                },
                ctx,
            )?;
            execution.abstract_arguments = abstract_arguments;
            let violation = contract_target_violation(
                target,
                ContractObligation::SimulationStep,
                execution,
                undefined,
                ctx,
            )?;
            record_violation(&mut evaluated, violation, ctx)?;
            return Ok(evaluated);
        }
    };
    for step in std::iter::once(first).chain(steps) {
        evaluated.checks += 1;
        let transition = ConcreteTransition::Model(step.transition.clone());
        let abstract_arguments = abstract_step_arguments(
            refinement,
            (target.concrete, abstract_system),
            &position,
            &concrete_step(&transition, &step.post),
            ctx,
        )?;
        let verdict = check_step(
            refinement,
            target.concrete,
            abstract_system,
            &position,
            &concrete_step(&transition, &step.post),
            ctx,
        )
        .verdict;
        let OperationStepParts {
            transition,
            arguments,
            result,
            post,
        } = OperationStepParts::from(step);
        contract_target_judge(
            target,
            verdict,
            ContractObligation::SimulationStep,
            |ctx| {
                let mut execution = contract_target_execution_anchor(
                    context.clone(),
                    Some(operation.anchor.clone()),
                    state,
                    ExecutionStep {
                        transition: Some(transition),
                        arguments,
                        result,
                        post: Some(post),
                    },
                    ctx,
                )?;
                execution.abstract_arguments = abstract_arguments;
                Ok(execution)
            },
            (&mut evaluated, ctx),
        )?;
    }
    Ok(evaluated)
}

/// Record what a refinement step verdict says about the rule (FSpec
/// FR-485 "Simulation": a violation is `refuted`, never `inconclusive`;
/// a row that is undefined or undetermined is a violation). A carried stop
/// stays the stop.
#[implements("FSpec-FR-485-AC-9")]
fn contract_target_judge(
    target: &ContractTargetData<'_, '_>,
    verdict: StepVerdict,
    obligation: ContractObligation,
    execution: impl FnOnce(&EvalContext<'_>) -> Result<ContractExecution, ContractCheckError>,
    (evaluated, ctx): (&mut Evaluated, &EvalContext<'_>),
) -> Result<(), ContractCheckError> {
    let undefined = match verdict {
        StepVerdict::Passes { .. } => return Ok(()),
        StepVerdict::Fails(_) | StepVerdict::Undetermined(Undetermined::Mapping(_)) => None,
        StepVerdict::Undefined(undefined) => Some(undefined.cause),
        StepVerdict::Undetermined(Undetermined::UndecidedSuccessor)
        | StepVerdict::Undetermined(Undetermined::ProtocolAssumptionNotEstablished(_))
        | StepVerdict::ProtocolContractUndetermined { .. } => {
            evaluated.undecided = true;
            return Ok(());
        }
        StepVerdict::NativeConstruction(stop) => return Err(ContractCheckError::Expansion(stop)),
        StepVerdict::Stopped(stop) => {
            return Err(ContractCheckError::Expansion(ExpansionFailure::Stopped(
                stop,
            )));
        }
        StepVerdict::Fault(fault) => return Err(ContractCheckError::Fault(fault)),
    };
    let violation = contract_target_violation(target, obligation, execution(ctx)?, undefined, ctx)?;
    record_violation(evaluated, violation, ctx)
}

/// The parts of an operation step a counterexample keeps.
struct OperationStepParts {
    transition: ModelTransition,
    arguments: Vec<Value>,
    result: Option<Value>,
    post: ModelState,
}

impl From<OperationStep> for OperationStepParts {
    fn from(step: OperationStep) -> Self {
        Self {
            transition: step.transition,
            arguments: step.arguments,
            result: step.result,
            post: step.post.state().clone(),
        }
    }
}

/// A contract clause of `cases` that decided no Boolean for another reason
/// than undefinedness leaves the premise open.
fn open_contracts(cases: &OperationCases, evaluated: &mut Evaluated) {
    if cases
        .undecided
        .iter()
        .any(|contract| undefined_of(&contract.evaluation).is_none())
    {
        evaluated.undecided = true;
    }
}

/// FSpec FR-485 "Counterexample": the abstract operation's arguments of the
/// step row that maps `step`, in the abstract operation's parameter order,
/// as the row's argument expressions take them at the concrete pre-state. A
/// `_` argument is recorded and never quantified over: it takes the first
/// value of its parameter's domain over the objects of the abstract
/// pre-state. When that pre-state is empty because the first concrete state
/// does not map, its objects are lifted by key through the refinement object
/// row selected by the parameter's declared type. `None` when the row applies
/// no abstract operation or an argument has no value.
///
/// # Errors
///
/// A stop of the route, carried whole.
#[implements("FSpec-FR-485-AC-21")]
fn abstract_step_arguments(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<(DeclarationKey, Vec<Value>)>, ExpansionFailure> {
    let Some(transition) = step.transition else {
        return Ok(None);
    };
    let Some(row) = step_row(refinement, transition) else {
        return Ok(None);
    };
    let MappingTarget::Abstract { operation, .. } = step_target(row) else {
        return Ok(None);
    };
    let Some(application) = transition.applied_application() else {
        return Ok(None);
    };
    let Some(resolved) =
        concrete_system.resolve_step(&pre.concrete, application, step.post, ctx)?
    else {
        return Ok(None);
    };
    let arguments = match evaluate_arguments(
        refinement,
        (concrete_system, abstract_system),
        pre,
        step,
        (row, &resolved),
        ctx,
    ) {
        Ok((Some(arguments), _)) => arguments,
        Ok((None, _)) => return Ok(None),
        Err(StepVerdict::NativeConstruction(stop)) => return Err(stop),
        Err(StepVerdict::Stopped(stop)) => return Err(ExpansionFailure::Stopped(stop)),
        Err(_) => return Ok(None),
    };
    let Some(parameters) = abstract_system.operation_parameter_types(operation) else {
        return Ok(None);
    };
    // An object with no reference is in no domain; a stop is carried.
    let mut abstract_objects: Vec<ObjectReference> = Vec::new();
    for (key, object) in pre.abstract_states.first().into_iter().flat_map(|state| {
        state
            .populations
            .values()
            .flat_map(|objects| objects.iter())
    }) {
        match abstract_system.object_reference(&object.type_identity, key, ctx) {
            Ok(reference) => {
                reserve_arguments(&mut abstract_objects, 1)?;
                abstract_objects.push(reference);
            }
            Err(AdmissionFailure::Stopped(stop)) => return Err(ExpansionFailure::from_stop(stop)),
            Err(AdmissionFailure::Recorded(record)) => {
                return Err(ExpansionFailure::Stopped(record))
            }
            Err(
                AdmissionFailure::Refused(_)
                | AdmissionFailure::Incomplete(_)
                | AdmissionFailure::Fault(_),
            ) => {}
        }
    }
    let mut values = Vec::new();
    reserve_arguments(&mut values, arguments.supplied.len())?;
    for (supplied, declared) in arguments.supplied.into_iter().zip(parameters) {
        if let Some(value) = supplied {
            values.push(value);
            continue;
        }
        let lifted;
        let objects: &[ObjectReference] = if pre.abstract_states.is_empty() {
            lifted = lifted_objects(
                refinement,
                (concrete_system, abstract_system),
                pre,
                declared,
                ctx,
            )?;
            &lifted
        } else {
            &abstract_objects
        };
        // A domain refused by its semantics has no first value.
        let first = match abstract_system.domain_values(declared, objects, ctx) {
            Ok(domain) => domain.into_iter().next(),
            Err(stop @ (ExpansionFailure::Stopped(_) | ExpansionFailure::Allocation { .. })) => {
                return Err(stop);
            }
            Err(_) => None,
        };
        let Some(first) = first else {
            return Ok(None);
        };
        values.push(first);
    }
    Ok(Some((operation.clone(), values)))
}

/// The concrete objects of `pre` lifted by key through the refinement object
/// row selected by `declared`; an object that does not lift is left out.
fn lifted_objects(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    declared: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<Vec<ObjectReference>, ExpansionFailure> {
    let mut objects = Vec::new();
    for (key, object) in pre
        .concrete
        .populations
        .values()
        .flat_map(|objects| objects.iter())
    {
        let concrete = match concrete_system.object_reference(&object.type_identity, key, ctx) {
            Ok(concrete) => concrete,
            Err(AdmissionFailure::Stopped(stop)) => return Err(ExpansionFailure::from_stop(stop)),
            Err(AdmissionFailure::Recorded(record)) => {
                return Err(ExpansionFailure::Stopped(record))
            }
            Err(
                AdmissionFailure::Refused(_)
                | AdmissionFailure::Incomplete(_)
                | AdmissionFailure::Fault(_),
            ) => continue,
        };
        if let Ok(Value::Reference(abstracted)) = lift_value(
            refinement,
            concrete_system,
            abstract_system,
            Some(declared),
            Value::Reference(concrete),
            ctx,
        )? {
            reserve_arguments(&mut objects, 1)?;
            objects.push(abstracted);
        }
    }
    Ok(objects)
}

/// Admit `extra` more entries of `values` against the route's builder
/// storage before the vector grows.
fn growth<T>(values: &mut Vec<T>, extra: usize, ctx: &EvalContext<'_>) -> Result<(), Stop> {
    ctx.bounds().poll()?;
    let needed = values
        .len()
        .checked_add(extra)
        .ok_or_else(|| capacity(usize::MAX))?;
    let available = values.capacity();
    if needed > available {
        let target = needed.max(available.saturating_mul(2));
        let bytes = (target - available)
            .checked_mul(size_of::<T>())
            .ok_or_else(|| capacity(usize::MAX))?;
        let bytes = u64::try_from(bytes).map_err(|_| capacity(bytes))?;
        let _lease = ctx.builder().reserve(bytes)?;
        values
            .try_reserve_exact(target - values.len())
            .map_err(|_| {
                Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: target.saturating_mul(size_of::<T>()),
                })
            })?;
    }
    Ok(())
}

/// A size that cannot be represented.
fn capacity(requested: usize) -> Stop {
    Stop::Physical(filament_exact::PhysicalStop::Capacity {
        requested: filament_exact::Needed::Exact(u64::try_from(requested).unwrap_or(u64::MAX)),
    })
}

fn stopped(stop: Stop) -> ContractCheckError {
    ContractCheckError::Expansion(ExpansionFailure::from_stop(stop))
}

fn reserve_arguments<T>(items: &mut Vec<T>, additional: usize) -> Result<(), ExpansionFailure> {
    items
        .try_reserve(additional)
        .map_err(|_| ExpansionFailure::allocation(additional.saturating_mul(size_of::<T>())))
}

/// An admission failure of the concrete input: a stop is carried, any other
/// failure is a broken invariant of the admitted input.
fn admission(failure: AdmissionFailure) -> ContractCheckError {
    match failure {
        AdmissionFailure::Stopped(stop) => stopped(stop),
        AdmissionFailure::Recorded(record) => {
            ContractCheckError::Expansion(ExpansionFailure::Stopped(record))
        }
        AdmissionFailure::Fault(fault) => ContractCheckError::Fault(fault),
        AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_) => {
            ContractCheckError::Fault(fault("contract-operations-are-admitted"))
        }
    }
}
