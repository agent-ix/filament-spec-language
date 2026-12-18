// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent operation-contract case derivation (FSpec FR-485).

use filament_checked::key::DeclarationKey;
use filament_exact::{EffectiveId, NodeKey, ObjectReference, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{
    ClauseOutcome, ContractClause, ContractClauseKind, ContractExecutionSource, ContractStateError,
    DeclaredStates, ModelFinding, ModelSimState, ModelSystem, OperationCases,
};
use fsl_eval::simulation::ExpansionStop;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::node_wire::WireNodeId;
use fsl_package::CheckedPackage;
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

use super::refinement_arguments::abstract_step_arguments;
use fsl_engine_kernel::model_check::refinement_kernel::{
    history::initial_history,
    map::map_state,
    step::{check_initial, check_step},
};
use fsl_replay_base::proof_result::refinement_values::Undetermined;
use fsl_replay_base::refinement::failure::vocabulary::StepVerdict;
use fsl_replay_base::refinement::map::vocabulary::MappingFailure;
use fsl_replay_base::refinement::read::vocabulary::RefinementRead;
use fsl_replay_base::refinement::step::vocabulary::{ConcreteStep, RefinementPosition};

use fsl_replay_base::contract_check::vocabulary::{
    CaseVerdict, ContractCase, ContractClaim, ContractCounterexample,
    ContractCounterexampleDocument, ContractCounterexampleTag, ContractExecution,
    ContractExecutionDocument, ContractObligation, ContractSubject, DocumentArgument,
    DocumentLocus,
};
use fsl_replay_base::proof_result::claim_forms::{ContractCheckUnsupported, ContractForm};
type Target = ContractSubject;
type Failing = (Option<UndefinedCause>, ObjectReference);
type GoalReading = Result<Option<Failing>, ()>;
/// The step-dependent parts of a [`ContractExecution`]; absent for an initial
/// state.
#[derive(Default)]
struct ExecutionStep {
    transition: Option<ModelTransition>,
    arguments: Vec<Value>,
    result: Option<Value>,
    post: Option<ModelState>,
}

/// The violations, checks and open readings of one case.
#[derive(Default)]
struct Evaluated {
    violations: Vec<ContractCounterexample>,
    checks: usize,
    undecided: bool,
}

/// Producer-owned enumeration and evaluation of a contract claim.
pub struct ContractTarget<'s, 'a>(
    pub fsl_replay_base::contract_check::vocabulary::ContractTargetData<'s, 'a>,
);

impl<'s, 'a> std::ops::Deref for ContractTarget<'s, 'a> {
    type Target = fsl_replay_base::contract_check::vocabulary::ContractTargetData<'s, 'a>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

fn fault(invariant: &'static str) -> InternalFault {
    InternalFault::new("contract-check", invariant)
}
fn undefined_of(outcome: &ClauseOutcome) -> Option<UndefinedCause> {
    outcome.undefined_cause()
}
impl<'s, 'a> ContractTarget<'s, 'a> {
    /// Derive this part of the operation-contract result.
    #[implements("FSpec-FR-485-AC-2")]
    pub fn new(
        claim: ContractClaim,
        package: &'s CheckedPackage,
        concrete: &'s ModelSystem<'a>,
        abstract_system: Option<&'s ModelSystem<'a>>,
    ) -> Result<Result<Self, ContractCheckUnsupported>, InternalFault> {
        if !concrete
            .input()
            .source_package()
            .is_some_and(|owner| std::ptr::eq(owner, package))
        {
            return Err(fault("contract-input-owner-is-admitted"));
        }
        Self::from_input(claim, concrete, abstract_system)
    }

    /// Derive the target from the concrete system's original source or package input.
    #[implements("FR-940-AC-28")]
    pub(crate) fn from_input(
        claim: ContractClaim,
        concrete: &'s ModelSystem<'a>,
        abstract_system: Option<&'s ModelSystem<'a>>,
    ) -> Result<Result<Self, ContractCheckUnsupported>, InternalFault> {
        if let Some(reason) = super::refusal(&claim) {
            return Ok(Err(reason));
        }
        match &claim.target {
            Target::Invariant { context, .. } => {
                for (declaring, name) in concrete.context_operations(context.clone()) {
                    if concrete
                        .input()
                        .contract_operation(&declaring, &name)?
                        .is_some_and(|(_, bound)| bound)
                    {
                        return Ok(Err(ContractCheckUnsupported::NoImplementationEngine));
                    }
                }
            }
            Target::Simulation { .. } => {
                return Err(fault("simulation-uses-typed-input-constructor"));
            }
            _ => {}
        }
        Ok(Ok(Self(
            fsl_replay_base::contract_check::vocabulary::ContractTargetData {
                claim,
                package: concrete.input().source_package(),
                simulation: None,
                concrete,
                abstract_system,
            },
        )))
    }

    /// Derive this part of the operation-contract result.
    pub fn wire(
        &self,
        counterexample: &ContractCounterexample,
    ) -> Result<serde_json::Value, fsl_replay_base::outcome::counterexample::CounterexampleWireError>
    {
        serde_json::to_value(self.document(counterexample)?).map_err(|_| {
            fsl_replay_base::outcome::counterexample::CounterexampleWireError::Unspelled(
                "contract counterexample",
            )
        })
    }

    /// Derive this part of the operation-contract result.
    #[implements("FR-940-AC-28")]
    pub fn document(
        &self,
        counterexample: &ContractCounterexample,
    ) -> Result<
        ContractCounterexampleDocument,
        fsl_replay_base::outcome::counterexample::CounterexampleWireError,
    > {
        use fsl_replay_base::outcome::counterexample::CounterexampleWireError::Unspelled;
        let value = |value: &Value| {
            let encoded = match (self.package, self.simulation) {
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
                    let input = match fsl_replay_base::refinement::read::vocabulary::RefinementWorld::member_view(simulation.world) {
                        fsl_replay_base::refinement::read::vocabulary::RefinementWorldView::Source(package) => {
                            fsl_eval::simulation::model::ModelCheckInput::source(package)
                        }
                        fsl_replay_base::refinement::read::vocabulary::RefinementWorldView::Package(input) => input.input(),
                    };
                    fsl_eval::simulation::model::typed_value_json(
                        value,
                        input.types,
                        input.variant_types,
                        input.enums,
                    )
                }
                (None, None) => {
                    let input = self.concrete.input();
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
        let reads = self
            .concrete
            .contract_item_reads(&self.claim.claim)
            .map_err(|_| Unspelled("contract item reads"))?;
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
                let parameters = self.parameters(execution)?;
                if parameters.len() != execution.arguments.len() {
                    return Err(Unspelled("contract argument"));
                }
                let arguments = parameters
                    .into_iter()
                    .zip(&execution.arguments)
                    .map(|(parameter, argument)| Ok((parameter, value(argument)?)))
                    .collect::<Result<Vec<_>, fsl_replay_base::outcome::counterexample::CounterexampleWireError>>()?;
                let abstract_arguments = execution
                    .abstract_arguments
                    .as_ref()
                    .map(|(operation, values)| {
                        let parameters = self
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
                            .collect::<Result<Vec<_>, fsl_replay_base::outcome::counterexample::CounterexampleWireError>>()
                    })
                    .transpose()?;
                // The one assembly of an execution, shared with the
                // model-based test's evidence.
                let parts = self
                    .concrete
                    .contract_execution(ContractExecutionSource {
                        context: &execution.context,
                        receiver: execution.subject.as_ref(),
                        pre_state: &execution.pre_state,
                        post_state: execution.post_state.as_ref(),
                        arguments,
                        result: execution.result.as_ref().map(value).transpose()?,
                        abstract_arguments,
                        reads: &reads,
                    })
                    .map_err(|error| match error {
                        ContractStateError::OtherModel { context, others } => {
                            fsl_replay_base::outcome::counterexample::CounterexampleWireError::CrossModelState {
                                models: std::iter::once(context).chain(others).collect(),
                            }
                        }
                        ContractStateError::Unspelled => Unspelled("contract state"),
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
            .collect::<Result<Vec<_>, fsl_replay_base::outcome::counterexample::CounterexampleWireError>>()?;
        let violated = &counterexample.violated;
        Ok(ContractCounterexampleDocument {
            kind: ContractCounterexampleTag::ContractCounterexample,
            obligation: counterexample.obligation,
            violated: DocumentLocus::new(violated.node(), violated.origin()),
            bound: counterexample.bound,
            executions,
        })
    }

    fn parameters(
        &self,
        execution: &ContractExecution,
    ) -> Result<Vec<String>, fsl_replay_base::outcome::counterexample::CounterexampleWireError>
    {
        let Some(transition) = &execution.transition else {
            return Ok(Vec::new());
        };
        self.concrete
            .operations()
            .into_iter()
            .find(|(_, _, text)| *text == transition.operation())
            .and_then(|(declaring, name, _)| {
                self.concrete
                    .operation_parameter_identities(&declaring, name)
            })
            .ok_or(
                fsl_replay_base::outcome::counterexample::CounterexampleWireError::Unspelled(
                    "contract parameter",
                ),
            )
    }

    /// Derive this part of the operation-contract result.
    pub fn form(&self) -> ContractForm {
        self.claim.form
    }

    /// Derive this part of the operation-contract result.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.claim.claim
    }

    /// Derive this part of the operation-contract result.
    #[implements("FSpec-FR-485-AC-2")]
    pub fn initial_cases(&self) -> Result<Vec<ContractCase>, ExpansionStop> {
        let reads = match &self.claim.target {
            Target::Invariant { .. } => true,
            Target::Simulation { row, .. } => row.is_none(),
            _ => false,
        };
        if !reads {
            return Ok(Vec::new());
        }
        Ok(self
            .concrete
            .initial_states()?
            .iter()
            .cloned()
            .enumerate()
            .map(|(index, state)| ContractCase::Initial(index, state))
            .collect())
    }

    /// Derive this part of the operation-contract result.
    #[implements("FSpec-FR-485-AC-2")]
    pub fn declared_cases(
        &self,
    ) -> Result<Option<DeclaredStates<'s, 'a>>, ContractCheckUnsupported> {
        if matches!(self.claim.target, Target::Simulation { row: None, .. }) {
            return Ok(None);
        }
        self.concrete
            .declared_states()
            .map(Some)
            .map_err(|refusal| {
                use fsl_eval::simulation::model::DeclaredStatesRefusal as Refusal;
                match refusal {
                    Refusal::Relationship => ContractCheckUnsupported::RelationshipState,
                    Refusal::ClockMember => ContractCheckUnsupported::ClockMember,
                    Refusal::Field { .. } => ContractCheckUnsupported::FieldDomain,
                }
            })
    }

    /// Derive this part of the operation-contract result.
    #[implements("FSpec-FR-485-AC-2")]
    pub fn evaluate(&self, case: &ContractCase) -> Result<CaseVerdict, InternalFault> {
        let evaluated = match self.violations(case) {
            Ok(evaluated) => evaluated,
            Err(Stop::Expansion(stop)) if stop.allocation_requested.is_some() => {
                return Ok(CaseVerdict::Stopped(stop))
            }
            Err(Stop::Expansion(stop)) if stop.is_internal_failure() => {
                return Err(fault("contract-evaluation-invariant"));
            }
            Err(Stop::Expansion(stop)) => return Ok(CaseVerdict::Stopped(stop)),
            Err(Stop::Fault(fault)) => return Err(fault),
        };
        let Evaluated {
            mut violations,
            checks,
            undecided,
        } = evaluated;
        Ok(if !violations.is_empty() {
            CaseVerdict::Violated(Box::new(violations.remove(0)))
        } else if undecided {
            CaseVerdict::Undecided
        } else if checks == 0 {
            CaseVerdict::Inapplicable
        } else {
            CaseVerdict::Holds
        })
    }

    fn violations(&self, case: &ContractCase) -> Result<Evaluated, Stop> {
        match &self.claim.target {
            Target::Invariant { clause, context } => {
                self.invariant(case, clause.clone(), context.clone())
            }
            Target::Precondition { clause, context } => {
                self.precondition(case_state(case), clause.clone(), context.clone())
            }
            Target::Postcondition {
                clause,
                context,
                operation,
            } => self.postcondition(case_state(case), clause.clone(), context.clone(), operation),
            Target::Frame | Target::NotStepSimulable | Target::StepRelation => {
                Err(Stop::Fault(fault("an-unsupported-item-is-not-evaluated")))
            }
            Target::Simulation { row } => {
                let refinement = self
                    .simulation
                    .ok_or_else(|| Stop::Fault(fault("simulation-input-exists")))?
                    .refinement;
                match (row, case) {
                    (None, ContractCase::Initial(index, state)) => {
                        self.simulation_initial(refinement, *index, state)
                    }
                    (Some(source), ContractCase::Declared(state)) => {
                        self.simulation_step(refinement, *source, state)
                    }
                    _ => Ok(Evaluated::default()),
                }
            }
        }
    }

    #[implements("FR-940-AC-28")]
    fn anchor_of(&self, declaring: &EffectiveId, name: &str) -> Option<NodeKey> {
        self.concrete
            .input()
            .contract_operation(declaring, name)
            .ok()
            .flatten()
            .map(|(anchor, _)| anchor)
    }

    fn operation_cases(
        &self,
        state: &ModelSimState,
        (declaring, name, _anchor): (&EffectiveId, &str, Option<&NodeKey>),
        receiver: EffectiveId,
        select: &dyn Fn(NodeKey) -> bool,
    ) -> Result<OperationCases, Stop> {
        Ok(self
            .concrete
            .operation_cases(state, declaring.clone(), name, receiver, select)?)
    }

    fn clause(&self, identity: NodeKey) -> Result<ContractClause, Stop> {
        self.concrete
            .contract_clauses()
            .into_iter()
            .find(|clause| clause.identity == identity)
            .ok_or_else(|| Stop::Fault(fault("the-claim-clause-is-evaluated")))
    }

    fn premises(
        &self,
        state: &ModelSimState,
        holds_for: impl Fn(&ContractClause) -> bool,
    ) -> Result<Option<bool>, Stop> {
        let clauses = self.concrete.contract_clauses();
        let mut open = false;
        for finding in self.concrete.invariant_findings_at(state)? {
            let (name, outcome) = match &finding {
                ModelFinding::InvariantViolated { clause, .. } => (clause, None),
                ModelFinding::InvariantUndetermined {
                    clause, evaluation, ..
                } => (clause, Some(evaluation)),
                _ => continue,
            };
            let premise = match clauses.iter().find(|clause| &clause.name == name) {
                Some(clause) => holds_for(clause),
                // A unit bound (FR-154): a declared bound of a field.
                None => true,
            };
            if !premise {
                continue;
            }
            match outcome {
                None => return Ok(Some(false)),
                Some(outcome) if undefined_of(outcome).is_some() => return Ok(Some(false)),
                Some(_) => open = true,
            }
        }
        Ok(if open { None } else { Some(true) })
    }

    fn context_key(&self, context: &EffectiveId) -> Result<DeclarationKey, Stop> {
        self.concrete
            .declaration_key_of_type(context)
            .ok_or_else(|| Stop::Fault(fault("a-context-type-has-a-declaration-key")))
    }

    #[implements("FR-940-AC-28")]
    fn execution(
        &self,
        context: DeclarationKey,
        operation: Option<(EffectiveId, &str)>,
        pre: &ModelSimState,
        step: ExecutionStep,
    ) -> ContractExecution {
        let operation = operation.and_then(|(declaring, name)| self.anchor_of(&declaring, name));
        self.execution_anchor(context, operation, pre, step)
    }

    fn execution_anchor(
        &self,
        context: DeclarationKey,
        operation: Option<NodeKey>,
        pre: &ModelSimState,
        step: ExecutionStep,
    ) -> ContractExecution {
        let ExecutionStep {
            transition,
            arguments,
            result,
            post,
        } = step;
        ContractExecution {
            subject: transition
                .as_ref()
                .and_then(ModelSystem::transition_receiver),
            context,
            abstract_arguments: None,
            operation,
            transition,
            pre_state: pre.state().clone(),
            arguments,
            result,
            post_state: post,
        }
    }

    fn violation(
        &self,
        obligation: ContractObligation,
        execution: ContractExecution,
        undefined: Option<UndefinedCause>,
    ) -> ContractCounterexample {
        ContractCounterexample {
            obligation,
            violated: self.claim.claim.clone(),
            bound: false,
            executions: vec![execution],
            undefined,
        }
    }

    fn goal(&self, state: &ModelSimState, name: &str) -> Result<GoalReading, Stop> {
        Ok(self
            .goals(state, name)?
            .map(|failing| failing.into_iter().next()))
    }

    fn goals(&self, state: &ModelSimState, name: &str) -> Result<Result<Vec<Failing>, ()>, Stop> {
        let mut open = false;
        let mut failing = Vec::new();
        for finding in self.concrete.invariant_findings_at(state)? {
            match finding {
                ModelFinding::InvariantViolated {
                    clause,
                    self_object,
                    ..
                } if clause == name => failing.push((None, self_object)),
                ModelFinding::InvariantUndetermined {
                    clause,
                    self_object,
                    evaluation,
                    ..
                } if clause == name => match undefined_of(&evaluation) {
                    Some(cause) => failing.push((Some(cause), self_object)),
                    None => open = true,
                },
                _ => {}
            }
        }
        Ok(if failing.is_empty() && open {
            Err(())
        } else {
            Ok(failing)
        })
    }

    fn invariant(
        &self,
        case: &ContractCase,
        clause: NodeKey,
        context: EffectiveId,
    ) -> Result<Evaluated, Stop> {
        let name = self.clause(clause)?.name;
        let mut evaluated = Evaluated::default();
        match case {
            ContractCase::Initial(_, state) => {
                evaluated.checks = 1;
                // One violation per object the clause fails at: the arm
                // reports the first, and a replay evaluates the obligation
                // at the object the counterexample names (FR-485-AC-18).
                match self.goals(state, &name)? {
                    Ok(failing) => {
                        for (undefined, object) in failing {
                            let mut execution = self.execution(
                                self.context_key(&context)?,
                                None,
                                state,
                                ExecutionStep::default(),
                            );
                            execution.subject = Some(object);
                            evaluated.violations.push(self.violation(
                                ContractObligation::InitialState,
                                execution,
                                undefined,
                            ));
                        }
                    }
                    Err(()) => evaluated.undecided = true,
                }
            }
            ContractCase::Declared(state) => {
                match self.premises(state, |premise| premise.context == context)? {
                    Some(true) => {}
                    Some(false) => return Ok(evaluated),
                    None => {
                        evaluated.undecided = true;
                        return Ok(evaluated);
                    }
                }
                for (declaring, operation) in self.concrete.context_operations(context.clone()) {
                    let anchor = self.anchor_of(&declaring, &operation);
                    let cases = self.operation_cases(
                        state,
                        (&declaring, &operation, anchor.as_ref()),
                        context.clone(),
                        &|_| true,
                    )?;
                    open_contracts(&cases, &mut evaluated);
                    for step in cases.steps {
                        evaluated.checks += 1;
                        match self.goal(&step.post, &name)? {
                            Ok(None) => {}
                            Ok(Some((undefined, _))) => evaluated.violations.push(self.violation(
                                ContractObligation::Preservation,
                                self.execution(
                                    self.context_key(&context)?,
                                    Some((declaring.clone(), &operation)),
                                    state,
                                    ExecutionStep {
                                        transition: Some(step.transition),
                                        arguments: step.arguments,
                                        result: step.result,
                                        post: Some(step.post.state().clone()),
                                    },
                                ),
                                undefined,
                            )),
                            Err(()) => evaluated.undecided = true,
                        }
                    }
                }
            }
        }
        Ok(evaluated)
    }

    fn precondition(
        &self,
        state: &ModelSimState,
        clause: NodeKey,
        context: EffectiveId,
    ) -> Result<Evaluated, Stop> {
        let mut evaluated = Evaluated::default();
        match self.premises(state, |premise| premise.context == context)? {
            Some(true) => {}
            Some(false) => return Ok(evaluated),
            None => {
                evaluated.undecided = true;
                return Ok(evaluated);
            }
        }
        let operation = self.clause(clause.clone())?.operation;
        let cases = self.concrete.precondition_cases(state, clause)?;
        for case in cases {
            evaluated.checks += 1;
            let Some(outcome) = case.undecided else {
                continue;
            };
            match undefined_of(&outcome) {
                Some(cause) => evaluated.violations.push(
                    self.violation(
                        ContractObligation::Definedness,
                        self.execution(
                            self.context_key(&context)?,
                            operation
                                .as_ref()
                                .map(|(declaring, name)| (declaring.clone(), name.as_str())),
                            state,
                            ExecutionStep {
                                transition: Some(case.transition),
                                arguments: case.arguments,
                                ..ExecutionStep::default()
                            },
                        ),
                        Some(cause),
                    ),
                ),
                None => evaluated.undecided = true,
            }
        }
        Ok(evaluated)
    }

    fn postcondition(
        &self,
        state: &ModelSimState,
        clause: NodeKey,
        context: EffectiveId,
        (declaring, operation): &(EffectiveId, String),
    ) -> Result<Evaluated, Stop> {
        let mut evaluated = Evaluated::default();
        match self.premises(state, |premise| premise.context == context)? {
            Some(true) => {}
            Some(false) => return Ok(evaluated),
            None => {
                evaluated.undecided = true;
                return Ok(evaluated);
            }
        }
        let name = self.clause(clause.clone())?.name;
        let clauses = self.concrete.contract_clauses();
        let select = |identity: NodeKey| {
            identity == clause
                || clauses.iter().any(|known| {
                    known.identity == identity && known.kind == ContractClauseKind::Precondition
                })
        };
        let anchor = self.anchor_of(declaring, operation);
        let cases = self.operation_cases(
            state,
            (declaring, operation, anchor.as_ref()),
            context.clone(),
            &select,
        )?;
        evaluated.checks = cases.enabled;
        for contract in cases.undecided {
            let undefined = undefined_of(&contract.evaluation);
            match (contract.clause == name, contract.post, undefined) {
                (true, Some((post, result)), Some(cause)) => {
                    evaluated.violations.push(self.violation(
                        ContractObligation::Definedness,
                        self.execution(
                            self.context_key(&context)?,
                            Some((declaring.clone(), operation)),
                            state,
                            ExecutionStep {
                                transition: Some(contract.transition),
                                arguments: contract.arguments,
                                result,
                                post: Some(post),
                            },
                        ),
                        Some(cause),
                    ));
                }
                // An undefined precondition is a premise that does not hold.
                (_, _, Some(_)) => {}
                (_, _, None) => evaluated.undecided = true,
            }
        }
        Ok(evaluated)
    }

    fn systems(&self) -> Result<&'s ModelSystem<'a>, Stop> {
        self.abstract_system
            .ok_or_else(|| Stop::Fault(fault("a-simulation-item-has-its-abstract-system")))
    }

    fn simulation_initial(
        &self,
        refinement: &dyn RefinementRead,
        index: usize,
        state: &ModelSimState,
    ) -> Result<Evaluated, Stop> {
        let abstract_system = self.systems()?;
        let mut evaluated = Evaluated::default();
        match self.premises(state, |_| true)? {
            Some(true) => {}
            Some(false) => return Ok(evaluated),
            None => {
                evaluated.undecided = true;
                return Ok(evaluated);
            }
        }
        evaluated.checks = 1;
        let initial_context = self
            .concrete
            .simulation_initial_context()
            .ok_or_else(|| Stop::Fault(fault("a-simulation-initial-has-a-context")))?;
        let verdict = check_initial(
            refinement,
            self.concrete,
            abstract_system,
            index,
            state.state(),
        );
        self.judge(
            verdict,
            ContractObligation::SimulationInitial,
            || {
                self.execution(
                    initial_context.clone(),
                    None,
                    state,
                    ExecutionStep::default(),
                )
            },
            &mut evaluated,
        )?;
        Ok(evaluated)
    }

    fn simulation_step(
        &self,
        refinement: &dyn RefinementRead,
        source: usize,
        state: &ModelSimState,
    ) -> Result<Evaluated, Stop> {
        let abstract_system = self.systems()?;
        let mut evaluated = Evaluated::default();
        let operation = self
            .simulation
            .and_then(|simulation| simulation.operations.get(source).cloned().flatten())
            .ok_or_else(|| Stop::Fault(fault("a-simulation-row-is-an-operation-row")))?;
        match self.premises(state, |_| true)? {
            Some(true) => {}
            Some(false) => return Ok(evaluated),
            None => {
                evaluated.undecided = true;
                return Ok(evaluated);
            }
        }
        let cases = self.operation_cases(
            state,
            (
                &operation.declaring,
                &operation.name,
                Some(&operation.anchor),
            ),
            operation.declaring.clone(),
            &|_| true,
        )?;
        open_contracts(&cases, &mut evaluated);
        let mut steps = cases.steps.into_iter();
        let Some(first) = steps.next() else {
            return Ok(evaluated);
        };
        let context = self.context_key(&operation.declaring)?;
        let history = initial_history(refinement, self.concrete, state.state());
        let position = match map_state(
            refinement,
            self.concrete,
            abstract_system,
            state.state(),
            &history,
        ) {
            Ok(mapped) => RefinementPosition {
                concrete_protocol: None,
                concrete: state.state().clone(),
                history,
                abstract_states: vec![mapped.visible],
                candidate_clock_blocks: vec![0],
                abstract_protocol_states: Vec::new(),
            },
            Err(failure) => {
                evaluated.checks += 1;
                let undefined = match failure {
                    MappingFailure::Undefined { cause, .. } => Some(*cause),
                    MappingFailure::Undetermined(_) => None,
                    MappingFailure::WrongSystem(_) | MappingFailure::Fault(_) => {
                        return Err(Stop::Fault(fault("the-refinements-own-systems-map")));
                    }
                };
                let unmapped = RefinementPosition {
                    concrete_protocol: None,
                    concrete: state.state().clone(),
                    history: initial_history(refinement, self.concrete, state.state()),
                    abstract_states: Vec::new(),
                    candidate_clock_blocks: Vec::new(),
                    abstract_protocol_states: Vec::new(),
                };
                let abstract_arguments = abstract_step_arguments(
                    refinement,
                    (self.concrete, abstract_system),
                    &unmapped,
                    &ConcreteStep {
                        position: 1,
                        transition: Some(&fsl_replay_base::certificate::simulation::vocabulary::ConcreteTransition::Model(first.transition.clone())),
                        post: &first.post,
                    },
                );
                let OperationStepParts {
                    transition,
                    arguments,
                    result,
                    post,
                } = OperationStepParts::from(first);
                let mut execution = self.execution_anchor(
                    context.clone(),
                    Some(operation.anchor.clone()),
                    state,
                    ExecutionStep {
                        transition: Some(transition),
                        arguments,
                        result,
                        post: Some(post),
                    },
                );
                execution.abstract_arguments = abstract_arguments;
                evaluated.violations.push(self.violation(
                    ContractObligation::SimulationStep,
                    execution,
                    undefined,
                ));
                return Ok(evaluated);
            }
        };
        for step in std::iter::once(first).chain(steps) {
            evaluated.checks += 1;
            let abstract_arguments = abstract_step_arguments(
                refinement,
                (self.concrete, abstract_system),
                &position,
                &ConcreteStep {
                    position: 1,
                    transition: Some(&fsl_replay_base::certificate::simulation::vocabulary::ConcreteTransition::Model(step.transition.clone())),
                    post: &step.post,
                },
            );
            let verdict = check_step(
                refinement,
                self.concrete,
                abstract_system,
                &position,
                &ConcreteStep {
                    position: 1,
                    transition: Some(&fsl_replay_base::certificate::simulation::vocabulary::ConcreteTransition::Model(step.transition.clone())),
                    post: &step.post,
                },
            )
            .verdict;
            let OperationStepParts {
                transition,
                arguments,
                result,
                post,
            } = OperationStepParts::from(step);
            self.judge(
                verdict,
                ContractObligation::SimulationStep,
                || {
                    let mut execution = self.execution_anchor(
                        context.clone(),
                        Some(operation.anchor.clone()),
                        state,
                        ExecutionStep {
                            transition: Some(transition),
                            arguments,
                            result,
                            post: Some(post),
                        },
                    );
                    execution.abstract_arguments = abstract_arguments;
                    execution
                },
                &mut evaluated,
            )?;
        }
        Ok(evaluated)
    }

    fn judge(
        &self,
        verdict: StepVerdict,
        obligation: ContractObligation,
        execution: impl FnOnce() -> ContractExecution,
        evaluated: &mut Evaluated,
    ) -> Result<(), Stop> {
        match verdict {
            StepVerdict::Passes { .. } => {}
            StepVerdict::Fails(_) | StepVerdict::Undetermined(Undetermined::Mapping(_)) => {
                evaluated
                    .violations
                    .push(self.violation(obligation, execution(), None));
            }
            StepVerdict::Undefined(undefined) => {
                evaluated.violations.push(self.violation(
                    obligation,
                    execution(),
                    Some(undefined.cause),
                ));
            }
            StepVerdict::Undetermined(Undetermined::UndecidedSuccessor) => {
                evaluated.undecided = true;
            }
            StepVerdict::Undetermined(Undetermined::ProtocolAssumptionNotEstablished(_)) => {
                evaluated.undecided = true;
            }
            StepVerdict::ProtocolContractUndetermined { .. } => {
                evaluated.undecided = true;
            }
            StepVerdict::NativeConstruction(stop) => return Err(Stop::Expansion(stop)),
            StepVerdict::Cancelled(_) => {
                return Err(Stop::Expansion(fsl_eval::simulation::ExpansionStop {
                    allocation_requested: None,
                    cause: filament_semantic_value::catalog::CatalogCode::new(
                        "cancelled",
                        "caller-cancelled",
                    ),
                    limit: None,
                }));
            }
            StepVerdict::Stopped(_) => {
                return Err(Stop::Expansion(ExpansionStop {
                    allocation_requested: None,
                    cause: filament_semantic_value::catalog::CatalogCode::new(
                        "resource_exhausted",
                        "insufficient-next-charge",
                    ),
                    limit: None,
                }));
            }
            StepVerdict::Fault(fault) => return Err(Stop::Fault(fault)),
        }
        Ok(())
    }
}
/// The parts of an operation step a counterexample keeps.
struct OperationStepParts {
    transition: ModelTransition,
    arguments: Vec<Value>,
    result: Option<Value>,
    post: ModelState,
}

impl From<fsl_eval::simulation::model::OperationStep> for OperationStepParts {
    fn from(step: fsl_eval::simulation::model::OperationStep) -> Self {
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

/// Why an evaluation stopped before a verdict.
enum Stop {
    Expansion(ExpansionStop),
    Fault(InternalFault),
}

impl From<ExpansionStop> for Stop {
    fn from(stop: ExpansionStop) -> Self {
        Self::Expansion(stop)
    }
}

fn case_state(case: &ContractCase) -> &ModelSimState {
    match case {
        ContractCase::Initial(_, state) | ContractCase::Declared(state) => state,
    }
}
