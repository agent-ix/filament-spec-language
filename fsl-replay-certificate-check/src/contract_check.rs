// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-483 and FR-485: the native evaluation of one case for the
//! `operation-contract` check arm, and the replay of the arm's
//! counterexample.
//!
//! The arm decides a claim over a checked package's model by evaluating its
//! form at every *case*: an initial state for the initial-state obligations,
//! and a pre-state of the declared types for the others (FR-485 "Common
//! premises"). The producer derives cases in `fsl-engine-arms`; this module independently
//! checks each recorded case against the checked package:
//!
//! * [`select_contract`] reads the claim's form from its node and
//!   occurrence (FR-485 "Forms") and refuses a claim that selects none, or a
//!   bound item that reads an element with no abstraction binding;
//! * [`contract_target_replay`] re-evaluates a counterexample's case and
//!   returns a [`ReproducedContractViolation`] only when the same violation
//!   recurs, the only evidence
//!   `settle::contract_check::refuted_by_contract` accepts.
//!
//! The arm holds no implementation engine (FSpec FR-485 "The oracle"): an
//! item whose operation has an FR-353 implementation binding is not run, and
//! a `frame` item with none has no contract-level reading. Every
//! counterexample it writes has `bound` `false` and is replayed on the
//! recorded values by the native evaluator. A step relation's
//! operation-contract item exists only when every execution is bound
//! (ADR-023 XC-1), so the `step-relation` form always settles
//! `no-implementation-engine`.

pub use crate::proof_result::claim_forms::{ContractCheckUnsupported, ContractForm};
use filament_checked::key::DeclarationKey;
use filament_checked::model::capability::Capability;
use filament_checked::model::operation::OperationKey;
use filament_contract_model::CheckedOccurrenceRole;
use filament_exact::{EffectiveId, Identifier, NodeKey, ObjectReference, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::step_simulation::StepObligation;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_eval::simulation::model::{
    BoundApplication, ClauseOutcome, ContractClause, ContractClauseKind, ModelFinding,
    ModelSimState, ModelSystem, OperationCases,
};
use fsl_eval::simulation::ExpansionStop;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::node_wire::WireNodeId;
use fsl_package_base::CheckedPackage;
use fsl_replay_base::contract_check::vocabulary::ContractCaseExt as _;
use fsl_semantics::check::{AbstractionKey, CheckedAbstractionRelation};
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

mod entry;
mod implementation;
mod package;
use package::select_package_contract;
pub mod state_read;
pub use entry::{read_contract_counterexample_document, replay_contract_counterexample};
use fsl_replay_base::contract_check::vocabulary;
pub use implementation::{
    read_implementation_contract, DriverContractReplay, ImplementationContractRefusal,
};
pub use vocabulary::{
    CaseVerdict, ConcreteContractExecutionDocument, ContractCase, ContractClaim,
    ContractCounterexample, ContractCounterexampleDocument, ContractCounterexampleTag,
    ContractExecution, ContractExecutionDocument, ContractObligation, ContractOperationIdentity,
    ContractRefusal, ContractReplayRequest, ContractSelection, ContractSimulationData,
    ContractSubject, ContractTargetData, DocumentArgument, DocumentLocus, DocumentOccurrence,
};

use fsl_eval::simulation::model::{ContractExecutionSource, ContractStateError};

use crate::refinement::read::vocabulary::RefinementRead;
use crate::refinement::{
    abstract_step_arguments, check_initial, check_step, initial_history, map_state, ConcreteStep,
    MappingFailure, RefinementPosition, StepVerdict, Undetermined,
};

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

/// Why the arm does not decide the claim, when its form alone says so: a
/// bound item (no implementation engine); an unbound frame, or a rule of a
/// refinement that declares a hidden field, a history field or an `any` row
/// (no contract-level reading, FSpec FR-485-AC-6 and FR-485-AC-14). Read
/// before any model system is opened, so no check runs and no counterexample
/// is recorded.
#[implements("FR-940-AC-55")]
pub fn contract_claim_refusal(claim: &ContractClaim) -> Option<ContractCheckUnsupported> {
    if claim.bound {
        return Some(ContractCheckUnsupported::NoImplementationEngine);
    }
    match claim.target {
        Target::Frame => Some(ContractCheckUnsupported::NoContractLevelReading),
        Target::NotStepSimulable => Some(ContractCheckUnsupported::NoContractLevelReading),
        _ => None,
    }
}

use crate::fault::contract as fault;

/// The FR-353 key of the operation `name` that `declaring` declares.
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
    let role =
        filament_contract_model::CheckedOccurrenceRole::from_wire(claim.origin().role().as_str())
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
            let (_, refinement) = refinement.ok_or(ContractSelection::NoForm)?;
            if refinement.proof_eligible() {
                return Err(ContractSelection::NoForm);
            }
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
            let context = clause.context();
            if clause.kind() == StateClauseKind::Constraint {
                return Err(ContractSelection::NoForm);
            }
            if clause.kind() == StateClauseKind::Invariant {
                return Ok(selected(
                    ContractForm::Invariant,
                    Target::Invariant {
                        clause: node.clone(),
                        context: context.clone(),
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
                    context: context.clone(),
                }
            } else {
                Target::Postcondition {
                    clause: node.clone(),
                    context: context.clone(),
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
                    .refinement_facts()
                    .iter()
                    .enumerate()
                    .find_map(|(index, refinement)| {
                        refinement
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
    let graph = package.checker_record();
    let names = graph
        .checked()
        .refinements()
        .iter()
        .zip(graph.refinement_facts())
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

/// An invariant's reading at a state: the object it fails for, with why it
/// has no value when it has none.
type GoalReading = Result<Option<Failing>, ()>;

/// An object an invariant fails at, with why it has no value when it has
/// none.
type Failing = (Option<UndefinedCause>, ObjectReference);

/// A violation the native replay reproduced: the only evidence of a
/// `refuted` arm outcome.
#[derive(Clone, Debug)]
pub struct ReproducedContractViolation {
    counterexample: ContractCounterexample,
    implementation_document: Option<Box<ContractCounterexampleDocument>>,
}

impl ReproducedContractViolation {
    /// The reproduced counterexample.
    pub fn counterexample(&self) -> &ContractCounterexample {
        &self.counterexample
    }

    /// The Driver's exact FR-485 images and concrete execution, for a
    /// violation reproduced on the implementation route.
    #[implements("FSpec-FR-485-AC-10", "FSpec-FR-485-AC-11")]
    pub fn implementation_document(&self) -> Option<&ContractCounterexampleDocument> {
        self.implementation_document.as_deref()
    }
}

/// What reading a received `contract-counterexample` document gave (FSpec
/// FR-485 "Replay").
#[derive(Clone, Debug)]
pub enum ReadDocument {
    /// The replay reproduced it.
    Reproduced(Box<ReproducedContractViolation>),
    /// The replay did not reproduce it; the strict reader's refusal of one of
    /// its state records, when it gave one.
    NotReproduced(Option<state_read::StateRecordRefusal>),
    /// It is bound and this reader holds no implementation engine:
    /// `inconclusive` `replay-refused`, never `refuted`.
    ReplayRefused,
}

impl ReadDocument {
    /// The `inconclusive` cause a read that does not refute settles with
    /// (FSpec FR-483 "Replay before refuted", FR-485 "Replay"):
    /// `replay-refused` for a bound counterexample this reader cannot
    /// replay, `replay-parity` for one the replay did not reproduce; `None`
    /// for a reproduced violation, which settles `refuted`.
    #[implements("FSpec-FR-485-AC-13")]
    pub fn inconclusive_cause(&self) -> Option<crate::InconclusiveCause> {
        use filament_semantic_value::catalog::Category;
        match self {
            Self::Reproduced(_) => None,
            Self::NotReproduced(_) => Some(crate::InconclusiveCause::ReplayParity(
                crate::DisagreementCause::Verdicts {
                    proved: crate::ReplayResultVerdict::from_category(Category::Violation),
                    replayed: crate::ReplayResultVerdict::from_category(Category::Success),
                },
            )),
            Self::ReplayRefused => Some(crate::InconclusiveCause::ReplayRefused(
                fsl_foundation::diagnostic::Code::UnsupportedProjection,
            )),
        }
    }
}

/// The one application a counterexample under replay records (FSpec FR-485
/// "Replay"): a step obligation is evaluated at it alone.
struct Recorded {
    /// The operation's anchor node; `None` for an initial-state violation.
    anchor: Option<NodeKey>,
    /// The receiver, when the execution names one.
    receiver: Option<ObjectReference>,
    /// The recorded arguments, in parameter order.
    arguments: RecordedArguments,
}

/// A recorded argument vector: the arm's own typed values, or a received
/// document's `{parameter, value}` entries, read against the operation.
enum RecordedArguments {
    Values(Vec<Value>),
    Wire(Vec<(String, serde_json::Value)>),
}

/// The violations, checks and open readings of one case.
#[derive(Default)]
struct Evaluated {
    violations: Vec<ContractCounterexample>,
    checks: usize,
    undecided: bool,
}

/// A clause outcome as a goal reading: `Ok(Some(cause))` undefined,
/// `Ok(None)` refused or not Boolean, `Err` a meter stop.
fn undefined_of(outcome: &ClauseOutcome) -> Option<UndefinedCause> {
    outcome.undefined_cause()
}

/// The target of `claim` over `concrete` and, for a simulation item, the
/// refinement's `abstract_system`.
///
/// # Errors
///
/// [`ContractCheckUnsupported`] when the arm does not decide the item:
/// it is bound (no implementation engine), a frame item has no
/// implementation binding, or an invariant's context has a bound
/// operation. An [`InternalFault`] when a simulation item has no
/// abstract system.
#[implements("FSpec-FR-485-AC-5")]
#[implements("FR-940-AC-28")]
fn contract_target_new<'s, 'a>(
    claim: ContractClaim,
    package: Option<&'s CheckedPackage>,
    concrete: &'s ModelSystem<'a>,
    abstract_system: Option<&'s ModelSystem<'a>>,
) -> Result<Result<ContractTargetData<'s, 'a>, ContractCheckUnsupported>, InternalFault> {
    if let Some(reason) = contract_claim_refusal(&claim) {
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
    Ok(Ok(ContractTargetData {
        claim,
        package,
        simulation: None,
        concrete,
        abstract_system,
    }))
}

/// `counterexample` as its FSpec FR-485 document: each state the FR-181
/// typed `record` of the context object, each argument beside its
/// parameter's declaration identity. The document is unbound-only: it
/// has no `concrete` member.
///
/// An item that reads a population of a second model is refused with
/// [`crate::CounterexampleWireError::CrossModelState`] (FR-485-AC-20).
///
/// # Errors
///
/// [`crate::CounterexampleWireError::Unspelled`] when a node, state or
/// value has no encoding, or a receiver names no object of a state.
#[implements("FSpec-FR-485-AC-15")]
#[implements("FSpec-FR-485-AC-16")]
#[implements("FSpec-FR-485-AC-20")]
#[implements("FSpec-FR-485-AC-21")]
#[implements("FR-940-AC-28")]
fn contract_target_document(
    target: &ContractTargetData<'_, '_>,
    counterexample: &ContractCounterexample,
) -> Result<ContractCounterexampleDocument, crate::CounterexampleWireError> {
    use crate::CounterexampleWireError::Unspelled;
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
                let input = crate::refinement::read::refinement_input(simulation.world);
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
        .contract_item_reads(&target.claim.claim)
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
            let parameters = contract_target_parameters(target, execution)?;
            if parameters.len() != execution.arguments.len() {
                return Err(Unspelled("contract argument"));
            }
            let arguments = parameters
                .into_iter()
                .zip(&execution.arguments)
                .map(|(parameter, argument)| Ok((parameter, value(argument)?)))
                .collect::<Result<Vec<_>, crate::CounterexampleWireError>>()?;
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
                        .collect::<Result<Vec<_>, crate::CounterexampleWireError>>()
                })
                .transpose()?;
            // The one assembly of an execution, shared with the
            // model-based test's evidence.
            let parts = target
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
                        crate::CounterexampleWireError::CrossModelState {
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
        .collect::<Result<Vec<_>, crate::CounterexampleWireError>>()?;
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
) -> Result<Vec<String>, crate::CounterexampleWireError> {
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
        .ok_or(crate::CounterexampleWireError::Unspelled(
            "contract parameter",
        ))
}

/// Replay `counterexample` through the native evaluator: the violation
/// it reproduces, or `None` when the evaluator does not find the same
/// violation at the recorded case (FSpec FR-485 "Replay": the premises
/// and the obligation are evaluated on the recorded values).
///
/// # Errors
///
/// An [`InternalFault`] when the evaluator breaks one of its invariants.
#[implements("FSpec-FR-485-AC-18")]
#[implements("FSpec-FR-483-AC-3")]
fn contract_target_replay(
    target: &ContractTargetData<'_, '_>,
    counterexample: &ContractCounterexample,
) -> Result<Option<ReproducedContractViolation>, ContractCheckError> {
    if counterexample.bound || counterexample.violated != target.claim.claim {
        return Ok(None);
    }
    let [execution] = counterexample.executions.as_slice() else {
        return Ok(None);
    };
    let case = match counterexample.obligation {
        ContractObligation::Postcondition => return Ok(None),
        ContractObligation::InitialState | ContractObligation::SimulationInitial => {
            let Some(index) = contract_target_initial_index(target, &execution.pre_state)? else {
                return Ok(None);
            };
            ContractCase::Initial(index, target.concrete.initial_states()?[index].clone())
        }
        ContractObligation::Preservation
        | ContractObligation::Definedness
        | ContractObligation::SimulationStep => ContractCase::Declared(target.concrete.pre_state(
            execution.pre_state.clone(),
            target.concrete.declared_anchor(),
        )),
    };
    let recorded = Recorded {
        anchor: execution.operation.clone(),
        receiver: execution.subject.clone(),
        arguments: RecordedArguments::Values(execution.arguments.clone()),
    };
    let evaluated = match contract_target_violations(target, &case, Some(&recorded)) {
        Ok(evaluated) => evaluated,
        Err(
            error @ ContractCheckError::Expansion(ExpansionStop {
                allocation_requested: Some(_),
                ..
            }),
        ) => return Err(error),
        Err(ContractCheckError::Expansion(_)) => return Ok(None),
        Err(ContractCheckError::Fault(fault)) => return Err(fault.into()),
    };
    for found in evaluated.violations {
        if contract_target_same(target, &found, counterexample)? {
            return Ok(Some(ReproducedContractViolation {
                counterexample: found,
                implementation_document: None,
            }));
        }
    }
    Ok(None)
}

/// Read a received `contract-counterexample` document (FSpec FR-485
/// "Replay"), with no reachability prefix and from its state records: the
/// records are read under the strict rules of FR-485-AC-19, the state
/// the pre-state's members hold is decoded, and the claim is evaluated
/// there, at an initial state of the subject only for `initial-state` and
/// `simulation-initial`. A step obligation applies the one application
/// the document records, its operation at the receiver `context_object`
/// names with the recorded arguments, and walks no other receiver or
/// argument vector. The document reproduces when a violation the
/// evaluation finds on that state, with `self` bound to the receiver or
/// the violating object `context_object` names, writes the very document
/// received: the same operation, arguments, result, a post-state among
/// the application's outcomes and, for
/// `simulation-step`, the recorded `abstract_arguments` (FR-485-AC-21),
/// and the context object's record is the first part of each state. A
/// bound document is not replayed.
///
/// # Errors
///
/// An [`InternalFault`] when the evaluator breaks one of its invariants.
#[implements("FSpec-FR-485-AC-18")]
#[implements("FSpec-FR-485-AC-19")]
#[implements("FSpec-FR-485-AC-21")]
#[implements("FSpec-FR-485-AC-13")]
fn contract_target_read_document(
    target: &ContractTargetData<'_, '_>,
    document: &ContractCounterexampleDocument,
) -> Result<ReadDocument, ContractCheckError> {
    let violated = &target.claim.claim;
    if document.violated != DocumentLocus::new(violated.node(), violated.origin()) {
        return Ok(ReadDocument::NotReproduced(None));
    }
    let [recorded] = document.executions.as_slice() else {
        return Ok(ReadDocument::NotReproduced(None));
    };
    if recorded.concrete.is_some() {
        return Ok(ReadDocument::NotReproduced(None));
    }
    let Some(context) = contract_target_document_context(target, document.obligation)? else {
        return Ok(ReadDocument::NotReproduced(None));
    };
    let Some(shape) = target.concrete.contract_state_shape(&context) else {
        return Err(fault("a-context-has-a-state-record-shape").into());
    };
    let mut read = Vec::with_capacity(2);
    for record in std::iter::once(&recorded.pre_state).chain(recorded.post_state.as_ref()) {
        match state_read::read_state_record(record, &shape) {
            Ok(state) => read.push(state),
            Err(refusal) => return Ok(ReadDocument::NotReproduced(Some(refusal))),
        }
    }
    let Ok(pre) = target.concrete.contract_state_of_record(&read[0], &context) else {
        return Ok(ReadDocument::NotReproduced(None));
    };
    let case = match document.obligation {
        ContractObligation::Postcondition => return Ok(ReadDocument::NotReproduced(None)),
        ContractObligation::InitialState | ContractObligation::SimulationInitial => {
            // A premise: the recorded state is an initial state of the
            // subject, compared by the record the subject's state writes.
            let receiver = match &recorded.context_object {
                Some(reference) => match target.concrete.contract_reference_of(reference) {
                    Some(object) => Some(object),
                    None => return Ok(ReadDocument::NotReproduced(None)),
                },
                None => None,
            };
            let initial = target
                .concrete
                .initial_states()?
                .iter()
                .position(|initial| {
                    contract_target_state_record(
                        target,
                        initial.state(),
                        &context,
                        receiver.as_ref(),
                    )
                    .is_some_and(|record| record == recorded.pre_state)
                });
            let Some(index) = initial else {
                return Ok(ReadDocument::NotReproduced(None));
            };
            ContractCase::Initial(
                index,
                target
                    .concrete
                    .pre_state(pre, target.concrete.declared_anchor()),
            )
        }
        ContractObligation::Preservation
        | ContractObligation::Definedness
        | ContractObligation::SimulationStep => ContractCase::Declared(
            target
                .concrete
                .pre_state(pre, target.concrete.declared_anchor()),
        ),
    };
    // A step obligation replays the one application the document records:
    // its operation, its receiver and its recorded arguments.
    let receiver = match &recorded.context_object {
        Some(reference) => match target.concrete.contract_reference_of(reference) {
            Some(object) => Some(object),
            None => return Ok(ReadDocument::NotReproduced(None)),
        },
        None => None,
    };
    let application = Recorded {
        anchor: recorded.operation.clone().map(|node| node.0),
        receiver,
        arguments: RecordedArguments::Wire(
            recorded
                .arguments
                .iter()
                .map(|argument| (argument.parameter.clone(), argument.value.clone()))
                .collect(),
        ),
    };
    let wanted = serde_json::to_value(document).map_err(|_| fault("a-document-serializes"))?;
    let evaluated = match contract_target_violations(target, &case, Some(&application)) {
        Ok(evaluated) => evaluated,
        Err(
            error @ ContractCheckError::Expansion(ExpansionStop {
                allocation_requested: Some(_),
                ..
            }),
        ) => return Err(error),
        Err(ContractCheckError::Expansion(_)) => return Ok(ReadDocument::NotReproduced(None)),
        Err(ContractCheckError::Fault(fault)) => return Err(fault.into()),
    };
    for found in evaluated.violations {
        if found.obligation != document.obligation {
            continue;
        }
        let Ok(written) = contract_target_document(target, &found) else {
            continue;
        };
        if serde_json::to_value(&written).ok().as_ref() == Some(&wanted) {
            return Ok(ReadDocument::Reproduced(Box::new(
                ReproducedContractViolation {
                    counterexample: found,
                    implementation_document: None,
                },
            )));
        }
    }
    Ok(ReadDocument::NotReproduced(None))
}

/// The context of the executions of this claim's counterexample of
/// `obligation` (FSpec FR-485 "The context"); `None` for an obligation
/// the claim's form never records.
#[implements("FSpec-FR-485-AC-16")]
fn contract_target_document_context(
    target: &ContractTargetData<'_, '_>,
    obligation: ContractObligation,
) -> Result<Option<DeclarationKey>, InternalFault> {
    let stop = |stop: ContractCheckError| match stop {
        ContractCheckError::Fault(fault) => fault,
        ContractCheckError::Expansion(_) => fault("a-context-key-reads-no-budget"),
    };
    Ok(match (&target.claim.target, obligation) {
        (
            Target::Invariant { context, .. },
            ContractObligation::InitialState | ContractObligation::Preservation,
        )
        | (
            Target::Precondition { context, .. } | Target::Postcondition { context, .. },
            ContractObligation::Definedness,
        ) => Some(contract_target_context_key(target, context).map_err(stop)?),
        (Target::Simulation { row: None }, ContractObligation::SimulationInitial) => {
            target.concrete.simulation_initial_context()
        }
        (Target::Simulation { row: Some(source) }, ContractObligation::SimulationStep) => {
            let operation = target
                .simulation
                .and_then(|simulation| simulation.operations.get(*source).cloned().flatten())
                .ok_or_else(|| fault("a-simulation-row-is-an-operation-row"))?;
            Some(contract_target_context_key(target, &operation.declaring).map_err(stop)?)
        }
        _ => None,
    })
}

/// The FR-485 state record `state` writes for an execution of `context`
/// whose context object is `object`, as a document carries it.
#[implements("FSpec-FR-485-AC-15")]
fn contract_target_state_record(
    target: &ContractTargetData<'_, '_>,
    state: &ModelState,
    context: &DeclarationKey,
    object: Option<&ObjectReference>,
) -> Option<serde_json::Value> {
    let reads = target
        .concrete
        .contract_item_reads(&target.claim.claim)
        .ok()?;
    let mut record = target
        .concrete
        .contract_state_record(state, context, object, &reads)
        .ok()?;
    fsl_eval::simulation::model::respell_references(&mut record).ok()?;
    Some(record)
}

/// The index of the subject's initial state equal to `state`, by state
/// key.
#[implements("FSpec-FR-485-AC-18")]
fn contract_target_initial_index(
    target: &ContractTargetData<'_, '_>,
    state: &ModelState,
) -> Result<Option<usize>, ContractCheckError> {
    let key = contract_target_key(target, state)?;
    for (index, initial) in target.concrete.initial_states()?.iter().enumerate() {
        if contract_target_key(target, initial.state())? == key {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

fn contract_target_key(
    target: &ContractTargetData<'_, '_>,
    state: &ModelState,
) -> Result<Vec<u8>, InternalFault> {
    target
        .concrete
        .state_key_of(state)
        .map(|(key, _)| key)
        .map_err(|_| fault("state-encodes"))
}

/// The FR-101 value keys of `values`, which compare as the values do.
fn contract_target_values(
    target: &ContractTargetData<'_, '_>,
    values: &[Value],
) -> Result<Vec<Vec<u8>>, InternalFault> {
    values
        .iter()
        .map(|value| {
            target
                .concrete
                .value_key(value)
                .map_err(|_| fault("value-encodes"))
        })
        .collect()
}

/// Whether `found` is the violation `recorded` names: the same
/// obligation, transition, pre-state, post-state and cause.
#[implements("FSpec-FR-483-AC-3")]
fn contract_target_same(
    target: &ContractTargetData<'_, '_>,
    found: &ContractCounterexample,
    recorded: &ContractCounterexample,
) -> Result<bool, InternalFault> {
    if found.obligation != recorded.obligation || found.undefined != recorded.undefined {
        return Ok(false);
    }
    let ([found], [recorded]) = (found.executions.as_slice(), recorded.executions.as_slice())
    else {
        return Ok(false);
    };
    if found.transition != recorded.transition
        || contract_target_values(target, &found.arguments)?
            != contract_target_values(target, &recorded.arguments)?
        || contract_target_values(target, found.result.as_slice())?
            != contract_target_values(target, recorded.result.as_slice())?
        || contract_target_key(target, &found.pre_state)?
            != contract_target_key(target, &recorded.pre_state)?
    {
        return Ok(false);
    }
    Ok(match (&found.post_state, &recorded.post_state) {
        (None, None) => true,
        (Some(left), Some(right)) => {
            contract_target_key(target, left)? == contract_target_key(target, right)?
        }
        _ => false,
    })
}

/// Every violation at `case`, with the checks it made and whether a
/// reading was open.
fn contract_target_violations(
    target: &ContractTargetData<'_, '_>,
    case: &ContractCase,
    recorded: Option<&Recorded>,
) -> Result<Evaluated, ContractCheckError> {
    match &target.claim.target {
        Target::Invariant { clause, context } => {
            contract_target_invariant(target, case, clause.clone(), context.clone(), recorded)
        }
        Target::Precondition { clause, context } => contract_target_precondition(
            target,
            case.state(),
            clause.clone(),
            context.clone(),
            recorded,
        ),
        Target::Postcondition {
            clause,
            context,
            operation,
        } => contract_target_postcondition(
            target,
            case.state(),
            clause.clone(),
            context.clone(),
            operation,
            recorded,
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
                    contract_target_simulation_initial(target, refinement, *index, state)
                }
                (Some(source), ContractCase::Declared(state)) => {
                    contract_target_simulation_step(target, refinement, *source, state, recorded)
                }
                _ => Ok(Evaluated::default()),
            }
        }
    }
}

/// The `state`/`operation_anchor` node of the operation `name` that
/// `declaring` declares, from the concrete system's admitted input.
#[implements("FR-940-AC-28")]
fn contract_target_anchor_of(
    target: &ContractTargetData<'_, '_>,
    declaring: &EffectiveId,
    name: &str,
) -> Option<NodeKey> {
    target
        .concrete
        .input()
        .contract_operation(declaring, name)
        .ok()
        .flatten()
        .map(|(anchor, _)| anchor)
}

/// The application of `operation` (its declaring type, name and anchor)
/// at `state` over receivers of the type `receiver`: every application
/// when nothing is replayed, else the one `recorded` names alone (FSpec
/// FR-485 "Replay"), and none when it records another operation or an
/// argument vector that is not this operation's.
#[implements("FSpec-FR-485-AC-18")]
fn contract_target_operation_cases(
    target: &ContractTargetData<'_, '_>,
    state: &ModelSimState,
    (declaring, name, anchor): (&EffectiveId, &str, Option<&NodeKey>),
    receiver: EffectiveId,
    recorded: Option<&Recorded>,
    select: &dyn Fn(NodeKey) -> bool,
) -> Result<OperationCases, ContractCheckError> {
    let Some(recorded) = recorded else {
        return Ok(target.concrete.operation_cases(
            state,
            declaring.clone(),
            name,
            receiver,
            select,
        )?);
    };
    Ok(
        match contract_target_bound(target, recorded, declaring, name, anchor) {
            Some(bound) => target.concrete.operation_cases_bound(
                state,
                declaring.clone(),
                name,
                receiver,
                &bound,
                select,
            )?,
            None => OperationCases::default(),
        },
    )
}

/// The application `recorded` names, when it records the operation
/// `name` of `declaring` (whose anchor is `anchor`) and one typed value
/// per parameter of it.
#[implements("FSpec-FR-485-AC-18")]
fn contract_target_bound(
    target: &ContractTargetData<'_, '_>,
    recorded: &Recorded,
    declaring: &EffectiveId,
    name: &str,
    anchor: Option<&NodeKey>,
) -> Option<BoundApplication> {
    if recorded.anchor.as_ref() != anchor {
        return None;
    }
    let arguments = match &recorded.arguments {
        RecordedArguments::Values(values) => values.clone(),
        RecordedArguments::Wire(arguments) => {
            let arguments: Vec<(&str, &serde_json::Value)> = arguments
                .iter()
                .map(|(parameter, value)| (parameter.as_str(), value))
                .collect();
            target
                .concrete
                .contract_arguments_of(declaring, name, &arguments)?
        }
    };
    Some(BoundApplication {
        receiver: recorded.receiver.clone(),
        arguments,
    })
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
) -> Result<Option<bool>, ContractCheckError> {
    Ok(
        match contract_target_premise_outcome(target, state, holds_for)? {
            ContractPremiseOutcome::Holds => Some(true),
            ContractPremiseOutcome::DoesNotHold => Some(false),
            ContractPremiseOutcome::Undecided(_) => None,
        },
    )
}

/// The common FR-485 premises with the exact evaluator outcome retained for
/// consumers that must report a typed stop instead of a completed mismatch.
pub(super) enum ContractPremiseOutcome {
    /// Every applicable invariant and unit bound holds.
    Holds,
    /// An applicable invariant or unit bound is complete and false.
    DoesNotHold,
    /// An applicable invariant did not decide.
    Undecided(std::sync::Arc<ClauseOutcome>),
}

pub(super) fn contract_target_premise_outcome(
    target: &ContractTargetData<'_, '_>,
    state: &ModelSimState,
    holds_for: impl Fn(&ContractClause) -> bool,
) -> Result<ContractPremiseOutcome, ContractCheckError> {
    let clauses = target.concrete.contract_clauses();
    let mut undecided = None;
    for finding in target.concrete.invariant_findings_at(state)? {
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
            None => return Ok(ContractPremiseOutcome::DoesNotHold),
            Some(outcome) if undefined_of(outcome).is_some() => {
                return Ok(ContractPremiseOutcome::DoesNotHold)
            }
            Some(outcome) => {
                undecided.get_or_insert_with(|| std::sync::Arc::clone(outcome));
            }
        }
    }
    Ok(match undecided {
        Some(evaluation) => ContractPremiseOutcome::Undecided(evaluation),
        None => ContractPremiseOutcome::Holds,
    })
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
    context: DeclarationKey,
    operation: Option<(EffectiveId, &str)>,
    pre: &ModelSimState,
    step: ExecutionStep,
) -> ContractExecution {
    let operation =
        operation.and_then(|(declaring, name)| contract_target_anchor_of(target, &declaring, name));
    contract_target_execution_anchor(context, operation, pre, step)
}

#[implements("FSpec-FR-485-AC-10")]
fn contract_target_execution_anchor(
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

#[implements("FSpec-FR-485-AC-10")]
fn contract_target_violation(
    target: &ContractTargetData<'_, '_>,
    obligation: ContractObligation,
    execution: ContractExecution,
    undefined: Option<UndefinedCause>,
) -> ContractCounterexample {
    ContractCounterexample {
        obligation,
        violated: target.claim.claim.clone(),
        bound: false,
        executions: vec![execution],
        undefined,
    }
}

/// The invariant `name`'s reading at `state` over every object of its
/// context: `Ok(Some((None, object)))` false for `object`,
/// `Ok(Some((Some(cause), object)))` undefined for it, `Ok(None)` true,
/// `Err(())` decided nothing.
fn contract_target_goal(
    target: &ContractTargetData<'_, '_>,
    state: &ModelSimState,
    name: &str,
) -> Result<GoalReading, ContractCheckError> {
    Ok(contract_target_goals(target, state, name)?.map(|failing| failing.into_iter().next()))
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
) -> Result<Result<Vec<Failing>, ()>, ContractCheckError> {
    let mut open = false;
    let mut failing = Vec::new();
    for finding in target.concrete.invariant_findings_at(state)? {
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

#[implements("FSpec-FR-485-AC-2")]
#[implements("FSpec-FR-485-AC-3")]
#[implements("FSpec-FR-485-AC-18")]
fn contract_target_invariant(
    target: &ContractTargetData<'_, '_>,
    case: &ContractCase,
    clause: NodeKey,
    context: EffectiveId,
    recorded: Option<&Recorded>,
) -> Result<Evaluated, ContractCheckError> {
    let name = contract_target_clause(target, clause)?.name;
    let mut evaluated = Evaluated::default();
    match case {
        ContractCase::Initial(_, state) => {
            evaluated.checks = 1;
            // One violation per object the clause fails at: the arm
            // reports the first, and a replay evaluates the obligation
            // at the object the counterexample names (FR-485-AC-18).
            match contract_target_goals(target, state, &name)? {
                Ok(failing) => {
                    for (undefined, object) in failing {
                        let mut execution = contract_target_execution(
                            target,
                            contract_target_context_key(target, &context)?,
                            None,
                            state,
                            ExecutionStep::default(),
                        );
                        execution.subject = Some(object);
                        evaluated.violations.push(contract_target_violation(
                            target,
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
            match contract_target_premises(target, state, |premise| premise.context == context)? {
                Some(true) => {}
                Some(false) => return Ok(evaluated),
                None => {
                    evaluated.undecided = true;
                    return Ok(evaluated);
                }
            }
            for (declaring, operation) in target.concrete.context_operations(context.clone()) {
                let anchor = contract_target_anchor_of(target, &declaring, &operation);
                let cases = contract_target_operation_cases(
                    target,
                    state,
                    (&declaring, &operation, anchor.as_ref()),
                    context.clone(),
                    recorded,
                    &|_| true,
                )?;
                open_contracts(&cases, &mut evaluated);
                for step in cases.steps {
                    evaluated.checks += 1;
                    match contract_target_goal(target, &step.post, &name)? {
                        Ok(None) => {}
                        Ok(Some((undefined, _))) => {
                            evaluated.violations.push(contract_target_violation(
                                target,
                                ContractObligation::Preservation,
                                contract_target_execution(
                                    target,
                                    contract_target_context_key(target, &context)?,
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
                            ))
                        }
                        Err(()) => evaluated.undecided = true,
                    }
                }
            }
        }
    }
    Ok(evaluated)
}

#[implements("FSpec-FR-485-AC-18")]
fn contract_target_precondition(
    target: &ContractTargetData<'_, '_>,
    state: &ModelSimState,
    clause: NodeKey,
    context: EffectiveId,
    recorded: Option<&Recorded>,
) -> Result<Evaluated, ContractCheckError> {
    let mut evaluated = Evaluated::default();
    match contract_target_premises(target, state, |premise| premise.context == context)? {
        Some(true) => {}
        Some(false) => return Ok(evaluated),
        None => {
            evaluated.undecided = true;
            return Ok(evaluated);
        }
    }
    let operation = contract_target_clause(target, clause.clone())?.operation;
    let cases = match recorded {
        None => target.concrete.precondition_cases(state, clause)?,
        Some(recorded) => {
            let bound = operation.as_ref().and_then(|(declaring, name)| {
                contract_target_bound(
                    target,
                    recorded,
                    declaring,
                    name,
                    contract_target_anchor_of(target, declaring, name).as_ref(),
                )
            });
            match bound {
                Some(bound) => target
                    .concrete
                    .precondition_cases_bound(state, clause, &bound)?,
                None => Vec::new(),
            }
        }
    };
    for case in cases {
        evaluated.checks += 1;
        let Some(outcome) = case.undecided else {
            continue;
        };
        match undefined_of(&outcome) {
            Some(cause) => evaluated.violations.push(contract_target_violation(
                target,
                ContractObligation::Definedness,
                contract_target_execution(
                    target,
                    contract_target_context_key(target, &context)?,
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
            )),
            None => evaluated.undecided = true,
        }
    }
    Ok(evaluated)
}

#[implements("FSpec-FR-485-AC-4")]
#[implements("FSpec-FR-485-AC-18")]
fn contract_target_postcondition(
    target: &ContractTargetData<'_, '_>,
    state: &ModelSimState,
    clause: NodeKey,
    context: EffectiveId,
    (declaring, operation): &(EffectiveId, String),
    recorded: Option<&Recorded>,
) -> Result<Evaluated, ContractCheckError> {
    let mut evaluated = Evaluated::default();
    match contract_target_premises(target, state, |premise| premise.context == context)? {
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
    let anchor = contract_target_anchor_of(target, declaring, operation);
    let cases = contract_target_operation_cases(
        target,
        state,
        (declaring, operation, anchor.as_ref()),
        context.clone(),
        recorded,
        &select,
    )?;
    evaluated.checks = cases.enabled;
    for contract in cases.undecided {
        let undefined = undefined_of(&contract.evaluation);
        match (contract.clause == name, contract.post, undefined) {
            (true, Some((post, result)), Some(cause)) => {
                evaluated.violations.push(contract_target_violation(
                    target,
                    ContractObligation::Definedness,
                    contract_target_execution(
                        target,
                        contract_target_context_key(target, &context)?,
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
) -> Result<Evaluated, ContractCheckError> {
    let abstract_system = contract_target_systems(target)?;
    let mut evaluated = Evaluated::default();
    match contract_target_premises(target, state, |_| true)? {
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
    );
    contract_target_judge(
        target,
        verdict,
        ContractObligation::SimulationInitial,
        || {
            contract_target_execution(
                target,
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

#[implements("FSpec-FR-485-AC-21")]
#[implements("FSpec-FR-485-AC-9")]
fn contract_target_simulation_step(
    target: &ContractTargetData<'_, '_>,
    refinement: &dyn RefinementRead,
    source: usize,
    state: &ModelSimState,
    recorded: Option<&Recorded>,
) -> Result<Evaluated, ContractCheckError> {
    let abstract_system = contract_target_systems(target)?;
    let mut evaluated = Evaluated::default();
    let operation = target
        .simulation
        .and_then(|simulation| simulation.operations.get(source).cloned().flatten())
        .ok_or_else(|| ContractCheckError::Fault(fault("a-simulation-row-is-an-operation-row")))?;
    match contract_target_premises(target, state, |_| true)? {
        Some(true) => {}
        Some(false) => return Ok(evaluated),
        None => {
            evaluated.undecided = true;
            return Ok(evaluated);
        }
    }
    let cases = contract_target_operation_cases(
        target,
        state,
        (
            &operation.declaring,
            &operation.name,
            Some(&operation.anchor),
        ),
        operation.declaring.clone(),
        recorded,
        &|_| true,
    )?;
    open_contracts(&cases, &mut evaluated);
    let mut steps = cases.steps.into_iter();
    let Some(first) = steps.next() else {
        return Ok(evaluated);
    };
    let context = contract_target_context_key(target, &operation.declaring)?;
    let history = initial_history(refinement, target.concrete, state.state());
    let position = match map_state(
        refinement,
        target.concrete,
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
                    return Err(ContractCheckError::Fault(fault(
                        "the-refinements-own-systems-map",
                    )));
                }
            };
            let unmapped = RefinementPosition {
                concrete_protocol: None,
                concrete: state.state().clone(),
                history: initial_history(refinement, target.concrete, state.state()),
                abstract_states: Vec::new(),
                candidate_clock_blocks: Vec::new(),
                abstract_protocol_states: Vec::new(),
            };
            let abstract_arguments = abstract_step_arguments(
                refinement,
                (target.concrete, abstract_system),
                &unmapped,
                &ConcreteStep {
                    position: 1,
                    transition: Some(
                        &crate::certificate::simulation::vocabulary::ConcreteTransition::Model(
                            first.transition.clone(),
                        ),
                    ),
                    post: &first.post,
                },
            );
            let OperationStepParts {
                transition,
                arguments,
                result,
                post,
            } = OperationStepParts::from(first);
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
            );
            execution.abstract_arguments = abstract_arguments;
            evaluated.violations.push(contract_target_violation(
                target,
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
            (target.concrete, abstract_system),
            &position,
            &ConcreteStep {
                position: 1,
                transition: Some(
                    &crate::certificate::simulation::vocabulary::ConcreteTransition::Model(
                        step.transition.clone(),
                    ),
                ),
                post: &step.post,
            },
        );
        let verdict = check_step(
            refinement,
            target.concrete,
            abstract_system,
            &position,
            &ConcreteStep {
                position: 1,
                transition: Some(
                    &crate::certificate::simulation::vocabulary::ConcreteTransition::Model(
                        step.transition.clone(),
                    ),
                ),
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
        contract_target_judge(
            target,
            verdict,
            ContractObligation::SimulationStep,
            || {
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
                );
                execution.abstract_arguments = abstract_arguments;
                execution
            },
            &mut evaluated,
        )?;
    }
    Ok(evaluated)
}

/// Record what a refinement step verdict says about the rule (FSpec
/// FR-485 "Simulation": a violation is `refuted`, never `inconclusive`;
/// a row that is undefined or undetermined is a violation).
#[implements("FSpec-FR-485-AC-9")]
fn contract_target_judge(
    target: &ContractTargetData<'_, '_>,
    verdict: StepVerdict,
    obligation: ContractObligation,
    execution: impl FnOnce() -> ContractExecution,
    evaluated: &mut Evaluated,
) -> Result<(), ContractCheckError> {
    match verdict {
        StepVerdict::Passes { .. } => {}
        StepVerdict::Fails(_) | StepVerdict::Undetermined(Undetermined::Mapping(_)) => {
            evaluated.violations.push(contract_target_violation(
                target,
                obligation,
                execution(),
                None,
            ));
        }
        StepVerdict::Undefined(undefined) => {
            evaluated.violations.push(contract_target_violation(
                target,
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
        StepVerdict::NativeConstruction(stop) => return Err(ContractCheckError::Expansion(stop)),
        StepVerdict::Cancelled(_) => {
            return Err(ContractCheckError::Expansion(ExpansionStop {
                allocation_requested: None,
                cause: filament_semantic_value::catalog::CatalogCode::new(
                    "cancelled",
                    "caller-cancelled",
                ),
                limit: None,
            }));
        }
        StepVerdict::Stopped(_) => {
            return Err(ContractCheckError::Expansion(ExpansionStop {
                allocation_requested: None,
                cause: filament_semantic_value::catalog::CatalogCode::new(
                    "resource_exhausted",
                    "insufficient-next-charge",
                ),
                limit: None,
            }));
        }
        StepVerdict::Fault(fault) => return Err(ContractCheckError::Fault(fault)),
    }
    Ok(())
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
/// The original contract walk stopped before producing a case or verdict.
#[derive(Clone, Debug, thiserror::Error)]
pub enum ContractCheckError {
    /// Preserve the complete original expansion stop, including physical
    /// allocation metadata when no configured limit was involved.
    #[error("contract construction stopped: {0:?}")]
    Expansion(ExpansionStop),
    /// The original evaluator or contract-walk invariant failed.
    #[error("internal fault: {0:?}")]
    Fault(InternalFault),
}

impl From<InternalFault> for ContractCheckError {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

impl From<ExpansionStop> for ContractCheckError {
    fn from(stop: ExpansionStop) -> Self {
        Self::Expansion(stop)
    }
}
