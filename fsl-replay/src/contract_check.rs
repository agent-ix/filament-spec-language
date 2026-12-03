// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-483 and FR-485: the native evaluation of one case for the
//! `operation-contract` check arm, and the replay of the arm's
//! counterexample.
//!
//! The arm decides a claim over a checked package's model by evaluating its
//! form at every *case*: an initial state for the initial-state obligations,
//! and a pre-state of the declared types for the others (FR-485 "Common
//! premises"). This module owns that evaluation, so the arm in `fsl-analyze`
//! and the replay of the arm's counterexample run one code path:
//!
//! * [`select_contract`] reads the claim's form from its node and
//!   occurrence (FR-485 "Forms") and refuses a claim that selects none, or a
//!   bound item that reads an element with no abstraction binding;
//! * [`ContractTarget::evaluate`] evaluates one [`ContractCase`];
//! * [`ContractTarget::replay`] re-evaluates a counterexample's case and
//!   returns a [`ReproducedContractViolation`] only when the same violation
//!   recurs, the only evidence
//!   [`crate::TerminalRecord::refuted_by_contract`] accepts.
//!
//! The arm holds no implementation engine (FSpec FR-485 "The oracle"): an
//! item whose operation has an FR-353 implementation binding is not run, and
//! a `frame` item with none has no contract-level reading. Every
//! counterexample it writes has `bound` `false` and is replayed on the
//! recorded values by the native evaluator. A step relation's
//! operation-contract item exists only when every execution is bound
//! (ADR-023 XC-1), so the `step-relation` form always settles
//! `no-implementation-engine`.

use filament_checked::key::DeclarationKey;
use filament_contract_model::CheckedOccurrenceRole;
use filament_exact::{EffectiveId, Identifier, NodeKey, ObjectReference, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::step_simulation::StepObligation;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_eval::simulation::model::{
    BoundApplication, ClauseOutcome, ContractClause, ContractClauseKind, DeclaredStates,
    ModelFinding, ModelSimState, ModelSystem, OperationCases,
};
use fsl_eval::simulation::ExpansionStop;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::node_wire::NodeId;
use fsl_foundation::serde_object::required_nullable;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{AbstractionKey, Capability, CheckedAbstractionRelation, OperationKey};
use fsl_semantics::model::observation::DocumentRef;
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

pub mod state_read;

use fsl_eval::simulation::model::{ContractExecutionSource, ContractStateError};

use crate::refinement::{
    abstract_step_arguments, check_initial, check_step, initial_history, map_state, ConcreteStep,
    MappingFailure, RefinementPosition, RefinementRead, RefinementWorld, StepVerdict, Undetermined,
};

/// The claim form a target selects (FSpec FR-485 "Forms").
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ContractForm {
    /// An invariant clause: `initial-state` and `preservation`.
    Invariant,
    /// A `pre` or `post` clause.
    Clause,
    /// An operation's frame.
    Frame,
    /// A step relation every execution of which is bound.
    StepRelation,
    /// A refinement's per-step simulation obligation.
    Simulation,
}

impl ContractForm {
    /// The form's wire spelling (FSpec FR-485 "Forms").
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Invariant => "invariant",
            Self::Clause => "clause",
            Self::Frame => "frame",
            Self::StepRelation => "step-relation",
            Self::Simulation => "simulation",
        }
    }
}

/// Why the arm does not decide an item (FSpec FR-483 `unsupported`, whose
/// `detail.reason` names it).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ContractCheckUnsupported {
    /// The item's operation has an implementation binding, and the arm
    /// holds no implementation engine (FR-485 "Clause", "Frame").
    NoImplementationEngine,
    /// A `frame` item whose operation has no implementation binding: the
    /// contract relation assumes the frame (FR-485 "Frame"); or a
    /// `simulation` item over a refinement that declares a hidden field, a
    /// history field or an `any` row, which has no per-step reading
    /// (FR-485 "Simulation", FR-485-AC-14).
    NoContractLevelReading,
    /// The model's pre-states hold a relationship extent, which the arm does
    /// not range over.
    RelationshipState,
    /// The model holds a clock member, which has no value domain here.
    ClockMember,
    /// A field of the model has no finite domain.
    FieldDomain,
}

impl ContractCheckUnsupported {
    /// The reason's wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NoImplementationEngine => "no-implementation-engine",
            Self::NoContractLevelReading => "no-contract-level-reading",
            Self::RelationshipState => "relationship-state-not-enumerable",
            Self::ClockMember => "clock-member-not-enumerable",
            Self::FieldDomain => "field-domain-not-enumerable",
        }
    }
}

/// Why a claim selects no checkable target.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ContractSelection {
    /// The claim's node and occurrence select none of the forms, or a node
    /// the package does not hold: `declined` `invalid-input` (FSpec FR-483
    /// "The check input").
    NoForm,
    /// The package lacks a node the form requires: `declined`
    /// `incomplete-input`.
    MissingNode,
    /// A bound item reads an element the FR-353 abstraction relation does
    /// not bind: `declined` `incomplete-input`, `missing_declaration`/
    /// `missing-name` naming the element (FSpec FR-485 "The oracle").
    Unbound(AbstractionKey),
    /// A broken invariant of the checked package; the item settles `failed`.
    Fault(InternalFault),
}

/// The step-dependent parts of a [`ContractExecution`]; absent for an initial
/// state.
#[derive(Default)]
struct ExecutionStep {
    transition: Option<ModelTransition>,
    arguments: Vec<Value>,
    result: Option<Value>,
    post: Option<ModelState>,
}

/// The authenticated identity of a concrete operation used by a simulation row.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractOperationIdentity {
    /// The operation's declaring type.
    pub declaring: EffectiveId,
    /// The operation's declared name.
    pub name: String,
    /// The operation anchor in its owning checked package.
    pub anchor: NodeKey,
}

/// Route-owned refinement facts needed by the shared simulation checker.
pub trait ContractSimulationInput {
    /// The exact checked or admitted refinement form.
    fn refinement(&self) -> &dyn RefinementRead;
    /// Whether FR-146's simulation proof obligations are eligible.
    fn proof_eligible(&self) -> bool;
    /// The authenticated concrete operation identity for step row `row`.
    fn operation(&self, row: usize) -> Option<ContractOperationIdentity>;
    /// The abstract package world selected by the refinement.
    fn world(&self) -> &dyn RefinementWorld;
    /// The admitted initial snapshots for the abstract subject.
    fn abstract_initial(&self) -> &[DocumentRef];
    /// Encode a typed value under the route's admitted model type environment.
    fn typed_value_json(&self, value: &Value) -> Option<serde_json::Value>;
}

/// The subject selected for one operation-contract claim (FSpec FR-485).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ContractSubject {
    /// An invariant clause.
    Invariant {
        /// The selected invariant clause node.
        clause: NodeKey,
        /// The object type whose state the clause observes.
        context: EffectiveId,
    },
    /// A precondition: its definedness under premises 1 to 3.
    Precondition {
        /// The selected precondition clause node.
        clause: NodeKey,
        /// The object type whose operation the clause constrains.
        context: EffectiveId,
    },
    /// A postcondition: its definedness under the pre-state and frame
    /// premises.
    Postcondition {
        /// The selected postcondition clause node.
        clause: NodeKey,
        /// The object type whose operation the clause constrains.
        context: EffectiveId,
        /// The operation's declaring type and name.
        operation: (EffectiveId, String),
    },
    /// An operation's frame.
    Frame,
    /// A rule of a refinement that declares a hidden field, a history field
    /// or an `any` row: it has no per-step reading (FSpec FR-485
    /// "Simulation", FR-485-AC-14).
    NotStepSimulable,
    /// A bound step relation; it is always bound, so never evaluated.
    StepRelation,
    /// A refinement's initial-state rule (ordinal 0) or step row `source`.
    Simulation {
        /// The selected step row, or `None` for the initial-state rule.
        row: Option<usize>,
    },
}

type Target = ContractSubject;

/// A claim's form and target over one checked package (FSpec FR-485
/// "Forms").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractClaim {
    /// The generated claim occurrence.
    pub claim: OccurrenceKey,
    /// The claim's form.
    pub form: ContractForm,
    /// The subject the form selects.
    pub target: Target,
    /// Whether the item's operation has an implementation binding.
    pub bound: bool,
}

impl ContractClaim {
    /// The claim's `{node, occurrence}`, the locus of every `where`.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.claim
    }

    /// The claim's form.
    pub fn form(&self) -> ContractForm {
        self.form
    }

    /// The subject selected for this claim's form: its clause and context,
    /// operation, frame, step relation, or simulation row.
    pub fn subject(&self) -> &ContractSubject {
        &self.target
    }

    /// Whether the item's operation has an FR-353 implementation binding.
    pub fn bound(&self) -> bool {
        self.bound
    }

    /// Why the arm does not decide the claim, when its form alone says so:
    /// a bound item (no implementation engine); an unbound frame, or a rule
    /// of a refinement that declares a hidden field, a history field or an
    /// `any` row (no contract-level reading, FSpec FR-485-AC-6 and
    /// FR-485-AC-14). Read before any model system is opened, so no check
    /// runs and no counterexample is recorded.
    #[implements("FR-940-AC-55")]
    pub fn refusal(&self) -> Option<ContractCheckUnsupported> {
        if self.bound {
            return Some(ContractCheckUnsupported::NoImplementationEngine);
        }
        match self.target {
            Target::Frame => Some(ContractCheckUnsupported::NoContractLevelReading),
            Target::NotStepSimulable => Some(ContractCheckUnsupported::NoContractLevelReading),
            _ => None,
        }
    }
}

fn fault(invariant: &'static str) -> InternalFault {
    InternalFault::new("contract-check", invariant)
}

/// The FR-353 key of the operation `name` that `declaring` declares.
fn operation_key(
    package: &CheckedPackage,
    declaring: EffectiveId,
    name: &str,
) -> Result<OperationKey, ContractSelection> {
    let graph = package.graph();
    Ok(OperationKey {
        declaring: graph
            .object_type_key(declaring)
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
    let graph = package.graph();
    let role = fsl_package::occurrence_role(claim.origin().role().as_str())
        .ok_or(ContractSelection::NoForm)?;
    // A refinement node is minted beside the semantic graph (FR-375), so a
    // `generated` claim is matched by occurrence, not resolved.
    let refinement = graph.refinements().iter().find(|refinement| {
        refinement
            .v2_emission()
            .is_ok_and(|emission| emission.identity == *claim.node())
    });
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
            let refinement = refinement.ok_or(ContractSelection::NoForm)?;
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
                .step_relations()
                .iter()
                .any(|relation| relation.identity() == Some(node.clone())) =>
        {
            step_relation(package, claim, node.clone())
        }
        (CheckedOccurrenceRole::Claim, Some(node)) => {
            let clause = graph
                .state_clauses()
                .iter()
                .find(|clause| clause.identity() == *node && clause.claim() == claim.origin())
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
                        context,
                    },
                    false,
                ));
            }
            let operation = clause.operation().ok_or(ContractSelection::MissingNode)?;
            let name = operation.declaration.name().to_owned();
            let key = operation_key(package, operation.declaring.clone(), &name)?;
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
                    operation: (operation.declaring.clone(), name),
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
            if operation.declaration.effect().is_empty() {
                return Err(ContractSelection::NoForm);
            }
            let key = operation_key(
                package,
                operation.declaring.clone(),
                operation.declaration.name(),
            )?;
            let elements = [AbstractionKey::Object(key.declaring.clone())];
            let bound = binding(relation, &key, elements)?;
            Ok(selected(ContractForm::Frame, Target::Frame, bound))
        }
        (CheckedOccurrenceRole::Generated, _) => {
            let entry = graph
                .refinements()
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
                        .filter(|source| *source < graph.refinements()[refinement].steps().len())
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
    let graph = package.graph();
    let relation = graph
        .step_relations()
        .iter()
        .find(|relation| relation.identity() == Some(node.clone()))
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
    for (_, operation) in relation.executions() {
        bound &= binding(relation_bindings, operation, elements.iter().cloned())?;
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
    let names = package.graph().refinements().iter().any(|refinement| {
        !refinement.proof_eligible()
            && usize::try_from(ordinal).is_ok_and(|ordinal| ordinal <= refinement.steps().len())
            && refinement
                .v2_emission()
                .is_ok_and(|emission| emission.identity == *claim.node())
    });
    if names {
        Ok(())
    } else {
        Err(ContractSelection::NoForm)
    }
}

/// One case the arm evaluates (FSpec FR-485 "Common premises").
#[derive(Clone, Debug)]
pub enum ContractCase {
    /// An initial state of the subject, at its index in the subject's list.
    Initial(usize, ModelSimState),
    /// A pre-state of the declared types.
    Declared(ModelSimState),
}

impl ContractCase {
    fn state(&self) -> &ModelSimState {
        match self {
            Self::Initial(_, state) | Self::Declared(state) => state,
        }
    }
}

/// An invariant's reading at a state: the object it fails for, with why it
/// has no value when it has none.
type GoalReading = Result<Option<Failing>, ()>;

/// An object an invariant fails at, with why it has no value when it has
/// none.
type Failing = (Option<UndefinedCause>, ObjectReference);

/// The obligation a violation names (FSpec FR-485 "Counterexample").
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ContractObligation {
    /// An invariant false or undefined in an initial state.
    InitialState,
    /// An invariant false or undefined after an operation of its context.
    Preservation,
    /// A clause undefined under its premises.
    Definedness,
    /// A refinement's initial-state rule.
    SimulationInitial,
    /// A refinement's step-row rule.
    SimulationStep,
}

impl ContractObligation {
    /// The obligation's wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InitialState => "initial-state",
            Self::Preservation => "preservation",
            Self::Definedness => "definedness",
            Self::SimulationInitial => "simulation-initial",
            Self::SimulationStep => "simulation-step",
        }
    }
}

/// The `type` of a `contract-counterexample` document.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ContractCounterexampleTag {
    /// The one value.
    #[serde(rename = "contract-counterexample")]
    ContractCounterexample,
}

/// A `{node, occurrence}` locus as a document writes it.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DocumentLocus {
    /// The node.
    pub node: NodeId,
    /// The node's occurrence.
    pub occurrence: DocumentOccurrence,
}

/// An occurrence as a document writes it.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DocumentOccurrence {
    /// The occurrence role.
    pub role: String,
    /// The ordinal among the node's occurrences of that role.
    pub ordinal: u64,
}

impl DocumentLocus {
    /// The locus of the occurrence of `node` at `origin`.
    pub fn new(node: &NodeKey, origin: &filament_exact::Origin) -> Self {
        Self {
            node: NodeId(node.clone()),
            occurrence: DocumentOccurrence {
                role: origin.role().to_string(),
                ordinal: origin.ordinal(),
            },
        }
    }
}

/// One `{parameter, value}` of an execution.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DocumentArgument {
    /// The parameter's declaration identity text.
    pub parameter: String,
    /// The argument as an FR-181 typed value.
    pub value: serde_json::Value,
}

/// One execution of a `contract-counterexample` document.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContractExecutionDocument {
    /// The operation's anchor node; `null` for an initial-state violation.
    #[serde(deserialize_with = "required_nullable")]
    pub operation: Option<NodeId>,
    /// The FR-181 `reference` of the context object in the maps of
    /// `pre_state`, or `null` (FSpec FR-485 "The context object").
    #[serde(deserialize_with = "required_nullable")]
    pub context_object: Option<serde_json::Value>,
    /// The pre-state as an FR-181 typed `record`.
    pub pre_state: serde_json::Value,
    /// The arguments, in parameter order.
    pub arguments: Vec<DocumentArgument>,
    /// The typed result, or `null`.
    #[serde(deserialize_with = "required_nullable")]
    pub result: Option<serde_json::Value>,
    /// The post-state's typed `record`; `null` when the obligation reads none.
    #[serde(deserialize_with = "required_nullable")]
    pub post_state: Option<serde_json::Value>,
    /// A `simulation-step` execution's abstract operation arguments, in
    /// declaration order; absent for every other obligation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub abstract_arguments: Option<Vec<DocumentArgument>>,
}

/// The FSpec FR-485 `contract-counterexample` document: the one declared type
/// every writer builds and every strict reader decodes (ADR-037).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContractCounterexampleDocument {
    /// Always `contract-counterexample`.
    #[serde(rename = "type")]
    pub kind: ContractCounterexampleTag,
    /// The violated obligation.
    pub obligation: ContractObligation,
    /// The clause or rule that is false or undefined.
    pub violated: DocumentLocus,
    /// Whether the item's oracle is a bound implementation.
    pub bound: bool,
    /// One entry per execution.
    pub executions: Vec<ContractExecutionDocument>,
}

/// One execution of a `contract-counterexample` (FSpec FR-485
/// "Counterexample").
#[derive(Clone, Debug)]
pub struct ContractExecution {
    /// The operation's `state`/`operation_anchor` node; `None` for an
    /// initial-state violation, or an operation no clause names.
    pub operation: Option<NodeKey>,
    /// The application's transition identity; `None` for an initial-state
    /// violation.
    pub transition: Option<ModelTransition>,
    /// The context object whose record the states are written as; `None`
    /// when only the state's one object can be it.
    pub subject: Option<ObjectReference>,
    /// The execution's context type (FSpec FR-485 "The context").
    pub context: DeclarationKey,
    /// The abstract operation's arguments of a `simulation-step` execution.
    pub abstract_arguments: Option<(DeclarationKey, Vec<Value>)>,
    /// The pre-state.
    pub pre_state: ModelState,
    /// The arguments, in parameter order.
    pub arguments: Vec<Value>,
    /// The result, when the operation has one.
    pub result: Option<Value>,
    /// The post-state; `None` when the violated obligation reads none.
    pub post_state: Option<ModelState>,
}

/// A `contract-counterexample` (FSpec FR-485 "Counterexample").
#[derive(Clone, Debug)]
pub struct ContractCounterexample {
    /// The violated obligation.
    pub obligation: ContractObligation,
    /// The `{node, occurrence}` of the clause or rule that is false or
    /// undefined: the item's claim.
    pub violated: OccurrenceKey,
    /// Whether the item's oracle is a bound implementation. The arm's own
    /// counterexamples are always `false`; a received one may not be.
    pub bound: bool,
    /// One entry per execution.
    pub executions: Vec<ContractExecution>,
    /// The cause, when the goal was undefined rather than false.
    pub undefined: Option<UndefinedCause>,
}

/// A violation the native replay reproduced: the only evidence of a
/// `refuted` arm outcome.
#[derive(Clone, Debug)]
pub struct ReproducedContractViolation {
    counterexample: ContractCounterexample,
}

impl ReproducedContractViolation {
    /// The reproduced counterexample.
    pub fn counterexample(&self) -> &ContractCounterexample {
        &self.counterexample
    }
}

/// What evaluating one case showed.
#[derive(Clone, Debug)]
pub enum CaseVerdict {
    /// The premises held and the goal held at every check of the case.
    Holds,
    /// The premises held at no check of the case: it makes zero checks.
    Inapplicable,
    /// The goal is false or undefined at a check of the case.
    Violated(Box<ContractCounterexample>),
    /// A premise or the goal decided no Boolean, and no violation was found.
    Undecided,
    /// A budget or the meter stopped the evaluation.
    Stopped(ExpansionStop),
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
                    proved: crate::Verdict::from_category(Category::Violation),
                    replayed: crate::Verdict::from_category(Category::Success),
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

/// A claim's target over a concrete model system and, for a simulation
/// item, the refinement's abstract system.
pub struct ContractTarget<'s, 'a> {
    /// The claim the target settles.
    pub claim: ContractClaim,
    /// The source package, for a source-route item.
    pub package: Option<&'s CheckedPackage>,
    /// The route-owned simulation input, for a simulation item.
    pub simulation: Option<&'s dyn ContractSimulationInput>,
    /// The concrete model system.
    pub concrete: &'s ModelSystem<'a>,
    /// The abstract model system of a simulation item.
    pub abstract_system: Option<&'s ModelSystem<'a>>,
}

/// A clause outcome as a goal reading: `Ok(Some(cause))` undefined,
/// `Ok(None)` refused or not Boolean, `Err` a meter stop.
fn undefined_of(outcome: &ClauseOutcome) -> Option<UndefinedCause> {
    outcome.undefined_cause()
}

impl<'s, 'a> ContractTarget<'s, 'a> {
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
    pub fn new(
        claim: ContractClaim,
        package: &'s CheckedPackage,
        concrete: &'s ModelSystem<'a>,
        abstract_system: Option<&'s ModelSystem<'a>>,
    ) -> Result<Result<Self, ContractCheckUnsupported>, InternalFault> {
        if let Some(reason) = claim.refusal() {
            return Ok(Err(reason));
        }
        match &claim.target {
            Target::Invariant { context, .. } => {
                let relation = package.abstraction();
                for (declaring, name) in concrete.context_operations(context.clone()) {
                    let Ok(key) = operation_key(package, declaring, &name) else {
                        return Err(fault("operation-owner-is-admitted"));
                    };
                    if relation
                        .is_some_and(|relation| relation.get(&AbstractionKey::Frame(key)).is_some())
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
        Ok(Ok(Self {
            claim,
            package: Some(package),
            simulation: None,
            concrete,
            abstract_system,
        }))
    }

    /// [`Self::document`] as JSON.
    ///
    /// # Errors
    ///
    /// As [`Self::document`].
    pub fn wire(
        &self,
        counterexample: &ContractCounterexample,
    ) -> Result<serde_json::Value, crate::CounterexampleWireError> {
        serde_json::to_value(self.document(counterexample)?)
            .map_err(|_| crate::CounterexampleWireError::Unspelled("contract counterexample"))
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
    pub fn document(
        &self,
        counterexample: &ContractCounterexample,
    ) -> Result<ContractCounterexampleDocument, crate::CounterexampleWireError> {
        use crate::CounterexampleWireError::Unspelled;
        let value = |value: &Value| {
            let encoded = match (self.package, self.simulation) {
                (Some(package), _) => {
                    let scope = package.graph().scope();
                    fsl_eval::simulation::model::typed_value_json(
                        value,
                        scope.types(),
                        scope.variant_types(),
                        scope.enums(),
                    )
                }
                (None, Some(simulation)) => simulation.typed_value_json(value),
                (None, None) => None,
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
                    .collect::<Result<Vec<_>, crate::CounterexampleWireError>>()?;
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
                            .collect::<Result<Vec<_>, crate::CounterexampleWireError>>()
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
                    operation: execution.operation.clone().map(NodeId),
                    context_object: parts.context_object,
                    pre_state: parts.pre_state,
                    arguments: document_arguments(parts.arguments),
                    result: parts.result,
                    post_state: parts.post_state,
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
    fn parameters(
        &self,
        execution: &ContractExecution,
    ) -> Result<Vec<String>, crate::CounterexampleWireError> {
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
            .ok_or(crate::CounterexampleWireError::Unspelled(
                "contract parameter",
            ))
    }

    /// The claim's form.
    pub fn form(&self) -> ContractForm {
        self.claim.form
    }

    /// The claim's `{node, occurrence}`.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.claim.claim
    }

    /// The initial-state cases the form reads: every initial state of the
    /// subject for an invariant and a simulation's initial-state rule, none
    /// otherwise.
    pub fn initial_cases(&self) -> Result<Vec<ContractCase>, ContractCheckError> {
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

    /// The pre-states of the declared types the form reads; `None` when it
    /// reads none (a simulation's initial-state rule).
    ///
    /// # Errors
    ///
    /// [`ContractCheckUnsupported`] when the model's pre-states cannot be
    /// enumerated.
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

    /// Evaluate the claim at `case`.
    ///
    /// # Errors
    ///
    /// An [`InternalFault`] when the evaluator breaks one of its invariants.
    pub fn evaluate(&self, case: &ContractCase) -> Result<CaseVerdict, InternalFault> {
        let evaluated = match self.violations(case, None) {
            Ok(evaluated) => evaluated,
            Err(ContractCheckError::Expansion(stop)) if stop.is_internal_failure() => {
                return Err(fault("contract-evaluation-invariant"));
            }
            Err(ContractCheckError::Expansion(stop)) => return Ok(CaseVerdict::Stopped(stop)),
            Err(ContractCheckError::Fault(fault)) => return Err(fault),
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

    /// Replay `counterexample` through the native evaluator: the violation
    /// it reproduces, or `None` when the evaluator does not find the same
    /// violation at the recorded case (FSpec FR-485 "Replay": the premises
    /// and the obligation are evaluated on the recorded values).
    ///
    /// # Errors
    ///
    /// An [`InternalFault`] when the evaluator breaks one of its invariants.
    pub fn replay(
        &self,
        counterexample: &ContractCounterexample,
    ) -> Result<Option<ReproducedContractViolation>, ContractCheckError> {
        if counterexample.bound || counterexample.violated != self.claim.claim {
            return Ok(None);
        }
        let [execution] = counterexample.executions.as_slice() else {
            return Ok(None);
        };
        let case = match counterexample.obligation {
            ContractObligation::InitialState | ContractObligation::SimulationInitial => {
                let Some(index) = self.initial_index(&execution.pre_state)? else {
                    return Ok(None);
                };
                ContractCase::Initial(index, self.concrete.initial_states()?[index].clone())
            }
            ContractObligation::Preservation
            | ContractObligation::Definedness
            | ContractObligation::SimulationStep => ContractCase::Declared(
                self.concrete
                    .pre_state(execution.pre_state.clone(), self.concrete.declared_anchor()),
            ),
        };
        let recorded = Recorded {
            anchor: execution.operation.clone(),
            receiver: execution.subject.clone(),
            arguments: RecordedArguments::Values(execution.arguments.clone()),
        };
        let evaluated = match self.violations(&case, Some(&recorded)) {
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
            if self.same(&found, counterexample)? {
                return Ok(Some(ReproducedContractViolation {
                    counterexample: found,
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
    pub fn read_document(
        &self,
        document: &ContractCounterexampleDocument,
    ) -> Result<ReadDocument, ContractCheckError> {
        if document.bound {
            return Ok(ReadDocument::ReplayRefused);
        }
        let violated = &self.claim.claim;
        if document.violated != DocumentLocus::new(violated.node(), violated.origin()) {
            return Ok(ReadDocument::NotReproduced(None));
        }
        let [recorded] = document.executions.as_slice() else {
            return Ok(ReadDocument::NotReproduced(None));
        };
        let Some(context) = self.document_context(document.obligation)? else {
            return Ok(ReadDocument::NotReproduced(None));
        };
        let Some(shape) = self.concrete.contract_state_shape(&context) else {
            return Err(fault("a-context-has-a-state-record-shape").into());
        };
        let mut read = Vec::with_capacity(2);
        for record in std::iter::once(&recorded.pre_state).chain(recorded.post_state.as_ref()) {
            match state_read::read_state_record(record, &shape) {
                Ok(state) => read.push(state),
                Err(refusal) => return Ok(ReadDocument::NotReproduced(Some(refusal))),
            }
        }
        let Ok(pre) = self.concrete.contract_state_of_record(&read[0], &context) else {
            return Ok(ReadDocument::NotReproduced(None));
        };
        let case = match document.obligation {
            ContractObligation::InitialState | ContractObligation::SimulationInitial => {
                // A premise: the recorded state is an initial state of the
                // subject, compared by the record the subject's state writes.
                let receiver = match &recorded.context_object {
                    Some(reference) => match self.concrete.contract_reference_of(reference) {
                        Some(object) => Some(object),
                        None => return Ok(ReadDocument::NotReproduced(None)),
                    },
                    None => None,
                };
                let initial = self.concrete.initial_states()?.iter().position(|initial| {
                    self.state_record(initial.state(), &context, receiver.as_ref())
                        .is_some_and(|record| record == recorded.pre_state)
                });
                let Some(index) = initial else {
                    return Ok(ReadDocument::NotReproduced(None));
                };
                ContractCase::Initial(
                    index,
                    self.concrete
                        .pre_state(pre, self.concrete.declared_anchor()),
                )
            }
            ContractObligation::Preservation
            | ContractObligation::Definedness
            | ContractObligation::SimulationStep => ContractCase::Declared(
                self.concrete
                    .pre_state(pre, self.concrete.declared_anchor()),
            ),
        };
        // A step obligation replays the one application the document records:
        // its operation, its receiver and its recorded arguments.
        let receiver = match &recorded.context_object {
            Some(reference) => match self.concrete.contract_reference_of(reference) {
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
        let evaluated = match self.violations(&case, Some(&application)) {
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
            let Ok(written) = self.document(&found) else {
                continue;
            };
            if serde_json::to_value(&written).ok().as_ref() == Some(&wanted) {
                return Ok(ReadDocument::Reproduced(Box::new(
                    ReproducedContractViolation {
                        counterexample: found,
                    },
                )));
            }
        }
        Ok(ReadDocument::NotReproduced(None))
    }

    /// The context of the executions of this claim's counterexample of
    /// `obligation` (FSpec FR-485 "The context"); `None` for an obligation
    /// the claim's form never records.
    fn document_context(
        &self,
        obligation: ContractObligation,
    ) -> Result<Option<DeclarationKey>, InternalFault> {
        let stop = |stop: ContractCheckError| match stop {
            ContractCheckError::Fault(fault) => fault,
            ContractCheckError::Expansion(_) => fault("a-context-key-reads-no-budget"),
        };
        Ok(match (&self.claim.target, obligation) {
            (
                Target::Invariant { context, .. },
                ContractObligation::InitialState | ContractObligation::Preservation,
            )
            | (
                Target::Precondition { context, .. } | Target::Postcondition { context, .. },
                ContractObligation::Definedness,
            ) => Some(self.context_key(context).map_err(stop)?),
            (Target::Simulation { row: None }, ContractObligation::SimulationInitial) => {
                self.concrete.simulation_initial_context()
            }
            (Target::Simulation { row: Some(source) }, ContractObligation::SimulationStep) => {
                let operation = self
                    .simulation
                    .and_then(|simulation| simulation.operation(*source))
                    .ok_or_else(|| fault("a-simulation-row-is-an-operation-row"))?;
                Some(self.context_key(&operation.declaring).map_err(stop)?)
            }
            _ => None,
        })
    }

    /// The FR-485 state record `state` writes for an execution of `context`
    /// whose context object is `object`, as a document carries it.
    fn state_record(
        &self,
        state: &ModelState,
        context: &DeclarationKey,
        object: Option<&ObjectReference>,
    ) -> Option<serde_json::Value> {
        let reads = self.concrete.contract_item_reads(&self.claim.claim).ok()?;
        let mut record = self
            .concrete
            .contract_state_record(state, context, object, &reads)
            .ok()?;
        fsl_eval::simulation::model::respell_references(&mut record).ok()?;
        Some(record)
    }

    /// The index of the subject's initial state equal to `state`, by state
    /// key.
    fn initial_index(&self, state: &ModelState) -> Result<Option<usize>, ContractCheckError> {
        let key = self.key(state)?;
        for (index, initial) in self.concrete.initial_states()?.iter().enumerate() {
            if self.key(initial.state())? == key {
                return Ok(Some(index));
            }
        }
        Ok(None)
    }

    fn key(&self, state: &ModelState) -> Result<Vec<u8>, InternalFault> {
        self.concrete
            .state_key_of(state)
            .map(|(key, _)| key)
            .map_err(|_| fault("state-encodes"))
    }

    /// The FR-101 value keys of `values`, which compare as the values do.
    fn values(&self, values: &[Value]) -> Result<Vec<Vec<u8>>, InternalFault> {
        values
            .iter()
            .map(|value| {
                self.concrete
                    .value_key(value)
                    .map_err(|_| fault("value-encodes"))
            })
            .collect()
    }

    /// Whether `found` is the violation `recorded` names: the same
    /// obligation, transition, pre-state, post-state and cause.
    fn same(
        &self,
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
            || self.values(&found.arguments)? != self.values(&recorded.arguments)?
            || self.values(found.result.as_slice())? != self.values(recorded.result.as_slice())?
            || self.key(&found.pre_state)? != self.key(&recorded.pre_state)?
        {
            return Ok(false);
        }
        Ok(match (&found.post_state, &recorded.post_state) {
            (None, None) => true,
            (Some(left), Some(right)) => self.key(left)? == self.key(right)?,
            _ => false,
        })
    }

    /// Every violation at `case`, with the checks it made and whether a
    /// reading was open.
    fn violations(
        &self,
        case: &ContractCase,
        recorded: Option<&Recorded>,
    ) -> Result<Evaluated, ContractCheckError> {
        match &self.claim.target {
            Target::Invariant { clause, context } => {
                self.invariant(case, clause.clone(), context.clone(), recorded)
            }
            Target::Precondition { clause, context } => {
                self.precondition(case.state(), clause.clone(), context.clone(), recorded)
            }
            Target::Postcondition {
                clause,
                context,
                operation,
            } => self.postcondition(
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
                let refinement = self
                    .simulation
                    .ok_or_else(|| ContractCheckError::Fault(fault("simulation-input-exists")))?
                    .refinement();
                match (row, case) {
                    (None, ContractCase::Initial(index, state)) => {
                        self.simulation_initial(refinement, *index, state)
                    }
                    (Some(source), ContractCase::Declared(state)) => {
                        self.simulation_step(refinement, *source, state, recorded)
                    }
                    _ => Ok(Evaluated::default()),
                }
            }
        }
    }

    /// The `state`/`operation_anchor` node of the operation `name` that
    /// `declaring` declares, where the source package names one.
    fn anchor_of(&self, declaring: &EffectiveId, name: &str) -> Option<NodeKey> {
        self.package
            .and_then(|package| package.graph().operation_anchor_of(declaring.clone(), name))
    }

    /// The application of `operation` (its declaring type, name and anchor)
    /// at `state` over receivers of the type `receiver`: every application
    /// when nothing is replayed, else the one `recorded` names alone (FSpec
    /// FR-485 "Replay"), and none when it records another operation or an
    /// argument vector that is not this operation's.
    fn operation_cases(
        &self,
        state: &ModelSimState,
        (declaring, name, anchor): (&EffectiveId, &str, Option<&NodeKey>),
        receiver: EffectiveId,
        recorded: Option<&Recorded>,
        select: &dyn Fn(NodeKey) -> bool,
    ) -> Result<OperationCases, ContractCheckError> {
        let Some(recorded) = recorded else {
            return Ok(self.concrete.operation_cases(
                state,
                declaring.clone(),
                name,
                receiver,
                select,
            )?);
        };
        Ok(match self.bound(recorded, declaring, name, anchor) {
            Some(bound) => self.concrete.operation_cases_bound(
                state,
                declaring.clone(),
                name,
                receiver,
                &bound,
                select,
            )?,
            None => OperationCases::default(),
        })
    }

    /// The application `recorded` names, when it records the operation
    /// `name` of `declaring` (whose anchor is `anchor`) and one typed value
    /// per parameter of it.
    #[implements("FSpec-FR-485-AC-18")]
    fn bound(
        &self,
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
                self.concrete
                    .contract_arguments_of(declaring, name, &arguments)?
            }
        };
        Some(BoundApplication {
            receiver: recorded.receiver.clone(),
            arguments,
        })
    }

    fn clause(&self, identity: NodeKey) -> Result<ContractClause, ContractCheckError> {
        self.concrete
            .contract_clauses()
            .into_iter()
            .find(|clause| clause.identity == identity)
            .ok_or_else(|| ContractCheckError::Fault(fault("the-claim-clause-is-evaluated")))
    }

    /// FSpec FR-485 "Common premises" 1 and 3 at `state`: every unit bound
    /// holds and every invariant whose context `holds_for` admits holds.
    /// `Ok(Some(false))` when one is false or undefined, `Ok(None)` when one
    /// decided nothing else.
    fn premises(
        &self,
        state: &ModelSimState,
        holds_for: impl Fn(&ContractClause) -> bool,
    ) -> Result<Option<bool>, ContractCheckError> {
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

    fn context_key(&self, context: &EffectiveId) -> Result<DeclarationKey, ContractCheckError> {
        self.concrete
            .declaration_key_of_type(context)
            .ok_or_else(|| ContractCheckError::Fault(fault("a-context-type-has-a-declaration-key")))
    }

    fn execution(
        &self,
        context: DeclarationKey,
        operation: Option<(EffectiveId, &str)>,
        pre: &ModelSimState,
        step: ExecutionStep,
    ) -> ContractExecution {
        let operation = operation.and_then(|(declaring, name)| {
            self.package
                .and_then(|package| package.graph().operation_anchor_of(declaring, name))
        });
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

    /// The invariant `name`'s reading at `state` over every object of its
    /// context: `Ok(Some((None, object)))` false for `object`,
    /// `Ok(Some((Some(cause), object)))` undefined for it, `Ok(None)` true,
    /// `Err(())` decided nothing.
    fn goal(&self, state: &ModelSimState, name: &str) -> Result<GoalReading, ContractCheckError> {
        Ok(self
            .goals(state, name)?
            .map(|failing| failing.into_iter().next()))
    }

    /// The invariant `name`'s reading at every object of its context at
    /// `state`: each object it is false (`None`) or undefined for, in the
    /// order the evaluator finds them; `Err(())` when it fails for none and
    /// decided nothing at one.
    fn goals(
        &self,
        state: &ModelSimState,
        name: &str,
    ) -> Result<Result<Vec<Failing>, ()>, ContractCheckError> {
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
        recorded: Option<&Recorded>,
    ) -> Result<Evaluated, ContractCheckError> {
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
                        recorded,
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
        recorded: Option<&Recorded>,
    ) -> Result<Evaluated, ContractCheckError> {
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
        let cases = match recorded {
            None => self.concrete.precondition_cases(state, clause)?,
            Some(recorded) => {
                let bound = operation.as_ref().and_then(|(declaring, name)| {
                    self.bound(
                        recorded,
                        declaring,
                        name,
                        self.anchor_of(declaring, name).as_ref(),
                    )
                });
                match bound {
                    Some(bound) => self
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
        recorded: Option<&Recorded>,
    ) -> Result<Evaluated, ContractCheckError> {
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
            recorded,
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

    fn systems(&self) -> Result<&'s ModelSystem<'a>, ContractCheckError> {
        self.abstract_system.ok_or_else(|| {
            ContractCheckError::Fault(fault("a-simulation-item-has-its-abstract-system"))
        })
    }

    #[implements("FSpec-FR-485-AC-16")]
    fn simulation_initial(
        &self,
        refinement: &dyn RefinementRead,
        index: usize,
        state: &ModelSimState,
    ) -> Result<Evaluated, ContractCheckError> {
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
        let initial_context = self.concrete.simulation_initial_context().ok_or_else(|| {
            ContractCheckError::Fault(fault("a-simulation-initial-has-a-context"))
        })?;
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

    #[implements("FSpec-FR-485-AC-21")]
    fn simulation_step(
        &self,
        refinement: &dyn RefinementRead,
        source: usize,
        state: &ModelSimState,
        recorded: Option<&Recorded>,
    ) -> Result<Evaluated, ContractCheckError> {
        let abstract_system = self.systems()?;
        let mut evaluated = Evaluated::default();
        let operation = self
            .simulation
            .and_then(|simulation| simulation.operation(source))
            .ok_or_else(|| {
                ContractCheckError::Fault(fault("a-simulation-row-is-an-operation-row"))
            })?;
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
            recorded,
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
                        transition: Some(&first.transition),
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
                    transition: Some(&step.transition),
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
                    transition: Some(&step.transition),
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

    /// Record what a refinement step verdict says about the rule (FSpec
    /// FR-485 "Simulation": a violation is `refuted`, never `inconclusive`;
    /// a row that is undefined or undetermined is a violation).
    fn judge(
        &self,
        verdict: StepVerdict,
        obligation: ContractObligation,
        execution: impl FnOnce() -> ContractExecution,
        evaluated: &mut Evaluated,
    ) -> Result<(), ContractCheckError> {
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
            StepVerdict::NativeConstruction(stop) => {
                return Err(ContractCheckError::Expansion(stop))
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
