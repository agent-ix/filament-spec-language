// SPDX-License-Identifier: AGPL-3.0-or-later
//! The stored data of the `operation-contract` arm (FSpec FR-483 and FR-485):
//! the claim, its cases, the counterexample and its wire document, and the
//! reasons a claim settles without a check. ADR-039 places this module in the
//! base crate. It selects, evaluates and replays nothing; that stays in the
//! parent module.

use filament_checked::key::DeclarationKey;
use filament_exact::{EffectiveId, NodeKey, ObjectReference, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::ExpansionStop;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::node_wire::WireNodeId;
use fsl_foundation::serde_object::required_nullable;
use fsl_package_base::CheckedPackage;
use fsl_semantics::check::AbstractionKey;
use fsl_semantics::model::observation::DocumentRef;
use fsl_semantics::model::state::ModelState;
use serde::{Deserialize, Serialize};

use crate::certificate::subject::CheckedSubject;
use crate::proof_result::certificate_locus::QueryPart;
use crate::proof_result::claim_forms::{ContractCheckUnsupported, ContractForm};
use crate::refinement::read::vocabulary::{RefinementRead, RefinementWorld};

/// The operation-contract descriptor's existing `check.limits.max_cases` default.
pub const CONTRACT_DEFAULT_MAX_CASES: std::num::NonZeroU64 =
    std::num::NonZeroU64::new(65_536).unwrap();

/// Route facts used by the shared operation-contract checker for a simulation.
///
/// The route supplies authenticated rows and the already admitted model inputs;
/// the checker owns the decisions and value encoding that consume them.
#[derive(Clone, Copy)]
pub struct ContractSimulationData<'s> {
    /// The checked or admitted refinement rows.
    pub refinement: &'s dyn RefinementRead,
    /// Whether the route's admitted refinement facts permit a contract reading.
    pub proof_eligible: bool,
    /// The abstract package world selected by the refinement.
    pub world: &'s dyn RefinementWorld,
    /// Concrete operation identities in step-row order; `None` marks a row
    /// that has no concrete operation.
    pub operations: &'s [Option<ContractOperationIdentity>],
    /// The admitted initial snapshots for the abstract subject.
    pub abstract_initial: &'s [DocumentRef],
}

/// A claim's target over a concrete model system and, for a simulation
/// item, the refinement's abstract system.
pub struct ContractTargetData<'s, 'a> {
    /// The claim the target settles.
    pub claim: ContractClaim,
    /// The source package, for a source-route item.
    pub package: Option<&'s CheckedPackage>,
    /// The route-owned simulation input, for a simulation item.
    pub simulation: Option<&'s ContractSimulationData<'s>>,
    /// The concrete model system.
    pub concrete: &'s ModelSystem<'a>,
    /// The abstract model system of a simulation item.
    pub abstract_system: Option<&'s ModelSystem<'a>>,
}

/// The checked package and native subject bindings for an operation-contract
/// claim. Replay derives its selected clause and model systems from these inputs.
pub struct ContractReplayRequest<'p> {
    /// The original checked package, subject bindings and resource ledger.
    pub subject: CheckedSubject<'p>,
    /// The exact contract claim occurrence.
    pub claim: OccurrenceKey,
    /// The abstract subject's admitted initial snapshots for a simulation item.
    pub abstract_initial: Vec<DocumentRef>,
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

/// A claim's form and target over one checked package (FSpec FR-485
/// "Forms").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractClaim {
    /// The generated claim occurrence.
    pub claim: OccurrenceKey,
    /// The claim's form.
    pub form: ContractForm,
    /// The subject the form selects.
    pub target: ContractSubject,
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
}

/// One case the arm evaluates (FSpec FR-485 "Common premises").
#[derive(Clone, Debug)]
pub enum ContractCase {
    /// An initial state of the subject, at its index in the subject's list.
    Initial(usize, ModelSimState),
    /// A pre-state of the declared types.
    Declared(ModelSimState),
}

/// Internal operations on [`ContractCase`] used by higher replay layers.
#[doc(hidden)]
pub trait ContractCaseExt: Sized {
    fn state(&self) -> &ModelSimState;
}

impl ContractCaseExt for ContractCase {
    fn state(&self) -> &ModelSimState {
        match self {
            Self::Initial(_, state) | Self::Declared(state) => state,
        }
    }
}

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
    /// A bound implementation's outcome violates the selected postcondition.
    Postcondition,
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
            Self::Postcondition => "postcondition",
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
    pub node: WireNodeId,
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
            node: WireNodeId(node.clone()),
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
    pub operation: Option<WireNodeId>,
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
    /// The actual implementation execution, present for a bound item only.
    #[serde(
        default,
        deserialize_with = "read_concrete_execution",
        skip_serializing_if = "Option::is_none"
    )]
    pub concrete: Option<Box<ConcreteContractExecutionDocument>>,
    /// A `simulation-step` execution's abstract operation arguments, in
    /// declaration order; absent for every other obligation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub abstract_arguments: Option<Vec<DocumentArgument>>,
}

/// The FSpec FR-485 implementation-side values, beside their model images.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConcreteContractExecutionDocument {
    /// The implementation receiver value, or `null` for a receiverless operation.
    #[serde(deserialize_with = "required_nullable")]
    pub receiver: Option<serde_json::Value>,
    /// The supplied implementation pre-state.
    pub pre_state: serde_json::Value,
    /// The supplied implementation arguments in declaration order.
    pub arguments: Vec<DocumentArgument>,
    /// The returned implementation result, or `null`.
    #[serde(deserialize_with = "required_nullable")]
    pub result: Option<serde_json::Value>,
    /// The returned implementation post-state, or `null`.
    #[serde(deserialize_with = "required_nullable")]
    pub post_state: Option<serde_json::Value>,
}

fn read_concrete_execution<'de, D>(
    deserializer: D,
) -> Result<Option<Box<ConcreteContractExecutionDocument>>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    Box::deserialize(deserializer).map(Some)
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

/// Why an operation-contract item settles without a check.
#[derive(Debug)]
pub enum ContractRefusal {
    /// The original invocation refused a newly retained native input copy.
    OutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// Preserve the original native construction stop before evidence exists.
    Expansion(fsl_eval::simulation::ExpansionStop),
    /// The form or an element it reads lies outside the supported reading.
    Unsupported(ContractForm, ContractCheckUnsupported),
    /// The item reads populations another model's state record cannot carry.
    CrossModelState(ContractForm, Vec<String>),
    /// The subject's model system does not admit.
    Admission,
    /// A broken invariant.
    Fault(InternalFault),
}

/// The engine's typed completion of one operation-contract check.
pub type ContractCompletion<Refutation> = crate::outcome::engine::ContractOutcome<
    Box<Refutation>,
    Box<Result<serde_json::Value, crate::outcome::counterexample::CounterexampleWireError>>,
    ContractForm,
    ContractCheckUnsupported,
    filament_exact::CancelCause,
    ExpansionStop,
    filament_exact::ScalarLimits,
>;

/// The original checked request and selected claim retained with a producer
/// completion until settlement consumes its custody.
pub struct ContractReportData<'r, 'p, Refutation> {
    outcome: Result<ContractCompletion<Refutation>, ContractRefusal>,
    request: &'r ContractReplayRequest<'p>,
    selected: ContractClaim,
    query: Option<QueryPart>,
}

impl<'r, 'p, Refutation> ContractReportData<'r, 'p, Refutation> {
    /// Retain one native completion with the checked request and selected claim
    /// that produced it.
    pub fn new(
        outcome: Result<ContractCompletion<Refutation>, ContractRefusal>,
        request: &'r ContractReplayRequest<'p>,
        selected: ContractClaim,
        query: Option<QueryPart>,
    ) -> Self {
        Self {
            outcome,
            request,
            selected,
            query,
        }
    }

    /// Read the native outcome without replacing it.
    #[ix_trace_rs::implements("FR-289-AC-3")]
    pub fn outcome(&self) -> &Result<ContractCompletion<Refutation>, ContractRefusal> {
        &self.outcome
    }

    /// The immutable checked request that actually produced this completion.
    #[ix_trace_rs::implements("FR-289-AC-3")]
    pub fn request(&self) -> &'r ContractReplayRequest<'p> {
        self.request
    }

    /// Consume observations together with their actual original request.
    #[ix_trace_rs::implements("FR-289-AC-3", "FR-146-AC-8")]
    pub fn into_parts(
        self,
    ) -> (
        Result<ContractCompletion<Refutation>, ContractRefusal>,
        &'r ContractReplayRequest<'p>,
        ContractClaim,
        Option<QueryPart>,
    ) {
        (self.outcome, self.request, self.selected, self.query)
    }
}

/// Why a record is no state record (FSpec FR-485-AC-19).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StateRecordRefusal {
    /// The value is no FR-181 `record`, or its name is not the context's.
    Record,
    /// Fewer than `T` entries follow the object fields.
    TooFewMembers,
    /// A member is not of the right name.
    MemberName,
    /// A population is not a `map`, or an extent not a `set` of link records.
    MemberForm,
    /// A map key is not a `reference`.
    KeyNotReference,
    /// A map key repeats.
    KeyRepeated,
    /// Map keys are not in RFC 8785 byte order.
    KeyOrder,
    /// An object record is not named by the declaration-key text of its key's
    /// `object_type.original`.
    ObjectName,
    /// An object record's type is unknown to the reader.
    ObjectUnknown,
    /// An object record's fields are not its type's, in declared order.
    FieldOrder,
    /// An object is of a type its population does not cover.
    TypeNotCovered,
    /// A population holds more objects than its authored maximum.
    OverMaximum,
    /// A link end is no object of the state.
    LinkEnd,
}
impl From<fsl_eval::simulation::ExpansionStop> for ContractRefusal {
    fn from(stop: fsl_eval::simulation::ExpansionStop) -> Self {
        Self::Expansion(stop)
    }
}
