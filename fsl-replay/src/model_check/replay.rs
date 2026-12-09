// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-128 (ADR-018 CX-3, DL-5, UE-5, UE-6): [`replay_model_trace`], the
//! replay facade's entry for a finite-prefix model counterexample.
//!
//! It recompiles the request's package by FR-098's rules,
//! re-admits the subject from the byte provision and the
//! request's universes, re-executes each step of the prefix through FR-120's
//! `ModelSystem` (a step's post-state key selects its successor among the
//! post-states of its transition identity), and then checks what the
//! counterexample claims of the prefix:
//!
//! - a formula counterexample (CX-3): a finite prefix or, with its
//!   [`Lasso`](crate::Lasso), a loop that closes at its entry state and is
//!   fair under the recompiled clause's fairness set, on which the clause's
//!   formula evaluates false by FR-125 (ADR-018 SM-8 reads the lasso);
//! - a deadlock counterexample (ADR-018 DL-5): no transition identity is
//!   enabled at the last state and no `terminal` declaration intends it;
//! - an undefined-evaluation counterexample of the deadlock-freedom item
//!   (UE-5, UE-6): the first replayed position at which a contract
//!   conjunction or a `terminal when` predicate is undefined, or the state
//!   constraint the payload names (ADR-021 SC-2), is the payload's `where`,
//!   at its locus, with its cause.
//!
//! The envelope's `clause_node` and `occurrence_key` resolve the item
//! before any admission. A payload only a package-level freedom item has
//! refuses `unsupported_construct`/`not-yet-implemented`. Any
//! other identity names an authored clause: the recompiled package's
//! temporal clause node of that `clause_node`, whose `claim` occurrence the
//! envelope's `occurrence_key` must equal, and whose fairness set the
//! payload's must equal; a package with no such node refuses
//! `stale_dependency`/`content-mismatch`. Replay needs no model checker and
//! no solver, and reads no path, environment variable or clock.

use crate::certificate::closure::{admit_capacity_rule, CapacityAdmissionRefusal};
use filament_exact::NodeKey;
use letters::{replayed_letters, ReplayedLetters};
use std::borrow::Borrow;
use std::collections::BTreeMap;

use crate::certificate::fairness::{check_loop, enablement_constraint};
use crate::certificate::protocol_fairness::{fairness_set, protocol_constraints, FairnessInputs};
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_contract_model::CheckedSchedulabilityKind;
use filament_exact::{Cancel, Meter, Rational, ScalarLimits, ValueType};
use filament_semantic_value::catalog::{Category, InternalFault};
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::fairness::{Constraint, EdgeLabel, Identity, LassoFairness, LoopStep};
use fsl_eval::model_subject::{
    CapacityBinding, ModelInstance, ModelLetters, ModelSubject, ProtocolSubject, RoleBinding,
};
use fsl_eval::simulation::model::{
    ClaimInstances, ClauseLetters, DecisiveObservation, ExpansionLimits, ModelSimState,
    ModelSimulationRequest, ModelSystem, NoClaimInstances, PopulationUniverse, ReferenceBudget,
    TerminalClass,
};
use fsl_eval::simulation::protocol::{
    live_instance_bound, CarriedComponent, MemoryModel, ProtocolFairness, ProtocolFairnessError,
    ProtocolLoopProofKind, ProtocolLoopProofTarget, ProtocolRefusal, ProtocolSystem,
    ProtocolTransition, ResolvedMemory, Sc, SendRecord, StepKind, SubjectMemory,
};
use fsl_eval::simulation::{
    ConstraintValue, Cut, Expansion, ExpansionStop, NotSimulated, SubjectSystem, SubjectTransition,
    TransitionSystem,
};
use fsl_eval::temporal::{
    evaluate_open_prefix, evaluate_with_enabledness, TemporalOutcome, TemporalTrace, UndefinedCause,
};
use fsl_foundation::diagnostic::Code;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{TerminalKeys, TerminalMismatch};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

#[cfg(test)]
mod handoff_supply_tests;
pub(crate) mod identity;
mod letters;
mod native_wire;
mod task_product;
mod timed;
mod undefined;
pub use native_wire::{
    clone_recording_read_json, materialize_recording_read_json,
    materialize_recording_read_json_with_ordinary_items,
    project_native_protocol_node_text, project_native_protocol_output,
    read_native_protocol_node_key, read_native_protocol_step_owned, replay_model_wire,
    replay_protocol_wire, with_native_protocol_prefix, CheckedItemSource,
    NativeProtocolPrefixMember, NativeProtocolPrefixRefusal, NativeProtocolPrefixView,
};
pub(crate) use native_wire::{
    admit_native_protocol_charge, admit_native_protocol_json_ownership,
    admit_recording_read_charge,
    native_protocol_recording_root_matches,
};
pub(crate) use native_wire::{
    project_native_protocol_effective_text, project_native_protocol_recording_witness,
};
pub use task_product::replay_task_product_counterexample;

#[cfg(test)]
#[path = "../../../fsl-semantics/tests/support/tc1070.rs"]
#[allow(dead_code, clippy::duplicate_mod)]
mod qsl_2204_tc1070;

pub(super) use self::timed::timed_prefix;

use crate::bounds::ReplayLimits;
use crate::certificate::subject::{CheckedSubject, SubjectPackage};
use crate::execute::{recompile_with_temporal_selections, request_limits, ReplayRefusal};
use crate::model_check::counterexample::{
    ClosureStutter, CounterexampleKind, Lasso, StepSite, TemporalCounterexample,
    UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use crate::model_check::hyper_counterexample::HyperUndefined;
use crate::model_check::limits::ReachedLimit;
use crate::model_check::race_replay::reproduces;
use crate::request::{ReplayRequest, ReplayRequestWire};
use crate::result::{DisagreementCause, ReplayResultVerdict};
use crate::target::{ModelSubjectTarget, ReplayTarget};
use crate::witness::{FamilyPayload, WitnessEnvelope};

/// The subject members FR-128's request names beside FR-098's: the initial
/// states (documents of the byte provision), the universes, and the
/// per-expansion candidate bound the subject was checked under.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelTraceSubject {
    /// The subject's initial-state snapshots, in subject order.
    pub initial: Vec<DocumentRef>,
    /// The subject's universes.
    pub universes: Vec<PopulationUniverse>,
    /// The subject's expansion limits.
    pub expansion: ExpansionLimits,
    /// FR-237: the timed reading the counterexample was found under; `None`
    /// for an untimed subject, whose replay refuses every delay.
    pub timed: Option<TimedReplay>,
    /// The item's selected `stutter_closure` (FSpec FR-368), read from the
    /// admitted item's obligation identity: the only authority for accepting
    /// FSpec FR-364's `closure-stutter` step. An untimed ordinary model
    /// subject of a liveness item sets it; every other subject leaves it
    /// `false`.
    pub stutter_closure: bool,
}

/// FR-237: the timed reading of a model subject a replay re-executes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedReplay {
    /// The alias of the model whose time source and timed model the
    /// subject is read under (FR-230), as `TimedSystem::new` names it.
    pub model: String,
    /// The bounds of the fresh exploration of a finite violation's endpoint
    /// or a non-local time-lock (FR-101's `max_states` and
    /// `max_transitions`).
    pub exploration: fsl_eval::simulation::ExplorationLimits,
    /// The bound on a state's live clocks the counterexample was found
    /// under (FSpec FR-415, `model_check.max_clocks`).
    pub max_clocks: std::num::NonZeroU64,
    /// Whether the evidence was produced by the integer-clock reading
    /// selected by EN-1's `digital-clocks` method.
    pub digital: bool,
}

/// What forbids a delay in a timed counterexample (FR-231 "Delay").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DelayBar {
    /// The delay is negative.
    Negative,
    /// The source counts ticks, so only a delay of 0 is admissible.
    TickSource,
    /// The state is urgent.
    Urgent,
    /// The named time invariant fails at the delay's end.
    TimeInvariant(String),
}

impl std::fmt::Display for DelayBar {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Negative => f.write_str("negative"),
            Self::TickSource => f.write_str("tick-source"),
            Self::Urgent => f.write_str("urgent"),
            Self::TimeInvariant(name) => write!(f, "time invariant `{name}`"),
        }
    }
}

/// The rule of FSpec FR-364 "Closure stutter" a refused step breaks, in the
/// order the replay checks them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClosureRule {
    /// The item does not select `stutter_closure`, or the subject has no
    /// closure alphabet.
    Alphabet,
    /// The step is in the prefix or in a loop of more than one step.
    Placement,
    /// The counterexample is not a formula one.
    Kind,
    /// The step carries a `delay` member.
    Delay,
    /// The loop's state is terminal, where `terminal-stutter` applies.
    Terminal,
    /// The step's `post_state` is not the loop entry's key.
    PostState,
}

impl std::fmt::Display for ClosureRule {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Alphabet => "alphabet",
            Self::Placement => "placement",
            Self::Kind => "kind",
            Self::Delay => "delay",
            Self::Terminal => "terminal state",
            Self::PostState => "post-state",
        })
    }
}

/// FSpec FR-364 "Closure stutter", before any step is re-executed: each
/// listed closure step, in wire order, must be in its item's alphabet
/// (`selected`), be the sole step of the loop, belong to a formula
/// counterexample and carry no `delay`. The first step to fail is refused at
/// the pointer of the first rule it breaks.
pub(super) fn check_closure_stutters<T: SubjectTransition>(
    payload: &TemporalCounterexample<T>,
    selected: bool,
) -> Result<(), ReplayRefusal> {
    let sole = payload.closure_loop().is_some();
    for step in &payload.closure_stutters {
        let site = step.site.pointer();
        let broken = if !selected {
            Some((ClosureRule::Alphabet, format!("{site}/transition/type")))
        } else if !(sole && step.site == StepSite::Loop(0)) {
            Some((ClosureRule::Placement, format!("{site}/transition/type")))
        } else if !matches!(payload.kind, CounterexampleKind::Formula) {
            Some((ClosureRule::Kind, format!("{site}/transition/type")))
        } else if step.delay.is_some() {
            Some((ClosureRule::Delay, format!("{site}/delay")))
        } else {
            None
        };
        if let Some((rule, pointer)) = broken {
            return Err(refused(ModelTraceRefusal::ClosureStutter { pointer, rule }));
        }
    }
    Ok(())
}

/// A subject whose alphabet has no `closure-stutter` step refuses a listed
/// one at its `/transition/type` (FSpec FR-364 "Closure stutter").
pub(super) fn refuse_closure_alphabet<T: SubjectTransition>(
    payload: &TemporalCounterexample<T>,
) -> Result<(), ReplayRefusal> {
    check_closure_stutters(payload, false)
}

/// FR-217's subject members beside FR-098's: the model subject's, the
/// protocol clause and its bindings (ADR-027 PS-1).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolTraceSubject {
    /// The model subject's members.
    pub model: ModelTraceSubject,
    /// The protocol clause's declared name.
    pub protocol: String,
    /// The object bound to its `over` parameter.
    pub over: ModelInstance,
    /// Each static role's binding.
    pub roles: Vec<RoleBinding>,
    /// Each symbolic capacity's binding (FSpec FR-785).
    pub capacities: Vec<CapacityBinding>,
    /// The resolved memory model of each outermost `parallel` (FR-227,
    /// ADR-025 MK-1).
    pub memory: ResolvedMemory,
    /// The `max_store_buffer` the run used; `None` for the default 4
    /// (FR-225).
    pub max_store_buffer: Option<u64>,
    /// The `max_messages` the run used; `None` runs with the default 4
    /// (FR-225).
    pub max_messages: Option<u64>,
    /// The `max_live_instances` the run used; `None` for the default 3
    /// (ADR-027 AE-4). A trace's `activate` steps replay under it.
    pub max_live_instances: Option<u64>,
}

/// Why [`replay_model_trace`] settled no result (FR-128).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ModelTraceRefusal {
    /// FSL FR-243: an `always possible` or `unique path` claim replayed under
    /// digital-clock timing, whose integer-clock graph does not visit every
    /// timed state either form quantifies over.
    #[error("invalid_runtime_input/invalid-value: digital-clock replay does not preserve this claim ({0:?})")]
    NotDigitisable(crate::NotDigitisable),
    /// The counterexample names an authored clause, and the recompiled
    /// package holds no temporal clause node (FR-337).
    #[error("stale_dependency/content-mismatch: the recompiled package holds no temporal clause node {clause_node}")]
    UnknownTemporalClause {
        /// The envelope's clause node.
        clause_node: NodeKey,
    },
    /// The counterexample names an authored clause whose package form reads
    /// a fact the package route does not read yet (FR-940): the replay over
    /// the package bytes refuses it typed, naming the fact and its node.
    #[error("unsupported_construct/not-yet-implemented: the package form of temporal clause {clause_node} does not read its {fact} at {node:?} yet")]
    PendingClauseForm {
        /// The envelope's clause node.
        clause_node: NodeKey,
        /// The fact not read yet.
        fact: &'static str,
        /// The node that carries it.
        node: fsl_package::CheckedNodeId,
    },
    /// A typed counterexample over the model transition alphabet names a
    /// release-backed schedulability item, whose trace is over the task
    /// alphabet: a task item's `ModelTransition` payload holds only the
    /// source projection of a task trace, so it is refused before any step
    /// replays (FR-237 "Typed forms").
    #[error("invalid_runtime_input/invalid-value: the item requires the {required} trace alphabet; the counterexample supplies the {supplied} alphabet")]
    TraceAlphabet {
        /// The alphabet the resolved item requires.
        required: &'static str,
        /// The alphabet the supplied counterexample is written over.
        supplied: &'static str,
    },
    /// A step carries a `delay`, or the counterexample a `final_delay`, over
    /// a subject this replay reads untimed: the delays are not checked here
    /// (FR-237 replays a timed subject's), so they are refused rather than
    /// ignored (FR-236).
    #[error("invalid_runtime_input/invalid-value: the counterexample carries a delay at {step:?} over an untimed subject")]
    UntimedDelay {
        /// The step that carries it; `None` for the `final_delay`.
        step: Option<usize>,
    },
    /// Over a timed subject, a step carries no `delay`, or a time-lock
    /// counterexample no `final_delay` (FR-236).
    #[error("invalid_runtime_input/invalid-value: the counterexample carries no delay at {step:?} over a timed subject")]
    MissingDelay {
        /// The step that carries none; `None` for the `final_delay`.
        step: Option<usize>,
    },
    /// A delay that is not admissible at the timed state it starts from: a
    /// time invariant fails during it, or the state is urgent, or the
    /// source counts ticks (FR-231 "Delay"; FR-237).
    #[error("invalid_runtime_input/invalid-value: the delay {delay} before {step:?} is not admissible ({bar})")]
    DelayNotAdmissible {
        /// The step it precedes; `None` for the `final_delay`.
        step: Option<usize>,
        /// The delay.
        delay: Rational,
        /// What forbids it.
        bar: DelayBar,
    },
    /// A step's target time invariant fails after its resets (FR-237).
    #[error("invalid_runtime_input/invalid-value: step {step} reaches a state its time invariant `{invariant}` forbids")]
    TargetInvariant {
        /// The step's zero-based index in the prefix.
        step: usize,
        /// The time invariant that fails.
        invariant: String,
    },
    /// Over a timed subject, a step's transition identity is enabled by its
    /// data precondition, but no convex part of its clock guard holds after
    /// the delay (FR-237).
    #[error("invalid_runtime_input/invalid-value: step {step}'s clock guard {guards:?} does not hold after its delay")]
    GuardFails {
        /// The step's zero-based index in the prefix.
        step: usize,
        /// Its transition identity.
        transition: Box<ModelTransition>,
        /// The precondition clauses whose clock guards apply.
        guards: Vec<String>,
    },
    /// A counterexample that is not a time-lock carries a `final_delay`,
    /// which FR-236 leaves `None` on every other kind.
    #[error("invalid_runtime_input/invalid-value: a counterexample that is not a time-lock carries a final_delay")]
    StrayFinalDelay,
    /// A time-lock counterexample carries a lasso: a time-lock is a finite
    /// prefix and its `final_delay` (FR-236).
    #[error("invalid_runtime_input/invalid-value: a time-lock counterexample carries a lasso")]
    TimeLockLasso,
    /// A timed lasso whose loop takes no positive total delay, so it is no
    /// time-divergent behaviour (ADR-026 CT-2; FR-237 "Lasso").
    #[error("invalid_runtime_input/invalid-value: the loop entered at position {entry} takes no positive total delay")]
    LoopZeroDelay {
        /// The loop's entry position.
        entry: usize,
    },
    /// A time-lock counterexample over an untimed subject, which has no
    /// time to lock (FR-232).
    #[error(
        "invalid_runtime_input/invalid-value: a time-lock counterexample names an untimed subject"
    )]
    TimeLockUntimed,
    /// The recompiled package's timed model does not build a timed subject
    /// (FR-231).
    #[error("invalid_runtime_input/invalid-value: the timed subject does not build: {0}")]
    TimedSubject(fsl_eval::simulation::model::TimedSubjectRefusal),
    /// A `closure-stutter` step the item does not admit there (FSpec FR-364
    /// "Closure stutter"), refused at the JSON pointer of the member it
    /// names.
    #[error("invalid_runtime_input/invalid-value: the closure-stutter step is refused at {pointer} ({rule})")]
    ClosureStutter {
        /// The refused member's JSON pointer.
        pointer: String,
        /// The rule the step breaks.
        rule: ClosureRule,
    },
    /// `initial_state` is not an index of the subject's initial states.
    #[error("invalid_runtime_input/invalid-value: initial state {index} of {count}")]
    InitialState {
        /// The payload's index.
        index: usize,
        /// The subject's number of initial states.
        count: usize,
    },
    /// The envelope's clause identity is not the one its payload's item
    /// has: a deadlock-freedom or race-freedom payload under any identity
    /// but its derived item's, or an authored clause's payload under a
    /// derived item's.
    #[error("stale_dependency/content-mismatch: the envelope names clause {clause_node} at {occurrence_key}; the payload's item is {expected_node} at {expected_key}")]
    ItemIdentity {
        /// The envelope's clause node.
        clause_node: NodeKey,
        /// The envelope's occurrence key.
        occurrence_key: Box<OccurrenceKey>,
        /// The clause node the payload's item has.
        expected_node: NodeKey,
        /// The occurrence key the payload's item has.
        expected_key: Box<OccurrenceKey>,
    },
    /// A deadlock-freedom item's replay read another terminal declaration
    /// from the recompiled package than the one the item was written under
    /// (FR-411 "Deadlock-freedom verdict join").
    #[error("stale_dependency/content-mismatch: the replay's {0}")]
    TerminalDeclaration(TerminalMismatch),
    /// The payload's fairness set is not the recompiled clause's.
    #[error("stale_dependency/content-mismatch: the payload's fairness set {payload:?} is not the recompiled clause's {recompiled:?}")]
    FairnessSet {
        /// The payload's fairness set.
        payload: Vec<FairnessConstraint>,
        /// The recompiled clause's fairness set.
        recompiled: Vec<FairnessConstraint>,
    },
    /// A race counterexample over a model subject, which has no memory model
    /// and so no data race (FR-224).
    #[error("invalid_runtime_input/invalid-value: a race counterexample names a model subject")]
    RaceOverModel,
    /// A counterexample of an invariant item (FR-951) with a non-empty
    /// `loop` or a `kind` of `deadlock`: a reachable-state invariant's
    /// violation is a finite prefix ending at a state where its letter is
    /// false or undefined (FR-128).
    #[error("invalid_runtime_input/invalid-value: an invariant counterexample is a finite prefix of kind formula or an undefined evaluation")]
    InvariantShape,
    /// A formula counterexample names no instance of the clause's `over`
    /// parameter.
    #[error(
        "invalid_runtime_input/invalid-value: a formula counterexample names no instance of the clause's `over` parameter"
    )]
    OverBinding,
    /// The loop does not end at its entry state, is empty, or re-enters
    /// outside the prefix.
    #[error("invalid_runtime_input/invalid-value: the loop entered at position {entry} of {steps} steps does not close")]
    LoopOpen {
        /// The loop's entry position.
        entry: usize,
        /// The number of steps the lasso lists.
        steps: usize,
    },
    /// A `terminal-stutter` loop at a state that enables a transition
    /// identity.
    #[error("invalid_runtime_input/invalid-value: the terminal-stutter loop is at position {position}, which is not terminal")]
    StutterNotTerminal {
        /// The stutter loop's position.
        position: usize,
    },
    /// A bounded-profile prefix that does not end at a terminal state and
    /// does not decide the formula false whatever its continuation is: read
    /// as a closed trace it would show a falsity its continuation may not
    /// (ADR-018 CX-1).
    #[error("invalid_runtime_input/invalid-value: the prefix of {positions} positions does not end at a terminal state and does not decide the formula (horizon {horizon}) false")]
    PrefixShort {
        /// The formula's horizon.
        horizon: u64,
        /// The positions the prefix holds.
        positions: usize,
    },
    /// A refinement counterexample that names no refinement failure.
    #[error("invalid_runtime_input/invalid-value: the payload names no refinement failure")]
    NoRefinementFailure,
    /// A refinement lasso whose history values or abstract candidates at the
    /// last position of its loop differ from those at its entry, so the loop
    /// is no cycle of the product (FR-145 "Lasso").
    #[error("invalid_runtime_input/invalid-value: the history values or candidates at the end of the loop entered at position {entry} differ from those at its entry")]
    LoopDrifts {
        /// The loop's entry position.
        entry: usize,
    },
    /// An `Undefined` hyper counterexample of an `align skip` clause (HP-6),
    /// whose unmarked paths hold skipped steps and whose replay FR-183 does
    /// not state.
    #[error("unsupported_construct/not-yet-implemented: replay of an `Undefined` counterexample of an `align skip` clause")]
    HyperProjected,
    /// A hyper counterexample whose traces do not match the clause: in
    /// number, order, variable, alias or instance; of unequal step counts;
    /// or whose loop entry is not a position of a step (FR-183 "Common"). For
    /// a `Projected` one (FR-183 "Projected"): a skipped mark on an operation
    /// the `align skip` list does not name, a visible mark on one it does,
    /// unequal visible counts, a position other than the visible count or a
    /// stutter step; and a kind the clause is not read as (a lockstep or
    /// witness counterexample of an `align skip` clause, a `Projected` one of
    /// any other).
    #[error("invalid_runtime_input/invalid-value: the hyper counterexample {reason}")]
    HyperShape {
        /// What does not match.
        reason: &'static str,
    },
    /// A joint step on which `μ_U` is false, or has no value where the
    /// counterexample does not claim it (FR-183 "Common").
    #[error("invalid_runtime_input/invalid-value: `match` does not hold at joint step {joint}")]
    HyperUnmatched {
        /// The joint step's position.
        joint: u64,
    },
    /// A trace that is unfair under its own fairness set on its own loop
    /// (FR-183 "Common").
    #[error("invalid_runtime_input/invalid-value: trace `{variable}` is unfair on its loop")]
    HyperUnfair {
        /// The trace variable.
        variable: String,
    },
    /// A step's transition identity is not enabled at its pre-state.
    #[error("invalid_runtime_input/invalid-value: step {step} is not enabled")]
    NotEnabled {
        /// The step's zero-based index in the prefix.
        step: usize,
        /// Its transition identity.
        transition: Box<ModelTransition>,
    },
    /// A protocol step's transition identity is not enabled at its
    /// pre-state (FR-217).
    #[error("invalid_runtime_input/invalid-value: protocol step {step} is not enabled")]
    ProtocolNotEnabled {
        /// The step's zero-based index in the prefix.
        step: usize,
        /// Its transition identity.
        transition: Box<ProtocolTransition>,
    },
    /// An observed protocol event was not enabled because its first
    /// `related by` premise did not hold (FR-731).
    #[error("invalid_runtime_input/invalid-value: protocol step {step} at `{node}` fails related-by clause `{relationship}`")]
    ProtocolRelatedBy {
        /// The step's zero-based index in the prefix.
        step: usize,
        /// The event node's declaration path.
        node: String,
        /// The first failed relationship clause's protocol-local name.
        relationship: String,
    },
    /// A `send` step whose replayed send record differs from the one it
    /// records (ADR-027 PX-2).
    #[error("stale_dependency/content-mismatch: send step {step} records {recorded:?}; it replays {replayed:?}")]
    SendRecord {
        /// The step's zero-based index in the prefix.
        step: usize,
        /// The recorded send record.
        recorded: Box<SendRecord>,
        /// The replayed send record.
        replayed: Box<SendRecord>,
    },
    /// A step whose carried post-state memory component differs from the
    /// one replay recomputes, or that carries none where one is recomputed
    /// (ADR-025 MK-2, FR-227).
    #[error("stale_dependency/content-mismatch: step {step} carries the memory component {recorded:?}; it replays {replayed:?}")]
    MemoryComponent {
        /// The step's zero-based index in the prefix.
        step: usize,
        /// The carried component.
        recorded: Option<CarriedComponent>,
        /// The recomputed component.
        replayed: Option<CarriedComponent>,
    },
    /// A `send` step without a send record, or another step with one: a
    /// wire-shape defect of the counterexample (ADR-027 PX-1, PX-2).
    #[error("invalid_runtime_input/invalid-value: step {step} carries a send record only if it is a send")]
    SendRecordShape {
        /// The step's zero-based index in the prefix.
        step: usize,
    },
    /// A protocol counterexample's fairness set is not the one the
    /// recompiled clause and protocol give, scheduler constraints included
    /// (FR-217).
    #[error("stale_dependency/content-mismatch: the payload's fairness set {payload:?} is not the recompiled protocol clause's {recompiled:?}")]
    ProtocolFairnessSet {
        /// The payload's fairness set.
        payload: Vec<ProtocolFairness>,
        /// The recompiled fairness set over the protocol subject.
        recompiled: Vec<ProtocolFairness>,
    },
    /// A protocol lasso's loop is unfair under a member of its fairness set
    /// over FR-212's classes, the first that fails (FR-217).
    #[error(
        "invalid_runtime_input/invalid-value: the protocol lasso is unfair under {constraint:?}"
    )]
    UnfairProtocolLasso {
        /// The first member of the fairness set the loop fails.
        constraint: Box<ProtocolFairness>,
    },
    /// The recompiled clause's fairness constraint names an operation the
    /// subject's model does not apply (FR-212).
    #[error("invalid_runtime_input/invalid-value: the fairness constraint on `{name}` names an operation the subject does not apply")]
    UnknownFairnessOperation {
        /// The operation's resolved name.
        name: String,
    },
    /// The subject's protocol system does not build (FR-205).
    #[error("{0}")]
    Protocol(ProtocolRefusal),
    /// No successor of a step's transition identity has the recorded
    /// post-state key (FR-101).
    #[error("stale_dependency/content-mismatch: step {step} reaches no state; recorded {recorded:?}, reached {reached:?}")]
    PostState {
        /// The step's zero-based index in the prefix.
        step: usize,
        /// The recorded post-state key.
        recorded: fsl_eval::simulation::StateKey,
        /// The post-state keys the step's transition identity does
        /// reach, in successor order.
        reached: Vec<fsl_eval::simulation::StateKey>,
    },
    /// The subject's roots are not simulated (FR-215's requires-bound
    /// pre-check): a ranged root of an unbounded type, which no check
    /// explores, so no counterexample of the subject is one a check wrote;
    /// or the classification stopped at a limit.
    #[error("the subject is not simulated: {0}")]
    NotSimulated(Box<NotSimulated>),
    /// FR-181's product automaton state key could not be written or resolved.
    /// Keep the evaluator's typed cause through replay instead of converting
    /// it to a generic canonical-serialization refusal.
    #[error("the product automaton state key failed: {0}")]
    Automaton(#[from] fsl_eval::automaton::AutomatonError),
    /// FR-237-AC-15: the trace re-established over the native subject, written
    /// as the native subject writes it, differs from the supplied document;
    /// `pointer` is the first member that differs.
    #[error("invalid_runtime_input/invalid-value: the counterexample document differs from the native subject's at {pointer}")]
    NativeWire {
        /// The JSON pointer of the first differing member.
        pointer: String,
    },
}

impl ModelTraceRefusal {
    /// The refusal's catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::UnknownTemporalClause { .. }
            | Self::ItemIdentity { .. }
            | Self::TerminalDeclaration(_)
            | Self::PostState { .. }
            | Self::SendRecord { .. }
            | Self::MemoryComponent { .. } => Code::StaleDependency,
            Self::FairnessSet { .. } | Self::ProtocolFairnessSet { .. } => Code::StaleDependency,
            Self::HyperProjected | Self::PendingClauseForm { .. } => Code::UnsupportedConstruct,
            Self::Protocol(refusal) => refusal.code(),
            Self::NotSimulated(refusal) => not_simulated_code(refusal),
            Self::Automaton(fsl_eval::automaton::AutomatonError::KeyEncodingLimit { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::StateLimit { .. }) => {
                Code::ResourceExhausted
            }
            Self::Automaton(fsl_eval::automaton::AutomatonError::Cancelled(_)) => Code::Cancelled,
            Self::Automaton(fsl_eval::automaton::AutomatonError::Work { .. }) => {
                Code::ResourceExhausted
            }
            Self::Automaton(fsl_eval::automaton::AutomatonError::UnknownState { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::AtomOutOfRange { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::NotSafetyAutomaton { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::InvertedInterval { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::PastOverFuture)
            | Self::Automaton(fsl_eval::automaton::AutomatonError::RepeatedPunctualInterval)
            | Self::Automaton(fsl_eval::automaton::AutomatonError::ClockLimit { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::ProfileNotTranslated {
                ..
            })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::Invariant { .. }) => {
                Code::RuntimeInvariant
            }
            Self::InitialState { .. }
            | Self::UntimedDelay { .. }
            | Self::MissingDelay { .. }
            | Self::DelayNotAdmissible { .. }
            | Self::TargetInvariant { .. }
            | Self::GuardFails { .. }
            | Self::StrayFinalDelay
            | Self::TimeLockLasso
            | Self::LoopZeroDelay { .. }
            | Self::TimeLockUntimed
            | Self::TimedSubject(_)
            | Self::NotEnabled { .. }
            | Self::ProtocolNotEnabled { .. }
            | Self::ProtocolRelatedBy { .. }
            | Self::SendRecordShape { .. }
            | Self::OverBinding
            | Self::RaceOverModel
            | Self::InvariantShape
            | Self::NoRefinementFailure
            | Self::PrefixShort { .. }
            | Self::LoopOpen { .. }
            | Self::LoopDrifts { .. }
            | Self::StutterNotTerminal { .. }
            | Self::ClosureStutter { .. }
            | Self::HyperShape { .. }
            | Self::HyperUnmatched { .. }
            | Self::HyperUnfair { .. }
            | Self::UnfairProtocolLasso { .. }
            | Self::UnknownFairnessOperation { .. }
            | Self::NativeWire { .. }
            | Self::NotDigitisable(_)
            | Self::TraceAlphabet { .. } => Code::InvalidRuntimeInput,
        }
    }

    /// The refusal's catalog cause.
    pub fn cause(&self) -> &'static str {
        match self {
            Self::UnknownTemporalClause { .. }
            | Self::ItemIdentity { .. }
            | Self::TerminalDeclaration(_)
            | Self::FairnessSet { .. }
            | Self::ProtocolFairnessSet { .. }
            | Self::PostState { .. }
            | Self::SendRecord { .. }
            | Self::MemoryComponent { .. } => "content-mismatch",
            Self::HyperProjected | Self::PendingClauseForm { .. } => "not-yet-implemented",
            Self::Protocol(refusal) => refusal.cause(),
            Self::NotSimulated(refusal) => match refusal.catalog_code() {
                Some(code) => code.cause(),
                None => "invalid-value",
            },
            Self::Automaton(fsl_eval::automaton::AutomatonError::KeyEncodingLimit { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::StateLimit { .. }) => {
                "insufficient-next-charge"
            }
            Self::Automaton(fsl_eval::automaton::AutomatonError::Work { .. }) => {
                "insufficient-next-charge"
            }
            Self::Automaton(fsl_eval::automaton::AutomatonError::Cancelled(_)) => {
                "caller-cancelled"
            }
            Self::Automaton(_) => "established-invariant-broken",
            Self::InitialState { .. }
            | Self::UntimedDelay { .. }
            | Self::MissingDelay { .. }
            | Self::DelayNotAdmissible { .. }
            | Self::TargetInvariant { .. }
            | Self::GuardFails { .. }
            | Self::StrayFinalDelay
            | Self::TimeLockLasso
            | Self::LoopZeroDelay { .. }
            | Self::TimeLockUntimed
            | Self::TimedSubject(_)
            | Self::NotEnabled { .. }
            | Self::ProtocolNotEnabled { .. }
            | Self::ProtocolRelatedBy { .. }
            | Self::SendRecordShape { .. }
            | Self::OverBinding
            | Self::RaceOverModel
            | Self::InvariantShape
            | Self::NoRefinementFailure
            | Self::PrefixShort { .. }
            | Self::LoopOpen { .. }
            | Self::LoopDrifts { .. }
            | Self::StutterNotTerminal { .. }
            | Self::ClosureStutter { .. }
            | Self::HyperShape { .. }
            | Self::HyperUnmatched { .. }
            | Self::HyperUnfair { .. }
            | Self::UnfairProtocolLasso { .. }
            | Self::UnknownFairnessOperation { .. }
            | Self::NativeWire { .. }
            | Self::NotDigitisable(_)
            | Self::TraceAlphabet { .. } => "invalid-value",
        }
    }
}

/// The code of a subject that is not simulated: `NotSimulated`'s own
/// catalog code, and `invalid_runtime_input` for a requires-bound subject,
/// which has no catalog code and no counterexample a check wrote.
fn not_simulated_code(refusal: &NotSimulated) -> Code {
    match refusal.catalog_code() {
        None => Code::InvalidRuntimeInput,
        Some(code) => Code::from_code(code.code()).unwrap_or(Code::RuntimeInvariant),
    }
}

/// The value a reproduced model counterexample evaluated to (FR-128
/// Outputs): the item's truth for a deadlock, or the reproduced undefined
/// evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelTraceValue {
    /// The item's value on the replayed prefix.
    Truth(bool),
    /// The undefined value reproduced at `where`.
    Undefined(UndefinedEvaluation),
    /// The undefined value a hyper counterexample reproduced at its joint
    /// position (FR-183 "Undefined evaluation").
    HyperUndefined(HyperUndefined),
}

/// FR-128's settlement of a model counterexample's replay.
#[derive(Debug)]
pub enum ModelTraceSettlement {
    /// `reproduced-with-evaluated-witness`.
    Reproduced {
        /// The evaluated value.
        value: ModelTraceValue,
        /// The counterexample's trace position.
        trace_position: Option<u64>,
    },
    /// `inconclusive`: the replay disagrees with the engine
    /// (`Verdicts`) or completed no value (`NoValue`).
    Inconclusive(DisagreementCause),
    /// Replay stopped on a semantic family incomplete result.
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
    /// The original semantic family stop already retained by its source owner.
    FamilyIncompleteShared(std::sync::Arc<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// A limit stopped the replay before it settled (FR-183 "WitnessExhausted"
    /// names `max_witness_set`): no result, which FR-182 settles V-7.
    Stopped {
        /// The limit and its value.
        reached: ReachedLimit,
        /// The count a counted budget reached, one past its value (FR-184).
        count: Option<u64>,
    },
}

/// FR-133 (ADR-019 SV-6): a strong constraint that would exclude a
/// reproduced lasso and that its clause does not carry. It is a
/// warning-severity diagnostic, [`Self::CODE`], on the item's terminal
/// record, outside the counterexample, its replay identity and the
/// obligation identity, and it changes no verdict.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StrongFairnessHint {
    /// The suggested constraint: kind `Strong`, the operation and the
    /// granularity.
    #[serde(
        rename = "constraint",
        serialize_with = "write_hint_constraint",
        deserialize_with = "read_hint_constraint"
    )]
    pub suggested: FairnessConstraint,
    /// For a `Each` hint, the transition identity that is enabled in the
    /// loop and never taken.
    #[serde(
        serialize_with = "write_hint_identity",
        deserialize_with = "read_hint_identity"
    )]
    pub identity: Option<ModelTransition>,
    /// The first loop position (zero-based from the loop's entry, so the
    /// loop's first state is 0 whatever the stem's length) at which the
    /// operation, or for `Each` the identity, is enabled.
    #[serde(
        rename = "position",
        serialize_with = "write_hint_position",
        deserialize_with = "read_hint_position"
    )]
    pub first_enabled_position: u64,
}

#[implements("FR-621-AC-37")]
fn write_hint_constraint<S: serde::Serializer>(
    constraint: &FairnessConstraint,
    writer: S,
) -> Result<S::Ok, S::Error> {
    use serde::Serialize;
    crate::spine::fairness_wire(constraint)
        .map_err(serde::ser::Error::custom)?
        .serialize(writer)
}

#[implements("FR-621-AC-38")]
fn read_hint_constraint<'de, D: serde::Deserializer<'de>>(
    reader: D,
) -> Result<FairnessConstraint, D::Error> {
    use serde::Deserialize;
    let constraint = crate::spine::FairnessRead::deserialize(reader)?.typed();
    if constraint.kind() != FairnessKind::Strong {
        return Err(serde::de::Error::custom(
            "a strong-fairness warning requires a strong constraint",
        ));
    }
    Ok(constraint)
}

#[implements("FR-621-AC-37")]
fn write_hint_identity<S: serde::Serializer>(
    identity: &Option<ModelTransition>,
    writer: S,
) -> Result<S::Ok, S::Error> {
    use serde::Serialize;
    identity
        .as_ref()
        .map(crate::shared_wire::TransitionIdentity::borrowed)
        .serialize(writer)
}

#[implements("FR-621-AC-38")]
fn read_hint_identity<'de, D: serde::Deserializer<'de>>(
    reader: D,
) -> Result<Option<ModelTransition>, D::Error> {
    use serde::Deserialize;
    Option::<crate::shared_wire::TransitionIdentity<'static>>::deserialize(reader)
        .map(|identity| identity.map(crate::shared_wire::TransitionIdentity::into_model))
}

#[implements("FR-621-AC-37")]
fn write_hint_position<S: serde::Serializer>(position: &u64, writer: S) -> Result<S::Ok, S::Error> {
    use serde::Serialize;
    crate::outcome::accounting::AccountingCount::new(*position)
        .map_err(serde::ser::Error::custom)?
        .serialize(writer)
}

#[implements("FR-621-AC-38")]
fn read_hint_position<'de, D: serde::Deserializer<'de>>(reader: D) -> Result<u64, D::Error> {
    use serde::Deserialize;
    crate::outcome::accounting::AccountingCount::deserialize(reader)
        .map(crate::outcome::accounting::AccountingCount::get)
}

impl StrongFairnessHint {
    /// The diagnostic code of a hint.
    pub const CODE: &'static str = "fairness.strong-would-exclude";
}

/// The result of [`replay_model_trace`]: the settlement, the strong-fairness
/// hints of a reproduced liveness lasso (FR-133).
#[derive(Debug)]
pub struct ModelTraceReplayResult {
    /// The settlement.
    pub settlement: ModelTraceSettlement,
    /// The hints, in the model's canonical operation order; empty unless the
    /// settlement reproduced a lasso.
    pub hints: Vec<StrongFairnessHint>,
    /// The recompiled package's terminal node key per model alias, which
    /// the replay's terminal classes were read under (FR-411
    /// "Deadlock-freedom verdict join").
    pub terminals: TerminalKeys,
}

/// The disagreement of a replay that reads `replayed` where a model
/// counterexample refutes its item: the proved verdict is `violation`.
pub(super) fn disagreement(replayed: Category) -> DisagreementCause {
    DisagreementCause::Verdicts {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(replayed),
    }
}

/// The disagreement of a replay that completed no value.
pub(super) fn no_value_cause() -> DisagreementCause {
    DisagreementCause::NoValue {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Incomplete),
    }
}

fn disagrees(replayed: Category) -> ModelTraceSettlement {
    ModelTraceSettlement::Inconclusive(disagreement(replayed))
}

fn no_value() -> ModelTraceSettlement {
    ModelTraceSettlement::Inconclusive(no_value_cause())
}

/// FR-128: replay `envelope`'s model counterexample over `subject`, with
/// FR-098's request `wire` supplying the package reference, the byte
/// provision (domain packages by package identity and initial-state snapshots by
/// document labels) and the limits. Replay reads the authored clause's atoms
/// from its own recompiled package and admitted model (FR-125).
///
/// Refuses, with no partial result, when the request does not decode, by
/// FR-098's recompile rules, for a counterexample
/// of a clause the recompiled package does not hold or whose occurrence or
/// fairness set differ, when the subject does not admit (FR-106's record),
/// on an `initial_state` outside the subject, on a step that is not
/// enabled, on a post-state key no successor has, on a loop that does
/// not close, on a `terminal-stutter` loop at a state that is not terminal,
/// and on an unfair lasso. An expansion that stops while replaying
/// completes no value and settles `NoValue`.
/// The envelope may retain the native payload by value or borrow it; replay
/// reads the same original payload through either representation.
///
/// # Errors
///
/// [`ReplayRefusal`] as above.
#[implements(
    "FR-1051-AC-4",
    "FR-128-AC-1",
    "FR-128-AC-4",
    "FR-128-AC-5",
    "FR-128-AC-13"
)]
#[implements("FR-128-AC-20")]
pub fn replay_model_trace<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    subject: &ModelTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    poll_cancel(cancel)?;
    replay_model_trace_with_temporal_selections(
        wire,
        packages,
        subject,
        envelope,
        reference_budget,
        &[],
        replay_limits,
        cancel,
    )
}

/// The FR-517 handoff files a package-route replay reads beside the package
/// bytes (FR-850 "Admission"): the identity rows and, when the handoff holds
/// them, the equality rows.
#[derive(Clone, Copy, Debug)]
pub struct HandoffSupply<'s> {
    /// The retained unique dependency artifacts in admission order, with each owner's witnesses.
    pub dependencies: &'s [fsl_package::DependencyArtifact],
    /// The bytes of `identities.json`.
    pub identities: &'s [u8],
    /// The bytes of `equality.json`, when present.
    pub equality: Option<&'s [u8]>,
    /// Request-owned definition catalog used for strict package admission.
    pub definition_catalog: &'s fsl_semantics::library::bundle::DefinitionCatalog,
}

impl HandoffSupply<'_> {
    pub(crate) fn admit_package(
        self,
        bytes: &[u8],
        documents: &fsl_semantics::model::intake::ModelPackageInput,
        limits: fsl_package::V2ReadLimits,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<
        (
            filament_contract_model::CheckedPackageV2,
            Vec<fsl_package::DependencyArtifact>,
        ),
        ReplayRefusal,
    > {
        let definition_catalog = self.definition_catalog;
        self.admit_package_with_reader(
            bytes,
            documents,
            limits,
            budget,
            move |bytes, evidence, limits, budget| {
                fsl_package::admit_checked_package_with_catalog(
                    bytes,
                    evidence,
                    definition_catalog,
                    limits,
                    budget,
                )
            },
        )
    }

    #[implements("FR-531-AC-59", "FR-531-AC-60")]
    fn admit_package_with_reader(
        self,
        bytes: &[u8],
        documents: &fsl_semantics::model::intake::ModelPackageInput,
        limits: fsl_package::V2ReadLimits,
        budget: &mut filament_contract_model::NativeJoinBudget,
        mut read: impl FnMut(
            &[u8],
            &filament_contract_model::CheckedPackageEvidence,
            fsl_package::V2ReadLimits,
            &mut filament_contract_model::NativeJoinBudget,
        ) -> Result<
            filament_contract_model::CheckedPackageV2,
            fsl_package::PackageAdmissionRefusal,
        >,
    ) -> Result<
        (
            filament_contract_model::CheckedPackageV2,
            Vec<fsl_package::DependencyArtifact>,
        ),
        ReplayRefusal,
    > {
        let malformed =
            || ReplayRefusal::PackageRead(crate::execute::PackageReadRefusal::Malformed);
        let admission_refusal =
            |refusal: fsl_package::PackageAdmissionRefusal| admission_replay_refusal(refusal);
        let mut evidence =
            fsl_package::checked_package_evidence(documents, &std::collections::BTreeMap::new())
                .map_err(admission_refusal)?;
        let mut dependencies = Vec::with_capacity(self.dependencies.len());
        let mut seen = std::collections::BTreeSet::new();
        for artifact in self.dependencies {
            if !seen.insert(artifact.identity.as_str()) {
                return Err(malformed());
            }
            let package =
                read(&artifact.bytes, &evidence, limits, budget).map_err(admission_refusal)?;
            if package.name() != artifact.identity {
                return Err(malformed());
            }
            let identities =
                fsl_package::ReadIdentityRows::read(&artifact.identity_bytes, &package, budget)
                    .map_err(|_| malformed())?;
            let equality = fsl_package::ReadEqualityRows::read(&artifact.equality_bytes, &package)
                .map_err(|_| malformed())?;
            let package = std::sync::Arc::new(package);
            evidence
                .insert_dependency_package(
                    artifact.identity.as_str(),
                    std::sync::Arc::clone(&package),
                )
                .map_err(|_| malformed())?;
            dependencies.push(fsl_package::DependencyArtifact {
                identity: artifact.identity.clone(),
                package,
                bytes: std::sync::Arc::clone(&artifact.bytes),
                identity_bytes: std::sync::Arc::clone(&artifact.identity_bytes),
                equality_bytes: std::sync::Arc::clone(&artifact.equality_bytes),
                identities,
                equality,
            });
        }
        let package = read(bytes, &evidence, limits, budget).map_err(admission_refusal)?;
        // An artifact named as the root is refused whether or not a lock
        // selects it: its definitions would stand under the root's node keys.
        if dependencies
            .iter()
            .any(|artifact| artifact.package.name() == package.name())
        {
            return Err(malformed());
        }
        Ok((package, dependencies))
    }
}

#[implements("FR-110-AC-16", "FR-531-AC-63")]
fn admission_replay_refusal(refusal: fsl_package::PackageAdmissionRefusal) -> ReplayRefusal {
    match refusal.reader_failure.as_deref() {
        Some(fsl_package::PackageAdmissionReaderFailure::HostAllocationFailed(failure)) => {
            return ReplayRefusal::HostAllocationFailed(*failure);
        }
        Some(fsl_package::PackageAdmissionReaderFailure::CatalogUnavailable(error)) => {
            return ReplayRefusal::CatalogUnavailable(error.clone());
        }
        Some(
            fsl_package::PackageAdmissionReaderFailure::Incomplete(_)
            | fsl_package::PackageAdmissionReaderFailure::BudgetIncomplete(_)
            | fsl_package::PackageAdmissionReaderFailure::Exhausted(_),
        )
        | None => {}
    }
    match refusal.limit {
        Some(limit) => ReplayRefusal::Recompile {
            refusal: Box::new(crate::spine::CompileRefusal::Limit(*limit)),
            pointer: refusal.pointer,
        },
        None => ReplayRefusal::CatalogPackage(refusal),
    }
}

/// FR-531 "Dependency artifact names": a join's refusal of an artifact name is
/// the refusal handoff admission gives that name. A native join refusal goes
/// through [`native_join_refusal`].
#[implements("FR-531-AC-61")]
pub(crate) fn handoff_join_refusal(
    refusal: fsl_package::DependencyJoinRefusal,
    budget: &filament_contract_model::NativeJoinBudget,
) -> ReplayRefusal {
    match refusal {
        fsl_package::DependencyJoinRefusal::Name { .. } => {
            ReplayRefusal::PackageRead(crate::execute::PackageReadRefusal::Malformed)
        }
        fsl_package::DependencyJoinRefusal::Native(failure) => {
            native_join_refusal(failure, budget, "handoff-supply-joins")
        }
    }
}

/// FR-531 "The native join budget": a denied identity-row charge of the
/// handoff read is the stage-limit refusal of the join; any other refusal of
/// the identity file stays the internal fault `handoff-identities-admit`.
pub(crate) fn handoff_identities_refusal(
    refusal: fsl_package::IdentityFileRefusal,
    budget: &filament_contract_model::NativeJoinBudget,
) -> ReplayRefusal {
    match refusal {
        fsl_package::IdentityFileRefusal::Native(error) => native_join_refusal(
            fsl_package::NativeJoinFailure::from(error),
            budget,
            "handoff-identities-admit",
        ),
        fsl_package::IdentityFileRefusal::Rows(error) => native_join_refusal(
            fsl_package::NativeJoinFailure::Rows(error),
            budget,
            "handoff-identities-admit",
        ),
        _ => fault("handoff-identities-admit"),
    }
}

/// FR-531 "The native join budget": a native failure whose charge `budget`
/// denied settles as the `stage_limit_exceeded`-class refusal of that charge's
/// limit, never as an internal fault. A failure that is no resource denial
/// stays the internal fault `invariant`.
fn native_join_refusal(
    failure: fsl_package::NativeJoinFailure,
    budget: &filament_contract_model::NativeJoinBudget,
    invariant: &'static str,
) -> ReplayRefusal {
    match failure.with_budget(budget).limit() {
        Some(limit) => ReplayRefusal::Recompile {
            refusal: Box::new(crate::spine::CompileRefusal::Limit(limit.clone())),
            pointer: None,
        },
        None => fault(invariant),
    }
}

#[cfg(test)]
mod host_allocation_admission_tests {
    use super::{admission_replay_refusal, HandoffSupply, ReplayRefusal};
    use filament_contract_model::{
        CatalogReadError, CheckedPackageBudgetIncomplete, CheckedPackageHostAllocationFailed,
        CheckedPackageIncomplete, CheckedPackageLimit, CheckedPackageReadExhausted,
        CheckedPackageRefusalCause, NativeJoinLocus, NativeJoinLocusSource,
        PackageReadDeniedCharge, PackageReadResource, PackageReadStage,
    };
    use fsl_foundation::diagnostic::Code;
    use ix_trace_rs::trace;

    /// FR-096-AC-24: model-check package admission preserves an injected
    /// reader host failure as internal and includes stage and requested size.
    #[trace("FR-096-AC-24")]
    #[test]
    fn model_check_admission_does_not_turn_host_allocation_into_package_refusal() {
        let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
        let failure = CheckedPackageHostAllocationFailed {
            stage: PackageReadStage::Envelope,
            locus: NativeJoinLocus {
                source: NativeJoinLocusSource::PackageRead(PackageReadStage::Envelope, 0),
                form: "package_bytes",
            },
            requested: 32,
            consumed: 64,
        };
        let supply = HandoffSupply {
            dependencies: &[],
            identities: &[],
            equality: None,
            definition_catalog: &definition_catalog,
        };
        let mut budget = filament_contract_model::NativeJoinBudget::new(100, 100);
        let refusal = supply
            .admit_package_with_reader(
                b"injected bytes",
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                fsl_package::V2ReadLimits::bounded(100),
                &mut budget,
                move |_bytes, _evidence, _limits, _budget| {
                    Err(fsl_package::PackageAdmissionRefusal {
                        limit: None,
                        code: Code::RuntimeInvariant,
                        cause: None,
                        pointer: None,
                        identity: None,
                        reader_failure: Some(Box::new(
                            fsl_package::PackageAdmissionReaderFailure::HostAllocationFailed(
                                failure,
                            ),
                        )),
                    })
                },
            )
            .expect_err("the injected host allocation failure must stop admission");

        assert!(matches!(&refusal, ReplayRefusal::HostAllocationFailed(_)));
        assert_eq!(refusal.code(), Code::RuntimeInvariant);
        assert_eq!(refusal.cause(), None);
        assert_eq!(refusal.pointer(), None);
        assert!(refusal.to_string().contains("Envelope"));
        assert!(refusal.to_string().contains("32 bytes"));
    }

    /// The replay adapter keeps catalog skew distinct and maps the four typed
    /// resource outcomes through their existing internal/incomplete paths.
    #[trace("FR-110-AC-16")]
    #[test]
    fn replay_preserves_all_typed_reader_failure_classes() {
        use fsl_package::{PackageAdmissionReaderFailure as Failure, PackageAdmissionRefusal};

        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::PackageRead(PackageReadStage::Envelope, 0),
            form: "package_bytes",
        };
        let denied = PackageReadDeniedCharge {
            resource: PackageReadResource::Work,
            amount: 1,
        };
        let limit = || {
            Some(Box::new(fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::I2WorkUnits,
                0,
                1,
            )))
        };
        let make = |reader_failure, code, cause, limit| PackageAdmissionRefusal {
            limit,
            code,
            cause,
            pointer: None,
            identity: None,
            reader_failure: Some(Box::new(reader_failure)),
        };
        let cases = [
            (
                "catalog unavailable",
                make(
                    Failure::CatalogUnavailable(CatalogReadError::new(
                        "operations[0].kind",
                        "injected catalog failure",
                    )),
                    Code::RuntimeInvariant,
                    None,
                    None,
                ),
                0,
            ),
            (
                "reader incomplete",
                make(
                    Failure::Incomplete(CheckedPackageIncomplete {
                        limit_kind: CheckedPackageLimit::Bytes,
                        limit: 1,
                        consumed: 1,
                        path: None,
                    }),
                    Code::ResourceExhausted,
                    None,
                    limit(),
                ),
                1,
            ),
            (
                "budget incomplete",
                make(
                    Failure::BudgetIncomplete(CheckedPackageBudgetIncomplete {
                        denied,
                        limit: 0,
                        consumed: 0,
                        path: None,
                    }),
                    Code::StageLimitExceeded,
                    Some(CheckedPackageRefusalCause::InsufficientNextCharge),
                    limit(),
                ),
                1,
            ),
            (
                "diagnostic budget exhausted",
                make(
                    Failure::Exhausted(CheckedPackageReadExhausted {
                        denied,
                        configured_bound: 0,
                        locus,
                        pending: None,
                    }),
                    Code::StageLimitExceeded,
                    Some(CheckedPackageRefusalCause::InsufficientNextCharge),
                    limit(),
                ),
                1,
            ),
            (
                "host allocation failed",
                make(
                    Failure::HostAllocationFailed(CheckedPackageHostAllocationFailed {
                        stage: PackageReadStage::Envelope,
                        locus,
                        requested: 32,
                        consumed: 64,
                    }),
                    Code::RuntimeInvariant,
                    None,
                    None,
                ),
                2,
            ),
        ];

        for (kind, refusal, expected) in cases {
            let mapped = admission_replay_refusal(refusal);
            match expected {
                0 => {
                    assert!(
                        matches!(mapped, ReplayRefusal::CatalogUnavailable(_)),
                        "{kind}"
                    );
                    assert_eq!(mapped.code(), Code::RuntimeInvariant, "{kind}");
                    assert_eq!(
                        mapped.cause(),
                        Some("operation-catalog-unavailable"),
                        "{kind}"
                    );
                }
                1 => assert!(matches!(mapped, ReplayRefusal::Recompile { .. }), "{kind}"),
                _ => assert!(
                    matches!(mapped, ReplayRefusal::HostAllocationFailed(_)),
                    "{kind}"
                ),
            }
        }
    }
}

/// FR-850, FR-940: [`replay_model_trace`] over the package route. The replay
/// reads the request's package bytes and the handoff `supply`, never a source
/// provision: the strict reader admits the bytes against the request's domain
/// packages, the supply is attached to the `BarePackage`, the model system is
/// built from its model-check input and the envelope's clause is its package
/// form, read by its `clause_node` (FR-128). An untimed authored clause and a
/// package-level freedom item over a model subject are replayed, and so is an
/// `invariant` state clause from its package row (FR-951). Authored timed
/// clauses use the same timed replay as the source route.
///
/// # Errors
///
/// [`ReplayRefusal`] as [`replay_model_trace`] refuses, and a fault when the
/// bytes or supply the analysis admitted do not admit again.
#[implements(
    "FR-1051-AC-4",
    "FR-128-AC-1",
    "FR-128-AC-4",
    "FR-128-AC-5",
    "FR-128-AC-13"
)]
#[implements("FR-128-AC-20")]
#[implements("FR-1051-AC-20")]
pub fn replay_model_trace_from_package<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    supply: HandoffSupply<'_>,
    subject: &ModelTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    replay_model_trace_from_package_with_target(
        wire,
        packages,
        None,
        supply,
        subject,
        envelope,
        reference_budget,
        replay_limits,
        cancel,
    )
}

/// Replay an admitted model-derived item through its original typed selector.
#[implements("FR-071-AC-34", "FR-128-AC-19")]
pub fn replay_model_subject_from_package<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    target: ModelSubjectTarget,
    supply: HandoffSupply<'_>,
    subject: &ModelTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    poll_cancel(cancel)?;
    validate_model_subject_target(&target, envelope)?;
    replay_model_trace_from_package_with_target(
        wire,
        packages,
        Some(target),
        supply,
        subject,
        envelope,
        reference_budget,
        replay_limits,
        cancel,
    )
}

#[implements("FR-940-AC-6", "FR-850-AC-2")]
fn replay_model_trace_from_package_with_target<
    P: FamilyPayload + Borrow<TemporalCounterexample>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    model_subject_target: Option<ModelSubjectTarget>,
    supply: HandoffSupply<'_>,
    subject: &ModelTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    poll_cancel(cancel)?;
    let result = (|| {
        let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("FR-850", cause));
        let request = match model_subject_target {
            Some(target) => ReplayRequest::decode_model_subject(wire, target, replay_limits, true)?,
            None => ReplayRequest::decode_package_route(wire, replay_limits)?,
        };
        let limits = request_limits(
            request.stage_limits(),
            request.accounting_limits(),
            replay_limits,
        )?;
        request.check_external_package_bytes(
            supply
                .dependencies
                .iter()
                .map(|artifact| artifact.bytes.len()),
        )?;
        // The request's own `i2.*` stage limits bound this read (FR-255).
        let read_limits = limits.spine.imports;
        let mut budget = read_limits
            .native_join_limits()
            .budget()
            .with_read_storage_limit(u64::MAX);
        let (admitted, dependencies) = supply.admit_package(
            request.package().bytes(),
            &packages,
            read_limits,
            &mut budget,
        )?;
        let identities =
            fsl_package::ReadIdentityRows::read(supply.identities, &admitted, &mut budget)
                .map_err(|refusal| handoff_identities_refusal(refusal, &budget))?;
        let equality = supply
            .equality
            .map(|bytes| fsl_package::ReadEqualityRows::read(bytes, &admitted))
            .transpose()
            .map_err(|_| fault("handoff-equality-admit"))?;
        let bare = fsl_package::BarePackage::new(&admitted)
            .with_dependency_artifacts(&dependencies, &mut budget)
            .and_then(|package| {
                package
                    .with_supply(
                        fsl_package::BareSupply {
                            identities: &identities,
                            equality: equality.as_ref(),
                        },
                        &mut budget,
                    )
                    .map_err(fsl_package::DependencyJoinRefusal::from)
            })
            .map_err(|refusal| handoff_join_refusal(refusal, &budget))?;
        if let Some(target) = request.model_subject_target() {
            let selections = fsl_package::AnalysisView::model_selections(&bare);
            let selected = selections
                .iter()
                .filter_map(|selection| fsl_semantics::check::model_root_key(selection).ok())
                .any(|root| root == *target.model_root());
            if !selected {
                return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                    clause_node: target.model_root().clone(),
                }));
            }
            let read = fsl_eval::simulation::model::selected_model_identities(
                &selections,
                &subject.universes,
            );
            validate_model_subject_selection(target, &read)?;
        }
        refuse_model_alphabet_for_a_task_item(names_package_task_product_item(
            &bare,
            envelope.occurrence_key(),
        )?)?;
        // A timed model-class clause is read only under the original ledger that
        // admitted the package: the caller's own ledger when it supplies one,
        // else the one this replay admitted the package under.
        let mut input = fsl_eval::simulation::model::PackageModelInput::of(
            &bare,
            &packages,
            limits.spine.model,
        )
        .map_err(|_| fault("package-route-input"))?;
        input = match reference_budget {
            Some((budget, identity)) => input.with_reference_budget(budget, identity),
            None => input.with_reference_budget(
                std::sync::Arc::new(std::sync::Mutex::new(budget)),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            ),
        };
        let payload: &TemporalCounterexample = envelope.family_payload().borrow();
        let (for_deadlock, for_race) = derived_items(payload);
        let invariant_row = input
            .state_clauses()
            .iter()
            .find(|entry| entry.invariant && entry.identity == *envelope.clause_node());
        if subject.timed.is_some()
            && (invariant_row.is_some()
                || for_deadlock
                || for_race
                || matches!(payload.kind, CounterexampleKind::TimeLock))
        {
            return Err(fault("package-route-replays-no-timed-reading-yet"));
        }
        let documents = request.byte_provision().snapshots();
        let meter = request.accounting_limits();
        let admission = ModelSimulationRequest {
            input: input.input(),
            packages: &packages,
            normalization: limits.spine.model,
            snapshots: &documents,
            initial: subject.initial.clone(),
            universes: subject.universes.clone(),
            observation: limits.observation,
            expansion: subject.expansion,
            meter,
            emit: limits.spine.package.emit(),
        };
        if let Some(entry) = invariant_row {
            let system = ModelSystem::new_with_cancel(admission, cancel)
                .map_err(ReplayRefusal::Admission)?;
            system.cancel_plan_with(cancel);
            poll_cancel(cancel)?;
            // FR-128, FR-951: an `invariant` state clause is read from the
            // package's own clause row by its `claim_names` occurrence.
            let expected = OccurrenceKey::new(entry.identity.clone(), entry.claim.clone());
            if expected != *envelope.occurrence_key() {
                return Err(refused(ModelTraceRefusal::ItemIdentity {
                    clause_node: envelope.clause_node().clone(),
                    occurrence_key: Box::new(envelope.occurrence_key().clone()),
                    expected_node: entry.identity.clone(),
                    expected_key: Box::new(expected),
                }));
            }
            let settlement = invariant(&system, payload, &entry.name)?;
            return Ok(ModelTraceReplayResult {
                settlement,
                hints: Vec::new(),
                terminals: input.input().terminal_keys(),
            });
        }
        let system = if for_deadlock {
            ModelSystem::new_over_read_identities(admission)
        } else {
            ModelSystem::new_with_cancel(admission, cancel)
        }
        .map_err(ReplayRefusal::Admission)?;
        system.cancel_plan_with(cancel);
        poll_cancel(cancel)?;
        if for_deadlock || for_race || matches!(payload.kind, CounterexampleKind::TimeLock) {
            // A package-level freedom item over a model subject is anchored at
            // the `model_root` node of a model selection the package records, with
            // the `generated` occurrence 0, as [`resolve_item`] anchors it.
            let anchored = fsl_package::AnalysisView::model_selections(&bare)
                .iter()
                .filter_map(|selection| fsl_semantics::check::model_root_key(selection).ok())
                .any(|root| root == *envelope.clause_node());
            if !anchored {
                return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                    clause_node: envelope.clause_node().clone(),
                }));
            }
            let expected = OccurrenceKey::new(
                envelope.clause_node().clone(),
                filament_exact::Origin::new(filament_exact::Role::new("generated"), 0),
            );
            if expected != *envelope.occurrence_key() {
                return Err(refused(ModelTraceRefusal::ItemIdentity {
                    clause_node: envelope.clause_node().clone(),
                    occurrence_key: Box::new(envelope.occurrence_key().clone()),
                    expected_node: envelope.clause_node().clone(),
                    expected_key: Box::new(expected),
                }));
            }
            let (settlement, hints) = settle(&system, payload, None, false)?;
            return Ok(ModelTraceReplayResult {
                settlement,
                hints,
                terminals: input.input().terminal_keys(),
            });
        }
        let (native_clause, clause) = input
            .temporal_clause_with_source(
                envelope.occurrence_key(),
                filament_semantic_value::checking::CheckingLimits::default().nodes(),
            )
            .map_err(|refusal| {
                refused(match refusal.pending_fact() {
                    Some((fact, node)) => ModelTraceRefusal::PendingClauseForm {
                        clause_node: envelope.clause_node().clone(),
                        fact,
                        node: node.clone(),
                    },
                    None => ModelTraceRefusal::UnknownTemporalClause {
                        clause_node: envelope.clause_node().clone(),
                    },
                })
            })?;
        let occurrence = identity::admitted_clause_occurrence(&bare, &clause)
            .map_err(|_| fault("package-clause-identity"))?;
        let expected =
            OccurrenceKey::new(envelope.clause_node().clone(), occurrence.origin().clone());
        if expected != *envelope.occurrence_key() {
            return Err(refused(ModelTraceRefusal::ItemIdentity {
                clause_node: envelope.clause_node().clone(),
                occurrence_key: Box::new(envelope.occurrence_key().clone()),
                expected_node: envelope.clause_node().clone(),
                expected_key: Box::new(expected),
            }));
        }
        admit_replay_fairness(&payload.fairness, clause.fairness())?;
        let letters = own_clause_letters(&system, &native_clause, envelope.occurrence_key())?;
        let formula = Some(FormulaReplay {
            clause: &clause,
            letters: &letters,
            meter,
        });
        let original = match &subject.timed {
            Some(reading) => timed::settle(
                &timed::timed_subject(&system, &reading.model, reading.max_clocks)?,
                payload,
                formula,
                &reading.exploration,
                cancel,
            ),
            None => settle(&system, payload, formula, subject.stutter_closure),
        }
        .map(|(settlement, hints)| ModelTraceReplayResult {
            settlement,
            hints,
            terminals: input.input().terminal_keys(),
        });
        finish_own_letters(Some(&letters), original)
    })();
    match result {
        Ok(result) => {
            if !matches!(result.settlement, ModelTraceSettlement::Stopped { .. }) {
                poll_cancel(cancel)?;
            }
            Ok(result)
        }
        Err(error) => {
            if error.code() == Code::Cancelled {
                if let Some(cause) = cancel.tripped() {
                    return Err(ReplayRefusal::Cancelled(cause));
                }
            }
            Err(error)
        }
    }
}

/// Replay a model trace while recompiling with explicit temporal clock selections.
#[implements(
    "FR-1051-AC-4",
    "FR-128-AC-1",
    "FR-128-AC-4",
    "FR-128-AC-5",
    "FR-128-AC-13"
)]
#[implements("FR-128-AC-20")]
#[implements("FR-1051-AC-20")]
pub fn replay_model_trace_with_temporal_selections<
    P: FamilyPayload + Borrow<TemporalCounterexample>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    subject: &ModelTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    replay_model_trace_with_target(
        wire,
        packages,
        None,
        subject,
        envelope,
        reference_budget,
        temporal_selections,
        replay_limits,
        cancel,
    )
}

/// Replay a source model-derived item through its original typed selector.
#[implements("FR-071-AC-34", "FR-128-AC-19")]
pub fn replay_model_subject<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    target: ModelSubjectTarget,
    subject: &ModelTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    replay_model_trace_with_target(
        wire,
        packages,
        Some(target),
        subject,
        envelope,
        reference_budget,
        &[],
        replay_limits,
        cancel,
    )
}

#[implements(
    "FR-128-AC-1",
    "FR-128-AC-4",
    "FR-128-AC-5",
    "FR-128-AC-13",
    "FR-128-AC-20"
)]
fn replay_model_trace_with_target<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    model_target: Option<ModelSubjectTarget>,
    subject: &ModelTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    poll_cancel(cancel)?;
    if let Some(target) = &model_target {
        validate_model_subject_target(target, envelope)?;
    }
    let payload: &TemporalCounterexample = envelope.family_payload().borrow();
    let result = (|| {
        replay_on(
            wire,
            packages,
            reference_budget,
            model_target,
            Some(subject),
            temporal_selections,
            replay_limits,
            |package, simulation, meter| {
                refuse_model_alphabet_for_a_task_item(names_task_product_item(
                    package.0,
                    envelope.occurrence_key(),
                ))?;
                if let Some(clause) = resolve_invariant(envelope, package.0)? {
                    let system = ModelSystem::new_with_cancel(simulation(subject), cancel)
                        .map_err(ReplayRefusal::Admission)?;
                    system.cancel_plan_with(cancel);
                    poll_cancel(cancel)?;
                    let settlement = invariant(&system, payload, clause.name());
                    return settlement.map(|settlement| ModelTraceReplayResult {
                        settlement,
                        hints: Vec::new(),
                        terminals: package.0.graph().terminal_keys(),
                    });
                }
                let clause = resolve_item(
                    envelope.clause_node(),
                    envelope.occurrence_key(),
                    payload,
                    package.0,
                    DerivedAnchors::Model,
                    |clause| admit_replay_fairness(&payload.fairness, clause.fairness()),
                )?;
                let system = if resolved_deadlock(payload, clause.is_none()) {
                    ModelSystem::new_over_read_identities(simulation(subject))
                } else {
                    ModelSystem::new_with_cancel(simulation(subject), cancel)
                }
                .map_err(ReplayRefusal::Admission)?;
                system.cancel_plan_with(cancel);
                poll_cancel(cancel)?;
                let evaluator_clause = clause.map(|clause| clause.evaluator_view());
                let letters = clause
                    .map(|clause| own_clause_letters(&system, clause, envelope.occurrence_key()))
                    .transpose()?;
                let formula =
                    evaluator_clause
                        .as_ref()
                        .zip(letters.as_ref())
                        .map(|(clause, letters)| FormulaReplay {
                            clause,
                            letters,
                            meter,
                        });
                let original = match &subject.timed {
                    Some(reading) => timed::settle(
                        &timed::timed_subject(&system, &reading.model, reading.max_clocks)?,
                        payload,
                        formula,
                        &reading.exploration,
                        cancel,
                    ),
                    None => settle(&system, payload, formula, subject.stutter_closure),
                }
                .map(|(settlement, hints)| ModelTraceReplayResult {
                    settlement,
                    hints,
                    terminals: package.0.graph().terminal_keys(),
                });
                finish_own_letters(letters.as_ref(), original)
            },
        )
    })();
    match result {
        Ok(result) => {
            if !matches!(result.settlement, ModelTraceSettlement::Stopped { .. }) {
                poll_cancel(cancel)?;
            }
            Ok(result)
        }
        Err(error) => {
            if error.code() == Code::Cancelled {
                if let Some(cause) = cancel.tripped() {
                    return Err(ReplayRefusal::Cancelled(cause));
                }
            }
            Err(error)
        }
    }
}

#[implements("FR-071-AC-34")]
fn validate_model_subject_target<P: FamilyPayload>(
    target: &ModelSubjectTarget,
    envelope: &WitnessEnvelope<P>,
) -> Result<(), ReplayRefusal> {
    let root = target.model_root();
    let occurrence = envelope.occurrence_key();
    let identity = envelope.obligation_identity();
    let expected_key = OccurrenceKey::new(
        root.clone(),
        filament_exact::Origin::new(filament_exact::Role::new("generated"), 0),
    );
    let expected_model = fsl_package::ModelIdentity::new(root.package().to_owned());
    if envelope.clause_node() == root
        && occurrence == &expected_key
        && identity.node() == root
        && identity.model() == Some(&expected_model)
        && identity.ordinal() == 0
        && envelope.model_subject_target() == Some(target)
        && matches!(envelope.replay_target(), ReplayTarget::ModelSubject(actual) if actual == target)
        && matches!(envelope.source(), crate::EnvelopeSource::ModelTrace)
    {
        return Ok(());
    }
    Err(refused(ModelTraceRefusal::ItemIdentity {
        clause_node: envelope.clause_node().clone(),
        occurrence_key: Box::new(occurrence.clone()),
        expected_node: root.clone(),
        expected_key: Box::new(expected_key),
    }))
}

/// Ensure the admitted model simulation reads exactly the model named by
/// the typed target. `selected_model_identities` is the same shared selector
/// used by `ModelSystem::new_over_read_identities`.
#[implements("FR-071-AC-34")]
fn validate_model_subject_selection(
    target: &ModelSubjectTarget,
    selected: &[filament_checked::model::domain_package::DomainPackageRef],
) -> Result<(), ReplayRefusal> {
    if selected.len() == 1 && selected[0].identity == target.model_root().package() {
        return Ok(());
    }
    Err(refused(ModelTraceRefusal::UnknownTemporalClause {
        clause_node: target.model_root().clone(),
    }))
}

#[cfg(test)]
mod model_subject_selection_tests {
    use super::{validate_model_subject_selection, ModelTraceSubject};
    use crate::ModelSubjectTarget;
    use filament_checked::{key::DeclarationKey, model::domain_package::DomainPackageRef};
    use filament_exact::{NodeKey, Origin, PathSegment, Role};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_eval::simulation::model::{
        selected_model_identities, ExpansionLimits, PopulationUniverse,
    };
    use ix_trace_rs::trace;

    fn universe(identity: &str) -> PopulationUniverse {
        PopulationUniverse {
            population: DeclarationKey {
                package: identity.to_owned(),
                node: format!("ix://{identity}/population"),
            },
            keys: Vec::new(),
        }
    }

    fn subject(universes: Vec<PopulationUniverse>) -> ModelTraceSubject {
        ModelTraceSubject {
            initial: Vec::new(),
            universes,
            expansion: ExpansionLimits { max_candidates: 1 },
            timed: None,
            stutter_closure: false,
        }
    }

    #[trace("FR-071-AC-34")]
    #[test]
    fn model_target_requires_the_effective_selection_to_name_its_model() {
        let root = NodeKey::new("model-a", vec![PathSegment::Text("model_root".into())], 0)
            .expect("model root");
        let occurrence = OccurrenceKey::new(root, Origin::new(Role::new("generated"), 0));
        let target = ModelSubjectTarget::from_occurrence(&occurrence).expect("model target");
        let selections = [
            DomainPackageRef {
                identity: "model-a".to_owned(),
            },
            DomainPackageRef {
                identity: "model-b".to_owned(),
            },
        ];

        let both = subject(vec![universe("model-a"), universe("model-b")]);
        let selected = selected_model_identities(&selections, &both.universes);
        assert!(validate_model_subject_selection(&target, &selected).is_err());

        let one = subject(vec![universe("model-a")]);
        let selected = selected_model_identities(&selections, &one.universes);
        assert!(validate_model_subject_selection(&target, &selected).is_ok());
    }
}

/// Replay a counterexample against an already checked source package whose
/// temporal clause contains a pending reference literal, or whose available
/// declaration identity is retained by source analysis under FR-621.
///
/// The current I2 expression vocabulary cannot serialize a pending
/// `ReferenceLiteral` as a `value/literal` string under `Reference<T>`. This
/// source-backed path validates the checked clause identity and fairness
/// directly. FR-621's caller also validates the exact retained declaration
/// before selecting this entry. It independently re-executes the witness against a
/// fresh model system built from that same immutable checked package. Ordinary
/// wire replay continues through [`replay_model_trace`].
///
/// # Errors
///
/// [`ReplayRefusal`] when the envelope names another clause, its fairness
/// differs, or witness re-execution refuses.
#[implements("FR-1051-AC-20")]
#[implements("FR-621-AC-31", "FR-128-AC-18")]
#[implements("FR-128-AC-20")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub fn replay_checked_source_model_trace<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    subject: &CheckedSubject<'_>,
    envelope: &WitnessEnvelope<P>,
    stutter_closure: bool,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    poll_cancel(cancel)?;
    let result = (|| {
        let SubjectPackage::Source { package, .. } = subject.package else {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: envelope.clause_node().clone(),
            }));
        };
        let node = package
            .graph()
            .temporal_clauses()
            .iter()
            .find(|node| {
                node.identity() == *envelope.clause_node()
                    && node.claim() == envelope.occurrence_key().origin()
            })
            .or_else(|| {
                package
                    .graph()
                    .temporal_clauses()
                    .iter()
                    .find(|node| node.identity() == *envelope.clause_node())
            })
            .ok_or_else(|| {
                refused(ModelTraceRefusal::UnknownTemporalClause {
                    clause_node: envelope.clause_node().clone(),
                })
            })?;
        let expected_key = OccurrenceKey::new(node.identity(), node.claim().clone());
        if envelope.clause_node() != &node.identity() || envelope.occurrence_key() != &expected_key
        {
            return Err(refused(ModelTraceRefusal::ItemIdentity {
                clause_node: envelope.clause_node().clone(),
                occurrence_key: Box::new(envelope.occurrence_key().clone()),
                expected_node: node.identity(),
                expected_key: Box::new(expected_key),
            }));
        }
        let clause = node.clause();
        let evaluator_clause = clause.evaluator_view();
        let payload: &TemporalCounterexample = envelope.family_payload().borrow();
        admit_replay_fairness(&payload.fairness, clause.fairness())?;
        let system = ModelSystem::new_with_cancel(subject.simulation(), cancel)
            .map_err(ReplayRefusal::Admission)?
            .with_proof_bounds(&subject.proof_bounds)
            .with_identity_limits(identity);
        system.cancel_plan_with(cancel);
        poll_cancel(cancel)?;
        let letters = own_clause_letters(&system, clause, envelope.occurrence_key())?;
        let formula = Some(FormulaReplay {
            clause: &evaluator_clause,
            letters: &letters,
            meter: subject.limits.meter,
        });
        let original =
            settle(&system, payload, formula, stutter_closure).map(|(settlement, hints)| {
                ModelTraceReplayResult {
                    settlement,
                    hints,
                    terminals: package.graph().terminal_keys(),
                }
            });
        finish_own_letters(Some(&letters), original)
    })();
    match result {
        Ok(result) => {
            if !matches!(result.settlement, ModelTraceSettlement::Stopped { .. }) {
                poll_cancel(cancel)?;
            }
            Ok(result)
        }
        Err(error) => {
            if error.code() == Code::Cancelled {
                if let Some(cause) = cancel.tripped() {
                    return Err(ReplayRefusal::Cancelled(cause));
                }
            }
            Err(error)
        }
    }
}

/// Replay a timed counterexample from its checked subject and native claim.
/// The checker resolves the claim, builds its timed system and reads its atoms
/// from the retained checked package. The exploration and clock bounds are
/// the original run's bounds.
///
/// # Errors
/// Returns the same identity, fairness, admission and timed-step refusals as
/// the ordinary model replay entry.
#[cfg(feature = "test-support")]
#[doc(hidden)]
#[implements("FR-1051-AC-4", "FR-237-AC-1", "FR-237-AC-2", "FR-237-AC-4")]
#[implements("FR-237-AC-17")]
pub fn replay_timed_counterexample<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    subject: &CheckedSubject<'_>,
    reading: &TimedReplay,
    envelope: &WitnessEnvelope<P>,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    poll_cancel(cancel)?;
    let result = (|| {
        let SubjectPackage::Source { package, .. } = subject.package else {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: envelope.clause_node().clone(),
            }));
        };
        let payload: &TemporalCounterexample = envelope.family_payload().borrow();
        let clause = resolve_item(
            envelope.clause_node(),
            envelope.occurrence_key(),
            payload,
            package,
            DerivedAnchors::Model,
            |clause| {
                if payload.fairness == clause.fairness() {
                    Ok(())
                } else {
                    Err(refused(ModelTraceRefusal::FairnessSet {
                        payload: payload.fairness.clone(),
                        recompiled: clause.fairness().to_vec(),
                    }))
                }
            },
        )?;
        let system = ModelSystem::new_with_cancel(subject.simulation(), cancel)
            .map_err(ReplayRefusal::Admission)?
            .with_proof_bounds(&subject.proof_bounds);
        system.cancel_plan_with(cancel);
        poll_cancel(cancel)?;
        let letters = clause
            .map(|clause| own_clause_letters(&system, clause, envelope.occurrence_key()))
            .transpose()?;
        let clause = clause.map(|clause| clause.evaluator_view());
        let formula = clause
            .as_ref()
            .zip(letters.as_ref())
            .map(|(clause, letters)| FormulaReplay {
                clause,
                letters,
                meter: subject.limits.meter,
            });
        let original = timed::settle(
            &timed::timed_subject(&system, &reading.model, reading.max_clocks)?,
            payload,
            formula,
            &reading.exploration,
            cancel,
        )
        .map(|(settlement, hints)| ModelTraceReplayResult {
            settlement,
            hints,
            terminals: package.graph().terminal_keys(),
        });
        finish_own_letters(letters.as_ref(), original)
    })();
    match result {
        Ok(result) => {
            if !matches!(result.settlement, ModelTraceSettlement::Stopped { .. }) {
                poll_cancel(cancel)?;
            }
            Ok(result)
        }
        Err(error) => {
            if error.code() == Code::Cancelled {
                if let Some(cause) = cancel.tripped() {
                    return Err(ReplayRefusal::Cancelled(cause));
                }
            }
            Err(error)
        }
    }
}

/// FR-217 (ADR-027 PX-2): replay `envelope`'s protocol counterexample over
/// `subject` by [`replay_model_trace`]'s rules, re-executing each step
/// through the subject's protocol system under its resolved memory models
/// and store buffer bound (FR-227): a step whose recomputed post-state
/// differs under them refuses on its state key, and one whose recomputed
/// memory component differs from the one it carries refuses
/// [`ModelTraceRefusal::MemoryComponent`] (ADR-025 MK-2). An authored
/// clause's payload carries the fairness set the recompiled clause and
/// protocol give, scheduler constraints included (FR-212), and a lasso's
/// loop must be fair under it over FR-212's classes, enabledness read from
/// the protocol system at every loop state. For a deadlock it checks that
/// no protocol step is enabled at the last state, that some protocol
/// instance is live there, and that the blocked threads recompute equal to
/// the payload's.
///
/// # Errors
///
/// [`ReplayRefusal`] as [`replay_model_trace`] returns it; a protocol that
/// does not build refuses with its own code, a payload fairness set that
/// differs from the recompiled one refuses `stale_dependency`/
/// `content-mismatch`, and an unfair lasso `invalid_runtime_input`/
/// `invalid-value`.
#[implements(
    "FR-1051-AC-4",
    "FR-217-AC-1",
    "FR-217-AC-2",
    "FR-217-AC-3",
    "FR-217-AC-10"
)]
pub fn replay_protocol_trace<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    replay_protocol_trace_with_temporal_selections(
        wire,
        packages,
        subject,
        envelope,
        reference_budget,
        &[],
        replay_limits,
    )
}

/// Replay a protocol trace while recompiling with explicit temporal clock selections.
#[implements(
    "FR-1051-AC-4",
    "FR-217-AC-1",
    "FR-217-AC-2",
    "FR-217-AC-3",
    "FR-217-AC-10"
)]
#[implements("FR-1051-AC-20")]
pub fn replay_protocol_trace_with_temporal_selections<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    replay_limits: ReplayLimits,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    replay_protocol_trace_with_target(
        wire,
        packages,
        None,
        None,
        subject,
        envelope,
        reference_budget,
        temporal_selections,
        replay_limits,
    )
}

/// Replay an internally constructed protocol counterexample through its
/// typed model-subject selector on the source route.
#[implements("FR-071-AC-34", "FR-941-AC-8")]
pub fn replay_protocol_trace_from_model_subject<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    target: ModelSubjectTarget,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    validate_model_subject_target(&target, envelope)?;
    replay_protocol_trace_with_target(
        wire,
        packages,
        Some(target),
        None,
        subject,
        envelope,
        reference_budget,
        &[],
        replay_limits,
    )
}

/// Replay a protocol loop proof using its generated model root and separate
/// protocol repeat occurrence.
#[implements("FR-071-AC-34", "FR-217-AC-1", "FR-730-AC-1")]
pub fn replay_protocol_model_subject_with_temporal_selections<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    target: ModelSubjectTarget,
    protocol_occurrence: &OccurrenceKey,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    replay_limits: ReplayLimits,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    validate_model_subject_target(&target, envelope)?;
    replay_protocol_trace_with_target(
        wire,
        packages,
        Some(target),
        Some(protocol_occurrence),
        subject,
        envelope,
        reference_budget,
        temporal_selections,
        replay_limits,
    )
}

#[implements("FR-941-AC-8", "FR-850-AC-2")]
fn replay_protocol_trace_with_target<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    model_subject_target: Option<ModelSubjectTarget>,
    protocol_occurrence: Option<&OccurrenceKey>,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    replay_limits: ReplayLimits,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let typed_target = model_subject_target.is_some();
    let selected_occurrence = protocol_occurrence.unwrap_or_else(|| envelope.occurrence_key());
    replay_on(
        wire,
        packages,
        reference_budget,
        model_subject_target,
        typed_target.then_some(&subject.model),
        temporal_selections,
        replay_limits,
        |package, simulation, meter| {
            // The fairness set depends on the protocol system, so it is
            // compared in `ProtocolReplay::settle`.
            let payload: &TemporalCounterexample<ProtocolTransition> =
                envelope.family_payload().borrow();
            let clause = if typed_target && protocol_occurrence.is_none() {
                None
            } else {
                resolve_item(
                    selected_occurrence.node(),
                    selected_occurrence,
                    payload,
                    package.0,
                    DerivedAnchors::Protocol(&subject.protocol),
                    |_| Ok(()),
                )?
            };
            let simulation = simulation(&subject.model);
            let model = ModelSystem::new(simulation.clone()).map_err(ReplayRefusal::Admission)?;
            admit_protocol_capacities(&model, &simulation, subject)?;
            let protocol_subject = ProtocolSubject {
                model: ModelSubject {
                    simulation,
                    proof_bounds: Vec::new(),
                },
                protocol: subject.protocol.clone(),
                over: subject.over.clone(),
                roles: subject.roles.clone(),
                capacities: subject.capacities.clone(),
                memory: subject.memory.clone(),
            };
            let built = |refusal| refused(ModelTraceRefusal::Protocol(refusal));
            let replayed = ProtocolReplay {
                payload,
                inputs: FairnessInputs::of(&protocol_subject),
                clause,
                claim: selected_occurrence,
                meter,
            };
            let loop_proof_target = match &payload.kind {
                CounterexampleKind::LoopProof(proof) => Some(ProtocolLoopProofTarget {
                    repeat: fsl_semantics::check::ProtocolNodeId(proof.repeat),
                    kind: match proof.obligation {
                        crate::model_check::counterexample::LoopProofObligation::Invariant => {
                            ProtocolLoopProofKind::Invariant
                        }
                        crate::model_check::counterexample::LoopProofObligation::Termination => {
                            ProtocolLoopProofKind::Termination
                        }
                    },
                }),
                _ => None,
            };
            let live_instances = live_instance_bound(subject.max_live_instances);
            let settlement = match SubjectMemory::of(
                &subject.memory,
                subject.max_store_buffer,
                subject.max_messages,
            ) {
                SubjectMemory::Sc => ProtocolReplay::settle(
                    &replayed,
                    &ProtocolSystem::new_with_loop_proof(
                        model,
                        &protocol_subject,
                        Sc,
                        loop_proof_target,
                    )
                    .map_err(built)?
                    .with_max_live_instances(live_instances),
                )?,
                SubjectMemory::Tso(tso) => ProtocolReplay::settle(
                    &replayed,
                    &ProtocolSystem::new_with_loop_proof(
                        model,
                        &protocol_subject,
                        tso,
                        loop_proof_target,
                    )
                    .map_err(built)?
                    .with_max_live_instances(live_instances),
                )?,
                SubjectMemory::Ra(ra) => ProtocolReplay::settle(
                    &replayed,
                    &ProtocolSystem::new_with_loop_proof(
                        model,
                        &protocol_subject,
                        ra,
                        loop_proof_target,
                    )
                    .map_err(built)?
                    .with_max_live_instances(live_instances),
                )?,
            };
            Ok(settlement)
        },
    )
}

/// Replay a protocol counterexample from the admitted package route.
///
/// The package bytes and handoff supply are admitted again, then the protocol
/// and its temporal clause are read from the package-native execution views.
/// This follows the same protocol transition engine as source replay without
/// rebuilding a source `CheckedProtocol`.
#[implements(
    "FR-1051-AC-4",
    "FR-217-AC-1",
    "FR-217-AC-2",
    "FR-217-AC-3",
    "FR-217-AC-10"
)]
#[implements("FR-1051-AC-20")]
#[implements("FR-941-AC-4", "FR-850-AC-2")]
pub fn replay_protocol_trace_from_package<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    supply: HandoffSupply<'_>,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    replay_protocol_trace_from_package_with_target(
        wire,
        packages,
        None,
        None,
        supply,
        subject,
        envelope,
        reference_budget,
        replay_limits,
    )
}

/// Replay an internally constructed protocol counterexample through its
/// typed model-subject selector, without an external function target.
#[implements("FR-071-AC-34", "FR-941-AC-8")]
pub fn replay_protocol_trace_from_model_subject_package<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    target: ModelSubjectTarget,
    supply: HandoffSupply<'_>,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    validate_model_subject_target(&target, envelope)?;
    replay_protocol_trace_from_package_with_target(
        wire,
        packages,
        Some(target),
        None,
        supply,
        subject,
        envelope,
        reference_budget,
        replay_limits,
    )
}

/// Replay an admitted package loop proof with a generated model-root selector
/// and an independently validated protocol repeat occurrence.
#[implements("FR-071-AC-34", "FR-217-AC-1", "FR-730-AC-1", "FR-850-AC-2")]
pub fn replay_protocol_model_subject_from_package<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    target: ModelSubjectTarget,
    protocol_occurrence: &OccurrenceKey,
    supply: HandoffSupply<'_>,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    validate_model_subject_target(&target, envelope)?;
    replay_protocol_trace_from_package_with_target(
        wire,
        packages,
        Some(target),
        Some(protocol_occurrence),
        supply,
        subject,
        envelope,
        reference_budget,
        replay_limits,
    )
}

#[implements("FR-941-AC-8", "FR-850-AC-2")]
fn replay_protocol_trace_from_package_with_target<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    model_subject_target: Option<ModelSubjectTarget>,
    protocol_occurrence: Option<&OccurrenceKey>,
    supply: HandoffSupply<'_>,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("FR-850", cause));
    let request = match model_subject_target {
        Some(target) => ReplayRequest::decode_model_subject(wire, target, replay_limits, true)?,
        None => ReplayRequest::decode_package_route(wire, replay_limits)?,
    };
    let limits = request_limits(
        request.stage_limits(),
        request.accounting_limits(),
        replay_limits,
    )?;
    request.check_external_package_bytes(
        supply
            .dependencies
            .iter()
            .map(|artifact| artifact.bytes.len()),
    )?;
    // The request's own `i2.*` stage limits bound this read (FR-255).
    let read_limits = limits.spine.imports;
    let mut budget = read_limits
        .native_join_limits()
        .budget()
        .with_read_storage_limit(u64::MAX);
    let (admitted, dependencies) = supply.admit_package(
        request.package().bytes(),
        &packages,
        read_limits,
        &mut budget,
    )?;
    let identities = fsl_package::ReadIdentityRows::read(supply.identities, &admitted, &mut budget)
        .map_err(|refusal| handoff_identities_refusal(refusal, &budget))?;
    let equality = supply
        .equality
        .map(|bytes| fsl_package::ReadEqualityRows::read(bytes, &admitted))
        .transpose()
        .map_err(|_| fault("handoff-equality-admit"))?;
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_dependency_artifacts(&dependencies, &mut budget)
        .and_then(|package| {
            package
                .with_supply(
                    fsl_package::BareSupply {
                        identities: &identities,
                        equality: equality.as_ref(),
                    },
                    &mut budget,
                )
                .map_err(fsl_package::DependencyJoinRefusal::from)
        })
        .map_err(|refusal| handoff_join_refusal(refusal, &budget))?;
    if let Some(target) = request.model_subject_target() {
        let selections = fsl_package::AnalysisView::model_selections(&bare);
        let selected = selections
            .iter()
            .filter_map(|selection| fsl_semantics::check::model_root_key(selection).ok())
            .any(|root| root == *target.model_root());
        if !selected {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: target.model_root().clone(),
            }));
        }
        let read = fsl_eval::simulation::model::selected_model_identities(
            &selections,
            &subject.model.universes,
        );
        validate_model_subject_selection(target, &read)?;
    }
    let mut input =
        fsl_eval::simulation::model::PackageModelInput::of(&bare, &packages, limits.spine.model)
            .map_err(|_| fault("package-route-input"))?;
    if let Some((budget, identity)) = reference_budget {
        input = input.with_reference_budget(budget, identity);
    }
    if subject.model.timed.is_some() {
        return Err(fault("package-route-replays-no-timed-reading-yet"));
    }
    let documents = request.byte_provision().snapshots();
    let meter = request.accounting_limits();
    let model_input = input.input();
    let simulation = ModelSimulationRequest {
        input: model_input.clone(),
        packages: &packages,
        normalization: limits.spine.model,
        snapshots: &documents,
        initial: subject.model.initial.clone(),
        universes: subject.model.universes.clone(),
        observation: limits.observation,
        expansion: subject.model.expansion,
        meter,
        emit: limits.spine.package.emit(),
    };
    let model = ModelSystem::new(simulation.clone()).map_err(ReplayRefusal::Admission)?;
    let protocol_subject = ProtocolSubject {
        model: fsl_eval::model_subject::ModelSubject {
            simulation,
            proof_bounds: Vec::new(),
        },
        protocol: subject.protocol.clone(),
        over: subject.over.clone(),
        roles: subject.roles.clone(),
        capacities: subject.capacities.clone(),
        memory: subject.memory.clone(),
    };
    let protocol_form = model_input
        .protocol_definition(&subject.protocol)
        .and_then(|definition| match definition {
            fsl_eval::simulation::model::ProtocolDefinition::Package(form) => Some(form),
            fsl_eval::simulation::model::ProtocolDefinition::Source(_) => None,
        })
        .ok_or_else(|| {
            refused(ModelTraceRefusal::Protocol(
                ProtocolRefusal::UnknownProtocol {
                    protocol: subject.protocol.clone(),
                },
            ))
        })?;
    let protocol_node = bare
        .node_key(protocol_form.protocol.clause())
        .ok_or_else(|| fault("package-protocol-identity"))?;
    let payload: &TemporalCounterexample<ProtocolTransition> = envelope.family_payload().borrow();
    let (for_deadlock, for_race) = derived_items(payload);
    let for_lock = matches!(payload.kind, CounterexampleKind::TimeLock);
    let replay_node =
        protocol_occurrence.map_or_else(|| envelope.clause_node(), |occurrence| occurrence.node());
    let replay_occurrence = protocol_occurrence.unwrap_or_else(|| envelope.occurrence_key());
    let loop_proof_target = match &payload.kind {
        CounterexampleKind::LoopProof(proof) => Some(ProtocolLoopProofTarget {
            repeat: fsl_semantics::check::ProtocolNodeId(proof.repeat),
            kind: match proof.obligation {
                crate::model_check::counterexample::LoopProofObligation::Invariant => {
                    ProtocolLoopProofKind::Invariant
                }
                crate::model_check::counterexample::LoopProofObligation::Termination => {
                    ProtocolLoopProofKind::Termination
                }
            },
        }),
        _ => None,
    };
    let clause = if for_deadlock || for_race || for_lock || loop_proof_target.is_some() {
        if (request.model_subject_target().is_none() || protocol_occurrence.is_some())
            && *replay_node != protocol_node
        {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: replay_node.clone(),
            }));
        }
        let origin = if let Some(target) = loop_proof_target {
            let repeat = protocol_form
                .controls
                .iter()
                .find(|control| {
                    control.id == target.repeat
                        && control.operation == fsl_package::protocol_view::ControlOperation::Repeat
                })
                .ok_or_else(|| fault("package-loop-proof-repeat-identity"))?;
            filament_exact::Origin::new(
                filament_exact::Role::new("repeat"),
                u64::try_from(repeat.id.0)
                    .map_err(|_| fault("package-loop-proof-repeat-ordinal"))?,
            )
        } else {
            filament_exact::Origin::new(filament_exact::Role::new("declaration"), 0)
        };
        if request.model_subject_target().is_none() || protocol_occurrence.is_some() {
            let expected = OccurrenceKey::new(protocol_node.clone(), origin);
            if expected != *replay_occurrence {
                return Err(refused(ModelTraceRefusal::ItemIdentity {
                    clause_node: protocol_node.clone(),
                    occurrence_key: Box::new(replay_occurrence.clone()),
                    expected_node: protocol_node,
                    expected_key: Box::new(expected),
                }));
            }
        }
        None
    } else {
        let (native_clause, clause) = input
            .temporal_run_clause_with_source(
                replay_occurrence,
                filament_semantic_value::checking::CheckingLimits::default().nodes(),
            )
            .map_err(|refusal| {
                refused(match refusal.pending_fact() {
                    Some((fact, node)) => ModelTraceRefusal::PendingClauseForm {
                        clause_node: envelope.clause_node().clone(),
                        fact,
                        node: node.clone(),
                    },
                    None => ModelTraceRefusal::UnknownTemporalClause {
                        clause_node: envelope.clause_node().clone(),
                    },
                })
            })?;
        let occurrence = identity::admitted_clause_occurrence(&bare, &clause)
            .map_err(|_| fault("package-clause-identity"))?;
        let expected = OccurrenceKey::new(replay_node.clone(), occurrence.origin().clone());
        if expected != *replay_occurrence || occurrence.node() != replay_node {
            return Err(refused(ModelTraceRefusal::ItemIdentity {
                clause_node: replay_node.clone(),
                occurrence_key: Box::new(replay_occurrence.clone()),
                expected_node: occurrence.node().clone(),
                expected_key: Box::new(OccurrenceKey::new(
                    occurrence.node().clone(),
                    occurrence.origin().clone(),
                )),
            }));
        }
        Some(native_clause)
    };
    admit_protocol_capacities(&model, &protocol_subject.model.simulation, subject)?;
    let replayed = ProtocolReplay {
        payload,
        inputs: FairnessInputs::of(&protocol_subject),
        clause: clause.as_ref(),
        claim: replay_occurrence,
        meter,
    };
    let live_instances = live_instance_bound(subject.max_live_instances);
    let built = |refusal| refused(ModelTraceRefusal::Protocol(refusal));
    let settlement = match SubjectMemory::of(
        &subject.memory,
        subject.max_store_buffer,
        subject.max_messages,
    ) {
        SubjectMemory::Sc => ProtocolReplay::settle(
            &replayed,
            &ProtocolSystem::new_package_with_loop_proof(
                model,
                &protocol_subject,
                Sc,
                loop_proof_target,
            )
            .map_err(built)?
            .with_max_live_instances(live_instances),
        )?,
        SubjectMemory::Tso(tso) => ProtocolReplay::settle(
            &replayed,
            &ProtocolSystem::new_package_with_loop_proof(
                model,
                &protocol_subject,
                tso,
                loop_proof_target,
            )
            .map_err(built)?
            .with_max_live_instances(live_instances),
        )?,
        SubjectMemory::Ra(ra) => ProtocolReplay::settle(
            &replayed,
            &ProtocolSystem::new_package_with_loop_proof(
                model,
                &protocol_subject,
                ra,
                loop_proof_target,
            )
            .map_err(built)?
            .with_max_live_instances(live_instances),
        )?,
    };
    Ok(settlement)
}

/// What a protocol replay settles over its rebuilt system.
/// The same authored fairness set must be authenticated on either route.
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
fn admit_replay_fairness(
    payload: &[FairnessConstraint],
    declared: &[FairnessConstraint],
) -> Result<(), ReplayRefusal> {
    if payload != declared {
        return Err(refused(ModelTraceRefusal::FairnessSet {
            payload: payload.to_vec(),
            recompiled: declared.to_vec(),
        }));
    }
    Ok(())
}

struct ProtocolReplay<'r> {
    payload: &'r TemporalCounterexample<ProtocolTransition>,
    /// What the checker rebuilds the fairness set from: its own subject.
    inputs: FairnessInputs,
    clause: Option<&'r fsl_semantics::check::CheckedTemporalClause>,
    claim: &'r OccurrenceKey,
    meter: ScalarLimits,
}

impl ProtocolReplay<'_> {
    /// FR-217 over `system`, under whichever memory model the subject's
    /// resolved models need (FR-227).
    #[implements(
        "FR-217-AC-1",
        "FR-217-AC-2",
        "FR-217-AC-3",
        "FR-217-AC-4",
        "FR-217-AC-5",
        "FR-217-AC-6",
        "FR-217-AC-7",
        "FR-217-AC-8",
        "FR-217-AC-9",
        "FR-227-AC-1",
        "FR-227-AC-2",
        "FR-227-AC-3",
        "FR-227-AC-4",
        "FR-227-AC-5",
        "FR-227-AC-6",
        "FR-227-AC-7"
    )]
    #[implements("FSpec-FR-331-AC-87")]
    fn settle<M: MemoryModel>(
        &self,
        system: &ProtocolSystem<'_, M>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let payload = self.payload;
        let evaluator_clause = self.clause.map(|clause| clause.evaluator_view());
        let clause = evaluator_clause.as_ref();
        let result_of = |settlement| ModelTraceReplayResult {
            settlement,
            hints: Vec::new(),
            terminals: system.model().input().terminal_keys(),
        };
        refuse_closure_alphabet(payload)?;
        if let Some(clause) = clause {
            admitted_over(system.model(), clause, payload.over_binding.as_ref())?;
        }
        let fairness = match clause {
            Some(clause) => fairness_set(
                system,
                &self.inputs,
                clause.fairness(),
                clause.protocol_fairness(),
            )
            .map_err(|error| match error {
                ProtocolFairnessError::UnknownOperation { name } => {
                    refused(ModelTraceRefusal::UnknownFairnessOperation { name })
                }
                ProtocolFairnessError::UnknownProtocolTarget { name } => {
                    let _ = name;
                    fault("s3-protocol-fairness-target-remains-resolved")
                }
                ProtocolFairnessError::Encoding(_) => fault("a-fairness-member-encodes"),
            })?,
            None => Vec::new(),
        };
        send_records_in_place(payload)?;
        // A step that the resolved models do not reproduce refuses before a
        // fairness set that differs, which a change of memory model changes
        // too (FR-227-AC-1).
        let replayed = replay_prefix_with_mismatch_explanation(
            system,
            payload,
            &PROTOCOL_STEPS,
            |step, state, transition| {
                system
                    .related_by_failure(state, transition)
                    .map(|relationship| ModelTraceRefusal::ProtocolRelatedBy {
                        step,
                        node: transition.node().unwrap_or("<unknown>").to_owned(),
                        relationship,
                    })
            },
        )?;
        if self.clause.is_some() && payload.fairness != fairness {
            return Err(refused(ModelTraceRefusal::ProtocolFairnessSet {
                payload: payload.fairness.clone(),
                recompiled: fairness,
            }));
        }
        let Some((positions, steps)) = replayed else {
            return Ok(result_of(no_value()));
        };
        if let Some(lasso) = payload.lasso.as_ref() {
            close_loop(system, &positions, lasso.clone())?;
        }
        let letters = self
            .clause
            .map(|clause| own_clause_letters(system.model(), clause, self.claim))
            .transpose()?;
        let formula = clause
            .zip(letters.as_ref())
            .map(|(clause, letters)| FormulaReplay {
                clause,
                letters,
                meter: self.meter,
            });
        let original = (|| {
            Ok(match (&payload.kind, formula.as_ref()) {
                (CounterexampleKind::Deadlock, _) => deadlock(system, payload, &positions, &steps)?,
                (CounterexampleKind::TimeLock, _) => {
                    return Err(refused(ModelTraceRefusal::TimeLockUntimed))
                }
                (CounterexampleKind::Race(race), _) => {
                    if reproduces(
                        &steps,
                        race,
                        system
                            .memory()
                            .models()
                            .contains(&filament_semantic_value::memory::MemoryModelName::Tso),
                    ) {
                        ModelTraceSettlement::Reproduced {
                            value: ModelTraceValue::Truth(false),
                            trace_position: payload.trace_position(),
                        }
                    } else {
                        disagrees(Category::Success)
                    }
                }
                (CounterexampleKind::UndefinedEvaluation(claimed), formula) => {
                    let reads = match formula {
                        Some(formula) => {
                            match undefined_letter(system, payload, &positions, formula)? {
                                LetterRead::NoValue => return Ok(no_value()),
                                LetterRead::Settled(settlement) => return Ok(settlement),
                                LetterRead::Read(first) => ItemReads::Authored(first),
                            }
                        }
                        None => ItemReads::Deadlock,
                    };
                    undefined(system, &NoConstraints, payload, &positions, claimed, &reads)?
                }
                (CounterexampleKind::Formula, Some(formula)) => {
                    check_formula(system, payload, &positions, formula, |lasso| {
                        let Some(states) =
                            loop_states_of(system, payload, &positions, lasso.clone())?
                        else {
                            return Ok(Err(no_value()));
                        };
                        if let Some(constraint) = unfair_member(system, &states, lasso, &fairness)?
                        {
                            return Err(refused(ModelTraceRefusal::UnfairProtocolLasso {
                                constraint: Box::new(constraint),
                            }));
                        }
                        Ok(Ok(states))
                    })?
                    .0
                }
                (CounterexampleKind::Formula, None) => {
                    return Err(fault("formula-counterexample-names-a-clause"))
                }
                (CounterexampleKind::LoopProof(claimed), _) => {
                    let Some(position) = positions.last() else {
                        return Err(fault("loop-proof-prefix-has-final-position"));
                    };
                    let reproduced =
                        system
                            .loop_proof_violation(&position.state)
                            .is_some_and(|violation| {
                                violation.repeat.0 == claimed.repeat
                                    && loop_proof_failure(violation.failure.clone())
                                        == Some(claimed.failure)
                            });
                    if reproduced {
                        ModelTraceSettlement::Reproduced {
                            value: ModelTraceValue::Truth(false),
                            trace_position: payload.trace_position(),
                        }
                    } else {
                        disagrees(Category::Success)
                    }
                }
            })
        })();
        finish_own_letters(letters.as_ref(), original.map(result_of))
    }
}

fn loop_proof_failure(
    failure: fsl_eval::simulation::protocol::ProtocolLoopProofFailure,
) -> Option<crate::model_check::counterexample::LoopProofFailure> {
    use crate::model_check::counterexample::LoopProofFailure as Replayed;
    use fsl_eval::simulation::protocol::ProtocolLoopProofFailure as Evaluated;
    Some(match failure {
        Evaluated::InvariantFalse => Replayed::InvariantFalse,
        Evaluated::Undefined => Replayed::Undefined,
        Evaluated::VariantDidNotDecrease => Replayed::VariantDidNotDecrease,
        Evaluated::VariantBelowFloor => Replayed::VariantBelowFloor,
        Evaluated::EvaluationIncomplete | Evaluated::EvaluationRefused => return None,
        Evaluated::FamilyIncomplete(_) => return None,
    })
}

/// The recompiled package and its library name.
type PackageWithLibrary<'p> = (&'p CheckedPackage, LibraryName);

/// FR-128's recompile and subject re-admission, then
/// `replay` over the recompiled package, the subject's simulation request
/// and the request's evaluation meter.
#[implements("FR-531-AC-69")]
fn replay_on(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    reference_budget: Option<ReferenceBudget>,
    model_subject_target: Option<ModelSubjectTarget>,
    model_subject: Option<&ModelTraceSubject>,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    replay_limits: ReplayLimits,
    replay: impl for<'p> FnOnce(
        PackageWithLibrary<'p>,
        &dyn Fn(&ModelTraceSubject) -> ModelSimulationRequest<'p>,
        ScalarLimits,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let request = match model_subject_target {
        Some(target) => ReplayRequest::decode_model_subject(wire, target, replay_limits, false)?,
        None => ReplayRequest::decode(wire, replay_limits)?,
    };
    let limits = request_limits(
        request.stage_limits(),
        request.accounting_limits(),
        replay_limits,
    )?;
    let compiled =
        recompile_with_temporal_selections(&request, packages, &limits, temporal_selections)?;
    if let Some(target) = request.model_subject_target() {
        let selections = compiled.checked.package().graph().model_selections();
        let selected = selections
            .iter()
            .filter_map(|selection| fsl_semantics::check::model_root_key(selection).ok())
            .any(|root| root == *target.model_root());
        if !selected {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: target.model_root().clone(),
            }));
        }
        if let Some(subject) = model_subject {
            let read = fsl_eval::simulation::model::selected_model_identities(
                selections,
                &subject.universes,
            );
            validate_model_subject_selection(target, &read)?;
        }
    }
    let documents = request.byte_provision().snapshots();
    let meter = request.accounting_limits();
    let package = compiled.checked.package();
    let simulation = |subject: &ModelTraceSubject| {
        let mut input = fsl_eval::simulation::model::ModelCheckInput::source(package);
        if let Some((budget, identity)) = &reference_budget {
            input = input.with_reference_budget(std::sync::Arc::clone(budget), *identity);
        }
        ModelSimulationRequest {
            input,
            packages: &compiled.packages,
            normalization: limits.spine.model,
            snapshots: &documents,
            initial: subject.initial.clone(),
            universes: subject.universes.clone(),
            observation: limits.observation,
            expansion: subject.expansion,
            meter,
            emit: limits.spine.package.emit(),
        }
    };
    replay((package, compiled.package.clone()), &simulation, meter)
}

#[implements("FR-128-AC-20", "FR-145-AC-9", "FR-237-AC-17")]
pub(crate) fn poll_cancel(cancel: &Cancel) -> Result<(), ReplayRefusal> {
    if let Some(cause) = cancel.tripped() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    if cancel.poll() {
        return Err(match cancel.tripped() {
            Some(cause) => ReplayRefusal::Cancelled(cause),
            None => fault("cancellation-has-its-original-cause"),
        });
    }
    Ok(())
}

pub(super) fn refused(refusal: ModelTraceRefusal) -> ReplayRefusal {
    ReplayRefusal::ModelTrace(Box::new(refusal))
}

/// Preserve the native constructor's original typed resource failure.
pub(super) fn native_construction(stop: ExpansionStop) -> ReplayRefusal {
    refused(ModelTraceRefusal::NotSimulated(Box::new(
        NotSimulated::native_construction(stop),
    )))
}

/// FR-128: resolve the envelope's item by its `clause_node` and
/// `occurrence_key` against the recompiled package `package`. A payload only
/// a package-level freedom item has (deadlock, time-lock or race freedom) is
/// keyed by its anchor node (FSpec FR-368, FR-331, AC-277): the `model_root`
/// node with the `generated` occurrence 0 for a model subject, the
/// `protocol_clause` node with the `declaration` occurrence 0 for a protocol
/// subject. An anchor the package does not hold refuses
/// [`ModelTraceRefusal::UnknownTemporalClause`] and another occurrence
/// [`ModelTraceRefusal::ItemIdentity`]; the item resolves to no clause. Any
/// other identity names an authored clause: the package's temporal clause node of that `clause_node`, whose
/// `claim` occurrence the envelope must carry; the caller's
/// `check_fairness` compares the payload's fairness set with the subject's
/// before the clause's own refusals. A package with no such node refuses
/// [`ModelTraceRefusal::UnknownTemporalClause`].
/// Which subject a package-level freedom item is anchored under.
#[derive(Clone, Copy)]
enum DerivedAnchors<'a> {
    /// A model subject: the selected model's `model_root` node.
    Model,
    /// A protocol subject: the named protocol's `protocol_clause` node.
    Protocol(&'a str),
}

/// Whether `occurrence` is the claim occurrence of a release-backed
/// schedulability claim, the item EN-6 settles over the task alphabet.
fn names_task_product_item(package: &CheckedPackage, occurrence: &OccurrenceKey) -> bool {
    let task_sets = package.graph().task_sets();
    task_sets.claims().iter().any(|claim| {
        matches!(
            claim.claim,
            fsl_semantics::check::ScheduleClaim::Schedulable(_)
        ) && claim.occurrence().as_ref() == Some(occurrence)
            && task_sets.task_set_of(claim).is_some_and(|set| {
                task_sets
                    .releases()
                    .iter()
                    .any(|r| r.task_set() == set.name)
            })
    })
}

/// [`names_task_product_item`] over an admitted package read from its bytes.
fn names_package_task_product_item(
    package: &fsl_package::BarePackage<'_>,
    occurrence: &OccurrenceKey,
) -> Result<bool, ReplayRefusal> {
    let roots = fsl_package::schedulability_roots(package.package())
        .map_err(|_| fault("schedulability-roots"))?;
    Ok(roots.iter().any(|root| {
        root.occurrence() == occurrence
            && root.claim().kind() == CheckedSchedulabilityKind::Schedulable
            && root.claim().release_bindings().next().is_some()
    }))
}

/// FR-237: a task-product item replays over the task alphabet, so a
/// model-alphabet payload for one is refused before any step, on both routes.
#[implements("FR-237-AC-13")]
fn refuse_model_alphabet_for_a_task_item(task_item: bool) -> Result<(), ReplayRefusal> {
    if task_item {
        return Err(refused(ModelTraceRefusal::TraceAlphabet {
            required: "task",
            supplied: "model",
        }));
    }
    Ok(())
}

/// FSpec FR-785-AC-5 over a replayed protocol counterexample's subject.
fn admit_protocol_capacities(
    model: &ModelSystem<'_>,
    simulation: &ModelSimulationRequest<'_>,
    subject: &ProtocolTraceSubject,
) -> Result<(), ReplayRefusal> {
    admit_capacity_rule(
        model,
        &simulation.input,
        &subject.protocol,
        &subject.capacities,
        &subject.memory,
    )
    .map(|_| ())
    .map_err(|refusal| match refusal {
        CapacityAdmissionRefusal::Protocol(refusal) => {
            refused(ModelTraceRefusal::Protocol(refusal))
        }
        CapacityAdmissionRefusal::NotSimulated(refusal) => {
            refused(ModelTraceRefusal::NotSimulated(Box::new(refusal)))
        }
    })
}

fn resolve_item<'p, T: SubjectTransition>(
    item_node: &NodeKey,
    item_occurrence: &OccurrenceKey,
    payload: &TemporalCounterexample<T>,
    package: &'p CheckedPackage,
    anchors: DerivedAnchors<'_>,
    check_fairness: impl FnOnce(
        &fsl_semantics::check::CheckedTemporalClause,
    ) -> Result<(), ReplayRefusal>,
) -> Result<Option<&'p fsl_semantics::check::CheckedTemporalClause>, ReplayRefusal> {
    let (for_deadlock, for_race) = derived_items(payload);
    let for_lock = matches!(payload.kind, CounterexampleKind::TimeLock);
    if for_deadlock || for_race || for_lock {
        let (candidates, role) = match anchors {
            DerivedAnchors::Model => (
                package
                    .graph()
                    .model_selections()
                    .iter()
                    .filter_map(|selection| fsl_semantics::check::model_root_key(selection).ok())
                    .collect::<Vec<_>>(),
                "generated",
            ),
            DerivedAnchors::Protocol(name) => (
                package
                    .graph()
                    .protocol_node_keys(name)
                    .and_then(|keys| keys.clause.clone())
                    .into_iter()
                    .collect::<Vec<_>>(),
                "declaration",
            ),
        };
        let clause_node = item_node;
        if !candidates.contains(clause_node) {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: clause_node.clone(),
            }));
        }
        let expected = OccurrenceKey::new(
            clause_node.clone(),
            filament_exact::Origin::new(filament_exact::Role::new(role), 0),
        );
        if expected != *item_occurrence {
            return Err(refused(ModelTraceRefusal::ItemIdentity {
                clause_node: clause_node.clone(),
                occurrence_key: Box::new(item_occurrence.clone()),
                expected_node: clause_node.clone(),
                expected_key: Box::new(expected),
            }));
        }
        return Ok(None);
    }
    let identity_mismatch = |expected_node, expected_key| {
        refused(ModelTraceRefusal::ItemIdentity {
            clause_node: item_node.clone(),
            occurrence_key: Box::new(item_occurrence.clone()),
            expected_node,
            expected_key: Box::new(expected_key),
        })
    };
    if let CounterexampleKind::LoopProof(proof) = &payload.kind {
        let DerivedAnchors::Protocol(name) = anchors else {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: item_node.clone(),
            }));
        };
        let Some(clause_node) = package
            .graph()
            .protocol_node_keys(name)
            .and_then(|keys| keys.clause.clone())
        else {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: item_node.clone(),
            }));
        };
        let valid_repeat = package.graph().protocol(name).is_some_and(|protocol| {
            protocol
                .slots
                .repeats
                .iter()
                .any(|repeat| repeat.node.0 == proof.repeat && repeat.loop_proof.is_some())
        });
        if !valid_repeat {
            return Err(identity_mismatch(
                clause_node.clone(),
                OccurrenceKey::new(
                    clause_node.clone(),
                    filament_exact::Origin::new(
                        filament_exact::Role::new("repeat"),
                        u64::try_from(proof.repeat).unwrap_or(u64::MAX),
                    ),
                ),
            ));
        }
        let expected = OccurrenceKey::new(
            clause_node.clone(),
            filament_exact::Origin::new(
                filament_exact::Role::new("repeat"),
                u64::try_from(proof.repeat).unwrap_or(u64::MAX),
            ),
        );
        if item_node != &clause_node || item_occurrence != &expected {
            return Err(identity_mismatch(clause_node, expected));
        }
        return Ok(None);
    }
    let found = package
        .graph()
        .temporal_clauses()
        .iter()
        .find(|candidate| {
            candidate.identity() == *item_node && candidate.claim() == item_occurrence.origin()
        })
        // Structurally equal clauses share a node: the whole key names the
        // declaration, and a node whose occurrence is not declared still
        // answers with the identity mismatch below.
        .or_else(|| {
            package
                .graph()
                .temporal_clauses()
                .iter()
                .find(|candidate| candidate.identity() == *item_node)
        });
    let Some(found) = found else {
        return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
            clause_node: item_node.clone(),
        }));
    };
    let expected = OccurrenceKey::new(item_node.clone(), found.claim().clone());
    if expected != *item_occurrence {
        return Err(identity_mismatch(item_node.clone(), expected));
    }
    let clause = found.clause();
    check_fairness(clause)?;
    Ok(Some(clause))
}

/// Whether a source-route replay of `payload` is of the derived deadlock
/// item: a counterexample of a deadlock, or of an undefined derived
/// evaluation, over a request item that is no authored clause.
fn resolved_deadlock<T: SubjectTransition>(
    payload: &TemporalCounterexample<T>,
    no_clause: bool,
) -> bool {
    no_clause && derived_items(payload).0
}

/// Which derived items the payload's shape belongs to, as (deadlock-freedom,
/// race-freedom): a deadlock to the first, a race to the second, and an
/// undefined model-side expression with no `over` binding to both. An
/// `invariant` clause's undefined payload has that shape too, so callers
/// resolve an invariant row before consulting this.
fn derived_items<T: SubjectTransition>(payload: &TemporalCounterexample<T>) -> (bool, bool) {
    match &payload.kind {
        CounterexampleKind::Deadlock => (true, false),
        CounterexampleKind::Race(_) => (false, true),
        CounterexampleKind::UndefinedEvaluation(evaluation) => {
            let derived = payload.over_binding.is_none()
                && !matches!(evaluation.site.locus, UndefinedLocus::Atom(_));
            (derived, derived)
        }
        CounterexampleKind::Formula
        | CounterexampleKind::TimeLock
        | CounterexampleKind::LoopProof(_) => (false, false),
    }
}

/// The `invariant` state clause the envelope's clause node names, when it
/// names one (FR-128, FR-951): its occurrence key must be the clause's
/// `state_clause` node and `claim` occurrence.
fn resolve_invariant<'p, P: FamilyPayload>(
    envelope: &WitnessEnvelope<P>,
    package: &'p CheckedPackage,
) -> Result<Option<&'p fsl_semantics::check::CheckedStateClause>, ReplayRefusal> {
    let Some(clause) = package
        .graph()
        .state_clauses()
        .iter()
        .find(|clause| clause.is_invariant() && clause.identity() == *envelope.clause_node())
    else {
        return Ok(None);
    };
    let expected = OccurrenceKey::new(clause.identity(), clause.claim().clone());
    if expected != *envelope.occurrence_key() {
        return Err(refused(ModelTraceRefusal::ItemIdentity {
            clause_node: envelope.clause_node().clone(),
            occurrence_key: Box::new(envelope.occurrence_key().clone()),
            expected_node: clause.identity(),
            expected_key: Box::new(expected),
        }));
    }
    Ok(Some(clause))
}

/// FR-128's replay of an invariant item's counterexample (FR-951): a finite
/// prefix with no loop and no fairness set, refused before any step replays
/// otherwise. The invariant's letter, FR-158's truth of its body over every
/// conforming object of the state, is read at every replayed state in
/// order: it reproduces when it is true at every state before the last and,
/// at the last, false for a `formula` counterexample or undefined at the
/// claimed locus with the claimed cause for an undefined evaluation.
fn invariant(
    system: &ModelSystem<'_>,
    payload: &TemporalCounterexample,
    name: &str,
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    refuse_closure_alphabet(payload)?;
    if payload.lasso.is_some()
        || !matches!(
            payload.kind,
            CounterexampleKind::Formula | CounterexampleKind::UndefinedEvaluation(_)
        )
    {
        return Err(refused(ModelTraceRefusal::InvariantShape));
    }
    admit_replay_fairness(&payload.fairness, &[])?;
    let Some((positions, _)) = replay_prefix(system, payload, &MODEL_STEPS)? else {
        return Ok(no_value());
    };
    let last = positions.len().saturating_sub(1);
    for (index, position) in positions.iter().enumerate() {
        let value = match system.constraint_value(&position.state, name) {
            Ok(value) => value,
            Err(stop) if stop.is_internal_failure() => return Err(fault("invariant-letter")),
            Err(_) => return Ok(no_value()),
        };
        let at_last = index == last;
        match (value, &payload.kind) {
            (ConstraintValue::FamilyIncomplete(cause), _) => {
                return Ok(ModelTraceSettlement::FamilyIncomplete(cause));
            }
            (ConstraintValue::Holds, _) if !at_last => {}
            (ConstraintValue::Holds, _) => return Ok(disagrees(Category::Success)),
            (ConstraintValue::Boundary, CounterexampleKind::Formula) if at_last => {
                return Ok(ModelTraceSettlement::Reproduced {
                    value: ModelTraceValue::Truth(false),
                    trace_position: payload.trace_position(),
                });
            }
            (
                ConstraintValue::Undefined { cause, .. },
                CounterexampleKind::UndefinedEvaluation(claimed),
            ) if at_last
                && claimed.cause == cause
                && claimed.site.position == position_of(index)
                && claimed.site.locus == UndefinedLocus::Invariant(name.to_owned()) =>
            {
                return Ok(ModelTraceSettlement::Reproduced {
                    value: ModelTraceValue::Undefined(UndefinedEvaluation {
                        site: UndefinedSite {
                            position: position_of(index),
                            state_key: position.state_key.clone(),
                            locus: UndefinedLocus::Invariant(name.to_owned()),
                            transition: None,
                            time: None,
                        },
                        cause,
                    }),
                    trace_position: payload.trace_position(),
                });
            }
            (ConstraintValue::Boundary | ConstraintValue::Undefined { .. }, _) => {
                return Ok(disagrees(Category::Violation));
            }
        }
    }
    Ok(no_value())
}

pub(super) fn fault(invariant: &'static str) -> ReplayRefusal {
    ReplayRefusal::Fault(InternalFault::new("replay-model-trace", invariant))
}

/// One replayed position: its state and state key.
pub(super) struct Position<State = ModelSimState> {
    pub(super) state: State,
    pub(super) state_key: fsl_eval::simulation::StateKey,
}

/// One expansion of a subject's state.
type SubjectExpansion<S> = Expansion<
    <S as TransitionSystem>::TransitionId,
    <S as TransitionSystem>::State,
    fsl_eval::simulation::model::ModelFinding,
>;

/// The successors of `state`, or the stop an expansion returned.
#[allow(
    clippy::type_complexity,
    reason = "an expansion or its stop, or a refusal"
)]
pub(super) fn expand<S: SubjectSystem>(
    system: &S,
    state: &S::State,
) -> Result<Result<SubjectExpansion<S>, ExpansionStop>, ReplayRefusal> {
    match system.successors(state) {
        Ok(expansion) => Ok(Ok(expansion)),
        Err(stop) if stop.is_internal_failure() => Err(fault("model-expansion")),
        Err(stop) => Ok(Err(stop)),
    }
}

/// [`expand`], beside what a method bound left of the state unexpanded
/// (ADR-025 MB-3, ADR-027 AE-4), which its terminal class reads.
#[allow(
    clippy::type_complexity,
    reason = "an expansion with its cut, or its stop, or a refusal"
)]
fn expand_bounded<S: SubjectSystem>(
    system: &S,
    state: &S::State,
) -> Result<Result<(SubjectExpansion<S>, Cut), ExpansionStop>, ReplayRefusal> {
    match system.successors_bounded(state) {
        Ok(bounded) => Ok(Ok(bounded)),
        Err(stop) if stop.is_internal_failure() => Err(fault("model-expansion")),
        Err(stop) => Ok(Err(stop)),
    }
}

/// What replaying an authored clause's counterexample reads beside the
/// model: the recompiled clause, the seam to the one clause evaluator, and
/// the evaluation budget.
struct FormulaReplay<'a> {
    clause: &'a CheckedTemporalClause,
    letters: &'a dyn ModelLetters,
    meter: ScalarLimits,
}

/// Prepare atom and activation reads from the replay's own admitted package.
#[implements("FR-128-AC-13", "FR-531-AC-69")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
fn own_clause_letters<'s, 'p>(
    system: &'s ModelSystem<'p>,
    clause: &'s fsl_semantics::check::CheckedTemporalClause,
    claim: &'s OccurrenceKey,
) -> Result<ClauseLetters<'s, 'p>, ReplayRefusal> {
    let letters = match system.source_package() {
        Some(package) => {
            let node = package
                .graph()
                .temporal_clauses()
                .iter()
                .find(|node| node.identity() == *claim.node() && node.claim() == claim.origin())
                .ok_or_else(|| {
                    refused(ModelTraceRefusal::UnknownTemporalClause {
                        clause_node: claim.node().clone(),
                    })
                })?;
            system.clause_letters_with_identity(node, system.identity_limits())
        }
        None if system.input().reference_budget().is_some() => system
            .package_clause_letters_for_use_with_identity(clause, claim, system.identity_limits()),
        None => system.package_clause_letters_with_identity(
            clause,
            claim.node(),
            system.identity_limits(),
        ),
    };
    letters.map_err(|_| fault("the-replayed-checked-clause-has-letters"))
}

#[implements("FR-531-AC-69")]
fn finish_own_letters(
    letters: Option<&ClauseLetters<'_, '_>>,
    original: Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    match letters.and_then(ClauseLetters::take_use_failure) {
        Some(failure) => Err(ReplayRefusal::ConsumingUse {
            failure: Box::new(failure),
            original: original.map(Box::new).map_err(Box::new),
        }),
        None => original,
    }
}

/// The refusal of a model step that is not enabled.
fn model_not_enabled(step: usize, transition: &ModelTransition) -> ModelTraceRefusal {
    ModelTraceRefusal::NotEnabled {
        step,
        transition: Box::new(transition.clone()),
    }
}

/// The refusal of a protocol step that is not enabled.
fn protocol_not_enabled(step: usize, transition: &ProtocolTransition) -> ModelTraceRefusal {
    ModelTraceRefusal::ProtocolNotEnabled {
        step,
        transition: Box::new(transition.clone()),
    }
}

/// ADR-027 PX-2 and ADR-025 MK-2: the refusal of a `send` step whose
/// replayed send record differs from the one it records, and of a step
/// whose recomputed memory component differs from the one it carries.
fn protocol_result(
    step: usize,
    recorded: &ProtocolTransition,
    replayed: &ProtocolTransition,
) -> Option<ModelTraceRefusal> {
    match (recorded.send_record(), replayed.send_record()) {
        (Some(recorded), Some(replayed)) if recorded != replayed => {
            return Some(ModelTraceRefusal::SendRecord {
                step,
                recorded: Box::new(recorded.clone()),
                replayed: Box::new(replayed.clone()),
            })
        }
        _ => {}
    }
    (recorded.memory_component() != replayed.memory_component()).then(|| {
        ModelTraceRefusal::MemoryComponent {
            step,
            recorded: recorded.memory_component().cloned(),
            replayed: replayed.memory_component().cloned(),
        }
    })
}

/// ADR-027 PX-1 and PX-2, before any step is replayed: every `send` step
/// carries a send record and no other step does.
fn send_records_in_place(
    payload: &TemporalCounterexample<ProtocolTransition>,
) -> Result<(), ReplayRefusal> {
    for (step, recorded) in payload.prefix.iter().enumerate() {
        let send = recorded.transition.kind() == StepKind::Send;
        if send != recorded.transition.send_record().is_some() {
            return Err(refused(ModelTraceRefusal::SendRecordShape { step }));
        }
    }
    Ok(())
}

/// Re-execute the payload's prefix and check what it claims.
#[implements("FSpec-FR-331-AC-87")]
fn settle(
    system: &ModelSystem<'_>,
    payload: &TemporalCounterexample,
    formula: Option<FormulaReplay<'_>>,
    stutter_closure: bool,
) -> Result<(ModelTraceSettlement, Vec<StrongFairnessHint>), ReplayRefusal> {
    check_closure_stutters(payload, stutter_closure)?;
    if let Some(formula) = &formula {
        admitted_over(system, formula.clause, payload.over_binding.as_ref())?;
    }
    let Some((positions, steps)) = replay_prefix(system, payload, &MODEL_STEPS)? else {
        return Ok((no_value(), Vec::new()));
    };
    if let Some(closure) = payload.closure_loop() {
        close_closure_loop(system, &positions, closure)?;
    } else if let Some(lasso) = payload.lasso.as_ref() {
        close_loop(system, &positions, lasso.clone())?;
    }
    match (&payload.kind, formula) {
        (CounterexampleKind::Race(_), _) => Err(refused(ModelTraceRefusal::RaceOverModel)),
        (CounterexampleKind::TimeLock, _) => Err(refused(ModelTraceRefusal::TimeLockUntimed)),
        (CounterexampleKind::Deadlock, _) => {
            deadlock(system, payload, &positions, &steps).map(|settlement| (settlement, Vec::new()))
        }
        (CounterexampleKind::UndefinedEvaluation(claimed), formula) => {
            let reads = match formula {
                Some(formula) => match undefined_letter(system, payload, &positions, &formula)? {
                    LetterRead::NoValue => return Ok((no_value(), Vec::new())),
                    LetterRead::Settled(settlement) => return Ok((settlement, Vec::new())),
                    LetterRead::Read(first) => ItemReads::Authored(first),
                },
                None => ItemReads::Deadlock,
            };
            undefined(system, system, payload, &positions, claimed, &reads)
                .map(|settlement| (settlement, Vec::new()))
        }
        (CounterexampleKind::Formula, Some(formula)) => {
            let (settlement, loop_states) =
                check_formula(system, payload, &positions, &formula, |lasso| {
                    let Some(states) = loop_states_of(system, payload, &positions, lasso.clone())?
                    else {
                        return Ok(Err(no_value()));
                    };
                    if let Some(constraint) =
                        unfair_constraint(system, &states, lasso, formula.clause.fairness())?
                    {
                        return Err(ReplayRefusal::UnfairLasso { constraint });
                    }
                    Ok(Ok(states))
                })?;
            let hints = if matches!(settlement, ModelTraceSettlement::Reproduced { .. }) {
                strong_hints(system, &loop_states)
            } else {
                Vec::new()
            };
            Ok((settlement, hints))
        }
        (CounterexampleKind::Formula, None) => Err(fault("formula-counterexample-names-a-clause")),
        (CounterexampleKind::LoopProof(_), _) => {
            Err(fault("loop-proof-replay-requires-repeat-item"))
        }
    }
}

/// Re-execute a model counterexample's prefix from its initial state, one
/// position per state: a step's post-state key selects its successor
/// among the post-states of its transition identity. `None` when an
/// expansion stops (the replay then completes no value).
///
/// # Errors
///
/// [`ModelTraceRefusal::InitialState`], [`ModelTraceRefusal::NotEnabled`] or
/// [`ModelTraceRefusal::PostState`].
pub(super) fn reexecute(
    system: &ModelSystem<'_>,
    payload: &TemporalCounterexample,
) -> Result<Option<Vec<Position>>, ReplayRefusal> {
    Ok(replay_prefix(system, payload, &MODEL_STEPS)?.map(|(positions, _)| positions))
}

/// What a subject's replay refuses of a step: one whose identity is not
/// enabled, and one whose replayed result differs from the recorded one
/// (ADR-027 PX-2's send record; a model step records no result).
struct StepRules<T> {
    same_identity: fn(&T, &T) -> bool,
    not_enabled: fn(usize, &T) -> ModelTraceRefusal,
    result: fn(usize, &T, &T) -> Option<ModelTraceRefusal>,
}

/// The rules of a model step.
const MODEL_STEPS: StepRules<ModelTransition> = StepRules {
    same_identity: crate::certificate::task_product::same_source_transition,
    not_enabled: model_not_enabled,
    result: |_, _, _| None,
};

/// The rules of a protocol step.
const PROTOCOL_STEPS: StepRules<ProtocolTransition> = StepRules {
    same_identity: |left, right| left == right,
    not_enabled: protocol_not_enabled,
    result: protocol_result,
};

/// A replayed prefix: each position, and each step as the subject's
/// system replayed it.
type Replayed<S> = (
    Vec<Position<<S as TransitionSystem>::State>>,
    Vec<<S as TransitionSystem>::TransitionId>,
);

/// Re-execute the payload's prefix from its initial state: each step's
/// identity must be enabled (else `rules.not_enabled` refuses), reach its
/// recorded post-state key, and give the result it records (else
/// `rules.result` refuses). `None` when an expansion stops.
fn replay_prefix<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    rules: &StepRules<S::TransitionId>,
) -> Result<Option<Replayed<S>>, ReplayRefusal> {
    Ok(replay_prefix_stopped(system, payload, rules)?.ok())
}

/// [`replay_prefix`] with a subject-specific explanation for a transition
/// that is not enabled at its observed pre-state.
fn replay_prefix_with_mismatch_explanation<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    rules: &StepRules<S::TransitionId>,
    explain_mismatch: impl FnMut(usize, &S::State, &S::TransitionId) -> Option<ModelTraceRefusal>,
) -> Result<Option<Replayed<S>>, ReplayRefusal> {
    Ok(
        replay_prefix_stopped_with_mismatch_explanation(system, payload, rules, explain_mismatch)?
            .ok(),
    )
}

/// [`replay_prefix`], naming the stop an expansion returned.
#[allow(
    clippy::type_complexity,
    reason = "a replay or the stop of an expansion, or a refusal"
)]
fn replay_prefix_stopped<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    rules: &StepRules<S::TransitionId>,
) -> Result<Result<Replayed<S>, ExpansionStop>, ReplayRefusal> {
    replay_prefix_stopped_with_mismatch_explanation(
        system,
        payload,
        rules,
        |step, _, transition| Some((rules.not_enabled)(step, transition)),
    )
}

#[allow(
    clippy::type_complexity,
    reason = "a replay or the stop of an expansion, or a refusal"
)]
fn replay_prefix_stopped_with_mismatch_explanation<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    rules: &StepRules<S::TransitionId>,
    mut explain_mismatch: impl FnMut(usize, &S::State, &S::TransitionId) -> Option<ModelTraceRefusal>,
) -> Result<Result<Replayed<S>, ExpansionStop>, ReplayRefusal> {
    if let Some(step) = payload.prefix.iter().position(|step| step.delay.is_some()) {
        return Err(refused(ModelTraceRefusal::UntimedDelay {
            step: Some(step),
        }));
    }
    if payload.final_delay.is_some() {
        return Err(refused(ModelTraceRefusal::UntimedDelay { step: None }));
    }
    let initial = system
        .try_initial()
        .map_err(|error| refused(ModelTraceRefusal::Protocol(error.into())))?;
    let count = initial.len();
    let state = initial
        .into_iter()
        .nth(payload.initial_state)
        .ok_or_else(|| {
            refused(ModelTraceRefusal::InitialState {
                index: payload.initial_state,
                count,
            })
        })?;
    let state_key = state_key_of(system, &state)?;
    let mut positions = vec![Position { state, state_key }];
    let mut steps = Vec::with_capacity(payload.prefix.len());
    for (index, step) in payload.prefix.iter().enumerate() {
        let current = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        let expansion = match expand(system, &current.state)? {
            Ok(expansion) => expansion,
            Err(stop) => return Ok(Err(stop)),
        };
        let mut enabled = false;
        let mut reached = None;
        let mut state_keys = Vec::new();
        for (transition, next) in expansion.successors {
            if !(rules.same_identity)(&transition, &step.transition) {
                continue;
            }
            enabled = true;
            let state_key = state_key_of(system, &next)?;
            if state_key == step.post_state {
                reached = Some((
                    Position {
                        state: next,
                        state_key,
                    },
                    transition,
                ));
                break;
            }
            state_keys.push(state_key);
        }
        if !enabled {
            let refusal = explain_mismatch(index, &current.state, &step.transition)
                .unwrap_or_else(|| (rules.not_enabled)(index, &step.transition));
            return Err(refused(refusal));
        }
        let Some((next, replayed)) = reached else {
            // The transition identity is enabled at this pre-state, but none
            // of its replayed successors has the recorded key. This is a
            // stale post-state even when the subject can explain an absent
            // transition identity as a different refusal.
            return Err(refused(ModelTraceRefusal::PostState {
                step: index,
                recorded: step.post_state.clone(),
                reached: state_keys,
            }));
        };
        let replayed = system
            .reported(replayed, &next.state)
            .map_err(|_| fault("a-replayed-step-reports"))?;
        if let Some(refusal) = (rules.result)(index, &step.transition, &replayed) {
            return Err(refused(refusal));
        }
        positions.push(next);
        steps.push(replayed);
    }
    Ok(Ok((positions, steps)))
}

/// FSpec FR-364 "Closure stutter": the closure-stutter loop stands at the
/// prefix's last state, which must not be terminal (a terminal state's
/// stutter is `terminal-stutter`), and its recorded key must be that state's.
/// An expansion that stops is not a terminal state.
pub(super) fn close_closure_loop<S: SubjectSystem>(
    system: &S,
    positions: &[Position<S::State>],
    closure: &ClosureStutter,
) -> Result<(), ReplayRefusal> {
    let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
    let site = closure.site.pointer();
    let terminal = matches!(expand(system, &last.state)?, Ok(e) if e.successors.is_empty());
    if terminal {
        return Err(refused(ModelTraceRefusal::ClosureStutter {
            pointer: format!("{site}/transition"),
            rule: ClosureRule::Terminal,
        }));
    }
    if closure.post_state != last.state_key {
        return Err(refused(ModelTraceRefusal::ClosureStutter {
            pointer: format!("{site}/post_state"),
            rule: ClosureRule::PostState,
        }));
    }
    Ok(())
}

/// FR-128: the lasso's loop must end at its entry state; a
/// `terminal-stutter` loop must stand at a state that enables no transition
/// identity (FR-124, ADR-018 SM-4), and a loop of steps must hold one.
pub(super) fn close_loop<S: SubjectSystem>(
    system: &S,
    positions: &[Position<S::State>],
    lasso: Lasso,
) -> Result<(), ReplayRefusal> {
    let steps = positions.len() - 1;
    let open = || {
        refused(ModelTraceRefusal::LoopOpen {
            entry: lasso.entry,
            steps,
        })
    };
    if lasso.terminal_stutter {
        if lasso.entry != steps {
            return Err(open());
        }
        let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        // An expansion that stops is not a terminal state.
        let terminal = matches!(expand(system, &last.state)?, Ok(e) if e.successors.is_empty());
        return if terminal {
            Ok(())
        } else {
            Err(refused(ModelTraceRefusal::StutterNotTerminal {
                position: steps,
            }))
        };
    }
    let entry = positions.get(lasso.entry).ok_or_else(open)?;
    let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
    if lasso.entry >= steps
        || system
            .loop_state_key(&entry.state)
            .map_err(|_| fault("a-loop-key-encodes"))?
            != system
                .loop_state_key(&last.state)
                .map_err(|_| fault("a-loop-key-encodes"))?
    {
        return Err(open());
    }
    Ok(())
}

/// FR-128 for `kind: Formula`: a lasso is checked against the fairness set,
/// reading enabledness from `ModelSystem` at every loop state, and then both
/// it and a finite prefix are evaluated by FR-125. The formula `false`
/// reproduces; `true`, or no value, settles `inconclusive`. A reproduced
/// lasso also names the strong constraints that would exclude it (FR-133),
/// from the same enabled sets.
#[allow(
    clippy::type_complexity,
    reason = "the loop's states, its stop, or a refusal"
)]
#[implements("FSpec-FR-331-AC-87")]
fn check_formula<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    formula: &FormulaReplay<'_>,
    fair_loop: impl FnOnce(
        Lasso,
    ) -> Result<
        Result<Vec<LoopState<S::TransitionId>>, ModelTraceSettlement>,
        ReplayRefusal,
    >,
) -> Result<(ModelTraceSettlement, Vec<LoopState<S::TransitionId>>), ReplayRefusal> {
    let mut letters = replayed_letters(system, payload, positions, formula.letters)?;
    let mut meter = Meter::new(formula.meter);
    let mut loop_states = Vec::new();
    let trace = match payload.lasso.as_ref() {
        Some(lasso) => {
            match fair_loop(lasso.clone())? {
                Ok(states) => loop_states = states,
                Err(settlement) => return Ok((settlement, Vec::new())),
            }
            letters.trace_of(
                lasso.clone(),
                payload.closure_loop().is_some(),
                positions.len(),
            )
        }
        None => TemporalTrace::Finite {
            len: position_of(positions.len()),
        },
    };
    // The fairness set is checked above against the replayed enabledness; a
    // bad prefix refutes whatever the set says about the continuation.
    //
    // Under a bounded profile a prefix reads as a closed trace, false past
    // its end, only where it ends at a terminal state (SM-4). Anywhere else
    // its continuation is unknown, and only a falsity every continuation
    // shares refutes (ADR-018 CX-1).
    let open = payload.lasso.is_none()
        && formula.clause.profile().is_bounded()
        && !ends_terminal(system, positions)?;
    let outcome = if open {
        evaluate_open_prefix(
            formula.clause,
            position_of(positions.len()),
            &mut letters,
            &mut meter,
        )
    } else {
        evaluate_with_enabledness(formula.clause, trace, &mut letters, &mut meter)
    };
    if open
        && !matches!(
            outcome,
            Ok(TemporalOutcome::Violated { .. }
                | TemporalOutcome::Incomplete(_)
                | TemporalOutcome::FamilyIncomplete(_)
                | TemporalOutcome::FamilyIncompleteShared(_))
        )
    {
        return Err(refused(ModelTraceRefusal::PrefixShort {
            horizon: formula.clause.horizon().unwrap_or(0),
            positions: positions.len(),
        }));
    }
    Ok(match outcome {
        // A clause false from any activation, an `on each` activation after
        // the origin included, is the refutation (FR-128).
        Ok(TemporalOutcome::Violated { at }) => (
            ModelTraceSettlement::Reproduced {
                value: ModelTraceValue::Truth(false),
                // A lasso's recorded position is its origin; a clause first
                // false at a later `on each` activation names that one.
                trace_position: match payload.lasso {
                    Some(_) if at.index() != 0 => Some(at.index()),
                    _ => payload.trace_position(),
                },
            },
            loop_states,
        ),
        Ok(TemporalOutcome::Holds) => (disagrees(Category::Success), Vec::new()),
        Ok(TemporalOutcome::FamilyIncomplete(cause)) => {
            (ModelTraceSettlement::FamilyIncomplete(cause), Vec::new())
        }
        Ok(TemporalOutcome::FamilyIncompleteShared(cause)) => (
            ModelTraceSettlement::FamilyIncompleteShared(cause),
            Vec::new(),
        ),
        Ok(_) => (no_value(), Vec::new()),
        Err(refusal @ fsl_eval::temporal::TemporalRefusal::NativeConstruction(_)) => {
            return Err(ReplayRefusal::ObservedTemporalRefusal(refusal))
        }
        Err(fsl_eval::temporal::TemporalRefusal::Fault(_)) => {
            return Err(fault("temporal-evaluation"))
        }
        Err(_) => (no_value(), Vec::new()),
    })
}

/// FR-330 `TraceInput::Model`: the evaluation of a clause over a model-arm
/// behaviour supplied as a request, not as a counterexample to settle.
#[derive(Debug)]
pub struct ModelTraceRun {
    /// The written binding of the clause's `over` parameter (FSpec FR-364's
    /// `over_binding`), with the admitted member type, when the behaviour
    /// names an instance.
    pub bound_over: Option<filament_exact::ObjectReference>,
    /// The actual final state's canonical key, including an initial terminal state.
    pub terminal_state: fsl_eval::simulation::StateKey,
    /// The original package call failure, before the letter engine boundary.
    pub call_failure: Option<filament_eval::CallFailure>,
    /// The original exact-use projection failure, retained before letters drop.
    pub use_failure: Option<fsl_package::occurrence_source::UseSourceRefusal>,
    /// What the FR-329 (or FR-328, for a finite prefix) evaluator returned.
    pub outcome: Result<TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
    /// The decisive atom of a violation, found on the same evaluator.
    pub decisive: Option<fsl_eval::temporal::DecisiveSearch>,
    /// The state the decisive atom is evaluated over, when the run found one.
    pub observation: Option<DecisiveObservation>,
    /// The number of replayed positions, loop states included.
    pub positions: usize,
    /// The first position whose letters had no value, when the run read one:
    /// the steps reaching it and its site.
    pub undefined: Option<(Vec<crate::ModelStep>, UndefinedSite)>,
    /// The evaluation meter the run charged.
    pub meter: Meter,
}

/// How [`crate::evaluate_model_trace`] ended.
#[derive(Debug)]
pub enum ModelTraceEnd {
    /// The behaviour was re-executed and the clause evaluated.
    Evaluated(Box<ModelTraceRun>),
    /// An expansion stopped before the behaviour was replayed: the run
    /// completes no value (FR-203, FR-126).
    Stopped(ExpansionStop),
}

/// FR-931 "Cross-evaluation" from a snapshot: the native valuation of every
/// (instance, behaviour) closed trace, in instance order then behaviour
/// order, and how the enumeration ended.
#[derive(Debug)]
pub struct BehaviourValuations {
    /// One valuation per trace.
    pub traces: Vec<crate::spine::ObservedValuation>,
    /// Whether every behaviour was read, or the work budget or an expansion
    /// stopped the enumeration first.
    pub end: BehaviourValuationEnd,
}

/// How [`crate::behaviour_valuations`] ended.
#[derive(Debug)]
pub enum BehaviourValuationEnd {
    /// Every behaviour of every instance was read.
    Complete,
    /// The work budget ran out; the traces read so far are kept.
    Meter(filament_exact::Incomplete),
    /// An expansion stopped; the traces read so far are kept.
    Stopped(ExpansionStop),
}

/// FR-941: the evaluator's reading of one required clause over a replayed
/// protocol behaviour.
#[derive(Debug)]
pub struct ProtocolTraceRun {
    /// What the FR-327 evaluator (FR-328 for a finite prefix) returned.
    pub outcome: Result<TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
    /// The position and locus of the first undefined letter the evaluator
    /// read, when it read one.
    pub undefined: Option<(u64, UndefinedLocus)>,
    /// The number of replayed positions.
    pub positions: usize,
}

/// How [`crate::evaluate_protocol_trace`] ended.
#[derive(Debug)]
pub enum ProtocolTraceEnd {
    /// The behaviour was re-executed and the clause evaluated.
    Evaluated(Box<ProtocolTraceRun>),
    /// An expansion stopped before the behaviour was replayed.
    Stopped(ExpansionStop),
}

/// FR-128: refuse, before any step is re-executed, an `over_binding` that is
/// not an instance of the clause's `over` parameter, such as a universe key
/// no initial state admits. A payload with no binding is left to the reading
/// that needs one.
#[implements("FR-128-AC-17")]
pub(super) fn admitted_over(
    system: &ModelSystem<'_>,
    clause: &CheckedTemporalClause,
    binding: Option<&ModelInstance>,
) -> Result<(), ReplayRefusal> {
    let over = &clause.over().1;
    let (Some(binding), ValueType::Reference(_)) = (binding, over) else {
        return Ok(());
    };
    let instances = claim_instances_for_replay(system, over)?;
    if instances.as_slice().contains(binding) {
        return Ok(());
    }
    Err(refused(ModelTraceRefusal::OverBinding))
}

/// The non-empty instance set a recorded replay binding must name.
///
/// An empty claim cannot validate a recorded object binding. Preserve the
/// engine's simulation refusal; report empty instancing as an invalid binding.
pub(crate) fn claim_instances_for_replay(
    system: &ModelSystem<'_>,
    over: &ValueType,
) -> Result<ClaimInstances, ReplayRefusal> {
    system
        .claim_instances(over)
        .map_err(|refusal| match refusal {
            NoClaimInstances::NotSimulated(refusal) => {
                refused(ModelTraceRefusal::NotSimulated(Box::new(refusal)))
            }
            NoClaimInstances::NoInitialState | NoClaimInstances::NoInstance => {
                refused(ModelTraceRefusal::OverBinding)
            }
        })
}

/// FR-128 for `kind: UndefinedEvaluation` of an authored clause: read the
/// clause's letters over the replayed trace as FR-125 reads them (no
/// fairness is checked, ADR-018 UE-3, UE-5) and keep the first undefined
/// reading with the expression it names: the guarded activation's `when`
/// condition, a capture's initializer, or an atom. The evaluator reports
/// the position and cause; the letters record the locus.
#[implements("FSpec-FR-331-AC-87")]
fn undefined_letter<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    formula: &FormulaReplay<'_>,
) -> Result<LetterRead, ReplayRefusal> {
    let mut letters = replayed_letters(system, payload, positions, formula.letters)?;
    let mut meter = Meter::new(formula.meter);
    let trace = match payload.lasso.as_ref() {
        Some(lasso) => letters.trace_of(
            lasso.clone(),
            payload.closure_loop().is_some(),
            positions.len(),
        ),
        None => TemporalTrace::Finite {
            len: position_of(positions.len()),
        },
    };
    let open = payload.lasso.is_none()
        && formula.clause.profile().is_bounded()
        && !ends_terminal(system, positions)?;
    let outcome = if open {
        evaluate_open_prefix(
            formula.clause,
            position_of(positions.len()),
            &mut letters,
            &mut meter,
        )
    } else {
        evaluate_with_enabledness(formula.clause, trace, &mut letters, &mut meter)
    };
    match outcome {
        Ok(TemporalOutcome::Undefined(undefined)) => {
            let Some((position, locus)) = letters.undefined.take() else {
                return Err(fault("an-undefined-letter-names-its-locus"));
            };
            if position != undefined.at.index() {
                return Err(fault("the-first-undefined-letter-is-the-evaluators"));
            }
            let position = usize::try_from(position)
                .map_err(|_| fault("an-undefined-position-is-a-position"))?;
            Ok(LetterRead::Read(Some(UndefinedLetter {
                position,
                locus,
                cause: undefined.cause,
            })))
        }
        Err(refusal @ fsl_eval::temporal::TemporalRefusal::NativeConstruction(_)) => {
            return Err(ReplayRefusal::ObservedTemporalRefusal(refusal))
        }
        Err(fsl_eval::temporal::TemporalRefusal::Fault(_)) => Err(fault("temporal-evaluation")),
        Ok(TemporalOutcome::FamilyIncomplete(cause)) => Ok(LetterRead::Settled(
            ModelTraceSettlement::FamilyIncomplete(cause),
        )),
        Ok(TemporalOutcome::FamilyIncompleteShared(cause)) => Ok(LetterRead::Settled(
            ModelTraceSettlement::FamilyIncompleteShared(cause),
        )),
        Ok(TemporalOutcome::Incomplete(_) | TemporalOutcome::WindowLimitReached(_)) | Err(_) => {
            Ok(LetterRead::NoValue)
        }
        Ok(_) => Ok(LetterRead::Read(None)),
    }
}

/// Whether the last replayed state is terminal: no transition identity is
/// enabled at it (ADR-018 SM-4) and the instance bound left no `activate`
/// step of it unexpanded (ADR-027 AE-4).
fn ends_terminal<S: SubjectSystem>(
    system: &S,
    positions: &[Position<S::State>],
) -> Result<bool, ReplayRefusal> {
    Ok(match positions.last() {
        Some(position) => matches!(
            expand_bounded(system, &position.state)?,
            Ok((expansion, cut)) if expansion.successors.is_empty() && !cut.instances
        ),
        None => false,
    })
}

/// One step of a lasso's loop: where it starts, the transition identities
/// enabled there (FA-2) and the one it takes.
pub(super) struct LoopState<T = ModelTransition> {
    /// The step's position in the loop, from its entry.
    pub(super) position: usize,
    pub(super) enabled: Vec<T>,
    /// The identity the step takes; `None` for a closure stutter, which
    /// takes no transition and satisfies no constraint.
    pub(super) taken: Option<T>,
}

/// A lasso's loop steps with their enabled identities.
pub(super) type LoopStates<T> = Vec<LoopState<T>>;

/// The steps of the lasso's loop with the identities enabled at each state
/// they leave, read from the subject's own successor relation. The
/// terminal stutter step is outside every constraint and enables none
/// (SM-4), so a stutter loop has none. `None` when an expansion stops.
pub(super) fn loop_states_of<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    lasso: Lasso,
) -> Result<Option<LoopStates<S::TransitionId>>, ReplayRefusal> {
    Ok(loop_states_stopped(system, payload, positions, lasso)?.ok())
}

/// [`loop_states_of`], naming the stop an expansion returned.
#[allow(
    clippy::type_complexity,
    reason = "the loop states or the stop of an expansion, or a refusal"
)]
pub(super) fn loop_states_stopped<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    lasso: Lasso,
) -> Result<Result<LoopStates<S::TransitionId>, ExpansionStop>, ReplayRefusal> {
    let mut states = Vec::new();
    if lasso.terminal_stutter {
        return Ok(Ok(states));
    }
    if payload.closure_loop().is_some() {
        // The loop's one step stands at the prefix's last state and takes
        // nothing; its enabledness is the model's own there (FSpec FR-362).
        let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        let expansion = match expand(system, &last.state)? {
            Ok(expansion) => expansion,
            Err(stop) => return Ok(Err(stop)),
        };
        states.push(LoopState {
            position: 0,
            enabled: expansion
                .successors
                .into_iter()
                .map(|(transition, _)| transition)
                .collect(),
            taken: None,
        });
        return Ok(Ok(states));
    }
    for (index, (position, step)) in positions
        .iter()
        .zip(&payload.prefix)
        .enumerate()
        .skip(lasso.entry)
    {
        let expansion = match expand(system, &position.state)? {
            Ok(expansion) => expansion,
            Err(stop) => return Ok(Err(stop)),
        };
        states.push(LoopState {
            position: index - lasso.entry,
            enabled: expansion
                .successors
                .into_iter()
                .map(|(transition, _)| transition)
                .collect(),
            taken: Some(step.transition.clone()),
        });
    }
    Ok(Ok(states))
}

/// ADR-018 FA-3: the first constraint of the clause's fairness set that the
/// lasso's loop is unfair under. A `each` constraint is one constraint per
/// transition identity of its operation that the loop takes or enables; a
/// `whole` constraint is one over all of them.
#[implements("FR-131-AC-1", "FR-131-AC-2")]
pub(super) fn unfair_constraint(
    system: &ModelSystem<'_>,
    states: &[LoopState],
    lasso: Lasso,
    fairness: &[FairnessConstraint],
) -> Result<Option<FairnessConstraint>, ReplayRefusal> {
    let mut numbered: BTreeMap<ModelTransition, Identity> = BTreeMap::new();
    let mut number = |transition: &ModelTransition| {
        let next = u64::try_from(numbered.len()).unwrap_or(u64::MAX);
        *numbered
            .entry(transition.clone())
            .or_insert_with(|| Identity::new(next))
    };
    let mut steps = Vec::new();
    if lasso.terminal_stutter {
        steps.push(LoopStep {
            enabled: Default::default(),
            label: EdgeLabel::Stutter,
        });
    }
    for state in states {
        let enabled: Vec<Identity> = state.enabled.iter().map(&mut number).collect();
        let label = match &state.taken {
            Some(taken) => EdgeLabel::Transition(number(taken)),
            None => EdgeLabel::Stutter,
        };
        steps.push(LoopStep {
            enabled: enabled.into_iter().collect(),
            label,
        });
    }
    // The constraints, each remembering the authored constraint it came from.
    let mut constraints = Vec::new();
    let mut authored = Vec::new();
    for constraint in fairness {
        let operation = constraint.operation();
        let text = system
            .operation_text(operation.declaring_type(), operation.name())
            .ok_or_else(|| fault("a-recompiled-fairness-names-a-declared-operation"))?;
        let covered: Vec<Identity> = numbered
            .iter()
            .filter(|(transition, _)| transition.operation() == text)
            .map(|(_, identity)| *identity)
            .collect();
        match constraint.granularity() {
            FairnessGranularity::Whole => {
                constraints.push(enablement_constraint(constraint.kind(), covered));
                authored.push(constraint);
            }
            FairnessGranularity::Each => {
                for identity in covered {
                    constraints.push(enablement_constraint(constraint.kind(), [identity]));
                    authored.push(constraint);
                }
            }
        }
    }
    match check_loop(&steps, &constraints) {
        Ok(LassoFairness::Fair) => Ok(None),
        Ok(LassoFairness::Unfair { constraint }) => authored
            .get(constraint)
            .map(|constraint| Some((*constraint).clone()))
            .ok_or_else(|| fault("an-unfair-constraint-is-one-of-the-set")),
        Err(_) => Err(fault("a-lasso-loop-has-a-step")),
    }
}

/// FR-217: the first member of a protocol fairness set that the lasso's
/// loop is unfair under, over FR-212's classes (ADR-027 PA-1, PA-2).
#[implements("FR-217-AC-4", "FR-217-AC-7")]
fn unfair_member<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    states: &[LoopState<ProtocolTransition>],
    lasso: Lasso,
    fairness: &[ProtocolFairness],
) -> Result<Option<ProtocolFairness>, ReplayRefusal> {
    let mut numbered: BTreeMap<Vec<u8>, (Identity, ProtocolTransition)> = BTreeMap::new();
    for state in states {
        for transition in state.enabled.iter().chain(state.taken.as_ref()) {
            let key = system
                .transition_key(transition)
                .map_err(|_| fault("every-loop-transition-encodes"))?;
            let next = Identity::new(u64::try_from(numbered.len()).unwrap_or(u64::MAX));
            numbered.entry(key).or_insert((next, transition.clone()));
        }
    }
    let identity = |transition: &ProtocolTransition| {
        let key = system
            .transition_key(transition)
            .map_err(|_| fault("every-loop-transition-encodes"))?;
        numbered
            .get(&key)
            .map(|(identity, _)| *identity)
            .ok_or_else(|| fault("every-loop-transition-is-numbered"))
    };
    let mut steps = Vec::new();
    if lasso.terminal_stutter {
        steps.push(LoopStep::new([], EdgeLabel::Stutter));
    }
    for state in states {
        let enabled = state
            .enabled
            .iter()
            .map(identity)
            .collect::<Result<Vec<_>, _>>()?;
        let label = match &state.taken {
            Some(taken) => EdgeLabel::Transition(identity(taken)?),
            None => EdgeLabel::Stutter,
        };
        steps.push(LoopStep::new(enabled, label));
    }
    let transitions: Vec<ProtocolTransition> = numbered
        .values()
        .map(|(_, transition)| transition.clone())
        .collect();
    let (members, constraints): (Vec<usize>, Vec<Constraint>) =
        protocol_constraints(fairness, &transitions, identity)?
            .into_iter()
            .unzip();
    match check_loop(&steps, &constraints) {
        Ok(LassoFairness::Fair) => Ok(None),
        Ok(LassoFairness::Unfair { constraint }) => members
            .get(constraint)
            .and_then(|member| fairness.get(*member))
            .map(|member| Some(member.clone()))
            .ok_or_else(|| fault("an-unfair-constraint-is-one-of-the-set")),
        Err(_) => Err(fault("a-lasso-loop-has-a-step")),
    }
}

/// FR-133 (ADR-019 SV-6): for each operation of the model in canonical
/// order, the strong constraint that would exclude the lasso. An operation
/// enabled at some loop state and taken by no loop step is named `Whole`;
/// otherwise the first transition identity of it, in canonical transition
/// order, that is enabled at a loop state and taken by no loop step is named
/// `Each`. A terminal stutter loop, where nothing is enabled, gets none.
fn strong_hints(system: &ModelSystem<'_>, states: &[LoopState]) -> Vec<StrongFairnessHint> {
    let states: Vec<HintState<'_>> = states
        .iter()
        .map(|state| HintState {
            position: state.position,
            enabled: &state.enabled,
            taken: state.taken.as_ref(),
        })
        .collect();
    hints_of(system, &states)
}

/// One loop position as FR-133 reads it: the identities enabled there (or,
/// over time, during the delay that leaves it) and the one taken, `None`
/// for an idle tail's stutter.
pub(super) struct HintState<'s> {
    pub(super) position: usize,
    pub(super) enabled: &'s [ModelTransition],
    pub(super) taken: Option<&'s ModelTransition>,
}

/// [`strong_hints`] over `states`.
pub(super) fn hints_of(
    system: &ModelSystem<'_>,
    states: &[HintState<'_>],
) -> Vec<StrongFairnessHint> {
    let mut hints = Vec::new();
    for (declaring, name, text) in system.operations() {
        let of_operation = |transition: &ModelTransition| transition.operation() == text;
        let taken =
            |identity: &ModelTransition| states.iter().any(|state| state.taken == Some(identity));
        let first_enabled = |wanted: &dyn Fn(&ModelTransition) -> bool| {
            states
                .iter()
                .find(|state| state.enabled.iter().any(wanted))
                .map(|state| position_of(state.position))
        };
        let operation =
            filament_semantic_value::fairness::FairnessOperation::new(declaring, name.to_owned());
        let named = |granularity| {
            FairnessConstraint::new(FairnessKind::Strong, operation.clone(), granularity)
        };
        let whole = first_enabled(&of_operation).filter(|_| {
            !states
                .iter()
                .any(|state| state.taken.is_some_and(of_operation))
        });
        let (suggested, identity, position) = if let Some(position) = whole {
            (named(FairnessGranularity::Whole), None, position)
        } else {
            let never_taken = states
                .iter()
                .flat_map(|state| state.enabled)
                .filter(|transition| of_operation(transition) && !taken(transition))
                .min();
            let Some(identity) = never_taken else {
                continue;
            };
            let Some(position) = first_enabled(&|transition| transition == identity) else {
                continue;
            };
            (
                named(FairnessGranularity::Each),
                Some(identity.clone()),
                position,
            )
        };
        hints.push(StrongFairnessHint {
            suggested,
            identity,
            first_enabled_position: position,
        });
    }
    hints
}

pub(super) fn state_key_of<S: SubjectSystem>(
    system: &S,
    state: &S::State,
) -> Result<fsl_eval::simulation::StateKey, ReplayRefusal> {
    SubjectSystem::canonical_state_key(system, state).map_err(|_| fault("replayed-state-encodes"))
}

/// ADR-018 DL-5 and ADR-027 PX-2: the last replayed state enables no
/// transition identity and no declaration intends it, and its blocked
/// threads recompute equal to the payload's (none for a model subject).
fn deadlock<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    replayed: &[S::TransitionId],
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
    let (expansion, cut) = match expand_bounded(system, &last.state)? {
        Ok(bounded) => bounded,
        Err(_) => return Ok(no_value()),
    };
    let class = match SubjectSystem::terminal_class(system, &last.state, &expansion, cut) {
        Ok(class) => class,
        Err(stop) if stop.is_internal_failure() => return Err(fault("terminal-predicate")),
        Err(_) => return Ok(no_value()),
    };
    if class == TerminalClass::Deadlocked {
        let steps: Vec<&S::TransitionId> = replayed.iter().collect();
        let blocked = match system.blocked(&last.state, &steps) {
            Ok(blocked) => blocked,
            Err(stop) if stop.is_internal_failure() => return Err(fault("blocked-threads")),
            Err(_) => return Ok(no_value()),
        };
        if blocked != payload.blocked {
            return Ok(disagrees(Category::Violation));
        }
    }
    Ok(match class {
        TerminalClass::Deadlocked => ModelTraceSettlement::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: payload.trace_position(),
        },
        TerminalClass::Undefined { model, cause } => ModelTraceSettlement::Reproduced {
            value: ModelTraceValue::Undefined(UndefinedEvaluation {
                site: UndefinedSite {
                    position: position_of(positions.len() - 1),
                    state_key: last.state_key.clone(),
                    locus: UndefinedLocus::Terminal(model),
                    transition: None,
                    time: None,
                },
                cause,
            }),
            trace_position: payload.trace_position(),
        },
        TerminalClass::NotTerminal | TerminalClass::Intended => disagrees(Category::Success),
        TerminalClass::Undecided { .. } => no_value(),
    })
}

fn position_of(index: usize) -> u64 {
    u64::try_from(index).unwrap_or(u64::MAX)
}

/// What an item reads at a replayed position beside the state's constraint
/// and the contract conjunctions of its expansion (FR-128 "the order the
/// engine reads them").
enum ItemReads {
    /// The deadlock-freedom item: the `terminal when` predicate at a
    /// terminal state.
    Deadlock,
    /// An authored clause: its letter, read first at each position, and the
    /// first undefined reading of it, when it has one.
    Authored(Option<UndefinedLetter>),
}

/// The first undefined reading of an authored clause's letters over the
/// replayed positions (FR-337 "Capture observation": the `when` condition,
/// the captures, then the atoms in clause-node order).
struct UndefinedLetter {
    position: usize,
    locus: UndefinedLocus,
    cause: UndefinedCause,
}

/// The result of reading an authored clause's letters over the replayed
/// positions.
enum LetterRead {
    /// The letters were read: the first undefined reading, if any.
    Read(Option<UndefinedLetter>),
    /// The read completed no value (the meter ran out or the evaluator
    /// refused).
    NoValue,
    /// A native semantic stop, forwarded without reducing it to no-value.
    Settled(ModelTraceSettlement),
}

/// ADR-018 UE-5 and UE-6: the first replayed position at which an
/// expression of the item is undefined must be the payload's `where`, at its
/// locus, with its cause. At one position an authored clause's letter is
/// read first, then the state constraint, then the contract conjunctions of
/// the expansion; the
/// deadlock-freedom item reads the contract conjunctions, then the
/// `terminal when` predicate at a terminal state.
fn undefined<S: SubjectSystem>(
    system: &S,
    constraints: &dyn Constraints<S::State>,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    claimed: &UndefinedEvaluation,
    reads: &ItemReads,
) -> Result<ModelTraceSettlement, ReplayRefusal> {
    // ADR-021 SC-2, EI-7: a counterexample of an undefined state constraint
    // names it, and replay re-evaluates it at each position, where the
    // engine reads it: when the state is reached, before it is expanded.
    let constraint = match &claimed.site.locus {
        UndefinedLocus::Constraint(name) => Some(name.as_str()),
        UndefinedLocus::Atom(_)
        | UndefinedLocus::Activation
        | UndefinedLocus::Capture(_)
        | UndefinedLocus::Contract(_)
        | UndefinedLocus::Terminal(_)
        | UndefinedLocus::Invariant(_)
        | UndefinedLocus::Protocol(_)
        | UndefinedLocus::Mapping { .. }
        | UndefinedLocus::ClaimPredicate(_)
        | UndefinedLocus::FractionValue => None,
    };
    if constraint.is_some_and(|name| !constraints.has_constraint(name)) {
        return Ok(disagrees(Category::Success));
    }
    Ok(
        match first_undefined(system, constraints, positions, reads, constraint)? {
            FirstUndefined::Found(found) if found == *claimed => ModelTraceSettlement::Reproduced {
                value: ModelTraceValue::Undefined(found),
                trace_position: payload.trace_position(),
            },
            FirstUndefined::Found(_) => disagrees(Category::Violation),
            FirstUndefined::Settled(settlement) => settlement,
            FirstUndefined::None => disagrees(Category::Success),
        },
    )
}

/// What the search for a replayed behaviour's first undefined evaluation
/// found.
enum FirstUndefined {
    /// The evaluation, at its position, locus and cause.
    Found(UndefinedEvaluation),
    /// A stop or an incomplete family ended the search with this settlement.
    Settled(ModelTraceSettlement),
    /// No position evaluates undefined.
    None,
}

/// The first undefined evaluation of the replayed `positions`, in the order
/// the engine reads them: an authored clause's letter, then `constraint`
/// where the item names one, then the expansion's contract and protocol
/// findings, and for a deadlock-freedom item the terminal predicate.
fn first_undefined<S: SubjectSystem>(
    system: &S,
    constraints: &dyn Constraints<S::State>,
    positions: &[Position<S::State>],
    reads: &ItemReads,
    constraint: Option<&str>,
) -> Result<FirstUndefined, ReplayRefusal> {
    for (index, position) in positions.iter().enumerate() {
        let site = |locus, transition| UndefinedSite {
            position: position_of(index),
            state_key: position.state_key.clone(),
            locus,
            transition,
            time: None,
        };
        // An authored clause's letter is read first at a position, and the
        // state constraint only where the letter is defined (the engine's
        // order, FR-128).
        if let ItemReads::Authored(Some(letter)) = reads {
            if letter.position == index {
                return Ok(FirstUndefined::Found(UndefinedEvaluation {
                    site: site(letter.locus.clone(), None),
                    cause: letter.cause.clone(),
                }));
            }
        }
        if let Some(name) = constraint {
            match constraints.constraint_value(&position.state, name) {
                Ok(ConstraintValue::Undefined { cause, .. }) => {
                    return Ok(FirstUndefined::Found(UndefinedEvaluation {
                        site: site(UndefinedLocus::Constraint(name.to_owned()), None),
                        cause,
                    }));
                }
                Ok(ConstraintValue::Holds | ConstraintValue::Boundary) => {}
                Ok(ConstraintValue::FamilyIncomplete(cause)) => {
                    return Ok(FirstUndefined::Settled(
                        ModelTraceSettlement::FamilyIncomplete(cause),
                    ));
                }
                Err(stop) if stop.is_internal_failure() => return Err(fault("state-constraint")),
                Err(_) => return Ok(FirstUndefined::Settled(no_value())),
            }
        }
        let (expansion, cut) = match expand_bounded(system, &position.state)? {
            Ok(bounded) => bounded,
            Err(_) => return Ok(FirstUndefined::Settled(no_value())),
        };
        let found = if let Some((locus, guard_of, cause)) =
            undefined::first_undefined(&expansion.findings)
        {
            Some(UndefinedEvaluation {
                site: site(locus, guard_of),
                cause,
            })
        } else if matches!(reads, ItemReads::Deadlock) {
            match SubjectSystem::terminal_class(system, &position.state, &expansion, cut) {
                Ok(TerminalClass::Undefined { model, cause }) => Some(UndefinedEvaluation {
                    site: site(UndefinedLocus::Terminal(model), None),
                    cause,
                }),
                Ok(_) => None,
                Err(stop) if stop.is_internal_failure() => return Err(fault("terminal-predicate")),
                Err(_) => return Ok(FirstUndefined::Settled(no_value())),
            }
        } else {
            None
        };
        if let Some(found) = found {
            return Ok(FirstUndefined::Found(found));
        }
    }
    Ok(FirstUndefined::None)
}

/// FR-158's state constraints of a replayed subject (ADR-021 SC-2).
trait Constraints<State> {
    fn has_constraint(&self, name: &str) -> bool;

    fn constraint_value(&self, state: &State, name: &str)
        -> Result<ConstraintValue, ExpansionStop>;
}

impl Constraints<ModelSimState> for ModelSystem<'_> {
    fn has_constraint(&self, name: &str) -> bool {
        ModelSystem::has_constraint(self, name)
    }

    fn constraint_value(
        &self,
        state: &ModelSimState,
        name: &str,
    ) -> Result<ConstraintValue, ExpansionStop> {
        ModelSystem::constraint_value(self, state, name)
    }
}

/// A protocol subject's run takes no state constraint.
struct NoConstraints;

impl<State> Constraints<State> for NoConstraints {
    fn has_constraint(&self, _name: &str) -> bool {
        false
    }

    fn constraint_value(
        &self,
        _state: &State,
        _name: &str,
    ) -> Result<ConstraintValue, ExpansionStop> {
        Ok(ConstraintValue::Holds)
    }
}

#[cfg(test)]
mod automaton_refusal_tests {
    use super::ModelTraceRefusal;
    use fsl_eval::automaton::AutomatonError;
    use fsl_foundation::diagnostic::Code;

    #[test]
    fn typed_automaton_failures_keep_their_refusal_classification() {
        let limit = ModelTraceRefusal::Automaton(AutomatonError::KeyEncodingLimit { limit: 7 });
        assert_eq!(limit.code(), Code::ResourceExhausted);
        assert_eq!(limit.cause(), "insufficient-next-charge");

        let invariant = ModelTraceRefusal::Automaton(AutomatonError::Invariant {
            invariant: "property-automaton-key-canonical-encoding",
        });
        assert_eq!(invariant.code(), Code::RuntimeInvariant);
        assert_eq!(invariant.cause(), "established-invariant-broken");
    }
}

#[cfg(test)]
mod closure_alphabet_tests {
    use super::*;
    use filament_exact::Integer;
    use fsl_eval::simulation::StateKey;
    use ix_trace_rs::trace;

    fn payload(sites: &[StepSite]) -> TemporalCounterexample {
        TemporalCounterexample {
            initial_state: 0,
            prefix: Vec::new(),
            over_binding: None,
            fairness: Vec::new(),
            kind: CounterexampleKind::Formula,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: sites
                .iter()
                .map(|site| ClosureStutter {
                    site: *site,
                    post_state: StateKey::from_canonical_bytes(Vec::new()),
                    delay: Some(
                        Rational::new(Integer::from(0_i64), Integer::from(1_i64))
                            .expect("a nonzero denominator"),
                    ),
                })
                .collect(),
        }
    }

    /// FR-128-AC-11: a subject with no closure alphabet (timed, task-derived,
    /// hybrid, protocol, invariant, derived or refinement) refuses a listed
    /// closure step at that step's `/transition/type`, whatever its
    /// placement or its `delay`, and names the first step in wire order.
    #[trace("TC-523", "FR-128-AC-11")]
    #[test]
    fn a_subject_without_the_closure_alphabet_refuses_the_step_at_its_type() {
        for (sites, pointer) in [
            (vec![StepSite::Prefix(2)], "/prefix/2/transition/type"),
            (vec![StepSite::Loop(0)], "/loop/0/transition/type"),
            (
                vec![StepSite::Prefix(0), StepSite::Loop(0)],
                "/prefix/0/transition/type",
            ),
        ] {
            let Err(ReplayRefusal::ModelTrace(refusal)) = refuse_closure_alphabet(&payload(&sites))
            else {
                panic!("{sites:?}: a closure step has no place in this alphabet");
            };
            assert_eq!(
                *refusal,
                ModelTraceRefusal::ClosureStutter {
                    pointer: pointer.to_owned(),
                    rule: ClosureRule::Alphabet,
                }
            );
            assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
            assert_eq!(refusal.cause(), "invalid-value");
        }
        assert!(refuse_closure_alphabet(&payload(&[])).is_ok());
    }
}
