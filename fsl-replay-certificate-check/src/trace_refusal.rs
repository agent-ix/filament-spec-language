// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed model trace refusals shared by replay and its failure catalog.
use filament_checked::model::terminal::TerminalMismatch;
use filament_exact::{NodeKey, Rational};
use filament_semantic_value::catalog::CatalogCoded;
use filament_semantic_value::fairness::FairnessConstraint;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::protocol::{
    CarriedComponent, ProtocolFairness, ProtocolRefusal, ProtocolTransition, SendRecord,
};
use fsl_eval::simulation::NotSimulated;
use fsl_foundation::diagnostic::{Code, EncodingRefusal};
use ix_trace_rs::implements;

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

/// Why `replay_model_trace` settled no result (FR-128).
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum ModelTraceRefusal {
    /// The original item's selected clock configuration does not bind its checked declaration.
    #[error("stale_dependency/content-mismatch: selected clock does not bind {0}")]
    ClockSelection(Box<fsl_package_read::source_read::ClauseRootUnresolved>),
    /// FSL FR-243: an `always possible` or `unique path` claim replayed under
    /// digital-clock timing, whose integer-clock graph does not visit every
    /// timed state either form quantifies over.
    #[error("invalid_runtime_input/invalid-value: digital-clock replay does not preserve this claim ({0:?})")]
    NotDigitisable(crate::NotDigitisable),
    /// The counterexample names an authored clause, and the recompiled
    /// package holds no temporal clause node (FR-337).
    #[error("stale_dependency/content-mismatch: the recompiled package holds no temporal clause node {clause_node}", clause_node = fsl_foundation::identity_text::node_for_message(&.clause_node))]
    UnknownTemporalClause {
        /// The envelope's clause node.
        clause_node: NodeKey,
    },
    /// The counterexample names an authored clause whose package form reads
    /// a fact the package route does not read yet (FR-940): the replay over
    /// the package bytes refuses it typed, naming the fact and its node.
    #[error("unsupported_construct/not-yet-implemented: the package form of temporal clause {clause_node} does not read its {fact} at {node:?} yet", clause_node = fsl_foundation::identity_text::node_for_message(&.clause_node))]
    PendingClauseForm {
        /// The envelope's clause node.
        clause_node: NodeKey,
        /// The fact not read yet.
        fact: &'static str,
        /// The node that carries it.
        node: filament_contract_model::CheckedNodeId,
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
    #[error("invalid_runtime_input/invalid-value: the delay {delay:?} before {step:?} is not admissible ({bar})")]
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
    #[error("stale_dependency/content-mismatch: the envelope names clause {clause_node} at {occurrence_key_text}; the payload's item is {expected_node} at {expected_key_text}", occurrence_key_text = fsl_foundation::identity_text::occurrence_for_message(.occurrence_key), expected_key_text = fsl_foundation::identity_text::occurrence_for_message(.expected_key), clause_node = fsl_foundation::identity_text::node_for_message(&.clause_node), expected_node = fsl_foundation::identity_text::node_for_message(&.expected_node))]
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
    /// A finish records a different summary from the original instance's pre-state.
    #[error("stale_dependency/content-mismatch: recovery summary differs on finish step {step}")]
    RecoverySummary {
        /// The step's zero-based index in the prefix.
        step: usize,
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
    /// Original native keying refusal, retaining identity limits and allocation details.
    #[error("native replay keying refused: {0}")]
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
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
    /// A canonical encoding the replayed product needs reached
    /// `identity.input_bytes`, failed to allocate, or has no canonical
    /// encoding: a refusal of the request's byte ceiling or input, not a
    /// replay fault. The original refusal is kept whole.
    #[error("{}", identity_text(.0))]
    Identity(fsl_foundation::diagnostic::EncodingRefusal),
    /// FR-237-AC-15: the trace re-established over the native subject, written
    /// as the native subject writes it, differs from the supplied document;
    /// `pointer` is the first member that differs.
    #[error("invalid_runtime_input/invalid-value: the counterexample document differs from the native subject's at {pointer}")]
    NativeWire {
        /// The JSON pointer of the first differing member.
        pointer: String,
    },
}

/// The text of a replay identity refusal: its catalog code and cause, then the
/// original refusal.
fn identity_text(error: &EncodingRefusal) -> String {
    match error {
        EncodingRefusal::Limit(limit) => format!("stage_limit_exceeded/input-bytes-exceeded: {limit}"),
        EncodingRefusal::Allocation { requested } => format!(
            "resource_exhausted/allocation-failed: {requested} bytes requested for a canonical encoding"
        ),
        EncodingRefusal::NoEncoding(reason) => {
            format!("invalid_runtime_input/invalid-value: no canonical encoding: {reason}")
        }
    }
}

impl ModelTraceRefusal {
    /// The refusal's catalog code.
    #[implements("FR-255-AC-1")]
    pub fn code(&self) -> Code {
        match self {
            Self::ClockSelection(_) => Code::StaleDependency,
            Self::UnknownTemporalClause { .. }
            | Self::ItemIdentity { .. }
            | Self::TerminalDeclaration(_)
            | Self::PostState { .. }
            | Self::SendRecord { .. }
            | Self::RecoverySummary { .. }
            | Self::MemoryComponent { .. } => Code::StaleDependency,
            Self::FairnessSet { .. } | Self::ProtocolFairnessSet { .. } => Code::StaleDependency,
            Self::HyperProjected | Self::PendingClauseForm { .. } => Code::UnsupportedConstruct,
            Self::Protocol(refusal) => refusal.code(),
            Self::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(_)) => {
                Code::StageLimitExceeded
            }
            Self::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. }) => {
                Code::ResourceExhausted
            }
            Self::Encoding(fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_)) => {
                Code::RuntimeInvariant
            }
            Self::NotSimulated(refusal) => not_simulated_code(refusal),
            Self::Automaton(fsl_eval::automaton::AutomatonError::KeyEncodingLimit { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::Allocation { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::WorkspaceLimit { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::Capacity { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::StateLimit { .. }) => {
                Code::ResourceExhausted
            }
            Self::Automaton(fsl_eval::automaton::AutomatonError::Cancelled(_)) => Code::Cancelled,
            Self::Identity(EncodingRefusal::Limit(_)) => Code::StageLimitExceeded,
            Self::Identity(EncodingRefusal::Allocation { .. }) => Code::ResourceExhausted,
            Self::Identity(EncodingRefusal::NoEncoding(_)) => Code::InvalidRuntimeInput,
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
    #[implements("FR-255-AC-1")]
    pub fn cause(&self) -> &'static str {
        match self {
            Self::ClockSelection(_) => "content-mismatch",
            Self::UnknownTemporalClause { .. }
            | Self::ItemIdentity { .. }
            | Self::TerminalDeclaration(_)
            | Self::FairnessSet { .. }
            | Self::ProtocolFairnessSet { .. }
            | Self::PostState { .. }
            | Self::SendRecord { .. }
            | Self::RecoverySummary { .. }
            | Self::MemoryComponent { .. } => "content-mismatch",
            Self::HyperProjected | Self::PendingClauseForm { .. } => "not-yet-implemented",
            Self::Protocol(refusal) => refusal.cause(),
            Self::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(limit)) => {
                limit.catalog_code().cause()
            }
            Self::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. }) => {
                "allocation-failed"
            }
            Self::Encoding(fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_)) => {
                "established-invariant-broken"
            }
            Self::NotSimulated(refusal) => match refusal.catalog_code() {
                Some(code) => code.cause(),
                None => "invalid-value",
            },
            Self::Automaton(fsl_eval::automaton::AutomatonError::KeyEncodingLimit { .. })
            | Self::Automaton(fsl_eval::automaton::AutomatonError::StateLimit { .. }) => {
                "insufficient-next-charge"
            }
            Self::Identity(EncodingRefusal::Limit(_)) => "input-bytes-exceeded",
            Self::Identity(EncodingRefusal::Allocation { .. }) => "allocation-failed",
            Self::Identity(EncodingRefusal::NoEncoding(_)) => "invalid-value",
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

#[cfg(test)]
mod identity_tests {
    use super::ModelTraceRefusal;
    use crate::execute::refusal::ReplayAllocation as _;
    use crate::execute::refusal::ReplayRefusal;
    use fsl_foundation::diagnostic::{EncodingRefusal, LimitExceeded};
    use fsl_foundation::{Code, Setting};
    use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue};
    use ix_trace_rs::trace;

    fn replay(error: EncodingRefusal) -> ReplayRefusal {
        ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::Identity(error)))
    }

    /// FR-255-AC-1: a replay byte-ceiling refusal keeps its limit, so it
    /// reports `stage_limit_exceeded` / `input-bytes-exceeded` with the setting,
    /// the bound and the count reached, and settles `inconclusive`.
    #[test]
    #[trace("FR-255-AC-1", "FR-259-AC-7")]
    fn a_replay_identity_limit_keeps_its_detail_and_non_limits_stay_distinct() {
        let limit = LimitExceeded::new(Setting::IdentityInputBytes, 7, 9);
        let refusal = replay(EncodingRefusal::Limit(limit.clone()));
        assert_eq!(refusal.code(), Code::StageLimitExceeded);
        assert_eq!(refusal.cause(), Some("input-bytes-exceeded"));
        assert!(
            refusal
                .to_string()
                .starts_with("stage_limit_exceeded/input-bytes-exceeded:"),
            "{refusal}"
        );
        assert_eq!(refusal.native_allocation_requested(), None);
        let InconclusiveCause::ReplayRefusedAtLimit {
            code,
            limit: carried,
        } = InconclusiveCause::from(&refusal)
        else {
            panic!("the limit reaches the reporting boundary");
        };
        assert_eq!(code, Code::StageLimitExceeded);
        assert_eq!(*carried, limit);
        assert_eq!(carried.setting(), Setting::IdentityInputBytes);
        assert_eq!((carried.configured_bound(), carried.actual()), (7, 9));
        assert!(matches!(
            TerminalValue::from(&refusal),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefusedAtLimit { .. })
        ));
        // Adverse cases: physical allocation and malformed values cannot be
        // mislabeled as a reached setting.
        let refusal = replay(EncodingRefusal::Allocation { requested: 64 });
        assert_eq!(refusal.code(), Code::ResourceExhausted);
        assert_eq!(refusal.cause(), Some("allocation-failed"));
        assert!(refusal.to_string().contains("64 bytes"), "{refusal}");
        assert_eq!(refusal.native_allocation_requested(), Some(64));
        let refusal = replay(EncodingRefusal::NoEncoding("a non-finite float".to_owned()));
        assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
        assert_eq!(refusal.cause(), Some("invalid-value"));
        assert!(
            refusal
                .to_string()
                .starts_with("invalid_runtime_input/invalid-value:"),
            "{refusal}"
        );
        assert_eq!(refusal.native_allocation_requested(), None);
        assert!(matches!(
            InconclusiveCause::from(&refusal),
            InconclusiveCause::ReplayRefused(Code::InvalidRuntimeInput)
        ));
    }
}
