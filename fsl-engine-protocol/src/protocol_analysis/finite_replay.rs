// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-636 "Supplied trace refusals": the `finite-replay` engine of a
//! protocol claim. It replays a finite protocol trace the caller supplies,
//! written in FSpec FR-433's spelling, by the re-execution that replays the
//! engine's own counterexamples (FR-217): each step's transition identity
//! must be enabled at the replayed state and reach the post-state key the
//! step records. It builds no transition system of its own; the one
//! `fsl-eval` protocol system steps the trace.

use filament_checked::model::protocol::CheckedProtocol;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::{Identifier, ScalarLimits};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_engine_kernel::engine_kernel::document_selection::DocumentSelection;
use fsl_eval::model_subject::{
    ModelInstance, ModelLetters, ModelSubject, ProtocolSubject, RoleBinding,
};
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem};
use fsl_eval::simulation::protocol::{
    live_instance_bound, over_reference, Capacities, MemoryModel, ProtocolFairness,
    ProtocolRefusal, ProtocolSystem, ProtocolTransition, ResolvedMemory, SubjectMemory,
};
use fsl_eval::simulation::{StateKey, TransitionSystem};
use fsl_eval::temporal::{TemporalOutcome, TemporalRefusal};
use fsl_foundation::QualifiedName;
use fsl_package::{AnalysisView, CheckedPackage};
use fsl_replay_base::certificate::subject::vocabulary::{ModelTraceSubject, SubjectBinding};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::{
    undefined_finding, CounterexampleKind, ModelStep, TemporalCounterexample, UndefinedEvaluation,
    UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::model_check::item::ModelCheckItem;
use fsl_replay_base::model_check::outcome::ModelCheckOutcome;
use fsl_replay_base::model_check::replay::vocabulary::ProtocolTraceSubject;
use fsl_replay_base::outcome::counterexample::ProtocolWire;
use fsl_replay_base::shared_wire::{
    join_pointer, protocol_send_record_wire, protocol_transition_wire, StateLocus, WireDefectKind,
};
use fsl_replay_base::target::{ReplayTargetMembers, RequestTargetWire};
use ix_trace_rs::implements;
use serde_json::Value;

mod shape;

/// The engine-owned subset of caller limits consumed while replaying a
/// supplied protocol trace. Callers select these fields before invoking the
/// engine.
#[derive(Clone)]
pub struct FiniteReplayLimits {
    pub subject: fsl_eval::simulation::model::SubjectRunLimits,
    pub replay: fsl_replay_base::bounds::ReplayLimits,
    pub derived_target: Option<QualifiedName>,
}

/// The FSpec FR-433 trace document a `finite-replay` item names: a format
/// word, its declared `{authority, identity}` (the request selects the
/// document by it), the index of the initial state it starts from, and its
/// steps, spelled as a protocol counterexample's `prefix`.
#[derive(Clone, Debug)]
pub struct SuppliedTrace {
    /// The index of the initial state the trace starts from.
    initial_state: usize,
    /// The trace's steps, in order.
    steps: Vec<SuppliedStep>,
}

/// One step of a supplied trace: its transition identity, the key of its
/// post-state, the send record on a send and the pre-state summary on a finish.
#[derive(Clone, Debug)]
struct SuppliedStep {
    transition: Value,
    post_state: StateLocus,
    send_record: Option<Value>,
    recovery_summary: Option<String>,
}

/// The members of a trace document, in the order they are read.
const DOCUMENT_MEMBERS: [&str; 4] = ["format", "identity", "initial_state", "prefix"];

/// The members of a trace step, in the order they are read.
const STEP_MEMBERS: [&str; 4] = [
    "transition",
    "post_state",
    "send_record",
    "recovery_summary",
];

/// What a wire-shape defect of a supplied trace is (FR-941 "Read").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DefectKind {
    /// An object contains two equal member names after JSON unescaping.
    DuplicateMember,
    /// A required member is absent.
    MissingMember,
    /// A member the spelling does not have is present.
    UnknownMember,
    /// A member holds a value of another JSON kind.
    WrongValueKind,
    /// A member holds a value of the right kind that is not admitted: a
    /// format word other than the trace format, or a document that is not
    /// JSON.
    InvalidValue,
}

impl From<WireDefectKind> for DefectKind {
    #[implements("FR-941-AC-10", "FR-941-AC-9", "FR-941-AC-6")]
    fn from(kind: WireDefectKind) -> Self {
        match kind {
            WireDefectKind::Missing => Self::MissingMember,
            WireDefectKind::UnknownMember => Self::UnknownMember,
            WireDefectKind::WrongKind => Self::WrongValueKind,
            WireDefectKind::Invalid | WireDefectKind::UnknownVariant => Self::InvalidValue,
        }
    }
}

/// Why a supplied trace document is declined before any step replays
/// (FR-941 "Read", FSpec FR-433 "Wire"): the first defect, its kind, the
/// JSON pointer of the member it is at and, inside a step, that step's
/// position.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TraceDefect {
    kind: DefectKind,
    path: String,
    position: Option<usize>,
}

impl TraceDefect {
    #[implements("FR-941-AC-11")]
    fn parse(error: filament_canonical::ReadError) -> Self {
        use filament_canonical::ReadError;
        let (kind, path) = match error {
            ReadError::DuplicateName { pointer, .. } => (DefectKind::DuplicateMember, pointer),
            ReadError::NumberOutOfRange { pointer, .. } => (DefectKind::InvalidValue, pointer),
            _ => return Self::unreadable(),
        };
        let position = path
            .strip_prefix("/prefix/")
            .and_then(|suffix| suffix.split('/').next())
            .and_then(|index| index.parse().ok());
        Self {
            kind,
            path,
            position,
        }
    }

    /// A defect of `kind` at the document member `member`.
    fn at(kind: DefectKind, member: &str) -> Self {
        Self {
            kind,
            path: format!("/{member}"),
            position: None,
        }
    }

    /// A defect of `kind` at the member `member` of the step at `position`.
    fn in_step(kind: DefectKind, position: usize, member: &str) -> Self {
        Self {
            kind,
            path: format!("/prefix/{position}/{member}"),
            position: Some(position),
        }
    }

    /// A document that is not JSON, or not provisioned: no member names it.
    pub fn unreadable() -> Self {
        Self {
            kind: DefectKind::InvalidValue,
            path: String::new(),
            position: None,
        }
    }

    /// The `invalid_runtime_input` cause word of the decline.
    #[implements("FR-941-AC-11")]
    pub fn cause(&self) -> &'static str {
        match self.kind {
            DefectKind::DuplicateMember => "duplicate-member",
            DefectKind::MissingMember => "missing-member",
            DefectKind::UnknownMember => "unknown-member",
            DefectKind::WrongValueKind => "wrong-value-kind",
            DefectKind::InvalidValue => "invalid-value",
        }
    }

    /// The position of the step the defect is in, if it is in one.
    pub fn position(&self) -> Option<usize> {
        self.position
    }

    /// The JSON pointer of the defect inside the trace document; empty for
    /// the whole document.
    pub fn path(&self) -> &str {
        &self.path
    }
}

/// The first member of `object` not in `known`, in key order.
fn unknown<'o>(object: &'o serde_json::Map<String, Value>, known: &[&str]) -> Option<&'o str> {
    object
        .keys()
        .map(String::as_str)
        .find(|member| !known.contains(member))
}

#[implements("FR-941-AC-13")]
fn escape(member: &str) -> String {
    join_pointer(&[], Some(member))
}

impl SuppliedTrace {
    /// Format used by the command provisioner and the finite replay reader.
    pub const FORMAT: &'static str = "filament.protocol-trace/v1";

    /// Read the declared or provisioned document identity. Defect pointers
    /// are relative to the trace document, including the identity member.
    ///
    /// # Errors
    /// A missing, empty, extra or mistyped label in the closed pair.
    #[implements("FR-941-AC-12")]
    pub fn read_identity(value: &Value) -> Result<DocumentSelection, TraceDefect> {
        use DefectKind::{InvalidValue, MissingMember, UnknownMember, WrongValueKind};
        let object = value
            .as_object()
            .ok_or_else(|| TraceDefect::at(WrongValueKind, "identity"))?;
        let label = |name: &str| {
            let defect = |kind| TraceDefect::at(kind, &format!("identity/{name}"));
            match object.get(name) {
                None => Err(defect(MissingMember)),
                Some(Value::String(label)) if label.is_empty() => Err(defect(InvalidValue)),
                Some(Value::String(label)) => Ok(label.clone()),
                Some(_) => Err(defect(WrongValueKind)),
            }
        };
        let selection = DocumentSelection {
            authority: label("authority")?,
            identity: label("identity")?,
        };
        if let Some(member) = unknown(object, &["authority", "identity"]) {
            return Err(TraceDefect::at(
                UnknownMember,
                &format!("identity/{}", escape(member)),
            ));
        }
        Ok(selection)
    }

    /// The trace `bytes` hold. The whole document is read before any step
    /// replays, so the answer never depends on how far a replay got: a
    /// missing, extra or mistyped member, and a `send` step without a
    /// `send_record` or another step with one, are each a wire-shape defect,
    /// and the first one is reported (FR-941 "Read", FSpec FR-433-AC-8).
    #[ix_trace_rs::string_edge]
    #[implements("FR-941-AC-10", "FR-941-AC-11", "FR-941-AC-12", "FR-941-AC-13")]
    pub fn read(bytes: &[u8]) -> Result<Self, TraceDefect> {
        use DefectKind::{InvalidValue, MissingMember, UnknownMember, WrongValueKind};
        // Check the original bytes before serde_json collapses duplicate names.
        // Keep no second tree alive while materializing the replay values.
        let size = u64::try_from(bytes.len()).map_err(|_| TraceDefect::unreadable())?;
        filament_canonical::read(bytes, size).map_err(TraceDefect::parse)?;
        let document: Value =
            serde_json::from_slice(bytes).map_err(|_| TraceDefect::unreadable())?;
        let Value::Object(document) = document else {
            return Err(TraceDefect {
                kind: WrongValueKind,
                path: String::new(),
                position: None,
            });
        };
        match document.get("format") {
            None => return Err(TraceDefect::at(MissingMember, "format")),
            Some(Value::String(format)) if format == Self::FORMAT => {}
            Some(Value::String(_)) => return Err(TraceDefect::at(InvalidValue, "format")),
            Some(_) => return Err(TraceDefect::at(WrongValueKind, "format")),
        }
        Self::read_identity(
            document
                .get("identity")
                .ok_or_else(|| TraceDefect::at(MissingMember, "identity"))?,
        )?;
        let initial_state = match document.get("initial_state") {
            None => 0,
            Some(value) => value
                .as_u64()
                .and_then(|index| usize::try_from(index).ok())
                .ok_or_else(|| TraceDefect::at(WrongValueKind, "initial_state"))?,
        };
        let prefix = match document.get("prefix") {
            None => return Err(TraceDefect::at(MissingMember, "prefix")),
            Some(Value::Array(prefix)) => prefix,
            Some(_) => return Err(TraceDefect::at(WrongValueKind, "prefix")),
        };
        if let Some(member) = unknown(&document, &DOCUMENT_MEMBERS) {
            return Err(TraceDefect::at(UnknownMember, &escape(member)));
        }
        let steps = prefix
            .iter()
            .enumerate()
            .map(|(position, step)| SuppliedStep::read(position, step))
            .collect::<Result<_, _>>()?;
        Ok(Self {
            initial_state,
            steps,
        })
    }
}

impl SuppliedStep {
    /// The step at `position` that `step` spells.
    #[implements("FR-941-AC-9")]
    #[implements("FR-941-AC-10", "FR-941-AC-13")]
    fn read(position: usize, step: &Value) -> Result<Self, TraceDefect> {
        use DefectKind::{MissingMember, UnknownMember, WrongValueKind};
        let defect = |kind, member| TraceDefect::in_step(kind, position, member);
        let Value::Object(step) = step else {
            return Err(TraceDefect {
                kind: WrongValueKind,
                path: format!("/prefix/{position}"),
                position: Some(position),
            });
        };
        let transition = match step.get("transition") {
            None => return Err(defect(MissingMember, "transition")),
            Some(transition @ Value::Object(_)) => transition.clone(),
            Some(_) => return Err(defect(WrongValueKind, "transition")),
        };
        shape::transition(position, &transition)?;
        let post_state = match step.get("post_state") {
            None => return Err(defect(MissingMember, "post_state")),
            Some(post_state) => StateLocus::read(post_state).map_err(|found| {
                let kind = DefectKind::from(found.kind);
                TraceDefect::in_step(kind, position, &format!("post_state{}", found.pointer))
            })?,
        };
        let send = transition.get("step").and_then(Value::as_str) == Some("send");
        let send_record = match (send, step.get("send_record")) {
            (true, None) => return Err(defect(MissingMember, "send_record")),
            (false, Some(_)) => return Err(defect(UnknownMember, "send_record")),
            (true, Some(record @ Value::Object(_))) => {
                let interval = transition.get("count").is_some();
                if !interval
                    && record.get("outcome").is_none()
                    && (record.get("entries").is_some() || record.get("pending").is_some())
                {
                    return Err(defect(MissingMember, "transition/count"));
                }
                if interval && record.get("outcome").is_some() && record.get("entries").is_none() {
                    return Err(defect(UnknownMember, "transition/count"));
                }
                shape::send_record(position, record, interval)?;
                Some(record.clone())
            }
            (true, Some(_)) => return Err(defect(WrongValueKind, "send_record")),
            (false, None) => None,
        };
        let recovery_summary = fsl_replay_base::outcome::counterexample::finish_summary(
            &transition,
            step.get("recovery_summary"),
        )
        .map_err(|kind| defect(DefectKind::from(kind), "recovery_summary"))?
        .map(str::to_owned);
        if let Some(member) = unknown(step, &STEP_MEMBERS) {
            return Err(defect(UnknownMember, &escape(member)));
        }
        Ok(Self {
            transition,
            post_state,
            send_record,
            recovery_summary,
        })
    }
}

/// How a supplied trace settled over the protocol.
#[derive(Debug)]
pub(crate) enum ReplayVerdict {
    /// Every step replayed and no expression was undefined at a replayed
    /// state; the count of steps, for a claim with no required clause.
    Replayed(usize),
    /// The step at this position is not enabled at the replayed state, or
    /// reaches another post-state than it records.
    StaleStep(usize),
    /// The trace names an initial state the subject does not have.
    NoInitialState,
    /// A protocol expression was undefined at a replayed state (FR-941
    /// "Undefined steps").
    Undefined(Box<UndefinedStep>),
    /// Every step replayed and the claim's required clauses were read over
    /// the replayed behaviour (FR-941 "Formula claims").
    Claimed(Box<Claimed>),
}

/// The first protocol expression that evaluated undefined at a replayed
/// state, and the counterexample that names it.
#[derive(Debug)]
pub(crate) struct UndefinedStep {
    /// The supplied trace's steps up to that state, with the undefined
    /// evaluation at its position.
    counterexample: TemporalCounterexample<ProtocolTransition>,
    /// The object the protocol's `over` input was bound to.
    over: ModelInstance,
}

/// The reading of the claim's required clauses over a replayed behaviour.
#[derive(Debug)]
pub(crate) struct Claimed {
    /// The index, among the required clauses, of the clause that decides:
    /// the first violated or undefined, else the first not `holds`; `None`
    /// when every clause holds.
    deciding: Option<usize>,
    /// The deciding clause's reading, or `holds`.
    evaluation: Result<TemporalOutcome, TemporalRefusal>,
    /// The number of steps replayed.
    steps: usize,
    /// The counterexample of a violated or undefined reading: the supplied
    /// trace through the position the evaluator names.
    counterexample: Option<TemporalCounterexample<ProtocolTransition>>,
    /// The object the protocol's `over` input was bound to.
    over: ModelInstance,
}

/// Why a replay reached no verdict.
#[derive(Debug)]
pub enum ReplayFault<S> {
    /// The protocol system could not be built.
    Protocol,
    /// The model admission refused the subject.
    Admission(Box<fsl_semantics::model::observation::AdmissionFailure>),
    /// An expansion stopped before the step could be decided.
    Stopped(fsl_eval::simulation::ExpansionStop),
    /// An invariant of the system broke.
    Broken,
    /// The protocol has a symbolic capacity, and a supplied trace's subject
    /// binds no capacity: requires-bound (FSpec FR-785).
    UnboundCapacity(Vec<fsl_eval::simulation::protocol::UnboundCapacity>),
    /// An admitting population of the protocol's `over` input has no
    /// universe: requires-bound, before any instance is listed (FR-125-AC-13).
    RequiresBound,
    /// Two initial records of one universe key differ in type: the subject's
    /// admission refusal (FR-125-AC-13, AC-23; FR-315 row 7).
    ConflictingIdentity(Box<fsl_eval::simulation::ConflictingIdentity>),
    /// Preserve the admitted package projection's original typed refusal.
    PackageClause(Box<fsl_eval::simulation::model::PendingClauseForm>),
    /// Preserve the expression reader's original consuming-use refusal.
    PackageUse(Box<fsl_package::occurrence_source::UseSourceRefusal>),
    /// Settlement rejected the engine's typed counterexample.
    Settlement(Box<S>),
}

impl<S> ReplayFault<S> {
    fn letters(error: fsl_eval::simulation::model::LettersRefusal) -> Self {
        match error {
            fsl_eval::simulation::model::LettersRefusal::NativeJoinBudgetUnavailable => {
                Self::PackageClause(Box::new(
                    fsl_eval::simulation::model::PendingClauseForm::BudgetUnavailable,
                ))
            }
            _ => Self::Broken,
        }
    }
    /// The fault of an `over` instancing that was not simulated: the refusals
    /// FR-125-AC-13 names keep their own codes, as `instance_stop` maps them
    /// for every other route; a stopped classification is a broken invariant.
    #[implements("FR-125-AC-13", "FSpec-FR-785-AC-2")]
    fn instancing(error: fsl_eval::simulation::NotSimulated) -> Self {
        use fsl_eval::simulation::NotSimulated;
        match error {
            NotSimulated::RequiresBound(bound) if !bound.capacities.is_empty() => {
                Self::UnboundCapacity(bound.capacities)
            }
            NotSimulated::RequiresBound(_) => Self::RequiresBound,
            NotSimulated::UnboundCapacity(capacities) => Self::UnboundCapacity(capacities),
            NotSimulated::ConflictingIdentity(conflict) => Self::ConflictingIdentity(conflict),
            _ => Self::Broken,
        }
    }
}

/// What a claim's required clauses add to a replay (FR-941 "Formula claims").
struct Formula<'c, 'a> {
    /// The required clauses, in canonical resolved structural-key order.
    required: &'c [RequiredClause<'a>],
    /// The object the protocol's `over` input is bound to, which each
    /// required clause's `over` parameter is bound to.
    instance: &'c ModelInstance,
    /// The evaluation budget.
    accounting: ScalarLimits,
}

/// One required clause from the selected intake, evaluated by the shared
/// temporal engine with that intake's admitted expression letters.
enum RequiredClause<'a> {
    Source(&'a CheckedTemporalClauseNode),
    Package {
        clause: Box<filament_checked::model::temporal::CheckedTemporalClause>,
        occurrence: OccurrenceKey,
    },
}

impl RequiredClause<'_> {
    fn clause(&self) -> &filament_checked::model::temporal::CheckedTemporalClause {
        match self {
            Self::Source(node) => node.clause(),
            Self::Package { clause, .. } => clause,
        }
    }
}

/// The counterexample over the first `steps` steps of a replay, of `kind`.
fn behaviour(
    initial_state: usize,
    steps: &[ModelStep<ProtocolTransition>],
    over_binding: Option<ModelInstance>,
    fairness: Vec<ProtocolFairness>,
    kind: CounterexampleKind,
) -> TemporalCounterexample<ProtocolTransition> {
    TemporalCounterexample {
        initial_state,
        prefix: steps.to_vec(),
        over_binding,
        fairness,
        kind,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    }
}

/// One required clause's reading over the replayed behaviour.
struct Reading {
    evaluation: Result<TemporalOutcome, TemporalRefusal>,
    /// The position and locus of the first undefined letter.
    undefined: Option<(u64, UndefinedLocus)>,
}

/// FR-941 "Formula claims": `clause` read over the finite behaviour
/// `payload` replays, by the one temporal evaluator.
#[implements("FR-941-AC-4")]
fn read_clause<A: FiniteReplayMaterializer, M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    node: &RequiredClause<'_>,
    payload: &TemporalCounterexample<ProtocolTransition>,
    accounting: ScalarLimits,
) -> Result<Reading, ReplayFault<A::SettlementError>> {
    let letters = match node {
        RequiredClause::Source(node) => system.model().clause_letters(node),
        RequiredClause::Package { clause, occurrence } => {
            system.model().package_clause_letters_for_use_with_identity(
                clause,
                occurrence,
                system.model().identity_limits(),
            )
        }
    }
    .map_err(ReplayFault::letters)?;
    let evaluator_clause = node.clause();
    let evaluated = A::evaluate(system, payload, evaluator_clause, &letters, accounting);
    if let Some(failure) = letters.take_use_failure() {
        return Err(ReplayFault::PackageUse(Box::new(failure)));
    }
    match A::finish_evaluation(evaluated).map_err(|_| ReplayFault::Broken)? {
        Ok((evaluation, undefined)) => Ok(Reading {
            evaluation,
            undefined,
        }),
        Err(stop) => Err(ReplayFault::Stopped(stop)),
    }
}

/// The fairness set the clause carries over the protocol system, which a
/// replayed counterexample of the clause must record (FR-212).
#[implements("FR-941-AC-4")]
fn fairness_of<M: MemoryModel, S>(
    system: &ProtocolSystem<'_, M>,
    node: &RequiredClause<'_>,
) -> Result<Vec<ProtocolFairness>, ReplayFault<S>> {
    let evaluator_clause = node.clause();
    let protocol_fairness = evaluator_clause.protocol_fairness();
    system
        .fairness_set_with_targets(evaluator_clause.fairness(), protocol_fairness)
        .map_err(|_| ReplayFault::Broken)
}

/// Whether the reading refutes its clause: violated, or undefined.
fn refutes(reading: &Reading) -> bool {
    matches!(
        reading.evaluation,
        Ok(TemporalOutcome::Violated { .. } | TemporalOutcome::Undefined(_))
    )
}

/// FR-941 "Formula claims": each required clause in canonical order over the
/// replayed behaviour; the first violated or undefined clause decides, else
/// the first that is not `holds`, else the claim holds.
#[implements("FR-941-AC-4")]
fn read_claim<A: FiniteReplayMaterializer, M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    trace: &SuppliedTrace,
    steps: &[ModelStep<ProtocolTransition>],
    keys: &[StateKey],
    formula: &Formula<'_, '_>,
) -> Result<Claimed, ReplayFault<A::SettlementError>> {
    let over = formula.instance.clone();
    let mut decided: Option<(usize, Reading, Vec<ProtocolFairness>)> = None;
    for (index, node) in formula.required.iter().enumerate() {
        let fairness = fairness_of::<M, A::SettlementError>(system, node)?;
        let payload = behaviour(
            trace.initial_state,
            steps,
            Some(over.clone()),
            fairness.clone(),
            CounterexampleKind::Formula,
        );
        let reading = read_clause::<A, M>(system, node, &payload, formula.accounting)?;
        let holds = matches!(reading.evaluation, Ok(TemporalOutcome::Holds));
        let replace = match &decided {
            None => !holds,
            Some((_, held, _)) => refutes(&reading) && !refutes(held),
        };
        if replace {
            decided = Some((index, reading, fairness));
        }
    }
    let Some((index, reading, fairness)) = decided else {
        return Ok(Claimed {
            deciding: None,
            evaluation: Ok(TemporalOutcome::Holds),
            steps: steps.len(),
            counterexample: None,
            over,
        });
    };
    let node = formula.required.get(index).ok_or(ReplayFault::Broken)?;
    let counterexample = match &reading.evaluation {
        Ok(TemporalOutcome::Violated { at }) => {
            // The counterexample is the supplied trace through the first false
            // activation, as long as that prefix still violates the clause
            // there; otherwise it is the whole trace.
            let through = usize::try_from(at.index())
                .ok()
                .and_then(|at| steps.get(..at))
                .ok_or(ReplayFault::Broken)?;
            let shortened = behaviour(
                trace.initial_state,
                through,
                Some(over.clone()),
                fairness.clone(),
                CounterexampleKind::Formula,
            );
            let shortest = read_clause::<A, M>(system, node, &shortened, formula.accounting)?;
            Some(
                if matches!(
                    &shortest.evaluation,
                    Ok(TemporalOutcome::Violated { at: held }) if held == at
                ) {
                    shortened
                } else {
                    behaviour(
                        trace.initial_state,
                        steps,
                        Some(over.clone()),
                        fairness,
                        CounterexampleKind::Formula,
                    )
                },
            )
        }
        Ok(TemporalOutcome::Undefined(undefined)) => {
            let position = undefined.at.index();
            let (named, locus) = reading.undefined.clone().ok_or(ReplayFault::Broken)?;
            if named != position {
                return Err(ReplayFault::Broken);
            }
            let at = usize::try_from(position).map_err(|_| ReplayFault::Broken)?;
            let through = steps.get(..at).ok_or(ReplayFault::Broken)?;
            let state_key = keys.get(at).ok_or(ReplayFault::Broken)?.clone();
            Some(behaviour(
                trace.initial_state,
                through,
                Some(over.clone()),
                fairness,
                CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                    site: UndefinedSite {
                        position,
                        state_key,
                        locus,
                        transition: None,
                        time: None,
                    },
                    cause: undefined.cause.clone(),
                }),
            ))
        }
        _ => None,
    };
    Ok(Claimed {
        deciding: Some(index),
        evaluation: reading.evaluation,
        steps: steps.len(),
        counterexample,
        over,
    })
}

/// Re-execute `trace` through `system` from the initial state it names, then
/// read the claim's required clauses over the replayed behaviour.
///
/// At each replayed state, position 0 through the last, the protocol
/// expressions the system evaluates when it expands the state are read first
/// (FR-941 "Undefined steps"): the first undefined one refutes the item
/// there, before a later stale step is reached.
#[implements("FR-286-AC-41")]
#[implements("FR-941-AC-4", "FR-941-AC-5")]
#[implements("FR-941-AC-9")]
fn replay_steps<A: FiniteReplayMaterializer, M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    trace: &SuppliedTrace,
    formula: &Formula<'_, '_>,
) -> Result<ReplayVerdict, ReplayFault<A::SettlementError>> {
    use fsl_eval::simulation::SubjectSystem;
    let initial = system.try_initial().map_err(|_| ReplayFault::Protocol)?;
    let Some(mut state) = initial.into_iter().nth(trace.initial_state) else {
        return Ok(ReplayVerdict::NoInitialState);
    };
    let key_of = |state: &_| {
        system
            .canonical_state_key(state)
            .map_err(|_| ReplayFault::Broken)
    };
    let mut keys = vec![key_of(&state)?];
    let mut steps: Vec<ModelStep<ProtocolTransition>> = Vec::with_capacity(trace.steps.len());
    for position in 0..=trace.steps.len() {
        let expansion = system.successors(&state).map_err(ReplayFault::Stopped)?;
        if let Some((locus, guard_of, cause)) = undefined_finding(&expansion.findings) {
            let state_key = keys.get(position).ok_or(ReplayFault::Broken)?.clone();
            return Ok(ReplayVerdict::Undefined(Box::new(UndefinedStep {
                counterexample: behaviour(
                    trace.initial_state,
                    &steps,
                    None,
                    Vec::new(),
                    CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                        site: UndefinedSite {
                            position: u64::try_from(position).map_err(|_| ReplayFault::Broken)?,
                            state_key,
                            locus,
                            transition: guard_of,
                            time: None,
                        },
                        cause,
                    }),
                ),
                over: formula.instance.clone(),
            })));
        }
        let Some(step) = trace.steps.get(position) else {
            break;
        };
        let mut reached = None;
        for (transition, post) in expansion.successors {
            if protocol_transition_wire(&transition).as_ref() != Some(&step.transition)
                || transition.send_record().and_then(protocol_send_record_wire) != step.send_record
                || transition.finished_recovery_summary() != step.recovery_summary.as_deref()
            {
                continue;
            }
            let key = key_of(&post)?;
            if StateLocus::from(&key) == step.post_state {
                reached = Some((transition, post, key));
                break;
            }
        }
        match reached {
            Some((transition, post, key)) => {
                steps.push(ModelStep {
                    transition,
                    post_state: key.clone(),
                    delay: None,
                });
                keys.push(key);
                state = post;
            }
            None => return Ok(ReplayVerdict::StaleStep(position)),
        }
    }
    if formula.required.is_empty() {
        return Ok(ReplayVerdict::Replayed(steps.len()));
    }
    read_claim::<A, M>(system, trace, &steps, &keys, formula)
        .map(|claimed| ReplayVerdict::Claimed(Box::new(claimed)))
}

/// The bindings the claim's protocol subject is over: the model simulation
/// request of the analyze subject, and the protocol the claim names.
pub struct ReplaySubject<'a, 'b> {
    pub package: &'a CheckedPackage,
    pub input: &'b fsl_eval::simulation::model::ModelCheckInput<'a>,
    pub binding: &'b SubjectBinding<'a>,
    pub limits: &'b FiniteReplayLimits,
    pub protocol: &'a CheckedProtocol,
}

impl<'a> ReplaySubject<'a, '_> {
    pub fn simulation(&self) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: self.input.clone(),
            packages: self.binding.packages,
            snapshots: self.binding.snapshots,
            initial: self.binding.initial.clone(),
            universes: self.binding.universes.clone(),
            limits: self.limits.subject,
        }
    }

    /// The package identity each static role is played by: the model its
    /// `on` names, else the subject's one selected model.
    #[implements("FR-205-AC-1")]
    pub fn roles(&self) -> Vec<RoleBinding> {
        let selected: std::collections::BTreeSet<String> = self
            .binding
            .universes
            .iter()
            .map(|universe| universe.population.package.clone())
            .collect();
        let sole = (selected.len() == 1)
            .then(|| selected.iter().next().cloned())
            .flatten();
        self.protocol
            .roles()
            .iter()
            .filter(|role| !role.replicated() && role.context().is_some())
            .filter_map(|role| {
                let named = role
                    .model_selection()
                    .as_ref()
                    .and_then(|name| self.package.checked().model_package_identity(name))
                    .filter(|package| selected.contains(*package))
                    .map(str::to_owned);
                let contextual = role
                    .context()
                    .as_ref()
                    .map(|context| context.original().package())
                    .filter(|package| selected.contains(*package))
                    .map(str::to_owned);
                Some(RoleBinding {
                    role: role.name().to_owned(),
                    model: named.or(contextual).or_else(|| sole.clone())?,
                })
            })
            .collect()
    }

    /// The subject with `over` bound to `instance`.
    #[implements("FSpec-FR-785-AC-2")]
    pub fn subject<S>(&self, over: ModelInstance) -> Result<ProtocolSubject<'a>, ReplayFault<S>> {
        // FSpec FR-785: an analyze request's subject carries no capacity
        // binding, so a symbolic capacity is an unbounded root of every
        // subject built here.
        let capacities = Capacities::admit(self.protocol, &[]).map_err(|_| ReplayFault::Broken)?;
        if !capacities.unbound().is_empty() {
            return Err(ReplayFault::UnboundCapacity(capacities.unbound().to_vec()));
        }
        let memory =
            ResolvedMemory::resolve(self.protocol, &[]).map_err(|_| ReplayFault::Broken)?;
        Ok(ProtocolSubject {
            model: ModelSubject {
                simulation: self.simulation(),
                proof_bounds: Vec::new(),
            },
            protocol: self.protocol.name().to_owned(),
            over,
            roles: self.roles(),
            // No capacity binding: a symbolic capacity returned above.
            capacities: Vec::new(),
            memory,
        })
    }

    /// The instances the protocol's `over` input can be bound to.
    #[implements("FR-125-AC-13")]
    pub fn instances<S>(&self) -> Result<Vec<ModelInstance>, ReplayFault<S>> {
        let input = self
            .protocol
            .slots()
            .scopes()
            .binders()
            .first()
            .filter(|binder| binder.node().is_none())
            .ok_or(ReplayFault::Broken)?;
        let model = ModelSystem::new(self.simulation())
            .map_err(|failure| ReplayFault::Admission(Box::new(failure)))?;
        // FR-125 "Instancing": an empty claim lists no instance, which the
        // replay reports as no initial state.
        model
            .claim_bindings(input.value_type())
            .map(fsl_eval::simulation::model::ClaimBindings::into_instances)
            .map_err(ReplayFault::instancing)
    }

    /// FR-941: the required temporal clauses in the admitted set's structural-key order.
    #[implements("FR-941-AC-7", "FR-850-AC-17")]
    pub fn required<S>(&self) -> Result<Vec<&'a CheckedTemporalClauseNode>, ReplayFault<S>> {
        let mut required = self
            .protocol
            .requirements()
            .iter()
            .map(|requirement| {
                self.package
                    .checked()
                    .temporal_clauses()
                    .get(requirement.temporal())
                    .ok_or(ReplayFault::Broken)
            })
            .collect::<Result<Vec<_>, _>>()?;
        required
            .sort_by_cached_key(|node| fsl_package_base::wire_id::structural_id(&node.identity()));
        Ok(required)
    }

    /// Replay `trace` with `over` bound to `instance`.
    #[implements("FR-941-AC-4", "FR-941-AC-5")]
    fn replay_over<A: FiniteReplayMaterializer>(
        &self,
        instance: ModelInstance,
        trace: &SuppliedTrace,
    ) -> Result<ReplayVerdict, ReplayFault<A::SettlementError>> {
        let subject = self.subject::<A::SettlementError>(instance.clone())?;
        let model = ModelSystem::new(self.simulation())
            .map_err(|failure| ReplayFault::Admission(Box::new(failure)))?;
        let built = |_refusal: ProtocolRefusal| ReplayFault::Protocol;
        let live = live_instance_bound(None);
        let required = self
            .required::<A::SettlementError>()?
            .into_iter()
            .map(RequiredClause::Source)
            .collect::<Vec<_>>();
        let formula = Formula {
            required: &required,
            instance: &instance,
            accounting: self.limits.subject.meter,
        };
        match SubjectMemory::of(&subject.memory, None, None) {
            SubjectMemory::Sc => replay_steps::<A, _>(
                &ProtocolSystem::new(model, &subject, fsl_eval::simulation::protocol::Sc)
                    .map_err(built)?
                    .with_max_live_instances(live),
                trace,
                &formula,
            ),
            SubjectMemory::Tso(memory) => replay_steps::<A, _>(
                &ProtocolSystem::new(model, &subject, memory)
                    .map_err(built)?
                    .with_max_live_instances(live),
                trace,
                &formula,
            ),
            SubjectMemory::Ra(memory) => replay_steps::<A, _>(
                &ProtocolSystem::new(model, &subject, memory)
                    .map_err(built)?
                    .with_max_live_instances(live),
                trace,
                &formula,
            ),
        }
    }

    /// Replay `trace` over each instance the protocol's `over` input can be
    /// bound to. The trace replays when any binding replays it; otherwise
    /// the verdict is the stale step that came furthest.
    #[implements("FR-941-AC-4", "FR-941-AC-5")]
    pub(crate) fn replay<A: FiniteReplayMaterializer>(
        &self,
        trace: &SuppliedTrace,
    ) -> Result<ReplayVerdict, ReplayFault<A::SettlementError>> {
        let mut furthest: Option<usize> = None;
        let mut no_initial = false;
        for instance in self.instances::<A::SettlementError>()? {
            match self.replay_over::<A>(instance, trace)? {
                ReplayVerdict::StaleStep(position) => {
                    furthest = Some(furthest.map_or(position, |held| held.max(position)));
                }
                ReplayVerdict::NoInitialState => no_initial = true,
                decided @ (ReplayVerdict::Replayed(_)
                | ReplayVerdict::Undefined(_)
                | ReplayVerdict::Claimed(_)) => return Ok(decided),
            }
        }
        Ok(match furthest {
            Some(position) => ReplayVerdict::StaleStep(position),
            None => {
                let _ = no_initial;
                ReplayVerdict::NoInitialState
            }
        })
    }
}

/// A refuted `finite-replay` claim settled as an EN-1 record over the
/// protocol subject: the record carries the counterexample and its replay.
#[derive(Debug)]
pub struct RefutedClaim<R> {
    pub record: Box<R>,
    pub subject: Option<ProtocolWire>,
}

/// FR-941's reading of a formula claim, beside the terminal record its kind
/// settles.
#[derive(Debug)]
pub struct ClaimReport<R> {
    /// The number of steps replayed.
    pub steps: u64,
    /// The deciding clause's reading: `holds`, or the evaluator's result.
    pub evaluation: Result<TemporalOutcome, TemporalRefusal>,
    /// The refutation, for a violated or undefined reading.
    pub refuted: Option<RefutedClaim<R>>,
}

impl<R> ClaimReport<R> {
    /// The original replayed step count.
    pub fn steps(&self) -> u64 {
        self.steps
    }
    /// Borrow the original deciding temporal reading.
    pub fn evaluation(&self) -> &Result<TemporalOutcome, TemporalRefusal> {
        &self.evaluation
    }
    /// Borrow the original native refutation, when present.
    pub fn refuted_record(&self) -> Option<&R> {
        self.refuted.as_ref().map(|refuted| refuted.record.as_ref())
    }
    /// Borrow the original protocol subject of a native refutation.
    pub fn refuted_subject(&self) -> Option<&ProtocolWire> {
        self.refuted
            .as_ref()
            .and_then(|refuted| refuted.subject.as_ref())
    }
}

/// What a `finite-replay` item reports.
pub enum FiniteReplayReport<R> {
    /// Every step replayed: the number of steps.
    Replayed(u64),
    /// The trace is declined `invalid-input` with the `invalid_runtime_input`
    /// cause word `cause`, naming the step at `position` when the decline is
    /// at one.
    Declined {
        /// The `invalid_runtime_input` cause word.
        cause: &'static str,
        /// The position of the step the decline names.
        position: Option<usize>,
        /// The JSON pointer of a wire-shape defect inside the trace
        /// document (FR-941 "Read").
        path: Option<String>,
    },
    /// A required clause was read over the replayed behaviour (FR-941
    /// "Formula claims").
    Claim(Box<ClaimReport<R>>),
    /// A protocol expression was undefined at a replayed state (FR-941
    /// "Undefined steps"): the refutation, and where the expression is.
    UndefinedStep {
        /// The refutation.
        refuted: Box<RefutedClaim<R>>,
        /// `{position, state_key, locus, node}` of the undefined expression.
        at: Value,
    },
}

/// The replay transcript a finite-replay counterexample carries: the claim's
/// own, with no values (FR-128).
const TRANSCRIPT: &str = "<<<assertion|model_check|clause|>>>";

/// The replay target and claim identity the analyzer adapter must materialize
/// for a protocol counterexample.
pub struct FiniteReplayShape {
    pub target: RequestTargetWire,
    pub members: ReplayTargetMembers,
    pub node: filament_exact::NodeKey,
    pub occurrence: OccurrenceKey,
    pub transcript: &'static str,
}

/// Engine-owned information needed to materialize a refutation request.
pub struct FiniteReplayMaterialization {
    pub subject: ProtocolTraceSubject,
    pub shape: FiniteReplayShape,
    pub model_subject_occurrence: Option<OccurrenceKey>,
    pub limits: FiniteReplayLimits,
}

/// A replay materialization and any allocation denial captured while the
/// adapter constructed its wire and witness envelope.
pub struct FiniteReplayMaterializationResult<R> {
    pub replay: R,
    pub allocation_failure: Option<fsl_semantics::model::observation::AdmissionRecord>,
}

/// Analyzer-owned document work injected at the finite-replay boundary.
/// Requests and results contain only protocol/replay domain types.
pub trait FiniteReplayMaterializer {
    /// A settlement owned by the calling adapter.
    type Record;
    /// The replayed counterexample retained by the settlement, if present.
    fn counterexample(record: &Self::Record)
        -> Option<&TemporalCounterexample<ProtocolTransition>>;
    /// The higher owner's unprojected native temporal evaluation.
    type Evaluation;
    /// The complete native replay value passed unchanged to settlement.
    type Replay;
    /// The higher native settlement's original error.
    type SettlementError;

    /// Evaluate through the selected owner's native engine, retaining its result.
    fn evaluate<M: MemoryModel>(
        system: &ProtocolSystem<'_, M>,
        payload: &TemporalCounterexample<ProtocolTransition>,
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
        letters: &dyn ModelLetters,
        accounting: ScalarLimits,
    ) -> Self::Evaluation;

    /// Project native evaluation only after the consuming letters' use check.
    fn finish_evaluation(
        evaluated: Self::Evaluation,
    ) -> Result<
        Result<
            (
                Result<TemporalOutcome, TemporalRefusal>,
                Option<(u64, UndefinedLocus)>,
            ),
            fsl_eval::simulation::ExpansionStop,
        >,
        (),
    >;

    /// Settle using the same certificate, owner, cancellation and replay operation.
    fn settle(
        outcome: ModelCheckOutcome<ProtocolTransition>,
        limits: &ModelCheckLimits,
        certificate: &fsl_replay_base::certificate::closure::vocabulary::ProtocolCertificateRequest<
            '_,
        >,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
        cancel: &filament_exact::Cancel,
        replay: impl FnOnce(
            &TemporalCounterexample<ProtocolTransition>,
            &mut fsl_foundation::budget::OutputAdmission,
        ) -> Self::Replay,
    ) -> Result<Self::Record, Self::SettlementError>;

    fn materialize(
        &mut self,
        request: FiniteReplayMaterialization,
        payload: &TemporalCounterexample<ProtocolTransition>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> FiniteReplayMaterializationResult<Self::Replay>;
}

/// FR-941 "Undefined steps": the `where` of the undefined expression the
/// counterexample names, `{position, state_key, locus, node}`.
fn undefined_where(counterexample: &TemporalCounterexample<ProtocolTransition>) -> Option<Value> {
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        return None;
    };
    let site = &evaluation.site;
    let (locus, node) = match &site.locus {
        UndefinedLocus::Protocol(node) => ("protocol", Some(node.clone())),
        UndefinedLocus::Contract(clause) => ("contract", Some(clause.clone())),
        _ => ("expression", None),
    };
    let mut at = serde_json::json!({
        "position": site.position,
        "state_key": StateLocus::from(&site.state_key),
        "locus": locus,
    });
    if let (Some(node), Some(members)) = (node, at.as_object_mut()) {
        members.insert("node".to_owned(), Value::String(node));
    }
    Some(at)
}

/// Everything a finite-replay item needs once its trace has been read.
pub struct Run<'a, 'b> {
    pub binding: &'b SubjectBinding<'a>,
    pub limits: &'b FiniteReplayLimits,
    pub protocol: &'a CheckedProtocol,
    pub subject: &'b ReplaySubject<'a, 'b>,
}

impl Run<'_, '_> {
    /// Settle `counterexample`, found with the protocol's `over` bound to
    /// `over`, for the required `clause` (`None` for a protocol expression
    /// undefined at a replayed state), as an EN-1 record over the protocol
    /// subject whose replay is FR-217's.
    #[implements("FR-941-AC-4", "FR-941-AC-5")]
    fn refute<A: FiniteReplayMaterializer>(
        &self,
        over: ModelInstance,
        counterexample: TemporalCounterexample<ProtocolTransition>,
        clause: Option<&CheckedTemporalClauseNode>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
        cancel: &filament_exact::Cancel,
        materializer: &mut A,
        subject_builder: for<'s> fn(
            &ModelSubject<'s>,
        ) -> Option<
            fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'s>,
        >,
    ) -> Result<RefutedClaim<A::Record>, ReplayFault<A::SettlementError>> {
        let subject = self.subject.subject::<A::SettlementError>(over.clone())?;
        let roles: Vec<(String, String)> = subject
            .roles
            .iter()
            .map(|binding| (binding.role.clone(), binding.model.clone()))
            .collect();
        let trace_subject = ProtocolTraceSubject {
            model: ModelTraceSubject {
                timed: None,
                initial: self.binding.initial.clone(),
                universes: self.binding.universes.clone(),
                expansion: self.limits.subject.expansion,
                stutter_closure: false,
            },
            protocol: self.protocol.name().to_owned(),
            over: over.clone(),
            roles: subject.roles.clone(),
            capacities: Vec::new(),
            memory: subject.memory.clone(),
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
        };
        let model = ModelSystem::new(self.subject.simulation())
            .map_err(|failure| ReplayFault::Admission(Box::new(failure)))?;
        let clause_letters = match clause {
            Some(node) => Some(
                model
                    .clause_letters(node)
                    .map_err(|_| ReplayFault::Broken)?,
            ),
            None => None,
        };
        let item = match (&clause_letters, clause) {
            (Some(letters), Some(node)) => ModelCheckItem::Clause {
                clause: node.clause(),
                letters,
            },
            _ => ModelCheckItem::DeadlockFreedom,
        };
        let certificate =
            fsl_engine_kernel::model_check::protocol_certificate::protocol_certificate_request(
                subject_builder,
                self.subject.subject::<A::SettlementError>(over.clone())?,
                &[],
                item,
                None,
                None,
                None,
                None,
            )
            .ok_or(ReplayFault::Broken)?;
        let shape = match clause {
            Some(node) => {
                let name = QualifiedName::new(vec![
                    Identifier::new(node.clause().name()).map_err(|_| ReplayFault::Broken)?
                ])
                .map_err(|_| ReplayFault::Broken)?;
                FiniteReplayShape {
                    target: RequestTargetWire::state_clause(name.clone()),
                    members: ReplayTargetMembers::state_clause(name),
                    node: node.identity().clone(),
                    occurrence: OccurrenceKey::new(node.identity().clone(), node.claim().clone()),
                    transcript: TRANSCRIPT,
                }
            }
            None => {
                let root = self
                    .subject
                    .input
                    .model_selections
                    .iter()
                    .find(|selection| selection.identity == over.population.package)
                    .and_then(|selection| fsl_semantics::check::model_root_key(selection).ok())
                    .ok_or(ReplayFault::Broken)?;
                let target = self
                    .limits
                    .derived_target
                    .clone()
                    .ok_or(ReplayFault::Broken)?;
                let occurrence = OccurrenceKey::new(
                    root,
                    filament_exact::Origin::new(filament_exact::Role::new("generated"), 0),
                );
                FiniteReplayShape {
                    target: RequestTargetWire::function(target.clone(), occurrence.clone()),
                    members: ReplayTargetMembers::function(target),
                    node: occurrence.node().clone(),
                    occurrence,
                    transcript: TRANSCRIPT,
                }
            }
        };
        let outcome = ModelCheckOutcome::Violated {
            counterexample: Box::new(counterexample),
            stats: Default::default(),
        };
        let mut allocation_failure = None;
        let record = A::settle(
            outcome,
            &ModelCheckLimits::default(),
            &certificate,
            output_owner,
            cancel,
            |payload, output_owner| {
                let result = materializer.materialize(
                    FiniteReplayMaterialization {
                        subject: trace_subject,
                        shape,
                        model_subject_occurrence: None,
                        limits: self.limits.clone(),
                    },
                    payload,
                    output_owner,
                );
                allocation_failure = result.allocation_failure;
                result.replay
            },
        );
        if let Some(record) = allocation_failure {
            return Err((ReplayFault::Admission(Box::new(
                fsl_semantics::model::observation::AdmissionFailure::Incomplete(Box::new(record)),
            )))
            .into());
        }
        let record = record.map_err(|error| ReplayFault::Settlement(Box::new(error)))?;
        let on_each = self.protocol_activates_on_each();
        let wire = A::counterexample(&record).and_then(|_| {
            over_reference(self.subject.simulation(), self.protocol.name(), &over).map(|over| {
                ProtocolWire {
                    protocol: self.protocol.name().to_owned(),
                    over,
                    roles,
                    capacities: Vec::new(),
                    max_live_instances: on_each.then_some(live_instance_bound(None)),
                }
            })
        });
        Ok(RefutedClaim {
            record: Box::new(record),
            subject: wire,
        })
    }

    fn protocol_activates_on_each(&self) -> bool {
        fsl_eval::simulation::protocol::activates_on_each(self.protocol)
    }
}

fn replay_declined<R>(
    cause: &'static str,
    position: Option<usize>,
    path: Option<String>,
) -> FiniteReplayReport<R> {
    FiniteReplayReport::Declined {
        cause,
        position,
        path,
    }
}

/// Execute an admitted finite trace and return only engine-owned outcomes.
#[implements("FSpec-FR-520-AC-11", "FR-620-AC-22")]
pub fn replay_trace<A: FiniteReplayMaterializer>(
    run: &Run<'_, '_>,
    trace: &SuppliedTrace,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &filament_exact::Cancel,
    materializer: &mut A,
    subject_builder: for<'s> fn(
        &ModelSubject<'s>,
    ) -> Option<
        fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'s>,
    >,
) -> Result<FiniteReplayReport<A::Record>, ReplayFault<A::SettlementError>> {
    let subject = run.subject;
    Ok(match subject.replay::<A>(trace)? {
        ReplayVerdict::Replayed(steps) => {
            FiniteReplayReport::Replayed(u64::try_from(steps).unwrap_or(u64::MAX))
        }
        ReplayVerdict::StaleStep(position) => {
            replay_declined("invalid-value", Some(position), None)
        }
        ReplayVerdict::NoInitialState => {
            replay_declined("invalid-value", None, Some("/initial_state".to_owned()))
        }
        ReplayVerdict::Undefined(step) => {
            let UndefinedStep {
                counterexample,
                over,
            } = *step;
            let Some(at) = undefined_where(&counterexample) else {
                return Err(ReplayFault::Broken);
            };
            let refuted = run.refute(
                over,
                counterexample,
                None,
                output_owner,
                cancel,
                materializer,
                subject_builder,
            )?;
            FiniteReplayReport::UndefinedStep {
                refuted: Box::new(refuted),
                at,
            }
        }
        ReplayVerdict::Claimed(claimed) => {
            let Claimed {
                deciding,
                evaluation,
                steps,
                counterexample,
                over,
            } = *claimed;
            let refuted = match counterexample {
                Some(counterexample) => {
                    let required = subject.required::<A::SettlementError>()?;
                    let node = deciding.and_then(|index| required.get(index)).copied();
                    Some(run.refute(
                        over,
                        counterexample,
                        node,
                        output_owner,
                        cancel,
                        materializer,
                        subject_builder,
                    )?)
                }
                None => None,
            };
            FiniteReplayReport::Claim(Box::new(ClaimReport {
                steps: u64::try_from(steps).unwrap_or(u64::MAX),
                evaluation,
                refuted,
            }))
        }
    })
}

/// Admitted package facts and replay supply retained by a finite-replay item.
pub struct PackageFiniteReplay<'a> {
    /// The retained admitted facts and original native-join ledger.
    pub package: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    /// The caller's model, initial-state and document provisions.
    pub binding: SubjectBinding<'a>,
    /// The caller's unchanged execution and replay allowances.
    pub limits: FiniteReplayLimits,
    /// The selected package's exact bytes, read again by the independent replay.
    pub bytes: &'a [u8],
    /// Admitted dependency, identity and equality artifacts for byte-only replay.
    pub supply: fsl_replay_base::model_check::replay::vocabulary::HandoffSupply<'a>,
    /// Explicit caller identity copied to a derived function-target replay.
    pub invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    /// Caller-selected source observation for a derived function-target replay.
    pub source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
}

impl<'a> PackageFiniteReplay<'a> {
    pub fn simulation(&self) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: self.package.input(),
            packages: self.binding.packages,
            snapshots: self.binding.snapshots,
            initial: self.binding.initial.clone(),
            universes: self.binding.universes.clone(),
            limits: self.limits.subject,
        }
    }

    #[implements("FR-941-AC-4", "FR-941-AC-7", "FR-850-AC-2", "FR-850-AC-17")]
    fn required<S>(
        &self,
        form: &fsl_package::protocol_view::ProtocolExecutionView<'a>,
    ) -> Result<Vec<RequiredClause<'a>>, ReplayFault<S>> {
        form.protocol
            .requirements()
            .iter()
            .map(|node| {
                let required = super::recording_input::package_required_clause(self.package, node)
                    .map_err(|refusal| match refusal {
                        super::recording_input::RequiredRefusal::Broken => ReplayFault::Broken,
                        super::recording_input::RequiredRefusal::Form(form) => {
                            ReplayFault::PackageClause(form)
                        }
                    })?;
                Ok(RequiredClause::Package {
                    clause: required.clause,
                    occurrence: required.occurrence,
                })
            })
            .collect()
    }

    #[implements("FR-941-AC-4", "FR-941-AC-5", "FR-941-AC-8", "FR-850-AC-2")]
    fn refute<A: FiniteReplayMaterializer>(
        &self,
        subject: ProtocolSubject<'a>,
        required: Option<&RequiredClause<'_>>,
        payload: TemporalCounterexample<ProtocolTransition>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
        cancel: &filament_exact::Cancel,
        materializer: &mut A,
        no_letters: &dyn ModelLetters,
        subject_builder: for<'s> fn(
            &ModelSubject<'s>,
        ) -> Option<
            fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'s>,
        >,
    ) -> Result<RefutedClaim<A::Record>, ReplayFault<A::SettlementError>> {
        let model = ModelSystem::new(self.simulation())
            .map_err(|failure| ReplayFault::Admission(Box::new(failure)))?;
        let clause = match required {
            Some(RequiredClause::Package { clause, .. }) => Some(clause),
            Some(RequiredClause::Source(_)) => return Err((ReplayFault::Broken).into()),
            None => None,
        };
        let clause_letters = match required {
            Some(RequiredClause::Package { clause, occurrence }) => Some(
                model
                    .package_clause_letters_for_use_with_identity(
                        clause,
                        occurrence,
                        model.identity_limits(),
                    )
                    .map_err(ReplayFault::letters)?,
            ),
            _ => None,
        };
        let letters: &dyn ModelLetters = clause_letters
            .as_ref()
            .map_or(no_letters, |letters| letters);
        let protocol_key = self
            .package
            .package()
            .protocol_execution_named(&subject.protocol)
            .map_err(|_| ReplayFault::Broken)?
            .and_then(|form| self.package.package().node_key(form.protocol.clause()))
            .ok_or(ReplayFault::Broken)?;
        let (shape, claim) = match required {
            Some(RequiredClause::Package { occurrence, clause }) => {
                let name = QualifiedName::new(vec![
                    Identifier::new(clause.name()).map_err(|_| ReplayFault::Broken)?
                ])
                .map_err(|_| ReplayFault::Broken)?;
                let claim = occurrence.clone();
                (
                    FiniteReplayShape {
                        target: RequestTargetWire::state_clause(name.clone()),
                        members: ReplayTargetMembers::state_clause(name),
                        node: occurrence.node().clone(),
                        occurrence: claim.clone(),
                        transcript: TRANSCRIPT,
                    },
                    Some(claim),
                )
            }
            _ => {
                let target = self
                    .limits
                    .derived_target
                    .clone()
                    .ok_or(ReplayFault::Broken)?;
                (
                    FiniteReplayShape {
                        target: RequestTargetWire::function(
                            target.clone(),
                            OccurrenceKey::declaration(protocol_key.clone()),
                        ),
                        members: ReplayTargetMembers::function(target),
                        occurrence: OccurrenceKey::declaration(protocol_key.clone()),
                        node: protocol_key,
                        transcript: TRANSCRIPT,
                    },
                    None,
                )
            }
        };
        let model_subject_occurrence = if required.is_none() {
            self.simulation()
                .input
                .model_selections
                .iter()
                .find(|selection| selection.identity == subject.over.population.package)
                .and_then(|selection| fsl_semantics::check::model_root_key(selection).ok())
                .map(|root| {
                    OccurrenceKey::new(
                        root,
                        filament_exact::Origin::new(filament_exact::Role::new("generated"), 0),
                    )
                })
        } else {
            None
        };
        if required.is_none() && model_subject_occurrence.is_none() {
            return Err(ReplayFault::Broken.into());
        }
        let item = match clause {
            Some(clause) => ModelCheckItem::Clause { clause, letters },
            None => ModelCheckItem::DeadlockFreedom,
        };
        let trace = ProtocolTraceSubject {
            model: ModelTraceSubject {
                timed: None,
                initial: self.binding.initial.clone(),
                universes: self.binding.universes.clone(),
                expansion: self.limits.subject.expansion,
                stutter_closure: false,
            },
            protocol: subject.protocol.clone(),
            over: subject.over.clone(),
            roles: subject.roles.clone(),
            capacities: subject.capacities.clone(),
            memory: subject.memory.clone(),
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
        };
        let certificate =
            fsl_engine_kernel::model_check::protocol_certificate::protocol_certificate_request(
                subject_builder,
                subject,
                &[],
                item,
                None,
                None,
                None,
                claim.as_ref(),
            )
            .ok_or(ReplayFault::Broken)?;
        let outcome = ModelCheckOutcome::Violated {
            counterexample: Box::new(payload),
            stats: Default::default(),
        };
        let mut allocation_failure = None;
        let record = A::settle(
            outcome,
            &ModelCheckLimits::default(),
            &certificate,
            output_owner,
            cancel,
            |payload, output_owner| {
                let result = materializer.materialize(
                    FiniteReplayMaterialization {
                        subject: trace.clone(),
                        shape,
                        model_subject_occurrence,
                        limits: self.limits.clone(),
                    },
                    payload,
                    output_owner,
                );
                allocation_failure = result.allocation_failure;
                result.replay
            },
        );
        if let Some(failure) = clause_letters
            .as_ref()
            .and_then(|letters| letters.take_use_failure())
        {
            return Err((ReplayFault::PackageUse(Box::new(failure))).into());
        }
        if let Some(record) = allocation_failure {
            return Err((ReplayFault::Admission(Box::new(
                fsl_semantics::model::observation::AdmissionFailure::Incomplete(Box::new(record)),
            )))
            .into());
        }
        let record = record.map_err(|error| ReplayFault::Settlement(Box::new(error)))?;
        let wire = A::counterexample(&record)
            .and_then(|_| over_reference(self.simulation(), &trace.protocol, &trace.over))
            .map(|over| ProtocolWire {
                protocol: trace.protocol,
                over,
                roles: trace
                    .roles
                    .into_iter()
                    .map(|role| (role.role, role.model))
                    .collect(),
                capacities: Vec::new(),
                max_live_instances: None,
            });
        Ok(RefutedClaim {
            record: Box::new(record),
            subject: wire,
        })
    }
}
/// Replay a supplied trace over admitted package facts, keeping analyzer
/// document construction behind `materializer`.
#[implements("FR-205-AC-1", "FR-941-AC-4", "FR-941-AC-5", "FR-850-AC-2")]
pub fn package_replay_trace<'a, A: FiniteReplayMaterializer>(
    run: &PackageFiniteReplay<'a>,
    protocol: &str,
    trace: &SuppliedTrace,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &filament_exact::Cancel,
    materializer: &mut A,
    no_letters: &dyn ModelLetters,
    subject_builder: for<'s> fn(
        &ModelSubject<'s>,
    ) -> Option<
        fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'s>,
    >,
) -> Result<FiniteReplayReport<A::Record>, ReplayFault<A::SettlementError>> {
    let input = run.package.input();
    let binding = &run.binding;
    let limits = &run.limits;
    let Some(form) = input.evaluator.package_protocol(protocol) else {
        return Err(ReplayFault::Broken);
    };
    let capacities =
        Capacities::admit_input(&input, protocol, &[]).map_err(|_| ReplayFault::Protocol)?;
    if !capacities.unbound().is_empty() {
        return Err(ReplayFault::UnboundCapacity(capacities.unbound().to_vec()));
    }
    let memory = ResolvedMemory::resolve_package(&form, &[]).map_err(|_| ReplayFault::Broken)?;
    let program = fsl_eval::simulation::protocol::PackageProtocolProgram::with_memory(
        &input,
        form,
        memory.clone(),
    )
    .map_err(|_| ReplayFault::Broken)?;
    let simulation = || ModelSimulationRequest {
        input: input.clone(),
        packages: binding.packages,
        snapshots: binding.snapshots,
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        limits: limits.subject,
    };
    let model = ModelSystem::new(simulation())
        .map_err(|failure| ReplayFault::Admission(Box::new(failure)))?;
    let instances = model
        .claim_bindings(&program.over_type)
        .map_err(ReplayFault::instancing)?
        .into_instances();
    if instances.is_empty() {
        return Ok(replay_declined(
            "invalid-value",
            None,
            Some("/initial_state".to_owned()),
        ));
    }
    let required = run.required::<A::SettlementError>(&program.form)?;
    let selected = binding
        .universes
        .iter()
        .map(|universe| universe.population.package.as_str())
        .collect::<std::collections::BTreeSet<_>>();
    let roles = program
        .roles
        .iter()
        .filter(|role| !role.replicated && !role.whole_model)
        .filter_map(|role| {
            let model = role.model_package.as_str();
            selected.contains(model).then(|| RoleBinding {
                role: role.name.clone(),
                model: model.to_owned(),
            })
        })
        .collect::<Vec<_>>();
    let mut furthest = None;
    for instance in instances {
        let subject = ProtocolSubject {
            model: ModelSubject {
                simulation: simulation(),
                proof_bounds: Vec::new(),
            },
            protocol: protocol.to_owned(),
            over: instance.clone(),
            roles: roles.clone(),
            capacities: Vec::new(),
            memory: memory.clone(),
        };
        let model = ModelSystem::new(simulation())
            .map_err(|failure| ReplayFault::Admission(Box::new(failure)))?;
        let formula = Formula {
            required: &required,
            instance: &instance,
            accounting: limits.subject.meter,
        };
        let verdict = match SubjectMemory::of(&subject.memory, None, None) {
            SubjectMemory::Sc => {
                ProtocolSystem::new_package(model, &subject, fsl_eval::simulation::protocol::Sc)
                    .map_err(|_| ReplayFault::Protocol)
                    .and_then(|system| {
                        replay_steps::<A, _>(
                            &system.with_max_live_instances(live_instance_bound(None)),
                            trace,
                            &formula,
                        )
                    })
            }
            SubjectMemory::Tso(memory) => ProtocolSystem::new_package(model, &subject, memory)
                .map_err(|_| ReplayFault::Protocol)
                .and_then(|system| {
                    replay_steps::<A, _>(
                        &system.with_max_live_instances(live_instance_bound(None)),
                        trace,
                        &formula,
                    )
                }),
            SubjectMemory::Ra(memory) => ProtocolSystem::new_package(model, &subject, memory)
                .map_err(|_| ReplayFault::Protocol)
                .and_then(|system| {
                    replay_steps::<A, _>(
                        &system.with_max_live_instances(live_instance_bound(None)),
                        trace,
                        &formula,
                    )
                }),
        };
        match verdict? {
            ReplayVerdict::Replayed(steps) => {
                return Ok(FiniteReplayReport::Replayed(
                    u64::try_from(steps).unwrap_or(u64::MAX),
                ));
            }
            ReplayVerdict::StaleStep(position) => {
                furthest = Some(furthest.map_or(position, |held: usize| held.max(position)));
            }
            ReplayVerdict::NoInitialState => {}
            ReplayVerdict::Undefined(step) => {
                let Some(at) = undefined_where(&step.counterexample) else {
                    return Err(ReplayFault::Broken);
                };
                let refuted = run.refute(
                    subject,
                    None,
                    step.counterexample,
                    output_owner,
                    cancel,
                    materializer,
                    no_letters,
                    subject_builder,
                )?;
                return Ok(FiniteReplayReport::UndefinedStep {
                    refuted: Box::new(refuted),
                    at,
                });
            }
            ReplayVerdict::Claimed(claimed) => {
                let refuted = match claimed.counterexample {
                    Some(payload) => Some(run.refute(
                        subject,
                        claimed.deciding.and_then(|index| required.get(index)),
                        payload,
                        output_owner,
                        cancel,
                        materializer,
                        no_letters,
                        subject_builder,
                    )?),
                    None => None,
                };
                return Ok(FiniteReplayReport::Claim(Box::new(ClaimReport {
                    steps: u64::try_from(claimed.steps).unwrap_or(u64::MAX),
                    evaluation: claimed.evaluation,
                    refuted,
                })));
            }
        }
    }
    Ok(match furthest {
        Some(position) => replay_declined("invalid-value", Some(position), None),
        None => replay_declined("invalid-value", None, Some("/initial_state".to_owned())),
    })
}
