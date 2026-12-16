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
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_engine_kernel::engine_kernel::document_selection::DocumentSelection;
use fsl_eval::automaton::PolicyStateError;
use fsl_eval::model_subject::{ModelInstance, ModelSubject, ProtocolSubject, RoleBinding};
use fsl_eval::simulation::model::plan_ledger::PlanLedger;
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem};
use fsl_eval::simulation::protocol::{
    live_instance_bound, Capacities, MemoryModel, ProtocolFairness,
    ProtocolRefusal, ProtocolSystem, ProtocolTransition, ResolvedMemory, SubjectMemory,
};
use fsl_eval::simulation::{StateKey, TransitionSystem};
use fsl_eval::temporal::{TemporalOutcome, TemporalRefusal};
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_replay_base::certificate::subject::vocabulary::SubjectBinding;
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::{
    undefined_finding, CounterexampleKind, ModelStep, TemporalCounterexample, UndefinedEvaluation,
    UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::outcome::counterexample::ProtocolWire;
use fsl_replay_base::shared_wire::{
    join_pointer, protocol_send_record_wire, protocol_transition_wire, StateLocus, WireDefectKind,
};
use ix_trace_rs::implements;
use serde_json::Value;

mod funding;
mod related;
use related::{retain_stale, stale_step};
#[cfg(test)]
mod selection_tests;
mod shape;
use funding::{admit, copy_instance, instances, pay, poll};
mod read;
pub use read::TraceReadError;

/// Test-only synchronization with the caller's actual cancellation handle.
#[cfg(feature = "test-support")]
pub mod cancellation_probe {
    use filament_exact::{Cancel, CancelCause};
    use std::cell::RefCell;

    /// Producer events in execution order.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum Event {
        /// Raw admission begins.
        Read,
        /// Strict parsing begins after raw admission.
        Parsing,
        /// Work consumed before reading a required clause.
        Evaluating(u64),
        /// An ordinary clause completed with a pending disposition.
        Pending,
        /// Result units consumed before moving the suffix out for shortening.
        Splitting(u64),
        /// Work consumed before evaluating a shortened prefix.
        Shortening(u64),
        /// The shortened evaluation completed.
        Shortened(u64),
        /// Work consumed at the first ordinary protocol expansion.
        Expanding(u64),
        /// Work consumed before diagnosing a rejected event.
        Diagnosing(u64),
        /// The observer funded enumeration of a rejected candidate.
        Enumerating,
        /// Candidate enumeration stopped on the caller's cancellation.
        CandidateCancelled,
        /// Work consumed before matching a rejected candidate.
        Matching(u64),
        /// A diagnostic charge was denied at this consumed prefix.
        DiagnosticDenied(u64),
        /// Source binding enumeration begins.
        SourceInstances,
        /// Source replay of a selected instance begins.
        SourceReplay,
        /// Package binding enumeration begins.
        PackageInstances,
        /// Package replay of a selected instance begins.
        PackageReplay,
        /// Model admission succeeded at the preceding boundary.
        Admitted,
    }

    struct Probe {
        target: Event,
        caller: Cancel,
        cause: CancelCause,
        events: Vec<Event>,
    }

    thread_local! {
        static ACTIVE: RefCell<Option<Probe>> = const { RefCell::new(None) };
    }

    /// Trip the caller at the selected entry and return the producer's path.
    pub fn observe<T>(
        target: Event,
        caller: &Cancel,
        cause: CancelCause,
        run: impl FnOnce() -> T,
    ) -> (T, Vec<Event>) {
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                ACTIVE.set(None);
            }
        }
        ACTIVE.set(Some(Probe {
            target,
            caller: caller.clone(),
            cause,
            events: Vec::new(),
        }));
        let _reset = Reset;
        let result = run();
        (result, ACTIVE.take().expect("active probe").events)
    }

    pub(super) fn visit(event: Event) {
        ACTIVE.with_borrow_mut(|active| {
            if let Some(probe) = active {
                probe.events.push(event);
                if event == probe.target {
                    probe.caller.cancel(probe.cause);
                }
            }
        });
    }
}

#[cfg(feature = "test-support")]
use cancellation_probe::{visit, Event};

/// Test-only observation of the actual package replay clause selection.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub mod package_selection_probe {
    use super::{OccurrenceKey, RequiredClause};
    use std::cell::RefCell;

    thread_local! {
        static ACTIVE: RefCell<Option<Vec<Vec<OccurrenceKey>>>> = const { RefCell::new(None) };
    }

    /// Collect the ordered claim keys handed to package replay by each selection.
    pub fn observe<T>(run: impl FnOnce() -> T) -> (T, Vec<Vec<OccurrenceKey>>) {
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                ACTIVE.set(None);
            }
        }
        assert!(ACTIVE.replace(Some(Vec::new())).is_none());
        let _reset = Reset;
        let result = run();
        (
            result,
            ACTIVE.take().expect("active package selection probe"),
        )
    }

    pub(super) fn selected(clauses: &[RequiredClause<'_>]) {
        ACTIVE.with_borrow_mut(|active| {
            if let Some(selections) = active {
                selections.push(
                    clauses
                        .iter()
                        .map(|clause| match clause {
                            RequiredClause::Package { occurrence, .. } => occurrence.clone(),
                            RequiredClause::Source(_) => {
                                unreachable!("package replay selected a source clause")
                            }
                        })
                        .collect(),
                );
            }
        });
    }
}

/// The engine-owned subset of caller limits consumed while replaying a
/// supplied protocol trace. Callers select these fields before invoking the
/// engine.
#[derive(Clone)]
pub struct FiniteReplayLimits {
    /// Original effective model identity and checker ceilings.
    pub model_check: ModelCheckLimits,
    /// The caller's original model execution and normalization allowances.
    pub subject: fsl_eval::simulation::model::SubjectRunLimits,
    /// The independent replay reader's original limits.
    pub replay: fsl_replay_base::bounds::ReplayLimits,
    /// The selected function target when this replay derives from a target request.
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
    #[implements("FR-941-AC-10", "FR-941-AC-11", "FR-941-AC-12", "FR-941-AC-13")]
    #[implements("FR-941-AC-15")]
    pub fn read(bytes: &[u8], ledger: &PlanLedger) -> Result<Self, TraceReadError> {
        let document = read::document(bytes, ledger)?;
        let (initial_state, prefix) = Self::header(document).map_err(TraceReadError::Defect)?;
        let steps = read::steps(prefix, ledger)?;
        Ok(Self {
            initial_state,
            steps,
        })
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-941-AC-10", "FR-941-AC-12", "FR-941-AC-13")]
    fn header(document: Value) -> Result<(usize, Vec<Value>), TraceDefect> {
        use DefectKind::{InvalidValue, MissingMember, UnknownMember, WrongValueKind};
        let Value::Object(mut document) = document else {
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
        let prefix = match document.remove("prefix") {
            None => return Err(TraceDefect::at(MissingMember, "prefix")),
            Some(Value::Array(prefix)) => prefix,
            Some(_) => return Err(TraceDefect::at(WrongValueKind, "prefix")),
        };
        if let Some(member) = unknown(&document, &DOCUMENT_MEMBERS) {
            return Err(TraceDefect::at(UnknownMember, &escape(member)));
        }
        Ok((initial_state, prefix))
    }
}

impl SuppliedStep {
    /// The step at `position` that `step` spells.
    #[implements("FR-941-AC-9")]
    #[implements("FR-941-AC-10", "FR-941-AC-13")]
    #[implements("FR-941-AC-15")]
    fn read(position: usize, step: Value) -> Result<Self, TraceDefect> {
        use DefectKind::{MissingMember, UnknownMember, WrongValueKind};
        let defect = |kind, member| TraceDefect::in_step(kind, position, member);
        let Value::Object(mut step) = step else {
            return Err(TraceDefect {
                kind: WrongValueKind,
                path: format!("/prefix/{position}"),
                position: Some(position),
            });
        };
        let transition = match step.remove("transition") {
            None => return Err(defect(MissingMember, "transition")),
            Some(transition @ Value::Object(_)) => transition,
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
        let send_record = match (send, step.remove("send_record")) {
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
                shape::send_record(position, &record, interval)?;
                Some(record)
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
        if let Some(member) = unknown(&step, &STEP_MEMBERS) {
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
pub enum ReplayVerdict {
    /// Every step replayed and no expression was undefined at a replayed
    /// state; the count of steps, for a claim with no required clause.
    Replayed(usize),
    /// The step at this position is not enabled at the replayed state, or
    /// reaches another post-state than it records.
    StaleStep {
        /// The furthest mismatching step.
        position: usize,
        /// The event node and first failed relationship, only when the
        /// rejected binding reproduces the entire supplied step.
        related: Option<(String, String)>,
    },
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
pub struct UndefinedStep {
    /// The supplied trace's steps up to that state, with the undefined
    /// evaluation at its position.
    pub counterexample: TemporalCounterexample<ProtocolTransition>,
    /// The object the protocol's `over` input was bound to.
    pub over: ModelInstance,
}

/// The reading of the claim's required clauses over a replayed behaviour.
#[derive(Debug)]
pub struct Claimed {
    /// The index, among the required clauses, of the clause that decides:
    /// the first violated or undefined, else the first not `holds`; `None`
    /// when every clause holds.
    pub deciding: Option<usize>,
    /// The deciding clause's reading, or `holds`.
    pub evaluation: Result<TemporalOutcome, TemporalRefusal>,
    /// The number of steps replayed.
    pub steps: usize,
    /// The counterexample of a violated or undefined reading: the supplied
    /// trace through the position the evaluator names.
    pub counterexample: Option<TemporalCounterexample<ProtocolTransition>>,
    /// The object the protocol's `over` input was bound to.
    pub over: ModelInstance,
}

/// Why a replay reached no verdict.
#[derive(Debug)]
pub enum ReplayFault<S> {
    /// The item's original scalar denial.
    Accounting(filament_exact::Incomplete),
    /// The caller's cancellation or deadline.
    Cancelled(filament_exact::CancelCause),
    /// The protocol system could not be built.
    Protocol,
    /// The model admission refused the subject.
    Admission(Box<fsl_semantics::model::observation::AdmissionFailure>),
    /// An expansion stopped before the step could be decided.
    Stopped(fsl_eval::simulation::ExpansionStop),
    /// The expansion reported an exhausted counter without a scalar record.
    ExpansionLimit {
        /// Original counter or expansion candidate budget.
        limit: fsl_eval::simulation::ExpansionLimit,
        /// Configured ceiling of that counter.
        bound: u64,
    },
    /// Preserve the original canonical identity writer's native refusal.
    Identity(fsl_foundation::diagnostic::EncodingRefusal),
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
    /// The legacy carrier omitted exact authored requirement provenance.
    RequirementProvenance(filament_contract_model::UnavailableProtocolRequirementProvenance),
    /// The protocol selection has multiple admitted requirement owners.
    AmbiguousRequirementOwner,
    /// The original native owner stopped preparing the required occurrence.
    RequirementPreparation(fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal),
    /// Preserve the expression reader's original consuming-use refusal.
    PackageUse(Box<fsl_package::occurrence_source::UseSourceRefusal>),
    /// Settlement rejected the engine's typed counterexample.
    Settlement(Box<S>),
}

impl<S> ReplayFault<S> {
    /// Preserve unavailable native-join authority; classify other letter refusals as broken.
    pub fn letters(error: fsl_eval::simulation::model::LettersRefusal) -> Self {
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
    ledger: &'c PlanLedger,
    /// The per-expansion candidate ceiling from the same subject.
    max_candidates: u64,
}

/// One required clause from the selected intake, evaluated by the shared
/// temporal engine with that intake's admitted expression letters.
pub enum RequiredClause<'a> {
    /// A clause retained by the original checked-source intake.
    Source(&'a CheckedTemporalClauseNode),
    /// A clause and its consuming occurrence read from admitted package facts.
    Package {
        /// The admitted temporal clause evaluated by the shared engine.
        clause: Box<filament_checked::model::temporal::CheckedTemporalClause>,
        /// The package occurrence whose expression letters this clause consumes.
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
#[implements("FR-941-AC-4", "FR-941-AC-16")]
fn behaviour(
    initial_state: usize,
    steps: Vec<ModelStep<ProtocolTransition>>,
    over_binding: Option<ModelInstance>,
    fairness: Vec<ProtocolFairness>,
    kind: CounterexampleKind,
) -> TemporalCounterexample<ProtocolTransition> {
    TemporalCounterexample {
        initial_state,
        prefix: steps,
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
#[implements("FR-941-AC-4", "FR-941-AC-16")]
fn read_clause<A: FiniteReplayEvaluator, M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    node: &RequiredClause<'_>,
    payload: &TemporalCounterexample<ProtocolTransition>,
    formula: &Formula<'_, '_>,
) -> Result<Reading, ReplayFault<A::Error>> {
    let ledger = formula.ledger;
    poll(ledger)?;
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
    let evaluated = A::evaluate(system, payload, evaluator_clause, &letters, ledger)
        .map_err(ReplayFault::policy)?;
    poll(ledger)?;
    if let Some(failure) = letters.take_use_failure() {
        return Err(ReplayFault::PackageUse(Box::new(failure)));
    }
    match A::finish_evaluation(evaluated).map_err(|_| ReplayFault::Broken)? {
        Ok((Ok(TemporalOutcome::Incomplete(stop)), _)) => Err(ReplayFault::Accounting(stop)),
        Ok((evaluation, undefined)) => Ok(Reading {
            evaluation,
            undefined,
        }),
        Err(stop) => Err(ReplayFault::expansion(stop, formula)),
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

/// Retain the first non-holding disposition until a refutation decides.
/// A scalar denial has already returned through the producer fault path.
#[implements("FR-941-AC-4", "FR-941-AC-16")]
fn select_reading(
    selected: &mut Option<(usize, Reading, Vec<ProtocolFairness>)>,
    index: usize,
    reading: Reading,
    fairness: Vec<ProtocolFairness>,
) -> bool {
    let refutes = matches!(
        reading.evaluation,
        Ok(TemporalOutcome::Violated { .. } | TemporalOutcome::Undefined(_))
    );
    if refutes || (selected.is_none() && !matches!(reading.evaluation, Ok(TemporalOutcome::Holds)))
    {
        *selected = Some((index, reading, fairness));
    }
    refutes
}

/// FR-941 "Formula claims": each required clause in canonical order over the
/// replayed behaviour; the first violated or undefined clause decides, else
/// the first that is not `holds`, else the claim holds.
#[implements("FR-941-AC-4", "FR-941-AC-16")]
fn read_claim<A: FiniteReplayEvaluator, M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    trace: &SuppliedTrace,
    steps: Vec<ModelStep<ProtocolTransition>>,
    initial_key: StateKey,
    formula: &Formula<'_, '_>,
) -> Result<Claimed, ReplayFault<A::Error>> {
    let ledger = formula.ledger;
    let over = copy_instance(ledger, formula.instance)?;
    let count = steps.len();
    // Every clause borrows this same replay. A step owns its transition,
    // including variable-size fields that must not be cloned per clause.
    let mut payload = behaviour(
        trace.initial_state,
        steps,
        Some(copy_instance(ledger, &over)?),
        Vec::new(),
        CounterexampleKind::Formula,
    );
    let mut decided: Option<(usize, Reading, Vec<ProtocolFairness>)> = None;
    for (index, node) in formula.required.iter().enumerate() {
        poll(ledger)?;
        payload.fairness = fairness_of::<M, A::Error>(system, node)?;
        #[cfg(feature = "test-support")]
        {
            let work = ledger
                .meter()
                .consumed(filament_exact::LimitKind::WorkUnits);
            visit(Event::Evaluating(work));
        }
        let reading = read_clause::<A, M>(system, node, &payload, formula)?;
        #[cfg(feature = "test-support")]
        if matches!(reading.evaluation, Ok(TemporalOutcome::Pending)) {
            visit(Event::Pending);
        }
        if select_reading(
            &mut decided,
            index,
            reading,
            std::mem::take(&mut payload.fairness),
        ) {
            break;
        }
    }
    let Some((index, reading, fairness)) = decided else {
        return Ok(Claimed {
            deciding: None,
            evaluation: Ok(TemporalOutcome::Holds),
            steps: count,
            counterexample: None,
            over,
        });
    };
    let node = formula.required.get(index).ok_or(ReplayFault::Broken)?;
    payload.fairness = fairness;
    let counterexample = match &reading.evaluation {
        Ok(TemporalOutcome::Violated { at }) => {
            // The counterexample is the supplied trace through the first false
            // activation, as long as that prefix still violates the clause
            // there; otherwise it is the whole trace.
            let end = usize::try_from(at.index()).map_err(|_| ReplayFault::Broken)?;
            let tail = payload.prefix.get(end..).ok_or(ReplayFault::Broken)?;
            #[cfg(feature = "test-support")]
            {
                let units = ledger
                    .meter()
                    .consumed(filament_exact::LimitKind::ResultUnits);
                visit(Event::Splitting(units));
            }
            // Move the suffix while retaining the prefix allocation for a
            // possible fallback. No nested transition data is duplicated.
            pay(ledger, tail.len(), std::mem::size_of_val(tail))?;
            let mut suffix = payload.prefix.split_off(end);
            #[cfg(feature = "test-support")]
            {
                let work = ledger
                    .meter()
                    .consumed(filament_exact::LimitKind::WorkUnits);
                visit(Event::Shortening(work));
            }
            let shortest = read_clause::<A, M>(system, node, &payload, formula)?;
            #[cfg(feature = "test-support")]
            {
                let work = ledger
                    .meter()
                    .consumed(filament_exact::LimitKind::WorkUnits);
                visit(Event::Shortened(work));
            }
            if !matches!(
                &shortest.evaluation,
                Ok(TemporalOutcome::Violated { at: held }) if held == at
            ) {
                pay(ledger, suffix.len(), 0)?;
                payload.prefix.append(&mut suffix);
            }
            Some(payload)
        }
        Ok(TemporalOutcome::Undefined(undefined)) => {
            let position = undefined.at.index();
            let (named, locus) = reading.undefined.ok_or(ReplayFault::Broken)?;
            if named != position {
                return Err(ReplayFault::Broken);
            }
            let at = usize::try_from(position).map_err(|_| ReplayFault::Broken)?;
            if at > count {
                return Err(ReplayFault::Broken);
            }
            payload.prefix.truncate(at);
            let state_key = payload
                .prefix
                .last()
                .map_or(initial_key, |step| step.post_state.clone());
            payload.kind = CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                site: UndefinedSite {
                    position,
                    state_key,
                    locus,
                    transition: None,
                    time: None,
                },
                cause: undefined.cause.clone(),
            });
            Some(payload)
        }
        _ => None,
    };
    Ok(Claimed {
        deciding: Some(index),
        evaluation: reading.evaluation,
        steps: count,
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
#[implements("FR-1051-AC-43")]
#[implements("FR-941-AC-9", "FR-941-AC-16")]
#[implements("FR-731-AC-3", "FR-941-AC-3")]
fn replay_steps<A: FiniteReplayEvaluator, M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    trace: &SuppliedTrace,
    formula: &Formula<'_, '_>,
) -> Result<ReplayVerdict, ReplayFault<A::Error>> {
    use fsl_eval::simulation::SubjectSystem;
    poll(formula.ledger)?;
    let initial = fsl_eval::simulation::protocol::ProtocolSystem::finite_replay_initial(
        system,
        trace.initial_state,
    );
    poll(formula.ledger)?;
    if let Some(stop) = fsl_eval::simulation::model::ModelSystem::finite_replay_stop(system.model())
    {
        return Err(ReplayFault::Accounting(stop.clone()));
    }
    let initial = initial.map_err(|refusal| match refusal {
        ProtocolRefusal::InitialStop(stop) => ReplayFault::expansion(stop, formula),
        ProtocolRefusal::Encoding(error) => ReplayFault::Identity(error),
        _ => ReplayFault::Protocol,
    })?;
    let Ok(mut state) = initial else {
        return Ok(ReplayVerdict::NoInitialState);
    };
    let key_of = |state: &_| {
        system
            .canonical_state_key(state)
            .map_err(ReplayFault::Identity)
    };
    let initial_key = key_of(&state)?;
    pay(
        formula.ledger,
        trace.steps.len(),
        trace
            .steps
            .len()
            .saturating_mul(std::mem::size_of::<ModelStep<ProtocolTransition>>()),
    )?;
    let mut steps: Vec<ModelStep<ProtocolTransition>> = Vec::with_capacity(trace.steps.len());
    for position in 0..=trace.steps.len() {
        #[cfg(feature = "test-support")]
        if position == 0 {
            let work = formula
                .ledger
                .meter()
                .consumed(filament_exact::LimitKind::WorkUnits);
            visit(Event::Expanding(work));
        }
        poll(formula.ledger)?;
        let expansion = system.successors(&state);
        poll(formula.ledger)?;
        if let Some(stop) = system.model().finite_replay_stop() {
            return Err(ReplayFault::Accounting(stop.clone()));
        }
        let expansion = expansion.map_err(|stop| ReplayFault::expansion(stop, formula))?;
        if let Some(stop) = ModelSystem::finite_replay_denial(&expansion.findings) {
            return Err(ReplayFault::Accounting(stop));
        }
        if let Some((locus, guard_of, cause)) = undefined_finding(&expansion.findings) {
            // StateKey is an Arc handle. Keep the same key as the last step.
            let state_key = steps
                .last()
                .map_or(initial_key, |step| step.post_state.clone());
            return Ok(ReplayVerdict::Undefined(Box::new(UndefinedStep {
                counterexample: behaviour(
                    trace.initial_state,
                    steps,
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
                over: copy_instance(formula.ledger, formula.instance)?,
            })));
        }
        let Some(step) = trace.steps.get(position) else {
            break;
        };
        let mut reached = None;
        for (transition, post) in expansion.successors {
            if !step.matches_transition(&transition) {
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
                    post_state: key,
                    delay: None,
                });
                state = post;
            }
            None => return stale_step(system, &state, step, position, formula),
        }
    }
    if formula.required.is_empty() {
        return Ok(ReplayVerdict::Replayed(steps.len()));
    }
    read_claim::<A, M>(system, trace, steps, initial_key, formula)
        .map(|claimed| ReplayVerdict::Claimed(Box::new(claimed)))
}

/// The bindings the claim's protocol subject is over: the model simulation
/// request of the analyze subject, and the protocol the claim names.
pub struct ReplaySubject<'a, 'b> {
    /// The checked package that owns the selected protocol.
    pub package: &'a CheckedPackage,
    /// The original model input and its native ownership authorities.
    pub input: &'b fsl_eval::simulation::model::ModelCheckInput<'a>,
    /// The caller's selected model, snapshots, initial states and universes.
    pub binding: &'b SubjectBinding<'a>,
    /// The unchanged limits selected for this finite replay.
    pub limits: &'b FiniteReplayLimits,
    /// The protocol whose transitions the supplied trace records.
    pub protocol: &'a CheckedProtocol,
}

impl<'a> ReplaySubject<'a, '_> {
    /// Build the simulation request from this subject's original input and bindings.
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
        let memory = self.memory()?;
        Ok(self.bound_subject(over, memory, self.simulation()))
    }

    #[implements("FSpec-FR-785-AC-2")]
    fn memory<S>(&self) -> Result<ResolvedMemory, ReplayFault<S>> {
        // FSpec FR-785: an analyze request's subject carries no capacity
        // binding, so a symbolic capacity is an unbounded root of every
        // subject built here.
        let capacities = Capacities::admit(self.protocol, &[]).map_err(|_| ReplayFault::Broken)?;
        if !capacities.unbound().is_empty() {
            return Err(ReplayFault::UnboundCapacity(capacities.unbound().to_vec()));
        }
        ResolvedMemory::resolve(self.protocol, &[]).map_err(|_| ReplayFault::Broken)
    }

    #[implements("FSpec-FR-785-AC-2", "FR-255-AC-70")]
    fn bound_subject(
        &self,
        over: ModelInstance,
        memory: ResolvedMemory,
        simulation: ModelSimulationRequest<'a>,
    ) -> ProtocolSubject<'a> {
        ProtocolSubject {
            model: ModelSubject {
                simulation,
                proof_bounds: Vec::new(),
            },
            protocol: self.protocol.name().to_owned(),
            over,
            roles: self.roles(),
            // No capacity binding: a symbolic capacity returned above.
            capacities: Vec::new(),
            memory,
        }
    }

    /// The instances the protocol's `over` input can be bound to.
    #[implements("FR-125-AC-13")]
    #[implements("FR-1051-AC-43")]
    #[implements("FR-255-AC-69", "FR-255-AC-70")]
    pub fn instances<S>(&self, ledger: &PlanLedger) -> Result<Vec<ModelInstance>, ReplayFault<S>> {
        #[cfg(feature = "test-support")]
        visit(Event::SourceInstances);
        pay(ledger, 0, 0)?;
        let input = self
            .protocol
            .slots()
            .scopes()
            .binders()
            .first()
            .filter(|binder| binder.node().is_none())
            .ok_or(ReplayFault::Broken)?;
        let model = admit(self.input.clone(), self.binding, self.limits, ledger)?;
        instances(&model, input.value_type(), ledger)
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
        required.sort_by_cached_key(|node| {
            (fsl_package_base::wire_id::structural_id(node.identity()), node.claim().ordinal())
        });
        Ok(required)
    }

    /// Replay `trace` with `over` bound to `instance`.
    #[implements("FR-941-AC-4", "FR-941-AC-5")]
    #[implements("FR-1051-AC-43")]
    #[implements("FR-255-AC-69", "FR-255-AC-70")]
    fn replay_over<A: FiniteReplayEvaluator>(
        &self,
        instance: ModelInstance,
        trace: &SuppliedTrace,
        ledger: &PlanLedger,
    ) -> Result<ReplayVerdict, ReplayFault<A::Error>> {
        #[cfg(feature = "test-support")]
        visit(Event::SourceReplay);
        pay(ledger, 0, 0)?;
        let memory = self.memory()?;
        let model = admit(self.input.clone(), self.binding, self.limits, ledger)?;
        let subject = self.bound_subject(
            copy_instance(ledger, &instance)?,
            memory,
            fsl_eval::simulation::model::ModelSystem::finite_replay_simulation(&model)
                .map_err(ReplayFault::policy)?,
        );
        let built = |_refusal: ProtocolRefusal| ReplayFault::Protocol;
        let live = live_instance_bound(None);
        let required = self
            .required::<A::Error>()?
            .into_iter()
            .map(RequiredClause::Source)
            .collect::<Vec<_>>();
        let formula = Formula {
            required: &required,
            instance: &instance,
            ledger,
            max_candidates: self.limits.subject.expansion.max_candidates,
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
    #[implements("FR-255-AC-70")]
    #[implements("FR-731-AC-3")]
    pub fn replay<A: FiniteReplayEvaluator>(
        &self,
        trace: &SuppliedTrace,
        ledger: &PlanLedger,
    ) -> Result<ReplayVerdict, ReplayFault<A::Error>> {
        let mut furthest = ReplayVerdict::NoInitialState;
        for instance in self.instances::<A::Error>(ledger)? {
            match self.replay_over::<A>(instance, trace, ledger)? {
                stale @ ReplayVerdict::StaleStep { .. } => retain_stale(&mut furthest, stale),
                ReplayVerdict::NoInitialState => {}
                decided @ (ReplayVerdict::Replayed(_)
                | ReplayVerdict::Undefined(_)
                | ReplayVerdict::Claimed(_)) => return Ok(decided),
            }
        }
        Ok(furthest)
    }
}

/// A refuted `finite-replay` claim settled as an EN-1 record over the
/// protocol subject: the record carries the counterexample and its replay.
#[derive(Debug)]
pub struct RefutedClaim<R> {
    /// The native record retaining the refutation and its independent replay.
    pub record: Box<R>,
    /// The replayed protocol subject's wire description, when retained.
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
        /// Matched event node and first rejected relationship, if known.
        related: Option<(String, String)>,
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

/// Why the native finite-replay evaluation could not be projected.
#[derive(Debug)]
pub enum FiniteReplayEvaluationError {
    /// The native evaluator refused without returning a protocol trace end.
    NativeReplayRefused,
}

type FiniteReplayTemporalResult = Result<
    (
        Result<TemporalOutcome, TemporalRefusal>,
        Option<(u64, UndefinedLocus)>,
    ),
    fsl_eval::simulation::ExpansionStop,
>;

/// Analyzer-owned document work injected at the finite-replay boundary.
/// Requests and results contain only protocol/replay domain types.
/// A native evaluator supplies no settlement operation or replay callback.
///
/// ```compile_fail,E0599
/// use fsl_engine_protocol::protocol_analysis::finite_replay::FiniteReplayEvaluator;
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn callback<E: FiniteReplayEvaluator>() {
///     let _ = E::settle(todo!(), todo!(), todo!(), todo!(), todo!(), || unreachable!());
/// }
/// ```
pub trait FiniteReplayEvaluator {
    /// The higher owner's unprojected native temporal evaluation.
    type Evaluation;
    /// The higher native settlement's original error.
    type Error;

    /// Evaluate through the selected owner's native engine, retaining its result.
    fn evaluate<M: MemoryModel>(
        system: &ProtocolSystem<'_, M>,
        payload: &TemporalCounterexample<ProtocolTransition>,
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
        letters: &fsl_eval::simulation::model::ClauseLetters<'_, '_>,
        ledger: &PlanLedger,
    ) -> Result<Self::Evaluation, PolicyStateError>;

    /// Project native evaluation only after the consuming letters' use check.
    /// A native replay refusal returns [`FiniteReplayEvaluationError::NativeReplayRefused`].
    fn finish_evaluation(
        evaluated: Self::Evaluation,
    ) -> Result<FiniteReplayTemporalResult, FiniteReplayEvaluationError>;
}

/// Admitted package facts and replay supply retained by a finite-replay item.
pub struct PackageFiniteReplay<'a, 'b> {
    /// The retained admitted facts and original native-join ledger.
    pub package: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    /// The caller's model, initial-state and document provisions.
    pub binding: &'b SubjectBinding<'a>,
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

impl<'a> PackageFiniteReplay<'a, '_> {
    /// Build the simulation request using the admitted package's original input.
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
        input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
        form: &fsl_package::protocol_view::ProtocolExecutionView<'a>,
    ) -> Result<Vec<RequiredClause<'a>>, ReplayFault<S>> {
        use super::required_clause::{package_required_clauses, RequiredRefusal, RequirementOrder};
        let required = package_required_clauses(input, form, RequirementOrder::Canonical)
            .map_err(|refusal| match refusal {
                RequiredRefusal::Broken => ReplayFault::Broken,
                RequiredRefusal::Unavailable(error) => ReplayFault::RequirementProvenance(error),
                RequiredRefusal::AmbiguousOwner => ReplayFault::AmbiguousRequirementOwner,
                RequiredRefusal::Native(error) => ReplayFault::RequirementPreparation(error),
                RequiredRefusal::Form(form) => ReplayFault::PackageClause(form),
            })?;
        let mut clauses = Vec::new();
        clauses.try_reserve_exact(required.len()).map_err(|_| {
            ReplayFault::RequirementPreparation(super::recording::recording_value_allocation(
                required.len().saturating_mul(core::mem::size_of::<RequiredClause<'_>>()),
            ))
        })?;
        clauses.extend(required.into_iter().map(|required| RequiredClause::Package {
            clause: required.clause,
            occurrence: required.occurrence,
        }));
        Ok(clauses)
    }
}

/// Replay a supplied trace over admitted package facts, keeping analyzer
/// document construction behind `materializer`.
#[implements("FR-205-AC-1", "FR-941-AC-4", "FR-941-AC-5", "FR-850-AC-2")]
pub struct PackageReplayFinding<'a> {
    /// Native replay finding for the selected protocol instance.
    pub verdict: ReplayVerdict,
    /// Original selected native instance, when a finding used one.
    pub subject: Option<ProtocolSubject<'a>>,
    /// Required clauses in canonical structural-key and occurrence order.
    pub required: Vec<RequiredClause<'a>>,
}

/// Evaluate a package trace and return raw native evidence for its owner.
#[implements("FR-941-AC-4", "FR-941-AC-5", "FR-1051-AC-43")]
#[implements("FR-255-AC-69", "FR-255-AC-70")]
#[implements("FR-731-AC-3")]
pub fn package_replay_trace<'a, A: FiniteReplayEvaluator>(
    run: &PackageFiniteReplay<'a, '_>,
    protocol: &str,
    trace: &SuppliedTrace,
    ledger: &PlanLedger,
) -> Result<PackageReplayFinding<'a>, ReplayFault<A::Error>> {
    #[cfg(feature = "test-support")]
    visit(Event::PackageInstances);
    pay(ledger, 0, 0)?;
    let input = run.package.input();
    let binding = run.binding;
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
    let instances = {
        let model = admit(input.clone(), binding, limits, ledger)?;
        instances(&model, &program.over_type, ledger)?
    };
    if instances.is_empty() {
        return Ok(PackageReplayFinding {
            verdict: ReplayVerdict::NoInitialState,
            subject: None,
            required: Vec::new(),
        });
    }
    let required = PackageFiniteReplay::required::<A::Error>(&input, &program.form)?;
    #[cfg(feature = "test-support")]
    package_selection_probe::selected(&required);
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
    let mut furthest = ReplayVerdict::NoInitialState;
    for instance in instances {
        #[cfg(feature = "test-support")]
        visit(Event::PackageReplay);
        pay(ledger, 0, 0)?;
        let model = admit(input.clone(), binding, limits, ledger)?;
        let subject = ProtocolSubject {
            model: ModelSubject {
                simulation: fsl_eval::simulation::model::ModelSystem::finite_replay_simulation(
                    &model,
                )
                .map_err(ReplayFault::policy)?,
                proof_bounds: Vec::new(),
            },
            protocol: protocol.to_owned(),
            over: copy_instance(ledger, &instance)?,
            roles: roles.clone(),
            capacities: Vec::new(),
            memory: memory.clone(),
        };
        let formula = Formula {
            required: &required,
            instance: &instance,
            ledger,
            max_candidates: limits.subject.expansion.max_candidates,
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
            stale @ ReplayVerdict::StaleStep { .. } => retain_stale(&mut furthest, stale),
            ReplayVerdict::NoInitialState => {}
            verdict => {
                return Ok(PackageReplayFinding {
                    verdict,
                    subject: Some(subject),
                    required,
                })
            }
        }
    }
    Ok(PackageReplayFinding {
        verdict: furthest,
        subject: None,
        required,
    })
}
