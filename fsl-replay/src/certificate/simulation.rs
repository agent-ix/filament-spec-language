// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-149 (ADR-020 CT-1 to CT-3, ADR-018 PC-2, PC-5, ADR-029 CB-2): the
//! simulation certificate EN-1 returns with a holding refinement safety half,
//! and [`check_simulation_certificate`], the core's checker of it.
//!
//! The checker reads nothing from the engine but the certificate. It
//! re-opens the refinement's two `ModelSystem`s with [`open_systems`], runs
//! [`check_initial`] on every concrete initial state, recomputes the concrete
//! successors of every position and runs [`check_step`] on every one of them.
//! It applies its rules in this order and rejects at the first failing
//! position in index order:
//!
//! 1. identity: a certificate that names another refinement than the claim's
//!    (the request's `refinement`) is refused `stale_dependency`/`content-mismatch`
//!    ([`SimulationRefusal::Undeclared`]);
//! 2. `Malformed`, before any recomputation: the lists do not match in
//!    length, or a position has no state because no initial state and no
//!    earlier edge reaches it;
//! 3. `InitialMismatch`: an initial state does not pass with the listed
//!    position;
//! 4. per position: `BadState` (a contract of the concrete model is
//!    undecided, so its successors are not known), `SuccessorsDiffer`, then
//!    per edge `StepFails` and `PostDiffers`.
//!
//! The positions count against `max_states` and the edges against
//! `max_transitions`, and a `check_step` that a budget stops ends the check
//! `Stopped`, never `Rejected`.
//!
//! Identity of the packages and the obligation is FR-144's, which refuses a
//! certificate before this checker runs; the checker reads the refinement
//! node only, so the certificate carries the refinement's declared name and
//! no package or obligation identity yet. A position carries the key of its
//! `HistoryValues` (FR-138), so product states that differ only in history
//! are different positions. The `UndefinedEvaluation`
//! verdict writes its `where` and `cause` as kinds only; FR-127's full
//! encoding of them is remaining work on QSL-549.

use filament_checked::model::refinement::CheckedRefinement;
use filament_exact::{Cancel, LimitKind};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_eval::simulation::model::{
    check_model_bounds, ClauseOutcome, ModelFinding, ModelSimState, ModelSystem,
};
use fsl_eval::simulation::StateKey;
use fsl_eval::simulation::{TransitionSystem, BOUND_POSITIONS};
use fsl_eval::temporal::UndefinedCause;
use fsl_package::CheckedPackage;
use ix_trace_rs::implements;
use serde::{Serialize, Serializer};

use crate::certificate::check::{
    expansion_halt, finish, poll, stopped, widen, Budgets, Checker, Halt, Step,
};
use crate::certificate::closure::{CertificateRejection, ClosureRefusal, TemporalCertificateCheck};
use crate::certificate::subject::{CheckedSubject, SubjectPackage};
use crate::certificate::{CertificateLocus, CertificateRule};
use crate::model_check::counterexample::{UndefinedEvaluation, UndefinedLocus};
use crate::model_check::limits::{ModelCheckLimit, ModelCheckLimits};
use crate::refinement::failure::{StepVerdict, Taken, Undetermined};
use crate::refinement::map::EvalFailure;
use crate::refinement::package::PackageRefinement;
use crate::refinement::vocabulary::SubjectRefusal;
use crate::refinement::{
    check_initial, check_step_for_model, open_systems, ConcreteStep, RefinementPosition,
    RefinementSystems,
};
use crate::{RefinementFailure, StepRejection};

/// One position of a simulation certificate: a product state EN-1 stored.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertifiedPosition {
    /// The concrete state's canonical key.
    pub concrete: StateKey,
    /// The refinement's history values at it, as their typed canonical key
    /// (FSpec FR-378's encoding): two positions with one concrete state and
    /// different history are different positions.
    pub history: Vec<u8>,
    /// The abstract states it stands for, as canonical keys, in the order
    /// `check_step` gives them.
    pub abstract_states: Vec<StateKey>,
    /// The timed abstract clock-block keys, one per candidate and in the
    /// same order; absent for an untimed abstract model.
    pub candidate_blocks: Option<Vec<StateKey>>,
    /// Physical clock block ordinal for each abstract candidate ordinal.
    /// Multiple candidates may alias only when the checked zone proves the
    /// corresponding clock valuations equal.
    pub candidate_clock_blocks: Option<Vec<usize>>,
}

impl CertifiedPosition {
    /// Number of distinct physical clock blocks in this position.
    pub fn candidate_clock_block_count(&self) -> usize {
        self.candidate_clock_blocks
            .as_ref()
            .and_then(|blocks| blocks.iter().copied().max())
            .map_or(0, |last| last + 1)
    }
}

/// Whether the listed position `listed` is `position`: its concrete
/// state's key, its history key and its abstract states' keys, in
/// order (FR-149, and FR-245's refinement form).
pub(crate) fn position_matches(
    concrete: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    listed: &CertifiedPosition,
    position: &RefinementPosition,
) -> Result<bool, fsl_eval::simulation::EncodingRefusal> {
    let (bytes, _) = concrete.state_key_of(&position.concrete)?;
    let state = StateKey::from_canonical_bytes(bytes);
    if listed.concrete != state {
        return Ok(false);
    }
    if listed.history != position.history.key(concrete)? {
        return Ok(false);
    }
    if listed
        .candidate_clock_blocks
        .as_ref()
        .is_some_and(|blocks| blocks != &position.candidate_clock_blocks)
    {
        return Ok(false);
    }
    let mut keys = Vec::with_capacity(position.abstract_states.len());
    for candidate in &position.abstract_states {
        let (bytes, _) = abstract_system.state_key_of(candidate)?;
        keys.push(StateKey::from_canonical_bytes(bytes));
    }
    Ok(listed.abstract_states == keys)
}

/// One edge a simulation certificate retains.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertifiedEdge {
    /// The concrete transition; `None` is the terminal stutter step of a
    /// state with no successor (ADR-018 SM-4).
    pub transition: Option<ModelTransition>,
    /// The index of the post position in `positions`.
    pub post: u64,
    /// What `check_step` returned for the edge.
    pub taken: Taken,
}

/// FR-149's simulation certificate of one refinement item.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SimulationCertificate {
    /// The refinement's declared name.
    pub refinement: String,
    /// Every stored product position, in the order EN-1 stored them.
    pub positions: Vec<CertifiedPosition>,
    /// The position of each concrete initial state, in the order of the
    /// subject's initial states.
    pub initial: Vec<u64>,
    /// The edges out of each position, in FR-120's canonical order.
    pub successors: Vec<Vec<CertifiedEdge>>,
}

/// The limit an incomplete evaluation ran out of.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IncompleteLimit {
    /// The evaluation meter's work units.
    EvaluationMeter,
    /// Another counter of the evaluation's scalar limits.
    Counter(LimitKind),
}

impl IncompleteLimit {
    fn of(limit: LimitKind) -> Self {
        match limit {
            LimitKind::WorkUnits => Self::EvaluationMeter,
            other => Self::Counter(other),
        }
    }

    /// The limit's FR-126 spelling; another counter keeps its member name.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::EvaluationMeter => ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::WorkUnits,
            }
            .as_str(),
            Self::Counter(kind) => kind.as_str(),
        }
    }
}

/// The evaluation outcome that left a read undetermined (FR-149 Outputs).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EvaluationOutcome {
    /// A row or contract was refused, or could not be decided.
    Refused,
    /// An evaluation ran out of a limit.
    Incomplete(IncompleteLimit),
}

impl EvaluationOutcome {
    /// The outcome of `cause`: a mapping read's evaluation, or a successor
    /// set that could not be decided.
    pub(crate) fn of_undetermined(cause: &Undetermined) -> Self {
        match cause {
            Undetermined::Mapping(mapping) => Self::of_mapping(&mapping.cause),
            Undetermined::UndecidedSuccessor
            | Undetermined::ProtocolAssumptionNotEstablished(_) => Self::Refused,
        }
    }

    /// The outcome of a mapping read's `cause`.
    fn of_mapping(cause: &EvalFailure) -> Self {
        match cause {
            EvalFailure::Evaluation(outcome) => Self::of_clause(outcome),
            EvalFailure::UnmappedType(_) | EvalFailure::OutOfType => Self::Refused,
        }
    }

    /// The outcome of a contract clause's evaluation.
    fn of_clause(outcome: &ClauseOutcome) -> Self {
        match outcome {
            ClauseOutcome::Incomplete(incomplete) => {
                Self::Incomplete(IncompleteLimit::of(incomplete.limit_kind))
            }
            _ => Self::Refused,
        }
    }

    /// The accounting counter an incomplete evaluation exhausted.
    pub fn meter_counter(self) -> Option<LimitKind> {
        match self {
            Self::Incomplete(IncompleteLimit::EvaluationMeter) => Some(LimitKind::WorkUnits),
            Self::Incomplete(IncompleteLimit::Counter(counter)) => Some(counter),
            Self::Refused => None,
        }
    }
}

/// What `check_step` gave an edge it did not pass: FR-149's locus
/// `verdict` for `StepFails`.
#[derive(Debug)]
pub enum FailedStep {
    /// The refinement does not hold at the edge.
    Fails(RefinementFailure),
    /// This concrete transition has no matching abstract transition.
    NoAbstractMatch {
        /// The concrete successor position.
        position: u64,
        /// The exact concrete transition left unmatched.
        transition: ModelTransition,
    },
    /// A mapping row or step-row argument evaluated undefined.
    Undefined(Box<UndefinedEvaluation>),
    /// The check could not decide.
    Undetermined(UndeterminedStep),
}

/// An `Undetermined` verdict with the evaluation outcome that caused it. The
/// outcome is derived from the cause, so the pair is always one the checker
/// can produce.
#[derive(Debug)]
pub struct UndeterminedStep {
    cause: Undetermined,
    evaluation: EvaluationOutcome,
}

impl UndeterminedStep {
    /// The step of `cause`.
    pub fn new(cause: Undetermined) -> Self {
        let evaluation = EvaluationOutcome::of_undetermined(&cause);
        Self { cause, evaluation }
    }

    /// FR-141's cause.
    pub fn cause(&self) -> &Undetermined {
        &self.cause
    }

    /// The evaluation outcome that caused it.
    pub fn evaluation(&self) -> EvaluationOutcome {
        self.evaluation
    }
}

impl FailedStep {
    /// The rejection verdict of what `check_step` gave an edge over the
    /// concrete `transition`, `None` for the stutter step. No verdict is a
    /// rejection for `Passes`, `Stopped` or `Fault`, nor for an unmatched step
    /// that names no transition.
    #[implements("FR-149-AC-3", "FR-245-AC-8")]
    pub(crate) fn of(verdict: StepVerdict, transition: Option<&ModelTransition>) -> Option<Self> {
        Some(match verdict {
            StepVerdict::Fails(failure) => match *failure {
                RefinementFailure::NoAbstractMatch { position } => Self::NoAbstractMatch {
                    position,
                    transition: transition?.clone(),
                },
                failure => Self::Fails(failure),
            },
            StepVerdict::Undefined(evaluation) => Self::Undefined(evaluation),
            StepVerdict::Undetermined(undetermined) => {
                Self::Undetermined(UndeterminedStep::new(undetermined))
            }
            StepVerdict::ProtocolContractUndetermined { .. } => {
                Self::Undetermined(UndeterminedStep::new(Undetermined::UndecidedSuccessor))
            }
            StepVerdict::Passes { .. }
            | StepVerdict::Stopped(_)
            | StepVerdict::Fault(_)
            | StepVerdict::NativeConstruction(_) => {
                return None;
            }
        })
    }

    /// The verdict as the locus writes it (FR-149 "Wire form").
    #[implements("FR-149-AC-8")]
    fn wire(&self) -> Result<serde_json::Value, VerdictWireError> {
        use serde_json::json;
        let decimal = |value: u64| value.to_string();
        Ok(match self {
            Self::Fails(RefinementFailure::InitialNotAbstract { initial }) => {
                json!({"kind": "InitialNotAbstract", "initial": initial.to_string()})
            }
            Self::Fails(RefinementFailure::StutterChanged { position }) => {
                json!({"kind": "StutterChanged", "position": decimal(*position)})
            }
            Self::Fails(RefinementFailure::AbstractStepRejected {
                position,
                transition,
                cause,
            }) => json!({
                "kind": "AbstractStepRejected",
                "position": decimal(*position),
                "transition": transition_wire(transition)?,
                "cause": match cause {
                    StepRejection::Precondition { clause } => {
                        json!({"kind": "Precondition", "clause": clause})
                    }
                    StepRejection::Frame { code } => {
                        json!({"kind": "Frame", "code": code.to_string()})
                    }
                    StepRejection::Postcondition => json!({"kind": "Postcondition"}),
                },
            }),
            Self::Fails(RefinementFailure::NoAbstractMatch { .. }) => {
                return Err(VerdictWireError::UnmatchedStep);
            }
            Self::NoAbstractMatch {
                position,
                transition,
            } => json!({
                "kind": "NoAbstractMatch",
                "position": decimal(*position),
                "transition": transition_wire(transition)?,
            }),
            Self::Fails(RefinementFailure::AbstractClockGuard {
                position,
                operation,
            }) => json!({
                "kind": "AbstractClockGuard",
                "position": decimal(*position),
                "operation": operation,
            }),
            Self::Fails(RefinementFailure::AbstractTimeInvariant { position, model }) => json!({
                "kind": "AbstractTimeInvariant",
                "position": decimal(*position),
                "model": model,
            }),
            // `check_step` never returns this form; the engine writes it.
            Self::Fails(RefinementFailure::Undefined { position, .. }) => {
                json!({"kind": "Undefined", "position": decimal(*position)})
            }
            Self::Fails(RefinementFailure::UndefinedContract { position, .. }) => {
                json!({"kind": "UndefinedContract", "position": decimal(*position)})
            }
            // The liveness half has no certificate, so no step check writes
            // these.
            Self::Fails(
                RefinementFailure::Divergence { .. }
                | RefinementFailure::AbstractUnfair { .. }
                | RefinementFailure::HiddenUnfair { .. }
                | RefinementFailure::RefusalNotPermitted { .. }
                | RefinementFailure::TerminalSuccessMismatch { .. },
            ) => return Err(VerdictWireError::NotSafetyKind),
            Self::Undefined(evaluation) => json!({
                "kind": "UndefinedEvaluation",
                "where": {
                    "position": decimal(evaluation.site.position),
                    "state_key": crate::shared_wire::StateLocus::from(&evaluation.site.state_key),
                    "locus": locus_kind(&evaluation.site.locus)?,
                },
                "cause": undefined_cause_kind(&evaluation.cause),
            }),
            Self::Undetermined(UndeterminedStep { cause, evaluation }) => json!({
                "kind": "Undetermined",
                "cause": match cause {
                    Undetermined::Mapping(_) => "MappingUndetermined",
                    Undetermined::UndecidedSuccessor => "UndecidedSuccessor",
                    Undetermined::ProtocolAssumptionNotEstablished(_) => {
                        "ProtocolAssumptionNotEstablished"
                    }
                },
                "evaluation": match evaluation {
                    EvaluationOutcome::Refused => json!({"outcome": "refused"}),
                    EvaluationOutcome::Incomplete(limit) => {
                        json!({"outcome": "incomplete", "limit": limit.as_str()})
                    }
                },
            }),
        })
    }
}

/// Why a refinement verdict has no wire form.
#[derive(Debug, thiserror::Error)]
pub(crate) enum VerdictWireError {
    /// An unmatched abstract step carries no concrete transition.
    #[error("an unmatched abstract step must name its concrete transition")]
    UnmatchedStep,
    /// A step check failed with a kind other than a safety kind.
    #[error("a step check fails with a safety kind")]
    NotSafetyKind,
    /// A probabilistic locus in a refinement verdict.
    #[error("fraction-value belongs to probabilistic evidence")]
    FractionValueLocus,
    /// The transition identity does not spell.
    #[error("{0}")]
    Transition(crate::CounterexampleWireError),
}

impl Serialize for FailedStep {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.wire()
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}

/// FSpec FR-364's encoding of a transition identity, written as FR-120 writes
/// every transition.
#[implements("FR-120-AC-40")]
fn transition_wire(transition: &ModelTransition) -> Result<serde_json::Value, VerdictWireError> {
    crate::task_source_transition_wire(transition).map_err(VerdictWireError::Transition)
}

/// The kind of expression an undefined evaluation names.
fn locus_kind(locus: &UndefinedLocus) -> Result<&'static str, VerdictWireError> {
    Ok(match locus {
        UndefinedLocus::FractionValue => {
            return Err(VerdictWireError::FractionValueLocus);
        }
        UndefinedLocus::Atom(_) => "atom",
        UndefinedLocus::Activation => "activation",
        UndefinedLocus::Capture(_) => "capture",
        UndefinedLocus::Contract(_) => "contract",
        UndefinedLocus::Terminal(_) => "terminal",
        UndefinedLocus::Constraint(_) => "constraint",
        UndefinedLocus::Invariant(_) => "invariant",
        UndefinedLocus::Protocol(_) => "protocol",
        UndefinedLocus::Mapping(_) => "mapping",
        UndefinedLocus::ClaimPredicate(_) => "claim-predicate",
    })
}

/// The kind of the undefined value's cause.
fn undefined_cause_kind(cause: &UndefinedCause) -> &'static str {
    match cause {
        UndefinedCause::Kernel(_) => "kernel",
        UndefinedCause::Family(_) => "family",
        UndefinedCause::InsufficientData(_) => "insufficient-data",
    }
}

/// What [`check_simulation_certificate`] checks: the concrete subject, whose
/// package declares the refinement the certificate names. The checker opens
/// the refinement and both subjects from that package itself, never from
/// objects the producer built (FR-1051 "No producer objects").
pub struct SimulationCertificateRequest<'a> {
    /// The concrete subject, under the meter the check evaluates each clause
    /// with. Its package (source or admitted) holds the refinement and the
    /// abstract model; the checker reads the subject's model input from
    /// that package itself (FR-1051 "No producer objects").
    pub concrete: CheckedSubject<'a>,
    /// The name of the refinement the claim being settled declares. The
    /// certificate must name it: a valid certificate of another declared
    /// refinement settles nothing for this claim. Checker data, not a
    /// producer object.
    pub refinement: String,
    /// The abstract subject's initial states: its FR-106 snapshots, or the
    /// mapping's image of the concrete initial states.
    pub abstract_initial: crate::refinement::AbstractInitial,
}

/// Why [`check_simulation_certificate`] checked nothing: the request, not
/// the certificate's rules, is at fault.
#[derive(Debug, thiserror::Error)]
pub enum SimulationRefusal {
    /// The certificate names another refinement than the claim's: the
    /// checker settles a claim only by that claim's own refinement.
    #[error(
        "stale_dependency/content-mismatch: the certificate names refinement {certificate}, the claim's is {declared}"
    )]
    Undeclared {
        /// The refinement the certificate names.
        certificate: String,
        /// The refinement the claim declares: one name.
        declared: String,
    },
    /// A subject did not open, the subject has no initial state, a state
    /// has no canonical encoding, or an invariant broke.
    #[error(transparent)]
    Subject(#[from] ClosureRefusal),
}

/// The refinement the checked package declares under `name`, and the world
/// that holds its abstract model.
pub(crate) enum Declared<'a> {
    Source(
        &'a CheckedPackage,
        fsl_semantics::source::SourceRefinement<'a>,
    ),
    Package(&'a PackageModelInput<'a>, Box<PackageRefinement<'a>>),
}

/// The refinement of `package` named `name`, or `None`.
#[implements("FR-149-AC-12", "FR-145-AC-1")]
pub(crate) fn find_declared<'a>(package: &SubjectPackage<'a>, name: &str) -> Option<Declared<'a>> {
    use filament_contract_model::CheckedTerm;
    use fsl_package::AnalysisView;
    let owner = match *package {
        SubjectPackage::Source { package, .. } => {
            let graph = package.checker_record();
            return graph
                .checked()
                .refinements()
                .iter()
                .zip(graph.refinement_facts())
                .find(|(declared, _)| declared.name() == name)
                .map(|(found, facts)| {
                    Declared::Source(
                        package,
                        fsl_semantics::source::SourceRefinement::new(found, facts),
                    )
                });
        }
        SubjectPackage::Package(owner) => owner,
    };
    let bare = owner.package();
    let package = bare.package();
    package.resolved_graph().nodes.iter().find_map(|node| {
        let Some(CheckedTerm::Refinement { name: row, .. }) = package.term(&node.node_id) else {
            return None;
        };
        let row: &str = row;
        if row != name {
            return None;
        }
        AnalysisView::refinement(bare, &node.node_id)
            .ok()
            .and_then(|view| {
                PackageRefinement::read(
                    view,
                    bare,
                    owner,
                    crate::refinement::package::OpenArgumentRows::Refuse,
                )
                .ok()
            })
            .map(|refinement| Declared::Package(owner, Box::new(refinement)))
    })
}

/// FR-149: check `certificate` for `request`'s refinement under `limits` and
/// the concrete subject's own evaluation meter and candidate bound, polling
/// `cancel` at every position and edge.
///
/// # Errors
///
/// [`SimulationRefusal`] when the checked package does not declare the
/// refinement the certificate names, a subject does not open, a root is
/// unbounded, or the concrete subject has no initial state. A refusal is
/// never an acceptance.
#[implements("FR-149-AC-1")]
pub fn check_simulation_certificate(
    request: &SimulationCertificateRequest<'_>,
    certificate: &SimulationCertificate,
    limits: &ModelCheckLimits,
    cancel: &Cancel,
) -> Result<TemporalCertificateCheck, SimulationRefusal> {
    if certificate.refinement != request.refinement {
        return Err(SimulationRefusal::Undeclared {
            certificate: certificate.refinement.clone(),
            declared: request.refinement.clone(),
        });
    }
    let found = find_declared(&request.concrete.package, &request.refinement)
        .ok_or_else(|| Checker::Simulation.fault("the-claimed-refinement-is-declared"))?;
    let (declared, world): (&dyn crate::RefinementRead, &dyn crate::RefinementWorld) = match &found
    {
        Declared::Source(package, refinement) => (refinement, *package),
        Declared::Package(owner, refinement) => (refinement.as_ref(), *owner),
    };
    let concrete_request = request.concrete.simulation();
    let budgets = Budgets::of(&concrete_request);
    let RefinementSystems {
        concrete,
        abstract_system,
        ..
    } = open_systems(
        declared,
        &concrete_request,
        world,
        request.abstract_initial.clone(),
    )
    .map_err(|refusal| match refusal {
        SubjectRefusal::Admission(failure) => ClosureRefusal::Admission(failure),
        SubjectRefusal::ProtocolSubject => ClosureRefusal::ProtocolRefinement,
        SubjectRefusal::NoModels | SubjectRefusal::NoUniverse => {
            Checker::Simulation.fault("the-subjects-of-a-refinement-open")
        }
        SubjectRefusal::ProtocolAbstractSide => ClosureRefusal::ProtocolAbstractSide,
        SubjectRefusal::Stopped(_) | SubjectRefusal::InitialStateLimit(_) => {
            Checker::Simulation.fault("the-abstract-initial-states-build-within-the-check-budget")
        }
        SubjectRefusal::InitialEncoding => ClosureRefusal::Encoding,
        SubjectRefusal::InitialConstruction(_) => {
            Checker::Simulation.fault("the-concrete-initial-state-construction-is-typed")
        }
    })?;
    for system in [&concrete, &abstract_system] {
        check_model_bounds(system, BOUND_POSITIONS).map_err(ClosureRefusal::from_not_simulated)?;
    }
    if concrete
        .initial_states()
        .map_err(|stop| {
            ClosureRefusal::from_not_simulated(
                fsl_eval::simulation::NotSimulated::native_construction(stop),
            )
        })?
        .is_empty()
    {
        return Err(ClosureRefusal::NoInitialState.into());
    }
    let mut run = Run {
        refinement: declared,
        concrete: &concrete,
        abstract_system: &abstract_system,
        certificate,
        limits,
        cancel,
        budgets,
        known: vec![None; certificate.positions.len()],
        edges: 0,
    };
    Ok(finish(run.run())?)
}

/// A position the check has reached: the concrete state that stands for it,
/// and the position the first passing check gave it.
#[derive(Clone)]
struct Known {
    state: ModelSimState,
    position: RefinementPosition,
}

struct Run<'r, 'a> {
    refinement: &'r dyn crate::refinement::RefinementRead,
    concrete: &'r ModelSystem<'a>,
    abstract_system: &'r ModelSystem<'a>,
    certificate: &'r SimulationCertificate,
    limits: &'r ModelCheckLimits,
    cancel: &'r Cancel,
    budgets: Budgets,
    /// Each position's state, once an initial state or an edge reaches it.
    known: Vec<Option<Known>>,
    /// The edges checked so far.
    edges: usize,
}

impl Run<'_, '_> {
    fn reject(
        rule: CertificateRule,
        position: u64,
        edge: Option<u64>,
        verdict: Option<Box<FailedStep>>,
    ) -> Halt {
        Halt::Check(Box::new(TemporalCertificateCheck::Rejected(
            CertificateRejection {
                rule,
                at: CertificateLocus::SimulationStep {
                    position,
                    edge,
                    verdict,
                },
            },
        )))
    }

    fn fault(invariant: &'static str) -> Halt {
        Halt::Refusal(Box::new(Checker::Simulation.fault(invariant)))
    }

    fn poll(&self) -> Step<()> {
        poll(self.cancel)
    }

    /// The stop of a verdict, or a `BadState` finding, that only ran out of
    /// the evaluation meter (PC-2: a certificate is rejected only when the
    /// checker found it wrong).
    fn meter_stop(&self, counter: LimitKind) -> Halt {
        stopped(
            ModelCheckLimit::EvaluationMeter { counter },
            crate::meter_bound(&self.concrete.meter(), counter),
        )
    }

    /// The counter `undetermined` exhausted, if its evaluation stopped.
    fn meter_counter(undetermined: &Undetermined) -> Option<LimitKind> {
        EvaluationOutcome::of_undetermined(undetermined).meter_counter()
    }

    fn encoding<T>(result: Result<T, fsl_eval::simulation::EncodingRefusal>) -> Step<T> {
        result.map_err(Halt::from)
    }

    /// Whether the certificate's position `listed` is `position`.
    fn matches(&self, listed: &CertifiedPosition, position: &RefinementPosition) -> Step<bool> {
        Self::encoding(position_matches(
            self.concrete,
            self.abstract_system,
            listed,
            position,
        ))
    }

    fn run(&mut self) -> Step<()> {
        self.poll()?;
        let certificate = self.certificate;
        let positions = widen(certificate.positions.len());
        if certificate.successors.len() != certificate.positions.len() {
            return Err(Self::reject(
                CertificateRule::Malformed,
                widen(
                    certificate
                        .successors
                        .len()
                        .min(certificate.positions.len()),
                ),
                None,
                None,
            ));
        }
        if certificate.initial.len()
            != self
                .concrete
                .initial_states()
                .map_err(|stop| expansion_halt(&stop, self.budgets, Checker::Simulation))?
                .len()
        {
            return Err(Self::reject(
                CertificateRule::Malformed,
                widen(certificate.initial.len()),
                None,
                None,
            ));
        }
        self.reached()?;
        if certificate.positions.len() > self.limits.limits.max_states {
            return Err(stopped(
                ModelCheckLimit::MaxStates,
                widen(self.limits.limits.max_states),
            ));
        }
        self.initial()?;
        for at in 0..positions {
            self.poll()?;
            self.position(at)?;
        }
        Ok(())
    }

    /// `Malformed`, at the first position that no initial state reaches and
    /// no edge listed at a lower-indexed position reaches.
    fn reached(&self) -> Step<()> {
        let mut reached = vec![false; self.certificate.positions.len()];
        for &position in &self.certificate.initial {
            if let Some(slot) = usize::try_from(position)
                .ok()
                .and_then(|at| reached.get_mut(at))
            {
                *slot = true;
            }
        }
        for (at, edges) in self.certificate.successors.iter().enumerate() {
            if !reached[at] {
                return Err(Self::reject(
                    CertificateRule::Malformed,
                    widen(at),
                    None,
                    None,
                ));
            }
            for edge in edges {
                let later = usize::try_from(edge.post)
                    .ok()
                    .filter(|post| *post > at)
                    .and_then(|post| reached.get_mut(post));
                if let Some(slot) = later {
                    *slot = true;
                }
            }
        }
        Ok(())
    }

    /// `InitialMismatch`: each concrete initial state passes `check_initial`
    /// with the position the certificate lists for it.
    fn initial(&mut self) -> Step<()> {
        let initial = self
            .concrete
            .initial_states()
            .map_err(|stop| expansion_halt(&stop, self.budgets, Checker::Simulation))?
            .to_vec();
        for (index, state) in initial.iter().enumerate() {
            self.poll()?;
            let Some(&listed) = self.certificate.initial.get(index) else {
                return Err(Self::fault("every-initial-state-lists-a-position"));
            };
            let mismatch = || Self::reject(CertificateRule::InitialMismatch, listed, None, None);
            let verdict = check_initial(
                self.refinement,
                self.concrete,
                self.abstract_system,
                index,
                state.state(),
            );
            let StepVerdict::Passes { post, .. } = verdict else {
                return Err(self.unsound(&verdict, mismatch()));
            };
            let slot = usize::try_from(listed)
                .ok()
                .and_then(|at| self.certificate.positions.get(at).map(|entry| (at, entry)));
            let Some((at, entry)) = slot else {
                return Err(mismatch());
            };
            if !self.matches(entry, &post)? {
                return Err(mismatch());
            }
            self.known[at].get_or_insert(Known {
                state: state.clone(),
                position: *post,
            });
        }
        Ok(())
    }

    /// The end of a check that did not pass: a stop, a fault or a meter that
    /// ran out ends the check as itself, any other verdict is `otherwise`.
    fn unsound(&self, verdict: &StepVerdict, otherwise: Halt) -> Halt {
        match verdict {
            StepVerdict::NativeConstruction(stop) => {
                expansion_halt(stop, self.budgets, Checker::Simulation)
            }
            StepVerdict::Stopped(reached) => stopped(reached.limit, reached.value),
            StepVerdict::Fault(_) => Self::fault("refinement-step"),
            StepVerdict::Undetermined(undetermined) => Self::meter_counter(undetermined)
                .map_or(otherwise, |counter| self.meter_stop(counter)),
            _ => otherwise,
        }
    }

    /// The checks of position `at`: its successors, then each edge.
    fn position(&mut self, at: u64) -> Step<()> {
        let index = usize::try_from(at).map_err(|_| Self::fault("a-position-indexes"))?;
        let Some(known) = self.known.get(index).cloned().flatten() else {
            return Err(Self::fault("a-reached-position-has-a-state"));
        };
        let expansion = self
            .concrete
            .successors(&known.state)
            .map_err(|stop| expansion_halt(&stop, self.budgets, Checker::Simulation))?;
        // FR-120 turns an incomplete clause set into an expansion stop, so a
        // contract finding never carries an incomplete evaluation: any one
        // leaves the successors unknown.
        if expansion
            .findings
            .iter()
            .any(|finding| matches!(finding, ModelFinding::ContractUndetermined { .. }))
        {
            return Err(Self::reject(CertificateRule::BadState, at, None, None));
        }
        let mut computed = Vec::with_capacity(expansion.successors.len());
        for (transition, state) in expansion.successors {
            let order = Self::encoding(self.concrete.transition_key(&transition))?;
            let (key, _) = Self::encoding(self.concrete.state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            ))?;
            computed.push((order, key, Some(transition), state));
        }
        computed.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
        if computed.is_empty() {
            // ADR-018 SM-4: a terminal state repeats forever, one stutter
            // step that is no model step.
            computed.push((Vec::new(), Vec::new(), None, known.state.clone()));
        }
        let listed = self
            .certificate
            .successors
            .get(index)
            .ok_or_else(|| Self::fault("every-position-lists-its-edges"))?;
        let same = listed.len() == computed.len()
            && listed
                .iter()
                .zip(&computed)
                .all(|(edge, (_, _, transition, _))| edge.transition == *transition);
        if !same {
            return Err(Self::reject(
                CertificateRule::SuccessorsDiffer,
                at,
                None,
                None,
            ));
        }
        for (number, (edge, (_, _, transition, state))) in listed.iter().zip(&computed).enumerate()
        {
            self.poll()?;
            if self.edges >= self.limits.limits.max_transitions {
                return Err(stopped(
                    ModelCheckLimit::MaxTransitions,
                    widen(self.limits.limits.max_transitions),
                ));
            }
            self.edges = self.edges.saturating_add(1);
            let number = widen(number);
            let verdict = check_step_for_model(
                self.refinement,
                self.concrete,
                self.abstract_system,
                &known.position,
                &ConcreteStep {
                    position: edge.post,
                    transition: transition.as_ref(),
                    post: state,
                },
            )
            .verdict;
            let failed = |verdict| {
                Self::reject(
                    CertificateRule::StepFails,
                    at,
                    Some(number),
                    Some(Box::new(verdict)),
                )
            };
            let (post, taken) = match verdict {
                StepVerdict::Passes { post, taken } => (post, taken),
                StepVerdict::NativeConstruction(stop) => {
                    return Err(expansion_halt(&stop, self.budgets, Checker::Simulation))
                }
                StepVerdict::Stopped(reached) => return Err(stopped(reached.limit, reached.value)),
                StepVerdict::Fault(_) => return Err(Self::fault("refinement-step")),
                failure => {
                    if let StepVerdict::Undetermined(undetermined) = &failure {
                        if let Some(counter) = Self::meter_counter(undetermined) {
                            return Err(self.meter_stop(counter));
                        }
                    }
                    let Some(verdict) = FailedStep::of(failure, transition.as_ref()) else {
                        return Err(Self::fault("an-unmatched-abstract-step-has-a-transition"));
                    };
                    return Err(failed(verdict));
                }
            };
            let differs = || Self::reject(CertificateRule::PostDiffers, at, Some(number), None);
            let slot = usize::try_from(edge.post).ok().and_then(|post_at| {
                self.certificate
                    .positions
                    .get(post_at)
                    .map(|entry| (post_at, entry))
            });
            let Some((post_at, entry)) = slot else {
                return Err(differs());
            };
            if edge.taken != *taken || !self.matches(entry, &post)? {
                return Err(differs());
            }
            self.known[post_at].get_or_insert(Known {
                state: state.clone(),
                position: *post,
            });
        }
        Ok(())
    }
}

#[cfg(test)]
mod written_verdict_tests {
    use super::{locus_kind, FailedStep, VerdictWireError};
    use crate::model_check::counterexample::UndefinedLocus;
    use filament_semantic_value::model_transition::ModelTransition;
    use ix_trace_rs::trace;

    /// FR-120-AC-40: a simulation certificate's verdict writes its transition's
    /// `operation` as every writer does.
    #[trace("TC-471", "FR-120-AC-40")]
    #[test]
    fn a_verdict_transition_writes_a_name_identity_as_the_name() {
        let object = r#"{"node":"ix://a/b/C/d","package":"a/b"}"#;
        for (identity, written) in [(r#""tick""#, "tick"), (object, "ix://a/b/C/d")] {
            let verdict = FailedStep::NoAbstractMatch {
                position: 0,
                transition: ModelTransition::new(
                    identity.to_owned(),
                    None,
                    Vec::new(),
                    filament_canonical::Limits::new(u64::MAX),
                )
                .expect("a canonical transition"),
            };
            let wire = serde_json::to_value(&verdict).expect("a verdict spells");
            assert_eq!(wire["transition"]["operation"], written, "{identity}");
        }
    }

    /// FR-149-AC-8: a probabilistic locus has no refinement wire form.
    #[trace("FR-149-AC-8")]
    #[test]
    fn a_fraction_value_locus_is_the_typed_wire_refusal() {
        assert!(matches!(
            locus_kind(&UndefinedLocus::FractionValue),
            Err(VerdictWireError::FractionValueLocus)
        ));
    }
}
