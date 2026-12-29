// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-239: EN-6's passed/waiting search of symbolic states `(s, Z)` over a
//! timed subject (ADR-026 EZ-1, EZ-3 to EZ-5), deciding a TT-1 timed
//! invariant, a TT-2 bounded window, the deadlock-freedom item or, by
//! FR-240's time-lock search on the completed graph
//! ([`super::time_lock`]), the time-lock-freedom item. Any other clause
//! with no timed interval is decided after the search, once the subject
//! admits a behaviour, on FR-240's liveness product
//! ([`super::liveness`]).
//!
//! A symbolic state pairs a model state with a zone over the subject's clock
//! places, scaled once to integers ([`scale_constants`]). Successors come
//! from FR-120's relation in canonical transition order, one per convex part
//! of a step's guard. A new symbolic state is covered when a stored one with
//! the same model state has a zone whose aLU abstraction includes it; the
//! covering edge is retained, and stored zones are never extrapolated.
//!
//! A TT-1 claim's `holds` atom reads only the model state, so the claim
//! automaton has one carried state and needs no product: a symbolic state
//! violates the claim when its atom is false, or undefined, for some
//! instance. A violation ends the search only when it is admitted: some
//! valuation of it has a time-divergent continuation, by FR-240's test
//! ([`super::divergence`]). Its counterexample ends at such a valuation. A
//! violation with none holds vacuously, is kept as a `locked` node, and the
//! search goes on; nodes are judged in breadth-first order.
//!
//! Under a symmetry the request selects (FSpec FR-430), each symbolic state
//! is stored canonicalised: its model state by FR-152's permutation, and its
//! zone with each object's clocks moved to those of the object the
//! permutation maps it to. A counterexample is lifted back to concrete
//! states through the permutations, as FR-161 lifts EN-1's.

use filament_checked::model::temporal::CheckedTemporalClause;
use std::collections::{BTreeMap, VecDeque};
use std::num::NonZeroUsize;
use std::rc::Rc;

use crate::numbers::{not_positive, Numbers};
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::FormulaNodeId as EvaluatorFormulaNodeId;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::model::temporal::TimedPropertyForm;
use filament_exact::{Bounds, Cancel, Rational, Stop, StorageBudget, StorageClass, StorageLease};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{
    admitted_refutation, admitted_start, claim_start, states_non_zeno, GuardedStep, ModelSimState,
    NoClaimInstances, PlaceConstraint, TerminalClass, TimedStop, TimedSystem, TimedVacuity,
    UndecidedReading,
};
use fsl_eval::simulation::{
    ExpansionFailure, NotSimulated, Permutation, SymmetryGroup, TransitionSystem,
};
use fsl_eval::temporal::AtomReading;
use fsl_eval_kernel::automaton::TimedClaimError;
use fsl_foundation::exec::Exec;
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::stop_record::{RoutePosition, StopCause, StopRecord};
use fsl_foundation::{ReductionKind, Setting};
use fsl_replay_base::certificate::zone_certificate::vocabulary::NonZeno;
use fsl_replay_base::instance_records::vocabulary::{
    Combined, InstanceRecordStep, InstanceVerdict,
};
use fsl_replay_base::model_check::counterexample::{
    undefined_finding, CounterexampleKind, Lasso, ModelStep, TemporalCounterexample, TimedPoint,
    UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::model_check::outcome::AppliedReduction;
use fsl_replay_base::model_check::outcome::ReductionCause;

use num_bigint::BigInt;

pub use fsl_replay_base::outcome::engine::zone::{ZoneCheckOutcome, ZoneCheckRefusal};
pub use fsl_replay_base::outcome::engine::zone_data::{
    ZoneCheckLimit, ZoneReduction, ZoneStats, ZoneStop, ZoneUndecided,
};

fn plus_stats(left: ZoneStats, right: ZoneStats) -> ZoneStats {
    ZoneStats {
        symbolic_states: left.symbolic_states.saturating_add(right.symbolic_states),
        divergence_states: left
            .divergence_states
            .saturating_add(right.divergence_states),
        retained_edges: left.retained_edges.saturating_add(right.retained_edges),
        automaton_states: left.automaton_states.saturating_add(right.automaton_states),
        zone_bytes: left.zone_bytes.saturating_add(right.zone_bytes),
    }
}

use super::certificate::Proof;

type ClockBounds = (Vec<Option<BigInt>>, Vec<Option<BigInt>>);
use super::concretise::{concretise, Concrete, NotConcretised, Stage, Target};
use super::divergence::Escape;
use super::liveness::Liveness;
use super::scale::scale_refs;
use super::{Bound, Dbm, DbmError};
use fsl_engine_kernel::model_check::reduce::{
    admit, closure_under_limit, instance_groups, ClosureRefusal,
};
use fsl_engine_kernel::{instance_records::InstanceFold, model_check::instance_end::End};
use fsl_eval::automaton::{
    position_automaton, AutomatonError, PositionAutomaton, Read, Stamp, WindowAtomStop,
    WindowClaim, WindowFault, WindowRefusal,
};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::Reductions;
use ix_trace_rs::implements;

pub use fsl_replay_base::limits::ZoneCheckLimits;

/// The item EN-6 decides.
#[derive(Clone, Copy)]
pub enum ZoneCheckItem<'a> {
    /// A TT-1 clause `always holds(A)` whose atom reads the model state, a
    /// TT-2 `BoundedWindow` clause read on origin (FR-242), or any other
    /// infinite-trace or timed-profile clause, read over positions (FR-240),
    /// through FR-242's timed claim automaton when it has a timed
    /// interval.
    Clause {
        /// The checked clause.
        clause: &'a CheckedTemporalClause,
        /// The seam to the one clause evaluator for its atoms.
        letters: &'a dyn ModelLetters,
    },
    /// FR-124's deadlock-freedom item, read over time (FR-232).
    DeadlockFreedom,
    /// FR-232's time-lock-freedom item, decided by FR-240's time-lock
    /// search.
    TimeLockFreedom,
}

/// A node in a closed timed state graph. The model state is paired with the
/// reachable clock zone; state-graph predicates read only `state`.
#[derive(Clone, Debug)]
pub struct TimedStateGraphNode {
    /// The discrete model state.
    pub state: ModelSimState,
    /// The reachable valuations of the model's clocks at this state.
    pub zone: Dbm,
}

/// A discrete-step edge in a timed state graph. Delay choices are represented
/// by zones and do not create distinct state-graph paths.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedStateGraphEdge {
    /// The source node index.
    pub from: usize,
    /// The target node index.
    pub to: usize,
    /// The transition identity of the discrete step.
    pub transition: filament_semantic_value::model_transition::ModelTransition,
    /// The step's index among the source's guarded steps.
    pub step_index: usize,
    /// The convex guard part selected for this edge.
    pub part_index: usize,
}

/// The finite symbolic graph explored for one timed state-graph item.
#[derive(Clone, Debug)]
pub struct TimedStateGraph {
    /// Nodes in discovery order.
    pub nodes: Vec<TimedStateGraphNode>,
    /// Discrete-step edges in discovery and transition order.
    pub edges: Vec<TimedStateGraphEdge>,
    /// Each initial state's graph node, in the subject's initial order.
    pub initials: Vec<usize>,
    /// Undefined evaluations encountered at reachable nodes, in breadth-first
    /// discovery order.
    pub undefined: Vec<TimedStateGraphUndefined>,
    /// Counts for the exploration.
    pub stats: ZoneStats,
    /// The scale factor shared by the node zones.
    pub(super) scale: BigInt,
    /// The bounds the graph is covered under and certified with: `L = U =
    /// max(L, U)` per clock, the aM bisimulation.
    pub(super) lower: Vec<Option<BigInt>>,
    /// The upper bounds, equal to [`Self::lower`].
    pub(super) upper: Vec<Option<BigInt>>,
    /// The node, step and guard part that created each node, `None` for an
    /// initial one. A node's zone is exactly its parent's successor.
    pub(super) parents: Vec<Option<(usize, usize, usize)>>,
}

/// An undefined timed-subject evaluation at one explored state-graph node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedStateGraphUndefined {
    /// The node where evaluation was undefined.
    pub node: usize,
    /// The timed member and undefined cause.
    pub reading: UndecidedReading,
}

/// A request to EN-6.
pub struct ZoneCheckRequest<'r, 's, 'a, S> {
    /// The timed subject (FR-231).
    pub subject: &'r TimedSystem<'s, 'a>,
    /// The item.
    pub item: ZoneCheckItem<'r>,
    /// The item's obligation identity, which its certificate names
    /// (FR-244).
    pub obligation: ItemObligation<S>,
    /// The budgets.
    pub limits: ZoneCheckLimits,
    /// The reductions the request selects (FR-159); EN-6 applies symmetry
    /// only (FSpec FR-430).
    pub reductions: &'r Reductions,
}

/// Where [`Run::insert_at`] put a symbolic state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Inserted {
    /// A new node.
    New(usize),
    /// The stored node that covers it.
    Covered(usize),
}

/// A stored symbolic state.
#[derive(Clone, Debug)]
pub(super) struct SymbolicNode {
    /// The model state.
    pub state: ModelSimState,
    /// The zone over clock places, in scaled units.
    pub zone: Dbm,
    /// The index of its initial state, for an initial node.
    pub initial: Option<usize>,
    /// Whether it violates the item only on time-locked valuations.
    pub locked: bool,
    /// The claim-automaton state; 0 with no automaton.
    pub q: usize,
    /// The permutation that canonicalised it (FSpec FR-430); the identity
    /// under the trivial group.
    pub permutation: Permutation,
}

/// A retained edge: a successor by a step's convex guard part, in
/// canonical order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct SymbolicEdge {
    /// The source node.
    pub from: usize,
    /// The target node: the successor itself, or the node whose aLU
    /// abstraction covers it.
    pub to: usize,
    /// Whether `to` covers the successor rather than holding it.
    pub covering: bool,
    /// The step's index among the source's guarded steps and the convex
    /// part's index among its parts; `None` for an idle-tail stutter
    /// position (FR-242).
    pub step: Option<(usize, usize)>,
    /// The piece of the horizon clock's axis a TT-2 position lies in, by
    /// index into the run's pieces; `None` with no automaton, under a tick
    /// source, and past the formula's horizon.
    pub piece: Option<usize>,
    /// Whether this is a refinement product's death by time: the edge takes
    /// no step and its dying candidates are the product's own record.
    pub death: bool,
}

/// How a new node is reached: an edge from a stored node, with its step
/// and piece.
#[derive(Clone, Copy, Debug)]
pub(super) struct ZoneArrival {
    pub(super) from: usize,
    pub(super) step: Option<(usize, usize)>,
    pub(super) piece: Option<usize>,
    /// A refinement product's death by time (`step` is then `None`).
    pub(super) death: bool,
}

impl SymbolicEdge {
    pub(super) fn ends(&self) -> (usize, usize) {
        (self.from, self.to)
    }
}

/// Explore the timed state graph, without applying a temporal-property
/// judgement. The completed graph is the input to the state-graph forms.
///
/// # Errors
///
/// [`ZoneCheckRefusal`] if the timed subject cannot be explored or the
/// caller cancels the run, and [`ZoneCheckRefusal::NativeConstruction`]
/// when a state of the completed graph cannot be expanded or its terminal
/// declarations cannot be read.
#[implements("FR-852-AC-9", "FR-852-AC-10", "FR-852-AC-11", "FR-852-AC-35")]
pub fn explore_timed_state_graph(
    subject: &TimedSystem<'_, '_>,
    limits: ZoneCheckLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<TimedStateGraph, ZoneCheckRefusal> {
    let mut run =
        Run::new(subject, Judged::StateGraph, None, &[], limits, true, ctx).map_err(refusal_of)?;
    let (initials, stats) = match run.search() {
        Ok(Searched::Graph { initials, stats }) => (initials, stats),
        Ok(Searched::Stopped { cause, .. }) => return Err(ZoneCheckRefusal::Stopped(cause)),
        Ok(Searched::Undecided { .. }) => {
            return Err(ZoneCheckRefusal::Fault("state-graph-stopped"));
        }
        Ok(_) => return Err(ZoneCheckRefusal::Fault("state-graph-outcome")),
        Err(Halt::Refusal(refusal)) => return Err(refusal),
        Err(Halt::Outcome(outcome)) => match *outcome {
            Searched::Stopped { cause, .. } => {
                return Err(ZoneCheckRefusal::Stopped(cause));
            }
            Searched::Undecided { .. } => {
                return Err(ZoneCheckRefusal::Fault("state-graph-stopped"));
            }
            _ => return Err(ZoneCheckRefusal::Fault("state-graph-halt")),
        },
    };
    let nodes: Vec<TimedStateGraphNode> = run
        .nodes
        .iter()
        .map(|node| TimedStateGraphNode {
            state: node.state.clone(),
            zone: node.zone.clone(),
        })
        .collect();
    let mut undefined = run
        .undefined
        .iter()
        .filter_map(|(key, reading)| {
            let node = run.keys.iter().position(|candidate| candidate == key)?;
            Some(TimedStateGraphUndefined {
                node,
                reading: reading.clone(),
            })
        })
        .collect::<Vec<_>>();
    for (node, state) in run.nodes.iter().enumerate() {
        if undefined.iter().any(|found| found.node == node) {
            continue;
        }
        if let Err(TimedStop::Undecided(reading)) =
            subject.guarded_steps(&state.state, &mut *run.ctx)
        {
            if reading.cause.is_some() {
                undefined.push(TimedStateGraphUndefined {
                    node,
                    reading: *reading,
                });
            }
        }
    }
    let mut edges = Vec::new();
    let graph_edges = run.edges.clone();
    for edge in &graph_edges {
        let Some((step_index, part_index)) = edge.step else {
            continue;
        };
        let steps = run
            .steps_of(edge.from)
            .map_err(|_| ZoneCheckRefusal::Fault("state-graph-step"))?;
        let step = steps
            .get(step_index)
            .ok_or(ZoneCheckRefusal::Fault("state-graph-step-index"))?;
        edges.push(TimedStateGraphEdge {
            from: edge.from,
            to: edge.to,
            transition: step.transition().clone(),
            step_index,
            part_index,
        });
    }
    edges.dedup_by(|right, left| {
        right.from == left.from && right.to == left.to && right.transition == left.transition
    });
    let parents = run
        .parent
        .iter()
        .map(|parent| {
            parent.and_then(|edge| {
                let edge = &run.edges[edge];
                edge.step.map(|(step, part)| (edge.from, step, part))
            })
        })
        .collect();
    let model_system = subject.system();
    for (node, graph_node) in nodes.iter().enumerate() {
        if undefined.iter().any(|found| found.node == node) {
            continue;
        }
        let expansion = model_system.successors(&graph_node.state, &mut *run.ctx)?;
        let TerminalClass::Undefined { model, cause } = model_system.terminal_class(
            &graph_node.state,
            !expansion.successors.is_empty(),
            &mut *run.ctx,
        )?
        else {
            continue;
        };
        undefined.push(TimedStateGraphUndefined {
            node,
            reading: UndecidedReading {
                site: fsl_eval::simulation::model::TimedSite::Terminal {
                    model: model.identity().to_owned(),
                },
                object: None,
                cause: Some(cause),
                transition: None,
                location: model_system.terminal_locus(&model),
            },
        });
    }
    Ok(TimedStateGraph {
        nodes,
        edges,
        initials,
        undefined,
        stats,
        scale: run.scale,
        lower: run.lower,
        upper: run.upper,
        parents,
    })
}

/// Concretise a path in `graph` to one exact rational delay before each
/// discrete step. `edges` contains indices into the graph's edge list, in
/// path order.
///
/// # Errors
///
/// [`ZoneCheckRefusal`] if the edge sequence is not contiguous or no exact
/// timed path satisfies its recorded zones and guards.
pub fn concretise_timed_state_graph_path(
    subject: &TimedSystem<'_, '_>,
    graph: &TimedStateGraph,
    edges: &[usize],
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<ModelStep>, ZoneCheckRefusal> {
    if edges.is_empty() {
        return Ok(Vec::new());
    }
    let mut stages = Vec::with_capacity(edges.len());
    let mut last = None;
    for &edge_index in edges {
        let edge = graph
            .edges
            .get(edge_index)
            .ok_or(ZoneCheckRefusal::Fault("state-graph-edge-index"))?;
        if last.is_some_and(|node| node != edge.from) {
            return Err(ZoneCheckRefusal::Fault("state-graph-path-contiguity"));
        }
        let source = graph
            .nodes
            .get(edge.from)
            .ok_or(ZoneCheckRefusal::Fault("state-graph-source-index"))?;
        let target = graph
            .nodes
            .get(edge.to)
            .ok_or(ZoneCheckRefusal::Fault("state-graph-target-index"))?;
        let steps = subject
            .guarded_steps(&source.state, ctx)
            .map_err(|_| ZoneCheckRefusal::Fault("state-graph-guarded-steps"))?;
        let step = steps
            .get(edge.step_index)
            .ok_or(ZoneCheckRefusal::Fault("state-graph-step-index"))?;
        if step.transition() != &edge.transition {
            return Err(ZoneCheckRefusal::Fault("state-graph-transition"));
        }
        stages.push(super::concretise::Stage {
            invariants: subject
                .invariants(&source.state, ctx)
                .map_err(|_| ZoneCheckRefusal::Fault("state-graph-invariants"))?,
            elapses: subject.tick_period().is_none()
                && !subject
                    .is_urgent(&source.state, ctx)
                    .map_err(|_| ZoneCheckRefusal::Fault("state-graph-elapses"))?,
            target: subject
                .invariants(step.post(), ctx)
                .map_err(|_| ZoneCheckRefusal::Fault("state-graph-target-invariants"))?,
            step: Some((step.clone(), edge.part_index)),
            position: Vec::new(),
            position_resets: Vec::new(),
            before: Some(source.zone.clone()),
            after: None,
            auxiliary_carries: Vec::new(),
            auxiliary_resets: Vec::new(),
            auxiliary_advances: Vec::new(),
            piece: Some(target.zone.clone()),
            silent: false,
            fixed: None,
        });
        last = Some(edge.to);
    }
    let target = graph
        .nodes
        .get(last.ok_or(ZoneCheckRefusal::Fault("state-graph-path-end"))?)
        .ok_or(ZoneCheckRefusal::Fault("state-graph-path-end"))?;
    super::concretise::concretise(
        subject,
        subject.places().len(),
        &stages,
        &super::concretise::Target::Within(target.zone.clone()),
        &graph.scale,
        ctx,
    )
    .map(|concrete| concrete.prefix)
    .map_err(|error| match error {
        NotConcretised::Stopped(stop) => refusal_of_stop(stop),
        _ => ZoneCheckRefusal::Fault("state-graph-path-concretisation"),
    })
}

/// What makes a node bad.
#[derive(Clone, Debug)]
pub(super) enum Badness {
    /// The claim's atom is false for the instance.
    False(ModelInstance),
    /// A condition of the claim, an atom or the activation's, is undefined
    /// for the instance, or (no instance, as for a derived item) a step
    /// guard of the node's state is undefined (ADR-018 UE-6).
    Undefined(
        Option<ModelInstance>,
        fsl_eval::temporal::UndefinedCause,
        UndefinedLocus,
    ),
    /// An undefined terminal predicate at uncovered entry valuations.
    TerminalUndefined {
        /// The declaration whose predicate has no value.
        model: fsl_eval::simulation::model::TerminalModel,
        /// Its original evaluation cause.
        cause: fsl_eval::temporal::UndefinedCause,
        /// Reachable entry valuations with no enabled future step.
        zone: Dbm,
    },
    /// The node holds deadlocked valuations at entry, within the zone.
    Deadlock(Dbm),
}

/// The refusal that carries a kernel stop.
pub(super) fn refusal_of_stop(stop: Stop) -> ZoneCheckRefusal {
    match stop {
        Stop::Cancelled { .. } => ZoneCheckRefusal::Stopped(ZoneStop::Cancelled),
        stop => ExpansionFailure::from(stop).into(),
    }
}

/// The refusal a halt of a run that has no outcome to carry is read as.
pub(super) fn refusal_of(halt: Halt) -> ZoneCheckRefusal {
    match halt {
        Halt::Refusal(refusal) => refusal,
        Halt::Outcome(outcome) => match *outcome {
            Searched::Stopped { cause, .. } => ZoneCheckRefusal::Stopped(cause),
            Searched::Undecided { .. } => ZoneCheckRefusal::Fault("state-graph-stopped"),
            _ => ZoneCheckRefusal::Fault("state-graph-halt"),
        },
    }
}

/// A halt of the search.
pub(super) enum Halt {
    Outcome(Box<Searched>),
    Refusal(ZoneCheckRefusal),
}

impl From<ZoneCheckRefusal> for Halt {
    fn from(refusal: ZoneCheckRefusal) -> Self {
        Self::Refusal(refusal)
    }
}

impl From<ExpansionFailure> for Halt {
    /// FR-239: a cancel observed while a state or value is being constructed
    /// is the same cancelled stop as one observed between search steps. No
    /// run is at hand here, so the stop carries no counts.
    fn from(stop: ExpansionFailure) -> Self {
        if stop.stop_record().is_some_and(fsl_foundation::stop_record::is_interruption) {
            return Self::Outcome(Box::new(Searched::Stopped {
                cause: ZoneStop::Cancelled,
                stats: ZoneStats::default(),
            }));
        }
        Self::Refusal(stop.into())
    }
}

impl From<StopRecord> for Halt {
    fn from(stop: StopRecord) -> Self {
        Self::from(ExpansionFailure::Stopped(stop))
    }
}

impl From<Stop> for Halt {
    fn from(stop: Stop) -> Self {
        ExpansionFailure::from(stop).into()
    }
}

impl From<TimedClaimError> for Halt {
    fn from(error: TimedClaimError) -> Self {
        match error {
            TimedClaimError::Stopped(stop) => stop.into(),
            TimedClaimError::Automaton(AutomatonError::Cancelled(_)) => {
                Self::Outcome(Box::new(Searched::Stopped {
                    cause: ZoneStop::Cancelled,
                    stats: ZoneStats::default(),
                }))
            }
            error => Self::Refusal(timed_claim(error)),
        }
    }
}

/// The refusal of a native timed claim's error: its automaton refusal, or
/// the kernel stop it ended on.
pub(super) fn timed_claim(error: TimedClaimError) -> ZoneCheckRefusal {
    match error {
        TimedClaimError::Automaton(AutomatonError::Cancelled(_)) => {
            ZoneCheckRefusal::Stopped(ZoneStop::Cancelled)
        }
        TimedClaimError::Automaton(error) => ZoneCheckRefusal::Automaton(error),
        TimedClaimError::Stopped(stop) => refusal_of_stop(stop),
    }
}

impl From<fsl_eval::simulation::model::ModelKeyError> for Halt {
    fn from(error: fsl_eval::simulation::model::ModelKeyError) -> Self {
        match error {
            fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => stop.into(),
            fsl_eval::simulation::model::ModelKeyError::KernelFailure(failure) => failure.0.into(),
            _ => Self::Refusal(ZoneCheckRefusal::Fault("model-key")),
        }
    }
}

impl From<DbmError> for Halt {
    fn from(_error: DbmError) -> Self {
        Self::Refusal(ZoneCheckRefusal::Fault("dbm-shape"))
    }
}

/// FR-239: decide `request.item` over `request.subject`.
///
/// # Errors
///
/// [`ZoneCheckRefusal`] when the clause is of no form EN-6 decides, its
/// automaton does not build, its instances are not finite, an atom gives
/// no reading, or the engine breaks an invariant.
#[implements(
    "FR-239-AC-1",
    "FR-125-AC-7",
    "FR-239-AC-13",
    "FR-239-AC-14",
    "FR-239-AC-15"
)]
#[implements("FR-235-AC-10")]
#[implements("FR-230-AC-78")]
pub fn check_timed_model<S: Clone>(
    request: ZoneCheckRequest<'_, '_, '_, S>,
    ctx: &mut EvalContext<'_>,
) -> Result<ZoneCheckOutcome<S>, ZoneCheckRefusal> {
    check_timed_model_inner(request, EvidenceMode::Checked, ctx)
}

/// Check a timed model with request-controlled evidence construction.
///
/// `Off` preserves the native search result and concrete counterexamples,
/// while skipping certificate-only rows and products. `Checked` has the
/// same behavior as [`check_timed_model`].
pub fn check_timed_model_with_evidence<S: Clone>(
    request: ZoneCheckRequest<'_, '_, '_, S>,
    mode: EvidenceMode,
    ctx: &mut EvalContext<'_>,
) -> Result<ZoneCheckOutcome<S>, ZoneCheckRefusal> {
    check_timed_model_inner(request, mode, ctx)
}

fn check_timed_model_inner<S: Clone>(
    request: ZoneCheckRequest<'_, '_, '_, S>,
    evidence_mode: EvidenceMode,
    ctx: &mut EvalContext<'_>,
) -> Result<ZoneCheckOutcome<S>, ZoneCheckRefusal> {
    let cancel = ctx.bounds().cancel();
    // FR-337 "Capture observation" (QSL-4251): the timed routes keep no
    // capture lanes, so a clause whose `holds` condition reads a capture is
    // refused before any state is read.
    if let ZoneCheckItem::Clause { letters, .. } = &request.item {
        if !letters.captured_reads().is_empty() {
            return Err(ZoneCheckRefusal::UnsupportedForm);
        }
    }
    // The certificate names the request's obligation, which must be the
    // item's: an authored claim's occurrence, or `deadlock-freedom`.
    let matches = match request.item {
        ZoneCheckItem::Clause { .. } => {
            matches!(request.obligation.kind, ObligationKind::Authored(_))
        }
        ZoneCheckItem::DeadlockFreedom => {
            request.obligation.kind == ObligationKind::DeadlockFreedom
        }
        ZoneCheckItem::TimeLockFreedom => {
            request.obligation.kind == ObligationKind::TimeLockFreedom
        }
    };
    if !matches {
        return Err(ZoneCheckRefusal::ObligationMismatch);
    }
    // FSpec FR-430: EN-6 applies symmetry and no other reduction, so a
    // request selecting partial-order reduction or a state constraint
    // settles V-8 before anything is read, naming the first in the order
    // partial-order, constraint.
    let reductions = request.reductions;
    if let Some(reduction) = reductions
        .selected()
        .into_iter()
        .find(|reduction| *reduction != ReductionKind::Symmetry)
    {
        return Ok(reduced(ZoneReduction::Unsupported { reduction }));
    }
    // FR-239's bound check ran when the timed subject was built.
    let system = request.subject.system();
    let symmetric = !reductions.symmetry.is_empty();
    // The time-lock search and the liveness product read the unreduced
    // graph's edges. A time-lock item, or a TT-3 or TT-4 clause, settles
    // V-8 naming symmetry, as an unapplied reduction does, before its
    // declarations are admitted; a TT-1 or TT-2 clause under a fairness is
    // reduced to one instance per orbit.
    if symmetric && reads_unreduced_graph(&request, ctx)? {
        return Ok(reduced(ZoneReduction::Unsupported {
            reduction: ReductionKind::Symmetry,
        }));
    }
    // FR-151: the declarations admit, and the initial states are closed
    // under their group.
    let group = admit(system, &reductions.symmetry).map_err(ZoneCheckRefusal::Symmetry)?;
    let max_states = request.limits.max_symbolic_states;
    let closed = match closure_under_limit(
        system,
        &group,
        usize::try_from(max_states).unwrap_or(usize::MAX),
        ctx,
    ) {
        Ok(closed) => closed,
        Err(ClosureRefusal::OverBudget) => {
            return Ok(ZoneCheckOutcome::Stopped {
                cause: ZoneStop::LimitReached(ZoneCheckLimit::MaxSymbolicStates(max_states)),
                stats: ZoneStats::default(),
            });
        }
        Err(ClosureRefusal::Encoding(_)) => return Err(ZoneCheckRefusal::Fault("state-key")),
        Err(
            ClosureRefusal::Unordered | ClosureRefusal::Stopped(_) | ClosureRefusal::Initial(_),
        ) => {
            return Err(ZoneCheckRefusal::Fault("symmetry-closure"));
        }
    };
    if let Some(ReductionCause::SymmetryBroken { population, cause }) = closed {
        return Ok(reduced(ZoneReduction::SymmetryBroken { population, cause }));
    }
    // FR-151 "Instances": under symmetry, one run per orbit of the `over`
    // binding, bound to its first key in canonical instance order, under its stabiliser; otherwise one
    // run over every instance.
    let plans = match request.item {
        ZoneCheckItem::Clause { clause, .. } => {
            let over = system.claim_instances(&clause.over().1, ctx.bounds(), ctx.builder());
            let initial_count = match request.subject.visit_initials(|_| Err(()), ctx) {
                Ok(result) => usize::from(result.is_err()),
                Err(TimedStop::MaxClocks { max_clocks }) => {
                    return Ok(ZoneCheckOutcome::Stopped {
                        cause: ZoneStop::LimitReached(ZoneCheckLimit::MaxClocks(max_clocks)),
                        stats: ZoneStats::default(),
                    })
                }
                Err(_) if cancel.cause().is_some() => {
                    return Ok(ZoneCheckOutcome::Stopped {
                        cause: ZoneStop::Cancelled,
                        stats: ZoneStats::default(),
                    })
                }
                Err(TimedStop::Expansion(stop)) if stop.limit().is_some() => {
                    let cause = ZoneUndecided::UndecidedSuccessor(TimedStop::Expansion(stop));
                    return Ok(ZoneCheckOutcome::Undecided {
                        limit_reached: None,
                        cause,
                        non_zeno: None,
                        stats: ZoneStats::default(),
                    });
                }
                Err(TimedStop::Expansion(stop)) => return Err(stop.into()),
                Err(_) => return Err(ZoneCheckRefusal::Fault("timed-initial")),
            };
            let started = claim_start(initial_count, over);
            let instances = match started.map_err(not_simulated)? {
                Ok(instances) => instances.as_slice().to_vec(),
                Err(vacuity) => {
                    return Ok(ZoneCheckOutcome::Undecided {
                        cause: vacuity.into(),
                        limit_reached: None,
                        non_zeno: None,
                        stats: ZoneStats::default(),
                    });
                }
            };
            if symmetric {
                instance_groups(Some(&instances), &group)
                    .into_iter()
                    .map(|instance| Plan {
                        instances: instance.representative.into_iter().collect(),
                        group: instance.group,
                        orbit: instance.orbit,
                    })
                    .collect()
            } else {
                vec![Plan {
                    instances,
                    group: SymmetryGroup::default(),
                    orbit: Vec::new(),
                }]
            }
        }
        ZoneCheckItem::DeadlockFreedom | ZoneCheckItem::TimeLockFreedom => vec![Plan {
            instances: Vec::new(),
            group: group.clone(),
            orbit: Vec::new(),
        }],
    };
    // FR-239 "Instances and orbits": one verdict for each plan in canonical
    // order, settled by the one fold of FR-126 "TP-4 items".
    let Some(count) = NonZeroUsize::new(plans.len()) else {
        return Err(ZoneCheckRefusal::Fault("zone-plan"));
    };
    let mut fold = InstanceFold::new(count);
    let mut total = ZoneStats::default();
    let mut spent = Spent::default();
    for plan in plans {
        let (judged, window, live) = match judge_plan(&request, plan.instances, ctx) {
            Ok(judged) => judged,
            // A cancel that fires while the claim's automaton is translated stops
            // the run, as one that fires in the search does.
            Err(
                ZoneCheckRefusal::Automaton(AutomatonError::Cancelled(_))
                | ZoneCheckRefusal::Stopped(ZoneStop::Cancelled),
            ) => {
                let _ = fold.push(InstanceVerdict::RunStop {
                    outcome: PlanEnd::Stopped(ZoneStop::Cancelled),
                    cancel: true,
                });
                break;
            }
            Err(refusal) => return Err(refusal),
        };
        let automaton_constants = match live.as_ref().map_or_else(
            || Ok(Vec::new()),
            |live| {
                live.all_constants(ctx.bounds(), ctx.builder())
                    .map_err(timed_claim)
            },
        ) {
            Ok(constants) => constants,
            Err(ZoneCheckRefusal::Stopped(ZoneStop::Cancelled)) => {
                let _ = fold.push(InstanceVerdict::RunStop {
                    outcome: PlanEnd::Stopped(ZoneStop::Cancelled),
                    cancel: true,
                });
                break;
            }
            Err(refusal) => return Err(refusal),
        };
        let mut run = match Run::new(
            request.subject,
            judged,
            window,
            &automaton_constants,
            request.limits,
            evidence_mode.is_checked(),
            ctx,
        ) {
            Ok(run) => run,
            // A cancel observed while the run is built stops the run, as one
            // that fires in the search does.
            Err(Halt::Outcome(searched))
                if matches!(
                    *searched,
                    Searched::Stopped {
                        cause: ZoneStop::Cancelled,
                        ..
                    }
                ) =>
            {
                let _ = fold.push(InstanceVerdict::RunStop {
                    outcome: PlanEnd::Stopped(ZoneStop::Cancelled),
                    cancel: true,
                });
                break;
            }
            Err(halt) => return Err(refusal_of(halt)),
        };
        run.live = live;
        run.group = plan.group.clone();
        run.reduced = symmetric;
        run.carry(spent);
        // A TT-1 or TT-2 claim decided on the product, for its fairness,
        // states no premise.
        let liveness_product = matches!(&run.judged, Judged::Liveness(claim)
            if states_non_zeno(claim.clause));
        let searched = match run.search() {
            Ok(searched) => searched,
            Err(halt) => match run.with_counts(halt) {
                Halt::Outcome(searched) => *searched,
                Halt::Refusal(refusal) => return Err(refusal),
            },
        };
        spent = run.spent();
        let verdict = match searched {
            Searched::Graph { .. } => {
                return Err(ZoneCheckRefusal::Fault("unexpected-state-graph"));
            }
            Searched::Holds { proof, stats } => {
                total = plus_stats(total, stats);
                InstanceVerdict::Proved(PlanEnd::Proof(proof))
            }
            Searched::HoldsUnchecked { non_zeno, stats } => {
                total = plus_stats(total, stats);
                InstanceVerdict::Proved(PlanEnd::Unchecked { non_zeno })
            }
            Searched::HoldsReduced { stats } => {
                total = plus_stats(total, stats);
                InstanceVerdict::Proved(PlanEnd::Reduced(AppliedReduction::Symmetry {
                    groups: group.classes.clone(),
                    orbit: plan.orbit,
                    stabiliser: plan.group.classes,
                }))
            }
            Searched::Violated {
                counterexample,
                stats,
            } => {
                total = plus_stats(total, stats);
                let non_zeno = (liveness_product
                    && matches!(&counterexample.kind, CounterexampleKind::Formula)
                    && counterexample.lasso.is_some())
                .then_some(NonZeno::Checked);
                InstanceVerdict::Refuted(PlanEnd::Violated {
                    counterexample,
                    non_zeno,
                })
            }
            Searched::Undecided { cause, stats } => {
                total = plus_stats(total, stats);
                let non_zeno = (liveness_product
                    && matches!(&cause, ZoneUndecided::NoAdmittedBehaviour))
                .then_some(NonZeno::Refuted);
                InstanceVerdict::NotProved(PlanEnd::Undecided { cause, non_zeno })
            }
            Searched::Stopped { cause, stats } => {
                total = plus_stats(total, stats);
                match zone_end(&cause) {
                    End::Run { cancel } => InstanceVerdict::RunStop {
                        outcome: PlanEnd::Stopped(cause),
                        cancel,
                    },
                    End::Instance => InstanceVerdict::NotProved(PlanEnd::Stopped(cause)),
                }
            }
        };
        if fold.push(verdict) == InstanceRecordStep::Stop {
            break;
        }
    }
    let combined = fold
        .finish()
        .map_err(|_| ZoneCheckRefusal::Fault("instance-fold"))?;
    settle_plans(combined, total, request.obligation, symmetric)
}

/// What an item's searches have charged against `max_symbolic_states`,
/// `max_symbolic_transitions` and `max_zone_bytes`, which are one budget for
/// the whole run (FR-239 "Instances and orbits").
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Spent {
    states: u64,
    edges: u64,
    bytes: u64,
}

/// One plan's end, before the item's outcome is settled over every plan.
enum PlanEnd {
    /// The plan holds, with the certificate of its run.
    Proof(Box<Proof>),
    /// The search held but did not construct its optional proof evidence.
    Unchecked { non_zeno: Option<NonZeno> },
    /// The plan holds in a symmetry-reduced graph.
    Reduced(AppliedReduction),
    Violated {
        counterexample: Box<TemporalCounterexample>,
        non_zeno: Option<NonZeno>,
    },
    Undecided {
        cause: ZoneUndecided,
        non_zeno: Option<NonZeno>,
    },
    Stopped(ZoneStop),
}

/// FR-239 "Instances and orbits": which stop ends the run and which only its
/// orbit. `max_clocks` is a property of the subject, the same for every
/// orbit; `max_automaton_states` counts one orbit's automaton.
#[implements("FR-239-AC-14")]
fn zone_end(cause: &ZoneStop) -> End {
    match cause {
        ZoneStop::Cancelled => End::Run { cancel: true },
        ZoneStop::LimitReached(
            ZoneCheckLimit::MaxSymbolicStates(_)
            | ZoneCheckLimit::MaxSymbolicTransitions(_)
            | ZoneCheckLimit::MaxZoneBytes(_)
            | ZoneCheckLimit::MaxCheckWork(_)
            | ZoneCheckLimit::MaxClocks(_),
        ) => End::Run { cancel: false },
        ZoneStop::LimitReached(ZoneCheckLimit::MaxAutomatonStates(_)) => End::Instance,
    }
}

/// The item's outcome over its plans' ends, with the run's counts.
#[implements("FR-239-AC-13")]
#[implements("FR-235-AC-10")]
fn settle_plans<S>(
    combined: Combined<PlanEnd>,
    stats: ZoneStats,
    obligation: ItemObligation<S>,
    symmetric: bool,
) -> Result<ZoneCheckOutcome<S>, ZoneCheckRefusal> {
    match combined {
        Combined::Refuted { outcome, .. }
        | Combined::Stopped { outcome, .. }
        | Combined::NotProved { outcome, .. } => match outcome {
            PlanEnd::Violated {
                counterexample,
                non_zeno,
            } => Ok(ZoneCheckOutcome::Violated {
                counterexample,
                non_zeno,
                stats,
            }),
            PlanEnd::Undecided { cause, non_zeno } => Ok(ZoneCheckOutcome::Undecided {
                limit_reached: None,
                cause,
                non_zeno,
                stats,
            }),
            PlanEnd::Stopped(cause) => Ok(ZoneCheckOutcome::Stopped { cause, stats }),
            PlanEnd::Proof(_) | PlanEnd::Unchecked { .. } | PlanEnd::Reduced(_) => {
                Err(ZoneCheckRefusal::Fault("instance-fold"))
            }
        },
        Combined::Proved { proofs } => {
            let mut proof = None;
            let mut unchecked = None;
            let mut applied = Vec::new();
            for end in proofs {
                match end {
                    PlanEnd::Proof(own) => proof = Some(own),
                    PlanEnd::Unchecked { non_zeno } => unchecked = Some(non_zeno),
                    PlanEnd::Reduced(reduction) => applied.push(reduction),
                    PlanEnd::Violated { .. } | PlanEnd::Undecided { .. } | PlanEnd::Stopped(_) => {
                        return Err(ZoneCheckRefusal::Fault("instance-fold"));
                    }
                }
            }
            Ok(match (proof, unchecked) {
                (None, Some(non_zeno)) if !symmetric => {
                    ZoneCheckOutcome::HoldsUnchecked { non_zeno, stats }
                }
                (Some(proof), None) if !symmetric => ZoneCheckOutcome::Holds {
                    certificate: Box::new(proof.proving(obligation)),
                    stats,
                },
                // Unreachable by design: a run under a selected symmetry sets
                // `reduced`, whose proof is always `HoldsReduced`.
                (Some(_), _) | (None, Some(_)) => {
                    return Err(ZoneCheckRefusal::Fault("inconsistent-proof-route"))
                }
                (None, None) => ZoneCheckOutcome::HoldsReduced {
                    reductions: applied,
                    stats,
                },
            })
        }
    }
}

/// Whether `request`'s item admits no symmetry: the time-lock-freedom item,
/// or a TT-3 or TT-4 clause the liveness product decides (FR-240). A TT-1
/// or TT-2 clause under a fairness is decided on the product too, and keeps
/// symmetry: it is checked once per orbit (FR-151), the instance's product
/// explored unreduced, and the product reads no canonical state.
fn reads_unreduced_graph<S>(
    request: &ZoneCheckRequest<'_, '_, '_, S>,
    ctx: &EvalContext<'_>,
) -> Result<bool, ZoneCheckRefusal> {
    Ok(match request.item {
        ZoneCheckItem::TimeLockFreedom => true,
        ZoneCheckItem::DeadlockFreedom => false,
        ZoneCheckItem::Clause { clause, .. } => {
            let evaluator_clause = clause;
            if !clause.fairness().is_empty() {
                states_non_zeno(clause)
            } else if fsl_eval::automaton::invariant_atom(evaluator_clause).is_some() {
                false
            } else {
                // One derivation of the instances (FR-125); none to read
                // is an item `check_timed_model` settles undecided.
                let instances = match request.subject.system().claim_instances(
                    &clause.over().1,
                    ctx.bounds(),
                    ctx.builder(),
                ) {
                    Ok(instances) => instances.as_slice().len(),
                    Err(NoClaimInstances::NotSimulated(error)) => return Err(not_simulated(error)),
                    Err(NoClaimInstances::NoInitialState | NoClaimInstances::NoInstance) => 0,
                };
                flat_window(
                    clause,
                    instances,
                    request.subject.tick_period(),
                    request.limits.max_automaton_states,
                    ctx,
                )?
                .is_none()
            }
        }
    })
}

/// One run of a request: the instances its claim reads, the group it is
/// reduced by, and the keys its one bound instance stands for (FR-151).
struct Plan {
    instances: Vec<ModelInstance>,
    group: SymmetryGroup,
    orbit: Vec<String>,
}

/// The outcome the pre-check settles, with no state explored.
fn reduced<S>(cause: ZoneReduction) -> ZoneCheckOutcome<S> {
    ZoneCheckOutcome::Reduction {
        cause,
        stats: ZoneStats::default(),
    }
}

/// What a run over `instances` judges: the clause read by TT-1's atom,
/// TT-2's window automaton or FR-240's liveness product, or a derived item.
fn judge_plan<'r, S>(
    request: &ZoneCheckRequest<'r, '_, '_, S>,
    instances: Vec<ModelInstance>,
    ctx: &EvalContext<'_>,
) -> Result<(Judged<'r>, Option<WindowClaim>, Option<PositionAutomaton>), ZoneCheckRefusal> {
    let mut window = None;
    let mut live = None;
    let max_automaton_states = request.limits.max_automaton_states;
    let judged = match request.item {
        ZoneCheckItem::Clause { clause, letters } => {
            let evaluator_clause = clause;
            // The search reads no fairness: a clause declaring one is
            // decided on the liveness product, whatever its form.
            let fair = !clause.fairness().is_empty();
            if let Some(atom) =
                fsl_eval::automaton::invariant_atom(evaluator_clause).filter(|_| !fair)
            {
                if !matches!(
                    clause.profile(),
                    TemporalProfile::InfiniteTrace | TemporalProfile::Timed
                ) {
                    return Err(ZoneCheckRefusal::UnsupportedForm);
                }
                Judged::Claim(Claim {
                    clause,
                    atom: Some(FormulaNodeId::from_arena_index(atom.index())),
                    letters,
                    instances,
                })
            } else if let Some(claim) = if fair {
                None
            } else {
                flat_window(
                    clause,
                    instances.len(),
                    request.subject.tick_period(),
                    max_automaton_states,
                    ctx,
                )?
            } {
                window = Some(claim);
                Judged::Claim(Claim {
                    clause,
                    atom: None,
                    letters,
                    instances,
                })
            } else if matches!(
                clause.profile(),
                TemporalProfile::InfiniteTrace | TemporalProfile::Timed
            ) {
                // FR-240: any other clause is decided on the liveness
                // product, which reads it over positions; one with a timed
                // interval through FR-242's timed claim automaton (TT-3,
                // TT-4, and a TT-2 window nesting one interval operator
                // under another). A punctual interval started at many
                // positions has no timed automaton, and a claim needing
                // more clocks than the construction builds is no form EN-6
                // decides: both are `UnsupportedForm`, as the FR-245
                // checker reads them (`UnsupportedItem`).
                let automaton = position_automaton(
                    evaluator_clause,
                    max_automaton_states,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|error| match error {
                    TimedClaimError::Automaton(
                        AutomatonError::ProfileNotTranslated { .. }
                        | AutomatonError::RepeatedPunctualInterval
                        | AutomatonError::ClockLimit { .. },
                    ) => ZoneCheckRefusal::UnsupportedForm,
                    other => timed_claim(other),
                })?;
                live = Some(automaton);
                Judged::Liveness(Claim {
                    clause,
                    atom: None,
                    letters,
                    instances,
                })
            } else {
                return Err(ZoneCheckRefusal::UnsupportedForm);
            }
        }
        ZoneCheckItem::DeadlockFreedom => Judged::DeadlockFreedom,
        ZoneCheckItem::TimeLockFreedom => Judged::TimeLockFreedom,
    };
    Ok((judged, window, live))
}

/// FSpec FR-430: the canonical form of the symbolic state `(state, zone)`
/// of `subject` under `group`, with the permutation that gives it: the
/// model state by FR-152's permutation, ties between objects of equal
/// state in key order, and the zone with each object's clocks moved to
/// those of the object the permutation maps it to.
///
/// # Errors
///
/// [`ZoneCheckRefusal::Fault`] when the canonicaliser stops or a clock has
/// no image.
pub fn canonical_symbolic_state(
    subject: &TimedSystem<'_, '_>,
    group: &SymmetryGroup,
    state: &ModelSimState,
    zone: &Dbm,
    ctx: &EvalContext<'_>,
) -> Result<(ModelSimState, Dbm, Permutation), ZoneCheckRefusal> {
    let (canonical, permutation) =
        subject
            .system()
            .canonicalise(state, group, ctx.bounds(), ctx.builder())?;
    let zone = renamed_zone(subject, zone, &permutation)?;
    Ok((canonical, zone, permutation))
}

/// `zone` with each of `subject`'s objects' clocks moved to those of the
/// object `permutation` maps it to.
fn renamed_zone(
    subject: &TimedSystem<'_, '_>,
    zone: &Dbm,
    permutation: &Permutation,
) -> Result<Dbm, ZoneCheckRefusal> {
    let images = subject
        .place_images(permutation)
        .ok_or(ZoneCheckRefusal::Fault("clock-image"))?;
    zone.renamed(&images)
        .map_err(|_| ZoneCheckRefusal::Fault("dbm-shape"))
}

/// A run's outcome before its certificate names the item's obligation.
pub(super) enum Searched {
    Graph {
        initials: Vec<usize>,
        stats: ZoneStats,
    },
    Holds {
        proof: Box<Proof>,
        stats: ZoneStats,
    },
    /// The search holds and did not construct certificate-only evidence.
    HoldsUnchecked {
        non_zeno: Option<NonZeno>,
        stats: ZoneStats,
    },
    /// No admitted violation in a symmetry-reduced graph, which no
    /// certificate covers.
    HoldsReduced {
        stats: ZoneStats,
    },
    Violated {
        counterexample: Box<TemporalCounterexample>,
        stats: ZoneStats,
    },
    Undecided {
        cause: ZoneUndecided,
        stats: ZoneStats,
    },
    Stopped {
        cause: ZoneStop,
        stats: ZoneStats,
    },
}

/// What a run judges its nodes by.
pub(super) enum Judged<'r> {
    /// Source closure with the ordinary time-divergence admission check.
    SourceClosure,
    /// A graph-only run; the caller evaluates its state-graph predicates.
    StateGraph,
    /// An authored clause.
    Claim(Claim<'r>),
    /// The deadlock-freedom item: a node holding deadlocked valuations.
    DeadlockFreedom,
    /// The time-lock-freedom item, which judges no node during the search:
    /// FR-240's time-lock search runs on the completed graph.
    TimeLockFreedom,
    /// An authored clause decided on FR-240's liveness product, built
    /// after the search, which judges no node.
    Liveness(Claim<'r>),
    /// A refinement's safety half (FSpec FR-430), which judges its edges,
    /// not its nodes ([`super::refine`]); a node's `q` is its refinement
    /// position.
    Refinement,
}

pub(super) struct Claim<'r> {
    pub(super) clause: &'r CheckedTemporalClause,
    pub(super) letters: &'r dyn ModelLetters,
    /// A TT-1 clause's atom; `None` for a TT-2 clause, which the run's
    /// [`WindowClaim`] reads, and for a liveness product's.
    pub(super) atom: Option<FormulaNodeId>,
    pub(super) instances: Vec<ModelInstance>,
}

pub(super) struct Run<'r, 's, 'a, 'b> {
    pub(super) timed: &'r TimedSystem<'s, 'a>,
    /// The abstract model's clocks, which share every delay with the
    /// concrete clocks and follow them in each product zone.
    pub(super) auxiliary_timed: Option<&'r TimedSystem<'s, 'a>>,
    judged: Judged<'r>,
    /// A TT-2 clause's automaton, whose horizon clock is the last clock of
    /// every zone.
    pub(super) window: Option<WindowClaim>,
    /// The negation automaton of a clause FR-240's liveness product
    /// decides.
    pub(super) live: Option<PositionAutomaton>,
    /// The pieces of the horizon axis a TT-2 position is read on, computed
    /// once: under a tick source, one, since the automaton keeps the stamp.
    pub(super) pieces: Rc<Vec<(Vec<PlaceConstraint>, Rational)>>,
    pub(super) limits: ZoneCheckLimits,
    /// The route context every subject read runs under. Reads are one at a
    /// time, so a read borrows it for the call and drops it before the next.
    ctx: &'r mut EvalContext<'b>,
    pub(super) bounds: &'b Bounds,
    pub(super) builder: StorageBudget,
    pub(super) cancel: &'b Cancel,
    /// The byte owner of every zone the run stores, bounded by `max_zone_bytes`.
    zone_storage: StorageBudget,
    zone_lease: Option<StorageLease>,
    pub(super) scale: BigInt,
    pub(super) lower: Vec<Option<BigInt>>,
    pub(super) upper: Vec<Option<BigInt>>,
    pub(super) nodes: Vec<SymbolicNode>,
    keys: Vec<Vec<u8>>,
    expanded: Vec<bool>,
    /// The real edge that created each node, `None` for an initial one.
    parent: Vec<Option<usize>>,
    pub(super) edges: Vec<SymbolicEdge>,
    /// The retained edges leaving each node, by index into `edges`.
    pub(super) out: Vec<Vec<usize>>,
    passed: BTreeMap<Vec<u8>, Vec<usize>>,
    /// The bytes of every zone stored, by the search and by its divergence
    /// checks.
    zone_bytes: u64,
    /// What the item's earlier searches charged against the budgets this one
    /// shares with them (FR-239 "Instances and orbits").
    carried: Spent,
    /// The symbolic states and transitions the divergence checks stored,
    /// charged with the search's own against the same budgets.
    escape_states: u64,
    escape_edges: u64,
    /// The guarded steps of each model state reached, by its key.
    steps: BTreeMap<Vec<u8>, fsl_eval::simulation::model::GuardedSteps>,
    /// Undefined timed guards retained by state-graph exploration.
    undefined: Vec<(Vec<u8>, UndecidedReading)>,
    /// The first cause, in breadth-first order, for which a node stayed
    /// unexpanded and the search went on (FR-239 "Undecided nodes in one
    /// search"): an expansion or reading with no value, or the first
    /// instance an admitted behaviour read short of data for.
    first_undecided: Option<ZoneUndecided>,
    /// The group the run's states are canonicalised under (FSpec FR-430).
    pub(super) group: SymmetryGroup,
    /// Whether the request selected symmetry, so a proof is `Reduced`.
    reduced: bool,
    /// Whether the request permits proof-certificate construction.
    pub(super) build_certificate: bool,
}

impl<'r, 's, 'a, 'b> Run<'r, 's, 'a, 'b> {
    pub(super) fn new(
        timed: &'r TimedSystem<'s, 'a>,
        judged: Judged<'r>,
        window: Option<WindowClaim>,
        automaton_constants: &[Rational],
        limits: ZoneCheckLimits,
        build_certificate: bool,
        ctx: &'r mut EvalContext<'b>,
    ) -> Result<Self, Halt> {
        let (scale, mut lower, mut upper) =
            scaled_bounds(timed, window.as_ref(), automaton_constants, ctx)?;
        if matches!(
            judged,
            Judged::StateGraph | Judged::DeadlockFreedom | Judged::TimeLockFreedom
        ) {
            // The state-graph forms and the deadlock-freedom and
            // time-lock-freedom items read valuations whose absence of
            // behaviour the aLU simulation does not preserve: they cover
            // under the aM bisimulation, `L = U = max(L, U)` per clock,
            // which the certificate checker reads (FR-245) and FR-240's trap
            // search needs (`super::time_lock`).
            for (lower, upper) in lower.iter_mut().zip(&mut upper) {
                let most = lower.clone().max(upper.clone());
                lower.clone_from(&most);
                *upper = most;
            }
        }
        let pieces = match (&window, timed.tick_period()) {
            (Some(window), None) => {
                window.pieces(timed.places().len(), ctx.bounds(), ctx.builder())?
            }
            _ => vec![(
                Vec::new(),
                Numbers::under(ctx.bounds(), ctx.builder()).zero()?,
            )],
        };
        Ok(Self {
            timed,
            auxiliary_timed: None,
            judged,
            window,
            live: None,
            pieces: Rc::new(pieces),
            limits,
            cancel: ctx.bounds().cancel(),
            bounds: ctx.bounds(),
            builder: ctx.builder().clone(),
            ctx,
            zone_storage: StorageBudget::new(StorageClass::Retained, limits.max_zone_bytes),
            zone_lease: None,
            scale,
            lower,
            upper,
            nodes: Vec::new(),
            keys: Vec::new(),
            expanded: Vec::new(),
            parent: Vec::new(),
            edges: Vec::new(),
            out: Vec::new(),
            passed: BTreeMap::new(),
            zone_bytes: 0,
            carried: Spent::default(),
            escape_states: 0,
            escape_edges: 0,
            steps: BTreeMap::new(),
            undefined: Vec::new(),
            first_undecided: None,
            group: SymmetryGroup::default(),
            reduced: false,
            build_certificate,
        })
    }

    /// Add the abstract model's clocks to the common product-zone scale.
    pub(super) fn include_auxiliary_timed(
        &mut self,
        auxiliary: &'r TimedSystem<'s, 'a>,
    ) -> Result<(), Halt> {
        let (auxiliary_scale, auxiliary_lower, auxiliary_upper) =
            scaled_bounds(auxiliary, None, &[], &self.ctx())?;
        // An abstract time invariant is an upper bound, but the death and
        // `AbstractTimeInvariant` splits test its negation, a lower-bound
        // comparison: each abstract clock keeps `L = U = max(L, U)`, so
        // coverage never hides a delay past the invariant.
        let (auxiliary_lower, auxiliary_upper): (Vec<_>, Vec<_>) = auxiliary_lower
            .into_iter()
            .zip(auxiliary_upper)
            .map(|(low, high)| {
                let most = low.max(high);
                (most.clone(), most)
            })
            .unzip();
        let common_scale = num_integer::Integer::lcm(&self.scale, &auxiliary_scale);
        let concrete_multiplier = &common_scale / &self.scale;
        let auxiliary_multiplier = &common_scale / auxiliary_scale;
        let scale_bounds = |bounds: Vec<Option<BigInt>>, multiplier: &BigInt| {
            bounds
                .into_iter()
                .map(|bound| bound.map(|bound| bound * multiplier))
                .collect::<Vec<_>>()
        };
        self.lower = scale_bounds(std::mem::take(&mut self.lower), &concrete_multiplier);
        self.lower
            .extend(scale_bounds(auxiliary_lower, &auxiliary_multiplier));
        self.upper = scale_bounds(std::mem::take(&mut self.upper), &concrete_multiplier);
        self.upper
            .extend(scale_bounds(auxiliary_upper, &auxiliary_multiplier));
        self.scale = common_scale;
        self.auxiliary_timed = Some(auxiliary);
        Ok(())
    }

    /// The authored clause the run judges, if any.
    pub(super) fn claim(&self) -> Option<&Claim<'r>> {
        match &self.judged {
            Judged::Claim(claim) | Judged::Liveness(claim) => Some(claim),
            Judged::StateGraph
            | Judged::SourceClosure
            | Judged::DeadlockFreedom
            | Judged::TimeLockFreedom
            | Judged::Refinement => None,
        }
    }

    pub(super) fn stats(&self) -> ZoneStats {
        ZoneStats {
            symbolic_states: widen(self.nodes.len()),
            divergence_states: self.escape_states,
            retained_edges: widen(self.edges.len()),
            automaton_states: self
                .window
                .as_ref()
                .map_or(0, |window| widen(window.state_count())),
            zone_bytes: self.zone_bytes,
        }
    }

    /// The route context, borrowed for one read of the subject.
    pub(super) fn ctx(&self) -> &EvalContext<'b> {
        &*self.ctx
    }

    /// The route context for a subject operation that may update request state.
    pub(super) fn ctx_mut(&mut self) -> &mut EvalContext<'b> {
        &mut *self.ctx
    }

    /// Exact arithmetic under the run's bounds and builder storage.
    pub(super) fn num(&self) -> Numbers<'_> {
        Numbers::under(self.bounds, &self.builder)
    }

    /// A kernel stop as the run's halt: a cancellation is the cancel stop,
    /// any other stop is the refusal that carries it.
    pub(super) fn kernel<T>(&self, result: Result<T, Stop>) -> Result<T, Halt> {
        result.map_err(|stop| self.stopped(stop))
    }

    /// A kernel stop as the run's halt.
    pub(super) fn stopped(&self, stop: Stop) -> Halt {
        match stop {
            Stop::Cancelled { .. } => self.stop(ZoneStop::Cancelled),
            stop => Halt::from(stop),
        }
    }

    /// `halt` with a stop's counts read from this run: a stop raised by a
    /// conversion has no run at hand and carries none.
    pub(super) fn with_counts(&self, halt: Halt) -> Halt {
        match halt {
            Halt::Outcome(searched) => Halt::Outcome(Box::new(match *searched {
                Searched::Stopped { cause, .. } => Searched::Stopped {
                    cause,
                    stats: self.stats(),
                },
                other => other,
            })),
            refusal => refusal,
        }
    }

    pub(super) fn stop(&self, cause: ZoneStop) -> Halt {
        Halt::Outcome(Box::new(Searched::Stopped {
            cause,
            stats: self.stats(),
        }))
    }

    pub(super) fn undecided(&self, cause: ZoneUndecided) -> Halt {
        Halt::Outcome(Box::new(Searched::Undecided {
            cause,
            stats: self.stats(),
        }))
    }

    /// Record the search position a stop reports: a state, step or
    /// candidate index.
    pub(super) fn at(&mut self, kind: &'static str, index: usize) {
        self.ctx.set_position(RoutePosition {
            kind,
            index: widen(index),
        });
    }

    pub(super) fn poll(&self) -> Result<(), Halt> {
        if self.cancel.poll() {
            return Err(self.stop(ZoneStop::Cancelled));
        }
        Ok(())
    }

    /// Check the shared request budget before processing a liveness product
    /// vertex, guard part or covering candidate.
    #[implements("FR-239-AC-9")]
    pub(super) fn live_work(&self) -> Result<(), Halt> {
        let Some(bound) = self.limits.max_check_work else {
            return self.poll();
        };
        self.visited(
            Setting::ZoneCheckMaxCheckWork,
            bound,
            ZoneCheckLimit::MaxCheckWork(bound),
        )
    }

    /// Count one discrete visit of `setting` against `bound`, on the route's
    /// shared counters; an interruption is a cancel stop and a refused visit
    /// is `limit`.
    pub(super) fn visited(
        &self,
        setting: Setting,
        bound: u64,
        limit: ZoneCheckLimit,
    ) -> Result<(), Halt> {
        let counted = counted(self.ctx().route(), setting, bound);
        match counted {
            Ok(()) => Ok(()),
            Err(record) if fsl_foundation::stop_record::is_interruption(&record) => {
                Err(self.stop(ZoneStop::Cancelled))
            }
            Err(record) if record.cause == StopCause::SearchLimit => {
                Err(self.stop(ZoneStop::LimitReached(limit)))
            }
            Err(_) => Err(ZoneCheckRefusal::Fault("zone-search-stop").into()),
        }
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn timed<T>(&self, result: Result<T, TimedStop>) -> Result<T, Halt> {
        result.map_err(|stop| match stop {
            TimedStop::Expansion(_) if self.cancel.cause().is_some() => {
                self.stop(ZoneStop::Cancelled)
            }
            TimedStop::MaxClocks { max_clocks } => self.stop(ZoneStop::LimitReached(
                ZoneCheckLimit::MaxClocks(max_clocks),
            )),
            stop => self.undecided(ZoneUndecided::UndecidedSuccessor(stop)),
        })
    }

    /// Admit each initial before generating the next shape. Consumers may
    /// stop for resources or a lookup, but must defer nested verdicts.
    #[implements("FR-230-AC-78")]
    pub(super) fn visit_starts<T>(
        &mut self,
        mut visit: impl FnMut(
            &mut Self,
            usize,
            fsl_eval::simulation::model::TimedState,
        ) -> Result<Option<T>, Halt>,
    ) -> Result<Option<T>, Halt> {
        // The visitor takes the run mutably, so the enumeration reads through
        // its own context over the same bounds and builder ledger.
        let enumeration = EvalContext::route_root_with_owner(self.bounds, self.builder.clone());
        let timed = self.timed;
        let mut index = 0usize;
        let result = timed.visit_initials(
            |state| match visit(self, index, state) {
                Ok(None) => {
                    index = index
                        .checked_add(1)
                        .ok_or_else(|| Err(Halt::from(ZoneCheckRefusal::Fault("initial-index"))))?;
                    Ok(())
                }
                outcome => Err(outcome),
            },
            &enumeration,
        );
        match result {
            Ok(Ok(())) => Ok(None),
            Ok(Err(outcome)) => outcome,
            Err(TimedStop::Expansion(stop)) if stop.limit().is_none() => {
                self.poll()?;
                Err(stop.into())
            }
            Err(stop) => self.timed(Err(stop)),
        }
    }

    pub(super) fn scaled(&self, value: &Rational) -> Result<BigInt, Halt> {
        let scaled = scaled(&self.num(), value, &self.scale);
        self.kernel(scaled)
    }

    /// The dimension of every zone: the reference clock, the clock places
    /// and, for a TT-2 clause, the horizon clock.
    pub(super) fn dim(&self) -> usize {
        self.timed.places().len()
            + self.auxiliary_timed.map_or(0, |timed| timed.places().len())
            + 1
            + usize::from(self.window.is_some())
    }

    /// The dimension of a refinement product with `candidate_blocks`
    /// independently timed abstract candidates.
    pub(super) fn dim_with_auxiliary_blocks(&self, candidate_blocks: usize) -> usize {
        self.timed.places().len()
            + self
                .auxiliary_timed
                .map_or(0, |timed| timed.places().len() * candidate_blocks)
            + 1
            + usize::from(self.window.is_some())
    }

    /// LU bounds laid out for a zone's concrete clocks, candidate clock
    /// blocks, and optional horizon clock.
    pub(super) fn bounds_for(&self, dim: usize) -> Result<ClockBounds, Halt> {
        let concrete = self.timed.places().len();
        let abstract_clocks = self.auxiliary_timed.map_or(0, |timed| timed.places().len());
        let horizon = usize::from(self.window.is_some());
        let clocks = dim.saturating_sub(1);
        if clocks < concrete + horizon || (abstract_clocks == 0 && clocks != concrete + horizon) {
            return Err(ZoneCheckRefusal::Fault("zone-clock-layout").into());
        }
        let blocks = if abstract_clocks == 0 {
            0
        } else {
            let extra = clocks - concrete - horizon;
            if !extra.is_multiple_of(abstract_clocks) {
                return Err(ZoneCheckRefusal::Fault("zone-clock-layout").into());
            }
            extra / abstract_clocks
        };
        let block_end = concrete + abstract_clocks;
        if self.lower.len() != block_end + horizon {
            return Err(ZoneCheckRefusal::Fault("run-bound-layout").into());
        }
        let mut lower = self.lower[..concrete].to_vec();
        let mut upper = self.upper[..concrete].to_vec();
        for _ in 0..blocks {
            lower.extend_from_slice(&self.lower[concrete..block_end]);
            upper.extend_from_slice(&self.upper[concrete..block_end]);
        }
        if horizon == 1 {
            lower.push(self.lower[block_end].clone());
            upper.push(self.upper[block_end].clone());
        }
        Ok((lower, upper))
    }

    /// Whether the clock `place` holds a valuation at `state`.
    pub(super) fn live_place(
        &self,
        place: &fsl_eval::simulation::model::ClockPlace,
        state: &ModelSimState,
    ) -> Result<bool, Halt> {
        let live = self
            .timed
            .live(place, state, &self.ctx())
            .map_err(TimedStop::Expansion);
        self.timed(live)
    }

    /// The concretisation of `stages` into `target`, or `None` when the path has
    /// none; a kernel stop is a halt, never an absent path.
    pub(super) fn concretised(
        &self,
        stages: &[Stage],
        target: &Target,
    ) -> Result<Option<Concrete>, Halt> {
        match concretise(
            self.timed,
            self.dim() - 1,
            stages,
            target,
            &self.scale,
            &self.ctx(),
        ) {
            Ok(concrete) => Ok(Some(concrete)),
            Err(NotConcretised::Stopped(stop)) => self.kernel(Err(stop)),
            Err(_) => Ok(None),
        }
    }

    /// A copy of `constraints`.
    pub(super) fn copy_constraints(
        &self,
        constraints: &[PlaceConstraint],
    ) -> Result<Vec<PlaceConstraint>, Halt> {
        let copied = copy_constraints(&self.num(), constraints);
        self.kernel(copied)
    }

    /// Intersect `zone` with `constraints`.
    pub(super) fn constrain(
        &self,
        zone: &mut Dbm,
        constraints: &[PlaceConstraint],
    ) -> Result<(), Halt> {
        constrain_at(&self.num(), zone, constraints, &self.scale)
    }

    /// Apply `step`'s clock carries and resets to `zone`.
    pub(super) fn apply_clocks(&self, zone: &mut Dbm, step: &GuardedStep) -> Result<(), Halt> {
        apply_step_clocks(&self.num(), zone, step, &self.scale)
    }

    /// Whether time may elapse at `state`.
    pub(super) fn elapses(&mut self, state: &ModelSimState) -> Result<bool, Halt> {
        if self.timed.tick_period().is_some() {
            return Ok(false);
        }
        let read = self.timed.is_urgent(state, &mut *self.ctx);
        Ok(!self.timed(read)?)
    }

    /// Let dense clocks and auxiliary run clocks elapse, keeping timed
    /// abstract clocks fixed when their source is an abstract tick.
    pub(super) fn up_zone(&self, zone: &mut Dbm) -> Result<(), Halt> {
        let Some(auxiliary) = self
            .auxiliary_timed
            .filter(|auxiliary| auxiliary.tick_period().is_some())
        else {
            zone.up();
            return Ok(());
        };
        let concrete = self.timed.places().len();
        let horizon = usize::from(self.window.is_some());
        let clocks = zone.dim().saturating_sub(1);
        let blocks = if auxiliary.places().is_empty() {
            0
        } else {
            clocks
                .saturating_sub(concrete + horizon)
                .checked_div(auxiliary.places().len())
                .unwrap_or(0)
        };
        self.up_zone_with_blocks(zone, blocks)
    }

    pub(super) fn up_zone_with_blocks(&self, zone: &mut Dbm, blocks: usize) -> Result<(), Halt> {
        let Some(auxiliary) = self
            .auxiliary_timed
            .filter(|auxiliary| auxiliary.tick_period().is_some())
        else {
            zone.up();
            return Ok(());
        };
        let concrete = self.timed.places().len();
        let abstract_start = concrete + 1;
        let abstract_end = abstract_start + blocks * auxiliary.places().len();
        let clocks: Vec<_> = (1..zone.dim())
            .filter(|clock| *clock < abstract_start || *clock >= abstract_end)
            .collect();
        zone.up_clocks(&clocks)?;
        Ok(())
    }

    /// `zone` intersected with `state`'s invariants, let time elapse unless
    /// `state` is urgent, and intersected with them again.
    pub(super) fn settle(&mut self, state: &ModelSimState, zone: &mut Dbm) -> Result<(), Halt> {
        let scale = self.scale.clone();
        self.settle_at(state, zone, &scale)
    }

    /// [`Self::settle`] with bounds in units of `1 / factor`.
    #[implements("FR-230-AC-78")]
    pub(super) fn settle_at(
        &mut self,
        state: &ModelSimState,
        zone: &mut Dbm,
        factor: &BigInt,
    ) -> Result<(), Halt> {
        let read = self.timed.invariants(state, &mut *self.ctx);
        let invariants = self.timed(read)?;
        constrain_at(&self.num(), zone, &invariants, factor)?;
        if !zone.is_empty() && self.elapses(state)? {
            self.up_zone(zone)?;
            constrain_at(&self.num(), zone, &invariants, factor)?;
        }
        self.free_inactive_banks(state, zone)
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn free_inactive_banks(
        &mut self,
        state: &ModelSimState,
        zone: &mut Dbm,
    ) -> Result<(), Halt> {
        if self.timed.has_nested_banks() && !zone.is_empty() {
            let mask =
                fsl_eval::simulation::model::TimedSystem::live_mask(self.timed, state, self.ctx());
            let mask = self.timed(mask)?;
            for (i, live) in mask.into_iter().enumerate() {
                if self.timed.bank_start(i).is_some() && !live {
                    zone.free(i + 1)?;
                }
            }
        }
        Ok(())
    }

    /// The symbolic successors of `(state, zone)` in canonical order, each
    /// with its step's and part's indices among `state`'s guarded steps, and
    /// whether the step is the tick operation of a tick source. Bounds are
    /// in units of `1 / factor`; a clock past the places is untouched but
    /// for elapsing time.
    pub(super) fn successors(
        &mut self,
        state: &ModelSimState,
        zone: &Dbm,
        factor: &BigInt,
    ) -> Result<Vec<Successor>, Halt> {
        let mut found = Vec::new();
        for mut successor in self.positions_raw(state, zone, factor)? {
            self.settle_at(&successor.state, &mut successor.zone, factor)?;
            if !successor.zone.is_empty() {
                found.push(successor);
            }
        }
        Ok(found)
    }

    /// The concrete steps at their post-instant, before a common delay at
    /// the target. Timed refinement applies its mapped abstract clock
    /// guards and resets at this boundary before settling the target zone.
    pub(super) fn positions(
        &mut self,
        state: &ModelSimState,
        zone: &Dbm,
        factor: &BigInt,
    ) -> Result<Vec<Successor>, Halt> {
        self.positions_raw(state, zone, factor)
    }

    /// [`Self::successors`] at the instant of each step: the valuations
    /// the step reaches before time elapses at its target, which a claim
    /// automaton reads at the step's position.
    fn positions_raw(
        &mut self,
        state: &ModelSimState,
        zone: &Dbm,
        factor: &BigInt,
    ) -> Result<Vec<Successor>, Halt> {
        let mut found = Vec::new();
        for (index, step) in self.steps_for(state)?.iter().enumerate() {
            self.at("step", index);
            let read = self.timed.invariants(step.post(), &mut *self.ctx);
            let target = self.timed(read)?;
            let tick = self
                .timed
                .tick_of(step.operation())
                .is_some_and(|period| !not_positive(period));
            for (part_index, part) in step.parts().iter().enumerate() {
                self.poll()?;
                self.at("candidate", part_index);
                let mut next = zone.clone();
                let num = self.num();
                constrain_at(&num, &mut next, part, factor)?;
                if next.is_empty() {
                    continue;
                }
                apply_step_clocks(&num, &mut next, step, factor)?;
                constrain_at(&num, &mut next, &target, factor)?;
                if next.is_empty() {
                    continue;
                }
                found.push(Successor {
                    step: index,
                    part: part_index,
                    state: step.post().clone(),
                    zone: next,
                    tick,
                });
            }
        }
        Ok(found)
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn search(&mut self) -> Result<Searched, Halt> {
        let dim = self.dim();
        let mut queue = VecDeque::new();
        let mut roots = Vec::new();
        let mut graph_initials = Vec::new();
        let mut delayed_deadlock = false;
        // A later nested shape can exceed the live-clock bound. Keep doing
        // funded insertion in order, but judge only after the last shape.
        let defer = self.timed.has_nested_banks() && !matches!(self.judged, Judged::StateGraph);
        self.visit_starts::<()>(|run, index, state| {
            if run.window.is_some() && run.limits.max_automaton_states == 0 {
                return Err(
                    run.stop(ZoneStop::LimitReached(ZoneCheckLimit::MaxAutomatonStates(
                        0,
                    ))),
                );
            }
            let discrete = state.discrete().clone();
            let mut zone = Dbm::zero(dim);
            // Position 0 is read at time 0, before time elapses.
            let q = match run.window {
                Some(_) => {
                    let zero = run.num().zero()?;
                    run.window_position(None, &discrete, Stamp::At(&zero), false)?
                }
                None => 0,
            };
            run.settle(&discrete, &mut zone)?;
            if zone.is_empty() {
                return Ok(None);
            }
            if matches!(run.judged, Judged::StateGraph) {
                match run.insert_at(discrete, q, zone, Some(index), None)? {
                    Inserted::New(node) => {
                        roots.push(node);
                        graph_initials.push(node);
                        queue.push_back(node);
                    }
                    Inserted::Covered(node) => graph_initials.push(node),
                }
            } else if let Some(node) = run.insert(discrete, q, zone, Some(index), None)? {
                roots.push(node);
                queue.push_back(node);
                if !defer {
                    delayed_deadlock |= run.judged(node)?;
                }
            }
            Ok(None)
        })?;
        if defer {
            for &node in &roots {
                self.poll()?;
                delayed_deadlock |= self.judged(node)?;
            }
        }
        if roots.is_empty() {
            return Err(self.undecided(TimedVacuity::NoInitialState.into()));
        }
        while let Some(node) = queue.pop_front() {
            self.at("state", node);
            self.poll()?;
            let mut created = Vec::new();
            if let Err(halt) = self.expand(node, &mut created) {
                self.keep_undecided(halt)?;
            }
            for new in created {
                queue.push_back(new);
                delayed_deadlock |= self.judged(new)?;
            }
        }
        if matches!(self.judged, Judged::StateGraph) {
            return Ok(Searched::Graph {
                initials: graph_initials,
                stats: self.stats(),
            });
        }
        // FR-240: the time-lock-freedom item's search runs on the completed
        // graph, before vacuity, which bars a proof only.
        if matches!(self.judged, Judged::TimeLockFreedom) {
            if let Some(counterexample) = self.first_time_lock()? {
                return Ok(Searched::Violated {
                    counterexample: Box::new(counterexample),
                    stats: self.stats(),
                });
            }
        }
        // Vacuity (ADR-026 TD-6): an initial state with a time-divergent
        // behaviour, this route's evidence for the timed outcome layer.
        let admitted = admitted_start(roots.len(), || {
            for &root in &roots {
                let escape = match self.node_escape(root) {
                    Ok(escape) => escape,
                    Err(halt) => {
                        // The check meets a node the search left unexpanded:
                        // the item is undecided by the first cause.
                        self.keep_undecided(halt)?;
                        let cause = self
                            .first_undecided
                            .take()
                            .ok_or(ZoneCheckRefusal::Fault("undecided-cause"))?;
                        return Err(self.undecided(cause));
                    }
                };
                if escape.diverges {
                    return Ok(Some((root, escape.witness)));
                }
            }
            Ok::<_, Halt>(None)
        })?;
        match admitted {
            Err(vacuity) => Err(self.undecided(vacuity.into())),
            // STD-493: a deadlock reached only by waiting at a quiescent
            // state has no counterexample form (FR-236 gives `final_delay`
            // to time-locks only), so it is neither proved away nor refuted.
            Ok(_) if delayed_deadlock => Err(self.undecided(ZoneUndecided::DeadlockAfterDelay)),
            // ADR-024 WA-4: an admitted behaviour read a window short of
            // data, which the evaluator reports `InsufficientData`.
            Ok(_) if self.first_undecided.is_some() => {
                let cause = self
                    .first_undecided
                    .take()
                    .ok_or(ZoneCheckRefusal::Fault("undecided-cause"))?;
                Err(self.undecided(cause))
            }
            // FR-160: a symmetry-reduced graph has no certificate.
            Ok(_) if self.reduced && !matches!(self.judged, Judged::Liveness(_)) => {
                Ok(Searched::HoldsReduced {
                    stats: self.stats(),
                })
            }
            Ok((root, witness)) => {
                // FR-240: a claim decided on the liveness product, once
                // the subject admits a behaviour; its proof is the
                // product's (FR-244).
                if matches!(self.judged, Judged::Liveness(_)) {
                    let proof = match self.liveness(self.build_certificate)? {
                        Liveness::Violated(counterexample) => {
                            return Ok(Searched::Violated {
                                counterexample,
                                stats: self.stats(),
                            });
                        }
                        // FR-160: a proof under a symmetry, here over one
                        // instance of each orbit, has no certificate.
                        Liveness::Proved(..) if self.reduced => {
                            return Ok(Searched::HoldsReduced {
                                stats: self.stats(),
                            });
                        }
                        Liveness::Proved(products, admission, non_zeno) => {
                            if self.build_certificate {
                                self.live_certificate(products, admission)?
                            } else {
                                return Ok(Searched::HoldsUnchecked {
                                    non_zeno,
                                    stats: self.stats(),
                                });
                            }
                        }
                    };
                    return Ok(Searched::Holds {
                        proof: Box::new(proof),
                        stats: self.stats(),
                    });
                }
                if !self.build_certificate {
                    return Ok(Searched::HoldsUnchecked {
                        non_zeno: None,
                        stats: self.stats(),
                    });
                }
                let witness = witness.ok_or(ZoneCheckRefusal::Fault("divergence-witness"))?;
                let time_lock = matches!(self.judged, Judged::TimeLockFreedom);
                let proof = self.certificate(&roots, root, &witness, time_lock)?;
                Ok(Searched::Holds {
                    proof: Box::new(proof),
                    stats: self.stats(),
                })
            }
        }
    }

    /// Store `(state, q, zone)` unless a stored state with equal `state`
    /// and `q` covers it: the new node, or `None` with the covering node
    /// recorded through `arrival`.
    pub(super) fn insert(
        &mut self,
        state: ModelSimState,
        q: usize,
        zone: Dbm,
        initial: Option<usize>,
        arrival: Option<ZoneArrival>,
    ) -> Result<Option<usize>, Halt> {
        Ok(match self.insert_at(state, q, zone, initial, arrival)? {
            Inserted::New(node) => Some(node),
            Inserted::Covered(_) => None,
        })
    }

    /// [`Self::insert`], naming the covering node when the state is
    /// covered. A covered state is charged to no storage budget, so the
    /// coverage test comes before the charge.
    #[implements("FR-239-AC-16")]
    #[implements("FR-230-AC-78")]
    pub(super) fn insert_at(
        &mut self,
        state: ModelSimState,
        q: usize,
        zone: Dbm,
        initial: Option<usize>,
        arrival: Option<ZoneArrival>,
    ) -> Result<Inserted, Halt> {
        let (state, mut zone, permutation) = self.canonical(state, zone)?;
        // A place that is not live at the state (an absent or dropped
        // `Option<Clock>`, a union case that does not hold) has no valuation
        // (FR-230 "Presence bit"): its dimension is free, so nodes differing
        // only in a dead clock are one.
        let mask = if self.timed.has_nested_banks() {
            Some(self.timed(self.timed.live_mask(&state, &self.ctx()))?)
        } else {
            None
        };
        for (index, place) in self.timed.places().iter().enumerate() {
            if !mask
                .as_ref()
                .map_or_else(|| self.live_place(place, &state), |mask| Ok(mask[index]))?
            {
                zone.free(index + 1)?;
            }
        }
        let (mut key, _) = self
            .timed
            .system()
            .state_key(&state, IdentityLimits::default(), &self.ctx())
            .map_err(|_| ZoneCheckRefusal::Fault("state-key"))?;
        key.extend_from_slice(&widen(q).to_be_bytes());
        if let Some(stored) = self.passed.get(&key) {
            let (lower, upper) = self.bounds_for(zone.dim())?;
            for &candidate in stored {
                if zone.alu_covered_by(&self.nodes[candidate].zone, &lower, &upper)? {
                    if let Some(arrival) = arrival {
                        self.retain(SymbolicEdge {
                            from: arrival.from,
                            to: candidate,
                            covering: true,
                            step: arrival.step,
                            piece: arrival.piece,
                            death: arrival.death,
                        })?;
                    }
                    return Ok(Inserted::Covered(candidate));
                }
            }
        }
        self.charge_state(&zone)?;
        let index = self.nodes.len();
        self.nodes.push(SymbolicNode {
            state,
            zone,
            initial,
            locked: false,
            q,
            permutation,
        });
        self.keys.push(key.clone());
        self.expanded.push(false);
        self.out.push(Vec::new());
        self.passed.entry(key).or_default().push(index);
        let parent = match arrival {
            Some(arrival) => {
                self.retain(SymbolicEdge {
                    from: arrival.from,
                    to: index,
                    covering: false,
                    step: arrival.step,
                    piece: arrival.piece,
                    death: arrival.death,
                })?;
                Some(self.edges.len() - 1)
            }
            None => None,
        };
        self.parent.push(parent);
        Ok(Inserted::New(index))
    }

    /// `(state, zone)` canonicalised under the run's group, with the
    /// permutation applied ([`canonical_symbolic_state`]).
    fn canonical(
        &self,
        state: ModelSimState,
        zone: Dbm,
    ) -> Result<(ModelSimState, Dbm, Permutation), Halt> {
        if self.group.is_trivial() {
            return Ok((state, zone, Permutation::identity()));
        }
        Ok(canonical_symbolic_state(
            self.timed,
            &self.group,
            &state,
            &zone,
            &self.ctx(),
        )?)
    }

    /// `zone` with each object's clocks moved to those of the object
    /// `permutation` maps it to (FSpec FR-430).
    pub(super) fn renamed(&self, zone: &Dbm, permutation: &Permutation) -> Result<Dbm, Halt> {
        Ok(renamed_zone(self.timed, zone, permutation)?)
    }

    /// Charge one stored symbolic state with `zone` against
    /// `max_symbolic_states` and `max_zone_bytes`, counting the search's
    /// states and every divergence check's together.
    pub(super) fn charge_state(&mut self, zone: &Dbm) -> Result<(), Halt> {
        self.charge_vertex(zone_bytes(zone))
    }

    /// Charge one stored symbolic state of `bytes` zone bytes against
    /// `max_symbolic_states` and `max_zone_bytes`.
    #[implements("FR-239-AC-14")]
    pub(super) fn charge_vertex(&mut self, bytes: u64) -> Result<(), Halt> {
        self.visited(
            Setting::ZoneCheckMaxSymbolicStates,
            self.limits.max_symbolic_states,
            ZoneCheckLimit::MaxSymbolicStates(self.limits.max_symbolic_states),
        )?;
        self.charge_bytes(bytes)
    }

    /// Charge `bytes` of stored zones against `max_zone_bytes`.
    #[implements("FR-239-AC-14")]
    pub(super) fn charge_bytes(&mut self, bytes: u64) -> Result<(), Halt> {
        self.poll()?;
        let total = self
            .zone_bytes
            .saturating_add(self.carried.bytes)
            .saturating_add(bytes);
        let reserved = if let Some(lease) = self.zone_lease.as_mut() {
            lease.resize(total)
        } else {
            self.zone_storage.reserve(total).map(|lease| {
                self.zone_lease = Some(lease);
            })
        };
        reserved.map_err(|_| {
            self.stop(ZoneStop::LimitReached(ZoneCheckLimit::MaxZoneBytes(
                self.limits.max_zone_bytes,
            )))
        })?;
        self.zone_bytes += bytes;
        Ok(())
    }

    /// Charge one symbolic transition against `max_symbolic_transitions`,
    /// the search's and every divergence check's together.
    #[implements("FR-239-AC-14")]
    pub(super) fn charge_edge(&mut self) -> Result<(), Halt> {
        self.visited(
            Setting::ZoneCheckMaxSymbolicTransitions,
            self.limits.max_symbolic_transitions,
            ZoneCheckLimit::MaxSymbolicTransitions(self.limits.max_symbolic_transitions),
        )
    }

    /// The symbolic transitions `max_symbolic_transitions` leaves, which
    /// FR-241's loop elimination may keep as constraints at once.
    pub(super) fn transitions_left(&self) -> u64 {
        self.limits
            .max_symbolic_transitions
            .saturating_sub(self.spent().edges)
    }

    /// Charge against the shared budgets what the item's earlier searches
    /// charged.
    pub(super) fn carry(&mut self, spent: Spent) {
        self.carried = spent;
    }

    /// What the item has charged against the shared budgets, this search's
    /// and the earlier ones' together.
    pub(super) fn spent(&self) -> Spent {
        Spent {
            states: widen(self.nodes.len())
                .saturating_add(self.escape_states)
                .saturating_add(self.carried.states),
            edges: widen(self.edges.len())
                .saturating_add(self.escape_edges)
                .saturating_add(self.carried.edges),
            bytes: self.zone_bytes.saturating_add(self.carried.bytes),
        }
    }

    /// Count a state a divergence check stored, once charged.
    pub(super) fn escape_state(&mut self) {
        self.escape_states += 1;
    }

    /// Count a transition a divergence check stored, once charged.
    pub(super) fn escape_edge(&mut self) {
        self.escape_edges += 1;
    }

    fn retain(&mut self, edge: SymbolicEdge) -> Result<(), Halt> {
        self.charge_edge()?;
        let (from, _) = edge.ends();
        if let Some(out) = self.out.get_mut(from) {
            out.push(self.edges.len());
        }
        self.edges.push(edge);
        Ok(())
    }

    /// The guarded steps of `node`'s model state, computed once.
    pub(super) fn steps_of(&mut self, node: usize) -> Result<Vec<GuardedStep>, Halt> {
        let state = self.nodes[node].state.clone();
        self.steps_for(&state)
    }

    /// The guarded steps of `state`, computed once per model state. A state
    /// whose expansion evaluated a guard undefined settles nothing from its
    /// steps (ADR-018 UE-6): the search is undecided unless the route
    /// refutes it first through [`Self::undefined_of`].
    #[implements("FR-239-AC-15")]
    pub(super) fn steps_for(&mut self, state: &ModelSimState) -> Result<Vec<GuardedStep>, Halt> {
        let expanded = self.expanded_steps(state)?;
        match expanded.undefined {
            // The route refutes an undefined guard when it enters the
            // state, so what reads the steps after (divergence, the
            // counterexample's path) reads the guard as a disabled step.
            Some(_) if self.refutes_undefined_guards() => Ok(expanded.steps),
            Some(finding) => Err(self.undecided(ZoneUndecided::UndecidedSuccessor(
                TimedStop::Undefined(Box::new(finding)),
            ))),
            // A refused contract conjunction leaves the successor relation
            // not exactly known (ADR-018 V-6): the node is undecided on
            // every route, and nothing is settled from its steps.
            None => match expanded.refused {
                Some(finding) => Err(self.undecided(ZoneUndecided::UndecidedSuccessor(
                    self.timed.refused_stop(finding),
                ))),
                None => Ok(expanded.steps),
            },
        }
    }

    /// Whether the route refutes a state whose step guard is undefined as
    /// it enters the state ([`Self::badness`] for a claim or deadlock-freedom
    /// item, the liveness product's `take` without a fairness). Every other
    /// route is undecided there (ADR-018 UE-6).
    pub(super) fn refutes_undefined_guards(&self) -> bool {
        match &self.judged {
            Judged::Claim(_) | Judged::DeadlockFreedom => true,
            Judged::Liveness(claim) => claim.clause.fairness().is_empty(),
            Judged::StateGraph
            | Judged::SourceClosure
            | Judged::TimeLockFreedom
            | Judged::Refinement => false,
        }
    }

    /// The first undefined finding of `state`'s expansion (ADR-018 UE-6) as
    /// the locus and cause an undefined evaluation names.
    #[implements("FR-239-AC-11")]
    pub(super) fn undefined_of(
        &mut self,
        state: &ModelSimState,
    ) -> Result<Option<(UndefinedLocus, fsl_eval::temporal::UndefinedCause)>, Halt> {
        let expanded = self.expanded_steps(state)?;
        Ok(expanded.undefined.and_then(|finding| {
            undefined_finding(std::slice::from_ref(&finding))
                .map(|(locus, _, cause)| (locus, cause))
        }))
    }

    fn expanded_steps(
        &mut self,
        state: &ModelSimState,
    ) -> Result<fsl_eval::simulation::model::GuardedSteps, Halt> {
        let key = self.key(state)?;
        if let Some(steps) = self.steps.get(&key) {
            return Ok(steps.clone());
        }
        let read = self.timed.guarded_expansion(state, &mut *self.ctx);
        let steps = self.timed(read)?;
        #[cfg(any(test, feature = "test-support"))]
        let steps = fsl_engine_kernel::model_check::scripted::apply_guarded_for_test(state, steps);
        let mut steps = steps;
        if matches!(self.judged, Judged::StateGraph) {
            // The state-graph route retains the undefined guard and
            // explores no step past it.
            if let Some(finding) = steps.undefined.clone() {
                let stop = self.timed.undefined_stop(finding, self.ctx());
                match stop {
                    TimedStop::Undecided(reading) if reading.cause.is_some() => {
                        self.undefined.push((key.clone(), *reading));
                        steps = fsl_eval::simulation::model::GuardedSteps {
                            steps: Vec::new(),
                            undefined: None,
                            refused: None,
                        };
                    }
                    stop => return self.timed(Err(stop)),
                }
            }
        }
        self.steps.insert(key, steps.clone());
        Ok(steps)
    }

    /// `state`'s state-key bytes.
    pub(super) fn key(&self, state: &ModelSimState) -> Result<Vec<u8>, Halt> {
        self.timed
            .system()
            .state_key(state, IdentityLimits::default(), &self.ctx())
            .map(|(key, _)| key)
            .map_err(|_| ZoneCheckRefusal::Fault("state-key").into())
    }

    /// Expand `node` once, pushing the nodes it creates onto `created` in
    /// canonical order: those pushed before a halt are kept.
    fn expand(&mut self, node: usize, created: &mut Vec<usize>) -> Result<(), Halt> {
        if self.expanded[node] {
            return Ok(());
        }
        self.expanded[node] = true;
        let state = self.nodes[node].state.clone();
        let zone = self.nodes[node].zone.clone();
        let q = self.nodes[node].q;
        let scale = self.scale.clone();
        // With no automaton, and once a TT-2 automaton state has decided
        // every obligation, past the formula's horizon (FR-242, ADR-026
        // EZ-9), a step reads no position: the automaton state stays, no
        // atom is read and no piece of the horizon axis splits the zone,
        // whose horizon clock no longer matters. The zone graph goes on, so
        // the certificate keeps its edges and its `admitted` path.
        let frozen = self.window.as_ref().is_none_or(|window| window.decided(q));
        if frozen {
            let horizon = self.window.as_ref().map(|_| self.timed.places().len() + 1);
            for mut successor in self.successors(&state, &zone, &scale)? {
                if let Some(h) = horizon {
                    successor.zone.free(h)?;
                }
                let arrival = ZoneArrival {
                    from: node,
                    step: Some((successor.step, successor.part)),
                    piece: None,
                    death: false,
                };
                if let Some(new) =
                    self.insert(successor.state, q, successor.zone, None, Some(arrival))?
                {
                    created.push(new);
                }
            }
            return Ok(());
        }
        let Some(window) = self.window.as_ref() else {
            return Err(ZoneCheckRefusal::Fault("window").into());
        };
        let tail = window.state(q).is_some_and(|state| state.tail);
        let timed = self.timed;
        let period = timed.tick_period();
        let pieces = Rc::clone(&self.pieces);
        let zero = self.num().zero()?;
        // A step's position, read on each piece of the horizon axis, or
        // under a tick source after its tick; none in the idle tail, which
        // takes no further step.
        let positions = if tail {
            Vec::new()
        } else {
            self.positions(&state, &zone, &scale)?
        };
        let terminal = positions.is_empty();
        for successor in positions {
            for (piece, (constraints, stamp)) in pieces.iter().enumerate() {
                let mut at = successor.zone.clone();
                self.constrain(&mut at, constraints)?;
                if at.is_empty() {
                    continue;
                }
                let advance = match (period, successor.tick) {
                    (Some(period), true) => period,
                    _ => &zero,
                };
                let stamp = match period {
                    Some(_) => Stamp::After(advance),
                    None => Stamp::At(stamp),
                };
                let read = self.window_step(q, &successor.state, stamp, false)?;
                self.settle(&successor.state, &mut at)?;
                if at.is_empty() {
                    continue;
                }
                let arrival = ZoneArrival {
                    from: node,
                    step: Some((successor.step, successor.part)),
                    piece: period.is_none().then_some(piece),
                    death: false,
                };
                if let Some(new) =
                    self.insert(successor.state.clone(), read, at, None, Some(arrival))?
                {
                    created.push(new);
                }
            }
        }
        // The behaviour may idle: under a dense source at a quiescent state,
        // a stutter position after a delay; under a tick source at a
        // terminal state, whose stutter step is a tick (FR-231). Either
        // leaves it in the idle tail.
        let idles = match period {
            Some(_) => tail || terminal,
            None => {
                let read = self.timed.is_quiescent(&state, &mut *self.ctx);
                self.timed(read)? && self.elapses(&state)?
            }
        };
        if idles {
            for (piece, (constraints, stamp)) in pieces.iter().enumerate() {
                let mut at = zone.clone();
                self.constrain(&mut at, constraints)?;
                if at.is_empty() {
                    continue;
                }
                let stamp = match period {
                    Some(period) => Stamp::After(period),
                    None => Stamp::At(stamp),
                };
                let read = self.window_step(q, &state, stamp, true)?;
                self.settle(&state, &mut at)?;
                let arrival = ZoneArrival {
                    from: node,
                    step: None,
                    piece: period.is_none().then_some(piece),
                    death: false,
                };
                if let Some(new) = self.insert(state.clone(), read, at, None, Some(arrival))? {
                    created.push(new);
                }
            }
        }
        Ok(())
    }

    /// The automaton state a position reads from `q`.
    fn window_step(
        &mut self,
        q: usize,
        state: &ModelSimState,
        stamp: Stamp<'_>,
        stutter: bool,
    ) -> Result<usize, Halt> {
        self.window_position(Some(q), state, stamp, stutter)
    }

    /// The automaton state position 0 (`from` = `None`) or a later position
    /// reads at `state` and time stamp `stamp`, each atom read through the
    /// claim's letters for the instance it names.
    fn window_position(
        &mut self,
        from: Option<usize>,
        state: &ModelSimState,
        stamp: Stamp<'_>,
        stutter: bool,
    ) -> Result<usize, Halt> {
        let Judged::Claim(claim) = &self.judged else {
            return Err(ZoneCheckRefusal::Fault("window-claim").into());
        };
        let read = {
            let window = self
                .window
                .as_mut()
                .ok_or(ZoneCheckRefusal::Fault("window"))?;
            let ctx: &mut EvalContext<'_> = &mut *self.ctx;
            let mut atoms = |instance: usize, atom| {
                let instance = claim
                    .instances
                    .get(instance)
                    .ok_or(WindowAtomStop::Instance)?;
                claim
                    .letters
                    .atom(atom, instance, state, ctx)
                    .map_err(|stop| WindowAtomStop::Letter(Box::new(stop)))
            };
            match from {
                None => window.initial(&mut atoms, self.bounds, &self.builder),
                Some(q) => window.step(q, stamp, stutter, &mut atoms, self.bounds, &self.builder),
            }
        };
        self.read(read)
    }

    /// The automaton state of a [`Read`], or the halt it names.
    fn read(&self, read: Read) -> Result<usize, Halt> {
        match read {
            Read::State(q) => Ok(q),
            Read::Fault(WindowFault::UnknownState) => {
                Err(ZoneCheckRefusal::Fault("window-state").into())
            }
            Read::Fault(_) => Err(ZoneCheckRefusal::Fault("window-stamp").into()),
            Read::Atom(stop) => Err(ZoneCheckRefusal::Atom(stop.to_string()).into()),
            Read::Stopped(TimedClaimError::Automaton(AutomatonError::Cancelled(_))) => {
                Err(self.stop(ZoneStop::Cancelled))
            }
            Read::Stopped(error) => Err(error.into()),
            Read::AutomatonStates => Err(self.stop(ZoneStop::LimitReached(
                ZoneCheckLimit::MaxAutomatonStates(self.limits.max_automaton_states),
            ))),
        }
    }

    /// [`Self::judge`], where a node that ends undecided stays unexpanded and
    /// the search goes on (FR-239 "Undecided nodes in one search").
    #[implements("FR-239-AC-15")]
    fn judged(&mut self, node: usize) -> Result<bool, Halt> {
        match self.judge(node) {
            Ok(delayed) => Ok(delayed),
            Err(halt) => {
                self.keep_undecided(halt)?;
                self.expanded[node] = true;
                Ok(false)
            }
        }
    }

    /// Keep the first cause of an undecided node of a search that judges
    /// each node alone, and let the search go on. Any other halt, and every
    /// halt of a search that reads its whole graph, ends the search.
    #[implements("FR-239-AC-15")]
    fn keep_undecided(&mut self, halt: Halt) -> Result<(), Halt> {
        if !matches!(self.judged, Judged::Claim(_) | Judged::DeadlockFreedom) {
            return Err(halt);
        }
        match halt {
            Halt::Outcome(searched) => match *searched {
                Searched::Undecided {
                    cause:
                        cause @ (ZoneUndecided::UndecidedSuccessor(_)
                        | ZoneUndecided::InsufficientData(_)),
                    ..
                } => {
                    self.first_undecided.get_or_insert(cause);
                    Ok(())
                }
                other => Err(Halt::Outcome(Box::new(other))),
            },
            refusal @ Halt::Refusal(_) => Err(refusal),
        }
    }

    /// Judge a new node: end the run on an admitted violation, mark a locked
    /// one. `true` when the node is a deadlock reached only after a delay.
    fn judge(&mut self, node: usize) -> Result<bool, Halt> {
        let badness = match self.badness(node)? {
            Some(Ok(badness)) => badness,
            Some(Err(())) => return Ok(true),
            None => {
                self.note_insufficient(node)?;
                return Ok(false);
            }
        };
        let escape = self.node_escape(node)?;
        let found = admitted_refutation(escape.diverges, || {
            self.counterexample(node, badness, escape)
        })?;
        let Some(counterexample) = found else {
            // Every behaviour through it is Zeno: the violation holds
            // vacuously and the time-lock-freedom item reports it.
            self.nodes[node].locked = true;
            return Ok(false);
        };
        Err(Halt::Outcome(Box::new(Searched::Violated {
            counterexample: Box::new(counterexample),
            stats: self.stats(),
        })))
    }

    /// Keep the first instance an admitted behaviour through `node` read
    /// short of data for: with no violation, the evaluator reports that
    /// behaviour `InsufficientData`, never `Holds`.
    fn note_insufficient(&mut self, node: usize) -> Result<(), Halt> {
        let Some(at) = self
            .window
            .as_ref()
            .and_then(|window| window.insufficient(self.nodes[node].q))
        else {
            return Ok(());
        };
        let diverges = self.node_escape(node)?.diverges;
        let Some(at) = admitted_refutation(diverges, || Ok::<_, Halt>(at))? else {
            // Every behaviour through it is Zeno: as a violation on
            // time-locked valuations, it is kept `locked`, which the
            // certificate checker confirms (FR-245).
            self.nodes[node].locked = true;
            return Ok(());
        };
        if self.first_undecided.is_none() {
            let instance = self
                .claim()
                .and_then(|claim| claim.instances.get(at))
                .cloned()
                .ok_or(ZoneCheckRefusal::Fault("window-instance"))?;
            self.first_undecided = Some(ZoneUndecided::InsufficientData(instance));
        }
        Ok(())
    }

    /// FR-240's test from `node`.
    pub(super) fn node_escape(&mut self, node: usize) -> Result<Escape, Halt> {
        let state = self.nodes[node].state.clone();
        let zone = self.nodes[node].zone.clone();
        let scale = self.scale.clone();
        let (lower, upper) = self.bounds_for(zone.dim())?;
        self.escape(&state, &zone, &scale, &lower, &upper)
    }

    /// Whether `node` violates the item: `Some(Err(()))` for a deadlock only
    /// after a delay.
    #[allow(
        clippy::type_complexity,
        reason = "no violation, a violation, or one only after a delay"
    )]
    #[implements("FR-239-AC-11")]
    fn badness(&mut self, node: usize) -> Result<Option<Result<Badness, ()>>, Halt> {
        // ADR-018 UE-6: a step guard with no value at the node's state is
        // read as a disabled step by the expansion, so the node is refuted
        // as an undefined evaluation before any verdict reads its steps.
        if self.refutes_undefined_guards() {
            let state = self.nodes[node].state.clone();
            if let Some((locus, cause)) = self.undefined_of(&state)? {
                let instance = self
                    .claim()
                    .and_then(|claim| claim.instances.first().cloned());
                return Ok(Some(Ok(Badness::Undefined(instance, cause, locus))));
            }
        }
        let claim = match &self.judged {
            Judged::Claim(claim) => claim,
            Judged::StateGraph | Judged::SourceClosure => return Ok(None),
            Judged::DeadlockFreedom => return self.deadlock(node),
            Judged::TimeLockFreedom | Judged::Liveness(_) | Judged::Refinement => return Ok(None),
        };
        if let Some(window) = &self.window {
            // A TT-2 clause is decided by its automaton state.
            let q = self.nodes[node].q;
            let instance = |at: usize| {
                claim
                    .instances
                    .get(at)
                    .cloned()
                    .ok_or(ZoneCheckRefusal::Fault("window-instance"))
            };
            if let Some(undefined) = window.undefined(q) {
                return Ok(Some(Ok(Badness::Undefined(
                    Some(instance(undefined.instance)?),
                    undefined.cause.clone(),
                    UndefinedLocus::Atom(FormulaNodeId::from_arena_index(undefined.atom.index())),
                ))));
            }
            return match window.violated(q) {
                Some(at) => Ok(Some(Ok(Badness::False(instance(at)?)))),
                None => Ok(None),
            };
        }
        let atom = claim.atom.ok_or(ZoneCheckRefusal::Fault("claim-atom"))?;
        let evaluator_atom = EvaluatorFormulaNodeId::from_arena_index(atom.index());
        let state = &self.nodes[node].state;
        for instance in &claim.instances {
            let reading = claim
                .letters
                .atom(evaluator_atom, instance, state, &mut *self.ctx)
                .map_err(|stop| ZoneCheckRefusal::Atom(format!("{stop:?}")))?;
            match reading {
                AtomReading::True => {}
                AtomReading::False => return Ok(Some(Ok(Badness::False(instance.clone())))),
                AtomReading::Undefined(cause) => {
                    return Ok(Some(Ok(Badness::Undefined(
                        Some(instance.clone()),
                        cause,
                        UndefinedLocus::Atom(atom),
                    ))));
                }
            }
        }
        Ok(None)
    }

    /// FR-232 over a zone: the deadlocked valuations of a quiescent node.
    #[allow(
        clippy::type_complexity,
        reason = "no deadlock, a deadlock at entry, or one only after a delay"
    )]
    #[implements("FR-124-AC-10", "FR-124-AC-11", "FR-239-AC-17")]
    fn deadlock(&mut self, node: usize) -> Result<Option<Result<Badness, ()>>, Halt> {
        let state = self.nodes[node].state.clone();
        let read = self.timed.is_quiescent(&state, &mut *self.ctx);
        if !self.timed(read)? {
            return Ok(None);
        }
        let dim = self.nodes[node].zone.dim();
        // The valuations from which some step is enabled after a delay.
        let mut enabling = self.enabled(node, dim)?;
        for zone in &mut enabling {
            zone.down();
        }
        let zone = self.nodes[node].zone.clone();
        let uncovered = uncovered(&zone, &enabling)?;
        if uncovered.is_empty() {
            return Ok(None);
        }
        let terminal = self
            .timed
            .system()
            .terminal_class(&state, false, &mut *self.ctx);
        let undefined = match terminal {
            Ok(TerminalClass::Deadlocked) => None,
            Ok(TerminalClass::Undefined { model, cause }) => Some((model, cause)),
            Ok(TerminalClass::Intended | TerminalClass::NotTerminal) => return Ok(None),
            Ok(TerminalClass::Undecided { model }) => {
                return Err(self.undecided(ZoneUndecided::UndecidedSuccessor(
                    TimedStop::Undecided(Box::new(UndecidedReading {
                        site: fsl_eval::simulation::model::TimedSite::Terminal {
                            model: model.identity().to_owned(),
                        },
                        object: None,
                        cause: None,
                        transition: None,
                        location: self.timed.system().terminal_locus(&model),
                    })),
                )));
            }
            Err(stop) => {
                return Err(self.undecided(ZoneUndecided::UndecidedSuccessor(
                    TimedStop::Expansion(stop),
                )));
            }
        };
        // The node's entry valuations: those its real edge, or the initial
        // zero valuation, gives before time elapses.
        let entry = self.entry_zone(node)?;
        for part in &uncovered {
            let mut witness = part.clone();
            intersect(&mut witness, &entry)?;
            if !witness.is_empty() {
                return Ok(Some(Ok(match undefined {
                    Some((model, cause)) => Badness::TerminalUndefined {
                        model,
                        cause,
                        zone: witness,
                    },
                    None => Badness::Deadlock(witness),
                })));
            }
        }
        Ok(Some(Err(())))
    }

    /// The valuations at which some step of `node`'s model state is
    /// enabled (FR-232 "Fairness over time"): a convex part of its guard
    /// holds and its target satisfies the time invariants applying there,
    /// one zone of dimension `dim` per part.
    pub(super) fn enabled(&mut self, node: usize, dim: usize) -> Result<Vec<Dbm>, Halt> {
        let mut enabled = Vec::new();
        for step in self.steps_of(node)? {
            for part in self.enabling_parts(&step)? {
                let mut zone = Dbm::universe(dim);
                self.constrain(&mut zone, &part)?;
                if !zone.is_empty() {
                    enabled.push(zone);
                }
            }
        }
        Ok(enabled)
    }

    /// FR-232's enabledness of `step` over clocks: each convex part of its
    /// guard with the target's time invariants on the clocks the step does
    /// not reset; none when a reset value breaks a target bound, a bound
    /// that is then constant over delays.
    pub(super) fn enabling_parts(
        &mut self,
        step: &GuardedStep,
    ) -> Result<Vec<Vec<PlaceConstraint>>, Halt> {
        let read = self.timed.invariants(step.post(), &mut *self.ctx);
        let target = self.timed(read)?;
        self.enabling_parts_from_target(step, target)
    }

    /// [`Self::enabling_parts`] of a step of `timed`, in its own place
    /// numbering (the abstract side's, for a timed abstract subject).
    pub(super) fn enabling_parts_in(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
    ) -> Result<Vec<Vec<PlaceConstraint>>, Halt> {
        let read = timed.invariants(step.post(), &mut *self.ctx);
        let target = self.timed(read)?;
        self.enabling_parts_from_target(step, target)
    }

    fn enabling_parts_from_target(
        &self,
        step: &GuardedStep,
        target: Vec<PlaceConstraint>,
    ) -> Result<Vec<Vec<PlaceConstraint>>, Halt> {
        let num = self.num();
        let mut pulled_back = Vec::with_capacity(target.len());
        for bound in target {
            if let Some((_, value)) = step
                .resets()
                .iter()
                .find(|(place, _)| *place == bound.place())
            {
                let order = self.kernel(num.order(value, bound.bound()))?;
                let holds = match bound.op() {
                    ClockOp::Less => order.is_lt(),
                    ClockOp::LessOrEqual => order.is_le(),
                    ClockOp::Equal => order.is_eq(),
                    ClockOp::GreaterOrEqual => order.is_ge(),
                    ClockOp::Greater => order.is_gt(),
                };
                if !holds {
                    return Ok(Vec::new());
                }
                continue;
            }
            let place = step
                .carries()
                .iter()
                .find(|(target, _)| *target == bound.place())
                .map_or(bound.place(), |(_, source)| *source);
            pulled_back.push(self.kernel(copy_constraint(&num, place, &bound))?);
        }
        let mut parts = Vec::with_capacity(step.parts().len());
        for part in step.parts() {
            let mut combined = Vec::with_capacity(part.len() + pulled_back.len());
            for constraint in part.iter().chain(&pulled_back) {
                combined.push(self.kernel(copy_constraint(
                    &num,
                    constraint.place(),
                    constraint,
                ))?);
            }
            parts.push(combined);
        }
        Ok(parts)
    }

    /// The node whose real edge created `node`; `None` for an initial one.
    pub(super) fn parent_of(&self, node: usize) -> Option<usize> {
        self.parent[node]
            .and_then(|edge| self.edges.get(edge))
            .filter(|edge| !edge.covering)
            .map(|edge| edge.from)
    }

    /// The valuations `node` is entered at, before time elapses.
    fn entry_zone(&mut self, node: usize) -> Result<Dbm, Halt> {
        let dim = self.nodes[node].zone.dim();
        let state = self.nodes[node].state.clone();
        let read = self.timed.invariants(&state, &mut *self.ctx);
        let invariants = self.timed(read)?;
        let mut zone = match self.parent[node].map(|edge| self.edges[edge].clone()) {
            None => Dbm::zero(dim),
            Some(SymbolicEdge {
                from,
                covering: false,
                step: Some((step, part)),
                ..
            }) => {
                let steps = self.steps_of(from)?;
                let step = steps
                    .get(step)
                    .ok_or(ZoneCheckRefusal::Fault("edge-step"))?;
                let mut zone = self.nodes[from].zone.clone();
                self.constrain(
                    &mut zone,
                    step.parts()
                        .get(part)
                        .ok_or(ZoneCheckRefusal::Fault("edge-part"))?,
                )?;
                apply_step_clocks(&self.num(), &mut zone, step, &self.scale)?;
                zone
            }
            Some(_) => return Err(ZoneCheckRefusal::Fault("entry-parent").into()),
        };
        self.constrain(&mut zone, &invariants)?;
        Ok(zone)
    }

    /// The valuations, at the entry of the first source of `path`, from
    /// which its model steps are taken, each after an admissible delay: the
    /// exact predecessors of every valuation of the quiescent state it ends
    /// at, all of which diverge.
    pub(super) fn pre_path(&mut self, path: &[(ModelSimState, usize, usize)]) -> Result<Dbm, Halt> {
        let mut region = Dbm::universe(self.dim());
        for (source, step, part) in path.iter().rev() {
            let steps = self.steps_for(source)?;
            let step = steps
                .get(*step)
                .ok_or(ZoneCheckRefusal::Fault("path-step"))?;
            let part = step
                .parts()
                .get(*part)
                .ok_or(ZoneCheckRefusal::Fault("path-part"))?;
            let read = self.timed.invariants(step.post(), &mut *self.ctx);
            let target = self.timed(read)?;
            self.constrain(&mut region, &target)?;
            region = preimage_step_clocks(&self.num(), &region, step, &self.scale)?;
            self.constrain(&mut region, part)?;
            let read = self.timed.invariants(source, &mut *self.ctx);
            let invariants = self.timed(read)?;
            self.constrain(&mut region, &invariants)?;
            if self.elapses(source)? {
                region.down();
            }
        }
        Ok(region)
    }

    /// Whether the last valuation of `concrete`, at `state`, has a
    /// time-divergent continuation: FR-240's test from that one point, in
    /// units fine enough to hold it.
    pub(super) fn point_diverges(
        &mut self,
        state: &ModelSimState,
        concrete: &Concrete,
    ) -> Result<bool, Halt> {
        use num_integer::Integer as _;
        let num = self.num();
        let mut factor = self.scale.clone();
        for value in &concrete.last_clocks {
            factor = factor.lcm(&self.kernel(num.to_big(value.denominator()))?);
        }
        let finer = &factor / &self.scale;
        let rescale = |bounds: &[Option<BigInt>]| -> Vec<Option<BigInt>> {
            bounds
                .iter()
                .map(|bound| bound.as_ref().map(|value| value * &finer))
                .collect()
        };
        let places = self.timed.places().len();
        let diverge_horizon = usize::from(self.window.is_some() && self.auxiliary_timed.is_none());
        let mut lower = rescale(&self.lower[..places]);
        let mut upper = rescale(&self.upper[..places]);
        if diverge_horizon == 1 {
            lower.push(self.lower[places].as_ref().map(|bound| bound * &finer));
            upper.push(self.upper[places].as_ref().map(|bound| bound * &finer));
        }
        let mut point = Dbm::universe(places + 1 + diverge_horizon);
        for (place, value) in concrete.last_clocks.iter().take(places).enumerate() {
            let value = self.kernel(scaled(&num, value, &factor))?;
            point.constrain(place + 1, 0, Bound::le(value.clone()))?;
            point.constrain(0, place + 1, Bound::le(-value))?;
        }
        Ok(self
            .escape(state, &point, &factor, &lower, &upper)?
            .diverges)
    }

    /// The stages of the real edges to `node` from its initial node, that
    /// node's initial-state index, and the number of idle-tail stutters
    /// among them.
    pub(super) fn stages_to(
        &mut self,
        node: usize,
    ) -> Result<(usize, Vec<super::concretise::Stage>, usize), Halt> {
        let lifted = self.lifted_to(node)?;
        Ok((lifted.initial, lifted.stages, lifted.stutters))
    }

    /// The real edges to `node` from its initial node, lifted to concrete
    /// states (FSpec FR-430, as FR-161 lifts EN-1's paths): `σ` starts as
    /// the inverse of the permutation that canonicalised the initial state,
    /// each canonical step `t` becomes the concrete step `σ(t)`, and `σ`
    /// becomes `σ ∘ π⁻¹` for the permutation `π` that canonicalised the
    /// step's target. Under the trivial group the path is already concrete.
    pub(super) fn lifted_to(&mut self, node: usize) -> Result<LiftedPath, Halt> {
        let mut chain = Vec::new();
        let mut at = node;
        while let Some(edge_index) = self.parent[at] {
            let edge = self.edges[edge_index].clone();
            if edge.covering {
                return Err(ZoneCheckRefusal::Fault("covering-parent").into());
            }
            chain.push((edge_index, edge.from, at, edge.step, edge.piece));
            at = edge.from;
        }
        chain.reverse();
        let initial = self.nodes[at]
            .initial
            .ok_or(ZoneCheckRefusal::Fault("path-root"))?;
        let trivial = self.group.is_trivial();
        let mut sigma = self.nodes[at].permutation.inverse();
        let mut concrete = self.permuted(&self.nodes[at].state, &sigma)?;
        let pieces = self.window.as_ref().map(|_| self.pieces.clone());
        let mut stages = Vec::with_capacity(chain.len());
        let mut stutters = 0_usize;
        let mut edge_indices = Vec::with_capacity(chain.len());
        for (edge_index, from, to, step, piece) in chain {
            edge_indices.push(edge_index);
            let step = match step {
                Some((index, part)) => {
                    let steps = self.steps_of(from)?;
                    let canonical = steps
                        .get(index)
                        .cloned()
                        .ok_or(ZoneCheckRefusal::Fault("edge-step"))?;
                    let step = if trivial {
                        canonical
                    } else {
                        let wanted = self
                            .timed
                            .system()
                            .permute_transition(
                                canonical.transition(),
                                &sigma,
                                self.bounds,
                                &self.builder,
                            )
                            .map_err(|_| ZoneCheckRefusal::Fault("lifted-transition"))?;
                        self.steps_for(&concrete)?
                            .into_iter()
                            .find(|step| *step.transition() == wanted)
                            .ok_or(ZoneCheckRefusal::Fault("lifted-step"))?
                    };
                    Some((step, part))
                }
                None => None,
            };
            let post = step
                .as_ref()
                .map_or_else(|| concrete.clone(), |(step, _)| step.post().clone());
            let read = self.timed.invariants(&post, &mut *self.ctx);
            let target = self.timed(read)?;
            stutters += usize::from(step.is_none());
            let position = match (&pieces, piece) {
                (Some(pieces), Some(piece)) => {
                    let (constraints, _) = pieces
                        .get(piece)
                        .ok_or(ZoneCheckRefusal::Fault("edge-piece"))?;
                    let num = self.num();
                    let mut copied = Vec::with_capacity(constraints.len());
                    for constraint in constraints {
                        copied.push(self.kernel(copy_constraint(
                            &num,
                            constraint.place(),
                            constraint,
                        ))?);
                    }
                    copied
                }
                _ => Vec::new(),
            };
            stages.push(super::concretise::Stage {
                invariants: {
                    let read = self.timed.invariants(&concrete, &mut *self.ctx);
                    self.timed(read)?
                },
                elapses: self.elapses(&concrete)?,
                target,
                step,
                position,
                position_resets: Vec::new(),
                before: None,
                after: None,
                auxiliary_carries: Vec::new(),
                auxiliary_resets: Vec::new(),
                auxiliary_advances: Vec::new(),
                piece: None,
                silent: false,
                fixed: None,
            });
            if !trivial {
                sigma = sigma.compose(&self.nodes[to].permutation.inverse());
            }
            concrete = post;
        }
        Ok(LiftedPath {
            initial,
            stages,
            edge_indices,
            stutters,
            sigma,
            state: concrete,
        })
    }

    /// `state` under `permutation`; under the trivial group, unchanged.
    fn permuted(
        &self,
        state: &ModelSimState,
        permutation: &Permutation,
    ) -> Result<ModelSimState, Halt> {
        if self.group.is_trivial() {
            return Ok(state.clone());
        }
        Ok(self
            .timed
            .system()
            .permute(state, permutation, self.bounds, &self.builder)?)
    }

    /// FR-241: the counterexample through the real edges to `node`.
    #[implements("FR-239-AC-17")]
    fn counterexample(
        &mut self,
        node: usize,
        badness: Badness,
        escape: Escape,
    ) -> Result<TemporalCounterexample, Halt> {
        let LiftedPath {
            initial,
            stages,
            edge_indices: _,
            stutters,
            sigma,
            state,
        } = self.lifted_to(node)?;
        // The violation and its divergent targets are read on the stored,
        // canonical state; σ carries them to the concrete one.
        let badness = match badness {
            Badness::False(instance) => Badness::False(lift_instance(instance, &sigma)),
            Badness::Undefined(instance, cause, locus) => Badness::Undefined(
                instance.map(|instance| lift_instance(instance, &sigma)),
                cause,
                locus,
            ),
            Badness::TerminalUndefined { model, cause, zone } => Badness::TerminalUndefined {
                model,
                cause,
                zone: self.renamed(&zone, &sigma)?,
            },
            Badness::Deadlock(zone) => Badness::Deadlock(self.renamed(&zone, &sigma)?),
        };
        self.finite_counterexample((initial, stages, stutters), state, badness, escape, &sigma)
    }

    /// FR-241: the counterexample along `path` (its initial state's index,
    /// its stages and its number of idle-tail stutters) to a violation at
    /// `state`, whose divergence test from the path's last zone is
    /// `escape`.
    #[implements("FR-239-AC-17")]
    pub(super) fn finite_counterexample(
        &mut self,
        (initial, stages, stutters): (usize, Vec<super::concretise::Stage>, usize),
        state: ModelSimState,
        badness: Badness,
        escape: Escape,
        sigma: &Permutation,
    ) -> Result<TemporalCounterexample, Halt> {
        // FR-241: the last valuation is one with a time-divergent
        // continuation, never a time-locked one. A deadlocked valuation of a
        // quiescent state diverges by its idle tail; otherwise the target is
        // the valuations from which the model steps to a quiescent state are
        // taken, and failing that the least-delay point, checked.
        // Each divergent target in turn: a deadlock's own valuations, or the
        // predecessors of each quiescent state the divergence test reached,
        // in its breadth-first order.
        let targets = match &badness {
            Badness::Deadlock(zone) | Badness::TerminalUndefined { zone, .. } => vec![zone.clone()],
            Badness::False(_) | Badness::Undefined(..) => {
                let mut targets = Vec::with_capacity(escape.to_quiescent.len());
                for path in &escape.to_quiescent {
                    // The escape ran from the canonical state.
                    let region = self.pre_path(path)?;
                    targets.push(self.renamed(&region, sigma)?);
                }
                targets
            }
        };
        let mut within = None;
        for zone in targets {
            if let Some(concrete) = self.concretised(&stages, &Target::Within(zone))? {
                within = Some(concrete);
                break;
            }
        }
        let concrete = match within {
            Some(concrete) => concrete,
            None => {
                let concrete = self
                    .concretised(&stages, &Target::Any)?
                    .ok_or(ZoneCheckRefusal::Fault("concretisation"))?;
                if !self.point_diverges(&state, &concrete)? {
                    // FR-241 names no cause for a finite path with no
                    // divergent concretisation, only `LassoNotConcretized`
                    // for a lasso; it is reused here (spec gap STD-493).
                    return Err(self.undecided(ZoneUndecided::LassoNotConcretized));
                }
                concrete
            }
        };
        let (discrete_key, _) = self
            .timed
            .system()
            .state_key(&state, IdentityLimits::default(), &self.ctx())
            .map_err(|_| ZoneCheckRefusal::Fault("state-key"))?;
        let num = self.num();
        let mut present: Vec<Rational> = Vec::new();
        for (place, value) in self.timed.places().iter().zip(&concrete.last_clocks) {
            if self.live_place(place, &state)? {
                present.push(self.kernel(num.copy(value))?);
            }
        }
        let stamp = self.kernel(num.copy(&concrete.last_stamp))?;
        let discrete_key = fsl_eval::simulation::StateKey::from_canonical_bytes(discrete_key);
        let (kind, over_binding, fairness) = match badness {
            Badness::False(instance) => (
                CounterexampleKind::Formula,
                Some(instance),
                self.claim()
                    .map_or_else(Vec::new, |claim| claim.clause.fairness().to_vec()),
            ),
            Badness::Undefined(instance, cause, locus) => {
                let fairness = self
                    .claim()
                    .map_or_else(Vec::new, |claim| claim.clause.fairness().to_vec());
                // The guarded transition of an undefined precondition,
                // which a replay rebuilds the site with.
                let transition = match &locus {
                    UndefinedLocus::Contract(_) | UndefinedLocus::Protocol(_) => {
                        self.expanded_steps(&state)?.undefined_guard_of()
                    }
                    _ => None,
                };
                (
                    CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                        site: UndefinedSite {
                            position: widen(concrete.prefix.len()),
                            state_key: discrete_key,
                            locus,
                            transition,
                            time: Some(Box::new(TimedPoint {
                                stamp,
                                clocks: present,
                            })),
                        },
                        cause,
                    }),
                    instance,
                    fairness,
                )
            }
            Badness::TerminalUndefined { model, cause, .. } => (
                CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                    site: UndefinedSite {
                        position: widen(concrete.prefix.len()),
                        state_key: discrete_key,
                        locus: UndefinedLocus::Terminal(model),
                        transition: None,
                        time: Some(Box::new(TimedPoint {
                            stamp,
                            clocks: present,
                        })),
                    },
                    cause,
                }),
                None,
                Vec::new(),
            ),
            Badness::Deadlock(_) => (CounterexampleKind::Deadlock, None, Vec::new()),
        };
        // A violation reached by idle-tail stutters is the terminal
        // stutter's loop; the delay before the violating stutter has no
        // field (spec gap STD-493).
        let lasso = (stutters > 0).then_some(Lasso {
            entry: concrete.prefix.len(),
            terminal_stutter: true,
            terminal_stutter_delay: None,
        });
        Ok(TemporalCounterexample {
            initial_state: initial,
            prefix: concrete.prefix,
            over_binding,
            fairness,
            kind,
            // A violation read at an idle-tail position: the behaviour ends
            // in the stutter step repeated (FR-236 "idle tail"). The
            // stutter's delay has no field in the counterexample (spec gap
            // STD-493).
            lasso,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        })
    }
}

/// A path to a node lifted to concrete states (FSpec FR-430).
pub(super) struct LiftedPath {
    /// The index of the initial state it starts from.
    pub(super) initial: usize,
    /// Its stages, over concrete states.
    pub(super) stages: Vec<super::concretise::Stage>,
    /// The retained edge index for each stage, in path order.
    pub(super) edge_indices: Vec<usize>,
    /// The idle-tail stutters among them.
    pub(super) stutters: usize,
    /// The permutation from the node's canonical state to the concrete one.
    pub(super) sigma: Permutation,
    /// The concrete state it ends at.
    pub(super) state: ModelSimState,
}

/// `instance` with its key mapped by `sigma`.
fn lift_instance(instance: ModelInstance, sigma: &Permutation) -> ModelInstance {
    let key = sigma.image(&instance.population, &instance.key).to_owned();
    ModelInstance {
        population: instance.population,
        key,
    }
}

/// One symbolic successor.
pub(super) struct Successor {
    /// The step's index among the source's guarded steps.
    pub step: usize,
    /// The convex part's index among the step's parts.
    pub part: usize,
    /// The model state it reaches.
    pub state: ModelSimState,
    /// The zone it reaches.
    pub zone: Dbm,
    /// Whether the step is a tick source's tick operation.
    pub tick: bool,
}

/// Apply one timed model step's simultaneous clock carries and resets.
pub(super) fn apply_step_clocks(
    num: &Numbers<'_>,
    zone: &mut Dbm,
    step: &GuardedStep,
    factor: &BigInt,
) -> Result<(), Halt> {
    let carries: Vec<_> = step
        .carries()
        .iter()
        .map(|(target, source)| (target + 1, source + 1))
        .collect();
    let resets = step
        .resets()
        .iter()
        .map(|(place, value)| Ok((place + 1, scaled(num, value, factor)?)))
        .collect::<Result<Vec<_>, Stop>>()?;
    Ok(zone.assign_clocks(&carries, &resets)?)
}

/// The exact predecessor zone through one timed model step's clock update.
pub(super) fn preimage_step_clocks(
    num: &Numbers<'_>,
    zone: &Dbm,
    step: &GuardedStep,
    factor: &BigInt,
) -> Result<Dbm, Halt> {
    let carries: Vec<_> = step
        .carries()
        .iter()
        .map(|(target, source)| (target + 1, source + 1))
        .collect();
    let resets = step
        .resets()
        .iter()
        .map(|(place, value)| Ok((place + 1, scaled(num, value, factor)?)))
        .collect::<Result<Vec<_>, Stop>>()?;
    Ok(zone.preimage_clocks(&carries, &resets)?)
}

/// Intersect `zone` with `constraints`, bounds in units of `1 / factor`.
pub(super) fn constrain_at(
    num: &Numbers<'_>,
    zone: &mut Dbm,
    constraints: &[PlaceConstraint],
    factor: &BigInt,
) -> Result<(), Halt> {
    for constraint in constraints {
        let clock = constraint.place() + 1;
        let bound = scaled(num, constraint.bound(), factor)?;
        match constraint.op() {
            ClockOp::Less => zone.constrain(clock, 0, Bound::lt(bound))?,
            ClockOp::LessOrEqual => zone.constrain(clock, 0, Bound::le(bound))?,
            ClockOp::Equal => {
                zone.constrain(clock, 0, Bound::le(bound.clone()))?;
                zone.constrain(0, clock, Bound::le(-bound))?;
            }
            ClockOp::GreaterOrEqual => zone.constrain(0, clock, Bound::le(-bound))?,
            ClockOp::Greater => zone.constrain(0, clock, Bound::lt(-bound))?,
        }
    }
    Ok(())
}

/// A copy of every constraint of `constraints`.
pub(super) fn copy_constraints(
    num: &Numbers<'_>,
    constraints: &[PlaceConstraint],
) -> Result<Vec<PlaceConstraint>, Stop> {
    constraints
        .iter()
        .map(|constraint| copy_constraint(num, constraint.place(), constraint))
        .collect()
}

/// A copy of `constraint` over `place`.
pub(super) fn copy_constraint(
    num: &Numbers<'_>,
    place: usize,
    constraint: &PlaceConstraint,
) -> Result<PlaceConstraint, Stop> {
    Ok(PlaceConstraint::new(
        place,
        constraint.op(),
        num.copy(constraint.bound())?,
    ))
}

/// `zone` intersected with `other`.
pub(super) fn intersect(zone: &mut Dbm, other: &Dbm) -> Result<(), DbmError> {
    for i in 0..zone.dim() {
        for j in 0..zone.dim() {
            if i != j {
                zone.constrain(i, j, other.bound(i, j)?.clone())?;
            }
        }
    }
    Ok(())
}

/// The parts of `zone` no zone of `covers` holds, as zones whose union is
/// `zone` minus the union of `covers`. Equal covers count once: many steps
/// share one guard (a granted collection's candidates each give a step),
/// and the subtraction splits once per cover.
pub(super) fn uncovered(zone: &Dbm, covers: &[Dbm]) -> Result<Vec<Dbm>, DbmError> {
    let mut distinct: Vec<Dbm> = Vec::with_capacity(covers.len());
    for cover in covers {
        if !distinct.contains(cover) {
            distinct.push(cover.clone());
        }
    }
    subtract(zone, &distinct, &mut |_| Ok(()), |error| error)
}

/// What [`subtract`] reports before it goes on, for its caller to charge,
/// poll and cap.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Split {
    /// One cover is about to be read against one piece.
    Read,
    /// One piece was made; so many pieces are now held.
    Piece(usize),
}

/// `zone` without the union of `covers`, as [`uncovered`] gives it, over the
/// covers as listed. A cover that holds all of a piece drops it, and one
/// disjoint from it is skipped. The pieces still to be read are held in a
/// list, not on the call stack, so any number of covers can be read; `admit`
/// stops the subtraction by returning an error.
#[implements("FR-852-AC-33")]
pub(super) fn subtract<E>(
    zone: &Dbm,
    covers: &[Dbm],
    admit: &mut impl FnMut(Split) -> Result<(), E>,
    dbm_fault: impl Fn(DbmError) -> E,
) -> Result<Vec<Dbm>, E> {
    let mut parts = Vec::new();
    // Each piece with the position of the first cover it has not read; the
    // last is read next, which keeps the parts in order.
    let mut pending = Vec::new();
    if !zone.is_empty() {
        pending.push((zone.clone(), 0));
    }
    while let Some((piece, next)) = pending.pop() {
        let Some(cover) = covers.get(next) else {
            parts.push(piece);
            continue;
        };
        admit(Split::Read)?;
        if cover.includes(&piece).map_err(&dbm_fault)? {
            continue;
        }
        let mut meet = piece.clone();
        intersect(&mut meet, cover).map_err(&dbm_fault)?;
        if meet.is_empty() {
            pending.push((piece, next + 1));
            continue;
        }
        let mut made = Vec::new();
        for i in 0..piece.dim() {
            for j in 0..piece.dim() {
                if i == j {
                    continue;
                }
                let Bound::Finite { value, strict } = cover.bound(i, j).map_err(&dbm_fault)? else {
                    continue;
                };
                if piece.bound(i, j).map_err(&dbm_fault)?
                    <= cover.bound(i, j).map_err(&dbm_fault)?
                {
                    continue;
                }
                // Outside `x_i - x_j ≺ value`: `x_j - x_i ≺' -value`.
                let mut outside = piece.clone();
                let negation = if *strict {
                    Bound::le(-value)
                } else {
                    Bound::lt(-value)
                };
                outside.constrain(j, i, negation).map_err(&dbm_fault)?;
                if outside.is_empty() {
                    continue;
                }
                admit(Split::Piece(pending.len() + parts.len() + made.len() + 1))?;
                made.push((outside, next + 1));
            }
        }
        pending.extend(made.into_iter().rev());
    }
    Ok(parts)
}

/// The largest of `values`, by the bounded order.
fn largest<'v>(
    num: &Numbers<'_>,
    values: impl IntoIterator<Item = &'v Rational>,
) -> Result<Option<&'v Rational>, Stop> {
    let mut greatest: Option<&Rational> = None;
    for value in values {
        greatest = match greatest {
            Some(best) if !num.greater(value, best)? => Some(best),
            _ => Some(value),
        };
    }
    Ok(greatest)
}

/// Note `bound` as a lower or upper constant of `clock` by `op`.
fn record<'m>(
    lower: &mut [Vec<&'m Rational>],
    upper: &mut [Vec<&'m Rational>],
    clock: usize,
    op: ClockOp,
    bound: &'m Rational,
) {
    if clock >= lower.len() {
        return;
    }
    if matches!(
        op,
        ClockOp::Greater | ClockOp::GreaterOrEqual | ClockOp::Equal
    ) {
        lower[clock].push(bound);
    }
    if matches!(op, ClockOp::Less | ClockOp::LessOrEqual | ClockOp::Equal) {
        upper[clock].push(bound);
    }
}

/// The scale factor and each place's lower and upper constants.
type ScaledBounds = (BigInt, Vec<Option<BigInt>>, Vec<Option<BigInt>>);

/// Each place's `L` and `U` and the scale factor: every constant of the
/// timed model, with 1, scaled to integers.
fn scaled_bounds(
    timed: &TimedSystem<'_, '_>,
    window: Option<&WindowClaim>,
    automaton_constants: &[Rational],
    ctx: &EvalContext<'_>,
) -> Result<ScaledBounds, Halt> {
    let num = Numbers::under(ctx.bounds(), ctx.builder());
    let one = num.one()?;
    let mut constants: Vec<&Rational> = vec![&one];
    let horizon: &[Rational] = window.map_or(&[], |window| window.constants());
    let Some(model) = timed.timed_model() else {
        constants.extend(automaton_constants);
        let factor = scale_refs(&num, &constants)?.factor().clone();
        let mut lower = Vec::new();
        let mut upper = Vec::new();
        if window.is_some() {
            let top = largest(&num, horizon)?
                .map(|value| scaled(&num, value, &factor))
                .transpose()?;
            lower.push(top.clone());
            upper.push(top);
        }
        return Ok((factor, lower, upper));
    };
    // Per clock field: (lower, upper) constants compared with it.
    let fields = model.clocks().len();
    let mut lower: Vec<Vec<&Rational>> = vec![Vec::new(); fields];
    let mut upper: Vec<Vec<&Rational>> = vec![Vec::new(); fields];
    // Every guard part, and every part of a quantifier family below one
    // (FR-230 "Quantified reads"): a family's template constrains each slot
    // place of its clock.
    let mut parts: Vec<&filament_checked::model::timed::CheckedClockGuardPart> = model
        .guards()
        .iter()
        .flat_map(|guard| guard.parts())
        .collect();
    while let Some(part) = parts.pop() {
        for constraint in part.clocks() {
            record(
                &mut lower,
                &mut upper,
                constraint.clock().index(),
                constraint.op(),
                constraint.bound(),
            );
        }
        parts.extend(part.families().iter().flat_map(|family| family.parts()));
    }
    for invariant in model.invariants() {
        for constraint in invariant.bounds() {
            record(
                &mut lower,
                &mut upper,
                constraint.clock().index(),
                constraint.op(),
                constraint.bound(),
            );
        }
    }
    for resets in model.resets() {
        for reset in resets.resets() {
            record(
                &mut lower,
                &mut upper,
                reset.clock().index(),
                ClockOp::Equal,
                reset.value(),
            );
        }
    }
    constants.extend(lower.iter().flatten());
    constants.extend(upper.iter().flatten());
    constants.extend(horizon);
    // A timed claim automaton's interval ends are exact at the scale too.
    constants.extend(automaton_constants);
    let factor = scale_refs(&num, &constants)?.factor().clone();
    // A clock carried into another field is compared with its constants too.
    let of_places = |fields: Vec<Vec<&Rational>>| -> Result<Vec<Option<BigInt>>, Halt> {
        let mut greatest: Vec<Option<BigInt>> = Vec::with_capacity(fields.len());
        for values in fields {
            greatest.push(
                largest(&num, values)?
                    .map(|value| scaled(&num, value, &factor))
                    .transpose()?,
            );
        }
        timed.raise_by_carries_with_budget(
            &mut greatest,
            |after, before| Ok(after > before),
            ctx,
        )?;
        Ok(timed
            .places()
            .iter()
            .map(|place| greatest[place.clock().index()].clone())
            .collect())
    };
    let mut lower = of_places(lower)?;
    let mut upper = of_places(upper)?;
    // The horizon clock is compared with every interval end, from both
    // sides.
    if window.is_some() {
        let top = largest(&num, horizon)?
            .map(|value| scaled(&num, value, &factor))
            .transpose()?;
        lower.push(top.clone());
        upper.push(top);
    }
    Ok((factor, lower, upper))
}

/// `value` in units of `1 / scale`; exact when `scale` is a multiple of its
/// denominator.
pub(super) fn scaled(num: &Numbers<'_>, value: &Rational, scale: &BigInt) -> Result<BigInt, Stop> {
    Ok(num.to_big(value.numerator())? * scale / num.to_big(value.denominator())?)
}

/// The bytes a stored zone takes, by its bounds' magnitudes.
pub(super) fn zone_bytes(zone: &Dbm) -> u64 {
    let mut bytes = 0_u64;
    for i in 0..zone.dim() {
        for j in 0..zone.dim() {
            let size = match zone.bound(i, j) {
                Ok(Bound::Finite { value, .. }) => 16 + value.bits().div_ceil(8),
                _ => 16,
            };
            bytes = bytes.saturating_add(size);
        }
    }
    bytes
}

pub(super) fn widen(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}

/// FR-126's refusals before any state is explored: `RequiresBound`, or an
/// extent that could not be classified.
pub(super) fn not_simulated(refusal: NotSimulated) -> ZoneCheckRefusal {
    match refusal {
        NotSimulated::KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
            requested,
        }) => ZoneCheckRefusal::NativeConstruction(ExpansionFailure::allocation(requested)),
        NotSimulated::RequiresBound(roots) => ZoneCheckRefusal::RequiresBound(roots),
        NotSimulated::Extent(failure) => ZoneCheckRefusal::Extent(Box::new(failure)),
        _ => ZoneCheckRefusal::Fault("bounds-precheck-returns-only-requires-bound-or-extent"),
    }
}

/// FR-242's TT-2 automaton of a `BoundedWindow` clause over `instances`
/// instances that nests no interval operator under another; `None` for any
/// other clause, which the liveness product reads.
fn flat_window(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    instances: usize,
    period: Option<&Rational>,
    max_states: u64,
    ctx: &EvalContext<'_>,
) -> Result<Option<WindowClaim>, ZoneCheckRefusal> {
    if !matches!(
        clause.timed_form(),
        Some(TimedPropertyForm::BoundedWindow { .. })
    ) {
        return Ok(None);
    }
    let formula = clause.formula();
    let period = period
        .map(|period| period.checked_copy(ctx.bounds(), ctx.builder()))
        .transpose()
        .map_err(refusal_of_stop)?;
    match WindowClaim::new(
        formula,
        instances,
        period,
        max_states,
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(claim) => Ok(Some(claim)),
        Err(WindowRefusal::NestedWindow) => Ok(None),
        Err(refusal) => Err(refusal.into()),
    }
}

#[cfg(test)]
mod tests;

/// Poll the route, then count one discrete visit of `setting` against
/// `bound` on the route's keyed counters.
///
/// # Errors
///
/// The stop record of a cancel, a deadline or a refused visit.
pub(super) fn counted(
    exec: &Exec<'_>,
    setting: Setting,
    bound: u64,
) -> Result<(), Box<StopRecord>> {
    exec.poll()?;
    exec.visit(setting.name(), bound)
}
