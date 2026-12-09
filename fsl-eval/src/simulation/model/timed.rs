// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-231 (ADR-026 TS-1 to TS-7): the timed subject, a model subject whose
//! model has a `time` member, read as timed states and moves.
//!
//! A timed state is a model state together with a clock valuation: one
//! exact non-negative rational per clock place, a clock field of one object
//! of the subject's universe, every one 0 in an initial state. A model
//! snapshot carries no clock value.
//!
//! Two moves leave a timed state `(s, v)`:
//!
//! - a **delay** by `d >= 0` to `(s, v + d)`, admissible when `d = 0`, or
//!   when `s` is not urgent and every time invariant that applies at `s`
//!   holds at `v + d`;
//! - a **discrete step** by transition identity `t` to `(s', v')`, when `t`
//!   is enabled at `s` by its data precondition (FR-120), a convex part of
//!   its guard holds at `v`, `v'` is `v` with `t`'s resets applied, and every
//!   time invariant that applies at `s'` holds at `v'`.
//!
//! The guards, resets, invariants and urgency are S3's checked
//! [`CheckedTimedModel`] (FR-230). [`TimedSystem::guarded_steps`] and
//! [`TimedSystem::invariants`] give them over clock places, the symbolic
//! form the zone engine (FR-239) reads; [`TimedSystem::delay`] and
//! [`TimedSystem::steps`] are the concrete moves replay (FR-237) reads.
//! Every comparison and sum is exact.
//!
//! A predicate of a guard part, a time invariant or an `urgent when` is read
//! through the one clause evaluator with its `self` bound to the object it
//! is about. An object the state does not hold has no clocks to constrain:
//! a predicate about it does not apply.

use std::mem::size_of;
use std::sync::Arc;

use filament_checked::model::task::ClockOp;
use filament_exact::{EffectiveId, Integer, ObjectReference, Rational, Value};
use filament_semantic_value::catalog::UndefinedReason;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use filament_checked::model::temporal::TimeSourceKind;
use filament_checked::model::timed::CheckedClockConstraint;
use filament_checked::model::timed::CheckedClockFamily;
use filament_checked::model::timed::CheckedTimedModel;
use filament_checked::model::timed::CheckedTimedPredicate;
use filament_checked::model::timed::CheckedUrgency;
use filament_checked::model::timed::ClockElementBinding;
use filament_checked::model::timed::ClockId;
use filament_checked::model::timed::ClockPlaceStep;
use filament_checked::model::timed::ClockSlotRef;
use fsl_semantics::source::ModelTimeSource;

use filament_checked::key::DeclarationKey;
use fsl_semantics::model::object_environment::PlacePresences;
use fsl_semantics::model::state::ModelState;

use super::encode::declaration_text;
use super::state_predicate::PredicateReading;
use super::walk::stop;
use super::BROKEN;
use super::{ModelSimState, ModelSystem};
use crate::simulation::expansion::ExpansionStop;
use crate::simulation::reduction::Permutation;
use crate::temporal::UndefinedCause;
use crate::value::Provenance;

mod guarded_memo;
mod local_admission;
use super::key_budget::{reserve, KeyPolicy};
use local_admission::{map_entry, text_copy, visit};
mod over_time;
pub use over_time::{DelayInterval, ScheduledWindow, TimeLock, TimedTerminalClass};
pub(super) mod admission;
mod claim_predicate;
pub use claim_predicate::{DelaySet, DelaySpan, TimedReading};
mod window_start;
pub use window_start::{AtOrigin, WindowStart};
mod race;
pub(crate) use race::quiescent_end;
pub use race::{
    advance_timed, sample_timed, sample_timed_from, sample_timed_race, step_rewards, TimedAdvance,
    TimedRace, TimedRaceDraw, TimedRaceStep, TimedRaceStop, TimedSample, TimedSampleStop,
    TimedSchedulerChoice,
};
pub(crate) use race::{tick_actions, workload_weight};

/// One clock of the subject: a clock field of one object of its universe.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockPlace {
    object: ObjectReference,
    clock: ClockId,
    /// The slot index of each collection on the clock's path, outermost
    /// first (FR-230 "Clock collections"); empty outside collections.
    slots: Vec<usize>,
    /// The populations whose universes list the object, in canonical order.
    populations: Arc<[DeclarationKey]>,
}

impl ClockPlace {
    /// Whether `state` holds the place's object: a clock of an absent object
    /// has no value (FSpec FR-181 "Timed subjects"). A slot place is live
    /// only while its collection also holds the slot:
    /// [`TimedSystem::live`].
    pub fn present(&self, state: &ModelSimState) -> bool {
        self.stored(state).is_some()
    }

    /// The stored object of the place at `state`.
    fn stored<'s>(
        &self,
        state: &'s ModelSimState,
    ) -> Option<&'s fsl_semantics::model::state::StateObject> {
        self.stored_in(state.state())
    }

    /// The stored object of the place in the model state `state`.
    fn stored_in<'s>(
        &self,
        state: &'s ModelState,
    ) -> Option<&'s fsl_semantics::model::state::StateObject> {
        self.stored_in_policy(state, None)
            .expect("unqualified place lookup has no admission refusal")
    }

    #[implements("FR-204-AC-45")]
    fn stored_in_policy<'s>(
        &self,
        state: &'s ModelState,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Option<&'s fsl_semantics::model::state::StateObject>, ExpansionStop> {
        let key = self.object.object().as_str();
        for population in self.populations.iter() {
            visit(policy, 1)?;
            if let Some(stored) = state
                .populations
                .get(population)
                .and_then(|objects| objects.get(key))
            {
                return Ok(Some(stored.as_ref()));
            }
        }
        Ok(None)
    }

    /// The slot of each collection on the clock's path, outermost first.
    pub fn slots(&self) -> &[usize] {
        &self.slots
    }

    /// The object whose clock it is.
    pub fn object(&self) -> &ObjectReference {
        &self.object
    }

    /// Its clock field in the timed model.
    pub fn clock(&self) -> ClockId {
        self.clock
    }

    fn holds(&self, object: &ObjectReference) -> bool {
        self.object.universe() == object.universe() && self.object.object() == object.object()
    }
}

/// The value of every clock place, in [`TimedSystem::places`] order.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ClockValuation(Vec<Rational>);

impl ClockValuation {
    /// The valuation holding `values`, in [`TimedSystem::places`] order.
    pub fn new(values: Vec<Rational>) -> Self {
        Self(values)
    }

    /// The value of the place at `index`.
    pub fn get(&self, index: usize) -> Option<&Rational> {
        self.0.get(index)
    }

    /// Every value, in place order.
    pub fn values(&self) -> &[Rational] {
        &self.0
    }

    /// Every clock advanced by `delay`.
    #[must_use]
    pub fn delayed(&self, delay: &Rational) -> Self {
        Self(self.0.iter().map(|value| value.add(delay)).collect())
    }
}

/// How a task in a lowered timed subject releases jobs (FR-246, FR-249).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskArrivalKind {
    /// One job every `interarrival` time units.
    Periodic,
    /// At least `interarrival` time units between jobs.
    Sporadic,
}

/// The checked timing and demand bounds of one task carried by a timed
/// subject (FR-249, FSpec FR-418 `queue_bounds`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskTimingRow {
    taskset: String,
    task: String,
    arrival: TaskArrivalKind,
    interarrival: Rational,
    relative_deadline: Rational,
    max_jitter: Rational,
    work_lower: Rational,
    work_upper: Rational,
    max_jobs: u64,
}

impl TaskTimingRow {
    /// A checked task row in the task set's exact time unit.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        taskset: String,
        task: String,
        arrival: TaskArrivalKind,
        interarrival: Rational,
        relative_deadline: Rational,
        max_jitter: Rational,
        work_lower: Rational,
        work_upper: Rational,
        max_jobs: u64,
    ) -> Self {
        Self {
            taskset,
            task,
            arrival,
            interarrival,
            relative_deadline,
            max_jitter,
            work_lower,
            work_upper,
            max_jobs,
        }
    }

    /// The declaring task set.
    pub fn taskset(&self) -> &str {
        &self.taskset
    }

    /// The task name.
    pub fn task(&self) -> &str {
        &self.task
    }

    /// The task's arrival kind.
    pub fn arrival(&self) -> TaskArrivalKind {
        self.arrival
    }

    /// The period or minimum inter-arrival time.
    pub fn interarrival(&self) -> &Rational {
        &self.interarrival
    }

    /// The relative deadline.
    pub fn relative_deadline(&self) -> &Rational {
        &self.relative_deadline
    }

    /// The release jitter bound.
    pub fn max_jitter(&self) -> &Rational {
        &self.max_jitter
    }

    /// The minimum execution demand.
    pub fn work_lower(&self) -> &Rational {
        &self.work_lower
    }

    /// The maximum execution demand in the current task mode.
    pub fn work_upper(&self) -> &Rational {
        &self.work_upper
    }

    /// The FR-419 live-job bound `ceil(D / T) + 1`.
    pub fn max_jobs(&self) -> u64 {
        self.max_jobs
    }
}

/// A checked release binding in a lowered task automaton (FR-249).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskReleaseBinding {
    taskset: String,
    task: String,
    operation: DeclarationKey,
}

impl TaskReleaseBinding {
    /// A checked source operation that activates `taskset.task`.
    pub fn new(taskset: String, task: String, operation: DeclarationKey) -> Self {
        Self {
            taskset,
            task,
            operation,
        }
    }

    /// The declaring task set.
    pub fn taskset(&self) -> &str {
        &self.taskset
    }

    /// The activated task.
    pub fn task(&self) -> &str {
        &self.task
    }

    /// The checked source-operation declaration identity.
    pub fn operation(&self) -> &DeclarationKey {
        &self.operation
    }
}

/// A timed state (FR-231 `TimedState`): a model state and a clock
/// valuation.
#[derive(Clone, Debug)]
pub struct TimedState {
    discrete: ModelSimState,
    clocks: ClockValuation,
}

impl TimedState {
    /// The timed state of `discrete` at `clocks`.
    pub fn new(discrete: ModelSimState, clocks: ClockValuation) -> Self {
        Self { discrete, clocks }
    }

    /// The model state.
    pub fn discrete(&self) -> &ModelSimState {
        &self.discrete
    }

    /// Move the already-owned model state and clock valuation out of this state.
    #[implements("FR-204-AC-45")]
    pub fn into_parts(self) -> (ModelSimState, ClockValuation) {
        (self.discrete, self.clocks)
    }

    /// The clock valuation.
    pub fn clocks(&self) -> &ClockValuation {
        &self.clocks
    }
}

/// An atomic clock constraint over one clock place.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct PlaceConstraint {
    place: usize,
    op: ClockOp,
    bound: Rational,
}

fn evaluator_clock_op(op: filament_checked::model::task::ClockOp) -> ClockOp {
    match op {
        filament_checked::model::task::ClockOp::Less => ClockOp::Less,
        filament_checked::model::task::ClockOp::LessOrEqual => ClockOp::LessOrEqual,
        filament_checked::model::task::ClockOp::Equal => ClockOp::Equal,
        filament_checked::model::task::ClockOp::GreaterOrEqual => ClockOp::GreaterOrEqual,
        filament_checked::model::task::ClockOp::Greater => ClockOp::Greater,
    }
}

impl PlaceConstraint {
    /// `place op bound`, over a place index the caller names: one of
    /// [`TimedSystem::places`], or a clock an engine adds past them, such as
    /// a claim automaton's horizon clock (FR-242).
    pub fn new(place: usize, op: ClockOp, bound: Rational) -> Self {
        Self { place, op, bound }
    }

    /// The constrained place's index in [`TimedSystem::places`].
    pub fn place(&self) -> usize {
        self.place
    }

    /// The comparison.
    pub fn op(&self) -> ClockOp {
        self.op
    }

    /// The bound, in the model's unit.
    pub fn bound(&self) -> &Rational {
        &self.bound
    }

    /// Whether `clocks` satisfies the constraint.
    pub fn holds(&self, clocks: &ClockValuation) -> bool {
        clocks
            .get(self.place)
            .is_some_and(|value| clock_op_holds(self.op, value, &self.bound))
    }
}

pub(super) fn clock_op_holds(op: ClockOp, value: &Rational, bound: &Rational) -> bool {
    match op {
        ClockOp::Less => value < bound,
        ClockOp::LessOrEqual => value <= bound,
        ClockOp::Equal => value == bound,
        ClockOp::GreaterOrEqual => value >= bound,
        ClockOp::Greater => value > bound,
    }
}

/// The guarded steps of a state and the first undefined finding of its
/// expansion (ADR-018 UE-6).
#[derive(Clone, Debug)]
pub struct GuardedSteps {
    /// The steps, in canonical transition order.
    pub steps: Vec<GuardedStep>,
    /// The first contract conjunction or protocol expression the expansion
    /// evaluated undefined.
    pub undefined: Option<super::ModelFinding>,
    /// The first contract conjunction or protocol expression the expansion
    /// refused, so the successor relation of the state is not exactly known
    /// (ADR-018 V-6); a route that reads the steps settles nothing from them.
    pub refused: Option<super::ModelFinding>,
}

impl GuardedSteps {
    /// The transition whose precondition guard the first undefined finding
    /// is, when it is one (ADR-018 UE-6): the `where` transition a replay
    /// rebuilds the undefined site with.
    pub fn undefined_guard_of(&self) -> Option<ModelTransition> {
        self.undefined
            .as_ref()
            .and_then(super::ModelFinding::undefined_contract)
            .and_then(|contract| contract.guard_of)
    }
}

/// The first finding of an expansion that was refused (ADR-018 V-6).
fn first_refused(findings: &[super::ModelFinding]) -> Option<super::ModelFinding> {
    findings
        .iter()
        .find(|finding| finding.is_refused_contract())
        .cloned()
}

/// The first finding of an expansion that evaluated undefined.
fn first_undefined(findings: &[super::ModelFinding]) -> Option<super::ModelFinding> {
    findings
        .iter()
        .find(|finding| {
            finding.undefined_contract().is_some()
                || finding.undefined_protocol_expression().is_some()
        })
        .cloned()
}

/// One discrete step enabled at a model state by its data precondition,
/// with the clock part of its guard over places.
#[derive(Clone, Debug)]
pub struct GuardedStep {
    transition: ModelTransition,
    receiver: ObjectReference,
    operation: String,
    post: ModelSimState,
    parts: Vec<Vec<PlaceConstraint>>,
    resets: Vec<(usize, Rational)>,
    carries: Vec<(usize, usize)>,
    guards: Vec<String>,
    /// Checked task bindings activated by this source operation.
    task_releases: Vec<TaskReleaseBinding>,
}

impl GuardedStep {
    /// The transition identity.
    pub fn transition(&self) -> &ModelTransition {
        &self.transition
    }

    /// The receiver.
    pub fn receiver(&self) -> &ObjectReference {
        &self.receiver
    }

    /// The operation's declaration identity text (FR-181).
    pub fn operation(&self) -> &str {
        &self.operation
    }

    /// The post-state.
    pub fn post(&self) -> &ModelSimState {
        &self.post
    }

    /// The convex parts of the guard whose data predicate holds at the
    /// state: the step is enabled at a valuation satisfying every
    /// constraint of one part. An unguarded step has one empty part; a step
    /// whose every part's data predicate is false has none.
    pub fn parts(&self) -> &[Vec<PlaceConstraint>] {
        &self.parts
    }

    /// The names of the precondition clauses whose clock guards apply to
    /// the step, in model order: what a guard refusal names (FR-237).
    pub fn guards(&self) -> &[String] {
        &self.guards
    }

    /// The checked task releases bound to this source transition, in
    /// declaration order.
    pub fn task_releases(&self) -> &[TaskReleaseBinding] {
        &self.task_releases
    }

    /// The resets, each a place and its new value, in source order.
    pub fn resets(&self) -> &[(usize, Rational)] {
        &self.resets
    }

    /// The carries of a collection write (FR-230 "Collection-valued
    /// writes"), each a place of the post-state and the place of the
    /// pre-state whose value it takes: a clock moves with its element.
    pub fn carries(&self) -> &[(usize, usize)] {
        &self.carries
    }

    /// `clocks` with the carries, then the resets, applied: every carry
    /// reads `clocks` as they were before the step.
    pub fn reset(&self, clocks: &ClockValuation) -> ClockValuation {
        let mut values = clocks.0.clone();
        for (to, from) in &self.carries {
            if let (Some(value), Some(slot)) = (clocks.0.get(*from), values.get_mut(*to)) {
                slot.clone_from(value);
            }
        }
        for (place, value) in &self.resets {
            if let Some(slot) = values.get_mut(*place) {
                slot.clone_from(value);
            }
        }
        ClockValuation(values)
    }
}

/// Which timed member a reading is about.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TimedSite {
    /// A precondition's guard.
    Guard {
        /// The precondition's name.
        clause: String,
    },
    /// A time invariant.
    Invariant {
        /// The invariant's name.
        name: String,
    },
    /// An `urgent when` declaration.
    Urgency {
        /// The declaration's name.
        name: String,
    },
    /// A postcondition's reset by selection.
    Reset {
        /// The postcondition's name.
        clause: String,
    },
    /// A `terminal when` predicate.
    Terminal {
        /// The model declaration's selection identity.
        model: String,
    },
}

/// Why a timed move or a successor relation could not be decided.
#[derive(Clone, Debug)]
pub enum TimedStop {
    /// The model state could not be expanded or observed.
    Expansion(ExpansionStop),
    /// A timed member's predicate had no truth value, or the successor
    /// relation was refused, at the state.
    Undecided(Box<UndecidedReading>),
    /// The state's live clocks exceed `max_clocks` (FR-230 "Clock
    /// collections", FSpec FR-415 "Cardinality bound"): the analysis stops
    /// `limit-reached` naming `max_clocks`.
    MaxClocks {
        /// The bound, `model_check.max_clocks`.
        max_clocks: u64,
    },
    /// A broken invariant of the place listing: the state holds an element
    /// whose clocks have no place, though its live clocks are within
    /// `max_clocks`. Never stepped over.
    UnplacedElement {
        /// The state's live clocks.
        live: u64,
        /// Those with a place.
        placed: u64,
    },
    /// An expansion of the state evaluated a contract conjunction or a
    /// protocol expression undefined (ADR-018 UE-6): the step set the state
    /// yields reads it as a disabled step, so no verdict may be drawn from
    /// that set. The finding is the expansion's first undefined one.
    Undefined(Box<super::ModelFinding>),
}

/// What a time invariant's or an `urgent when`'s alternatives hold of at a
/// state.
struct Holding {
    /// The objects of the context of which an alternative reading `self`
    /// holds, in object order.
    objects: Vec<ObjectReference>,
    /// Whether an alternative reading no `self` holds at the state, which it
    /// does once for the state and not for any object.
    at_state: bool,
}

/// A timed member's predicate with no truth value at a state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndecidedReading {
    /// The member.
    pub site: TimedSite,
    /// The object it was read about; `None` for a predicate that reads no
    /// `self`, which is read once at the state.
    pub object: Option<ObjectReference>,
    /// Why it had none, when it was undefined.
    pub cause: Option<UndefinedCause>,
    /// The transition whose data contract was undefined, when the finding
    /// came from model expansion.
    pub transition: Option<ModelTransition>,
    /// The source expression that had no value, when its checker retained a
    /// source location.
    pub location: Option<ExpressionLocation>,
}

impl TimedStop {
    fn undecided(
        site: TimedSite,
        object: Option<ObjectReference>,
        cause: Option<UndefinedCause>,
    ) -> Self {
        Self::Undecided(Box::new(UndecidedReading {
            site,
            object,
            cause,
            transition: None,
            location: None,
        }))
    }

    fn undecided_at(
        site: TimedSite,
        object: Option<ObjectReference>,
        cause: UndefinedCause,
        location: Option<ExpressionLocation>,
    ) -> Self {
        Self::Undecided(Box::new(UndecidedReading {
            site,
            object,
            cause: Some(cause),
            transition: None,
            location,
        }))
    }
}

impl From<ExpansionStop> for TimedStop {
    fn from(stop: ExpansionStop) -> Self {
        Self::Expansion(stop)
    }
}

/// Why a [`TimedSystem`] cannot be built over a subject.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TimedSubjectRefusal {
    /// The subject's package has no timed model for the alias.
    #[error("the subject's package has no timed model `{model}`")]
    NoTimedModel {
        /// The model alias.
        model: String,
    },
    /// A guard part's data predicate reads an operation parameter, which
    /// this reading does not bind.
    #[error("the guard of `{clause}` reads an operation parameter")]
    ParameterizedGuard {
        /// The precondition's name.
        clause: String,
    },
    /// A clock lies under two collections with no declared maximum, whose
    /// places cannot be listed within `max_clocks` for every state that
    /// keeps its live clocks within it.
    #[error("the clock `{clock}` lies under two collections with no declared maximum")]
    NestedUnboundedCollection {
        /// The clock place's name.
        clock: String,
    },
    /// A clock owner's objects cannot be named, so its clocks cannot be
    /// listed.
    #[error("the clocks of `{clock}` have no universe to range over")]
    Unbounded {
        /// The clock field's name.
        clock: String,
    },
    /// FR-120's bound check refuses the subject's system: a timed subject
    /// is built only to be expanded, and a system with an unbounded root is
    /// never expanded.
    #[error(transparent)]
    NotSimulated(#[from] crate::simulation::NotSimulated),
}

/// The held slots of `constraint`; `None` when one is a family's template
/// slot, which only [`TimedSystem::placed_at`] reads.
fn held_slots(constraint: &CheckedClockConstraint) -> Option<Vec<u64>> {
    constraint
        .slots()
        .iter()
        .map(|slot| match slot {
            ClockSlotRef::Held(slot) => Some(*slot),
            ClockSlotRef::Family => None,
        })
        .collect()
}

/// The default bound on the live clocks of a state: FSpec FR-415's
/// `model_check.max_clocks`.
pub const DEFAULT_MAX_CLOCKS: std::num::NonZeroU64 = std::num::NonZeroU64::MIN.saturating_add(1023);

/// The potential selector maxima under the timed subject's live-clock bound.
/// This is the same per-element layout used for concrete clock placements.
pub(super) fn clock_selector_maxima(
    timed: &CheckedTimedModel,
    max_clocks: std::num::NonZeroU64,
) -> Result<super::domain::ClockSelectorMaxima, TimedSubjectRefusal> {
    let mut per_element: std::collections::BTreeMap<(EffectiveId, Vec<ClockPlaceStep>), u64> =
        std::collections::BTreeMap::new();
    for (_, field) in timed.clock_fields() {
        let path = field.path();
        let mut open = path.iter().enumerate().filter(
            |(_, step)| matches!(step, ClockPlaceStep::Slot(shape) if (*shape).max().is_none()),
        );
        let Some((at, _)) = open.next() else {
            continue;
        };
        if open.next().is_some() {
            return Err(TimedSubjectRefusal::NestedUnboundedCollection {
                clock: field.name().to_owned(),
            });
        }
        let below = path[at + 1..]
            .iter()
            .filter_map(|step| match step {
                ClockPlaceStep::Slot(shape) => Some((*shape).min()),
                ClockPlaceStep::Field(_) | ClockPlaceStep::Union(_) => None,
            })
            .fold(1_u64, u64::saturating_mul);
        let held = per_element
            .entry((field.owner().clone(), path[..=at].to_vec()))
            .or_insert(0);
        *held = held.saturating_add(below);
    }
    Ok(timed
        .clocks()
        .iter()
        .zip(timed.place_nodes())
        .map(|(field, template)| {
            let open = field.path().iter().position(
                |step| matches!(step, ClockPlaceStep::Slot(shape) if (*shape).max().is_none()),
            );
            let listed = open
                .and_then(|at| {
                    per_element.get(&(field.owner().clone(), field.path()[..=at].to_vec()))
                })
                .map_or(0, |held| max_clocks.get() / (*held).max(1));
            (
                template.clone(),
                field
                    .slots()
                    .map(|shape| (*shape).max().unwrap_or(listed))
                    .collect(),
            )
        })
        .collect::<std::collections::BTreeMap<_, _>>())
}

/// FR-231's timed subject over one model system.
pub struct TimedSystem<'s, 'a> {
    system: &'s ModelSystem<'a>,
    model: Option<&'s CheckedTimedModel>,
    source: Option<&'s ModelTimeSource>,
    /// This subject has no concrete clock placements and admits any
    /// nonnegative delay between its discrete steps (FSpec FR-900-AC-5).
    free_delay: bool,
    places: Vec<ClockPlace>,
    clock_selectors: super::domain::ClockSelectorMaxima,
    /// The object references each predicate's `self` type ranges over.
    objects: std::collections::BTreeMap<EffectiveId, Vec<ObjectReference>>,
    /// The declaration identity text of each `urgent O` operation.
    urgent_operations: Vec<String>,
    /// The declaration identity text of a tick source's operation.
    tick: Option<(String, Rational)>,
    /// The bound on the live clocks of a state (FSpec FR-415).
    max_clocks: std::num::NonZeroU64,
    /// Each clock field with each object of its owner's universe, to count
    /// a state's live clocks by.
    holders: Vec<ClockPlace>,
    /// The checked task timing rows when this model is lowered as a task
    /// automaton; empty for an ordinary timed subject.
    task_timing_rows: Vec<TaskTimingRow>,
    /// The checked source operations that release task jobs.
    task_releases: Vec<TaskReleaseBinding>,
    task_guarded: Option<guarded_memo::GuardedMemo>,
}

impl<'s, 'a> TimedSystem<'s, 'a> {
    /// Copy a complete guarded step under the caller's original admission.
    /// Immutable native state and identity Arcs remain shared as in Clone.
    ///
    /// # Errors
    /// Original storage, work, integer representation and cancellation
    /// refusals. This uses the existing policy-before-Clone native adapters;
    /// it neither makes Clone's host allocations fallible nor changes the
    /// transitive state-copy collection contract.
    #[implements("FR-204-AC-45")]
    pub fn clone_guarded_step_with_budget(
        &self,
        step: &GuardedStep,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<GuardedStep, super::ModelKeyError> {
        use super::key_budget::{
            admit_declaration_clone, admit_rational_clone, admit_reference_clone,
            admit_state_clone, admit_text_clone, admit_transition_clone, KeyPolicy,
        };
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = (|| {
            let policy = Some(&scope as &dyn KeyPolicy);
            visit(policy, 1)?;
            admit_transition_clone(&step.transition, policy)?;
            admit_reference_clone(&step.receiver, policy)?;
            admit_text_clone(&step.operation, policy)?;
            admit_state_clone(&step.post, policy)?;
            scope.admit(std::mem::size_of_val(step.parts.as_slice()))?;
            for part in &step.parts {
                visit(policy, 1)?;
                scope.admit(std::mem::size_of_val(part.as_slice()))?;
                for constraint in part {
                    visit(policy, 1)?;
                    admit_rational_clone(&constraint.bound, policy)?;
                }
            }
            scope.admit(std::mem::size_of_val(step.resets.as_slice()))?;
            for (_, value) in &step.resets {
                visit(policy, 1)?;
                admit_rational_clone(value, policy)?;
            }
            scope.admit(std::mem::size_of_val(step.carries.as_slice()))?;
            visit(policy, step.carries.len())?;
            scope.admit(std::mem::size_of_val(step.guards.as_slice()))?;
            for guard in &step.guards {
                visit(policy, 1)?;
                admit_text_clone(guard, policy)?;
            }
            scope.admit(std::mem::size_of_val(step.task_releases.as_slice()))?;
            for release in &step.task_releases {
                visit(policy, 1)?;
                admit_text_clone(&release.taskset, policy)?;
                admit_text_clone(&release.task, policy)?;
                admit_declaration_clone(&release.operation, policy)?;
            }
            Ok(step.clone())
        })();
        scope.finish_key(result)
    }

    /// The timed subject of `system` under the timed model of `model`.
    /// Two units may bind one alias to two packages (FR-480 "Selections and
    /// imports"): the alias then names no timed model, and
    /// [`Self::in_package`] names the package.
    ///
    /// # Errors
    ///
    /// [`TimedSubjectRefusal`] when the package has no such timed model, a
    /// guard part reads an operation parameter, or a clock owner has no
    /// universe.
    pub fn new(system: &'s ModelSystem<'a>, model: &str) -> Result<Self, TimedSubjectRefusal> {
        Self::with_max_clocks(system, model, DEFAULT_MAX_CLOCKS)
    }

    /// [`Self::new`] under the timed model of `model` on the package
    /// `package`.
    ///
    /// # Errors
    ///
    /// As [`Self::new`].
    #[implements("FR-480-AC-22")]
    pub fn in_package(
        system: &'s ModelSystem<'a>,
        model: &str,
        package: &str,
    ) -> Result<Self, TimedSubjectRefusal> {
        Self::build(system, model, Some(package), DEFAULT_MAX_CLOCKS)
    }

    /// The timed model selected by package and alias, under the caller's
    /// existing bound on live clocks.
    ///
    /// # Errors
    /// As [`Self::with_max_clocks`].
    #[implements("FR-480-AC-22", "FR-125-AC-13")]
    pub fn in_package_with_max_clocks(
        system: &'s ModelSystem<'a>,
        model: &str,
        package: &str,
        max_clocks: std::num::NonZeroU64,
    ) -> Result<Self, TimedSubjectRefusal> {
        Self::build(system, model, Some(package), max_clocks)
    }

    /// [`Self::in_package`] over the model a claim states its subject on.
    ///
    /// # Errors
    ///
    /// As [`Self::new`].
    pub fn for_subject(
        system: &'s ModelSystem<'a>,
        subject: &filament_checked::model::probabilistic::ModelSubjectRef,
    ) -> Result<Self, TimedSubjectRefusal> {
        Self::in_package(system, &subject.alias, &subject.package.identity)
    }

    /// [`Self::new`] under the bound `max_clocks` on the live clocks of a
    /// state (FSpec FR-415 "Cardinality bound"): a state whose live clocks
    /// exceed it stops [`TimedStop::MaxClocks`] when it is expanded. A
    /// collection with no declared maximum (FR-230 "Clock collections":
    /// `max: None`) lists, for each of its slots, as many places as one
    /// element's clocks fit within `max_clocks` times over, so every state
    /// within the bound has a place for each of its live clocks.
    ///
    /// # Errors
    ///
    /// As [`Self::new`], and [`TimedSubjectRefusal::NestedUnboundedCollection`]
    /// for a clock under two collections with no declared maximum.
    #[implements("FR-125-AC-13")]
    pub fn with_max_clocks(
        system: &'s ModelSystem<'a>,
        model: &str,
        max_clocks: std::num::NonZeroU64,
    ) -> Result<Self, TimedSubjectRefusal> {
        Self::build(system, model, None, max_clocks)
    }

    fn build(
        system: &'s ModelSystem<'a>,
        model: &str,
        package: Option<&str>,
        max_clocks: std::num::NonZeroU64,
    ) -> Result<Self, TimedSubjectRefusal> {
        let input = system.input();
        let missing = || TimedSubjectRefusal::NoTimedModel {
            model: model.to_owned(),
        };
        let timed = match package {
            Some(package) => input.timed_model_in(model, package),
            None => input.timed_model(model),
        }
        .ok_or_else(missing)?;
        let source = input
            .time_sources
            .iter()
            .find(|source| fsl_semantics::source::timed_by(timed, source))
            .ok_or_else(missing)?;
        for guard in timed.guards() {
            // `self` and the elements the part reads; an operation
            // parameter is read by no guard here. A random parameter is read
            // by no precondition (FR-185), so it is no read.
            let random = |name: &str| {
                input
                    .probabilistic
                    .random_parameters()
                    .iter()
                    .any(|random| {
                        random.parameter() == name
                            && random.operation().declaring() == guard.operation().declaring()
                            && random.operation().name() == guard.operation().declaration().name()
                    })
            };
            if guard.parts().iter().any(|part| {
                part.data().is_some_and(|data| {
                    data.parameters()
                        .iter()
                        .skip(1 + part.elements().len())
                        .any(|(name, _)| !random(name))
                })
            }) {
                return Err(TimedSubjectRefusal::ParameterizedGuard {
                    clause: guard.clause().to_owned(),
                });
            }
        }
        let mut objects = std::collections::BTreeMap::new();
        let mut held = std::collections::BTreeMap::new();
        let mut instances_of = |owner: EffectiveId, name: &str| {
            if let Some(found) = held.get(&owner) {
                return Ok::<Vec<(Arc<[DeclarationKey]>, ObjectReference)>, TimedSubjectRefusal>(
                    Vec::clone(found),
                );
            }
            let unbounded = || TimedSubjectRefusal::Unbounded {
                clock: name.to_owned(),
            };
            // A population with no universe refuses `RequiresBound`, naming
            // it (FR-239, FR-230).
            let members = system.universe_members(&owner)?;
            // Overlapping populations can list the same object key. Keep
            // one placement and allow its object to be held in any of them.
            let mut by_key = std::collections::BTreeMap::new();
            for (index, (population, key)) in members.enumerate() {
                let (_, populations) = by_key.entry(key).or_insert_with(|| (index, Vec::new()));
                populations.push(population.clone());
            }
            let mut owners: Vec<_> = by_key.into_iter().collect();
            owners.sort_by_key(|(_, (index, _))| *index);
            let owner_type = system.model.type_key(owner.clone()).ok_or_else(unbounded)?;
            let mut pairs = Vec::with_capacity(owners.len());
            let mut references = Vec::with_capacity(owners.len());
            for (key, (_, populations)) in owners {
                let reference = system
                    .model
                    .object_reference(owner_type, key)
                    .map_err(|_| unbounded())?;
                references.push(reference.clone());
                pairs.push((Arc::from(populations), reference));
            }
            objects.insert(owner.clone(), references);
            held.insert(owner, pairs.clone());
            Ok(pairs)
        };
        let clock_selectors = clock_selector_maxima(timed, max_clocks)?;
        super::check_model_bounds_with_clock_selectors(
            system,
            crate::simulation::BOUND_POSITIONS,
            Some(&clock_selectors),
        )?;
        let mut places = Vec::new();
        let mut holders = Vec::new();
        for ((clock, field), template) in timed.clock_fields().zip(timed.place_nodes()) {
            let maxima: Vec<usize> = clock_selectors[template]
                .iter()
                .map(|maximum| usize::try_from(*maximum).unwrap_or(usize::MAX))
                .collect();
            let slots = slot_vectors(&maxima);
            for (populations, object) in instances_of(field.owner().clone(), field.name())? {
                holders.push(ClockPlace {
                    object: object.clone(),
                    clock,
                    slots: Vec::new(),
                    populations: Arc::clone(&populations),
                });
                for slots in &slots {
                    places.push(ClockPlace {
                        object: object.clone(),
                        clock,
                        slots: slots.clone(),
                        populations: Arc::clone(&populations),
                    });
                }
            }
        }
        for invariant in timed.invariants() {
            instances_of(invariant.context().clone(), invariant.name())?;
        }
        for urgency in timed.urgency() {
            if let CheckedUrgency::When { name, context, .. } = urgency {
                instances_of(context.clone(), name)?;
            }
        }
        let urgent_operations = timed
            .urgency()
            .iter()
            .filter_map(|urgency| match urgency {
                CheckedUrgency::Operation { operation, .. } => {
                    declaration_text(operation, filament_canonical::Limits::new(u64::MAX)).ok()
                }
                CheckedUrgency::When { .. } => None,
            })
            .collect();
        let tick = match (&source.source, &source.tick_operation_key) {
            (TimeSourceKind::Tick { period, .. }, Some(key)) => {
                declaration_text(key, filament_canonical::Limits::new(u64::MAX))
                    .ok()
                    .map(|text| (text, period.clone()))
            }
            _ => None,
        };
        Ok(Self {
            system,
            model: Some(timed),
            source: Some(source),
            free_delay: false,
            places,
            clock_selectors,
            objects,
            urgent_operations,
            tick,
            max_clocks,
            holders,
            task_timing_rows: Vec::new(),
            task_releases: Vec::new(),
            task_guarded: None,
        })
    }

    /// Attach the checked task rows to this timed subject for FR-249 task
    /// product lowering. Ordinary timed subjects carry no task rows.
    #[must_use]
    pub fn with_task_timing_rows(mut self, rows: Vec<TaskTimingRow>) -> Self {
        self.task_guarded = None;
        self.task_timing_rows = rows;
        self
    }

    /// The task timing rows carried by this subject, in checked task-set
    /// source order.
    pub fn task_timing_rows(&self) -> &[TaskTimingRow] {
        &self.task_timing_rows
    }

    /// Attach the checked release bindings to this task-product subject.
    #[must_use]
    pub fn with_task_releases(mut self, releases: Vec<TaskReleaseBinding>) -> Self {
        self.task_guarded = None;
        self.task_releases = releases;
        self
    }

    /// The checked source operations that release tasks, in declaration
    /// order.
    pub fn task_releases(&self) -> &[TaskReleaseBinding] {
        &self.task_releases
    }

    /// An untimed concrete subject whose discrete steps may be separated
    /// by any nonnegative delay. The returned source has zero concrete
    /// clock placements; auxiliary timed models supply their own clocks.
    ///
    /// # Errors
    ///
    /// [`TimedSubjectRefusal`] when the model exceeds the standard
    /// expansion bounds.
    pub fn free_delay(
        system: &'s ModelSystem<'a>,
        max_clocks: std::num::NonZeroU64,
    ) -> Result<Self, TimedSubjectRefusal> {
        super::check_model_bounds(system, crate::simulation::BOUND_POSITIONS)?;
        Ok(Self {
            system,
            model: None,
            source: None,
            free_delay: true,
            places: Vec::new(),
            clock_selectors: super::domain::ClockSelectorMaxima::new(),
            objects: std::collections::BTreeMap::new(),
            urgent_operations: Vec::new(),
            tick: None,
            max_clocks,
            holders: Vec::new(),
            task_timing_rows: Vec::new(),
            task_releases: Vec::new(),
            task_guarded: None,
        })
    }

    /// The bound on the live clocks of a state.
    pub fn max_clocks(&self) -> std::num::NonZeroU64 {
        self.max_clocks
    }

    /// The live clocks of `state` (FSpec FR-415 "Cardinality bound"): for
    /// each object the state holds and each clock field of its type, one
    /// clock outside collections, and below a collection one for each
    /// element it holds, whether or not the element has a listed place.
    pub fn live_clocks(&self, state: &ModelSimState) -> u64 {
        if self.free_delay {
            return 0;
        }
        let typing = self.system.typing();
        let mut live = 0_u64;
        for holder in &self.holders {
            let Some(field) = self.model.and_then(|model| model.clock(holder.clock)) else {
                continue;
            };
            let Some(stored) = holder
                .stored(state)
                .filter(|stored| self.owner_type_matches(&holder.object, stored))
            else {
                continue;
            };
            // The steps through the innermost collection: the clock below
            // it is no data component to read.
            let through = field
                .path()
                .iter()
                .rposition(|step| {
                    matches!(step, ClockPlaceStep::Slot(_) | ClockPlaceStep::Union(_))
                })
                .map_or(0, |last| last + 1);
            if through == 0 {
                // An absent `Option<Clock>` holds no clock.
                let absent = field.presence_bit()
                    && !matches!(
                        stored.fields.get(field.field()),
                        Some(filament_exact::Value::Boolean(true))
                    );
                if !absent {
                    live = live.saturating_add(1);
                }
                continue;
            }
            let Some(ClockPlaceStep::Field(first)) = field.path().first() else {
                continue;
            };
            let Some(fields) = self.system.fields.get(&stored.type_identity) else {
                continue;
            };
            let Some(value) = fields
                .iter()
                .find(|declared| declared.name == *first)
                .and_then(|declared| stored.fields.get(&declared.key))
            else {
                continue;
            };
            // Every value the path reaches, element by element.
            let mut pending = vec![(value, &field.path()[1..through])];
            while let Some((value, rest)) = pending.pop() {
                match rest.split_first() {
                    // An element of a `Sequence<Option<Clock>>` is live
                    // while its bit is set.
                    None if field.presence_bit()
                        && !matches!(value, filament_exact::Value::Boolean(true)) => {}
                    None => live = live.saturating_add(1),
                    Some((ClockPlaceStep::Field(name), rest)) => {
                        if let Some(next) = typing.component(value, name) {
                            pending.push((next, rest));
                        }
                    }
                    // A union case's clock is live while the value is
                    // that case.
                    Some((ClockPlaceStep::Union(case), rest)) => {
                        if is_case(value, case) {
                            pending.push((value, rest));
                        }
                    }
                    Some((ClockPlaceStep::Slot(_), rest)) => match value {
                        filament_exact::Value::Collection(collection) => {
                            pending.extend(
                                collection.elements().iter().map(|element| (element, rest)),
                            );
                        }
                        // A collection of bare clocks: one live clock per
                        // element its count member holds.
                        filament_exact::Value::Integer(count) => {
                            live = live.saturating_add(count.to_u64().unwrap_or(u64::MAX));
                        }
                        _ => {}
                    },
                }
            }
        }
        live
    }

    /// [`TimedStop::MaxClocks`] when the live clocks of `state` exceed
    /// `max_clocks`.
    ///
    /// # Errors
    ///
    /// [`TimedStop::UnplacedElement`] when a live clock has no place: the
    /// listing is sized so that this never happens within the bound.
    fn within_max_clocks(&self, state: &ModelSimState) -> Result<(), TimedStop> {
        let live = self.live_clocks(state);
        if live > self.max_clocks.get() {
            return Err(TimedStop::MaxClocks {
                max_clocks: self.max_clocks.get(),
            });
        }
        let placed = self
            .places
            .iter()
            .filter(|place| self.live(place, state))
            .count() as u64;
        if placed < live {
            return Err(TimedStop::UnplacedElement { live, placed });
        }
        Ok(())
    }

    /// Whether a step of the model may carry a clock between slots
    /// ([`GuardedStep::carries`]): a step writes a clock collection whole
    /// (FR-230 "Collection-valued writes"), or a clock lies below a set,
    /// ordered set or bag slot of elements with data, which a step matches by equal data
    /// wherever they land (FR-120-AC-26). The refinement zone checker has
    /// not yet mapped these carried clock places.
    pub fn carries_clocks(&self) -> bool {
        let Some(model) = self.model else {
            return false;
        };
        model
            .resets()
            .iter()
            .any(|resets| !resets.writes().is_empty())
            || model.clocks().iter().any(|clock| match clock.path() {
                // A collection of bare clocks: its slots hold no data, so
                // they keep their clocks by position.
                [ClockPlaceStep::Field(_), ClockPlaceStep::Slot(_)] => false,
                path => path.iter().any(
                    |step| matches!(step, ClockPlaceStep::Slot(shape) if !shape.ordered() || shape.unique()),
                ),
            })
    }

    /// The underlying model system.
    pub fn system(&self) -> &'s ModelSystem<'a> {
        self.system
    }

    /// The checked timed model.
    ///
    /// # Panics
    ///
    /// For a free-delay source, which has no timed model. Use
    /// [`Self::timed_model`] to check whether one is present.
    pub fn model(&self) -> &'s CheckedTimedModel {
        self.model.expect("free-delay subjects have no timed model")
    }

    /// The checked timed model, absent for an explicitly free-delay source.
    pub fn timed_model(&self) -> Option<&'s CheckedTimedModel> {
        self.model
    }

    /// The time source.
    ///
    /// # Panics
    ///
    /// For a free-delay source, which has no concrete time-source
    /// declaration.
    pub fn source(&self) -> &'s ModelTimeSource {
        self.source
            .expect("free-delay subjects have no time source")
    }

    /// Whether this source represents arbitrary free delays and has no
    /// concrete clock placements.
    pub fn is_free_delay(&self) -> bool {
        self.free_delay
    }

    /// The clock places: for each clock field in the timed model's order,
    /// each object of its owner's universe, in canonical order, and for a
    /// clock in collections each slot up to the declared maxima, in
    /// ascending slot order.
    pub fn places(&self) -> &[ClockPlace] {
        &self.places
    }

    /// FSpec FR-430 "Reductions over a dense-time subject": the image of
    /// each clock place under `permutation`, in place order. The place of
    /// clock `c` at slots `s` on the object held under key `k` maps to the
    /// place of `c` at the same slots on the object held under the mapped
    /// key. Returns `None` if the populations disagree on the mapped key
    /// or the mapped object has no corresponding place.
    pub fn place_images(&self, permutation: &Permutation) -> Option<Vec<usize>> {
        self.places
            .iter()
            .map(|place| {
                let key = place.object.object().as_str();
                let mut images = place
                    .populations
                    .iter()
                    .map(|population| permutation.image(population, key));
                let image = images.next()?;
                if images.any(|candidate| candidate != image) {
                    return None;
                }
                self.places.iter().position(|other| {
                    other.clock == place.clock
                        && other.slots == place.slots
                        && other.populations == place.populations
                        && other.object.object().as_str() == image
                })
            })
            .collect()
    }

    /// Whether the presence bits of `post` are the ones `vector`'s step
    /// writes and its postconditions require (FR-230 "Presence bit"): a
    /// guarded place a postcondition requires present or absent is so at
    /// `post`; a reset of an `Option<Clock>` of the receiver, or a write of
    /// a union field's clock case constructor, makes it present, a drop
    /// (`self.v = absent`, a write of another case) makes it absent, and
    /// every other guarded place of an object `pre` holds keeps its
    /// presence, except that a union value may leave a clock case (FSpec
    /// FR-415-AC-21). A frame writing the field enumerates every value; this
    /// keeps the written one, so a case switch into a clock case that no
    /// write makes leaves no successor: there is no implicit reset. A reset
    /// of a `Clock` parameter writes the place `instance` binds it to.
    fn bits_follow(
        &self,
        vector: &super::frames::EnabledVector,
        instance: &[(usize, usize)],
        pre: &ModelSimState,
        post: &ModelSimState,
    ) -> bool {
        let clauses: Vec<_> = self
            .model()
            .resets()
            .iter()
            .filter(|resets| {
                *resets.operation().declaring() == vector.declaring
                    && resets.operation().declaration().name() == vector.name
            })
            .collect();
        let set: Vec<ClockId> = clauses
            .iter()
            .flat_map(|resets| resets.resets())
            .filter(|reset| {
                reset.selection().is_none()
                    && reset.parameter().is_none()
                    && reset.slots().is_empty()
            })
            .map(|reset| reset.clock())
            .collect();
        // The places a reset of a `Clock` parameter writes for `instance`.
        let bound: Vec<usize> = clauses
            .iter()
            .flat_map(|resets| resets.resets())
            .filter(|reset| reset.selection().is_none())
            .filter_map(|reset| {
                let parameter = reset.parameter()?;
                instance
                    .iter()
                    .find(|(position, _)| *position == parameter)
                    .map(|(_, place)| *place)
                    .filter(|place| {
                        self.places
                            .get(*place)
                            .is_some_and(|held| held.clock == reset.clock())
                    })
            })
            .collect();
        let dropped: Vec<ClockId> = clauses
            .iter()
            .flat_map(|resets| resets.drops())
            .copied()
            .collect();
        // A postcondition's presence requirements on the receiver's
        // post-state (`present(self.v)`, `not present(self.v)`).
        let required = clauses.iter().flat_map(|resets| resets.requires()).copied();
        if !self.presences_hold(post, &vector.receiver, required) {
            return false;
        }
        self.places.iter().enumerate().all(|(index, place)| {
            // An `Option<Clock>` place, or a union case's clock outside
            // collections: guarded by its presence.
            // An element of a `Sequence<Option<Clock>>` follows once the
            // step's resets are known ([`Self::slot_bits_follow`]).
            let guarded = place.slots.is_empty()
                && self
                    .model
                    .and_then(|model| model.clock(place.clock))
                    .is_some_and(|field| {
                        field.presence_bit()
                            || field
                                .path()
                                .iter()
                                .any(|step| matches!(step, ClockPlaceStep::Union(_)))
                    });
            if !guarded {
                return true;
            }
            if place.stored(pre).is_none() || place.stored(post).is_none() {
                return true;
            }
            let (before, after) = (self.live(place, pre), self.live(place, post));
            let receiver = place.holds(&vector.receiver);
            if receiver && dropped.contains(&place.clock) {
                return !after;
            }
            let written = (receiver && set.contains(&place.clock)) || bound.contains(&index);
            // FSpec FR-415-AC-21: a place becomes present only by a write
            // of its clock. An `Option<Clock>` bit does not change unless
            // written; a union value may leave its case, dropping the case's
            // clock, but never enters a clock case unwritten.
            let union = self
                .model()
                .clock(place.clock)
                .is_some_and(|field| !field.presence_bit());
            if union {
                !after || written || before
            } else {
                after == (written || before)
            }
        })
    }

    /// The presence at `state` of every guarded place outside collections
    /// a predicate names `r.f` or `r.f.c`, by object, field and union case:
    /// what `present(r.f)` of another object reads (FR-230 "Presence is
    /// derived").
    fn place_presences(&self, state: &ModelState) -> PlacePresences {
        self.place_presences_in(state, None)
            .expect("unqualified presence construction has no admission refusal")
    }

    /// Derive ordinary clock presence using the original caller's local
    /// work and storage prefix. The model must use that caller's work scope.
    ///
    /// This does not construct or admit a state observation.
    ///
    /// # Errors
    /// Original admission, cancellation, overflow or allocation refusal.
    #[implements("FR-204-AC-45")]
    pub fn place_presences_with_budget(
        &self,
        state: &ModelState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<PlacePresences, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        scope.finish_key(self.place_presences_in(state, Some(&scope)))
    }

    #[implements("FR-204-AC-45")]
    fn place_presences_in(
        &self,
        state: &ModelState,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<PlacePresences, ExpansionStop> {
        visit(policy, 1)?;
        let mut slots = std::collections::BTreeMap::new();
        for holder in &self.holders {
            visit(policy, 1)?;
            let Some(field) = self
                .model()
                .clock(holder.clock)
                .filter(|field| field.presence_bit())
            else {
                continue;
            };
            let [ClockPlaceStep::Field(name), ClockPlaceStep::Slot(_)] = field.path() else {
                continue;
            };
            let Some(filament_exact::Value::Collection(bits)) = holder
                .stored_in_policy(state, policy)?
                .and_then(|stored| stored.fields.get(field.field()))
            else {
                continue;
            };
            let mut present = Vec::new();
            reserve(policy, &mut present, bits.elements().len())?;
            for bit in bits.elements() {
                visit(policy, 1)?;
                present.push(matches!(bit, filament_exact::Value::Boolean(true)));
            }
            super::key_budget::admit_reference_clone(&holder.object, policy)?;
            let name = text_copy(name, policy)?;
            map_entry::<(ObjectReference, String), Vec<bool>>(policy, slots.len())?;
            slots.insert((holder.object.clone(), name), present);
        }
        let mut places = std::collections::BTreeMap::new();
        for place in &self.places {
            visit(policy, 1)?;
            if !place.slots.is_empty() {
                continue;
            }
            let Some(field) = self.model.and_then(|model| model.clock(place.clock)) else {
                continue;
            };
            let key = if field.presence_bit() {
                match field.path() {
                    [ClockPlaceStep::Field(name)] => Some((text_copy(name, policy)?, None)),
                    _ => None,
                }
            } else {
                place_presence_key(field.path(), policy)?
            };
            let Some((name, case)) = key else {
                continue;
            };
            super::key_budget::admit_reference_clone(&place.object, policy)?;
            map_entry::<(ObjectReference, String, Option<String>), bool>(policy, places.len())?;
            places.insert(
                (place.object.clone(), name, case),
                self.live_in_policy(place, state, policy)?,
            );
        }
        Ok(PlacePresences { places, slots })
    }

    /// Whether the presence bit of every element of a
    /// `Sequence<Option<Clock>>` that its collection holds at `post` follows
    /// the step's writes (FR-230 "Presence bit", FSpec FR-415-AC-21): an
    /// element whose place `writes` resets is present, one held at `pre` too
    /// keeps its bit, and one the step adds unwritten is absent. There is no
    /// implicit reset or drop, as of an `Option<Clock>` field.
    fn slot_bits_follow(
        &self,
        pre: &ModelSimState,
        post: &ModelSimState,
        writes: &[usize],
    ) -> bool {
        let bits = |state: &ModelSimState, place: &ClockPlace, field: &DeclarationKey| match place
            .stored(state)?
            .fields
            .get(field)?
        {
            filament_exact::Value::Collection(bits) => Some(bits.elements().len()),
            _ => None,
        };
        self.places.iter().enumerate().all(|(at, place)| {
            let Some(field) = self
                .model()
                .clock(place.clock)
                .filter(|field| field.presence_bit())
            else {
                return true;
            };
            let [slot] = place.slots[..] else {
                return true;
            };
            let held = |state: &ModelSimState| {
                bits(state, place, field.field()).is_some_and(|len| slot < len)
            };
            if !held(post) {
                return true;
            }
            let after = self.live(place, post);
            if writes.contains(&at) {
                after
            } else if held(pre) {
                after == self.live(place, pre)
            } else {
                !after
            }
        })
    }

    /// Whether each `Option<Clock>` place of `object` in `presences` is
    /// present at `state` exactly when its entry says so (FR-230 "Presence
    /// bit").
    fn presences_hold(
        &self,
        state: &ModelSimState,
        object: &ObjectReference,
        presences: impl IntoIterator<Item = (ClockId, bool)>,
    ) -> bool {
        self.presences_hold_in(state, object, presences, None)
            .expect("unqualified presence checks have no admission refusal")
    }

    #[implements("FR-204-AC-45")]
    fn presences_hold_in(
        &self,
        state: &ModelSimState,
        object: &ObjectReference,
        presences: impl IntoIterator<Item = (ClockId, bool)>,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<bool, ExpansionStop> {
        for (clock, present) in presences {
            visit(policy, 1)?;
            let live = match self
                .place_in(object, clock, policy)?
                .and_then(|at| self.places.get(at))
            {
                Some(place) => self.live_in_policy(place, state.state(), policy)?,
                None => false,
            };
            if live != present {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether each element place of `presences` is live at its binding's
    /// held slot exactly when it must be present (FR-930 "Shared binder").
    fn element_presences_hold(
        &self,
        state: &ModelSimState,
        object: &ObjectReference,
        presences: &[(ClockId, ClockElementBinding, bool)],
    ) -> bool {
        presences.iter().all(|(clock, binding, present)| {
            let ClockSlotRef::Held(slot) = binding.slot() else {
                return false;
            };
            let live = self
                .place_at(object, *clock, &[slot])
                .and_then(|place| self.places.get(place))
                .is_some_and(|place| self.live(place, state));
            live == *present
        })
    }

    /// The place of `clock` on `object`, `None` for a clock in a collection,
    /// which has one place for each slot.
    pub fn place(&self, object: &ObjectReference, clock: ClockId) -> Option<usize> {
        self.place_in(object, clock, None)
            .expect("unqualified place lookup has no admission refusal")
    }

    #[implements("FR-204-AC-45")]
    fn place_in(
        &self,
        object: &ObjectReference,
        clock: ClockId,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Option<usize>, ExpansionStop> {
        for (at, place) in self.places.iter().enumerate() {
            visit(policy, 1)?;
            if place.clock == clock && place.slots.is_empty() && place.holds(object) {
                return Ok(Some(at));
            }
        }
        Ok(None)
    }

    /// The place of `clock` on `object` at the slots `slots`, one for each
    /// collection on the clock's path.
    fn place_at(&self, object: &ObjectReference, clock: ClockId, slots: &[u64]) -> Option<usize> {
        self.places.iter().position(|place| {
            place.clock == clock
                && place.holds(object)
                && place.slots.len() == slots.len()
                && place
                    .slots
                    .iter()
                    .zip(slots)
                    .all(|(held, wanted)| u64::try_from(*held).is_ok_and(|held| held == *wanted))
        })
    }

    /// Whether `place` has a value at `state`: `state` holds its object
    /// and every collection on its path holds its slot (FR-230 "Clock
    /// collections": a slot is live exactly while the collection holds it).
    pub fn live(&self, place: &ClockPlace, state: &ModelSimState) -> bool {
        self.live_in(place, state.state())
    }

    /// Read the existing live-place relation under the caller's original
    /// local work and integer admission. The worker must share the caller's
    /// work scope; declaration/conformance leaves have their own owner.
    ///
    /// # Errors
    /// Original admission, cancellation, allocation or size refusal.
    #[implements("FR-204-AC-45")]
    pub fn live_with_budget(
        &self,
        place: &ClockPlace,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<bool, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        scope.finish_key(self.live_in_policy(place, state.state(), Some(&scope)))
    }

    /// [`Self::live`] in the model state `state`.
    fn live_in(&self, place: &ClockPlace, state: &ModelState) -> bool {
        self.live_in_policy(place, state, None)
            .expect("unqualified live-place read has no admission refusal")
    }

    #[implements("FR-204-AC-45")]
    fn live_in_policy(
        &self,
        place: &ClockPlace,
        state: &ModelState,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<bool, ExpansionStop> {
        visit(policy, 1)?;
        let Some(stored) = place
            .stored_in_policy(state, policy)?
            .filter(|stored| self.owner_type_matches(&place.object, stored))
        else {
            return Ok(false);
        };
        let Some(field) = self.model.and_then(|model| model.clock(place.clock)) else {
            return Ok(false);
        };
        // An `Option<Clock>` place is live while its presence bit is set
        // (FR-230 "Presence bit").
        if field.presence_bit() && place.slots.is_empty() {
            return Ok(matches!(
                stored.fields.get(field.field()),
                Some(filament_exact::Value::Boolean(true))
            ));
        }
        let mut guarded = false;
        for step in field.path() {
            visit(policy, 1)?;
            if matches!(step, ClockPlaceStep::Union(_)) {
                guarded = true;
                break;
            }
        }
        if place.slots.is_empty() && !guarded {
            return Ok(true);
        }
        let typing = self.system.typing();
        let mut slots = place.slots.iter();
        // The steps through the innermost collection: the clock below it is
        // no data component to read.
        let mut through = 0;
        for (at, step) in field.path().iter().enumerate().rev() {
            visit(policy, 1)?;
            if matches!(step, ClockPlaceStep::Slot(_) | ClockPlaceStep::Union(_)) {
                through = at + 1;
                break;
            }
        }
        let mut steps = field.path()[..through].iter();
        let Some(ClockPlaceStep::Field(first)) = steps.next() else {
            return Ok(false);
        };
        let Some(fields) = self.system.fields.get(&stored.type_identity) else {
            return Ok(false);
        };
        let mut selected = None;
        for declared in fields.iter() {
            visit(policy, 1)?;
            if declared.name == *first {
                selected = stored.fields.get(&declared.key);
                break;
            }
        }
        let Some(mut value) = selected else {
            return Ok(false);
        };
        for step in steps {
            visit(policy, 1)?;
            let next = match step {
                ClockPlaceStep::Field(name) => typing.component(value, name),
                // FR-230: a union case's place is live while the value is
                // that case.
                ClockPlaceStep::Union(case) => is_case(value, case).then_some(value),
                ClockPlaceStep::Slot(_) => match (value, slots.next()) {
                    (filament_exact::Value::Collection(collection), Some(slot)) => {
                        collection.elements().get(*slot)
                    }
                    // A collection of bare clocks: its count member
                    // (FR-120-AC-26) holds the slots below it.
                    (filament_exact::Value::Integer(count), Some(slot)) => {
                        let slot = u64::try_from(*slot).map_err(|_| match policy {
                            Some(policy) => policy.fail(super::ModelKeyError::SizeOverflow),
                            None => stop(BROKEN),
                        })?;
                        let slot = Integer::from(slot);
                        if let Some(policy) = policy {
                            policy.integer(count)?;
                            policy.integer(&slot)?;
                        }
                        return Ok(slot < *count);
                    }
                    _ => None,
                },
            };
            match next {
                Some(next) => value = next,
                None => return Ok(false),
            }
        }
        // An element of a `Sequence<Option<Clock>>` is live while the
        // collection holds it and its bit is set (FR-230-AC-41).
        Ok(!field.presence_bit() || matches!(value, filament_exact::Value::Boolean(true)))
    }

    /// The initial timed states: each initial model state with every clock 0.
    #[implements("FR-230-AC-48")]
    pub fn initial(&self) -> Result<Vec<TimedState>, ExpansionStop> {
        self.initial_in_scope(None)
    }

    /// Original timed initial construction with cumulative caller admission.
    ///
    /// # Errors
    /// Original work, storage, integer representation, cancellation, allocation
    /// and capacity refusals remain separate from later source-shape checks.
    #[implements("FR-204-AC-45", "FR-230-AC-48")]
    pub fn initial_with_budget(
        &self,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<TimedState>, super::ModelKeyExpansionError> {
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        scope.finish(self.initial_in_scope(Some(&scope)))
    }

    #[implements("FR-204-AC-45", "FR-230-AC-48")]
    fn initial_in_scope(
        &self,
        policy: Option<&dyn super::key_budget::KeyPolicy>,
    ) -> Result<Vec<TimedState>, ExpansionStop> {
        let initial = self.system.initial_states()?;
        let mut result = Vec::new();
        if self.free_delay {
            for state in initial {
                if let Some(policy) = policy {
                    policy.work(1)?;
                }
                super::key_budget::admit_state_clone(state, policy)?;
                super::key_budget::reserve(policy, &mut result, 1)?;
                result.push(TimedState::new(
                    state.clone(),
                    ClockValuation::new(Vec::new()),
                ));
            }
            return Ok(result);
        }
        if let Some(policy) = policy {
            policy.work(
                u64::try_from(self.places.len())
                    .map_err(|_| policy.fail(super::ModelKeyError::SizeOverflow))?
                    .saturating_add(1),
            )?;
            policy.integer(&Integer::zero())?;
            policy.integer(&Integer::one())?;
        }
        let mut clocks = Vec::new();
        super::key_budget::reserve(policy, &mut clocks, self.places.len())?;
        clocks.resize(self.places.len(), zero());
        let zero = ClockValuation(clocks);
        let mut discrete: Vec<(u64, ModelSimState)> = Vec::new();
        for state in initial {
            if let Some(policy) = policy {
                policy.work(1)?;
            }
            let states = self.unbounded_counts_in_scope(state, policy)?;
            super::key_budget::reserve(policy, &mut discrete, states.len())?;
            discrete.extend(states);
        }
        if let Some(policy) = policy {
            super::key_budget::sort(policy, &mut discrete, |left, right| {
                policy.work(1)?;
                Ok(left.0.cmp(&right.0))
            })?;
        } else {
            discrete.sort_by_key(|(added, _)| *added);
        }
        for (_, discrete) in discrete {
            if let Some(policy) = policy {
                policy.work(
                    u64::try_from(zero.values().len())
                        .map_err(|_| policy.fail(super::ModelKeyError::SizeOverflow))?
                        .saturating_add(1),
                )?;
            }
            let mut clocks = Vec::new();
            super::key_budget::reserve(policy, &mut clocks, zero.values().len())?;
            clocks.extend_from_slice(zero.values()); // Original all-zero inline scalars.
            super::key_budget::reserve(policy, &mut result, 1)?;
            result.push(TimedState::new(discrete, ClockValuation::new(clocks)));
        }
        Ok(result)
    }

    /// Every initial pure-clock count and the original one-past-max sentinel.
    #[implements("FR-204-AC-45", "FR-230-AC-48")]
    #[implements("FR-226-AC-9")]
    fn unbounded_counts_in_scope(
        &self,
        state: &ModelSimState,
        policy: Option<&dyn super::key_budget::KeyPolicy>,
    ) -> Result<Vec<(u64, ModelSimState)>, ExpansionStop> {
        let mut holders = Vec::<(&DeclarationKey, &str, &DeclarationKey, u64)>::new();
        if !self.free_delay {
            for (type_key, field, min, max) in &self.system.clock_counts {
                if let Some(policy) = policy {
                    policy.work(1)?;
                }
                if max.is_some() {
                    continue;
                }
                for (population, objects) in &state.state().populations {
                    if let Some(policy) = policy {
                        policy.work(1)?;
                    }
                    for (key, object) in objects.iter() {
                        if let Some(policy) = policy {
                            let bytes = type_key
                                .package
                                .len()
                                .saturating_add(type_key.node.len())
                                .saturating_add(object.type_identity.package.len())
                                .saturating_add(object.type_identity.node.len())
                                .saturating_add(1);
                            policy
                                .work(u64::try_from(bytes).map_err(|_| {
                                    policy.fail(super::ModelKeyError::SizeOverflow)
                                })?)?;
                        }
                        if object.type_identity != *type_key {
                            continue;
                        }
                        super::key_budget::reserve(policy, &mut holders, 1)?;
                        holders.push((population, key.as_ref(), &field.key, *min));
                    }
                }
            }
        }
        let mut states = Vec::new();
        if holders.is_empty() {
            super::key_budget::admit_state_clone(state, policy)?;
            super::key_budget::reserve(policy, &mut states, 1)?;
            states.push((0, state.clone()));
            return Ok(states);
        }
        for total in 0_u64.. {
            if let Some(policy) = policy {
                policy.work(1)?;
            }
            let distributions = distributions_in_scope(total, holders.len(), policy)?;
            let mut level = Vec::new();
            for added in &distributions {
                super::key_budget::admit_state_clone(state, policy)?;
                let mut next = state.clone();
                for ((population, key, field, min), extra) in holders.iter().zip(added) {
                    if let Some(policy) = policy {
                        policy.work(1)?;
                    }
                    let count = Integer::from(min.saturating_add(*extra));
                    if let Some(policy) = policy {
                        policy.integer(&count)?;
                    }
                    super::key_budget::admit_object_mut(&next, population, key, field, policy)?;
                    if let Some(policy) = policy {
                        let bytes = field.package.len().saturating_add(field.node.len());
                        policy.work(
                            u64::try_from(bytes)
                                .map_err(|_| policy.fail(super::ModelKeyError::SizeOverflow))?,
                        )?;
                        policy.admit(bytes)?;
                    }
                    next.write_field(
                        population,
                        key,
                        field,
                        Some(filament_exact::Value::Integer(count)),
                    );
                }
                super::key_budget::reserve(policy, &mut level, 1)?;
                level.push(next);
            }
            let Some(first) = level.first() else {
                break;
            };
            if let Some(policy) = policy {
                policy.work(
                    u64::try_from(self.places.len())
                        .map_err(|_| policy.fail(super::ModelKeyError::SizeOverflow))?
                        .saturating_add(1),
                )?;
            }
            if self.live_clocks(first) > self.max_clocks.get() {
                // The legacy result contains only the first one-past-bound state.
                let first = level
                    .into_iter()
                    .next()
                    .expect("the first level member exists");
                super::key_budget::reserve(policy, &mut states, 1)?;
                states.push((total, first));
                break;
            }
            super::key_budget::reserve(policy, &mut states, level.len())?;
            states.extend(level.into_iter().map(|state| (total, state)));
        }
        Ok(states)
    }

    /// The truth of `reading` for `object`, or the stop an undecided one is.
    #[implements("FR-204-AC-45")]
    fn truth(
        reading: PredicateReading,
        object: Option<&ObjectReference>,
        site: &dyn Fn() -> Result<TimedSite, ExpansionStop>,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<bool, TimedStop> {
        match reading {
            PredicateReading::True => Ok(true),
            PredicateReading::False => Ok(false),
            PredicateReading::Undefined { cause, .. } if absent(&cause) => Ok(false),
            PredicateReading::Undefined { cause, location } => {
                if let Some(object) = object {
                    super::key_budget::admit_reference_clone(object, policy)?;
                }
                local_admission::admit(policy, size_of::<UndecidedReading>())?;
                Err(TimedStop::undecided_at(
                    site()?,
                    object.cloned(),
                    cause,
                    location,
                ))
            }
            PredicateReading::Refused(_) => {
                if let Some(object) = object {
                    super::key_budget::admit_reference_clone(object, policy)?;
                }
                local_admission::admit(policy, size_of::<UndecidedReading>())?;
                Err(TimedStop::undecided(site()?, object.cloned(), None))
            }
        }
    }

    /// The predicate at `state` about each held object of `context`, in universe order.
    #[implements("FR-204-AC-45")]
    fn about(
        &self,
        state: &ModelSimState,
        predicate: &CheckedTimedPredicate,
        context: &EffectiveId,
        site: &dyn Fn() -> Result<TimedSite, ExpansionStop>,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Vec<(ObjectReference, bool)>, TimedStop> {
        let mut present = Vec::new();
        for object in self.objects.get(context).into_iter().flatten() {
            visit(policy, 1)?;
            if self
                .stored(state, object)
                .is_some_and(|stored| self.owner_type_matches(object, stored))
            {
                reserve(policy, &mut present, 1)?;
                present.push(object);
            }
        }
        let mut bound = Vec::new();
        reserve(policy, &mut bound, present.len())?;
        for &object in &present {
            visit(policy, 1)?;
            bound.push((predicate, Some(object), Vec::new()));
        }
        let readings = self.system.state_predicates_with_in(
            state,
            &bound,
            self.place_presences_in(state.state(), policy)?,
            policy,
        )?;
        let mut result = Vec::new();
        reserve(policy, &mut result, present.len())?;
        for (object, reading) in present.into_iter().zip(readings) {
            visit(policy, 1)?;
            // Preserve predicate refusal precedence over the retained result copy.
            let holds = Self::truth(reading, Some(object), site, policy)?;
            super::key_budget::admit_reference_clone(object, policy)?;
            result.push((object.clone(), holds));
        }
        Ok(result)
    }

    /// The predicate, which reads no `self`, once at `state`.
    #[implements("FR-204-AC-45")]
    fn at_state(
        &self,
        state: &ModelSimState,
        predicate: &CheckedTimedPredicate,
        site: &dyn Fn() -> Result<TimedSite, ExpansionStop>,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<bool, TimedStop> {
        let readings = self.system.state_predicates_with_in(
            state,
            &[(predicate, None, Vec::new())],
            self.place_presences_in(state.state(), policy)?,
            policy,
        )?;
        let [reading] = <[PredicateReading; 1]>::try_from(readings).map_err(|_| stop(BROKEN))?;
        Self::truth(reading, None, site, policy)
    }

    /// The upper bounds of every time invariant that applies at `state`,
    /// over places: an invariant applies to an object when its `when`
    /// predicate holds of it.
    ///
    /// # Errors
    ///
    /// [`TimedStop`] when the state cannot be observed or a predicate has no
    /// truth value.
    #[implements("FR-204-AC-45")]
    pub fn invariants(&self, state: &ModelSimState) -> Result<Vec<PlaceConstraint>, TimedStop> {
        self.invariants_in(state, None)
    }

    /// Read the existing invariant relation under the caller's original
    /// local work, storage and scalar prefix. `self` must have been created
    /// with that caller's work scope. Observation funding is a separate owner.
    ///
    /// # Errors
    /// Original admission/cancellation or the unchanged timed predicate stop.
    #[implements("FR-204-AC-45")]
    pub fn invariants_with_budget(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Result<Vec<PlaceConstraint>, TimedStop>, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = self.invariants_in(state, Some(&scope));
        if let Some(error) = scope.refused.borrow_mut().take() {
            return Err(error);
        }
        cancel.poll();
        if let Some(cause) = cancel.tripped() {
            return Err(super::ModelKeyError::Cancelled(cause));
        }
        Ok(result)
    }

    #[implements("FR-204-AC-45")]
    fn invariants_in(
        &self,
        state: &ModelSimState,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Vec<PlaceConstraint>, TimedStop> {
        visit(policy, 1)?;
        if self.free_delay {
            return Ok(Vec::new());
        }
        let mut bounds = Vec::new();
        for invariant in self.model.into_iter().flat_map(|model| model.invariants()) {
            visit(policy, 1)?;
            let holding = self.applying(
                state,
                invariant.alternatives(),
                invariant.context(),
                &|| {
                    Ok(TimedSite::Invariant {
                        name: text_copy(invariant.name(), policy)?,
                    })
                },
                policy,
            )?;
            for object in holding {
                visit(policy, 1)?;
                self.over(&object, invariant.bounds(), state, policy, |bound| {
                    reserve(policy, &mut bounds, 1)?;
                    bounds.push(bound);
                    Ok(true)
                })?;
            }
        }
        Ok(bounds)
    }

    /// The name of the first time invariant, in model order, that applies
    /// at `state`'s discrete state and whose bound `state`'s clocks break:
    /// what a delay or target refusal names (FR-237). `None` when every
    /// applying bound holds.
    ///
    /// # Errors
    ///
    /// As [`Self::invariants`].
    pub fn broken_invariant(&self, state: &TimedState) -> Result<Option<String>, TimedStop> {
        if self.free_delay {
            return Ok(None);
        }
        for invariant in self.model.into_iter().flat_map(|model| model.invariants()) {
            let holding = self.applying(
                &state.discrete,
                invariant.alternatives(),
                invariant.context(),
                &|| {
                    Ok(TimedSite::Invariant {
                        name: invariant.name().to_owned(),
                    })
                },
                None,
            )?;
            for object in holding {
                if !self.over(
                    &object,
                    invariant.bounds(),
                    &state.discrete,
                    None,
                    |bound| Ok(bound.holds(&state.clocks)),
                )? {
                    return Ok(Some(invariant.name().to_owned()));
                }
            }
        }
        Ok(None)
    }

    /// The objects of type `context` a time invariant with `alternatives`
    /// applies to at `state`: those of which one alternative holds, and every
    /// object when an alternative that reads no `self` holds at the state.
    #[implements("FR-204-AC-45")]
    fn applying(
        &self,
        state: &ModelSimState,
        alternatives: &[filament_checked::model::timed::CheckedClockAlternative],
        context: &EffectiveId,
        site: &dyn Fn() -> Result<TimedSite, ExpansionStop>,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Vec<ObjectReference>, TimedStop> {
        let holding = self.holding(state, alternatives, context, site, policy)?;
        if holding.at_state {
            let objects = self.objects.get(context).map_or(&[][..], Vec::as_slice);
            let mut result = Vec::new();
            reserve(policy, &mut result, objects.len())?;
            for object in objects {
                visit(policy, 1)?;
                super::key_budget::admit_reference_clone(object, policy)?;
                result.push(object.clone());
            }
            return Ok(result);
        }
        Ok(holding.objects)
    }

    /// Objects of `context` selected by the existing alternatives, in original order.
    #[implements("FR-204-AC-45")]
    fn holding(
        &self,
        state: &ModelSimState,
        alternatives: &[filament_checked::model::timed::CheckedClockAlternative],
        context: &EffectiveId,
        site: &dyn Fn() -> Result<TimedSite, ExpansionStop>,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Holding, TimedStop> {
        let mut holding = Vec::new();
        let mut at_state = false;
        for alternative in alternatives {
            visit(policy, 1)?;
            let predicate = alternative.predicate();
            if alternative.presences().is_empty() && !predicate.reads_self() {
                at_state = at_state || self.at_state(state, predicate, site, policy)?;
                continue;
            }
            for (object, holds) in self.about(state, predicate, context, site, policy)? {
                visit(policy, 1)?;
                let mut present = false;
                if holds {
                    for held in &holding {
                        visit(policy, 1)?;
                        if held == &object {
                            present = true;
                            break;
                        }
                    }
                }
                if holds
                    && !present
                    && self.presences_hold_in(
                        state,
                        &object,
                        alternative.presences().iter().copied(),
                        policy,
                    )?
                {
                    reserve(policy, &mut holding, 1)?;
                    holding.push(object);
                }
            }
        }
        let objects = self.objects.get(context).map_or(&[][..], Vec::as_slice);
        if let Some(policy) = policy {
            let position = |object: &ObjectReference| -> Result<Option<usize>, ExpansionStop> {
                for (at, held) in objects.iter().enumerate() {
                    policy.work(1)?;
                    if held == object {
                        return Ok(Some(at));
                    }
                }
                Ok(None)
            };
            super::key_budget::sort(policy, &mut holding, |left, right| {
                Ok(position(left)?.cmp(&position(right)?))
            })?;
        } else {
            holding.sort_by_key(|object| objects.iter().position(|held| held == object));
        }
        Ok(Holding {
            objects: holding,
            at_state,
        })
    }

    /// `constraints` over `object`'s places live at `state`: a clock place
    /// of the object, and for a constraint whose slots are each
    /// [`ClockSlotRef::Family`] every live slot place of its clock
    /// (FR-230 "Clock constraints on a type"). A place that is not live has
    /// no value to bound.
    #[implements("FR-204-AC-45")]
    fn over(
        &self,
        object: &ObjectReference,
        constraints: &[CheckedClockConstraint],
        state: &ModelSimState,
        policy: Option<&dyn KeyPolicy>,
        mut receive: impl FnMut(PlaceConstraint) -> Result<bool, ExpansionStop>,
    ) -> Result<bool, ExpansionStop> {
        for constraint in constraints {
            visit(policy, 1)?;
            let mut every_slot = !constraint.slots().is_empty();
            for slot in constraint.slots() {
                visit(policy, 1)?;
                if *slot != ClockSlotRef::Family {
                    every_slot = false;
                    break;
                }
            }
            for (place, held) in self.places.iter().enumerate() {
                visit(policy, 1)?;
                if held.clock == constraint.clock()
                    && held.holds(object)
                    && if every_slot {
                        held.slots.len() == constraint.slots().len()
                    } else {
                        held.slots.is_empty()
                    }
                    && self.live_in_policy(held, state.state(), policy)?
                {
                    super::key_budget::admit_rational_clone(constraint.bound(), policy)?;
                    if !receive(PlaceConstraint {
                        place,
                        op: evaluator_clock_op(constraint.op()),
                        bound: constraint.bound().clone(),
                    })? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// Whether `state` is urgent: an `urgent when` predicate holds of some
    /// object, or an `urgent O` operation is enabled.
    ///
    /// # Errors
    ///
    /// [`TimedStop`] when the state cannot be expanded, a predicate has no
    /// truth value, or a refused guard leaves urgency undecided.
    #[implements("FR-231-AC-2")]
    pub fn is_urgent(&self, state: &ModelSimState) -> Result<bool, TimedStop> {
        self.is_urgent_in(state, None, None)
    }

    /// Read urgency using the complete guarded steps already reconstructed
    /// for this source state. No second unadmitted expansion is performed.
    ///
    /// # Errors
    /// The original predicate-evaluation stop.
    #[implements("FR-204-AC-45")]
    pub fn is_urgent_with_steps(
        &self,
        state: &ModelSimState,
        steps: &[GuardedStep],
    ) -> Result<bool, TimedStop> {
        self.is_urgent_in(state, Some(steps), None)
    }

    /// Read urgency from already reconstructed complete steps, preserving
    /// the original caller's local work/storage prefix. `self` must share
    /// that caller's work scope; observation funding is a separate owner.
    ///
    /// # Errors
    /// Original admission/cancellation and the unchanged timed predicate stop.
    #[implements("FR-204-AC-45", "FR-231-AC-2")]
    pub fn is_urgent_with_steps_and_budget(
        &self,
        state: &ModelSimState,
        steps: &[GuardedStep],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Result<bool, TimedStop>, super::ModelKeyError> {
        self.is_urgent_with_budget_in(state, Some(steps), identity, budget, cancel)
    }

    /// Read urgency with original caller admission and the existing complete
    /// guarded expansion. The worker must share the caller's work scope.
    ///
    /// # Errors
    /// Original admission/cancellation and the unchanged timed predicate stop.
    #[implements("FR-204-AC-45", "FR-231-AC-2")]
    pub fn is_urgent_with_budget(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Result<bool, TimedStop>, super::ModelKeyError> {
        self.is_urgent_with_budget_in(state, None, identity, budget, cancel)
    }

    #[implements("FR-204-AC-45")]
    fn is_urgent_with_budget_in(
        &self,
        state: &ModelSimState,
        steps: Option<&[GuardedStep]>,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Result<bool, TimedStop>, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = self.is_urgent_in(state, steps, Some(&scope));
        if let Some(error) = scope.refused.borrow_mut().take() {
            return Err(error);
        }
        cancel.poll();
        if let Some(cause) = cancel.tripped() {
            return Err(super::ModelKeyError::Cancelled(cause));
        }
        Ok(result)
    }

    #[implements("FR-204-AC-45", "FR-231-AC-2")]
    fn is_urgent_in(
        &self,
        state: &ModelSimState,
        steps: Option<&[GuardedStep]>,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<bool, TimedStop> {
        visit(policy, 1)?;
        if self.free_delay {
            return Ok(false);
        }
        for urgency in self.model.into_iter().flat_map(|model| model.urgency()) {
            visit(policy, 1)?;
            if let CheckedUrgency::When {
                name,
                context,
                alternatives,
                ..
            } = urgency
            {
                let holding = self.holding(
                    state,
                    alternatives,
                    context,
                    &|| {
                        Ok(TimedSite::Urgency {
                            name: text_copy(name, policy)?,
                        })
                    },
                    policy,
                )?;
                if holding.at_state || !holding.objects.is_empty() {
                    return Ok(true);
                }
            }
        }
        if self.urgent_operations.is_empty() {
            return Ok(false);
        }
        // Undefined guards may be disabled by routes that refute them;
        // refused guards leave the successor relation unknown (ADR-018 V-6).
        let expansion;
        let steps = match steps {
            Some(steps) => steps,
            None => {
                expansion = match policy {
                    Some(policy) => {
                        self.within_max_clocks(state)?;
                        self.compute_guarded_expansion(state, None, Some(policy))?
                    }
                    None => self.guarded_expansion(state)?,
                };
                if let Some(finding) = expansion.refused {
                    return Err(self.refused_stop(finding));
                }
                &expansion.steps
            }
        };
        for step in steps {
            visit(policy, 1)?;
            if !step.parts.is_empty() {
                for urgent in &self.urgent_operations {
                    visit(policy, 1)?;
                    if urgent == &step.operation {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    /// Whether `state` is quiescent (FR-231 "Quiescent states"): no time
    /// invariant applies at it and it is not urgent.
    ///
    /// # Errors
    ///
    /// As [`Self::invariants`] and [`Self::is_urgent`].
    #[implements("FR-204-AC-45")]
    pub fn is_quiescent(&self, state: &ModelSimState) -> Result<bool, TimedStop> {
        self.is_quiescent_in(state, None)
    }

    /// Read quiescence through the existing invariant and urgency owners
    /// under one original caller scope, retaining the invariant short circuit.
    /// The worker must share that scope. Observation funding is separate.
    ///
    /// # Errors
    /// Original admission/cancellation or the unchanged timed predicate stop.
    #[implements("FR-204-AC-45")]
    pub fn is_quiescent_with_budget(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Result<bool, TimedStop>, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = self.is_quiescent_in(state, Some(&scope));
        if let Some(error) = scope.refused.borrow_mut().take() {
            return Err(error);
        }
        cancel.poll();
        if let Some(cause) = cancel.tripped() {
            return Err(super::ModelKeyError::Cancelled(cause));
        }
        Ok(result)
    }

    #[implements("FR-204-AC-45")]
    fn is_quiescent_in(
        &self,
        state: &ModelSimState,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<bool, TimedStop> {
        Ok(self.invariants_in(state, policy)?.is_empty()
            && !self.is_urgent_in(state, None, policy)?)
    }

    /// Every step enabled at `state` by its data precondition, in canonical
    /// transition order, with the clock part of its guard and its resets
    /// over places.
    ///
    /// # Errors
    ///
    /// [`TimedStop`] when the state cannot be expanded, a guard part's predicate
    /// has no truth value, or a guard evaluation was refused.
    #[implements("FR-852-AC-9", "FR-852-AC-13")]
    pub fn guarded_steps(&self, state: &ModelSimState) -> Result<Vec<GuardedStep>, TimedStop> {
        self.decided_guarded_steps(self.guarded_expansion(state)?)
    }

    fn decided_guarded_steps(
        &self,
        expansion: GuardedSteps,
    ) -> Result<Vec<GuardedStep>, TimedStop> {
        let GuardedSteps {
            steps,
            undefined,
            refused,
        } = expansion;
        match undefined {
            Some(finding) => Err(self.undefined_stop(finding)),
            None => match refused {
                Some(finding) => Err(self.refused_stop(finding)),
                None => Ok(steps),
            },
        }
    }

    /// Reconstruct the same complete guarded source steps with original
    /// caller admission for the expansion's raw identities and frontier.
    ///
    /// # Errors
    /// Identity admission remains separate from the existing timed stop.
    #[implements("FR-852-AC-9", "FR-852-AC-13", "FR-204-AC-45")]
    pub fn guarded_steps_with_budget(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Result<Vec<GuardedStep>, TimedStop>, super::ModelKeyError> {
        Ok(self
            .guarded_expansion_with_budget(state, identity, budget, cancel)?
            .and_then(|steps| self.decided_guarded_steps(steps)))
    }

    /// Complete guarded expansion with original caller admission, retaining
    /// both undefined and refused findings for source-completeness checks.
    ///
    /// # Errors
    /// Identity admission, cancellation and the original timed expansion stop.
    #[implements("FR-852-AC-9", "FR-852-AC-13", "FR-204-AC-45")]
    pub fn guarded_expansion_with_budget(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Result<GuardedSteps, TimedStop>, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let expansion = self
            .within_max_clocks(state)
            .and_then(|()| self.compute_guarded_expansion(state, None, Some(&scope)));
        if let Some(error) = scope.refused.borrow_mut().take() {
            return Err(error);
        }
        cancel.poll();
        if let Some(cause) = cancel.tripped() {
            return Err(super::ModelKeyError::Cancelled(cause));
        }
        Ok(expansion)
    }

    /// Derive the timed move for one invocation already admitted by a native
    /// plan cursor. This evaluates only that invocation's guard and reset
    /// rules; it does not expand the model relation a second time.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
    pub fn steps_for_candidate(
        &self,
        state: &TimedState,
        invocation: &ModelTransition,
        receiver: &ObjectReference,
        arguments: &[Value],
        post: &ModelSimState,
    ) -> Result<Vec<(GuardedStep, TimedState)>, TimedStop> {
        let guarded = self.guarded_steps_for_candidate(
            state.discrete(),
            invocation,
            receiver,
            arguments,
            post,
        )?;
        self.steps_over(guarded, state, None)
    }

    /// Apply an already derived candidate's guard and reset data at `state`.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
    pub fn steps_over_candidates(
        &self,
        candidates: Vec<GuardedStep>,
        state: &TimedState,
    ) -> Result<Vec<(GuardedStep, TimedState)>, TimedStop> {
        self.steps_over(candidates, state, None)
    }

    /// Qualify one original guarded step at an actual clock valuation without
    /// expanding the discrete model relation or copying a reached model state.
    /// The caller supplies a step derived from this same discrete source state;
    /// completeness of that original inventory remains the caller's obligation.
    /// `self` must share the caller's original evaluation work scope.
    ///
    /// # Errors
    /// Original local storage, work, integer and cancellation admission remains
    /// distinct from the existing timed invariant stop. Observation and scalar
    /// comparison funding retain their separate owners.
    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    pub fn guarded_step_enabled_with_budget(
        &self,
        state: &TimedState,
        step: &GuardedStep,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Result<bool, TimedStop>, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = self
            .clock_post(step, state, Some(&scope))
            .map(|clocks| clocks.is_some());
        if let Some(error) = scope.refused.borrow_mut().take() {
            return Err(error);
        }
        cancel.poll();
        if let Some(cause) = cancel.tripped() {
            return Err(super::ModelKeyError::Cancelled(cause));
        }
        Ok(result)
    }

    /// The stop an undefined finding of an expansion is. A contract
    /// conjunction with no value is an `Undecided` reading naming the
    /// clause, the cause and the guarded transition (the one definition
    /// every route reads); any other undefined finding is
    /// [`TimedStop::Undefined`].
    #[must_use]
    pub fn undefined_stop(&self, finding: super::ModelFinding) -> TimedStop {
        match finding.undefined_contract() {
            Some(contract) => TimedStop::Undecided(Box::new(UndecidedReading {
                site: TimedSite::Guard {
                    clause: contract.clause.clone(),
                },
                object: None,
                cause: Some(contract.cause),
                transition: contract.guard_of,
                location: self.system.state_clause_locus(&contract.clause),
            })),
            None => TimedStop::Undefined(Box::new(finding)),
        }
    }

    /// The undecided stop for a refused expansion finding (ADR-018 V-6).
    #[must_use]
    pub fn refused_stop(&self, finding: super::ModelFinding) -> TimedStop {
        let clause = match &finding {
            super::ModelFinding::ContractUndetermined { clause, .. } => clause.clone(),
            super::ModelFinding::ProtocolExpressionUndetermined { node, .. } => node.clone(),
            _ => "successor relation".to_owned(),
        };
        TimedStop::undecided(TimedSite::Guard { clause }, None, None)
    }

    /// Concrete data actions evaluated with this timed subject's authenticated
    /// post-place presence and clock-selector frame context. This entry does
    /// not apply physical clock guards; combine it with guarded_expansion to
    /// derive the feasible timed instances of each data action.
    ///
    /// # Errors
    /// Returns the same expansion and evaluation stops as ModelSystem actions.
    #[implements("FR-187-AC-1", "FR-187-AC-2", "FR-204-AC-43")]
    pub fn actions_with_cancel(
        &self,
        state: &ModelSimState,
        cancel: &filament_exact::Cancel,
    ) -> Result<
        Result<Vec<super::probabilistic::Action>, super::probabilistic::UndecidedSuccessor>,
        ExpansionStop,
    > {
        let post_presence = |candidate: &ModelState| Ok(self.place_presences(candidate));
        self.system.actions_with_timed_context(
            state,
            &post_presence,
            &self.clock_selectors,
            cancel,
            None,
        )
    }

    /// Timed concrete actions with cumulative admission for raw state keys.
    ///
    /// # Errors
    /// Identity admission and ordinary expansion stops remain distinct.
    #[implements("FR-187-AC-1", "FR-187-AC-2", "FR-204-AC-43", "FR-203-AC-29")]
    pub fn actions_with_budget(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<
        Result<Vec<super::probabilistic::Action>, super::probabilistic::UndecidedSuccessor>,
        super::ModelKeyExpansionError,
    > {
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let post_presence =
            |candidate: &ModelState| self.place_presences_in(candidate, Some(&scope));
        scope.finish(self.system.actions_with_timed_context(
            state,
            &post_presence,
            &self.clock_selectors,
            cancel,
            Some(&scope),
        ))
    }

    /// Actions with their original expansion findings under the same caller
    /// admission. Source-inclusion checks retain incomplete evaluations even
    /// when ordinary action conversion cannot decide a successor.
    ///
    /// # Errors
    /// Original raw identity/admission/cancellation and expansion refusals.
    #[implements("FR-187-AC-8", "FR-204-AC-45")]
    pub fn actions_with_budget_and_findings(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            Option<Vec<super::probabilistic::Action>>,
            Vec<super::ModelFinding>,
        ),
        super::ModelKeyExpansionError,
    > {
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let post_presence =
            |candidate: &ModelState| self.place_presences_in(candidate, Some(&scope));
        scope.finish(self.system.actions_with_timed_context_and_findings(
            state,
            &post_presence,
            &self.clock_selectors,
            cancel,
            Some(&scope),
        ))
    }

    /// The steps [`Self::guarded_steps`] returns, with the first contract
    /// conjunction or protocol expression the expansion of `state`
    /// evaluated undefined (ADR-018 UE-6). An undefined conjunct is read as
    /// a disabled step, so a route that expands `state` to reach a verdict
    /// refutes it as an undefined evaluation and never settles it from
    /// `steps` alone.
    ///
    /// # Errors
    ///
    /// As [`Self::guarded_steps`], except for an undefined finding.
    #[implements("FR-249-AC-8")]
    #[implements("FR-226-AC-9")]
    pub fn guarded_expansion(&self, state: &ModelSimState) -> Result<GuardedSteps, TimedStop> {
        self.within_max_clocks(state)?;
        let Some(memo) = self.task_guarded.as_ref().filter(|_| {
            !self.system.shares_evaluation_meter()
                && self.system.probability_work.is_none()
                && self.system.probability_admission().is_none()
        }) else {
            return self.compute_guarded_expansion(state, None, None);
        };
        self.poll_source_cancel()?;
        let Some((key, _)) = self.system.optional_source_key(state) else {
            return self.compute_guarded_expansion(state, None, None);
        };
        if let Some(found) = memo.find(key, state.anchor(), state) {
            let mut budget = self.system.budget();
            for _ in 0..found.candidates {
                self.poll_source_cancel()?;
                budget.charge()?;
            }
            return Ok(found.steps.clone());
        }
        let candidates = std::cell::Cell::new(0);
        let steps = self.compute_guarded_expansion(state, Some(&candidates), None)?;
        if steps.undefined.is_none() && steps.refused.is_none() {
            memo.retain(
                self.system,
                key,
                state.anchor(),
                state,
                &steps,
                candidates.get(),
            );
        }
        Ok(steps)
    }

    #[implements("FR-249-AC-8")]
    pub(super) fn with_task_source_memo(mut self) -> Self {
        self.task_guarded = Some(guarded_memo::GuardedMemo::default());
        self
    }

    #[implements("FR-281-AC-12")]
    fn poll_source_cancel(&self) -> Result<(), TimedStop> {
        let cancel = self
            .system
            .request_cancel
            .lock()
            .expect("request cancellation lock")
            .clone();
        if cancel.as_ref().is_some_and(filament_exact::Cancel::poll)
            || self
                .system
                .probability_cancel
                .as_ref()
                .is_some_and(filament_exact::Cancel::poll)
        {
            return Err(TimedStop::Expansion(super::walk::exhausted(
                crate::simulation::ExpansionLimit::EvaluationMeter(
                    filament_exact::LimitKind::WorkUnits,
                ),
            )));
        }
        Ok(())
    }

    /// Raw task-source expansion attempts performed by this subject.
    #[cfg(feature = "test-support")]
    pub fn task_source_expansion_count(&self) -> u64 {
        self.task_guarded.as_ref().map_or(0, |memo| {
            memo.computed.load(std::sync::atomic::Ordering::Relaxed)
        })
    }

    /// Stable task-source expansions currently retained by this subject.
    #[cfg(feature = "test-support")]
    pub fn task_source_memo_entries(&self) -> usize {
        self.task_guarded
            .as_ref()
            .map_or(0, guarded_memo::GuardedMemo::len)
    }

    /// The actual candidate count attached to a retained source expansion.
    #[cfg(feature = "test-support")]
    #[implements("FR-226-AC-9")]
    pub fn task_source_cached_candidates(&self, state: &ModelSimState) -> Option<u64> {
        let key = self.system.canonical_state_key_ref(state).ok()?;
        self.task_guarded
            .as_ref()?
            .find(key, state.anchor(), state)
            .map(|entry| entry.candidates)
    }

    /// Rebuild one admitted native invocation's guard and reset metadata.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
    pub fn guarded_steps_for_candidate(
        &self,
        state: &ModelSimState,
        invocation: &ModelTransition,
        receiver: &ObjectReference,
        arguments: &[Value],
        post: &ModelSimState,
    ) -> Result<Vec<GuardedStep>, TimedStop> {
        let application = self
            .system
            .applications
            .values()
            .flatten()
            .find(|application| application.text == invocation.operation())
            .ok_or_else(|| stop(BROKEN))?;
        let parameters = application.declaration.parameters();
        if parameters.len() != arguments.len() {
            return Err(TimedStop::Expansion(stop(BROKEN)));
        }
        let vector = super::frames::EnabledVector {
            transition: invocation.clone(),
            receiver: receiver.clone(),
            declaring: application.declaring.clone(),
            name: application.name.clone(),
            operation: application.text.clone(),
            args: parameters
                .iter()
                .zip(arguments)
                .map(|((name, _), value)| (name.clone(), value.clone()))
                .collect(),
            successors: 0..1,
        };
        self.within_max_clocks(post)?;
        let mut steps = Vec::new();
        for instance in self.instances(&vector, state) {
            if let Some(step) =
                self.guarded_step_for_candidate(&vector, &instance, state, invocation, post)?
            {
                steps.push(step);
            }
        }
        Ok(steps)
    }

    /// Derive one admitted transition's timed guard, reset, carry and task
    /// metadata. Both full expansions and candidate replay use this path.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
    fn guarded_step_for_candidate(
        &self,
        vector: &super::frames::EnabledVector,
        instance: &[(usize, usize)],
        state: &ModelSimState,
        transition: &ModelTransition,
        post: &ModelSimState,
    ) -> Result<Option<GuardedStep>, TimedStop> {
        if !self.bits_follow(vector, instance, state, post) {
            return Ok(None);
        }
        let transition = self
            .instance_transition(transition, instance)
            .ok_or_else(|| stop(BROKEN))?;
        let task_releases = self.task_releases_for(transition.operation())?;
        let mut parts = vec![Vec::new()];
        let mut guards = Vec::new();
        for guard in self.model.into_iter().flat_map(|model| model.guards()) {
            let operation = guard.operation();
            if *operation.declaring() != vector.declaring
                || operation.declaration().name() != vector.name
            {
                continue;
            }
            guards.push(guard.clause().to_owned());
            let mut clause_parts = Vec::new();
            for part in guard.parts() {
                if !self.presences_hold(state, &vector.receiver, part.presences().iter().copied())
                    || !self.element_presences_hold(
                        state,
                        &vector.receiver,
                        part.element_presences(),
                    )
                {
                    continue;
                }
                let data = match (
                    part.data(),
                    self.elements(state, &vector.receiver, part.elements()),
                ) {
                    (None, _) => true,
                    (Some(_), None) => false,
                    (Some(data), Some(elements)) => {
                        self.about_one(state, data, &vector.receiver, elements, || {
                            TimedSite::Guard {
                                clause: guard.clause().to_owned(),
                            }
                        })?
                    }
                };
                if data {
                    let Some(base) =
                        self.bound(state, &vector.receiver, part.clocks(), instance)?
                    else {
                        continue;
                    };
                    clause_parts.extend(self.instantiated(
                        state,
                        &vector.receiver,
                        part.families(),
                        base,
                        &|| TimedSite::Guard {
                            clause: guard.clause().to_owned(),
                        },
                    )?);
                }
            }
            parts = parts
                .iter()
                .flat_map(|left| {
                    clause_parts
                        .iter()
                        .map(move |right| left.iter().chain(right).cloned().collect::<Vec<_>>())
                })
                .collect();
        }

        let mut resets = Vec::new();
        let mut carries = self.written(&vector.receiver, post, &mut resets);
        let (whole, unwritten) = (resets.len(), {
            self.matched(&vector.receiver, state, post, &mut resets, &mut carries);
            resets.len()
        });
        for (clause, reset) in self
            .model()
            .resets()
            .iter()
            .filter(|resets| {
                *resets.operation().declaring() == vector.declaring
                    && resets.operation().declaration().name() == vector.name
            })
            .flat_map(|resets| resets.resets().iter().map(|reset| (resets.clause(), reset)))
        {
            let Some(selection) = reset.selection() else {
                let place = match reset.parameter() {
                    Some(parameter) => instance
                        .iter()
                        .find(|(position, _)| *position == parameter)
                        .map(|(_, place)| *place)
                        .filter(|place| {
                            self.places
                                .get(*place)
                                .is_some_and(|held| held.clock == reset.clock())
                        }),
                    None if !reset.slots().is_empty() => {
                        self.place_at(&vector.receiver, reset.clock(), reset.slots())
                    }
                    None => self.place(&vector.receiver, reset.clock()),
                };
                if let Some(place) = place {
                    resets.push((place, reset.value().clone()));
                }
                continue;
            };
            for slot in 0_u64.. {
                let Some(place) = self.place_at(&vector.receiver, reset.clock(), &[slot]) else {
                    break;
                };
                let binding = filament_checked::construct::clock_element_binding(
                    selection.name().to_owned(),
                    selection.path().to_vec(),
                    ClockSlotRef::Held(slot),
                );
                let Some(elements) =
                    self.elements(post, &vector.receiver, std::slice::from_ref(&binding))
                else {
                    continue;
                };
                if selection.presence_condition()
                    && !self
                        .places
                        .get(place)
                        .is_some_and(|held| self.live(held, post))
                {
                    continue;
                }
                let selected = match selection.predicate() {
                    None => true,
                    Some(predicate) => {
                        self.about_one(post, predicate, &vector.receiver, elements, || {
                            TimedSite::Reset {
                                clause: clause.to_owned(),
                            }
                        })?
                    }
                };
                if selected {
                    resets.push((place, reset.value().clone()));
                }
            }
        }
        let writes: Vec<usize> = resets[..whole]
            .iter()
            .chain(&resets[unwritten..])
            .map(|(place, _)| *place)
            .collect();
        if !self.slot_bits_follow(state, post, &writes) {
            return Ok(None);
        }
        for (place, clock) in self.places.iter().enumerate() {
            if !self.live(clock, state)
                && self.live(clock, post)
                && resets.iter().all(|(reset, _)| *reset != place)
                && carries.iter().all(|(carried, _)| *carried != place)
            {
                resets.push((place, zero()));
            }
        }
        Ok(Some(GuardedStep {
            transition,
            receiver: vector.receiver.clone(),
            operation: vector.operation.clone(),
            post: post.clone(),
            parts,
            resets,
            carries,
            guards,
            task_releases,
        }))
    }

    #[implements("FR-231-AC-1")]
    fn compute_guarded_expansion(
        &self,
        state: &ModelSimState,
        candidates: Option<&std::cell::Cell<u64>>,
        key_policy: Option<&dyn super::key_budget::KeyPolicy>,
    ) -> Result<GuardedSteps, TimedStop> {
        #[cfg(feature = "test-support")]
        if let Some(memo) = &self.task_guarded {
            memo.computed
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        if self.free_delay {
            return self.free_delay_steps(state, candidates, key_policy);
        }
        // A postcondition's `present(self.v)` reads the candidate's presence
        // bits (FSpec FR-322 `CW-05`).
        let post_presence = |candidate: &ModelState| self.place_presences_in(candidate, key_policy);
        let (expansion, enabled) = super::walk::expand_enabled_with_context(
            self.system,
            state,
            Some(&post_presence),
            Some(&self.clock_selectors),
            candidates,
            None,
            key_policy,
        )?;
        let undefined = first_undefined(&expansion.findings);
        let refused = first_refused(&expansion.findings);
        let mut steps = Vec::new();
        for vector in enabled {
            // Each binding of the operation's `Clock` parameters to places
            // (FR-230 "Operation parameters"): one instance per binding.
            let instances = self.instances(&vector, state);
            for position in vector.successors.clone() {
                let Some((transition, post)) = expansion.successors.get(position) else {
                    continue;
                };
                self.within_max_clocks(post)?;
                for instance in &instances {
                    if let Some(step) =
                        self.guarded_step_for_candidate(&vector, instance, state, transition, post)?
                    {
                        steps.push(step);
                    }
                }
            }
        }
        // FR-101 canonical transition order: by the identity's canonical
        // bytes.
        let mut keyed = steps
            .into_iter()
            .map(|step| {
                let key = self
                    .system
                    .transition_key(&step.transition)
                    .map_err(|_| stop(BROKEN))?;
                Ok((key, step))
            })
            .collect::<Result<Vec<_>, ExpansionStop>>()?;
        keyed.sort_by(|left, right| left.0.cmp(&right.0));
        let steps = keyed.into_iter().map(|(_, step)| step).collect();
        Ok(GuardedSteps {
            steps,
            undefined,
            refused,
        })
    }

    fn task_releases_for(&self, operation: &str) -> Result<Vec<TaskReleaseBinding>, TimedStop> {
        let mut releases = Vec::new();
        for release in &self.task_releases {
            let identity = declaration_text(
                &release.operation,
                filament_canonical::Limits::new(u64::MAX),
            )
            .map_err(|_| TimedStop::Expansion(stop(BROKEN)))?;
            if identity == operation {
                releases.push(release.clone());
            }
        }
        Ok(releases)
    }

    /// Data-enabled steps of an untimed subject: no concrete clock guards,
    /// resets, carries or placements.
    #[implements("FR-900-AC-5")]
    fn free_delay_steps(
        &self,
        state: &ModelSimState,
        candidates: Option<&std::cell::Cell<u64>>,
        key_policy: Option<&dyn super::key_budget::KeyPolicy>,
    ) -> Result<GuardedSteps, TimedStop> {
        let (expansion, enabled) = super::walk::expand_enabled_with_context(
            self.system,
            state,
            None,
            Some(&self.clock_selectors),
            candidates,
            None,
            key_policy,
        )?;
        let undefined = first_undefined(&expansion.findings);
        let refused = first_refused(&expansion.findings);
        let mut steps = Vec::new();
        for vector in enabled {
            for position in vector.successors.clone() {
                let Some((transition, post)) = expansion.successors.get(position) else {
                    continue;
                };
                for instance in self.instances(&vector, state) {
                    let Some(transition) = self.instance_transition(transition, &instance) else {
                        return Err(TimedStop::Expansion(stop(BROKEN)));
                    };
                    steps.push(GuardedStep {
                        transition,
                        receiver: vector.receiver.clone(),
                        operation: vector.operation.clone(),
                        post: post.clone(),
                        parts: vec![Vec::new()],
                        resets: Vec::new(),
                        carries: Vec::new(),
                        guards: Vec::new(),
                        task_releases: Vec::new(),
                    });
                }
            }
        }
        let mut keyed = steps
            .into_iter()
            .map(|step| {
                let key = self
                    .system
                    .transition_key(&step.transition)
                    .map_err(|_| stop(BROKEN))?;
                Ok((key, step))
            })
            .collect::<Result<Vec<_>, ExpansionStop>>()?;
        keyed.sort_by(|left, right| left.0.cmp(&right.0));
        Ok(GuardedSteps {
            steps: keyed.into_iter().map(|(_, step)| step).collect(),
            undefined,
            refused,
        })
    }

    /// Each binding of `vector`'s operation's `Clock` parameters to places
    /// live at `state`, by parameter position and place index (FR-230
    /// "Operation parameters"): a parameter ranges over the places of the
    /// clock fields of its range, every clock field when the model lists
    /// none. One empty binding for an operation with none. A parameter the
    /// postcondition resets also binds an absent `Option<Clock>` place
    /// outside collections, which the reset makes present (FSpec
    /// FR-415-AC-21).
    fn instances(
        &self,
        vector: &super::frames::EnabledVector,
        state: &ModelSimState,
    ) -> Vec<Vec<(usize, usize)>> {
        let Some(declaration) = self
            .system
            .operations
            .declared_by(vector.declaring.clone())
            .iter()
            .find(|declared| declared.name() == vector.name)
        else {
            return vec![Vec::new()];
        };
        let mut instances: Vec<Vec<(usize, usize)>> = vec![Vec::new()];
        for (position, _) in declaration.clock_parameters() {
            let reset = self
                .model
                .into_iter()
                .flat_map(|model| model.resets())
                .any(|resets| {
                    *resets.operation().declaring() == vector.declaring
                        && resets.operation().declaration().name() == vector.name
                        && resets
                            .resets()
                            .iter()
                            .any(|reset| reset.parameter() == Some(*position))
                });
            let range = self
                .model
                .into_iter()
                .flat_map(|model| model.clock_parameters())
                .find(|listed| {
                    listed.position() == *position
                        && *listed.operation().declaring() == vector.declaring
                        && listed.operation().declaration().name() == vector.name
                });
            let places: Vec<usize> = self
                .places
                .iter()
                .enumerate()
                .filter(|(_, place)| {
                    range.is_none_or(|range| {
                        range.range().contains(&place.clock)
                            && (!range.receiver_only().contains(&place.clock)
                                || place.holds(&vector.receiver))
                    }) && (self.live(place, state)
                        || (reset
                            && place.stored(state).is_some_and(|stored| {
                                self.owner_type_matches(&place.object, stored)
                            })
                            && place.slots.is_empty()
                            && self
                                .model
                                .and_then(|model| model.clock(place.clock))
                                .is_some_and(|field| field.presence_bit())))
                })
                .map(|(index, _)| index)
                .collect();
            instances = instances
                .into_iter()
                .flat_map(|bound| {
                    places.iter().map(move |place| {
                        let mut next = bound.clone();
                        next.push((*position, *place));
                        next
                    })
                })
                .collect();
        }
        instances
    }

    /// `transition` with each `Clock` parameter's argument the place
    /// `instance` binds it to: an opaque `clock_place` document naming the
    /// object, the clock field and the slots, which no data value encodes
    /// as. The place arguments follow the data arguments, in declared
    /// order, so a data argument keeps its index among the data parameters
    /// that every reader (hyper step reads, footprints) indexes by.
    fn instance_transition(
        &self,
        transition: &filament_semantic_value::model_transition::ModelTransition,
        instance: &[(usize, usize)],
    ) -> Option<filament_semantic_value::model_transition::ModelTransition> {
        if instance.is_empty() {
            return Some(transition.clone());
        }
        let mut arguments: Vec<String> = transition.arguments().to_vec();
        let mut bound: Vec<&(usize, usize)> = instance.iter().collect();
        bound.sort();
        for (_, place) in bound {
            let text = self
                .place_enc(*place)?
                .canonical_text(filament_canonical::Limits::new(u64::MAX))
                .ok()?;
            arguments.push(text);
        }
        filament_semantic_value::model_transition::ModelTransition::new(
            transition.operation().to_owned(),
            transition.receiver().map(str::to_owned),
            arguments,
            filament_canonical::Limits::new(u64::MAX),
        )
        .ok()
    }

    /// The place at index `place` as an opaque `clock_place` document.
    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    fn place_enc(&self, place: usize) -> Option<super::encode::Enc> {
        let place = self.places.get(place)?;
        let field = self.model?.clock(place.clock)?;
        Some(super::encode::clock_place_enc(
            &place.object,
            field.field(),
            field.path(),
            &place.slots,
        ))
    }

    /// The source clock place's canonical identity, using the same object,
    /// field and resolved slot path as a bound `Clock` argument. The name
    /// comes from the original source context and never from an engine index.
    pub fn clock_place_identity(&self, place: usize) -> Option<String> {
        self.place_enc(place)?
            .canonical_text(filament_canonical::Limits::new(
                super::identity_limits().input_bytes,
            ))
            .ok()
    }

    /// Original clock-place identity bytes under the actual caller's key
    /// admission. The field and resolved path are the same projection used by
    /// bound Clock arguments and the legacy identity accessor.
    ///
    /// # Errors
    /// Unknown original places and the caller's cancellation, storage, work,
    /// integer-representation, byte-limit or allocator refusal remain typed.
    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    pub fn clock_place_identity_bytes_with_budget(
        &self,
        place: usize,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<u8>, super::ModelKeyError> {
        cancel.poll();
        if let Some(cause) = cancel.tripped() {
            return Err(super::ModelKeyError::Cancelled(cause));
        }
        let place = self
            .places
            .get(place)
            .ok_or(super::ModelKeyError::Unsupported("original clock place"))?;
        let field = self
            .model
            .and_then(|model| model.clock(place.clock))
            .ok_or(super::ModelKeyError::Unsupported(
                "original clock place field",
            ))?;
        super::encode::bounded::clock_place_bytes(
            &place.object,
            field.field(),
            field.path(),
            &place.slots,
            identity,
            budget,
            cancel,
        )
    }

    /// The ordinary region clock identity from its original declaring field
    /// and receiver, through the caller's existing canonical admission.
    ///
    /// # Errors
    /// Missing original places and the caller's identity, storage, work and
    /// cancellation refusals remain typed.
    #[implements("FR-196-AC-6", "FR-204-AC-45")]
    pub fn ordinary_clock_place_identity_bytes_with_budget(
        &self,
        index: usize,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<u8>, super::ModelKeyError> {
        super::encode::bounded::ordinary_clock_place_bytes(self, index, identity, budget, cancel)
    }

    /// Write the source clock identity through the caller's admitted canonical
    /// writer, borrowing its original object, declaration and resolved path.
    ///
    /// # Errors
    /// The writer's resource/encoding refusal, or an absent source clock place.
    pub fn encode_clock_place<S: filament_canonical::Sink + ?Sized>(
        &self,
        place: usize,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let place = self
            .places
            .get(place)
            .ok_or_else(|| filament_canonical::Error::Serialize("source clock place".into()))?;
        let field = self
            .model
            .and_then(|model| model.clock(place.clock))
            .ok_or_else(|| {
                filament_canonical::Error::Serialize("source clock declaration".into())
            })?;
        // Members in canonical order: the writer admits no other order.
        writer.begin_object()?;
        writer.name("field")?;
        super::encode::encode_declaration(field.field(), writer)?;
        writer.name("object")?;
        super::encode::encode_reference(&place.object, writer)?;
        writer.name("path")?;
        writer.begin_array()?;
        let mut slots = place.slots.iter();
        for step in field.path() {
            writer.begin_object()?;
            match step {
                ClockPlaceStep::Field(name) => {
                    writer.name("name")?;
                    writer.string(name.as_str())?;
                    writer.name("type")?;
                    writer.string("field")?;
                }
                ClockPlaceStep::Union(case) => {
                    writer.name("case")?;
                    writer.string(case.as_str())?;
                    writer.name("type")?;
                    writer.string("union")?;
                }
                ClockPlaceStep::Slot(_) => {
                    writer.name("index")?;
                    if let Some(slot) = slots.next() {
                        // A usize has at most 20 decimal digits on supported
                        // targets; formatting into stack storage cannot allocate.
                        let mut digits = [0_u8; 20];
                        let mut position = digits.len();
                        let mut value = *slot;
                        loop {
                            position -= 1;
                            digits[position] =
                                b'0' + u8::try_from(value % 10).expect("a decimal digit fits u8");
                            value /= 10;
                            if value == 0 {
                                break;
                            }
                        }
                        writer.string(
                            std::str::from_utf8(&digits[position..])
                                .expect("decimal digits are ASCII"),
                        )?;
                    } else {
                        writer.string("")?;
                    }
                    writer.name("type")?;
                    writer.string("slot")?;
                }
            }
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.name("type")?;
        writer.string("clock_place")?;
        writer.end_object()
    }

    /// [`Self::placed`] for an instance: a constraint reading a `Clock`
    /// parameter constrains the place `instance` binds it to; `None` when
    /// that place is not of the constraint's clock, so the part is not this
    /// instance's.
    fn bound(
        &self,
        state: &ModelSimState,
        receiver: &ObjectReference,
        constraints: &[CheckedClockConstraint],
        instance: &[(usize, usize)],
    ) -> Result<Option<Vec<PlaceConstraint>>, ExpansionStop> {
        let (parameters, own): (Vec<&CheckedClockConstraint>, Vec<&CheckedClockConstraint>) =
            constraints
                .iter()
                .partition(|constraint| constraint.parameter().is_some());
        let own: Vec<CheckedClockConstraint> = own.into_iter().cloned().collect();
        let mut placed = self.placed(state, receiver, &own)?;
        for constraint in parameters {
            let place = instance
                .iter()
                .find(|(position, _)| Some(*position) == constraint.parameter())
                .map(|(_, place)| *place)
                .filter(|place| {
                    self.places.get(*place).is_some_and(|held| {
                        held.clock == constraint.clock() && self.live(held, state)
                    })
                });
            // A guard reading the parameter where the instance binds it to an
            // absent place has no part.
            let Some(place) = place else {
                return Ok(None);
            };
            placed.push(PlaceConstraint {
                place,
                op: evaluator_clock_op(constraint.op()),
                bound: constraint.bound().clone(),
            });
        }
        Ok(Some(placed))
    }

    /// The carries of the collections the step to `post` wrote whole on
    /// `receiver` (FR-230 "Collection-valued writes", FSpec FR-181-AC-25):
    /// each clock of a slot carried from slot `j` of `g` takes the value of
    /// the clock at the same path below slot `j` of `g`, and each clock of a
    /// fresh slot its literal's constant, pushed onto `resets`.
    fn written(
        &self,
        receiver: &ObjectReference,
        post: &ModelSimState,
        resets: &mut Vec<(usize, Rational)>,
    ) -> Vec<(usize, usize)> {
        let mut carries = Vec::new();
        let Some(effect) = post.reached_by() else {
            return carries;
        };
        for written in &effect.written {
            for (slot, provenance) in written.provenance.iter().enumerate() {
                match provenance {
                    Provenance::Fresh(clocks) => {
                        for (clock, value) in clocks {
                            if let Some(place) = u64::try_from(slot)
                                .ok()
                                .and_then(|slot| self.place_at(receiver, *clock, &[slot]))
                            {
                                resets.push((place, value.clone()));
                            }
                        }
                    }
                    Provenance::Carried { field, slot: from } => {
                        for (to, place) in self.places.iter().enumerate() {
                            if !place.holds(receiver) || place.slots.first() != Some(&slot) {
                                continue;
                            }
                            let Some(source) =
                                self.carried_clock(place.clock, &written.field, field)
                            else {
                                continue;
                            };
                            let mut slots: Vec<u64> = Vec::with_capacity(place.slots.len());
                            for held in std::iter::once(from).chain(&place.slots[1..]) {
                                match u64::try_from(*held) {
                                    Ok(held) => slots.push(held),
                                    Err(_) => break,
                                }
                            }
                            if let Some(source) = self.place_at(receiver, source, &slots) {
                                carries.push((to, source));
                            }
                        }
                    }
                }
            }
        }
        carries
    }

    /// The clocks of every collection the step to `post` changes and does
    /// not write whole, on every object (FR-120 "collection domains",
    /// FR-120-AC-26): each clock place live at `post` keeps the clock of
    /// the element it is in, read collection by collection along its path.
    /// A sequence slot keeps its position; a set or bag element is matched
    /// to a pre-state element with equal data, one to one in ascending slot
    /// order. A place whose element moved is a carry from the place its
    /// element held; one in an element with no match is fresh, at 0. The
    /// receiver's collections a postcondition writes whole are
    /// [`Self::written`]'s.
    fn matched(
        &self,
        receiver: &ObjectReference,
        state: &ModelSimState,
        post: &ModelSimState,
        resets: &mut Vec<(usize, Rational)>,
        carries: &mut Vec<(usize, usize)>,
    ) {
        let written: Vec<&str> = post
            .reached_by()
            .map(|effect| {
                effect
                    .written
                    .iter()
                    .map(|written| written.field.as_str())
                    .collect()
            })
            .unwrap_or_default();
        let index: std::collections::BTreeMap<(&ObjectReference, ClockId, &[usize]), usize> = self
            .places
            .iter()
            .enumerate()
            .map(|(at, place)| ((&place.object, place.clock, place.slots.as_slice()), at))
            .collect();
        for (to, place) in self.places.iter().enumerate() {
            if place.slots.is_empty() || !self.live(place, post) {
                continue;
            }
            let Some(field) = self.model.and_then(|model| model.clock(place.clock)) else {
                continue;
            };
            if place.holds(receiver)
                && matches!(field.path().first(), Some(ClockPlaceStep::Field(head)) if written.contains(&head.as_str()))
            {
                continue;
            }
            let source = match self.source_slots(place, state, post) {
                Some(Some(slots)) if slots == place.slots => continue,
                Some(Some(slots)) => index
                    .get(&(&place.object, place.clock, slots.as_slice()))
                    .copied(),
                Some(None) => None,
                None => continue,
            };
            match source {
                Some(from) => carries.push((to, from)),
                // A clock that was live and is fresh now; one that was not
                // live is zeroed with every newly live clock.
                None if self.live(place, state) => resets.push((to, zero())),
                None => {}
            }
        }
    }

    /// The slots of the pre-state element whose clock `place` keeps at
    /// `post`, read collection by collection along the clock's path:
    /// `Some(None)` when its element is fresh, `None` when the path cannot
    /// be read.
    fn source_slots(
        &self,
        place: &ClockPlace,
        state: &ModelSimState,
        post: &ModelSimState,
    ) -> Option<Option<Vec<usize>>> {
        let field = self.model?.clock(place.clock)?;
        let path = field.path();
        let through = path
            .iter()
            .rposition(|step| matches!(step, ClockPlaceStep::Slot(_)))
            .map_or(0, |last| last + 1);
        let Some(ClockPlaceStep::Field(first)) = path.first() else {
            return None;
        };
        let after = place.stored(post)?;
        let Some(before) = place.stored(state) else {
            return Some(None);
        };
        fn read<'v>(
            system: &ModelSystem<'_>,
            stored: &'v fsl_semantics::model::state::StateObject,
            first: &str,
        ) -> Option<&'v filament_exact::Value> {
            system
                .fields_of(&stored.type_identity)?
                .iter()
                .find(|declared| declared.name == first)
                .and_then(|declared| stored.fields.get(&declared.key))
        }
        let typing = self.system.typing();
        let equal = super::encode::values_equal;
        let mut post_value = read(self.system, after, first)?;
        let mut pre_value = read(self.system, before, first);
        let mut slots = place.slots.iter();
        let mut source = Vec::with_capacity(place.slots.len());
        for step in path.get(1..through)? {
            match step {
                ClockPlaceStep::Field(name) => {
                    post_value = typing.component(post_value, name)?;
                    pre_value = pre_value.and_then(|value| typing.component(value, name));
                }
                ClockPlaceStep::Union(case) => {
                    if !is_case(post_value, case) {
                        return None;
                    }
                    pre_value = pre_value.filter(|value| is_case(value, case));
                }
                ClockPlaceStep::Slot(shape) => {
                    let slot = *slots.next()?;
                    let Some(pre) = pre_value else {
                        return Some(None);
                    };
                    match (pre, post_value) {
                        (
                            filament_exact::Value::Collection(before),
                            filament_exact::Value::Collection(after),
                        ) => {
                            let element = after.elements().get(slot)?;
                            let from = if shape.ordered() && !shape.unique() {
                                (slot < before.elements().len()).then_some(slot)
                            } else {
                                // One to one, in ascending slot order.
                                let mut used = vec![false; before.elements().len()];
                                let mut found = None;
                                for (at, held) in after.elements().iter().enumerate() {
                                    let matched = before.elements().iter().enumerate().position(
                                        |(index, candidate)| !used[index] && equal(candidate, held),
                                    );
                                    if let Some(index) = matched {
                                        used[index] = true;
                                    }
                                    if at == slot {
                                        found = matched;
                                        break;
                                    }
                                }
                                found
                            };
                            let Some(from) = from else {
                                return Some(None);
                            };
                            source.push(from);
                            post_value = element;
                            pre_value = before.elements().get(from);
                        }
                        // A collection of bare clocks: by position.
                        (
                            filament_exact::Value::Integer(before),
                            filament_exact::Value::Integer(_),
                        ) => {
                            if Integer::from(slot as u64) >= *before {
                                return Some(None);
                            }
                            source.push(slot);
                        }
                        _ => return None,
                    }
                }
            }
        }
        Some(Some(source))
    }

    /// The clock of the collection `from` at the path below its slot that
    /// `clock`, a clock of the collection `to`, has below its own.
    fn carried_clock(&self, clock: ClockId, to: &str, from: &str) -> Option<ClockId> {
        let model = self.model?;
        let path = model.clock(clock)?.path();
        let [ClockPlaceStep::Field(head), ClockPlaceStep::Slot(_), below @ ..] = path else {
            return None;
        };
        if head != to {
            return None;
        }
        if to == from {
            return Some(clock);
        }
        model.clock_fields().find_map(|(candidate, field)| {
            let [ClockPlaceStep::Field(head), ClockPlaceStep::Slot(_), rest @ ..] = field.path()
            else {
                return None;
            };
            let same = head == from
                && rest.len() == below.len()
                && rest
                    .iter()
                    .zip(below)
                    .all(|(left, right)| match (left, right) {
                        (ClockPlaceStep::Field(left), ClockPlaceStep::Field(right)) => {
                            left == right
                        }
                        (ClockPlaceStep::Slot(_), ClockPlaceStep::Slot(_)) => true,
                        _ => false,
                    });
            same.then_some(candidate)
        })
    }

    /// `constraints` of an operation's guard part over places, each of
    /// `receiver`'s own clock or of the object `receiver` reaches at `state`
    /// through the constraint's reference fields (FR-230-AC-10).
    ///
    /// # Errors
    ///
    /// A broken-invariant [`ExpansionStop`] when a reference field does not
    /// resolve to a present object of the universe, which FR-120's closure
    /// of a required single reference rules out.
    fn placed(
        &self,
        state: &ModelSimState,
        receiver: &ObjectReference,
        constraints: &[CheckedClockConstraint],
    ) -> Result<Vec<PlaceConstraint>, ExpansionStop> {
        constraints
            .iter()
            .map(|constraint| {
                let place = self
                    .holder(state, receiver, constraint.via())
                    .and_then(|holder| {
                        self.place_at(&holder, constraint.clock(), &held_slots(constraint)?)
                    })
                    .filter(|place| {
                        constraint.via().is_empty()
                            || self
                                .places
                                .get(*place)
                                .is_some_and(|held| held.present(state))
                    })
                    .ok_or_else(|| stop(BROKEN))?;
                Ok(PlaceConstraint {
                    place,
                    op: evaluator_clock_op(constraint.op()),
                    bound: constraint.bound().clone(),
                })
            })
            .collect()
    }

    /// The guard part `base` conjoined with each quantifier family of the
    /// part, read at `state` (FR-230 "Quantified reads"): a family whose
    /// collection holds `n` elements is read at each slot below `n`, every
    /// slot enabling one of its template parts when it is `each`, some slot
    /// otherwise. Each alternative is one conjunction of place constraints.
    ///
    /// # Errors
    ///
    /// As [`Self::placed`] and the data predicates of the template parts;
    /// `resource_exhausted`/`insufficient-next-charge` naming
    /// `max_candidates` when the alternatives, a product over the held
    /// slots, would exceed the expansion's `max_candidates`.
    fn instantiated(
        &self,
        state: &ModelSimState,
        receiver: &ObjectReference,
        families: &[CheckedClockFamily],
        base: Vec<PlaceConstraint>,
        site: &dyn Fn() -> TimedSite,
    ) -> Result<Vec<Vec<PlaceConstraint>>, TimedStop> {
        let mut alternatives = vec![base];
        let mut budget = super::walk::CandidateCount::new(self.system.limits.max_candidates);
        for family in families {
            let held = self.held(state, receiver, family.path());
            let mut per_slot = Vec::with_capacity(held);
            for slot in 0..held {
                let slot = u64::try_from(slot).map_err(|_| stop(BROKEN))?;
                let mut enabled = Vec::new();
                for part in family.parts() {
                    let elements: Vec<ClockElementBinding> = part
                        .elements()
                        .iter()
                        .map(|binding| at_slot(binding, slot))
                        .collect();
                    if !self.presences_hold(state, receiver, part.presences().iter().copied()) {
                        continue;
                    }
                    let data = match (part.data(), self.elements(state, receiver, &elements)) {
                        (None, _) => true,
                        (Some(_), None) => false,
                        (Some(data), Some(values)) => {
                            self.about_one(state, data, receiver, values, site)?
                        }
                    };
                    if data {
                        enabled.push(self.placed_at(state, receiver, part.clocks(), slot)?);
                    }
                }
                per_slot.push(enabled);
            }
            let options: Vec<Vec<Vec<PlaceConstraint>>> = if family.each() {
                per_slot
            } else {
                vec![per_slot.into_iter().flatten().collect()]
            };
            for option in options {
                budget
                    .charge_many(alternatives.len().saturating_mul(option.len()))
                    .map_err(TimedStop::Expansion)?;
                alternatives = alternatives
                    .iter()
                    .flat_map(|left| {
                        option
                            .iter()
                            .map(move |right| left.iter().chain(right).cloned().collect())
                    })
                    .collect();
            }
        }
        Ok(alternatives)
    }

    /// How many elements the collection of `object` at `path` holds at
    /// `state`.
    fn held(&self, state: &ModelSimState, object: &ObjectReference, path: &[String]) -> usize {
        self.collection(state, object, path)
            .map_or(0, |collection| collection.elements().len())
    }

    /// [`Self::placed`] with each family slot of a constraint read at `slot`.
    fn placed_at(
        &self,
        state: &ModelSimState,
        receiver: &ObjectReference,
        constraints: &[CheckedClockConstraint],
        slot: u64,
    ) -> Result<Vec<PlaceConstraint>, ExpansionStop> {
        constraints
            .iter()
            .map(|constraint| {
                let slots: Vec<u64> = constraint
                    .slots()
                    .iter()
                    .map(|held| match held {
                        ClockSlotRef::Family => slot,
                        ClockSlotRef::Held(held) => *held,
                    })
                    .collect();
                let place = self
                    .holder(state, receiver, constraint.via())
                    .and_then(|holder| self.place_at(&holder, constraint.clock(), &slots))
                    .ok_or_else(|| stop(BROKEN))?;
                Ok(PlaceConstraint {
                    place,
                    op: evaluator_clock_op(constraint.op()),
                    bound: constraint.bound().clone(),
                })
            })
            .collect()
    }

    /// The element each of `elements` names of `object` at `state`: the
    /// value its collection holds at its slot; `None` when the collection
    /// does not hold one of the slots.
    fn elements(
        &self,
        state: &ModelSimState,
        object: &ObjectReference,
        elements: &[ClockElementBinding],
    ) -> Option<Vec<filament_exact::Value>> {
        elements
            .iter()
            .map(|element| {
                self.collection(state, object, element.path())?
                    .elements()
                    .get(match element.slot() {
                        ClockSlotRef::Held(slot) => usize::try_from(slot).ok()?,
                        ClockSlotRef::Family => return None,
                    })
                    .cloned()
            })
            .collect()
    }

    /// The collection `object` holds at `state` at the field path `path`:
    /// its field, or a collection below a record field of it.
    fn collection<'t>(
        &self,
        state: &'t ModelSimState,
        object: &ObjectReference,
        path: &[String],
    ) -> Option<&'t filament_exact::CollectionValue> {
        let (first, below) = path.split_first()?;
        let stored = self.stored(state, object)?;
        let fields = self.system.fields.get(&stored.type_identity)?;
        let field = fields.iter().find(|field| field.name == *first)?;
        let typing = self.system.typing();
        let mut value = stored.fields.get(&field.key)?;
        for name in below {
            value = typing.component(value, name)?;
        }
        match value {
            filament_exact::Value::Collection(collection) => Some(collection),
            _ => None,
        }
    }

    fn owner_type_matches(
        &self,
        object: &ObjectReference,
        stored: &fsl_semantics::model::state::StateObject,
    ) -> bool {
        self.system
            .model
            .type_identity(&stored.type_identity)
            .is_some_and(|actual| {
                self.system
                    .types
                    .conforms(actual, object.object_type().clone())
            })
    }

    /// The stored object `object` names at `state`: held under its key in
    /// the population whose objects its universe names.
    fn stored<'t>(
        &self,
        state: &'t ModelSimState,
        object: &ObjectReference,
    ) -> Option<&'t fsl_semantics::model::state::StateObject> {
        let model = &self.system.model;
        state.state().populations.values().find_map(|objects| {
            let stored = objects.get(object.object().as_str())?;
            let reference = model
                .object_reference(&stored.type_identity, object.object().as_str())
                .ok()?;
            (reference.universe() == object.universe()).then_some(stored.as_ref())
        })
    }

    /// The object `object` reaches at `state` through the reference fields
    /// `via`, each a required single reference: `object` itself for none.
    fn holder(
        &self,
        state: &ModelSimState,
        object: &ObjectReference,
        via: &[ClockPlaceStep],
    ) -> Option<ObjectReference> {
        let model = &self.system.model;
        let mut at = object.clone();
        for step in via {
            let ClockPlaceStep::Field(name) = step else {
                return None;
            };
            let stored = self.stored(state, &at)?;
            let fields = model.fields(&stored.type_identity).ok()??;
            let field = fields.iter().find(|field| field.name == *name)?;
            match stored.fields.get(&field.key)? {
                filament_exact::Value::Reference(next) => at = next.clone(),
                _ => return None,
            }
        }
        Some(at)
    }

    /// `predicate` at `state` with `self` bound to `object` and the slots
    /// after it to `elements`.
    fn about_one(
        &self,
        state: &ModelSimState,
        predicate: &CheckedTimedPredicate,
        object: &ObjectReference,
        elements: Vec<filament_exact::Value>,
        site: impl Fn() -> TimedSite,
    ) -> Result<bool, TimedStop> {
        let [reading] = &self.system.state_predicates_with(
            state,
            &[(predicate, Some(object), elements)],
            self.place_presences(state.state()),
        )?[..] else {
            return Err(TimedStop::undecided(site(), Some(object.clone()), None));
        };
        match reading {
            PredicateReading::True => Ok(true),
            PredicateReading::False => Ok(false),
            PredicateReading::Undefined { cause, location } => Err(TimedStop::undecided_at(
                site(),
                Some(object.clone()),
                cause.clone(),
                location.clone(),
            )),
            PredicateReading::Refused(_) => {
                Err(TimedStop::undecided(site(), Some(object.clone()), None))
            }
        }
    }

    /// The state a delay by `delay` reaches from `state`, or `None` when the
    /// delay is not admissible there (FR-231 "Delay"). Under a tick source
    /// only a delay of 0 is admissible.
    ///
    /// # Errors
    ///
    /// As [`Self::invariants`] and [`Self::is_urgent`].
    pub fn delay(
        &self,
        state: &TimedState,
        delay: &Rational,
    ) -> Result<Option<TimedState>, TimedStop> {
        if delay.numerator().is_negative() {
            return Ok(None);
        }
        if delay.is_zero() {
            return Ok(Some(state.clone()));
        }
        if self.tick.is_some() || self.is_urgent(&state.discrete)? {
            return Ok(None);
        }
        let clocks = state.clocks.delayed(delay);
        let admitted = self
            .invariants(&state.discrete)?
            .iter()
            .all(|bound| bound.holds(&clocks));
        Ok(admitted.then(|| TimedState {
            discrete: state.discrete.clone(),
            clocks,
        }))
    }

    /// Every discrete step from `state` (FR-231 "Discrete step"), in
    /// canonical transition order: its transition identity and the timed
    /// state it reaches.
    ///
    /// # Errors
    ///
    /// As [`Self::guarded_steps`] and [`Self::invariants`].
    pub fn steps(&self, state: &TimedState) -> Result<Vec<(GuardedStep, TimedState)>, TimedStop> {
        let guarded = self.guarded_steps(&state.discrete)?;
        self.steps_over(guarded, state, None)
    }

    /// Concrete moves with original caller admission and the expansion's
    /// original refused finding. Source consumers inspect that finding before
    /// accepting the moves as complete, preserving actual incomplete work.
    ///
    /// # Errors
    /// Raw identity/storage/cancellation refusal remains separate from the
    /// existing timed expansion or invariant stop.
    #[implements("FR-852-AC-9", "FR-852-AC-13", "FR-204-AC-45")]
    pub fn steps_with_budget_and_findings(
        &self,
        state: &TimedState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            Result<Option<Vec<(GuardedStep, TimedState)>>, TimedStop>,
            Option<super::ModelFinding>,
        ),
        super::ModelKeyError,
    > {
        let mut expansion =
            match self.guarded_expansion_with_budget(&state.discrete, identity, budget, cancel)? {
                Ok(expansion) => expansion,
                Err(stop) => return Ok((Err(stop), None)),
            };
        let refused = expansion.refused.take();
        if refused.is_some() {
            return Ok((Ok(None), refused));
        }
        let guarded = match self.decided_guarded_steps(expansion) {
            Ok(steps) => steps,
            Err(stop) => return Ok((Err(stop), refused)),
        };
        let scope = super::key_budget::KeyScope {
            identity,
            budget: std::cell::RefCell::new(budget),
            cancel,
            refused: std::cell::RefCell::new(None),
        };
        let result = self.steps_over(guarded, state, Some(&scope));
        if let Some(error) = scope.refused.borrow_mut().take() {
            return Err(error);
        }
        cancel.poll();
        if let Some(cause) = cancel.tripped() {
            return Err(super::ModelKeyError::Cancelled(cause));
        }
        Ok((result.map(Some), refused))
    }

    /// [`Self::steps`] reading an undefined guard as a disabled step: for a
    /// route that refutes the undefined guard where it enters `state`
    /// (ADR-018 UE-6) and reads the steps after only for divergence. A
    /// refused guard remains undecided (ADR-018 V-6).
    ///
    /// # Errors
    ///
    /// As [`Self::steps`], except for an undefined finding, which is read as
    /// disabled. A refused finding remains undecided.
    pub fn steps_reading_undefined_as_disabled(
        &self,
        state: &TimedState,
    ) -> Result<Vec<(GuardedStep, TimedState)>, TimedStop> {
        let expanded = self.guarded_expansion(&state.discrete)?;
        if let Some(finding) = expanded.refused {
            return Err(self.refused_stop(finding));
        }
        self.steps_over(expanded.steps, state, None)
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn steps_over(
        &self,
        guarded: Vec<GuardedStep>,
        state: &TimedState,
        policy: Option<&dyn super::key_budget::KeyPolicy>,
    ) -> Result<Vec<(GuardedStep, TimedState)>, TimedStop> {
        let mut found = Vec::new();
        for step in guarded {
            let Some(clocks) = self.clock_post(&step, state, policy)? else {
                continue;
            };
            super::key_budget::admit_state_clone(&step.post, policy)?;
            let reached = TimedState {
                discrete: step.post.clone(),
                clocks,
            };
            super::key_budget::reserve(policy, &mut found, 1)?;
            found.push((step, reached));
        }
        Ok(found)
    }

    /// The one physical guard/reset/post-invariant relation used by both full
    /// step construction and borrowed original-law qualification.
    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn clock_post(
        &self,
        step: &GuardedStep,
        state: &TimedState,
        policy: Option<&dyn super::key_budget::KeyPolicy>,
    ) -> Result<Option<ClockValuation>, TimedStop> {
        visit(policy, 1)?;
        if !step
            .parts
            .iter()
            .any(|part| part.iter().all(|c| c.holds(&state.clocks)))
        {
            return Ok(None);
        }
        if let Some(policy) = policy {
            // reset clones the complete valuation, then applies carries and
            // resets. Reuse the existing exact shallow scalar-copy owner.
            let bytes = state
                .clocks
                .values()
                .len()
                .checked_mul(size_of::<Rational>())
                .ok_or_else(|| policy.fail(super::ModelKeyError::SizeOverflow))?;
            policy.admit(bytes)?;
            for value in state
                .clocks
                .values()
                .iter()
                .chain(
                    step.carries()
                        .iter()
                        .filter_map(|(_, from)| state.clocks.values().get(*from)),
                )
                .chain(step.resets().iter().map(|(_, value)| value))
            {
                super::key_budget::admit_rational_clone(value, Some(policy))?;
            }
        }
        let clocks = step.reset(&state.clocks);
        if !self
            .invariants_in(&step.post, policy)?
            .iter()
            .all(|bound| bound.holds(&clocks))
        {
            return Ok(None);
        }
        Ok(Some(clocks))
    }

    /// FR-236's canonical key of `state`: the canonical identity of its
    /// model state (FR-181's `simulation-state`) together with its exact
    /// clock valuation, each clock named by its object, the field it is
    /// under and its path below the object (FR-230 "Places"). A clock of
    /// an object the state does not hold has no value and is left out
    /// (STD-493's byte form).
    ///
    /// # Errors
    ///
    /// [`crate::simulation::EncodingRefusal`] when the state has no
    /// canonical encoding within the identity limits.
    #[implements("FR-236-AC-1")]
    fn state_key_encoding(&self, state: &TimedState) -> super::encode::Enc {
        let clocks = self
            .places
            .iter()
            .zip(state.clocks.values())
            .filter(|(place, _)| self.live(place, &state.discrete))
            .map(|(place, value)| {
                let (field, path) = self
                    .model
                    .and_then(|model| model.clock(place.clock))
                    .map_or(
                        (super::encode::Enc::Null, super::encode::Enc::Null),
                        |field| {
                            let mut slots = place.slots.iter();
                            (
                                super::encode::declaration_enc(field.field()),
                                super::encode::Enc::Array(
                                    field
                                        .path()
                                        .iter()
                                        .map(|step| place_step_enc(step, &mut slots))
                                        .collect(),
                                ),
                            )
                        },
                    );
                super::encode::Enc::tagged(
                    "clock",
                    vec![
                        ("object", super::encode::reference_enc(&place.object)),
                        ("field", field),
                        ("path", path),
                        (
                            "value",
                            super::encode::value_enc(
                                &filament_exact::Value::Rational(value.clone()),
                                self.system.typing(),
                            ),
                        ),
                    ],
                )
            })
            .collect();
        super::encode::Enc::tagged(
            "timed-state",
            vec![
                (
                    "state",
                    super::encode::model_key_tree(
                        &self.system.model,
                        state.discrete.state(),
                        self.system.typing(),
                    ),
                ),
                ("clocks", super::encode::Enc::Array(clocks)),
            ],
        )
    }

    /// FR-236's complete canonical timed-state key: discrete state and exact
    /// clock valuation.
    #[implements("FR-236-AC-1")]
    pub fn state_key(
        &self,
        state: &TimedState,
    ) -> Result<crate::simulation::StateKey, crate::simulation::EncodingRefusal> {
        crate::simulation::key::canonical_state_key(
            &self.state_key_encoding(state),
            super::identity_limits(),
        )
    }

    /// The time a step of `operation` advances a tick source's time stamp:
    /// its period when `operation` is the tick operation, 0 otherwise and
    /// under a dense source.
    pub fn tick_of(&self, operation: &str) -> Rational {
        match &self.tick {
            Some((tick, period)) if tick == operation => period.clone(),
            _ => zero(),
        }
    }

    /// The model system the subject is read over.
    pub(crate) fn model_system(&self) -> &'s ModelSystem<'a> {
        self.system
    }

    /// A tick source's period, the stamp its terminal stutter step adds
    /// (FR-231 "Digital time"); `None` under a dense source.
    pub fn tick_period(&self) -> Option<&Rational> {
        self.tick.as_ref().map(|(_, period)| period)
    }
}

/// The field/case map key for a guarded clock place: direct cases retain their
/// case name, while deeper paths use an opaque suffix derived from the checked
/// path steps. This mirrors `fsl-semantics`'s PlacePresence identity.
#[implements("FR-204-AC-45")]
fn place_presence_key(
    path: &[ClockPlaceStep],
    policy: Option<&dyn KeyPolicy>,
) -> Result<Option<(String, Option<String>)>, ExpansionStop> {
    let [ClockPlaceStep::Field(field), suffix @ ..] = path else {
        return Ok(None);
    };
    if suffix.is_empty() {
        return Ok(Some((text_copy(field, policy)?, None)));
    }
    let mut union = false;
    for step in suffix {
        visit(policy, 1)?;
        match step {
            ClockPlaceStep::Slot(_) => return Ok(None),
            ClockPlaceStep::Union(_) => union = true,
            _ => (),
        }
    }
    if !union {
        return Ok(None);
    }
    let case = if let [ClockPlaceStep::Union(case)] = suffix {
        text_copy(case, policy)?
    } else {
        local_admission::formatted(format_args!("@clock-path:{suffix:?}"), policy)?
    };
    Ok(Some((text_copy(field, policy)?, Some(case))))
}

/// One position of a timed behaviour (FR-231 "Behaviours, positions and
/// time stamps").
#[derive(Clone, Debug)]
pub struct TimedPosition {
    state: TimedState,
    stamp: Rational,
    step: Option<GuardedStep>,
}

impl TimedPosition {
    /// The timed state.
    pub fn state(&self) -> &TimedState {
        &self.state
    }

    /// The time stamp: the sum of the delays before steps 1 to `i`, or the
    /// tick count times the period under a tick source.
    pub fn stamp(&self) -> &Rational {
        &self.stamp
    }

    /// The step that reached the position; `None` at position 0 and at a
    /// tick source's stutter position.
    pub fn step(&self) -> Option<&GuardedStep> {
        self.step.as_ref()
    }
}

/// Why a timed behaviour could not take a move.
#[derive(Clone, Debug)]
pub enum MoveRefusal {
    /// The delay is not admissible at the last position.
    Delay,
    /// No enabled step after the delay has the transition identity.
    Step,
    /// The move could not be decided.
    Stopped(TimedStop),
    /// The behaviour ends at a state that is not quiescent, so it has no
    /// idle tail and no divergent reading (FR-231).
    NotDivergent,
}

impl From<TimedStop> for MoveRefusal {
    fn from(stop: TimedStop) -> Self {
        Self::Stopped(stop)
    }
}

/// A finite timed behaviour from an initial state: its positions.
#[derive(Clone, Debug)]
pub struct TimedBehaviour {
    positions: Vec<TimedPosition>,
}

impl TimedBehaviour {
    /// The behaviour of the one position `initial`, at time 0.
    pub fn new(initial: TimedState) -> Self {
        Self {
            positions: vec![TimedPosition {
                state: initial,
                stamp: zero(),
                step: None,
            }],
        }
    }

    /// The positions.
    pub fn positions(&self) -> &[TimedPosition] {
        &self.positions
    }

    /// The last position.
    pub fn last(&self) -> &TimedPosition {
        self.positions
            .last()
            .expect("a behaviour always holds its initial position")
    }

    /// Append the position `state` stamped `stamp`, reached by `step`, or by
    /// no step for a tick source's stutter position. The caller has taken
    /// the move, so no admissibility is checked here.
    pub(crate) fn push(&mut self, state: TimedState, stamp: Rational, step: Option<GuardedStep>) {
        self.positions.push(TimedPosition { state, stamp, step });
    }

    /// Delay by `delay`, then take the step `transition`.
    ///
    /// # Errors
    ///
    /// [`MoveRefusal`] when the delay is not admissible, no step of that
    /// identity is enabled after it, or the move cannot be decided.
    pub fn advance(
        &mut self,
        system: &TimedSystem<'_, '_>,
        delay: &Rational,
        transition: &ModelTransition,
    ) -> Result<(), MoveRefusal> {
        self.advance_where(system, delay, |step, _| &step.transition == transition)
    }

    /// Delay by `delay`, then take the first enabled step that `accept`
    /// accepts with the timed state it reaches: where one transition
    /// identity has several successors, the one a replay recorded.
    ///
    /// # Errors
    ///
    /// As [`Self::advance`].
    pub fn advance_where(
        &mut self,
        system: &TimedSystem<'_, '_>,
        delay: &Rational,
        accept: impl Fn(&GuardedStep, &TimedState) -> bool,
    ) -> Result<(), MoveRefusal> {
        let last = self.last();
        let delayed = system
            .delay(&last.state, delay)?
            .ok_or(MoveRefusal::Delay)?;
        let (step, state) = system
            .steps(&delayed)?
            .into_iter()
            .find(|(step, state)| accept(step, state))
            .ok_or(MoveRefusal::Step)?;
        let stamp = last.stamp.add(delay).add(&system.tick_of(&step.operation));
        self.positions.push(TimedPosition {
            state,
            stamp,
            step: Some(step),
        });
        Ok(())
    }
}

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

/// Whether `cause` is the absent-key undefinedness of an object the state
/// does not hold.
fn absent(cause: &UndefinedCause) -> bool {
    matches!(cause, UndefinedCause::Family(record) if record.reason == UndefinedReason::AbsentKey)
}

impl TimedBehaviour {
    /// The behaviour's time stamps as a timed trace (FR-231 "Quiescent states
    /// and the idle tail"). With `idle_tail`, a behaviour whose last state is
    /// quiescent is read under infinite-trace and the timed profile as that
    /// state's stutter step repeated forever, each after a positive delay:
    /// the lasso that loops on its last position with a delay of one unit,
    /// or of the tick period under a tick source, whose stutter step counts
    /// as a tick. A behaviour that ends anywhere else has no such reading
    /// and is not admitted. Without `idle_tail`, as under a bounded profile,
    /// the trace closes at its last position.
    ///
    /// # Errors
    ///
    /// [`MoveRefusal::Stopped`] when quiescence cannot be decided;
    /// [`MoveRefusal::Delay`] when the stamps do not form a timed trace;
    /// [`MoveRefusal::NotDivergent`] with `idle_tail` when the last state is
    /// not quiescent.
    pub fn timed_trace(
        &self,
        system: &TimedSystem<'_, '_>,
        idle_tail: bool,
    ) -> Result<crate::temporal::TimedTrace, MoveRefusal> {
        let stamps: Vec<Rational> = self
            .positions
            .iter()
            .map(|position| position.stamp.clone())
            .collect();
        let quiescent = idle_tail && system.is_quiescent(&self.last().state.discrete)?;
        if idle_tail && !quiescent {
            // FR-231 admits a behaviour only when its time stamps diverge;
            // one that ends where time is bounded is no admitted behaviour.
            return Err(MoveRefusal::NotDivergent);
        }
        let trace = if quiescent {
            let last = u64::try_from(self.positions.len().saturating_sub(1)).unwrap_or(u64::MAX);
            let delay = system
                .tick_period()
                .cloned()
                .unwrap_or_else(|| Rational::from_integer(Integer::one()));
            crate::temporal::TimedTrace::lasso(stamps, last, delay)
        } else {
            crate::temporal::TimedTrace::new(stamps)
        };
        trace.map_err(|_| MoveRefusal::Delay)
    }
}

/// How a temporal clause reads a timed behaviour (FR-231 "Quiescent states
/// and the idle tail", "Untimed reading"): a position trace for an untimed
/// claim, or a time-stamped trace for a claim under the timed profile.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BehaviourReading {
    /// The positions an ADR-018 claim reads, with the clock valuation part
    /// of each position's state.
    Untimed(crate::temporal::TemporalTrace),
    /// The time-stamped positions a claim under the timed profile reads.
    Timed(Box<crate::temporal::TimedTrace>),
}

impl TimedBehaviour {
    /// The trace a temporal clause checked under `profile` reads this
    /// behaviour as (FR-231). Under a bounded profile (event-position or
    /// fixed-sample false extension, or a finite window) the idle tail
    /// closes the execution at its last discrete step: the closed trace of
    /// its positions. Under infinite-trace the quiescent last state's
    /// stutter step repeats forever: the lasso looping on the last position.
    /// Under the timed profile, the timed lasso of [`Self::timed_trace`].
    ///
    /// # Errors
    ///
    /// As [`Self::timed_trace`] with the idle tail, for infinite-trace and
    /// the timed profile.
    pub fn clause_reading(
        &self,
        system: &TimedSystem<'_, '_>,
        profile: filament_checked::model::temporal::TemporalProfile,
    ) -> Result<BehaviourReading, MoveRefusal> {
        let len = u64::try_from(self.positions.len()).unwrap_or(u64::MAX);
        if profile.is_bounded() {
            return Ok(BehaviourReading::Untimed(
                crate::temporal::TemporalTrace::Finite { len },
            ));
        }
        let timed = self.timed_trace(system, true)?;
        if profile == filament_checked::model::temporal::TemporalProfile::Timed {
            return Ok(BehaviourReading::Timed(Box::new(timed)));
        }
        Ok(BehaviourReading::Untimed(
            crate::temporal::TemporalTrace::Lasso {
                prefix: len.saturating_sub(1),
                loop_len: 1,
            },
        ))
    }
}

/// The letters of one checked temporal clause over a timed behaviour: a
/// position reads its model state, and a position past the represented
/// behaviour the state it wraps to on the idle tail's loop.
pub struct BehaviourLetters<'b, L> {
    letters: &'b L,
    instance: &'b crate::model_subject::ModelInstance,
    behaviour: &'b TimedBehaviour,
}

impl<'b, L> BehaviourLetters<'b, L> {
    /// The letters `letters` reads for `instance`, over `behaviour`.
    pub fn new(
        letters: &'b L,
        instance: &'b crate::model_subject::ModelInstance,
        behaviour: &'b TimedBehaviour,
    ) -> Self {
        Self {
            letters,
            instance,
            behaviour,
        }
    }

    fn state_at(&self, position: crate::temporal::TemporalPosition) -> &ModelSimState {
        let positions = &self.behaviour.positions;
        let index = usize::try_from(position.index()).unwrap_or(usize::MAX);
        &positions
            .get(index)
            .unwrap_or_else(|| self.behaviour.last())
            .state
            .discrete
    }
}

impl<L: crate::model_subject::ModelLetters> crate::temporal::TemporalLetters
    for BehaviourLetters<'_, L>
{
    fn atom(
        &mut self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        position: crate::temporal::TemporalPosition,
        meter: &mut filament_exact::Meter,
    ) -> Result<crate::temporal::AtomReading, crate::temporal::LetterStop> {
        Ok(self
            .letters
            .atom(atom, self.instance, self.state_at(position), meter)?)
    }

    fn activation(
        &mut self,
        position: crate::temporal::TemporalPosition,
        meter: &mut filament_exact::Meter,
    ) -> Result<crate::temporal::AtomReading, crate::temporal::LetterStop> {
        Ok(self
            .letters
            .activation(self.instance, self.state_at(position), meter)?)
    }

    fn captures(
        &mut self,
        position: crate::temporal::TemporalPosition,
        meter: &mut filament_exact::Meter,
    ) -> Result<crate::temporal::CaptureReading, crate::temporal::LetterStop> {
        Ok(self
            .letters
            .captures(self.instance, self.state_at(position), meter)?)
    }
}

/// Whether `value` is a union value of the case named `case`.
fn is_case(value: &filament_exact::Value, case: &str) -> bool {
    matches!(value, filament_exact::Value::Union(union) if union.member().identifier() == case)
}

/// One step of a clock place's path in the state key's byte form: a
/// field by name, a union case by name, a slot by its index, taken from
/// `slots` in path order.
#[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
fn place_step_enc<'s>(
    step: &ClockPlaceStep,
    slots: &mut impl Iterator<Item = &'s usize>,
) -> super::encode::Enc {
    let slot = if matches!(step, ClockPlaceStep::Slot(_)) {
        slots.next().copied()
    } else {
        None
    };
    super::encode::clock_place_step_enc(step, slot)
}

/// Every vector of slot indices below `maxima`, one index per collection,
/// in ascending lexicographic order; one empty vector for none.
fn slot_vectors(maxima: &[usize]) -> Vec<Vec<usize>> {
    maxima.iter().fold(vec![Vec::new()], |vectors, max| {
        vectors
            .iter()
            .flat_map(|vector| {
                (0..*max).map(move |slot| {
                    let mut next = vector.clone();
                    next.push(slot);
                    next
                })
            })
            .collect()
    })
}

/// `binding` read at `slot` when it names a family's template slot.
fn at_slot(binding: &ClockElementBinding, slot: u64) -> ClockElementBinding {
    if binding.slot() == ClockSlotRef::Family {
        filament_checked::construct::clock_element_binding(
            binding.name().to_owned(),
            binding.path().to_vec(),
            ClockSlotRef::Held(slot),
        )
    } else {
        binding.clone()
    }
}

/// Every way to distribute `total` over `parts` counts, in lexicographic
/// order.
///
/// An odometer: each distribution is the next one in lexicographic order,
/// found from the right, so no native stack is used per part.
#[cfg(test)]
fn distributions(total: u64, parts: usize) -> Vec<Vec<u64>> {
    distributions_in_scope(total, parts, None)
        .unwrap_or_else(|_| unreachable!("unmetered distributions have no admission refusal"))
}

#[implements("FR-204-AC-45", "FR-356-AC-11")]
fn distributions_in_scope(
    total: u64,
    parts: usize,
    policy: Option<&dyn super::key_budget::KeyPolicy>,
) -> Result<Vec<Vec<u64>>, ExpansionStop> {
    if let Some(policy) = policy {
        policy.work(1)?;
    }
    let Some(last) = parts.checked_sub(1) else {
        let mut empty = Vec::new();
        if total == 0 {
            super::key_budget::reserve(policy, &mut empty, 1)?;
            empty.push(Vec::new());
        }
        return Ok(empty);
    };
    // The least distribution: everything in the last count.
    let mut current = Vec::new();
    if let Some(policy) = policy {
        policy.work(
            u64::try_from(parts).map_err(|_| policy.fail(super::ModelKeyError::SizeOverflow))?,
        )?;
    }
    super::key_budget::reserve(policy, &mut current, parts)?;
    current.resize(parts, 0_u64);
    current[last] = total;
    let mut all = Vec::new();
    loop {
        if let Some(policy) = policy {
            policy.work(
                u64::try_from(current.len())
                    .map_err(|_| policy.fail(super::ModelKeyError::SizeOverflow))?,
            )?;
        }
        let mut copy = Vec::new();
        super::key_budget::reserve(policy, &mut copy, current.len())?;
        copy.extend_from_slice(&current);
        super::key_budget::reserve(policy, &mut all, 1)?;
        all.push(copy);
        // The rightmost count before the last that can grow is the first
        // whose later counts hold something; it takes one from them, and the
        // rest goes to the last count, the least suffix.
        let mut later = current[last];
        let mut grows = None;
        for at in (0..last).rev() {
            if let Some(policy) = policy {
                policy.work(1)?;
            }
            if later > 0 {
                grows = Some(at);
                break;
            }
            later += current[at];
        }
        let Some(at) = grows else {
            return Ok(all);
        };
        if let Some(policy) = policy {
            policy.work(
                u64::try_from(last - at + 1)
                    .map_err(|_| policy.fail(super::ModelKeyError::SizeOverflow))?,
            )?;
        }
        current[at] += 1;
        current[at + 1..last].fill(0);
        current[last] = later - 1;
    }
}

#[cfg(test)]
mod distribution_tests {
    use super::distributions;
    use ix_trace_rs::trace;

    /// The recursive body [`distributions`] replaced.
    fn recursive(total: u64, parts: usize) -> Vec<Vec<u64>> {
        let Some(rest) = parts.checked_sub(1) else {
            return if total == 0 {
                vec![Vec::new()]
            } else {
                Vec::new()
            };
        };
        let mut all = Vec::new();
        for first in 0..=total {
            for mut tail in recursive(total - first, rest) {
                tail.insert(0, first);
                all.push(tail);
            }
        }
        all
    }

    /// Every distribution, in lexicographic order, equals the recursive
    /// body's for every total up to 6 over up to 6 parts.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn distributions_match_the_recursive_body() {
        for total in 0..=6 {
            for parts in 0..=6 {
                assert_eq!(
                    distributions(total, parts),
                    recursive(total, parts),
                    "{total} over {parts}"
                );
            }
        }
    }

    /// Nothing over 100,000 parts is one distribution, all zero, on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn distributions_take_100000_parts_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let none = distributions(0, 100_000);
                assert_eq!(none.len(), 1);
                assert!(none[0].len() == 100_000 && none[0].iter().all(|count| *count == 0));
            })
            .expect("the thread starts")
            .join()
            .expect("no stack overflow on a 512 KiB stack");
    }
}
