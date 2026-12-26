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

use std::cmp::Ordering;
use std::mem::size_of;
use std::sync::Arc;

use crate::context::EvalContext;
use filament_exact::{
    Bounds, EffectiveId, Integer, ObjectReference, Rational, Stop, StorageBox, StorageBudget,
    StorageLease, Value,
};
use filament_semantic_value::catalog::UndefinedReason;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval_kernel::{rational_compare, try_sort_by, PlaceConstraint};
use ix_trace_rs::implements;

use filament_checked::model::temporal::TimeSourceKind;
use filament_checked::model::timed::CheckedClockConstraint;
use filament_checked::model::timed::CheckedClockFamily;
use filament_checked::model::timed::CheckedClockGuardPart;
use filament_checked::model::timed::CheckedTimeSourceRef;
use filament_checked::model::timed::CheckedTimedModel;
use filament_checked::model::timed::CheckedTimedPredicate;
use filament_checked::model::timed::CheckedUrgency;
use filament_checked::model::timed::ClockElementBinding;
use filament_checked::model::timed::ClockId;
use filament_checked::model::timed::ClockPlaceStep;

type TimedStepsWithFindings = Result<
    (
        Result<Option<Vec<(GuardedStep, TimedState)>>, TimedStop>,
        Option<super::ModelFinding>,
    ),
    super::ModelKeyError,
>;
use filament_checked::model::timed::ClockSlotRef;

struct TimedTransitionStates<'s, 'p> {
    state: &'s ModelSimState,
    post: &'p ModelSimState,
}

struct GuardReadContext<'s, 'v> {
    state: &'s ModelSimState,
    vector: &'v super::frames::EnabledVector,
}

struct TimedCandidateInput<'v, 'i> {
    vector: &'v super::frames::EnabledVector,
    instance: &'i [(usize, usize)],
}

use filament_checked::key::DeclarationKey;
use fsl_semantics::model::object_environment::{
    ClockSlotKey, ClockSlotObservation, PlacePresences,
};
use fsl_semantics::model::state::ModelState;

use super::encode::declaration_text_with_budget;
use super::state_predicate::PredicateReading;
use super::walk::stop;
use super::BROKEN;
use super::{ModelSimState, ModelSystem};
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::reduction::Permutation;
use crate::temporal::Numbers;
use crate::temporal::UndefinedCause;
use crate::value::Provenance;

mod carry;
mod guarded_memo;
pub(super) mod initial_nested;
mod layout;
mod plan_regions;
pub use plan_regions::{advance_native_plan_frontier, native_plan_regions, PlanRegionFailure};
mod weighted_plan_regions;
use layout::Layout;
pub use weighted_plan_regions::{
    native_weighted_draw_regions, weighted_plan_regions, NativeWeightedPlanHistory,
    NativeWeightedPlanScenario,
};
pub(super) mod local_admission;
use super::key_budget::{reserve, KeyPolicy};
use local_admission::{component, map_entry, text_copy, visit};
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
    advance_timed, sample_timed, sample_timed_from, sample_timed_race, step_rewards,
    timed_race_outcomes, TimedAdvance, TimedRace, TimedRaceDraw, TimedRaceStep, TimedRaceStop,
    TimedSample, TimedSampleStop, TimedSchedulerChoice,
};
pub(crate) use race::{tick_actions, tie_groups, workload_weight};

/// One clock of the subject: a clock field of one object of its universe.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockPlace {
    object: ObjectReference,
    clock: ClockId,
    /// Start and physical offset of a state-dependent bank. Neither is a slot.
    bank: Option<(usize, usize)>,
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
    ) -> Result<Option<&'s fsl_semantics::model::state::StateObject>, ExpansionFailure> {
        let key = self.object.object().as_str();
        for population in self.populations.iter() {
            visit(policy)?;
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

    /// Static slots, outermost first. Dynamic banks have no state-independent slots.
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
///
/// Its values and their buffer are held under the storage owner that built
/// it; a clone shares them. It has no `Ord`: ordering two valuations orders
/// their rationals under bounds ([`Self::compare`], [`Self::sort`]).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ClockValuation(StorageBox<HeldClocks>);

/// The values of a valuation with the reservation of their buffer.
struct HeldClocks {
    values: Vec<Rational>,
    _buffer: StorageLease,
}

impl PartialEq for HeldClocks {
    fn eq(&self, other: &Self) -> bool {
        self.values == other.values
    }
}

impl Eq for HeldClocks {}

impl std::hash::Hash for HeldClocks {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.values.hash(state);
    }
}

impl std::fmt::Debug for HeldClocks {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.values.fmt(formatter)
    }
}

impl ClockValuation {
    /// The valuation holding `values`, in [`TimedSystem::places`] order: the
    /// buffer of `values` is reserved from `storage` and held with them.
    ///
    /// # Errors
    ///
    /// The stop of the reservation or of the shared allocation.
    pub fn new(
        values: Vec<Rational>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let bytes = values.capacity().saturating_mul(size_of::<Rational>());
        let buffer = storage.reserve(filament_exact::length_amount(bytes))?;
        Ok(Self(StorageBox::admitted(
            HeldClocks {
                values,
                _buffer: buffer,
            },
            bounds,
            storage,
        )?))
    }

    /// The valuation of `count` places whose value at each place `value`
    /// gives; the buffer is reserved before it is allocated.
    ///
    /// # Errors
    ///
    /// The first stop of `value`, of the reservation or of an allocation.
    pub fn from_fn(
        count: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
        mut value: impl FnMut(usize) -> Result<Rational, Stop>,
    ) -> Result<Self, Stop> {
        let bytes = count.saturating_mul(size_of::<Rational>());
        let buffer = storage.reserve(filament_exact::length_amount(bytes))?;
        let mut values = Vec::new();
        values.try_reserve_exact(count).map_err(|_| {
            Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: bytes,
            })
        })?;
        for place in 0..count {
            bounds.poll()?;
            values.push(value(place)?);
        }
        Ok(Self(StorageBox::admitted(
            HeldClocks {
                values,
                _buffer: buffer,
            },
            bounds,
            storage,
        )?))
    }

    /// The value of the place at `index`.
    pub fn get(&self, index: usize) -> Option<&Rational> {
        self.0.values.get(index)
    }

    /// Every value, in place order.
    pub fn values(&self) -> &[Rational] {
        &self.0.values
    }

    /// Every clock advanced by `delay`.
    ///
    /// # Errors
    ///
    /// The stop of an addition, a reservation or an allocation.
    pub fn delayed(
        &self,
        delay: &Rational,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let numbers = Numbers::under(bounds, storage);
        Self::from_fn(self.values().len(), bounds, storage, |place| {
            numbers.add(&self.values()[place], delay)
        })
    }

    /// The order of `self` and `other`: place by place, then the shorter
    /// valuation first, each value ordered under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The stop of a bounded ordering.
    pub fn compare(
        &self,
        other: &Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Ordering, Stop> {
        for (left, right) in self.values().iter().zip(other.values()) {
            let order = rational_compare(left, right, bounds, storage)?;
            if order.is_ne() {
                return Ok(order);
            }
        }
        Ok(self.values().len().cmp(&other.values().len()))
    }

    /// Sort `items` into ascending [`Self::compare`] order of the valuation
    /// `clocks` reads from each; equal items keep their order.
    ///
    /// # Errors
    ///
    /// The first stop of a bounded ordering; `items` is then left in some
    /// permutation of its input.
    pub fn sort<T>(
        items: &mut [T],
        clocks: impl Fn(&T) -> &Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), Stop> {
        try_sort_by(items, |left, right| {
            clocks(left).compare(clocks(right), bounds, storage)
        })
    }
}

impl fsl_eval_kernel::ClockValues for ClockValuation {
    fn clock_value(&self, place: usize) -> Option<&Rational> {
        self.get(place)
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
#[derive(Debug, Eq, PartialEq)]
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
    parts: StorageBox<Vec<Vec<PlaceConstraint>>>,
    resets: StorageBox<Vec<(usize, Rational)>>,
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
    /// reads `clocks` as they were before the step. Each value is a copy made
    /// under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The stop of a copy that exceeded the bounds or the storage bound, or a
    /// cancellation observed while copying.
    pub fn reset(
        &self,
        clocks: &ClockValuation,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ClockValuation, filament_exact::Stop> {
        let values = clocks.values();
        ClockValuation::from_fn(values.len(), bounds, storage, |place| {
            let reset = self.resets.iter().rev().find(|(to, _)| *to == place);
            let carried = || {
                self.carries
                    .iter()
                    .rev()
                    .filter(|(to, _)| *to == place)
                    .find_map(|(_, from)| clocks.get(*from))
            };
            let value = reset
                .map(|(_, value)| value)
                .or_else(carried)
                .unwrap_or(&values[place]);
            value.checked_copy(bounds, storage)
        })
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
    Expansion(ExpansionFailure),
    /// A native timed predicate stopped on a kernel value, storage or
    /// cancellation stop, kept as observed.
    PredicateStopped(filament_exact::Stop),
    /// The exact native timed predicate allocation and available source point.
    PredicateAllocation {
        /// Bytes requested by the native allocator.
        requested: usize,
        /// Original expression point, when the predicate reader retained one.
        location: Option<ExpressionLocation>,
    },
    /// Original semantic refusal of a timed predicate or successor relation.
    PredicateReadingRefused(std::sync::Arc<super::ClauseOutcome>),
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

impl From<ExpansionFailure> for TimedStop {
    fn from(stop: ExpansionFailure) -> Self {
        Self::Expansion(stop)
    }
}

impl From<fsl_foundation::stop_record::StopRecord> for TimedStop {
    fn from(record: fsl_foundation::stop_record::StopRecord) -> Self {
        Self::Expansion(ExpansionFailure::Stopped(record))
    }
}

impl From<Stop> for TimedStop {
    fn from(stop: Stop) -> Self {
        Self::Expansion(ExpansionFailure::from_stop(stop))
    }
}

/// Why a [`TimedSystem`] cannot be built over a subject.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TimedSubjectRefusal {
    /// A caller-owned budget stopped placement before expansion.
    #[error("timed placement stopped: {0}")]
    Construction(ExpansionFailure),
    /// The original signal interrupted clock placement.
    #[error("timed placement was cancelled")]
    Cancelled(filament_exact::CancelCause),
    /// The subject's package has no timed model for the alias.
    #[error("the subject's package has no timed model `{model}`")]
    NoTimedModel {
        /// The model alias.
        model: String,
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

impl From<Stop> for TimedSubjectRefusal {
    fn from(stop: Stop) -> Self {
        Self::Construction(ExpansionFailure::from_stop(stop))
    }
}

impl From<fsl_foundation::stop_record::StopRecord> for TimedSubjectRefusal {
    fn from(record: fsl_foundation::stop_record::StopRecord) -> Self {
        Self::Construction(ExpansionFailure::Stopped(record))
    }
}

/// The refusal of a declaration text read under the caller's bounds: a
/// kernel stop travels as itself, a buffer that cannot be allocated as an
/// allocation stop, and a checked key with no text is a broken invariant.
fn subject_key_stop(error: super::ModelKeyError) -> TimedSubjectRefusal {
    match error {
        super::ModelKeyError::Stopped(stopped) => {
            TimedSubjectRefusal::Construction(ExpansionFailure::Stopped(stopped))
        }
        super::ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        ) => TimedSubjectRefusal::Construction(ExpansionFailure::allocation(requested)),
        super::ModelKeyError::KernelFailure(failure) => {
            TimedSubjectRefusal::Construction(ExpansionFailure::from_stop(failure.0))
        }
        _ => TimedSubjectRefusal::Construction(stop(BROKEN)),
    }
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

/// Fixed selector ranges. Open nested paths are filled by the state walker.
#[implements("FR-230-AC-78")]
pub(super) fn clock_selector_maxima(
    timed: &CheckedTimedModel,
    max_clocks: std::num::NonZeroU64,
) -> super::domain::ClockSelectorMaxima {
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
    timed
        .clocks()
        .iter()
        .zip(timed.place_nodes())
        .map(|(field, template)| {
            let open = field.path().iter().position(
                |step| matches!(step, ClockPlaceStep::Slot(shape) if (*shape).max().is_none()),
            );
            let listed = open
                .filter(|_| field.slots().count() == 1)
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
        .collect::<std::collections::BTreeMap<_, _>>()
        .into()
}

/// FR-231's timed subject over one model system.
pub struct TimedSystem<'s, 'a> {
    system: &'s ModelSystem<'a>,
    model: Option<&'s CheckedTimedModel>,
    source: Option<&'s CheckedTimeSourceRef>,
    /// This subject has no concrete clock placements and admits any
    /// nonnegative delay between its discrete steps (FSpec FR-900-AC-5).
    free_delay: bool,
    places: Vec<ClockPlace>,
    clock_selectors: super::domain::ClockSelectorMaxima,
    /// The object references each predicate's `self` type ranges over.
    objects: std::collections::BTreeMap<EffectiveId, Vec<ObjectReference>>,
    /// For each object type a place, holder or predicate object names, the
    /// declared object types that conform to it: what a stored object's type
    /// is checked against without ordering types again.
    conforming: Conforming,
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
    retain_plan_predicate_stops: bool,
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
        ctx: &EvalContext<'_>,
    ) -> Result<GuardedStep, super::ModelKeyError> {
        use super::key_budget::{
            admit_declaration_clone, admit_reference_copy, admit_state_clone, admit_text_clone,
            admit_transition_clone, KeyPolicy,
        };
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        let result = (|| {
            let policy = Some(&scope as &dyn KeyPolicy);
            visit(policy)?;
            admit_transition_clone(&step.transition, policy)?;
            admit_reference_copy(&step.receiver, policy)?;
            admit_text_clone(&step.operation, policy)?;
            admit_state_clone(&step.post, policy)?;
            scope.admit(std::mem::size_of_val(step.carries.as_slice()))?;
            visit(policy)?;
            scope.admit(std::mem::size_of_val(step.guards.as_slice()))?;
            for guard in &step.guards {
                visit(policy)?;
                admit_text_clone(guard, policy)?;
            }
            scope.admit(std::mem::size_of_val(step.task_releases.as_slice()))?;
            for release in &step.task_releases {
                visit(policy)?;
                admit_text_clone(&release.taskset, policy)?;
                admit_text_clone(&release.task, policy)?;
                admit_declaration_clone(&release.operation, policy)?;
            }
            Ok(GuardedStep {
                transition: step.transition.clone(),
                receiver: step.receiver.clone(),
                operation: step.operation.clone(),
                post: step.post.clone(),
                parts: step.parts.clone(),
                resets: step.resets.clone(),
                carries: step.carries.clone(),
                guards: step.guards.clone(),
                task_releases: step.task_releases.clone(),
            })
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
    /// [`TimedSubjectRefusal`] when the package has no such timed model or a
    /// clock owner has no universe.
    pub fn new(
        system: &'s ModelSystem<'a>,
        model: &str,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TimedSubjectRefusal> {
        Self::with_max_clocks(system, model, DEFAULT_MAX_CLOCKS, ctx)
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
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TimedSubjectRefusal> {
        Self::build(system, model, Some(package), DEFAULT_MAX_CLOCKS, ctx)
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
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TimedSubjectRefusal> {
        Self::build(system, model, Some(package), max_clocks, ctx)
    }

    /// [`Self::in_package`] over the model a claim states its subject on.
    ///
    /// # Errors
    ///
    /// As [`Self::new`].
    pub fn for_subject(
        system: &'s ModelSystem<'a>,
        subject: &filament_checked::model::probabilistic::ModelSubjectRef,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TimedSubjectRefusal> {
        Self::in_package(system, &subject.alias, &subject.package.identity, ctx)
    }

    /// [`Self::new`] under the bound `max_clocks` on the live clocks of a
    /// state (FSpec FR-415 "Cardinality bound"): a state whose live clocks
    /// exceed it stops [`TimedStop::MaxClocks`] when it is expanded. A
    /// nested collection with an open axis uses a fixed bank of physical
    /// places. The current discrete state supplies their slot coordinates.
    ///
    /// # Errors
    ///
    /// As [`Self::new`].
    #[implements("FR-125-AC-13")]
    pub fn with_max_clocks(
        system: &'s ModelSystem<'a>,
        model: &str,
        max_clocks: std::num::NonZeroU64,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TimedSubjectRefusal> {
        Self::build(system, model, None, max_clocks, ctx)
    }

    #[implements("FR-231-AC-5", "FR-230-AC-78")]
    fn build(
        system: &'s ModelSystem<'a>,
        model: &str,
        package: Option<&str>,
        max_clocks: std::num::NonZeroU64,
        ctx: &EvalContext<'_>,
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
            .find(|source| timed.is_timed_by(source))
            .ok_or_else(missing)?;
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
            let members = system.universe_members(&owner, ctx.bounds(), ctx.builder())?;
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
                    .object_reference(owner_type, key, ctx.bounds(), ctx.builder())
                    .map_err(|failure| match failure {
                        fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                            TimedSubjectRefusal::from(stop)
                        }
                        fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => {
                            TimedSubjectRefusal::from(record)
                        }
                        _ => unbounded(),
                    })?;
                references.push(reference.clone());
                pairs.push((Arc::from(populations), reference));
            }
            objects.insert(owner.clone(), references);
            held.insert(owner, pairs.clone());
            Ok(pairs)
        };
        let clock_selectors = clock_selector_maxima(timed, max_clocks);
        super::check_model_bounds_with_clock_selectors(
            system,
            crate::simulation::BOUND_POSITIONS,
            Some(&clock_selectors),
            ctx,
        )?;
        let mut places = Vec::new();
        let mut holders = Vec::new();
        for ((clock, field), template) in timed.clock_fields().zip(timed.place_nodes()) {
            let nested =
                field.slots().count() > 1 && field.slots().any(|shape| (*shape).max().is_none());
            let slots = if nested {
                Vec::new()
            } else {
                let maxima: Vec<usize> = clock_selectors[template]
                    .iter()
                    .map(|maximum| usize::try_from(*maximum).unwrap_or(usize::MAX))
                    .collect();
                slot_vectors(&maxima)
            };
            for (populations, object) in instances_of(field.owner().clone(), field.name())? {
                let holder = ClockPlace {
                    object,
                    clock,
                    bank: nested.then_some((places.len(), 0)),
                    slots: Vec::new(),
                    populations,
                };
                if let Some((start, _)) = holder.bank {
                    holder.append_bank(&mut places, start, max_clocks, ctx)?;
                } else {
                    for tuple in &slots {
                        places.push(ClockPlace {
                            slots: tuple.clone(),
                            ..holder.clone()
                        });
                    }
                }
                holders.push(holder);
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
        let text = |key: &DeclarationKey| {
            declaration_text_with_budget(key, system.identity_limits(), ctx)
                .map_err(subject_key_stop)
        };
        let mut urgent_operations = Vec::new();
        for urgency in timed.urgency() {
            if let CheckedUrgency::Operation { operation, .. } = urgency {
                urgent_operations.push(text(operation)?);
            }
        }
        let tick = match (source.source(), source.tick_operation_key()) {
            (TimeSourceKind::Tick { period, .. }, Some(key)) => Some((
                text(key)?,
                period.checked_copy(ctx.bounds(), ctx.builder())?,
            )),
            _ => None,
        };
        let conforming = conforming_types(system, &places, &holders, &objects, ctx)?;
        Ok(Self {
            system,
            model: Some(timed),
            source: Some(source),
            free_delay: false,
            places,
            clock_selectors,
            objects,
            conforming,
            urgent_operations,
            tick,
            max_clocks,
            holders,
            task_timing_rows: Vec::new(),
            task_releases: Vec::new(),
            task_guarded: None,
            retain_plan_predicate_stops: false,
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
        ctx: &EvalContext<'_>,
    ) -> Result<Self, TimedSubjectRefusal> {
        super::check_model_bounds(system, crate::simulation::BOUND_POSITIONS, ctx)?;
        Ok(Self {
            system,
            model: None,
            source: None,
            free_delay: true,
            places: Vec::new(),
            clock_selectors: super::domain::ClockSelectorMaxima::default(),
            objects: std::collections::BTreeMap::new(),
            conforming: std::collections::BTreeMap::new(),
            urgent_operations: Vec::new(),
            tick: None,
            max_clocks,
            holders: Vec::new(),
            task_timing_rows: Vec::new(),
            task_releases: Vec::new(),
            task_guarded: None,
            retain_plan_predicate_stops: false,
        })
    }

    /// Preserve native predicate refusals for plan evaluation and replay.
    #[must_use]
    #[implements("FR-1012-AC-19")]
    pub fn retaining_plan_predicate_stops(mut self) -> Self {
        self.retain_plan_predicate_stops = true;
        self
    }

    /// The bound on the live clocks of a state.
    pub fn max_clocks(&self) -> std::num::NonZeroU64 {
        self.max_clocks
    }

    /// The live clocks of `state` (FSpec FR-415 "Cardinality bound"): for
    /// each object the state holds and each clock field of its type, one
    /// clock outside collections, and below a collection one for each
    /// element it holds, whether or not the element has a listed place.
    ///
    /// # Errors
    ///
    /// The route's stop while reading the clock-holding components under
    /// `ctx`.
    #[implements("FR-230-AC-78", "FSpec-FR-415-AC-13")]
    pub fn live_clocks(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<u64, ExpansionFailure> {
        initial_nested::funded(ctx, |policy| self.count_live(state, policy, false))
    }

    #[implements("FR-230-AC-78", "FSpec-FR-415-AC-13", "FR-204-AC-45", "FR-1012-AC-19")]
    fn count_live(
        &self,
        state: &ModelSimState,
        funded: &dyn KeyPolicy,
        stop_at_excess: bool,
    ) -> Result<u64, ExpansionFailure> {
        let policy = Some(funded);
        visit(policy)?;
        if self.free_delay {
            return Ok(0);
        }
        let typing = self.system.typing();
        let mut live = 0_u64;
        for holder in &self.holders {
            if stop_at_excess && live > self.max_clocks.get() {
                break;
            }
            visit(policy)?;
            if holder.is_nested_bank() {
                self.nested_slots(holder, state.state(), funded, |_| {
                    visit(policy)?;
                    live = live.saturating_add(1);
                    Ok(!stop_at_excess || live <= self.max_clocks.get())
                })?;
                continue;
            }
            let Some(field) = self.model.and_then(|model| model.clock(holder.clock)) else {
                continue;
            };
            let Some(stored) = holder
                .stored_in_policy(state.state(), policy)?
                .filter(|stored| self.owner_type_matches(&holder.object, stored))
            else {
                continue;
            };
            if let Some(shape) = self
                .system
                .selected_record_clock_shape(field, stored, policy)?
            {
                live = live.saturating_add(super::clock_size::held_clock_count(shape, policy)?);
                continue;
            }
            if let Some(map) = self.system.selected_clock_map(field, stored, policy)? {
                for (_, occupancy) in map.entries() {
                    visit(policy)?;
                    if !matches!(occupancy, filament_exact::Value::Boolean(true)) {
                        return Err(stop(BROKEN));
                    }
                    live = live.saturating_add(1);
                    if stop_at_excess && live > self.max_clocks.get() {
                        break;
                    }
                }
                continue;
            }
            // The steps through the innermost collection: the clock below
            // it is no data component to read.
            let mut through = 0;
            for (at, step) in field.path().iter().enumerate().rev() {
                visit(policy)?;
                if matches!(step, ClockPlaceStep::Slot(_) | ClockPlaceStep::Union(_)) {
                    through = at + 1;
                    break;
                }
            }
            if through == 0 {
                // An absent `Option<Clock>` holds no clock.
                let absent = field.presence_bit()
                    && !matches!(
                        stored.fields.get(field.field()).map(|value| &**value),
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
            let mut selected = None;
            for declared in fields.iter() {
                visit(policy)?;
                if declared.name == *first {
                    selected = stored.fields.get(&declared.key).map(|value| &**value);
                    break;
                }
            }
            let Some(value) = selected else {
                continue;
            };
            // Every value the path reaches, element by element.
            let mut pending = Vec::new();
            reserve(policy, &mut pending, 1)?;
            pending.push((value, &field.path()[1..through]));
            while let Some((value, rest)) = pending.pop() {
                visit(policy)?;
                match rest.split_first() {
                    // An element of a `Sequence<Option<Clock>>` is live
                    // while its bit is set.
                    None if field.presence_bit()
                        && !matches!(value, filament_exact::Value::Boolean(true)) => {}
                    None => live = live.saturating_add(1),
                    Some((ClockPlaceStep::Field(name), rest)) => {
                        if let Some(next) = component(&typing, value, name, funded)? {
                            reserve(policy, &mut pending, 1)?;
                            pending.push((next, rest));
                        }
                    }
                    // A union case's clock is live while the value is
                    // that case.
                    Some((ClockPlaceStep::Union(case), rest)) => {
                        if is_case(value, case) {
                            reserve(policy, &mut pending, 1)?;
                            pending.push((value, rest));
                        }
                    }
                    Some((ClockPlaceStep::Slot(_), rest)) => match value {
                        filament_exact::Value::Collection(collection) => {
                            reserve(policy, &mut pending, collection.elements().len())?;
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
        Ok(live)
    }

    /// [`TimedStop::MaxClocks`] when the live clocks of `state` exceed
    /// `max_clocks`.
    ///
    /// # Errors
    ///
    /// [`TimedStop::UnplacedElement`] when a live clock has no place: the
    /// listing is sized so that this never happens within the bound.
    #[implements("FR-230-AC-78", "FSpec-FR-415-AC-13", "FR-204-AC-45", "FR-1012-AC-19")]
    fn within_max_clocks(
        &self,
        state: &ModelSimState,
        policy: &dyn KeyPolicy,
    ) -> Result<Layout, TimedStop> {
        let live = self.count_live(state, policy, true)?;
        if live > self.max_clocks.get() {
            return Err(TimedStop::MaxClocks {
                max_clocks: self.max_clocks.get(),
            });
        }
        let layout = self.layout(state, policy)?;
        let mut placed = 0_u64;
        for place in &self.places {
            visit(Some(policy))?;
            let present = if place.is_nested_bank() {
                layout.slots(place).is_some()
            } else {
                self.live_in_policy(place, state.state(), policy)?
            };
            if present {
                placed = placed.saturating_add(1);
            }
        }
        if placed < live {
            return Err(TimedStop::UnplacedElement { live, placed });
        }
        Ok(layout)
    }

    /// Whether a step of the model may carry a clock between slots
    /// ([`GuardedStep::carries`]): a step writes a clock collection whole
    /// (FR-230 "Collection-valued writes"), or a clock lies below a set,
    /// ordered set or bag slot of elements with data, which a step matches by equal data
    /// wherever they land (FR-120-AC-26). The refinement zone checker has
    /// not yet mapped these carried clock places.
    #[implements("FR-230-AC-78")]
    pub fn carries_clocks(&self) -> bool {
        if self.has_nested_banks() {
            return true;
        }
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
    pub fn source(&self) -> &'s CheckedTimeSourceRef {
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
    /// ascending slot order. An open nested path uses one bank per object
    /// and field, resolved in live tuple order at each state.
    pub fn places(&self) -> &[ClockPlace] {
        &self.places
    }

    /// FSpec FR-430 "Reductions over a dense-time subject": the image of
    /// each clock place under `permutation`, in place order. The place of
    /// clock `c` at slots `s` on the object held under key `k` maps to the
    /// place of `c` at the same slots on the object held under the mapped
    /// key. Returns `None` if the populations disagree on the mapped key
    /// or the mapped object has no corresponding place.
    #[implements("FR-230-AC-78")]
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
                        && other.bank.map(|(_, rank)| rank) == place.bank.map(|(_, rank)| rank)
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
    #[implements("FR-230-AC-78")]
    fn bits_follow(
        &self,
        vector: &super::frames::EnabledVector,
        instance: &[(usize, usize)],
        pre: &ModelSimState,
        post: &ModelSimState,
        policy: &dyn KeyPolicy,
    ) -> Result<bool, ExpansionFailure> {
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
        if !self.presences_hold_in(post, &vector.receiver, required, policy)? {
            return Ok(false);
        }
        for (index, place) in self.places.iter().enumerate() {
            visit(Some(policy))?;
            // An `Option<Clock>` place, or a union case's clock outside
            // collections: guarded by its presence.
            // An element of a `Sequence<Option<Clock>>` follows once the
            // step's resets are known ([`Self::slot_bits_follow`]).
            let guarded = place.bank.is_none()
                && place.slots.is_empty()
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
                continue;
            }
            if place.stored(pre).is_none() || place.stored(post).is_none() {
                continue;
            }
            let (before, after) = (
                self.live_in_policy(place, pre.state(), policy)?,
                self.live_in_policy(place, post.state(), policy)?,
            );
            let receiver = place.holds(&vector.receiver);
            if receiver && dropped.contains(&place.clock) {
                if after {
                    return Ok(false);
                }
                continue;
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
            let follows = if union {
                !after || written || before
            } else {
                after == (written || before)
            };
            if !follows {
                return Ok(false);
            }
        }
        Ok(true)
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
        ctx: &EvalContext<'_>,
    ) -> Result<PlacePresences, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        scope.finish_key(self.place_presences_in(state, &scope))
    }

    /// The presence at `state` of every guarded place outside collections
    /// a predicate names `r.f` or `r.f.c`, by object, field and union case:
    /// what `present(r.f)` of another object reads (FR-230 "Presence is
    /// derived"), admitted under `scope`.
    #[implements("FR-204-AC-45", "FR-230-AC-78")]
    fn place_presences_in(
        &self,
        state: &ModelState,
        scope: &dyn KeyPolicy,
    ) -> Result<PlacePresences, ExpansionFailure> {
        let policy = Some(scope);
        visit(policy)?;
        let mut slots = std::collections::BTreeMap::new();
        for holder in &self.holders {
            visit(policy)?;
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
                .map(|value| &**value)
            else {
                continue;
            };
            let mut present = Vec::new();
            reserve(policy, &mut present, bits.elements().len())?;
            for bit in bits.elements() {
                visit(policy)?;
                present.push(matches!(bit, filament_exact::Value::Boolean(true)));
            }
            super::key_budget::admit_reference_copy(&holder.object, policy)?;
            let name = text_copy(name, policy)?;
            map_entry::<ClockSlotKey, ClockSlotObservation>(policy, slots.len())?;
            slots.insert(
                ClockSlotKey::Member(holder.object.clone(), name),
                ClockSlotObservation::OptionalBits(present),
            );
        }
        let mut places = std::collections::BTreeMap::new();
        for place in &self.places {
            visit(policy)?;
            if place.bank.is_some() || !place.slots.is_empty() {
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
            super::key_budget::admit_reference_copy(&place.object, policy)?;
            map_entry::<(ObjectReference, String, Option<String>), bool>(policy, places.len())?;
            places.insert(
                (place.object.clone(), name, case),
                self.live_in_policy(place, state, scope)?,
            );
        }
        if let Some(observations) =
            self.system
                .clock_size_observations(state, slots.len(), scope)?
        {
            slots.insert(
                ClockSlotKey::SelectedSizes,
                ClockSlotObservation::Sizes(observations),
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
        policy: &dyn KeyPolicy,
    ) -> Result<bool, ExpansionFailure> {
        let bits =
            |state: &ModelSimState, place: &ClockPlace, field: &DeclarationKey| match &**place
                .stored(state)?
                .fields
                .get(field)?
            {
                filament_exact::Value::Collection(bits) => Some(bits.elements().len()),
                _ => None,
            };
        for (at, place) in self.places.iter().enumerate() {
            visit(Some(policy))?;
            let Some(field) = self
                .model()
                .clock(place.clock)
                .filter(|field| field.presence_bit())
            else {
                continue;
            };
            let [slot] = place.slots[..] else {
                continue;
            };
            let held = |state: &ModelSimState| {
                bits(state, place, field.field()).is_some_and(|len| slot < len)
            };
            if !held(post) {
                continue;
            }
            let after = self.live_in_policy(place, post.state(), policy)?;
            let follows = if writes.contains(&at) {
                after
            } else if held(pre) {
                after == self.live_in_policy(place, pre.state(), policy)?
            } else {
                !after
            };
            if !follows {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether each `Option<Clock>` place of `object` in `presences` is
    /// present at `state` exactly when its entry says so (FR-230 "Presence
    /// bit").
    #[implements("FR-204-AC-45")]
    fn presences_hold_in(
        &self,
        state: &ModelSimState,
        object: &ObjectReference,
        presences: impl IntoIterator<Item = (ClockId, bool)>,
        funded: &dyn KeyPolicy,
    ) -> Result<bool, ExpansionFailure> {
        let policy = Some(funded);
        for (clock, present) in presences {
            visit(policy)?;
            let live = match self
                .place_in(object, clock, policy)?
                .and_then(|at| self.places.get(at))
            {
                Some(place) => self.live_in_policy(place, state.state(), funded)?,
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
        policy: &dyn KeyPolicy,
    ) -> Result<bool, ExpansionFailure> {
        for (clock, binding, present) in presences {
            visit(Some(policy))?;
            let ClockSlotRef::Held(slot) = binding.slot() else {
                return Ok(false);
            };
            let live = match self
                .place_at(object, *clock, &[slot])
                .and_then(|place| self.places.get(place))
            {
                Some(place) => self.live_in_policy(place, state.state(), policy)?,
                None => false,
            };
            if live != *present {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The place of `clock` on `object`, `None` for a clock in a collection,
    /// which has one place for each slot.
    pub fn place(&self, object: &ObjectReference, clock: ClockId) -> Option<usize> {
        self.place_in(object, clock, None)
            .expect("unqualified place lookup has no admission refusal")
    }

    #[implements("FR-204-AC-45", "FR-230-AC-78")]
    fn place_in(
        &self,
        object: &ObjectReference,
        clock: ClockId,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Option<usize>, ExpansionFailure> {
        for (at, place) in self.places.iter().enumerate() {
            visit(policy)?;
            if place.bank.is_none()
                && place.clock == clock
                && place.slots.is_empty()
                && place.holds(object)
            {
                return Ok(Some(at));
            }
        }
        Ok(None)
    }

    /// The place of `clock` on `object` at the slots `slots`, one for each
    /// collection on the clock's path.
    #[implements("FR-230-AC-78")]
    fn place_at(&self, object: &ObjectReference, clock: ClockId, slots: &[u64]) -> Option<usize> {
        self.places.iter().position(|place| {
            place.clock == clock
                && place.bank.is_none()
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
    ///
    /// # Errors
    ///
    /// The route's stop while reading the path's components under `ctx`.
    pub fn live(
        &self,
        place: &ClockPlace,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        initial_nested::funded(ctx, |policy| {
            self.live_in_policy(place, state.state(), policy)
        })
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
        ctx: &EvalContext<'_>,
    ) -> Result<bool, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        scope.finish_key(self.live_in_policy(place, state.state(), &scope))
    }

    #[implements("FR-204-AC-45", "FR-230-AC-78")]
    fn live_in_policy(
        &self,
        place: &ClockPlace,
        state: &ModelState,
        funded: &dyn KeyPolicy,
    ) -> Result<bool, ExpansionFailure> {
        let policy = Some(funded);
        visit(policy)?;
        if let Some((_, rank)) = place.bank {
            let mut remaining = rank;
            let mut found = false;
            self.nested_slots(place, state, funded, |_| {
                found = remaining == 0;
                remaining = remaining.saturating_sub(1);
                Ok(!found)
            })?;
            return Ok(found);
        }
        let Some(stored) = place
            .stored_in_policy(state, policy)?
            .filter(|stored| self.owner_type_matches(&place.object, stored))
        else {
            return Ok(false);
        };
        let Some(field) = self.model.and_then(|model| model.clock(place.clock)) else {
            return Ok(false);
        };
        if let Some(shape) = self
            .system
            .selected_record_clock_shape(field, stored, policy)?
        {
            return super::clock_size::held_clock_at(shape, &place.slots, policy);
        }
        if let Some(map) = self.system.selected_clock_map(field, stored, policy)? {
            let [coordinate] = place.slots.as_slice() else {
                return Ok(false);
            };
            // A coordinate addresses a held typed entry. It never supplies
            // the key of a Map or makes an absent key live.
            visit(policy)?;
            return Ok(map
                .entries()
                .get(*coordinate)
                .is_some_and(|(_key, occupancy)| {
                    matches!(occupancy, filament_exact::Value::Boolean(true))
                }));
        }
        // An `Option<Clock>` place is live while its presence bit is set
        // (FR-230 "Presence bit").
        if field.presence_bit() && place.slots.is_empty() {
            return Ok(matches!(
                stored.fields.get(field.field()).map(|value| &**value),
                Some(filament_exact::Value::Boolean(true))
            ));
        }
        let mut guarded = false;
        for step in field.path() {
            visit(policy)?;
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
            visit(policy)?;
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
            visit(policy)?;
            if declared.name == *first {
                selected = stored.fields.get(&declared.key).map(|value| &**value);
                break;
            }
        }
        let Some(mut value) = selected else {
            return Ok(false);
        };
        for step in steps {
            visit(policy)?;
            let next = match step {
                ClockPlaceStep::Field(name) => component(&typing, value, name, funded)?,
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
                        let slot = u64::try_from(*slot)
                            .map_err(|_| funded.fail(super::ModelKeyError::SizeOverflow))?;
                        let slot = Integer::from(slot);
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
    pub fn initial(&self, ctx: &EvalContext<'_>) -> Result<Vec<TimedState>, ExpansionFailure> {
        self.initial_in_scope(None, ctx)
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
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<TimedState>, super::ModelKeyExpansionError> {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        scope.finish(self.initial_in_scope(Some(&scope), ctx))
    }

    #[implements("FR-204-AC-45", "FR-230-AC-48", "FR-230-AC-78")]
    fn initial_in_scope(
        &self,
        policy: Option<&dyn super::key_budget::KeyPolicy>,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<TimedState>, ExpansionFailure> {
        if !self.free_delay && !self.system.nested_counts.is_empty() {
            return self.collect_nested(policy, ctx);
        }
        let initial = self.system.initial_states(ctx)?;
        let mut result = Vec::new();
        let stopped = ExpansionFailure::from_stop;
        if self.free_delay {
            let none =
                ClockValuation::new(Vec::new(), ctx.bounds(), ctx.builder()).map_err(stopped)?;
            for state in initial {
                if let Some(policy) = policy {
                    policy.poll()?;
                }
                super::key_budget::admit_state_clone(state, policy)?;
                super::key_budget::reserve(policy, &mut result, 1)?;
                result.push(TimedState::new(state.clone(), none.clone()));
            }
            return Ok(result);
        }
        if let Some(policy) = policy {
            policy.poll()?;
        }
        let numbers = Numbers::of(ctx);
        let zero = ClockValuation::from_fn(self.places.len(), ctx.bounds(), ctx.builder(), |_| {
            numbers.zero()
        })
        .map_err(stopped)?;
        let mut discrete: Vec<(u64, ModelSimState)> = Vec::new();
        let mut fallback = None;
        let funded = policy_or(policy, &mut fallback, ctx);
        for state in initial {
            if let Some(policy) = policy {
                policy.poll()?;
            }
            let states = self.unbounded_counts_in_scope(state, funded)?;
            super::key_budget::reserve(policy, &mut discrete, states.len())?;
            discrete.extend(states);
        }
        if let Some(policy) = policy {
            super::key_budget::sort(policy, &mut discrete, |left, right| {
                policy.poll()?;
                Ok(left.0.cmp(&right.0))
            })?;
        } else {
            discrete.sort_by_key(|(added, _)| *added);
        }
        for (_, discrete) in discrete {
            if let Some(policy) = policy {
                policy.poll()?;
            }
            super::key_budget::reserve(policy, &mut result, 1)?;
            result.push(TimedState::new(discrete, zero.clone()));
        }
        Ok(result)
    }

    /// Every initial pure-clock count and the original one-past-max sentinel.
    #[implements("FR-204-AC-45", "FR-230-AC-48")]
    #[implements("FR-226-AC-9")]
    fn unbounded_counts_in_scope(
        &self,
        state: &ModelSimState,
        funded: &dyn KeyPolicy,
    ) -> Result<Vec<(u64, ModelSimState)>, ExpansionFailure> {
        let policy = Some(funded);
        let mut holders = Vec::<(&DeclarationKey, &str, &DeclarationKey, u64)>::new();
        if !self.free_delay {
            for (type_key, field, min, max) in &self.system.clock_counts {
                if let Some(policy) = policy {
                    policy.poll()?;
                }
                if max.is_some()
                    || super::clock_size::selected_map(&self.system.clock_size_places, &field.key)
                {
                    continue;
                }
                for (population, objects) in &state.state().populations {
                    if let Some(policy) = policy {
                        policy.poll()?;
                    }
                    for (key, object) in objects.iter() {
                        if let Some(policy) = policy {
                            policy.poll()?;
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
                policy.poll()?;
            }
            let distributions = distributions_in_scope(total, holders.len(), policy)?;
            let mut level = Vec::new();
            for added in &distributions {
                super::key_budget::admit_state_clone(state, policy)?;
                let mut next = state.clone();
                for ((population, key, field, min), extra) in holders.iter().zip(added) {
                    if let Some(policy) = policy {
                        policy.poll()?;
                    }
                    let count = Integer::from(min.saturating_add(*extra));
                    super::key_budget::admit_object_mut(&next, population, key, field, policy)?;
                    if let Some(policy) = policy {
                        let bytes = field.package.len().saturating_add(field.node.len());
                        policy.poll()?;
                        policy.admit(bytes)?;
                    }
                    next.write_field(
                        population,
                        key,
                        field,
                        Some(
                            StorageBox::admitted(
                                filament_exact::Value::Integer(count),
                                funded.bounds(),
                                funded.storage(),
                            )
                            .map_err(|stop| funded.fail(super::ModelKeyError::from(stop)))?,
                        ),
                    );
                }
                super::key_budget::reserve(policy, &mut level, 1)?;
                level.push(next);
            }
            let Some(first) = level.first() else {
                break;
            };
            if let Some(policy) = policy {
                policy.poll()?;
            }
            if self.count_live(first, funded, false)? > self.max_clocks.get() {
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
        &self,
        reading: PredicateReading,
        object: Option<&ObjectReference>,
        site: &dyn Fn() -> Result<TimedSite, ExpansionFailure>,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<bool, TimedStop> {
        match reading {
            PredicateReading::True => Ok(true),
            PredicateReading::False => Ok(false),
            PredicateReading::Undefined { cause, .. } if absent(&cause) => Ok(false),
            PredicateReading::Undefined { cause, location } => {
                if let Some(object) = object {
                    super::key_budget::admit_reference_copy(object, policy)?;
                }
                local_admission::admit(policy, size_of::<UndecidedReading>())?;
                Err(TimedStop::undecided_at(
                    site()?,
                    object.cloned(),
                    cause,
                    location,
                ))
            }
            PredicateReading::Refused(original) if self.retain_plan_predicate_stops => {
                Err(TimedStop::PredicateReadingRefused(original))
            }
            PredicateReading::Refused(_) => {
                if let Some(object) = object {
                    super::key_budget::admit_reference_copy(object, policy)?;
                }
                local_admission::admit(policy, size_of::<UndecidedReading>())?;
                Err(TimedStop::undecided(site()?, object.cloned(), None))
            }
        }
    }

    #[implements("FR-1012-AC-19")]
    fn read_predicates(
        &self,
        state: &ModelSimState,
        bound: &[(&CheckedTimedPredicate, Option<&ObjectReference>, Vec<Value>)],
        policy: Option<&dyn KeyPolicy>,
        inspect: impl Fn(
            PredicateReading,
            Option<&ObjectReference>,
        ) -> Result<PredicateReading, TimedStop>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<PredicateReading>, TimedStop> {
        let mut fallback = None;
        let scope = policy_or(policy, &mut fallback, ctx);
        let presence = self.place_presences_in(state.state(), scope)?;
        if self.retain_plan_predicate_stops {
            self.system
                .plan_predicates_with_in(state, bound, presence, policy, inspect, ctx)
        } else {
            self.system
                .state_predicates_with_in(state, bound, presence, policy, ctx)
        }
    }

    /// The predicate at `state` about each held object of `context`, in universe order.
    #[implements("FR-204-AC-45")]
    fn about(
        &self,
        state: &ModelSimState,
        predicate: &CheckedTimedPredicate,
        context: &EffectiveId,
        site: &dyn Fn() -> Result<TimedSite, ExpansionFailure>,
        policy: Option<&dyn KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(ObjectReference, bool)>, TimedStop> {
        let mut present = Vec::new();
        for object in self.objects.get(context).into_iter().flatten() {
            visit(policy)?;
            if self
                .stored(state, object, ctx)?
                .is_some_and(|stored| self.owner_type_matches(object, stored))
            {
                reserve(policy, &mut present, 1)?;
                present.push(object);
            }
        }
        let mut bound = Vec::new();
        reserve(policy, &mut bound, present.len())?;
        for &object in &present {
            visit(policy)?;
            bound.push((predicate, Some(object), Vec::new()));
        }
        let readings = self.read_predicates(
            state,
            &bound,
            policy,
            |reading, object| match reading {
                PredicateReading::Undefined { ref cause, .. } if !absent(cause) => self
                    .truth(reading, object, site, policy)
                    .map(|_| PredicateReading::False),
                other => Ok(other),
            },
            ctx,
        )?;
        let mut result = Vec::new();
        reserve(policy, &mut result, present.len())?;
        for (object, reading) in present.into_iter().zip(readings) {
            visit(policy)?;
            // Preserve predicate refusal precedence over the retained result copy.
            let holds = self.truth(reading, Some(object), site, policy)?;
            super::key_budget::admit_reference_copy(object, policy)?;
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
        site: &dyn Fn() -> Result<TimedSite, ExpansionFailure>,
        policy: Option<&dyn KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        let readings = self.read_predicates(
            state,
            &[(predicate, None, Vec::new())],
            policy,
            |reading, _| Ok(reading),
            ctx,
        )?;
        let [reading] = <[PredicateReading; 1]>::try_from(readings).map_err(|_| stop(BROKEN))?;
        self.truth(reading, None, site, policy)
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
    pub fn invariants(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<PlaceConstraint>, TimedStop> {
        self.invariants_in(state, None, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<PlaceConstraint>, TimedStop>, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        let result = self.invariants_in(state, Some(&scope), ctx);
        scope.settle()?;
        Ok(result)
    }

    #[implements("FR-204-AC-45")]
    fn invariants_in(
        &self,
        state: &ModelSimState,
        policy: Option<&dyn KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<PlaceConstraint>, TimedStop> {
        visit(policy)?;
        if self.free_delay {
            return Ok(Vec::new());
        }
        let mut fallback = None;
        let funded = policy_or(policy, &mut fallback, ctx);
        let mut bounds = Vec::new();
        for invariant in self.model.into_iter().flat_map(|model| model.invariants()) {
            visit(policy)?;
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
                ctx,
            )?;
            for object in holding {
                visit(policy)?;
                self.over(&object, invariant.bounds(), state, funded, |bound| {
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
    pub fn broken_invariant(
        &self,
        state: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<String>, TimedStop> {
        if self.free_delay {
            return Ok(None);
        }
        let funded = super::key_budget::KeyScope::new(Default::default(), ctx);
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
                ctx,
            )?;
            for object in holding {
                if !self.over(
                    &object,
                    invariant.bounds(),
                    &state.discrete,
                    &funded,
                    |bound| {
                        bound
                            .holds(&state.clocks, ctx.bounds(), ctx.builder())
                            .map_err(ExpansionFailure::from_stop)
                    },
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
        site: &dyn Fn() -> Result<TimedSite, ExpansionFailure>,
        policy: Option<&dyn KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ObjectReference>, TimedStop> {
        let holding = self.holding(state, alternatives, context, site, policy, ctx)?;
        if holding.at_state {
            let objects = self.objects.get(context).map_or(&[][..], Vec::as_slice);
            let mut result = Vec::new();
            reserve(policy, &mut result, objects.len())?;
            for object in objects {
                visit(policy)?;
                super::key_budget::admit_reference_copy(object, policy)?;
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
        site: &dyn Fn() -> Result<TimedSite, ExpansionFailure>,
        policy: Option<&dyn KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Holding, TimedStop> {
        let mut holding = Vec::new();
        let mut fallback = None;
        let funded = policy_or(policy, &mut fallback, ctx);
        let mut at_state = false;
        for alternative in alternatives {
            visit(policy)?;
            let predicate = alternative.predicate();
            if alternative.presences().is_empty() && !predicate.reads_self() {
                at_state = at_state || self.at_state(state, predicate, site, policy, ctx)?;
                continue;
            }
            for (object, holds) in self.about(state, predicate, context, site, policy, ctx)? {
                visit(policy)?;
                let mut present = false;
                if holds {
                    for held in &holding {
                        visit(policy)?;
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
                        funded,
                    )?
                {
                    reserve(policy, &mut holding, 1)?;
                    holding.push(object);
                }
            }
        }
        let objects = self.objects.get(context).map_or(&[][..], Vec::as_slice);
        if let Some(policy) = policy {
            let position = |object: &ObjectReference| -> Result<Option<usize>, ExpansionFailure> {
                for (at, held) in objects.iter().enumerate() {
                    policy.poll()?;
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
    #[implements("FR-204-AC-45", "FR-230-AC-78")]
    fn over(
        &self,
        object: &ObjectReference,
        constraints: &[CheckedClockConstraint],
        state: &ModelSimState,
        funded: &dyn KeyPolicy,
        mut receive: impl FnMut(PlaceConstraint) -> Result<bool, ExpansionFailure>,
    ) -> Result<bool, ExpansionFailure> {
        let policy = Some(funded);
        let layout = self.layout(state, funded)?;
        for constraint in constraints {
            visit(policy)?;
            let mut every_slot = !constraint.slots().is_empty();
            for slot in constraint.slots() {
                visit(policy)?;
                if *slot != ClockSlotRef::Family {
                    every_slot = false;
                    break;
                }
            }
            for (place, held) in self.places.iter().enumerate() {
                visit(policy)?;
                let Some(tuple) = layout.slots(held) else {
                    continue;
                };
                if held.clock == constraint.clock()
                    && held.holds(object)
                    && if every_slot {
                        tuple.len() == constraint.slots().len()
                    } else if held.is_nested_bank() {
                        tuple.len() == constraint.slots().len()
                            && tuple
                                .iter()
                                .zip(constraint.slots())
                                .all(|(at, wanted)| match wanted {
                                    ClockSlotRef::Family => true,
                                    ClockSlotRef::Held(slot) => u64::try_from(*at) == Ok(*slot),
                                })
                    } else {
                        tuple.is_empty()
                    }
                    && (held.is_nested_bank()
                        || self.live_in_policy(held, state.state(), funded)?)
                {
                    let bound = super::key_budget::copy_rational(constraint.bound(), policy)?;
                    if !receive(PlaceConstraint::new(place, constraint.op(), bound))? {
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
    pub fn is_urgent(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        self.is_urgent_in(state, None, None, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        self.is_urgent_in(state, Some(steps), None, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<bool, TimedStop>, super::ModelKeyError> {
        self.is_urgent_with_budget_in(state, Some(steps), identity, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<bool, TimedStop>, super::ModelKeyError> {
        self.is_urgent_with_budget_in(state, None, identity, ctx)
    }

    #[implements("FR-204-AC-45")]
    fn is_urgent_with_budget_in(
        &self,
        state: &ModelSimState,
        steps: Option<&[GuardedStep]>,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<bool, TimedStop>, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        let result = self.is_urgent_in(state, steps, Some(&scope), ctx);
        scope.settle()?;
        Ok(result)
    }

    #[implements("FR-204-AC-45", "FR-231-AC-2")]
    #[implements("FR-230-AC-78")]
    fn is_urgent_in(
        &self,
        state: &ModelSimState,
        steps: Option<&[GuardedStep]>,
        policy: Option<&dyn KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        visit(policy)?;
        if self.free_delay {
            return Ok(false);
        }
        for urgency in self.model.into_iter().flat_map(|model| model.urgency()) {
            visit(policy)?;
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
                    ctx,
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
                        self.within_max_clocks(state, policy)?;
                        self.compute_guarded_expansion(state, None, Some(policy), ctx)?
                    }
                    None => self.guarded_expansion(state, ctx)?,
                };
                if let Some(finding) = expansion.refused {
                    return Err(self.refused_stop(finding));
                }
                &expansion.steps
            }
        };
        for step in steps {
            visit(policy)?;
            if !step.parts.is_empty() {
                for urgent in &self.urgent_operations {
                    visit(policy)?;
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
    pub fn is_quiescent(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        self.is_quiescent_in(state, None, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<bool, TimedStop>, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        let result = self.is_quiescent_in(state, Some(&scope), ctx);
        scope.settle()?;
        Ok(result)
    }

    #[implements("FR-204-AC-45")]
    fn is_quiescent_in(
        &self,
        state: &ModelSimState,
        policy: Option<&dyn KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        Ok(self.invariants_in(state, policy, ctx)?.is_empty()
            && !self.is_urgent_in(state, None, policy, ctx)?)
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
    pub fn guarded_steps(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<GuardedStep>, TimedStop> {
        let expansion = self.guarded_expansion(state, ctx)?;
        self.decided_guarded_steps(expansion, ctx)
    }

    fn decided_guarded_steps(
        &self,
        expansion: GuardedSteps,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<GuardedStep>, TimedStop> {
        let GuardedSteps {
            steps,
            undefined,
            refused,
        } = expansion;
        match undefined {
            Some(finding) => Err(self.undefined_stop(finding, ctx)),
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<GuardedStep>, TimedStop>, super::ModelKeyError> {
        Ok(self
            .guarded_expansion_with_budget(state, identity, ctx)?
            .and_then(|steps| self.decided_guarded_steps(steps, ctx)))
    }

    /// Complete guarded expansion with original caller admission, retaining
    /// both undefined and refused findings for source-completeness checks.
    ///
    /// # Errors
    /// Identity admission, cancellation and the original timed expansion stop.
    #[implements("FR-852-AC-9", "FR-852-AC-13", "FR-204-AC-45", "FR-230-AC-78")]
    pub fn guarded_expansion_with_budget(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<GuardedSteps, TimedStop>, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        let expansion = self
            .within_max_clocks(state, &scope)
            .and_then(|_| self.compute_guarded_expansion(state, None, Some(&scope), ctx));
        scope.settle()?;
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(GuardedStep, TimedState)>, TimedStop> {
        let guarded = self.guarded_steps_for_candidate(
            state.discrete(),
            invocation,
            receiver,
            arguments,
            post,
            ctx,
        )?;
        self.steps_over(guarded, state, None, ctx)
    }

    /// Apply an already derived candidate's guard and reset data at `state`.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
    pub fn steps_over_candidates(
        &self,
        candidates: Vec<GuardedStep>,
        state: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(GuardedStep, TimedState)>, TimedStop> {
        self.steps_over(candidates, state, None, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<bool, TimedStop>, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        let result = self
            .clock_post(step, state, Some(&scope), ctx)
            .map(|clocks| clocks.is_some());
        scope.settle()?;
        Ok(result)
    }

    /// The stop an undefined finding of an expansion is. A contract
    /// conjunction with no value is an `Undecided` reading naming the
    /// clause, the cause and the guarded transition (the one definition
    /// every route reads); any other undefined finding is
    /// [`TimedStop::Undefined`].
    #[must_use]
    pub fn undefined_stop(&self, finding: super::ModelFinding, ctx: &EvalContext<'_>) -> TimedStop {
        match finding.undefined_contract() {
            Some(contract) => {
                let location = match self.system.state_clause_locus(&contract.clause, ctx) {
                    Ok(location) => location,
                    Err(stop) => return stop.into(),
                };
                TimedStop::Undecided(Box::new(UndecidedReading {
                    site: TimedSite::Guard {
                        clause: contract.clause.clone(),
                    },
                    object: None,
                    cause: Some(contract.cause),
                    transition: contract.guard_of,
                    location,
                }))
            }
            None => TimedStop::Undefined(Box::new(finding)),
        }
    }

    /// The undecided stop for a refused expansion finding (ADR-018 V-6).
    #[must_use]
    #[implements("FR-1012-AC-19")]
    pub fn refused_stop(&self, finding: super::ModelFinding) -> TimedStop {
        if let Some(original) = self
            .retain_plan_predicate_stops
            .then(|| finding.retained_refused_evaluation())
            .flatten()
        {
            return TimedStop::PredicateReadingRefused(original);
        }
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
    #[implements("FR-230-AC-78")]
    pub fn actions(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        Result<Vec<super::probabilistic::Action>, super::probabilistic::UndecidedSuccessor>,
        ExpansionFailure,
    > {
        let scope = super::key_budget::KeyScope::new(Default::default(), ctx);
        let post_presence = |candidate: &ModelState| self.place_presences_in(candidate, &scope);
        let selectors = self.selectors_at(state, None, ctx)?;
        self.system
            .actions_with_timed_context(state, &post_presence, &selectors, None, ctx)
    }

    /// Timed concrete actions with cumulative admission for raw state keys.
    ///
    /// # Errors
    /// Identity admission and ordinary expansion stops remain distinct.
    #[implements("FR-187-AC-1", "FR-187-AC-2", "FR-204-AC-43", "FR-203-AC-29")]
    #[implements("FR-230-AC-78")]
    pub fn actions_with_budget(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        Result<Vec<super::probabilistic::Action>, super::probabilistic::UndecidedSuccessor>,
        super::ModelKeyExpansionError,
    > {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        let post_presence = |candidate: &ModelState| self.place_presences_in(candidate, &scope);
        let selectors = scope.finish(self.selectors_at(state, Some(&scope), ctx))?;
        scope.finish(self.system.actions_with_timed_context(
            state,
            &post_presence,
            &selectors,
            Some(&scope),
            ctx,
        ))
    }

    /// Actions with their original expansion findings under the same caller
    /// admission. Source-inclusion checks retain incomplete evaluations even
    /// when ordinary action conversion cannot decide a successor.
    ///
    /// # Errors
    /// Original raw identity/admission/cancellation and expansion refusals.
    #[implements("FR-187-AC-8", "FR-204-AC-45")]
    #[implements("FR-230-AC-78")]
    pub fn actions_with_budget_and_findings(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        (
            Option<Vec<super::probabilistic::Action>>,
            Vec<super::ModelFinding>,
        ),
        super::ModelKeyExpansionError,
    > {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        let post_presence = |candidate: &ModelState| self.place_presences_in(candidate, &scope);
        let selectors = scope.finish(self.selectors_at(state, Some(&scope), ctx))?;
        scope.finish(self.system.actions_with_timed_context_and_findings(
            state,
            &post_presence,
            &selectors,
            Some(&scope),
            ctx,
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
    #[implements("FR-226-AC-9", "FR-230-AC-78")]
    pub fn guarded_expansion(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<GuardedSteps, TimedStop> {
        self.within_max_clocks(
            state,
            &super::key_budget::KeyScope::new(Default::default(), ctx),
        )?;
        // A probability worker expands every source itself (FR-191-AC-8).
        let Some(memo) = self
            .task_guarded
            .as_ref()
            .filter(|_| !self.system.is_probability_worker())
        else {
            return self.compute_guarded_expansion(state, None, None, ctx);
        };
        self.poll_source_cancel(ctx)?;
        let Some((key, _)) = self.system.optional_source_key(state, ctx)? else {
            return self.compute_guarded_expansion(state, None, None, ctx);
        };
        if let Some(found) = memo.find(key, state.anchor(), state) {
            let mut budget = self.system.budget();
            for _ in 0..found.candidates {
                budget.charge(ctx)?;
            }
            return Ok(found.steps.clone());
        }
        let candidates = std::cell::Cell::new(0);
        let steps = self.compute_guarded_expansion(state, Some(&candidates), None, ctx)?;
        if steps.undefined.is_none() && steps.refused.is_none() {
            memo.retain(self.system, key, state, &steps, candidates.get(), ctx)?;
        }
        Ok(steps)
    }

    #[implements("FR-249-AC-8")]
    pub(super) fn with_task_source_memo(mut self) -> Self {
        self.task_guarded = Some(guarded_memo::GuardedMemo::default());
        self
    }

    /// Observe the route's cancellation, which a memo hit would otherwise
    /// skip.
    #[implements("FR-281-AC-12")]
    fn poll_source_cancel(&self, ctx: &EvalContext<'_>) -> Result<(), TimedStop> {
        super::walk::poll(ctx).map_err(TimedStop::Expansion)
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
    pub fn task_source_cached_candidates(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<u64>, crate::simulation::StateKeyError> {
        let key = self.system.canonical_state_key_ref(state, ctx)?;
        Ok(self
            .task_guarded
            .as_ref()
            .and_then(|memo| memo.find(key, state.anchor(), state))
            .map(|entry| entry.candidates))
    }

    /// Rebuild one admitted native invocation's guard and reset metadata.
    #[implements("FR-231-AC-5", "FR-230-AC-78")]
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
    pub fn guarded_steps_for_candidate(
        &self,
        state: &ModelSimState,
        invocation: &ModelTransition,
        receiver: &ObjectReference,
        arguments: &[Value],
        post: &ModelSimState,
        ctx: &mut EvalContext<'_>,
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
                .map(|((name, _), value)| {
                    Ok((
                        name.clone(),
                        value.checked_copy(ctx.bounds(), ctx.builder())?,
                    ))
                })
                .collect::<Result<_, Stop>>()?,
            successors: 0..1,
        };
        let scope = super::key_budget::KeyScope::new(Default::default(), ctx);
        let before = self.within_max_clocks(state, &scope)?;
        let after = self.within_max_clocks(post, &scope)?;
        let mut steps = Vec::new();
        for instance in self.instances(&vector, state, &before, &scope)? {
            if let Some(step) = self.guarded_step_for_candidate(
                TimedCandidateInput {
                    vector: &vector,
                    instance: &instance,
                },
                TimedTransitionStates { state, post },
                invocation,
                (&before, &after),
                &scope,
                ctx,
            )? {
                steps.push(step);
            }
        }
        Ok(steps)
    }

    /// Derive one admitted transition's timed guard, reset, carry and task
    /// metadata. Both full expansions and candidate replay use this path.
    #[implements("FR-231-AC-5", "FR-230-AC-78")]
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
    fn guarded_step_for_candidate(
        &self,
        candidate: TimedCandidateInput<'_, '_>,
        states: TimedTransitionStates<'_, '_>,
        transition: &ModelTransition,
        (before, after): (&Layout, &Layout),
        funded: &dyn KeyPolicy,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<GuardedStep>, TimedStop> {
        let TimedCandidateInput { vector, instance } = candidate;
        let TimedTransitionStates { state, post } = states;
        let policy = Some(funded);
        if !self.bits_follow(vector, instance, state, post, funded)? {
            return Ok(None);
        }
        let transition = self
            .instance_transition(transition, instance, before)
            .ok_or_else(|| stop(BROKEN))?;
        let task_releases = self.task_releases_for(transition.operation(), ctx)?;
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
                if !self.presences_hold_in(
                    state,
                    &vector.receiver,
                    part.presences().iter().copied(),
                    funded,
                )? || !self.element_presences_hold(
                    state,
                    &vector.receiver,
                    part.element_presences(),
                    funded,
                )? {
                    continue;
                }
                let site = || TimedSite::Guard {
                    clause: guard.clause().to_owned(),
                };
                if self.guard_predicate(
                    GuardReadContext { state, vector },
                    part,
                    None,
                    &site,
                    policy,
                    ctx,
                )? {
                    let Some(base) = self.bound(
                        state,
                        &vector.receiver,
                        part.clocks(),
                        instance,
                        before,
                        ctx,
                    )?
                    else {
                        continue;
                    };
                    clause_parts.extend(self.instantiated(
                        GuardReadContext { state, vector },
                        part.families(),
                        base,
                        before,
                        (&site, policy),
                        ctx,
                    )?);
                }
            }
            parts = conjoined(&parts, &clause_parts, ctx)?;
        }

        let mut resets = Vec::new();
        let mut carries = self.written(
            &vector.receiver,
            post,
            &mut resets,
            (before, after),
            policy,
            ctx,
        )?;
        let (whole, unwritten) = (resets.len(), {
            self.matched(
                &vector.receiver,
                TimedTransitionStates { state, post },
                (&mut resets, &mut carries),
                (before, after),
                funded,
                ctx,
            )?;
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
                        .and_then(|(_, place)| before.destination(&self.places, *place, after))
                        .filter(|place| {
                            self.places
                                .get(*place)
                                .is_some_and(|held| held.clock == reset.clock())
                        }),
                    None if !reset.slots().is_empty() => {
                        after.find(&self.places, &vector.receiver, reset.clock(), reset.slots())
                    }
                    None => self.place(&vector.receiver, reset.clock()),
                };
                if let Some(place) = place {
                    let value = reset.value().checked_copy(ctx.bounds(), ctx.builder())?;
                    resets.push((place, value));
                }
                continue;
            };
            for slot in 0_u64.. {
                let Some(place) = self.place_at(&vector.receiver, reset.clock(), &[slot]) else {
                    break;
                };
                let Some(element) =
                    self.element(post, &vector.receiver, selection.path(), slot, ctx)?
                else {
                    continue;
                };
                if selection.presence_condition()
                    && !self
                        .places
                        .get(place)
                        .map(|held| self.live_in_policy(held, post.state(), funded))
                        .transpose()?
                        .unwrap_or(false)
                {
                    continue;
                }
                let selected = match selection.predicate() {
                    None => true,
                    Some(predicate) => {
                        let mut values = Vec::new();
                        reserve(policy, &mut values, 1)?;
                        values.push(super::key_budget::copy_value(element, policy)?);
                        self.about_one(
                            post,
                            predicate,
                            (&vector.receiver, values),
                            policy,
                            || TimedSite::Reset {
                                clause: clause.to_owned(),
                            },
                            ctx,
                        )?
                    }
                };
                if selected {
                    let value = reset.value().checked_copy(ctx.bounds(), ctx.builder())?;
                    resets.push((place, value));
                }
            }
        }
        let writes: Vec<usize> = resets[..whole]
            .iter()
            .chain(&resets[unwritten..])
            .map(|(place, _)| *place)
            .collect();
        if !self.slot_bits_follow(state, post, &writes, funded)? {
            return Ok(None);
        }
        for (place, clock) in self.places.iter().enumerate() {
            if clock.is_nested_bank() {
                continue; // Every destination was matched or written by its full tuple.
            }
            if !self.live_in_policy(clock, state.state(), funded)?
                && self.live_in_policy(clock, post.state(), funded)?
                && resets.iter().all(|(reset, _)| *reset != place)
                && carries.iter().all(|(carried, _)| *carried != place)
            {
                resets.push((place, Numbers::of(ctx).zero()?));
            }
        }
        Ok(Some(GuardedStep {
            transition,
            receiver: vector.receiver.clone(),
            operation: vector.operation.clone(),
            post: post.clone(),
            parts: StorageBox::admitted(parts, ctx.bounds(), ctx.builder())?,
            resets: StorageBox::admitted(resets, ctx.bounds(), ctx.builder())?,
            carries,
            guards,
            task_releases,
        }))
    }

    #[implements("FR-231-AC-1", "FR-231-AC-5", "FR-230-AC-78")]
    fn compute_guarded_expansion(
        &self,
        state: &ModelSimState,
        candidates: Option<&std::cell::Cell<u64>>,
        key_policy: Option<&dyn super::key_budget::KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<GuardedSteps, TimedStop> {
        #[cfg(feature = "test-support")]
        if let Some(memo) = &self.task_guarded {
            memo.computed
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        if self.free_delay {
            return self.free_delay_steps(state, candidates, key_policy, ctx);
        }
        // A postcondition's `present(self.v)` reads the candidate's presence
        // bits (FSpec FR-322 `CW-05`).
        let mut fallback = None;
        let scope = policy_or(key_policy, &mut fallback, ctx);
        let post_presence = |candidate: &ModelState| self.place_presences_in(candidate, scope);
        let selectors = self.selectors_at(state, key_policy, ctx)?;
        let (expansion, enabled) = super::walk::expand_enabled_with_context(
            self.system,
            state,
            Some(&post_presence),
            Some(&selectors),
            candidates,
            key_policy,
            ctx,
        )?;
        let undefined = first_undefined(&expansion.findings);
        let refused = first_refused(&expansion.findings);
        let mut steps = Vec::new();
        let before = self.layout(state, scope)?;
        for vector in enabled {
            // Each binding of the operation's `Clock` parameters to places
            // (FR-230 "Operation parameters"): one instance per binding.
            let instances = self.instances(&vector, state, &before, scope)?;
            for position in vector.successors.clone() {
                let Some((transition, post)) = expansion.successors.get(position) else {
                    continue;
                };
                let after = self.within_max_clocks(post, scope)?;
                for instance in &instances {
                    if let Some(step) = self.guarded_step_for_candidate(
                        TimedCandidateInput {
                            vector: &vector,
                            instance,
                        },
                        TimedTransitionStates { state, post },
                        transition,
                        (&before, &after),
                        scope,
                        ctx,
                    )? {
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
            .collect::<Result<Vec<_>, ExpansionFailure>>()?;
        keyed.sort_by(|left, right| left.0.cmp(&right.0));
        let steps = keyed.into_iter().map(|(_, step)| step).collect();
        Ok(GuardedSteps {
            steps,
            undefined,
            refused,
        })
    }

    fn task_releases_for(
        &self,
        operation: &str,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<TaskReleaseBinding>, TimedStop> {
        let mut releases = Vec::new();
        for release in &self.task_releases {
            let identity = declaration_text_with_budget(
                &release.operation,
                self.system.identity_limits(),
                ctx,
            )
            .map_err(|error| match subject_key_stop(error) {
                TimedSubjectRefusal::Construction(stop) => TimedStop::Expansion(stop),
                _ => TimedStop::Expansion(stop(BROKEN)),
            })?;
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<GuardedSteps, TimedStop> {
        let (expansion, enabled) = super::walk::expand_enabled_with_context(
            self.system,
            state,
            None,
            Some(&self.clock_selectors),
            candidates,
            key_policy,
            ctx,
        )?;
        let mut fallback = None;
        let scope = policy_or(key_policy, &mut fallback, ctx);
        let undefined = first_undefined(&expansion.findings);
        let refused = first_refused(&expansion.findings);
        let unguarded = StorageBox::admitted(vec![Vec::new()], ctx.bounds(), ctx.builder())?;
        let no_resets = StorageBox::admitted(Vec::new(), ctx.bounds(), ctx.builder())?;
        let mut steps = Vec::new();
        for vector in enabled {
            for position in vector.successors.clone() {
                let Some((transition, post)) = expansion.successors.get(position) else {
                    continue;
                };
                let layout = Layout::default();
                for instance in self.instances(&vector, state, &layout, scope)? {
                    let Some(transition) = self.instance_transition(transition, &instance, &layout)
                    else {
                        return Err(TimedStop::Expansion(stop(BROKEN)));
                    };
                    steps.push(GuardedStep {
                        transition,
                        receiver: vector.receiver.clone(),
                        operation: vector.operation.clone(),
                        post: post.clone(),
                        parts: unguarded.clone(),
                        resets: no_resets.clone(),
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
            .collect::<Result<Vec<_>, ExpansionFailure>>()?;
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
    #[implements("FR-230-AC-78")]
    fn instances(
        &self,
        vector: &super::frames::EnabledVector,
        state: &ModelSimState,
        layout: &Layout,
        policy: &dyn KeyPolicy,
    ) -> Result<Vec<Vec<(usize, usize)>>, ExpansionFailure> {
        let Some(declaration) = self
            .system
            .operations
            .declared_by(vector.declaring.clone())
            .iter()
            .find(|declared| declared.name() == vector.name)
        else {
            return Ok(vec![Vec::new()]);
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
            let mut places: Vec<usize> = Vec::new();
            for (index, place) in self.places.iter().enumerate() {
                visit(Some(policy))?;
                let in_range = range.is_none_or(|range| {
                    range.range().contains(&place.clock)
                        && (!range.receiver_only().contains(&place.clock)
                            || place.holds(&vector.receiver))
                });
                if !in_range {
                    continue;
                }
                let live = if place.is_nested_bank() {
                    layout.slots(place).is_some()
                } else {
                    self.live_in_policy(place, state.state(), policy)?
                };
                let bound = live
                    || (reset
                        && !place.is_nested_bank()
                        && place
                            .stored(state)
                            .is_some_and(|stored| self.owner_type_matches(&place.object, stored))
                        && place.slots.is_empty()
                        && self
                            .model
                            .and_then(|model| model.clock(place.clock))
                            .is_some_and(|field| field.presence_bit()));
                if bound {
                    reserve(Some(policy), &mut places, 1)?;
                    places.push(index);
                }
            }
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
        Ok(instances)
    }

    /// `transition` with each `Clock` parameter's argument the place
    /// `instance` binds it to: an opaque `clock_place` document naming the
    /// object, the clock field and the slots, which no data value encodes
    /// as. The place arguments follow the data arguments, in declared
    /// order, so a data argument keeps its index among the data parameters
    /// that every reader (hyper step reads, footprints) indexes by.
    #[implements("FR-230-AC-78")]
    fn instance_transition(
        &self,
        transition: &filament_semantic_value::model_transition::ModelTransition,
        instance: &[(usize, usize)],
        layout: &Layout,
    ) -> Option<filament_semantic_value::model_transition::ModelTransition> {
        if instance.is_empty() {
            return Some(transition.clone());
        }
        let mut arguments: Vec<String> = transition.arguments().to_vec();
        let mut bound: Vec<&(usize, usize)> = instance.iter().collect();
        bound.sort();
        for (_, place) in bound {
            let text = self
                .place_enc(*place, layout)?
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
    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14", "FR-230-AC-78")]
    fn place_enc(&self, place: usize, layout: &Layout) -> Option<super::encode::Enc> {
        let place = self.places.get(place)?;
        let field = self.model?.clock(place.clock)?;
        Some(super::encode::clock_place_enc(
            &place.object,
            field.field(),
            field.path(),
            layout.slots(place)?,
        ))
    }

    /// The source clock place's canonical identity, using the same object,
    /// field and resolved slot path as a bound `Clock` argument. The name
    /// comes from the original source context and never from an engine index.
    /// Dynamic banks require [`Self::resolved_clock_place_identities_with_budget`].
    #[implements("FR-230-AC-78")]
    pub fn clock_place_identity(&self, place: usize) -> Option<String> {
        self.place_enc(place, &Layout::default())?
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
    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14", "FR-230-AC-78")]
    pub fn clock_place_identity_bytes_with_budget(
        &self,
        place: usize,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, super::ModelKeyError> {
        ctx.bounds().poll()?;
        let place = self
            .places
            .get(place)
            .filter(|place| !place.is_nested_bank())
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
            ctx,
        )
    }

    /// The ordinary region clock identity from its original declaring field
    /// and receiver, through the caller's existing canonical admission.
    ///
    /// # Errors
    /// Missing original places and the caller's identity, storage, work and
    /// cancellation refusals remain typed.
    #[implements("FR-196-AC-6", "FR-204-AC-45", "FR-230-AC-78")]
    pub fn ordinary_clock_place_identity_bytes_with_budget(
        &self,
        index: usize,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, super::ModelKeyError> {
        if self.bank_start(index).is_some() {
            return Err(super::ModelKeyError::Unsupported(
                "state-dependent clock place",
            ));
        }
        super::encode::bounded::ordinary_clock_place_bytes(self, index, identity, ctx)
    }

    /// Write the source clock identity through the caller's admitted canonical
    /// writer, borrowing its original object, declaration and resolved path.
    ///
    /// # Errors
    /// The writer's resource/encoding refusal, or an absent source clock place.
    #[implements("FR-230-AC-78")]
    pub fn encode_clock_place<S: filament_canonical::Sink + ?Sized>(
        &self,
        place: usize,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let place = self
            .places
            .get(place)
            .filter(|place| !place.is_nested_bank())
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
    #[implements("FR-230-AC-78")]
    fn bound(
        &self,
        state: &ModelSimState,
        receiver: &ObjectReference,
        constraints: &[CheckedClockConstraint],
        instance: &[(usize, usize)],
        layout: &Layout,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Vec<PlaceConstraint>>, ExpansionFailure> {
        let (parameters, own): (Vec<&CheckedClockConstraint>, Vec<&CheckedClockConstraint>) =
            constraints
                .iter()
                .partition(|constraint| constraint.parameter().is_some());
        let mut placed = self.placed(state, receiver, own, layout, ctx)?;
        for constraint in parameters {
            let bound = instance
                .iter()
                .find(|(position, _)| Some(*position) == constraint.parameter())
                .map(|(_, place)| *place);
            let place = match bound.and_then(|place| Some((place, self.places.get(place)?))) {
                Some((place, held)) if held.clock == constraint.clock() => {
                    let live = if held.is_nested_bank() {
                        layout.slots(held).is_some()
                    } else {
                        self.live(held, state, ctx)?
                    };
                    live.then_some(place)
                }
                _ => None,
            };
            // A guard reading the parameter where the instance binds it to an
            // absent place has no part.
            let Some(place) = place else {
                return Ok(None);
            };
            let bound = constraint
                .bound()
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop)?;
            placed.push(PlaceConstraint::new(place, constraint.op(), bound));
        }
        Ok(Some(placed))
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
    /// A broken-invariant [`ExpansionFailure`] when a reference field does not
    /// resolve to a present object of the universe, which FR-120's closure
    /// of a required single reference rules out.
    #[implements("FR-230-AC-78")]
    fn placed<'c>(
        &self,
        state: &ModelSimState,
        receiver: &ObjectReference,
        constraints: impl IntoIterator<Item = &'c CheckedClockConstraint>,
        layout: &Layout,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<PlaceConstraint>, ExpansionFailure> {
        constraints
            .into_iter()
            .map(|constraint| {
                let place = self
                    .holder(state, receiver, constraint.via(), ctx)
                    .map_err(ExpansionFailure::Stopped)?
                    .and_then(|holder| {
                        layout.find(
                            &self.places,
                            &holder,
                            constraint.clock(),
                            &held_slots(constraint)?,
                        )
                    })
                    .filter(|place| {
                        constraint.via().is_empty()
                            || self
                                .places
                                .get(*place)
                                .is_some_and(|held| held.present(state))
                    })
                    .ok_or_else(|| stop(BROKEN))?;
                let bound = constraint
                    .bound()
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map_err(ExpansionFailure::from_stop)?;
                Ok(PlaceConstraint::new(place, constraint.op(), bound))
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
    #[implements("FR-231-AC-5", "FR-230-AC-78")]
    fn instantiated(
        &self,
        context: GuardReadContext<'_, '_>,
        families: &[CheckedClockFamily],
        base: Vec<PlaceConstraint>,
        layout: &Layout,
        (site, policy): (&dyn Fn() -> TimedSite, Option<&dyn KeyPolicy>),
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Vec<PlaceConstraint>>, TimedStop> {
        let GuardReadContext { state, vector } = context;
        let receiver = &vector.receiver;
        let mut alternatives = vec![base];
        let mut fallback = None;
        let funded = policy_or(policy, &mut fallback, ctx);
        let mut budget = super::walk::CandidateCount::new(self.system.limits.max_candidates);
        for family in families {
            let held = self.held(state, receiver, family.path(), ctx)?;
            let mut per_slot = Vec::with_capacity(held);
            for slot in 0..held {
                let slot = u64::try_from(slot).map_err(|_| stop(BROKEN))?;
                let mut enabled = Vec::new();
                for part in family.parts() {
                    if !self.presences_hold_in(
                        state,
                        receiver,
                        part.presences().iter().copied(),
                        funded,
                    )? {
                        continue;
                    }
                    if self.guard_predicate(
                        GuardReadContext { state, vector },
                        part,
                        Some(slot),
                        site,
                        policy,
                        ctx,
                    )? {
                        enabled.push(self.placed_at(
                            state,
                            receiver,
                            part.clocks(),
                            slot,
                            layout,
                            ctx,
                        )?);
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
                    .charge_many(alternatives.len().saturating_mul(option.len()), ctx)
                    .map_err(TimedStop::Expansion)?;
                alternatives = conjoined(&alternatives, &option, ctx)?;
            }
        }
        Ok(alternatives)
    }

    /// How many elements the collection of `object` at `path` holds at
    /// `state`.
    fn held(
        &self,
        state: &ModelSimState,
        object: &ObjectReference,
        path: &[String],
        ctx: &EvalContext<'_>,
    ) -> Result<usize, ExpansionFailure> {
        Ok(self
            .collection(state, object, path, ctx)?
            .map_or(0, |collection| collection.elements().len()))
    }

    /// [`Self::placed`] with each family slot of a constraint read at `slot`.
    #[implements("FR-230-AC-78")]
    fn placed_at(
        &self,
        state: &ModelSimState,
        receiver: &ObjectReference,
        constraints: &[CheckedClockConstraint],
        slot: u64,
        layout: &Layout,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<PlaceConstraint>, ExpansionFailure> {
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
                    .holder(state, receiver, constraint.via(), ctx)
                    .map_err(ExpansionFailure::Stopped)?
                    .and_then(|holder| {
                        layout.find(&self.places, &holder, constraint.clock(), &slots)
                    })
                    .ok_or_else(|| stop(BROKEN))?;
                let bound = constraint
                    .bound()
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map_err(ExpansionFailure::from_stop)?;
                Ok(PlaceConstraint::new(place, constraint.op(), bound))
            })
            .collect()
    }

    /// Source guards retain every data parameter. A package can project out
    /// unused ones. Walk the invocation in declaration order to fill exactly
    /// the retained slots, followed by this part's element bindings. Clock
    /// arguments are resolved separately as places by `bound`.
    #[implements("FR-231-AC-5")]
    fn guard_predicate(
        &self,
        context: GuardReadContext<'_, '_>,
        part: &CheckedClockGuardPart,
        family: Option<u64>,
        site: &dyn Fn() -> TimedSite,
        policy: Option<&dyn KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        let GuardReadContext { state, vector } = context;
        let Some(predicate) = part.data() else {
            return Ok(true);
        };
        let parameters = match predicate.parameters() {
            [(name, _), rest @ ..] if name == "self" => rest,
            parameters => parameters,
        };
        let data_count = parameters
            .len()
            .checked_sub(part.elements().len())
            .ok_or_else(|| stop(BROKEN))?;
        let mut values = Vec::new();
        reserve(policy, &mut values, parameters.len())?;
        let mut arguments = vector.args.iter();
        for (name, _) in &parameters[..data_count] {
            let value = loop {
                let (argument, value) = arguments.next().ok_or_else(|| stop(BROKEN))?;
                let matches = match policy {
                    Some(policy) => policy
                        .compare(argument.as_bytes(), name.as_bytes())?
                        .is_eq(),
                    None => argument == name,
                };
                if matches {
                    break value;
                }
            };
            values.push(super::key_budget::copy_value(value, policy)?);
        }
        for element in part.elements() {
            visit(policy)?;
            let slot = match element.slot() {
                ClockSlotRef::Held(slot) => slot,
                ClockSlotRef::Family => family.ok_or_else(|| stop(BROKEN))?,
            };
            let Some(value) = self.element(state, &vector.receiver, element.path(), slot, ctx)?
            else {
                return Ok(false);
            };
            values.push(super::key_budget::copy_value(value, policy)?);
        }
        self.about_one(
            state,
            predicate,
            (&vector.receiver, values),
            policy,
            site,
            ctx,
        )
    }

    /// The value the collection of `object` at `path` holds at `slot` at
    /// `state`; `None` when it does not hold the slot.
    #[implements("FR-231-AC-5")]
    fn element<'t>(
        &self,
        state: &'t ModelSimState,
        object: &ObjectReference,
        path: &[String],
        slot: u64,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<&'t Value>, ExpansionFailure> {
        let Some(collection) = self.collection(state, object, path, ctx)? else {
            return Ok(None);
        };
        Ok(usize::try_from(slot)
            .ok()
            .and_then(|slot| collection.elements().get(slot)))
    }

    /// The collection `object` holds at `state` at the field path `path`:
    /// its field, or a collection below a record field of it.
    fn collection<'t>(
        &self,
        state: &'t ModelSimState,
        object: &ObjectReference,
        path: &[String],
        ctx: &EvalContext<'_>,
    ) -> Result<Option<&'t filament_exact::CollectionValue>, ExpansionFailure> {
        let Some(first) = path.first() else {
            return Ok(None);
        };
        let Some(stored) = self
            .stored(state, object, ctx)
            .map_err(ExpansionFailure::Stopped)?
        else {
            return Ok(None);
        };
        self.collection_in(stored, first, &path[1..], ctx)
    }

    /// The collection `stored` holds at its field `first` and the record
    /// fields `below` it.
    fn collection_in<'t>(
        &self,
        stored: &'t fsl_semantics::model::state::StateObject,
        first: &str,
        below: &[String],
        ctx: &EvalContext<'_>,
    ) -> Result<Option<&'t filament_exact::CollectionValue>, ExpansionFailure> {
        let Some(fields) = self.system.fields.get(&stored.type_identity) else {
            return Ok(None);
        };
        let Some(field) = fields.iter().find(|field| field.name == first) else {
            return Ok(None);
        };
        let typing = self.system.typing();
        let Some(mut value) = stored.fields.get(&field.key).map(|value| &**value) else {
            return Ok(None);
        };
        for name in below {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let Some(next) = typing
                .component(value, name, ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop)?
            else {
                return Ok(None);
            };
            value = next;
        }
        Ok(match value {
            filament_exact::Value::Collection(collection) => Some(collection),
            _ => None,
        })
    }

    fn owner_type_matches(
        &self,
        object: &ObjectReference,
        stored: &fsl_semantics::model::state::StateObject,
    ) -> bool {
        let Some(conforming) = self.conforming.get(object.object_type()) else {
            return false;
        };
        self.system
            .model
            .type_identity(&stored.type_identity)
            .is_some_and(|actual| conforming.contains(&actual))
    }

    /// The stored object `object` names at `state`: held under its key in
    /// the population whose objects its universe names.
    fn stored<'t>(
        &self,
        state: &'t ModelSimState,
        object: &ObjectReference,
        ctx: &EvalContext<'_>,
    ) -> Result<
        Option<&'t fsl_semantics::model::state::StateObject>,
        fsl_foundation::stop_record::StopRecord,
    > {
        let model = &self.system.model;
        let key = object.object().as_str();
        for objects in state.state().populations.values() {
            let Some(stored) = objects.get(key) else {
                continue;
            };
            let reference = match model.object_reference(
                &stored.type_identity,
                key,
                ctx.bounds(),
                ctx.builder(),
            ) {
                Ok(reference) => reference,
                Err(failure) => match failure.stop_record() {
                    Some(record) => return Err(record),
                    None => continue,
                },
            };
            if reference.universe() == object.universe() {
                return Ok(Some(stored.as_ref()));
            }
        }
        Ok(None)
    }

    /// The object `object` reaches at `state` through the reference fields
    /// `via`, each a required single reference: `object` itself for none.
    fn holder(
        &self,
        state: &ModelSimState,
        object: &ObjectReference,
        via: &[ClockPlaceStep],
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ObjectReference>, fsl_foundation::stop_record::StopRecord> {
        let mut at = object.clone();
        for step in via {
            let ClockPlaceStep::Field(name) = step else {
                return Ok(None);
            };
            let Some(stored) = self.stored(state, &at, ctx)? else {
                return Ok(None);
            };
            let next = self
                .system
                .fields
                .get(&stored.type_identity)
                .and_then(|fields| fields.iter().find(|field| field.name == *name))
                .and_then(|field| stored.fields.get(&field.key));
            match next.map(|value| &**value) {
                Some(filament_exact::Value::Reference(next)) => at = next.clone(),
                _ => return Ok(None),
            }
        }
        Ok(Some(at))
    }

    /// `predicate` at `state` with `self` bound to `object` and the slots
    /// after it to `values`.
    #[implements("FR-231-AC-5")]
    fn about_one(
        &self,
        state: &ModelSimState,
        predicate: &CheckedTimedPredicate,
        (object, values): (&ObjectReference, Vec<Value>),
        policy: Option<&dyn KeyPolicy>,
        site: impl Fn() -> TimedSite,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, TimedStop> {
        let readings = self.read_predicates(
            state,
            &[(predicate, Some(object), values)],
            policy,
            |reading, _| Ok(reading),
            ctx,
        )?;
        let Ok([reading]) = <[PredicateReading; 1]>::try_from(readings) else {
            return Err(TimedStop::undecided(site(), Some(object.clone()), None));
        };
        match reading {
            PredicateReading::True => Ok(true),
            PredicateReading::False => Ok(false),
            PredicateReading::Undefined { cause, location } => Err(TimedStop::undecided_at(
                site(),
                Some(object.clone()),
                cause,
                location,
            )),
            PredicateReading::Refused(original) if self.retain_plan_predicate_stops => {
                Err(TimedStop::PredicateReadingRefused(original))
            }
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<TimedState>, TimedStop> {
        if delay.numerator().is_negative() {
            return Ok(None);
        }
        if delay.is_zero() {
            return Ok(Some(state.clone()));
        }
        if self.tick.is_some() || self.is_urgent(&state.discrete, ctx)? {
            return Ok(None);
        }
        let clocks = state.clocks.delayed(delay, ctx.bounds(), ctx.builder())?;
        let invariants = self.invariants(&state.discrete, ctx)?;
        let admitted = all_hold(&invariants, &clocks, ctx)?;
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
    pub fn steps(
        &self,
        state: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(GuardedStep, TimedState)>, TimedStop> {
        let guarded = self.guarded_steps(&state.discrete, ctx)?;
        self.steps_over(guarded, state, None, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> TimedStepsWithFindings {
        let mut expansion =
            match self.guarded_expansion_with_budget(&state.discrete, identity, ctx)? {
                Ok(expansion) => expansion,
                Err(stop) => return Ok((Err(stop), None)),
            };
        let refused = expansion.refused.take();
        if refused.is_some() {
            return Ok((Ok(None), refused));
        }
        let guarded = match self.decided_guarded_steps(expansion, ctx) {
            Ok(steps) => steps,
            Err(stop) => return Ok((Err(stop), refused)),
        };
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        let result = self.steps_over(guarded, state, Some(&scope), ctx);
        scope.settle()?;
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(GuardedStep, TimedState)>, TimedStop> {
        let expanded = self.guarded_expansion(&state.discrete, ctx)?;
        if let Some(finding) = expanded.refused {
            return Err(self.refused_stop(finding));
        }
        self.steps_over(expanded.steps, state, None, ctx)
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn steps_over(
        &self,
        guarded: Vec<GuardedStep>,
        state: &TimedState,
        policy: Option<&dyn super::key_budget::KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(GuardedStep, TimedState)>, TimedStop> {
        let mut found = Vec::new();
        for step in guarded {
            let Some(clocks) = self.clock_post(&step, state, policy, ctx)? else {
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<ClockValuation>, TimedStop> {
        visit(policy)?;
        if !any_part_holds(&step.parts, &state.clocks, ctx)? {
            return Ok(None);
        }
        let clocks = step
            .reset(&state.clocks, ctx.bounds(), ctx.builder())
            .map_err(TimedStop::from)?;
        let invariants = self.invariants_in(&step.post, policy, ctx)?;
        if !all_hold(&invariants, &clocks, ctx)? {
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
    /// [`fsl_foundation::diagnostic::EncodingRefusal`] when the state has no
    /// canonical encoding within the identity limits.
    #[implements("FR-236-AC-1", "FR-230-AC-78")]
    fn state_key_encoding(
        &self,
        state: &TimedState,
        layout: &Layout,
        live: &[bool],
        ctx: &EvalContext<'_>,
    ) -> Result<super::encode::Enc, Stop> {
        let clocks = self
            .places
            .iter()
            .zip(live)
            .zip(state.clocks.values())
            .filter_map(|((place, live), value)| {
                let slots = layout.slots(place)?;
                live.then_some((place, slots, value))
            })
            .map(|(place, slots, value)| {
                let value = value.checked_copy(ctx.bounds(), ctx.builder())?;
                let (field, path) = self
                    .model
                    .and_then(|model| model.clock(place.clock))
                    .map_or(
                        (super::encode::Enc::Null, super::encode::Enc::Null),
                        |field| {
                            let mut slots = slots.iter();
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
                Ok(super::encode::Enc::tagged(
                    "clock",
                    vec![
                        ("object", super::encode::reference_enc(&place.object)),
                        ("field", field),
                        ("path", path),
                        (
                            "value",
                            super::encode::value_enc(
                                &filament_exact::Value::Rational(value),
                                self.system.typing(),
                            ),
                        ),
                    ],
                ))
            })
            .collect::<Result<_, Stop>>()?;
        Ok(super::encode::Enc::tagged(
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
        ))
    }

    /// FR-236's complete canonical timed-state key: discrete state and exact
    /// clock valuation.
    #[implements("FR-236-AC-1", "FR-230-AC-78")]
    pub fn state_key(
        &self,
        state: &TimedState,
        ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, super::ModelKeyError> {
        let scope = super::key_budget::KeyScope::new(Default::default(), ctx);
        let read = (|| {
            let layout = self.layout(state.discrete(), &scope)?;
            let mut live = Vec::new();
            reserve(Some(&scope), &mut live, self.places.len())?;
            for place in &self.places {
                live.push(
                    place.is_nested_bank()
                        || self.live_in_policy(place, state.discrete().state(), &scope)?,
                );
            }
            Ok((layout, live))
        })();
        scope.settle()?;
        // A layout that is no clock state of this subject has no encoding;
        // a kernel stop keeps its cause.
        let (layout, live) = read.map_err(|stop: ExpansionFailure| match stop {
            ExpansionFailure::Stopped(stop) => super::ModelKeyError::Stopped(stop),
            ExpansionFailure::Allocation { requested_bytes } => {
                fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: requested_bytes,
                }
                .into()
            }
            ExpansionFailure::Fault(_) => fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(
                "nested clock layout".to_owned(),
            )
            .into(),
        })?;
        Ok(crate::simulation::key::canonical_state_key(
            &self.state_key_encoding(state, &layout, &live, ctx)?,
            super::identity_limits(),
        )?)
    }

    /// The time a step of `operation` advances a tick source's time stamp:
    /// its period when `operation` is the tick operation; `None`, a step that
    /// advances no time, otherwise and under a dense source.
    pub fn tick_of(&self, operation: &str) -> Option<&Rational> {
        match &self.tick {
            Some((tick, period)) if tick == operation => Some(period),
            _ => None,
        }
    }

    /// Copy the actual tick increment through the original caller's native
    /// comparison, scalar-copy and cancellation capability.
    ///
    /// # Errors
    /// Original work, storage, representation or cancellation failure.
    #[implements("FR-1011-AC-2", "FR-1012-AC-19", "FSpec-FR-808-AC-1")]
    pub(crate) fn tick_of_with_budget(
        &self,
        operation: &str,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Rational, super::ModelKeyError> {
        let matched = {
            let scope = super::key_budget::KeyScope::new(identity, ctx);
            let matching = (|| {
                scope.poll()?;
                match &self.tick {
                    Some((tick, _)) => scope
                        .compare(tick.as_bytes(), operation.as_bytes())
                        .map(|order| order.is_eq()),
                    None => Ok(false),
                }
            })();
            scope.finish_key(matching)?
        };
        match (&self.tick, matched) {
            (Some((_, period)), true) => period.checked_copy(ctx.bounds(), ctx.builder()),
            _ => Numbers::of(ctx).zero(),
        }
        .map_err(super::ModelKeyError::from)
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
) -> Result<Option<(String, Option<String>)>, ExpansionFailure> {
    let [ClockPlaceStep::Field(field), suffix @ ..] = path else {
        return Ok(None);
    };
    if suffix.is_empty() {
        return Ok(Some((text_copy(field, policy)?, None)));
    }
    let mut union = false;
    for step in suffix {
        visit(policy)?;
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
    stamp: StorageBox<Rational>,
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
    /// Reading the behaviour's stamps as a timed trace stopped at a bound
    /// or an interruption: no trace was read, and the stop is no verdict.
    TraceStopped(Box<fsl_foundation::stop_record::StopRecord>),
}

impl From<TimedStop> for MoveRefusal {
    fn from(stop: TimedStop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<Stop> for MoveRefusal {
    fn from(stop: Stop) -> Self {
        Self::Stopped(TimedStop::from(stop))
    }
}

/// A finite timed behaviour from an initial state: its positions.
#[derive(Clone, Debug)]
pub struct TimedBehaviour {
    positions: Vec<TimedPosition>,
}

impl TimedBehaviour {
    /// The behaviour of the one position `initial`, at time 0.
    ///
    /// # Errors
    ///
    /// The stop of building the stamp 0 under the bounds of `ctx`.
    pub fn new(initial: TimedState, ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        let stamp = Numbers::of(ctx).zero()?;
        Ok(Self {
            positions: vec![TimedPosition {
                state: initial,
                stamp: StorageBox::admitted(stamp, ctx.bounds(), ctx.builder())?,
                step: None,
            }],
        })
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
    pub(crate) fn push(
        &mut self,
        state: TimedState,
        stamp: StorageBox<Rational>,
        step: Option<GuardedStep>,
    ) {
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), MoveRefusal> {
        self.advance_where(system, delay, |step, _| &step.transition == transition, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), MoveRefusal> {
        let last = self.last();
        let delayed = system
            .delay(&last.state, delay, ctx)?
            .ok_or(MoveRefusal::Delay)?;
        let (step, state) = system
            .steps(&delayed, ctx)?
            .into_iter()
            .find(|(step, state)| accept(step, state))
            .ok_or(MoveRefusal::Step)?;
        let numbers = Numbers::of(ctx);
        let mut stamp = numbers.add(&last.stamp, delay)?;
        if let Some(period) = system.tick_of(&step.operation) {
            stamp = numbers.add(&stamp, period)?;
        }
        let stamp = StorageBox::admitted(stamp, ctx.bounds(), ctx.builder())?;
        self.positions.push(TimedPosition {
            state,
            stamp,
            step: Some(step),
        });
        Ok(())
    }
}

/// Whether every constraint of `constraints` holds at `clocks`, each
/// comparison under the bounds of `ctx`.
fn all_hold(
    constraints: &[PlaceConstraint],
    clocks: &ClockValuation,
    ctx: &EvalContext<'_>,
) -> Result<bool, Stop> {
    for constraint in constraints {
        if !constraint.holds(clocks, ctx.bounds(), ctx.builder())? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether some part of `parts` holds whole at `clocks`.
fn any_part_holds(
    parts: &[Vec<PlaceConstraint>],
    clocks: &ClockValuation,
    ctx: &EvalContext<'_>,
) -> Result<bool, Stop> {
    for part in parts {
        if all_hold(part, clocks, ctx)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Each required object type with the declared types that conform to it.
type Conforming = std::collections::BTreeMap<EffectiveId, std::collections::BTreeSet<EffectiveId>>;

/// For each object type the places, holders and predicate objects name, the
/// declared object types of `system` that conform to it, each conformance
/// decided under the bounds of `ctx`.
fn conforming_types(
    system: &ModelSystem<'_>,
    places: &[ClockPlace],
    holders: &[ClockPlace],
    objects: &std::collections::BTreeMap<EffectiveId, Vec<ObjectReference>>,
    ctx: &EvalContext<'_>,
) -> Result<Conforming, Stop> {
    let mut conforming = std::collections::BTreeMap::new();
    let named = places
        .iter()
        .chain(holders)
        .map(|place| &place.object)
        .chain(objects.values().flatten());
    for object in named {
        let required = object.object_type();
        if conforming.contains_key(required) {
            continue;
        }
        let mut types = std::collections::BTreeSet::new();
        for declared in system.types.object_types() {
            if system
                .types
                .conforms(declared.key_ref(), required, ctx.bounds(), ctx.builder())?
            {
                types.insert(declared.key());
            }
        }
        conforming.insert(required.clone(), types);
    }
    Ok(conforming)
}

/// Every conjunction of one part of `left` with one part of `right`, in
/// order, each constraint copied under the bounds of `ctx`.
fn conjoined(
    left: &[Vec<PlaceConstraint>],
    right: &[Vec<PlaceConstraint>],
    ctx: &EvalContext<'_>,
) -> Result<Vec<Vec<PlaceConstraint>>, Stop> {
    let mut product = Vec::new();
    for left in left {
        for right in right {
            let mut joined = Vec::new();
            for constraint in left.iter().chain(right) {
                ctx.bounds().poll()?;
                let bound = constraint
                    .bound()
                    .checked_copy(ctx.bounds(), ctx.builder())?;
                joined.push(PlaceConstraint::new(
                    constraint.place(),
                    constraint.op(),
                    bound,
                ));
            }
            product.push(joined);
        }
    }
    Ok(product)
}

/// The caller's key policy, else a scope over the bounds of `ctx` kept in
/// `fallback`: a route without a caller policy admits under its own bounds.
fn policy_or<'p, 'a: 'p>(
    policy: Option<&'p dyn KeyPolicy>,
    fallback: &'p mut Option<super::key_budget::KeyScope<'a>>,
    ctx: &EvalContext<'a>,
) -> &'p dyn KeyPolicy {
    match policy {
        Some(policy) => policy,
        None => fallback.insert(super::key_budget::KeyScope::new(Default::default(), ctx)),
    }
}

/// The rational 0, built under the bounds of `ctx`.
fn zero(ctx: &EvalContext<'_>) -> Result<Rational, ExpansionFailure> {
    Numbers::of(ctx).zero().map_err(ExpansionFailure::from_stop)
}

/// A copy of `value` made under the bounds of `ctx`.
fn copied(value: &Rational, ctx: &EvalContext<'_>) -> Result<Rational, ExpansionFailure> {
    value
        .checked_copy(ctx.bounds(), ctx.builder())
        .map_err(ExpansionFailure::from_stop)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::temporal::TimedTrace, MoveRefusal> {
        let mut stamps = Vec::new();
        stamps
            .try_reserve_exact(self.positions.len())
            .map_err(|_| {
                Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: self.positions.len().saturating_mul(size_of::<Rational>()),
                })
            })?;
        for position in &self.positions {
            stamps.push(position.stamp.checked_copy(ctx.bounds(), ctx.builder())?);
        }
        let quiescent = idle_tail && system.is_quiescent(&self.last().state.discrete, ctx)?;
        if idle_tail && !quiescent {
            // FR-231 admits a behaviour only when its time stamps diverge;
            // one that ends where time is bounded is no admitted behaviour.
            return Err(MoveRefusal::NotDivergent);
        }
        let trace = if quiescent {
            let last = u64::try_from(self.positions.len().saturating_sub(1)).unwrap_or(u64::MAX);
            let delay = match system.tick_period() {
                Some(period) => period.checked_copy(ctx.bounds(), ctx.builder())?,
                None => Numbers::of(ctx).one()?,
            };
            crate::temporal::TimedTrace::lasso(stamps, last, delay, ctx)
        } else {
            crate::temporal::TimedTrace::new(stamps, ctx)
        };
        trace.map_err(|refusal| match refusal {
            crate::temporal::TemporalRefusal::Stopped(record) => MoveRefusal::TraceStopped(record),
            _ => MoveRefusal::Delay,
        })
    }
}

/// How a temporal clause reads a timed behaviour (FR-231 "Quiescent states
/// and the idle tail", "Untimed reading"): a position trace for an untimed
/// claim, or a time-stamped trace for a claim under the timed profile.
#[derive(Debug, Eq, PartialEq)]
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<BehaviourReading, MoveRefusal> {
        let len = u64::try_from(self.positions.len()).unwrap_or(u64::MAX);
        if profile.is_bounded() {
            return Ok(BehaviourReading::Untimed(
                crate::temporal::TemporalTrace::Finite { len },
            ));
        }
        let timed = self.timed_trace(system, true, ctx)?;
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
    fn reads_captures(&self, _atom: filament_checked::model::temporal::FormulaNodeId) -> bool {
        false
    }

    fn begin_position(
        &mut self,
        position: crate::temporal::TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(), crate::temporal::LetterStop> {
        self.letters
            .begin_temporal_position(self.state_at(position), position, ctx)
    }

    fn atom(
        &mut self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        position: crate::temporal::TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::temporal::AtomReading, crate::temporal::LetterStop> {
        Ok(self
            .letters
            .atom(atom, self.instance, self.state_at(position), ctx)?)
    }

    fn activation(
        &mut self,
        position: crate::temporal::TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::temporal::AtomReading, crate::temporal::LetterStop> {
        Ok(self
            .letters
            .activation(self.instance, self.state_at(position), ctx)?)
    }

    fn captures(
        &mut self,
        position: crate::temporal::TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::temporal::CaptureReading, crate::temporal::LetterStop> {
        Ok(self
            .letters
            .captures(self.instance, self.state_at(position), ctx)?)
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
mod slot_distribution;
use slot_distribution::{distributions_in_scope, slot_vectors};

#[cfg(test)]
mod diagnostic_text_tests {
    use super::{ExpansionFailure, TimedSubjectRefusal};
    use filament_exact::CancelCause;
    use ix_trace_rs::trace;

    #[trace("FR-120-AC-6")]
    #[test]
    fn timed_refusal_messages_omit_debug_variants() {
        let construction = TimedSubjectRefusal::Construction(ExpansionFailure::allocation(42));
        let construction_message = construction.to_string();
        assert!(
            construction_message.starts_with("timed placement stopped: "),
            "{construction_message}"
        );
        assert!(
            construction_message.contains("allocation-failed"),
            "{construction_message}"
        );
        assert!(
            !construction_message.contains('{'),
            "{construction_message}"
        );
        assert!(
            !construction_message.contains("ExpansionFailure"),
            "{construction_message}"
        );

        let cancellation = TimedSubjectRefusal::Cancelled(CancelCause::Requested);
        assert_eq!(cancellation.to_string(), "timed placement was cancelled");
    }
}
