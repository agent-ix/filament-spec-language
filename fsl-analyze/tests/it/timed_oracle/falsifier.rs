// SPDX-License-Identifier: AGPL-3.0-or-later
//! The multi-grid dense-time falsifier (FSpec FR-751): it walks the concrete
//! behaviours of a model over rational delays and reads each with the
//! concrete-trace evaluator. It uses only the shared concrete step semantics
//! ([`TimedSystem`]): no zone, no region and no grid of an analysis route.
//! It reads a sample of the dense behaviours, so it can show a claim false
//! and never shows one true; it is a test oracle and settles nothing.
//!
//! Each grid is the multiples of `1/n` up to a bound, for `n` in
//! [`DIVISIONS`]; the grids with `n` above 1 hold delays strictly between
//! the integer boundaries the models compare clocks with.
//!
//! A behaviour ends in one of two ways. At a quiescent state it may idle
//! forever, the stutter step repeating after a positive delay. Where no step
//! is enabled and time cannot pass a bound, it is time-locked: a
//! probabilistic claim reads the run as ended with time frozen
//! ([`Lock::Frozen`]), and a temporal claim does not admit it
//! ([`Lock::Excluded`]), since its stamps do not diverge.

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use std::cell::RefCell;

use crate::route::TestRoot;
use filament_exact::{Identifier, Integer, Rational, Value};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{
    step_rewards, ModelSimState, ModelSystem, TimedState, TimedSystem,
};
use fsl_eval::temporal::{
    evaluate_timed_at, AtomReading, LetterStop, MeasureReading, TemporalLetters, TemporalOutcome,
    TemporalPosition, TimedTrace,
};

use crate::timed_world::World;

/// The grids' divisions of one time unit.
const DIVISIONS: [i64; 4] = [1, 2, 3, 4];

/// The most discrete steps a behaviour of a corpus model takes.
const DEPTH: usize = 8;

pub(super) fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

pub(super) fn whole(value: i64) -> Rational {
    ratio(value, 1)
}

/// How a time-locked behaviour is read.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Lock {
    /// The run ends with time frozen (probabilistic claims).
    Frozen,
    /// The behaviour is not admitted (temporal claims).
    Excluded,
}

/// What the falsifier walks.
pub(super) struct Space {
    /// The largest delay of one move, past every constant of the model.
    pub(super) bound: i64,
    /// The delays between two stutter steps of an idle tail.
    pub(super) idle: Vec<Rational>,
    pub(super) lock: Lock,
    /// Operations whose enabled successors are the equally weighted outcomes
    /// of one draw (`random` with equal weights).
    pub(super) drawn: Vec<&'static str>,
    /// Operations with a one-point `delay` distribution: they fire that long
    /// after the state that enables them is entered.
    pub(super) fixed: Vec<(&'static str, Rational)>,
    /// Operations with a `discrete` delay distribution of equally weighted
    /// points (FSL FR-204): at each state an operation races at the points of
    /// its support at which it is enabled, one drawn with equal weight, and
    /// the least delay wins against the free operations, which fire at any
    /// grid delay not past it. A point at which it is not enabled is outside
    /// its window, and an operation with no point in its window does not
    /// race. Where this is empty the walk is the one it always was.
    pub(super) given: Vec<(&'static str, Vec<Rational>)>,
    /// The delays walked, in place of the grids.
    pub(super) delays: Option<Vec<Rational>>,
    /// The time past which no claim of the model reads a position: a
    /// behaviour that passes it is read as it stands.
    pub(super) horizon: Option<i64>,
}

impl Space {
    pub(super) fn fixture_copy(&self) -> Self {
        Self {
            bound: self.bound,
            idle: copy_numbers(&self.idle),
            lock: self.lock,
            drawn: self.drawn.clone(),
            fixed: self
                .fixed
                .iter()
                .map(|(name, delay)| (*name, delay.fixture_copy()))
                .collect(),
            given: self
                .given
                .iter()
                .map(|(name, delays)| (*name, copy_numbers(delays)))
                .collect(),
            delays: self.delays.as_ref().map(|delays| copy_numbers(delays)),
            horizon: self.horizon,
        }
    }

    pub(super) fn new(bound: i64, lock: Lock) -> Self {
        Self {
            bound,
            idle: vec![ratio(1, 2), whole(1), ratio(7, 3)],
            lock,
            drawn: Vec::new(),
            fixed: Vec::new(),
            given: Vec::new(),
            delays: None,
            horizon: None,
        }
    }
}

/// How long past its last position a locked run's record is complete: past
/// every window of the corpus.
const CLOSED_AFTER: i64 = 1000;

/// One behaviour: its positions' states and stamps. With `idle`, the last
/// position repeats forever after that delay; without it the run ended in a
/// time-lock and has no later position (FSpec FR-416).
pub(super) struct Behaviour {
    pub(super) states: Vec<ModelSimState>,
    pub(super) stamps: Vec<Rational>,
    /// Declared rewards of each actual discrete step, in traversal order.
    pub(super) rewards: Vec<Vec<(Identifier, Value)>>,
    idle: Option<Rational>,
    /// Where a run that ended in a time-lock stops time, and whether it
    /// reaches that stamp; none for a run whose delay is unbounded.
    locked: Option<(Rational, bool)>,
}

impl Behaviour {
    /// Whether the run ended in a time-lock (FSpec FR-416): no idle tail.
    pub(super) fn ends_locked(&self) -> bool {
        self.idle.is_none()
    }

    pub(super) fn trace(&self) -> TimedTrace {
        let root = TestRoot::new();
        let ctx = root.exec();
        let Some(idle) = &self.idle else {
            let last = self.stamps.last().expect("a position");
            let closed = TimedTrace::through(
                copy_numbers(&self.stamps),
                fixture_add(last, &whole(CLOSED_AFTER)),
                &ctx,
            )
            .expect("a closed timed trace");
            return match &self.locked {
                Some((stamp, reached)) => closed
                    .locked_at(stamp.fixture_copy(), *reached, &ctx)
                    .expect("a lock at or after the last position"),
                None => closed,
            };
        };
        let last = u64::try_from(self.stamps.len() - 1).expect("a short behaviour");
        TimedTrace::lasso(copy_numbers(&self.stamps), last, idle.fixture_copy(), &ctx)
            .expect("a timed lasso")
    }
}

/// The least and greatest expected payoff over the schedulers of the walked
/// behaviours.
#[derive(Debug, PartialEq)]
pub(super) struct Extrema {
    pub(super) min: Rational,
    pub(super) max: Rational,
}

impl Extrema {
    fn one(value: Rational) -> Self {
        Self {
            min: value.fixture_copy(),
            max: value,
        }
    }

    /// A scheduler's choice between `self` and `other`.
    fn or(choices: impl IntoIterator<Item = Self>) -> Option<Self> {
        choices.into_iter().reduce(|a, b| Self {
            min: if fixture_less(&b.min, &a.min) {
                b.min
            } else {
                a.min
            },
            max: if fixture_less(&a.max, &b.max) {
                b.max
            } else {
                a.max
            },
        })
    }

    /// The equally weighted draw over `outcomes`.
    fn mean(outcomes: &[Self]) -> Self {
        let count = i64::try_from(outcomes.len()).expect("a few outcomes");
        assert!(count > 0, "at least one outcome");
        let weight = ratio(1, count);
        let sum = |of: fn(&Self) -> &Rational| {
            let total = outcomes
                .iter()
                .fold(whole(0), |total, outcome| fixture_add(&total, of(outcome)));
            fixture_mul(&total, &weight)
        };
        Self {
            min: sum(|e| &e.min),
            max: sum(|e| &e.max),
        }
    }
}

fn copy_numbers(numbers: &[Rational]) -> Vec<Rational> {
    numbers
        .iter()
        .map(FixtureCheckedCopy::fixture_copy)
        .collect()
}

fn copy_rewards(rewards: &[(Identifier, Value)]) -> Vec<(Identifier, Value)> {
    rewards
        .iter()
        .map(|(name, value)| {
            (
                name.clone(),
                value
                    .checked_copy(fixture_bounds(), fixture_storage())
                    .expect("fixture reward fits"),
            )
        })
        .collect()
}

/// Whether the operation whose declaration identity text (FR-181) is
/// `operation` is the one named `name`: the identity's last path segment.
pub(super) fn named(operation: &str, name: &str) -> bool {
    operation.contains(&format!("/{name}\""))
}

type Payoff<'p> = dyn Fn(&Behaviour) -> Rational + 'p;

struct Walk<'w, 's, 'a, 'p> {
    timed: &'w TimedSystem<'s, 'a>,
    space: &'w Space,
    grid: Vec<Rational>,
    payoff: &'w Payoff<'p>,
    rewards: RefCell<Vec<Vec<(Identifier, Value)>>>,
}
impl Walk<'_, '_, '_, '_> {
    fn leaf(
        &self,
        states: &[ModelSimState],
        stamps: &[Rational],
        idle: Option<Rational>,
    ) -> Extrema {
        self.behaviour(states, stamps, idle, None)
    }

    /// The run that ends in a time-lock at `state` (FR-416): time stops where
    /// its admissible delay ends, which a strict bound only approaches.
    fn frozen(&self, state: &TimedState, states: &[ModelSimState], stamps: &[Rational]) -> Extrema {
        let last = stamps.last().expect("a position");
        let locked = self
            .timed
            .admissible_delays(state, &mut TestRoot::new().exec())
            .expect("a decided delay interval")
            .upper()
            .map(|(bound, reached)| (fixture_add(last, bound), reached));
        self.behaviour(states, stamps, None, locked)
    }

    fn behaviour(
        &self,
        states: &[ModelSimState],
        stamps: &[Rational],
        idle: Option<Rational>,
        locked: Option<(Rational, bool)>,
    ) -> Extrema {
        Extrema::one((self.payoff)(&Behaviour {
            states: states.to_vec(),
            stamps: copy_numbers(stamps),
            rewards: self
                .rewards
                .borrow()
                .iter()
                .map(|rewards| copy_rewards(rewards))
                .collect(),
            idle,
            locked,
        }))
    }
    fn fixed(&self, operation: &str) -> Option<Rational> {
        self.space
            .fixed
            .iter()
            .find(|(name, _)| named(operation, name))
            .map(|(_, delay)| delay.fixture_copy())
    }

    /// The extrema over every continuation from `state`, or `None` when no
    /// admitted behaviour continues from it.
    fn from(
        &self,
        state: &TimedState,
        states: &mut Vec<ModelSimState>,
        stamps: &mut Vec<Rational>,
    ) -> Option<Extrema> {
        let now = stamps.last().expect("a position");
        if self
            .space
            .horizon
            .is_some_and(|h| fixture_less(&whole(h), now))
        {
            return Some(self.leaf(states, stamps, Some(ratio(7, 3))));
        }
        // Zero-delay steps without end pass no time: no admitted behaviour.
        if states.len() > DEPTH {
            return None;
        }
        if !self.space.given.is_empty() {
            return self.from_given(state, states, stamps);
        }
        let mut choices = Vec::new();
        let (mut stepped, mut forced) = (false, false);
        for delay in &self.grid {
            let Some(delayed) = self
                .timed
                .delay(state, delay, &mut TestRoot::new().exec())
                .expect("a decided delay")
            else {
                break;
            };
            let steps = self
                .timed
                .steps(&delayed, &mut TestRoot::new().exec())
                .expect("decided steps");
            let mut by_operation: Vec<(String, Vec<_>)> = Vec::new();
            for (step, reached) in steps {
                stepped = true;
                let operation = step.operation().to_owned();
                if let Some(at) = self.fixed(&operation) {
                    forced = true;
                    if &at != delay {
                        continue;
                    }
                }
                let drawn = self.space.drawn.iter().any(|n| named(&operation, n));
                let rewards = step_rewards(
                    self.timed,
                    &delayed,
                    step.transition(),
                    &mut TestRoot::new().exec(),
                )
                .expect("the concrete step's declared rewards");
                match by_operation
                    .iter_mut()
                    .find(|(o, _)| drawn && *o == operation)
                {
                    Some((_, outcomes)) => outcomes.push((reached, rewards)),
                    None => by_operation.push((operation, vec![(reached, rewards)])),
                }
            }
            for (_, outcomes) in by_operation {
                let values: Vec<Option<Extrema>> = outcomes
                    .iter()
                    .map(|(reached, rewards)| self.after(reached, delay, rewards, states, stamps))
                    .collect();
                if let Some(values) = values.into_iter().collect::<Option<Vec<_>>>() {
                    choices.push(Extrema::mean(&values));
                }
            }
            if self.space.lock == Lock::Frozen
                && self
                    .timed
                    .time_lock(&delayed, 64, &mut TestRoot::new().exec())
                    .expect("a decided time lock")
                    .is_some()
            {
                choices.push(self.frozen(state, states, stamps));
            }
        }
        let quiescent = self
            .timed
            .is_quiescent(state.discrete(), &mut TestRoot::new().exec())
            .expect("a decided state");
        if quiescent && !forced {
            for idle in &self.space.idle {
                choices.push(self.leaf(states, stamps, Some(idle.fixture_copy())));
            }
        }
        // Time bounded below a strict invariant with nothing enabled: the
        // lock is approached and never reached.
        if !quiescent && !stepped && self.space.lock == Lock::Frozen {
            choices.push(self.frozen(state, states, stamps));
        }
        Extrema::or(choices)
    }
}

impl Walk<'_, '_, '_, '_> {
    fn is_given(&self, operation: &str) -> bool {
        self.space
            .given
            .iter()
            .any(|(name, _)| named(operation, name))
    }

    /// The value after `reached` is entered `delay` after `stamps`' last stamp.
    fn after(
        &self,
        reached: &TimedState,
        delay: &Rational,
        rewards: &[(Identifier, Value)],
        states: &mut Vec<ModelSimState>,
        stamps: &mut Vec<Rational>,
    ) -> Option<Extrema> {
        states.push(reached.discrete().clone());
        stamps.push(fixture_add(stamps.last().expect("a position"), delay));
        self.rewards.borrow_mut().push(copy_rewards(rewards));
        let value = self.from(reached, states, stamps);
        self.rewards.borrow_mut().pop();
        states.pop();
        stamps.pop();
        value
    }

    /// The extrema from `state` when some operations have given delays: the
    /// draw of each given operation's conditioned window, then the race.
    fn from_given(
        &self,
        state: &TimedState,
        states: &mut Vec<ModelSimState>,
        stamps: &mut Vec<Rational>,
    ) -> Option<Extrema> {
        // Each given operation's conditioned support: its points at which it
        // is enabled, with the states it reaches there.
        let mut racers = Vec::new();
        for (name, support) in &self.space.given {
            let mut window = Vec::new();
            for point in support {
                let Some(delayed) = self
                    .timed
                    .delay(state, point, &mut TestRoot::new().exec())
                    .expect("a decided delay")
                else {
                    continue;
                };
                let reached: Vec<_> = self
                    .timed
                    .steps(&delayed, &mut TestRoot::new().exec())
                    .expect("decided steps")
                    .into_iter()
                    .filter(|(step, _)| named(step.operation(), name))
                    .map(|(step, reached)| {
                        let rewards = step_rewards(
                            self.timed,
                            &delayed,
                            step.transition(),
                            &mut TestRoot::new().exec(),
                        )
                        .expect("the concrete given step's declared rewards");
                        (reached, rewards)
                    })
                    .collect();
                if !reached.is_empty() {
                    window.push((point.fixture_copy(), reached));
                }
            }
            if !window.is_empty() {
                racers.push(window);
            }
        }
        // The free operations: each fires at a grid delay, not past `limit`.
        let free = |limit: Option<&Rational>,
                    states: &mut Vec<ModelSimState>,
                    stamps: &mut Vec<Rational>|
         -> (Vec<Option<Extrema>>, bool) {
            let mut choices = Vec::new();
            let mut stepped = false;
            for delay in &self.grid {
                if limit.is_some_and(|limit| fixture_less(limit, delay)) {
                    break;
                }
                let Some(delayed) = self
                    .timed
                    .delay(state, delay, &mut TestRoot::new().exec())
                    .expect("a decided delay")
                else {
                    break;
                };
                let mut by_operation: Vec<(String, Vec<_>)> = Vec::new();
                for (step, reached) in self
                    .timed
                    .steps(&delayed, &mut TestRoot::new().exec())
                    .expect("decided steps")
                {
                    let operation = step.operation().to_owned();
                    if self.is_given(&operation) {
                        continue;
                    }
                    stepped = true;
                    let drawn = self.space.drawn.iter().any(|n| named(&operation, n));
                    let rewards = step_rewards(
                        self.timed,
                        &delayed,
                        step.transition(),
                        &mut TestRoot::new().exec(),
                    )
                    .expect("the concrete free step's declared rewards");
                    match by_operation
                        .iter_mut()
                        .find(|(o, _)| drawn && *o == operation)
                    {
                        Some((_, outcomes)) => outcomes.push((reached, rewards)),
                        None => by_operation.push((operation, vec![(reached, rewards)])),
                    }
                }
                for (_, outcomes) in by_operation {
                    let values: Vec<Option<Extrema>> = outcomes
                        .iter()
                        .map(|(reached, rewards)| {
                            self.after(reached, delay, rewards, states, stamps)
                        })
                        .collect();
                    choices.push(
                        values
                            .into_iter()
                            .collect::<Option<Vec<_>>>()
                            .map(|values| Extrema::mean(&values)),
                    );
                }
            }
            (choices, stepped)
        };
        if racers.is_empty() {
            let (mut choices, stepped) = free(None, states, stamps);
            if self.space.lock == Lock::Frozen {
                for delay in &self.grid {
                    let Some(delayed) = self
                        .timed
                        .delay(state, delay, &mut TestRoot::new().exec())
                        .expect("a decided delay")
                    else {
                        break;
                    };
                    if self
                        .timed
                        .time_lock(&delayed, 64, &mut TestRoot::new().exec())
                        .expect("a decided time lock")
                        .is_some()
                    {
                        choices.push(Some(self.frozen(state, states, stamps)));
                    }
                }
            }
            let quiescent = self
                .timed
                .is_quiescent(state.discrete(), &mut TestRoot::new().exec())
                .expect("a decided state");
            if quiescent {
                for idle in &self.space.idle {
                    choices.push(Some(self.leaf(states, stamps, Some(idle.fixture_copy()))));
                }
            }
            if !quiescent && !stepped && self.space.lock == Lock::Frozen {
                choices.push(Some(self.frozen(state, states, stamps)));
            }
            return Extrema::or(choices.into_iter().flatten());
        }
        // One draw per racer, equally weighted; the least delay wins.
        let mut draws = Vec::new();
        let mut index = vec![0_usize; racers.len()];
        loop {
            let least = racers
                .iter()
                .zip(&index)
                .map(|(window, at)| &window[*at].0)
                .reduce(|left, right| {
                    if fixture_less(right, left) {
                        right
                    } else {
                        left
                    }
                })
                .expect("a racer")
                .fixture_copy();
            let mut choices: Vec<Option<Extrema>> = Vec::new();
            for (window, at) in racers.iter().zip(&index) {
                let (point, reached) = &window[*at];
                if *point == least {
                    for (reached, rewards) in reached {
                        choices.push(self.after(reached, point, rewards, states, stamps));
                    }
                }
            }
            let (earlier, _) = free(Some(&least), states, stamps);
            choices.extend(earlier);
            draws.push(Extrema::or(choices.into_iter().flatten()));
            let Some(advance) =
                (0..racers.len()).find(|racer| index[*racer] + 1 < racers[*racer].len())
            else {
                break;
            };
            index[advance] += 1;
            index[..advance].iter_mut().for_each(|at| *at = 0);
        }
        let draws = draws.into_iter().collect::<Option<Vec<_>>>()?;
        Some(Extrema::mean(&draws))
    }
}

/// The extrema of `payoff` over every grid.
pub(super) fn extrema(
    system: &ModelSystem<'_>,
    space: &Space,
    payoff: &Payoff<'_>,
) -> Option<Extrema> {
    let timed = TimedSystem::new(system, "M", &TestRoot::new().exec()).expect("a timed subject");
    Extrema::or(DIVISIONS.iter().filter_map(|&n| {
        let walk = Walk {
            timed: &timed,
            space,
            grid: space
                .delays
                .as_ref()
                .map(|delays| copy_numbers(delays))
                .unwrap_or_else(|| (0..=space.bound * n).map(|k| ratio(k, n)).collect()),
            payoff,
            rewards: RefCell::new(Vec::new()),
        };
        Extrema::or(
            timed
                .initial(&TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")
                .iter()
                .filter_map(|initial| {
                    walk.from(
                        initial,
                        &mut vec![initial.discrete().clone()],
                        &mut vec![whole(0)],
                    )
                }),
        )
    }))
}

fn node<'w>(world: &'w World, name: &str) -> &'w CheckedTemporalClauseNode {
    world
        .package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
        .unwrap_or_else(|| panic!("the unit declares {name}"))
}

/// The one object the corpus clauses range over.
fn instance(system: &ModelSystem<'_>, node: &CheckedTemporalClauseNode) -> ModelInstance {
    system
        .instances(&node.clause().over().1, fixture_bounds(), fixture_storage())
        .expect("a bounded population")
        .into_iter()
        .next()
        .expect("one object")
}

struct Letters<'b, L> {
    letters: &'b L,
    instance: &'b ModelInstance,
    states: &'b [ModelSimState],
}

impl<L: ModelLetters> TemporalLetters for Letters<'_, L> {
    fn reads_captures(&self, _atom: filament_checked::model::temporal::FormulaNodeId) -> bool {
        false
    }

    fn atom(
        &mut self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        position: TemporalPosition,
        exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let index = usize::try_from(position.index()).expect("a represented position");
        Ok(self
            .letters
            .atom(atom, self.instance, &self.states[index], exec)?)
    }

    fn activation(
        &mut self,
        _position: TemporalPosition,
        _exec: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        Ok(AtomReading::True)
    }
}

/// The value at position 0 of the formula the temporal declaration `name`
/// states, over `behaviour`: 1 where it holds and 0 where it is violated.
pub(super) fn holds(
    world: &World,
    system: &ModelSystem<'_>,
    name: &str,
    behaviour: &Behaviour,
) -> Rational {
    let node = node(world, name);
    let model = system
        .clause_letters(node, &TestRoot::new().exec())
        .expect("the clause has letters");
    let instance = instance(system, node);
    let outcome = evaluate_timed_at(
        node.clause(),
        &behaviour.trace(),
        TemporalPosition::new(0),
        &mut Letters {
            letters: &model,
            instance: &instance,
            states: &behaviour.states,
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the formula evaluates");
    match outcome {
        TemporalOutcome::Holds => whole(1),
        TemporalOutcome::Violated { .. } => whole(0),
        other => panic!("a lasso decides {name}: {other:?}"),
    }
}

/// The truth at each position of the state predicate the temporal
/// declaration `name` states, a formula that is one `holds`.
pub(super) fn truths(
    world: &World,
    system: &ModelSystem<'_>,
    name: &str,
    behaviour: &Behaviour,
) -> Vec<bool> {
    let node = node(world, name);
    let model = system
        .clause_letters(node, &TestRoot::new().exec())
        .expect("the clause has letters");
    let instance = instance(system, node);
    let evaluator_clause = node.clause();
    let root = evaluator_clause
        .formula()
        .node_id(evaluator_clause.formula().root().index())
        .expect("the root has an identity");
    let context = TestRoot::new();
    let mut exec = context.exec();
    behaviour
        .states
        .iter()
        .map(|state| {
            match model
                .atom(root, &instance, state, &mut exec)
                .expect("the predicate reads")
            {
                AtomReading::True => true,
                AtomReading::False => false,
                other => panic!("{name} has a truth value: {other:?}"),
            }
        })
        .collect()
}

/// A measure reading as an amount: `None` for a behaviour that does not
/// activate it, and `Some(None)` for a censored one.
pub(super) fn amount(reading: MeasureReading) -> Option<Option<Rational>> {
    match reading {
        MeasureReading::NotActivated => None,
        MeasureReading::Censored => Some(None),
        MeasureReading::Value(value) => Some(Some(value)),
        other => panic!("a lasso decides a measure: {other:?}"),
    }
}
