// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's search for the refuting chain of an expected-elapsed claim
//! (FR-922-AC-6, FR-921, QSL-3495 design 6a, ruling Q24).
//!
//! The search explores the model's concrete timed states on the delay grid
//! `1/N` through [`TimedSystem`] alone, solves the induced Markov decision
//! process by policy iteration in exact rationals and, when the solved
//! policy's value crosses the claim's threshold, states the policy as a finite
//! chain. `N` is raised until the value crosses; then the offsets `1/M` from
//! each integer are tried, which reach a supremum or infimum no run attains.
//! The limits stop the search. Nothing here reads the checker: replay trusts
//! none of it.

use std::collections::HashMap;

use super::*;
use crate::exact_probabilistic::{Fail, ItemExec, Q};
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_exact::{CancelCause, Integer};
use fsl_eval::simulation::model::TimedState;
use fsl_replay::{TimedChain, TimedChainBranch, TimedChainState};

/// The refinements `N` the search tries, in order.
const REFINEMENTS: [i64; 7] = [1, 2, 4, 8, 16, 32, 64];

/// The offsets `1/M` from an integer the boundary phase tries, in order. An
/// expected time whose supremum or infimum no run attains is crossed only by
/// delays that stay within a small offset of a region boundary (an offset of
/// `1/M` from the corner moves a one-clock chain's value by at most
/// `2/M` per unit of weight), so the phase offers those delays and no others
/// beside the half grid. The checker replays the chain concretely, so a delay
/// offered here is sound whenever the chain it builds is accepted.
const BOUNDARY_OFFSETS: [i64; 8] = [128, 512, 2048, 8192, 32768, 131072, 524288, 2097152];

/// Which delays one exploration offers.
#[derive(Clone, Copy)]
enum Delays {
    /// Every multiple of `1/N` up to the horizon.
    Grid(i64),
    /// Halves and the offsets `1/M` either side of each integer.
    Boundary(i64),
}

/// What the search found.
pub(super) enum Search {
    NativeConstruction(fsl_eval::simulation::ExpansionFailure),
    /// A chain whose solved value crosses the threshold.
    Found(TimedChain),
    /// No refinement tried gave a crossing value, or the model is outside what
    /// the search reads.
    NotFound,
    /// The exploration reached a product limit.
    Limit(ModelCheckLimit, u64),
    /// The cancellation tripped.
    Cancelled(CancelCause),
    /// Bounded arithmetic stopped or refused the route operation.
    Execution(Fail),
}

/// A state one draw reaches: its key, the state and the draw's probability.
type Outcome = (String, TimedState, Q);

/// One choice at a state: wait `delay`, then run `action`.
struct Move {
    delay: Q,
    action: String,
    /// Target node and probability, merged by target.
    branches: Vec<(usize, Q)>,
}

/// The explored grid process.
struct Grid {
    states: Vec<TimedState>,
    keys: Vec<String>,
    goal: Vec<bool>,
    moves: Vec<Vec<Move>>,
}

/// Why an exploration stopped before it completed.
enum Stop {
    NativeConstruction(fsl_eval::simulation::ExpansionFailure),
    Declined,
    Limit(ModelCheckLimit, u64),
    Cancelled(CancelCause),
    Execution(Fail),
}

/// The step counter of the whole search, bounded by the run's `max_iterations`
/// (`exact_prob.max_iterations`) and shared by every refinement, with the
/// cancellation polled before each admission. Exploration counts the states
/// and delays visited and the width of the equation row each new state adds.
/// Elimination counts the rows visited in each rewrite sweep.
///
/// The iteration limit bounds growth of the grid: a loop that never
/// resets some clock reaches a new exact valuation on every pass, so such a
/// grid is infinite and the state and transition ceilings alone are far past
/// any system the elimination could solve.
struct IterationBudget<'c> {
    visited: u64,
    limit: u64,
    cancel: &'c Cancel,
}

impl IterationBudget<'_> {
    fn poll(&self) -> Result<(), Stop> {
        if let Some(cause) = self.cancel.poll().then(|| self.cancel.cause()).flatten() {
            return Err(Stop::Cancelled(cause));
        }
        Ok(())
    }

    fn visit(&mut self, count: usize) -> Result<(), Stop> {
        self.poll()?;
        self.visited = self
            .visited
            .saturating_add(u64::try_from(count).unwrap_or(u64::MAX));
        if self.visited > self.limit {
            return Err(Stop::Limit(
                ModelCheckLimit::ExactProbMaxIterations,
                self.limit,
            ));
        }
        Ok(())
    }
}

fn q_integer(exec: &ItemExec<'_>, value: i64) -> Result<Q, Stop> {
    super::arithmetic::from_integer(exec, &Integer::from(value)).map_err(Stop::Execution)
}

fn ratio(exec: &ItemExec<'_>, numerator: i64, denominator: i64) -> Result<Q, Stop> {
    let numerator = q_integer(exec, numerator)?;
    let denominator = q_integer(exec, denominator)?;
    exec.div(&numerator, &denominator)
        .map_err(Stop::Execution)?
        .ok_or(Stop::Declined)
}

/// What the search needs of the claim and the subject.
pub(super) struct Query<'q, 's, 'a> {
    pub(super) system: &'q ModelSystem<'a>,
    pub(super) timed: &'q TimedSystem<'s, 'a>,
    pub(super) predicate: &'q CheckedPredicate,
    pub(super) binding: Option<&'q ObjectReference>,
    pub(super) bound: &'q Bound,
    pub(super) limits: &'q crate::exact_probabilistic::ExactProbLimits,
    pub(super) cancel: &'q Cancel,
}

impl Query<'_, '_, '_> {
    /// The grid's largest delay, in base units: past every constant in the
    /// model and the claim, where a wait changes no guard.
    fn horizon(&self, exec: &ItemExec<'_>) -> Result<i64, Stop> {
        let mut largest = match self.bound {
            Bound::AtLeast(value) | Bound::AtMost(value) => {
                super::arithmetic::copy(exec, value).map_err(Stop::Execution)?
            }
        };
        for constraint in
            crate::exact_probabilistic::model_constraints::model_constraints(self.timed)
        {
            if super::arithmetic::compare(exec, constraint.bound(), &largest)
                .map_err(Stop::Execution)?
                == std::cmp::Ordering::Greater
            {
                largest =
                    super::arithmetic::copy(exec, constraint.bound()).map_err(Stop::Execution)?;
            }
        }
        let mut low = 0_i64;
        let mut high = i64::MAX;
        while low < high {
            let midpoint = low + (high - low) / 2 + 1;
            let candidate = q_integer(exec, midpoint)?;
            if super::arithmetic::compare(exec, &candidate, &largest).map_err(Stop::Execution)?
                != std::cmp::Ordering::Greater
            {
                low = midpoint;
            } else {
                high = midpoint - 1;
            }
        }
        Ok(low.checked_add(2).unwrap_or(i64::MAX))
    }

    fn is_goal(&self, state: &TimedState, exec: &mut EvalContext<'_>) -> Result<bool, Stop> {
        let readings = self
            .system
            .state_predicates(state.discrete(), &[(self.predicate, self.binding)], exec)
            .map_err(|_| Stop::Declined)?;
        match readings.as_slice() {
            [fsl_eval::simulation::model::PredicateReading::True] => Ok(true),
            [fsl_eval::simulation::model::PredicateReading::False] => Ok(false),
            _ => Err(Stop::Declined),
        }
    }

    fn key(&self, state: &TimedState, exec: &EvalContext<'_>) -> Result<String, Stop> {
        self.timed
            .state_key(state, exec)
            .map(|key| key.hex())
            .map_err(|_| Stop::Declined)
    }

    /// The states one action's draws reach from `delayed`, merged by key, in
    /// draw order; `None` for an action the checker could not name or read.
    ///
    /// This is the same pure reading of the model as the checker's
    /// `branches_of`, on purpose: the chain states what the checker
    /// recomputes (a draw is matched to the one step with its transition and
    /// discrete post state, draws reaching one key are summed), so a producer
    /// that merged or ordered draws differently would only state branches the
    /// checker refuses. Neither side reads the other; the branch table both
    /// are held to is the hand-derived one of
    /// `row_h4_retry_loop_producer_branches_match_the_hand_table`.
    fn outcomes(
        &self,
        delayed: &TimedState,
        action: &fsl_eval::simulation::model::Action,
        exec: &ItemExec<'_>,
    ) -> Result<Option<Vec<Outcome>>, Stop> {
        let steps = self
            .timed
            .steps(delayed, &mut exec.ctx_mut())
            .map_err(|_| Stop::Declined)?;
        let mut merged: Vec<Outcome> = Vec::new();
        for draw in &action.draws {
            let [(transition, discrete_post)] = draw.successors.as_slice() else {
                return Ok(None);
            };
            let wanted = self
                .system
                .state_key(
                    discrete_post,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut exec.ctx_mut(),
                )
                .map_err(|_| Stop::Declined)?;
            let mut reached = None;
            for (step, post) in &steps {
                if step.transition() != transition {
                    continue;
                }
                let key = self
                    .system
                    .state_key(
                        post.discrete(),
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &mut exec.ctx_mut(),
                    )
                    .map_err(|_| Stop::Declined)?;
                if key.0 == wanted.0 {
                    reached = Some(post);
                    break;
                }
            }
            let Some(post) = reached else {
                return Ok(None);
            };
            let key = self.key(post, &exec.ctx())?;
            if let Some(edge) = merged.iter_mut().find(|edge| edge.0 == key) {
                edge.2 = super::arithmetic::add(exec, &edge.2, &draw.probability)
                    .map_err(Stop::Execution)?;
            } else {
                merged.push((
                    key,
                    post.clone(),
                    super::arithmetic::copy(exec, &draw.probability).map_err(Stop::Execution)?,
                ));
            }
        }
        Ok(Some(merged))
    }

    /// The delays one exploration offers each state, ascending. The list's
    /// length is admitted against `iterations` before anything is allocated, so a horizon
    /// too large for `exact_prob.max_iterations` (or for `i64`) stops at the
    /// limit and never builds the list.
    fn delays(
        &self,
        set: Delays,
        iterations: &mut IterationBudget<'_>,
        exec: &ItemExec<'_>,
    ) -> Result<Vec<Q>, Stop> {
        let horizon = u64::try_from(self.horizon(exec)?).unwrap_or(u64::MAX);
        let count = match set {
            Delays::Grid(refinement) => horizon
                .saturating_mul(u64::try_from(refinement).unwrap_or(u64::MAX))
                .saturating_add(1),
            Delays::Boundary(_) => horizon.saturating_mul(4).saturating_add(1),
        };
        iterations.visit(usize::try_from(count).unwrap_or(usize::MAX))?;
        let horizon = self.horizon(exec)?;
        let overflow = Stop::Limit(ModelCheckLimit::ExactProbMaxIterations, iterations.limit);
        let mut delays = Vec::new();
        match set {
            Delays::Grid(refinement) => {
                let last = horizon.checked_mul(refinement).ok_or(overflow)?;
                for tick in 0..=last {
                    delays.push(ratio(exec, tick, refinement)?);
                }
            }
            Delays::Boundary(offset) => {
                let last = horizon.checked_mul(2).ok_or(overflow)?;
                for half in 0..=last {
                    insert_delay(exec, &mut delays, ratio(exec, half, 2)?)?;
                }
                for whole in 1..=horizon {
                    let scaled = whole.checked_mul(offset).ok_or(Stop::Declined)?;
                    insert_delay(exec, &mut delays, ratio(exec, scaled - 1, offset)?)?;
                    insert_delay(exec, &mut delays, ratio(exec, scaled + 1, offset)?)?;
                }
            }
        }
        Ok(delays)
    }

    /// Explore the concrete timed states from the initial one with every
    /// delay in `delays`, subject to the iteration bound.
    #[implements("FR-922-AC-6")]
    fn explore(
        &self,
        delays: &[Q],
        iterations: &mut IterationBudget<'_>,
        exec: &ItemExec<'_>,
    ) -> Result<Grid, Stop> {
        let mut starts = self
            .timed
            .initial(&mut exec.ctx_mut())
            .map_err(Stop::NativeConstruction)?;
        let (Some(start), None) = (starts.pop(), starts.pop()) else {
            return Err(Stop::Declined);
        };
        let max_states = self.limits.model.limits.max_states;
        let max_transitions =
            u64::try_from(self.limits.model.limits.max_transitions).unwrap_or(u64::MAX);
        let mut grid = Grid {
            states: vec![start.clone()],
            keys: vec![self.key(&start, &exec.ctx())?],
            goal: Vec::new(),
            moves: Vec::new(),
        };
        let mut index: HashMap<String, usize> = HashMap::new();
        index.insert(grid.keys[0].clone(), 0);
        let mut transitions: u64 = 0;
        let mut at = 0;
        while at < grid.states.len() {
            iterations.visit(1)?;
            let state = grid.states[at].clone();
            let goal = self.is_goal(&state, &mut exec.ctx_mut())?;
            grid.goal.push(goal);
            let mut moves = Vec::new();
            if !goal {
                for delay in delays {
                    iterations.visit(1)?;
                    let Some(delayed) = self
                        .timed
                        .delay(&state, delay, &mut exec.ctx_mut())
                        .map_err(|_| Stop::Declined)?
                    else {
                        break;
                    };
                    let actions = self
                        .system
                        .actions(delayed.discrete(), &mut exec.ctx_mut())
                        .map_err(|_| Stop::Declined)?
                        .map_err(|_| Stop::Declined)?;
                    for action in &actions {
                        // The checker names an action by its operation alone.
                        let same = actions
                            .iter()
                            .filter(|other| other.identity.operation == action.identity.operation)
                            .count();
                        if same != 1 {
                            continue;
                        }
                        let Some(outcomes) = self.outcomes(&delayed, action, exec)? else {
                            continue;
                        };
                        let mut branches = Vec::with_capacity(outcomes.len());
                        for (key, post, probability) in outcomes {
                            let target = match index.get(&key) {
                                Some(target) => *target,
                                None => {
                                    if grid.states.len() >= max_states {
                                        return Err(Stop::Limit(
                                            ModelCheckLimit::ExactProbMaxStates,
                                            u64::try_from(max_states).unwrap_or(u64::MAX),
                                        ));
                                    }
                                    iterations.visit(grid.states.len())?;
                                    grid.states.push(post);
                                    grid.keys.push(key.clone());
                                    index.insert(key, grid.states.len() - 1);
                                    grid.states.len() - 1
                                }
                            };
                            branches.push((target, probability));
                        }
                        transitions = transitions.saturating_add(1);
                        if transitions > max_transitions {
                            return Err(Stop::Limit(
                                ModelCheckLimit::ExactProbMaxTransitions,
                                max_transitions,
                            ));
                        }
                        moves.push(Move {
                            delay: delay.clone(),
                            action: action.identity.operation.clone(),
                            branches,
                        });
                    }
                }
            }
            grid.moves.push(moves);
            at += 1;
        }
        Ok(grid)
    }
}

fn insert_delay(exec: &ItemExec<'_>, delays: &mut Vec<Q>, delay: Q) -> Result<(), Stop> {
    for at in 0..delays.len() {
        match super::arithmetic::compare(exec, &delay, &delays[at]).map_err(Stop::Execution)? {
            std::cmp::Ordering::Less => {
                delays.insert(at, delay);
                return Ok(());
            }
            std::cmp::Ordering::Equal => return Ok(()),
            std::cmp::Ordering::Greater => {}
        }
    }
    delays.push(delay);
    Ok(())
}

/// The states from which some policy reaches the goal with probability 1: the
/// greatest set in which every kept state has a move that stays in the set and
/// can leave toward the goal.
fn almost_sure(grid: &Grid, iterations: &mut IterationBudget<'_>) -> Result<Vec<bool>, Stop> {
    let count = grid.goal.len();
    let mut inside = vec![true; count];
    loop {
        let mut reach: Vec<bool> = grid.goal.clone();
        loop {
            // Both loops are monotone over the grid's states, which the
            // exploration counted; each sweep only reads the cancellation.
            iterations.poll()?;
            let mut changed = false;
            for state in 0..count {
                if reach[state] || !inside[state] {
                    continue;
                }
                let gains = grid.moves[state].iter().any(|choice| {
                    choice.branches.iter().all(|(target, _)| inside[*target])
                        && choice.branches.iter().any(|(target, _)| reach[*target])
                });
                if gains {
                    reach[state] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if reach == inside {
            return Ok(inside);
        }
        inside = reach;
    }
}

/// A policy that reaches the goal with probability 1 from every state of
/// `inside`: each state's first move that stays inside and enters a state
/// proven earlier.
fn proper_policy(
    grid: &Grid,
    inside: &[bool],
    iterations: &mut IterationBudget<'_>,
) -> Result<Vec<Option<usize>>, Stop> {
    let count = grid.goal.len();
    let mut policy: Vec<Option<usize>> = vec![None; count];
    let mut done: Vec<bool> = grid.goal.clone();
    loop {
        iterations.poll()?;
        let mut changed = false;
        for state in 0..count {
            if done[state] || !inside[state] {
                continue;
            }
            let found = grid.moves[state].iter().position(|choice| {
                choice.branches.iter().all(|(target, _)| inside[*target])
                    && choice.branches.iter().any(|(target, _)| done[*target])
            });
            if let Some(found) = found {
                policy[state] = Some(found);
                done[state] = true;
                changed = true;
            }
        }
        if !changed {
            return Ok(policy);
        }
    }
}

/// The expected elapsed time of `policy` from every state of `inside`, by
/// exact elimination; `None` when the policy is improper, and the stop of
/// `iterations` when the elimination exceeds its iteration limit or is cancelled.
fn evaluate(
    grid: &Grid,
    inside: &[bool],
    policy: &[Option<usize>],
    iterations: &mut IterationBudget<'_>,
    exec: &ItemExec<'_>,
) -> Result<Option<Vec<Option<Q>>>, Stop> {
    let unknowns: Vec<usize> = (0..grid.goal.len())
        .filter(|state| inside[*state] && !grid.goal[*state])
        .collect();
    iterations.visit(unknowns.len())?;
    let width = unknowns.len() + 1;
    let Some(mut rows) = equations(grid, policy, &unknowns, exec)? else {
        return Ok(None);
    };
    for at in 0..unknowns.len() {
        iterations.visit(rows.len())?;
        let Some(pivot) = (at..rows.len()).find(|row| !rows[*row][at].is_zero()) else {
            return Ok(None);
        };
        rows.swap(pivot, at);
        let lead = rows[at][at].clone();
        let mut normalised = Vec::with_capacity(rows[at].len());
        for cell in &rows[at] {
            let Some(value) = exec.div(cell, &lead).map_err(Stop::Execution)? else {
                return Ok(None);
            };
            normalised.push(value);
        }
        for (row_at, row) in rows.iter_mut().enumerate() {
            if row_at == at || row[at].is_zero() {
                continue;
            }
            let factor = row[at].clone();
            for (cell, pivot_cell) in row.iter_mut().zip(&normalised) {
                let product =
                    super::arithmetic::mul(exec, &factor, pivot_cell).map_err(Stop::Execution)?;
                *cell = super::arithmetic::sub(exec, cell, &product).map_err(Stop::Execution)?;
            }
        }
        rows[at] = normalised;
    }
    let mut values: Vec<Option<Q>> = (0..grid.goal.len()).map(|_| None).collect();
    for (state, goal) in grid.goal.iter().enumerate() {
        if *goal && inside[state] {
            values[state] = Some(q_integer(exec, 0)?);
        }
    }
    for (at, state) in unknowns.iter().enumerate() {
        values[*state] = Some(rows[at][width - 1].clone());
    }
    Ok(Some(values))
}

/// The augmented system `E_s - sum p_st E_t = delay_s` of `policy` over
/// `unknowns`, one row per unknown; `None` where a state has no move.
fn equations(
    grid: &Grid,
    policy: &[Option<usize>],
    unknowns: &[usize],
    exec: &ItemExec<'_>,
) -> Result<Option<Vec<Vec<Q>>>, Stop> {
    let column = |state: usize| unknowns.iter().position(|at| *at == state);
    let width = unknowns.len() + 1;
    let mut rows: Vec<Vec<Q>> = Vec::with_capacity(unknowns.len());
    for state in unknowns {
        let Some(choice_id) = policy[*state] else {
            return Ok(None);
        };
        let Some(choice) = grid.moves[*state].get(choice_id) else {
            return Ok(None);
        };
        let Some(col) = column(*state) else {
            return Ok(None);
        };
        let mut row = Vec::with_capacity(width);
        for _ in 0..width {
            row.push(q_integer(exec, 0)?);
        }
        row[col] = q_integer(exec, 1)?;
        for (target, probability) in &choice.branches {
            if let Some(at) = column(*target) {
                row[at] =
                    super::arithmetic::sub(exec, &row[at], probability).map_err(Stop::Execution)?;
            }
        }
        row[width - 1] = choice.delay.clone();
        rows.push(row);
    }
    Ok(Some(rows))
}

/// Whether `value` crosses the claim's threshold: above an upper bound, below
/// a lower one.
fn crosses(bound: &Bound, value: &Rational, exec: &ItemExec<'_>) -> Result<bool, Stop> {
    match bound {
        Bound::AtMost(threshold) => Ok(super::arithmetic::compare(exec, value, threshold)
            .map_err(Stop::Execution)?
            == std::cmp::Ordering::Greater),
        Bound::AtLeast(threshold) => Ok(super::arithmetic::compare(exec, value, threshold)
            .map_err(Stop::Execution)?
            == std::cmp::Ordering::Less),
    }
}

/// Policy iteration toward the claim's refuting side. `Some` is a policy whose
/// initial value crosses the threshold.
fn climb(
    grid: &Grid,
    bound: &Bound,
    max_iterations: u64,
    iterations: &mut IterationBudget<'_>,
    exec: &ItemExec<'_>,
) -> Result<Option<Vec<Option<usize>>>, Stop> {
    let inside = almost_sure(grid, iterations)?;
    if !inside[0] {
        return Ok(None);
    }
    let maximise = matches!(bound, Bound::AtMost(_));
    let mut policy = proper_policy(grid, &inside, iterations)?;
    for _ in 0..=max_iterations {
        let Some(values) = evaluate(grid, &inside, &policy, iterations, exec)? else {
            return Ok(None);
        };
        if let Some(value) = values[0].as_ref() {
            if crosses(bound, value, exec)? {
                return Ok(Some(policy));
            }
        }
        let mut improved = false;
        for state in 0..grid.goal.len() {
            if !inside[state] || grid.goal[state] {
                continue;
            }
            let Some(current) = policy[state] else {
                continue;
            };
            let quality = |choice: &Move| -> Result<Option<Q>, Stop> {
                let mut total = choice.delay.clone();
                for (target, probability) in &choice.branches {
                    let Some(value) = values[*target].as_ref() else {
                        return Ok(None);
                    };
                    let product = super::arithmetic::mul(exec, probability, value)
                        .map_err(Stop::Execution)?;
                    total =
                        super::arithmetic::add(exec, &total, &product).map_err(Stop::Execution)?;
                }
                Ok(Some(total))
            };
            let Some(mut best) = quality(&grid.moves[state][current])? else {
                continue;
            };
            for (at, choice) in grid.moves[state].iter().enumerate() {
                if !choice.branches.iter().all(|(target, _)| inside[*target]) {
                    continue;
                }
                let Some(candidate) = quality(choice)? else {
                    continue;
                };
                let ordering =
                    super::arithmetic::compare(exec, &candidate, &best).map_err(Stop::Execution)?;
                let better = if maximise {
                    ordering == std::cmp::Ordering::Greater
                } else {
                    ordering == std::cmp::Ordering::Less
                };
                if better {
                    best = candidate;
                    policy[state] = Some(at);
                    improved = true;
                }
            }
        }
        if !improved {
            return Ok(None);
        }
    }
    Ok(None)
}

/// The finite chain `policy` induces from the initial state, with its solved
/// value.
fn chain_of(
    grid: &Grid,
    policy: &[Option<usize>],
    value: &Rational,
    exec: &ItemExec<'_>,
) -> Result<Option<TimedChain>, Fail> {
    let mut order: Vec<usize> = vec![0];
    let mut position: HashMap<usize, u32> = HashMap::new();
    position.insert(0, 0);
    let mut at = 0;
    while at < order.len() {
        let state = order[at];
        if !grid.goal[state] {
            let Some(choice) = policy[state].and_then(|at| grid.moves[state].get(at)) else {
                return Ok(None);
            };
            for (target, _) in &choice.branches {
                if !position.contains_key(target) {
                    let Ok(index) = u32::try_from(order.len()) else {
                        return Ok(None);
                    };
                    position.insert(*target, index);
                    order.push(*target);
                }
            }
        }
        at += 1;
    }
    let mut states = Vec::with_capacity(order.len());
    for state in &order {
        if grid.goal[*state] {
            let zero = super::arithmetic::from_integer(exec, &Integer::from(0_i64))?;
            states.push(TimedChainState {
                state: grid.keys[*state].clone(),
                delay: super::arithmetic::owned_copy(exec, zero.as_ref())?,
                action: String::new(),
                branches: Vec::new(),
                goal: true,
            });
            continue;
        }
        let Some(choice) = policy[*state].and_then(|at| grid.moves[*state].get(at)) else {
            return Ok(None);
        };
        let mut branches = Vec::with_capacity(choice.branches.len());
        for (target, probability) in &choice.branches {
            let Some(target) = position.get(target) else {
                return Ok(None);
            };
            branches.push(TimedChainBranch {
                target: *target,
                probability: super::arithmetic::owned_copy(exec, probability)?,
            });
        }
        states.push(TimedChainState {
            state: grid.keys[*state].clone(),
            delay: super::arithmetic::owned_copy(exec, &choice.delay)?,
            action: choice.action.clone(),
            branches,
            goal: false,
        });
    }
    Ok(Some(TimedChain {
        initial: 0,
        value: super::arithmetic::owned_copy(exec, value)?,
        states,
    }))
}

/// The value of the chain `policy` induces: solved here, by this module's own
/// elimination.
fn value_of(
    grid: &Grid,
    policy: &[Option<usize>],
    iterations: &mut IterationBudget<'_>,
    exec: &ItemExec<'_>,
) -> Result<Option<Q>, Stop> {
    let mut restricted: Vec<Option<usize>> = policy.to_vec();
    // States the policy never reaches have no move; drop them from the solve.
    let mut seen = vec![false; grid.goal.len()];
    let mut stack = vec![0_usize];
    while let Some(state) = stack.pop() {
        if std::mem::replace(&mut seen[state], true) {
            continue;
        }
        if !grid.goal[state] {
            let Some(choice) = policy[state].and_then(|at| grid.moves[state].get(at)) else {
                return Ok(None);
            };
            for (target, _) in &choice.branches {
                stack.push(*target);
            }
        }
    }
    for (state, kept) in seen.iter().enumerate() {
        if !kept {
            restricted[state] = None;
        }
    }
    Ok(evaluate(grid, &seen, &restricted, iterations, exec)?.and_then(|values| values[0].clone()))
}

/// The search's result for a stopped exploration or solve.
fn stopped(stop: Stop) -> Search {
    match stop {
        Stop::NativeConstruction(stop) => Search::NativeConstruction(stop),
        Stop::Declined => Search::NotFound,
        Stop::Limit(limit, value) => Search::Limit(limit, value),
        Stop::Cancelled(cause) => Search::Cancelled(cause),
        Stop::Execution(failure) => Search::Execution(failure),
    }
}

/// Search for a chain refuting the claim's bound.
pub(super) fn search(query: &Query<'_, '_, '_>, exec: &ItemExec<'_>) -> Search {
    let mut iterations = IterationBudget {
        visited: 0,
        limit: query.limits.max_iterations,
        cancel: query.cancel,
    };
    let sets = REFINEMENTS
        .iter()
        .map(|refinement| Delays::Grid(*refinement))
        .chain(
            BOUNDARY_OFFSETS
                .iter()
                .map(|offset| Delays::Boundary(*offset)),
        );
    for set in sets {
        let delays = match query.delays(set, &mut iterations, exec) {
            Ok(delays) => delays,
            Err(stop) => return stopped(stop),
        };
        let grid = match query.explore(&delays, &mut iterations, exec) {
            Ok(grid) => grid,
            Err(stop) => return stopped(stop),
        };
        let policy = match climb(
            &grid,
            query.bound,
            query.limits.max_policy_iterations,
            &mut iterations,
            exec,
        ) {
            Ok(Some(policy)) => policy,
            Ok(None) => continue,
            Err(stop) => return stopped(stop),
        };
        let value = match value_of(&grid, &policy, &mut iterations, exec) {
            Ok(Some(value)) => value,
            Ok(None) => continue,
            Err(stop) => return stopped(stop),
        };
        match chain_of(&grid, &policy, &value, exec) {
            Ok(Some(chain)) => return Search::Found(chain),
            Ok(None) => continue,
            Err(failure) => return Search::Execution(failure),
        }
    }
    Search::NotFound
}

/// What the refutation of an expected-elapsed claim by a chain reads.
pub(super) struct Refutation<'r, 's, 'a> {
    pub(super) system: &'r ModelSystem<'a>,
    /// The checker's own subject, which reproduces the chain.
    pub(super) checker: &'r ProbabilityCheckSubject<'r>,
    pub(super) timed: &'r TimedSystem<'s, 'a>,
    pub(super) claim: fsl_replay::ClaimRef<'r>,
    /// The claim's identity, as the caller derived it.
    pub(super) identity: &'r fsl_package_base::ObligationIdentity,
    /// The reference the claim's `over` parameter binds, if it has one.
    pub(super) binding: Option<&'r filament_exact::ObjectReference>,
    pub(super) route: TimedProbabilityRoute,
    pub(super) limits: &'r crate::exact_probabilistic::ExactProbLimits,
    pub(super) document_limits: ProbabilityDocumentLimits,
    pub(super) cancel: &'r Cancel,
    pub(super) subject: SubjectLimits<'r>,
    /// Whether the value route has already failed the bound, so that a stop of
    /// the search settles the item rather than leaving it to that route.
    pub(super) required: bool,
    /// A test-support alteration of the chain before the checker reads it.
    pub(super) tamper: Option<&'r dyn Fn(&mut TimedChain)>,
}

/// FR-922-AC-6: refute the claim's bound by a finite chain the checker
/// accepts. `None` when no chain is found (the caller's route decides); a
/// stop of the search settles the item only where the value route has already
/// failed the bound.
#[implements("FR-922-AC-6")]
pub(super) fn refute(
    request: &Refutation<'_, '_, '_>,
    exec: &ItemExec<'_>,
) -> Option<EngineReport> {
    let ProbForm::MeanTime { bound, until } = &request.claim.form() else {
        return None;
    };
    let query = Query {
        system: request.system,
        timed: request.timed,
        predicate: until,
        binding: request.binding,
        bound,
        limits: request.limits,
        cancel: request.cancel,
    };
    let chain = match search(&query, exec) {
        Search::Found(mut chain) => {
            if let Some(tamper) = request.tamper {
                tamper(&mut chain);
            }
            chain
        }
        Search::NativeConstruction(stop) => {
            return Some(EngineReport::Refused(
                crate::analyze::items::native_construction(stop),
            ))
        }
        Search::NotFound => return None,
        Search::Limit(limit, value) => {
            return request.required.then(|| {
                settled(
                    ExactProbBuildIssue::Limit { limit, value },
                    request.subject,
                    exec,
                )
            });
        }
        Search::Cancelled(cause) => {
            return Some(settled(
                ExactProbBuildIssue::Cancelled(cause),
                request.subject,
                exec,
            ));
        }
        Search::Execution(Fail::Stopped(record)) => return Some(super::stopped(&record)),
        Search::Execution(Fail::Kernel(_)) => return Some(broken()),
    };
    // A chain states exact delays: the plain FR-196 scale, no refinement.
    let scale = crate::exact_probabilistic::timed_certificate_scale(
        request.system,
        request.timed,
        request.claim,
        false,
        exec,
    )
    .ok()?;
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: request.identity.clone(),
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: match bound {
            Bound::AtLeast(_) => ProbabilityObjective::Minimum,
            Bound::AtMost(_) => ProbabilityObjective::Maximum,
        },
        timed: Some(TimedProbabilityObjective {
            route: request.route,
            unit: request.timed.source().unit_node().clone(),
            scale,
            form: TimedProbabilityForm::ExpectedElapsed,
            chain: Some(chain),
        }),
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    let bytes =
        match write_probability_certificate(&document, request.document_limits, request.cancel) {
            Ok(bytes) => bytes,
            Err(error) => return Some(document_failure(error, request.subject, exec)),
        };
    let Some(source_probabilistic) = request.system.input().source_probabilistic else {
        return Some(document_failure(
            ProbabilityDocumentError::IdentityMismatch,
            request.subject,
            exec,
        ));
    };
    let checked = request.checker.reproduce_timed_chain_refutation(
        source_probabilistic.claims(),
        request.identity,
        &bytes,
        request.document_limits,
        request.cancel,
        None,
    );
    Some(match checked {
        Ok(reproduced) => {
            EngineReport::Exact(Box::new(ExactReport::RefutedByChain(Box::new(reproduced))))
        }
        // An honest limit of the checker's replay settles incomplete, naming
        // the bound the checker reads: the document's `states`, which is
        // `exact_prob.max_states`. Any other refusal of the producer's own
        // chain is a disagreement between the two.
        Err(ProbabilityDocumentError::Chain(fsl_replay::ChainRefusal::LimitReached)) => settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: u64::try_from(request.document_limits.states).unwrap_or(u64::MAX),
            },
            request.subject,
            exec,
        ),
        Err(ProbabilityDocumentError::Chain(_)) => broken(),
        Err(error) => document_failure(error, request.subject, exec),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-922-AC-6")]
    #[test]
    fn a_value_crosses_an_upper_bound_only_above_it() {
        let root = crate::test_context::TestRoot::new();
        let exec = ItemExec::new(root.exec(), u64::MAX);
        let bound_value = match ratio(&exec, 39, 10) {
            Ok(value) => match value.checked_copy(exec.bounds(), exec.storage()) {
                Ok(value) => value,
                Err(stop) => std::panic::panic_any(Stop::Execution(Fail::Kernel(Box::new(stop)))),
            },
            Err(stop) => std::panic::panic_any(stop),
        };
        let bound = Bound::AtMost(bound_value);
        let above = match ratio(&exec, 98, 25) {
            Ok(value) => value,
            Err(stop) => std::panic::panic_any(stop),
        };
        let equal = match ratio(&exec, 39, 10) {
            Ok(value) => value,
            Err(stop) => std::panic::panic_any(stop),
        };
        let below = match q_integer(&exec, 3) {
            Ok(value) => value,
            Err(stop) => std::panic::panic_any(stop),
        };
        assert!(match crosses(&bound, &above, &exec) {
            Ok(value) => value,
            Err(stop) => std::panic::panic_any(stop),
        });
        assert!(!match crosses(&bound, &equal, &exec) {
            Ok(value) => value,
            Err(stop) => std::panic::panic_any(stop),
        });
        assert!(!match crosses(&bound, &below, &exec) {
            Ok(value) => value,
            Err(stop) => std::panic::panic_any(stop),
        });
    }

    #[trace("FR-922-AC-6")]
    #[test]
    fn a_value_crosses_a_lower_bound_only_below_it() {
        let root = crate::test_context::TestRoot::new();
        let exec = ItemExec::new(root.exec(), u64::MAX);
        let bound_value = match q_integer(&exec, 2) {
            Ok(value) => match value.checked_copy(exec.bounds(), exec.storage()) {
                Ok(value) => value,
                Err(stop) => std::panic::panic_any(Stop::Execution(Fail::Kernel(Box::new(stop)))),
            },
            Err(stop) => std::panic::panic_any(stop),
        };
        let bound = Bound::AtLeast(bound_value);
        let below = match ratio(&exec, 19, 10) {
            Ok(value) => value,
            Err(stop) => std::panic::panic_any(stop),
        };
        let equal = match q_integer(&exec, 2) {
            Ok(value) => value,
            Err(stop) => std::panic::panic_any(stop),
        };
        assert!(match crosses(&bound, &below, &exec) {
            Ok(value) => value,
            Err(stop) => std::panic::panic_any(stop),
        });
        assert!(!match crosses(&bound, &equal, &exec) {
            Ok(value) => value,
            Err(stop) => std::panic::panic_any(stop),
        });
    }

    /// One state looping to itself with half and reaching the goal with half,
    /// each attempt costing 2: `E = 2 + E/2`, so `E = 4`.
    #[trace("FR-922-AC-6")]
    #[test]
    fn a_policy_over_a_retry_loop_solves_to_twice_its_delay() {
        let root = crate::test_context::TestRoot::new();
        let exec = ItemExec::new(root.exec(), u64::MAX);
        let loop_move = Move {
            delay: match q_integer(&exec, 2) {
                Ok(value) => value,
                Err(stop) => std::panic::panic_any(stop),
            },
            action: "attempt".to_owned(),
            branches: vec![
                (
                    0,
                    match ratio(&exec, 1, 2) {
                        Ok(value) => value,
                        Err(stop) => std::panic::panic_any(stop),
                    },
                ),
                (
                    1,
                    match ratio(&exec, 1, 2) {
                        Ok(value) => value,
                        Err(stop) => std::panic::panic_any(stop),
                    },
                ),
            ],
        };
        let grid = Grid {
            states: Vec::new(),
            keys: vec!["a".to_owned(), "b".to_owned()],
            goal: vec![false, true],
            moves: vec![vec![loop_move], Vec::new()],
        };
        let inside = vec![true, true];
        let policy = vec![Some(0), None];
        let cancel = Cancel::new();
        let mut iterations = IterationBudget {
            visited: 0,
            limit: 100,
            cancel: &cancel,
        };
        let values = match evaluate(&grid, &inside, &policy, &mut iterations, &exec) {
            Ok(Some(values)) => values,
            Ok(None) => panic!("the policy is proper"),
            Err(stop) => std::panic::panic_any(stop),
        };
        let expected = match q_integer(&exec, 4) {
            Ok(value) => value,
            Err(stop) => std::panic::panic_any(stop),
        };
        assert_eq!(values[0], Some(expected));
    }

    /// The same loop under an iteration limit of one visit: the elimination needs two
    /// row visits, so the solve stops naming `max_iterations`.
    #[trace("FR-922-AC-6")]
    #[test]
    fn an_elimination_over_its_iteration_limit_stops_naming_the_iteration_limit() {
        let root = crate::test_context::TestRoot::new();
        let exec = ItemExec::new(root.exec(), u64::MAX);
        let loop_move = Move {
            delay: match q_integer(&exec, 2) {
                Ok(value) => value,
                Err(stop) => std::panic::panic_any(stop),
            },
            action: "attempt".to_owned(),
            branches: vec![
                (
                    0,
                    match ratio(&exec, 1, 2) {
                        Ok(value) => value,
                        Err(stop) => std::panic::panic_any(stop),
                    },
                ),
                (
                    1,
                    match ratio(&exec, 1, 2) {
                        Ok(value) => value,
                        Err(stop) => std::panic::panic_any(stop),
                    },
                ),
            ],
        };
        let grid = Grid {
            states: Vec::new(),
            keys: vec!["a".to_owned(), "b".to_owned()],
            goal: vec![false, true],
            moves: vec![vec![loop_move], Vec::new()],
        };
        let cancel = Cancel::new();
        let mut iterations = IterationBudget {
            visited: 0,
            limit: 1,
            cancel: &cancel,
        };
        let stop = match evaluate(
            &grid,
            &[true, true],
            &[Some(0), None],
            &mut iterations,
            &exec,
        ) {
            Err(stop) => stop,
            Ok(_) => panic!("over the iteration limit"),
        };
        match stop {
            Stop::Limit(ModelCheckLimit::ExactProbMaxIterations, 1) => {}
            other => std::panic::panic_any(other),
        }
    }

    /// A tripped cancellation stops the elimination before it solves.
    #[trace("FR-922-AC-6")]
    #[test]
    fn a_cancelled_elimination_stops_cancelled() {
        let root = crate::test_context::TestRoot::new();
        let exec = ItemExec::new(root.exec(), u64::MAX);
        let grid = Grid {
            states: Vec::new(),
            keys: vec!["a".to_owned(), "b".to_owned()],
            goal: vec![false, true],
            moves: vec![
                vec![Move {
                    delay: match q_integer(&exec, 2) {
                        Ok(value) => value,
                        Err(stop) => std::panic::panic_any(stop),
                    },
                    action: "attempt".to_owned(),
                    branches: vec![(
                        1,
                        match q_integer(&exec, 1) {
                            Ok(value) => value,
                            Err(stop) => std::panic::panic_any(stop),
                        },
                    )],
                }],
                Vec::new(),
            ],
        };
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let mut iterations = IterationBudget {
            visited: 0,
            limit: 100,
            cancel: &cancel,
        };
        let stop = match evaluate(
            &grid,
            &[true, true],
            &[Some(0), None],
            &mut iterations,
            &exec,
        ) {
            Err(stop) => stop,
            Ok(_) => panic!("cancelled"),
        };
        match stop {
            Stop::Cancelled(CancelCause::Requested) => {}
            other => std::panic::panic_any(other),
        }
    }
}
