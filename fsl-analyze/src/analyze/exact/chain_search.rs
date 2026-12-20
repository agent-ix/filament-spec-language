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
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_exact::{CancelCause, Integer};
use fsl_eval::simulation::model::TimedState;
use fsl_replay::{TimedChain, TimedChainBranch, TimedChainState};
use num_integer::Integer as _;
use num_traits::ToPrimitive;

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
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// A chain whose solved value crosses the threshold.
    Found(TimedChain),
    /// No refinement tried gave a crossing value, or the model is outside what
    /// the search reads.
    NotFound,
    /// The exploration reached a product limit.
    Limit(ModelCheckLimit, u64),
    /// The cancellation tripped.
    Cancelled(CancelCause),
}

/// A state one draw reaches: its key, the state and the draw's probability.
type Outcome = (String, TimedState, Rational);

/// One choice at a state: wait `delay`, then run `action`.
struct Move {
    delay: Rational,
    action: String,
    /// Target node and probability, merged by target.
    branches: Vec<(usize, Rational)>,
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
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    Declined,
    Limit(ModelCheckLimit, u64),
    Cancelled(CancelCause),
}

/// The step counter of the whole search, bounded by the run's `max_iterations`
/// (`exact_prob.max_iterations`) and shared by every refinement, with the
/// cancellation polled at every charge. Exploration charges one unit per delay
/// tried and, for each state the grid gains, the width of the equation row that
/// state adds to a solve; an elimination charges one unit per row a step
/// rewrites.
///
/// The exploration charge is what ends a grid with no end: a loop that never
/// resets some clock reaches a new exact valuation on every pass, so such a
/// grid is infinite and the state and transition ceilings alone are far past
/// any system the elimination could solve.
struct SearchWork<'c> {
    spent: u64,
    limit: u64,
    cancel: &'c Cancel,
}

impl SearchWork<'_> {
    fn charge(&mut self, units: usize) -> Result<(), Stop> {
        // A poll is a charge the handle sees, so a cancellation is read here.
        if let Some(cause) = self.cancel.poll().then(|| self.cancel.cause()).flatten() {
            return Err(Stop::Cancelled(cause));
        }
        self.spent = self
            .spent
            .saturating_add(u64::try_from(units).unwrap_or(u64::MAX));
        if self.spent > self.limit {
            return Err(Stop::Limit(
                ModelCheckLimit::ExactProbMaxIterations,
                self.limit,
            ));
        }
        Ok(())
    }
}

fn integer(value: i64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

fn ratio(numerator: i64, denominator: i64) -> Option<Rational> {
    Rational::new(Integer::from(numerator), Integer::from(denominator)).ok()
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
    fn horizon(&self) -> i64 {
        let mut largest = match self.bound {
            Bound::AtLeast(value) | Bound::AtMost(value) => value.clone(),
        };
        for constraint in
            crate::exact_probabilistic::model_constraints::model_constraints(self.timed)
        {
            if *constraint.bound() > largest {
                largest = constraint.bound().clone();
            }
        }
        let whole = largest
            .numerator()
            .as_big()
            .div_floor(largest.denominator().as_big());
        whole
            .to_i64()
            .and_then(|value| value.checked_add(2))
            .unwrap_or(i64::MAX)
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
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Vec<Outcome>>, Stop> {
        let steps = self.timed.steps(delayed, exec).map_err(|_| Stop::Declined)?;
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
                    exec,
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
                        exec,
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
            let key = self.key(post, exec)?;
            if let Some(edge) = merged.iter_mut().find(|edge| edge.0 == key) {
                edge.2 = edge.2.add(&draw.probability);
            } else {
                merged.push((key, post.clone(), draw.probability.clone()));
            }
        }
        Ok(Some(merged))
    }

    /// The delays one exploration offers each state, ascending. The list's
    /// length is charged to `work` before anything is allocated, so a horizon
    /// too large for `exact_prob.max_iterations` (or for `i64`) stops at the
    /// limit and never builds the list.
    fn delays(&self, set: Delays, work: &mut SearchWork<'_>) -> Result<Vec<Rational>, Stop> {
        let horizon = u64::try_from(self.horizon()).unwrap_or(u64::MAX);
        let count = match set {
            Delays::Grid(refinement) => horizon
                .saturating_mul(u64::try_from(refinement).unwrap_or(u64::MAX))
                .saturating_add(1),
            Delays::Boundary(_) => horizon.saturating_mul(4).saturating_add(1),
        };
        work.charge(usize::try_from(count).unwrap_or(usize::MAX))?;
        let horizon = self.horizon();
        let overflow = Stop::Limit(ModelCheckLimit::ExactProbMaxIterations, work.limit);
        let mut delays = Vec::new();
        match set {
            Delays::Grid(refinement) => {
                let last = horizon.checked_mul(refinement).ok_or(overflow)?;
                for tick in 0..=last {
                    delays.push(ratio(tick, refinement).ok_or(Stop::Declined)?);
                }
            }
            Delays::Boundary(offset) => {
                let last = horizon.checked_mul(2).ok_or(overflow)?;
                for half in 0..=last {
                    delays.push(ratio(half, 2).ok_or(Stop::Declined)?);
                }
                for whole in 1..=horizon {
                    let scaled = whole.checked_mul(offset).ok_or(Stop::Declined)?;
                    delays.push(ratio(scaled - 1, offset).ok_or(Stop::Declined)?);
                    delays.push(ratio(scaled + 1, offset).ok_or(Stop::Declined)?);
                }
                delays.sort();
                delays.dedup();
            }
        }
        Ok(delays)
    }

    /// Explore the concrete timed states from the initial one with every
    /// delay in `delays`, charging `work`.
    #[implements("FR-922-AC-6")]
    fn explore(
        &self,
        delays: &[Rational],
        work: &mut SearchWork<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Grid, Stop> {
        let mut starts = self.timed.initial(exec).map_err(Stop::NativeConstruction)?;
        let (Some(start), None) = (starts.pop(), starts.pop()) else {
            return Err(Stop::Declined);
        };
        let max_states = self.limits.model.limits.max_states;
        let max_transitions =
            u64::try_from(self.limits.model.limits.max_transitions).unwrap_or(u64::MAX);
        let mut grid = Grid {
            states: vec![start.clone()],
            keys: vec![self.key(&start, exec)?],
            goal: Vec::new(),
            moves: Vec::new(),
        };
        let mut index: HashMap<String, usize> = HashMap::new();
        index.insert(grid.keys[0].clone(), 0);
        let mut transitions: u64 = 0;
        let mut at = 0;
        while at < grid.states.len() {
            work.charge(1)?;
            let state = grid.states[at].clone();
            let goal = self.is_goal(&state, exec)?;
            grid.goal.push(goal);
            let mut moves = Vec::new();
            if !goal {
                for delay in delays {
                    work.charge(1)?;
                    let Some(delayed) = self
                        .timed
                        .delay(&state, delay, exec)
                        .map_err(|_| Stop::Declined)?
                    else {
                        break;
                    };
                    let actions = self
                        .system
                        .actions(delayed.discrete(), exec)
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
                                    work.charge(grid.states.len())?;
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

/// The states from which some policy reaches the goal with probability 1: the
/// greatest set in which every kept state has a move that stays in the set and
/// can leave toward the goal.
fn almost_sure(grid: &Grid, work: &mut SearchWork<'_>) -> Result<Vec<bool>, Stop> {
    let count = grid.goal.len();
    let mut inside = vec![true; count];
    loop {
        let mut reach: Vec<bool> = grid.goal.clone();
        loop {
            // Both loops are monotone over the grid's states, which the
            // exploration counted; each sweep only reads the cancellation.
            work.charge(0)?;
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
    work: &mut SearchWork<'_>,
) -> Result<Vec<Option<usize>>, Stop> {
    let count = grid.goal.len();
    let mut policy: Vec<Option<usize>> = vec![None; count];
    let mut done: Vec<bool> = grid.goal.clone();
    loop {
        work.charge(0)?;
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
/// `work` when the elimination exceeds its iteration limit or is cancelled.
fn evaluate(
    grid: &Grid,
    inside: &[bool],
    policy: &[Option<usize>],
    work: &mut SearchWork<'_>,
) -> Result<Option<Vec<Option<Rational>>>, Stop> {
    let unknowns: Vec<usize> = (0..grid.goal.len())
        .filter(|state| inside[*state] && !grid.goal[*state])
        .collect();
    work.charge(unknowns.len())?;
    let width = unknowns.len() + 1;
    let Some(mut rows) = equations(grid, policy, &unknowns) else {
        return Ok(None);
    };
    for at in 0..unknowns.len() {
        work.charge(rows.len())?;
        let Some(pivot) = (at..rows.len()).find(|row| !rows[*row][at].is_zero()) else {
            return Ok(None);
        };
        rows.swap(pivot, at);
        let lead = rows[at][at].clone();
        let Some(normalised) = rows[at]
            .iter()
            .map(|cell| cell.div(&lead))
            .collect::<Option<Vec<Rational>>>()
        else {
            return Ok(None);
        };
        for (row_at, row) in rows.iter_mut().enumerate() {
            if row_at == at || row[at].is_zero() {
                continue;
            }
            let factor = row[at].clone();
            for (cell, pivot_cell) in row.iter_mut().zip(&normalised) {
                *cell = cell.sub(&factor.mul(pivot_cell));
            }
        }
        rows[at] = normalised;
    }
    let mut values: Vec<Option<Rational>> = vec![None; grid.goal.len()];
    for (state, goal) in grid.goal.iter().enumerate() {
        if *goal && inside[state] {
            values[state] = Some(integer(0));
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
) -> Option<Vec<Vec<Rational>>> {
    let column = |state: usize| unknowns.iter().position(|at| *at == state);
    let width = unknowns.len() + 1;
    let mut rows: Vec<Vec<Rational>> = Vec::with_capacity(unknowns.len());
    for state in unknowns {
        let choice = &grid.moves[*state][policy[*state]?];
        let mut row = vec![integer(0); width];
        row[column(*state)?] = integer(1);
        for (target, probability) in &choice.branches {
            if let Some(at) = column(*target) {
                row[at] = row[at].sub(probability);
            }
        }
        row[width - 1] = choice.delay.clone();
        rows.push(row);
    }
    Some(rows)
}

/// Whether `value` crosses the claim's threshold: above an upper bound, below
/// a lower one.
fn crosses(bound: &Bound, value: &Rational) -> bool {
    match bound {
        Bound::AtMost(threshold) => value > threshold,
        Bound::AtLeast(threshold) => value < threshold,
    }
}

/// Policy iteration toward the claim's refuting side. `Some` is a policy whose
/// initial value crosses the threshold.
fn climb(
    grid: &Grid,
    bound: &Bound,
    max_iterations: u64,
    work: &mut SearchWork<'_>,
) -> Result<Option<Vec<Option<usize>>>, Stop> {
    let inside = almost_sure(grid, work)?;
    if !inside[0] {
        return Ok(None);
    }
    let maximise = matches!(bound, Bound::AtMost(_));
    let mut policy = proper_policy(grid, &inside, work)?;
    for _ in 0..=max_iterations {
        let Some(values) = evaluate(grid, &inside, &policy, work)? else {
            return Ok(None);
        };
        if values[0]
            .as_ref()
            .is_some_and(|value| crosses(bound, value))
        {
            return Ok(Some(policy));
        }
        let mut improved = false;
        for state in 0..grid.goal.len() {
            if !inside[state] || grid.goal[state] {
                continue;
            }
            let Some(current) = policy[state] else {
                continue;
            };
            let quality = |choice: &Move| -> Option<Rational> {
                let mut total = choice.delay.clone();
                for (target, probability) in &choice.branches {
                    total = total.add(&probability.mul(values[*target].as_ref()?));
                }
                Some(total)
            };
            let Some(mut best) = quality(&grid.moves[state][current]) else {
                continue;
            };
            for (at, choice) in grid.moves[state].iter().enumerate() {
                if !choice.branches.iter().all(|(target, _)| inside[*target]) {
                    continue;
                }
                let Some(candidate) = quality(choice) else {
                    continue;
                };
                let better = if maximise {
                    candidate > best
                } else {
                    candidate < best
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
fn chain_of(grid: &Grid, policy: &[Option<usize>], value: Rational) -> Option<TimedChain> {
    let mut order: Vec<usize> = vec![0];
    let mut position: HashMap<usize, u32> = HashMap::new();
    position.insert(0, 0);
    let mut at = 0;
    while at < order.len() {
        let state = order[at];
        if !grid.goal[state] {
            let choice = &grid.moves[state][policy[state]?];
            for (target, _) in &choice.branches {
                if !position.contains_key(target) {
                    position.insert(*target, u32::try_from(order.len()).ok()?);
                    order.push(*target);
                }
            }
        }
        at += 1;
    }
    let mut states = Vec::with_capacity(order.len());
    for state in &order {
        if grid.goal[*state] {
            states.push(TimedChainState {
                state: grid.keys[*state].clone(),
                delay: integer(0),
                action: String::new(),
                branches: Vec::new(),
                goal: true,
            });
            continue;
        }
        let choice = &grid.moves[*state][policy[*state]?];
        states.push(TimedChainState {
            state: grid.keys[*state].clone(),
            delay: choice.delay.clone(),
            action: choice.action.clone(),
            branches: choice
                .branches
                .iter()
                .map(|(target, probability)| {
                    Some(TimedChainBranch {
                        target: *position.get(target)?,
                        probability: probability.clone(),
                    })
                })
                .collect::<Option<_>>()?,
            goal: false,
        });
    }
    Some(TimedChain {
        initial: 0,
        value,
        states,
    })
}

/// The value of the chain `policy` induces: solved here, by this module's own
/// elimination.
fn value_of(
    grid: &Grid,
    policy: &[Option<usize>],
    work: &mut SearchWork<'_>,
) -> Result<Option<Rational>, Stop> {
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
    Ok(evaluate(grid, &seen, &restricted, work)?.and_then(|values| values[0].clone()))
}

/// The search's result for a stopped exploration or solve.
fn stopped(stop: Stop) -> Search {
    match stop {
        Stop::NativeConstruction(stop) => Search::NativeConstruction(stop),
        Stop::Declined => Search::NotFound,
        Stop::Limit(limit, value) => Search::Limit(limit, value),
        Stop::Cancelled(cause) => Search::Cancelled(cause),
    }
}

/// Search for a chain refuting the claim's bound.
pub(super) fn search(query: &Query<'_, '_, '_>, exec: &mut EvalContext<'_>) -> Search {
    let mut work = SearchWork {
        spent: 0,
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
        let delays = match query.delays(set, &mut work) {
            Ok(delays) => delays,
            Err(stop) => return stopped(stop),
        };
        let grid = match query.explore(&delays, &mut work, exec) {
            Ok(grid) => grid,
            Err(stop) => return stopped(stop),
        };
        let policy = match climb(
            &grid,
            query.bound,
            query.limits.max_policy_iterations,
            &mut work,
        ) {
            Ok(Some(policy)) => policy,
            Ok(None) => continue,
            Err(stop) => return stopped(stop),
        };
        let value = match value_of(&grid, &policy, &mut work) {
            Ok(Some(value)) => value,
            Ok(None) => continue,
            Err(stop) => return stopped(stop),
        };
        if let Some(chain) = chain_of(&grid, &policy, value) {
            return Search::Found(chain);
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
    exec: &mut EvalContext<'_>,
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
            return request
                .required
                .then(|| settled(ExactProbBuildIssue::Limit { limit, value }, request.subject));
        }
        Search::Cancelled(cause) => {
            return Some(settled(
                ExactProbBuildIssue::Cancelled(cause),
                request.subject,
            ));
        }
    };
    // A chain states exact delays: the plain FR-196 scale, no refinement.
    let scale = crate::exact_probabilistic::timed_certificate_scale(
        request.system,
        request.timed,
        request.claim,
        false,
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
            Err(error) => return Some(document_failure(error, request.subject)),
        };
    let Some(source_probabilistic) = request.system.input().source_probabilistic else {
        return Some(document_failure(
            ProbabilityDocumentError::IdentityMismatch,
            request.subject,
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
        ),
        Err(ProbabilityDocumentError::Chain(_)) => broken(),
        Err(error) => document_failure(error, request.subject),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-922-AC-6")]
    #[test]
    fn a_value_crosses_an_upper_bound_only_above_it() {
        let bound = Bound::AtMost(ratio(39, 10).expect("nonzero"));
        assert!(crosses(&bound, &ratio(98, 25).expect("nonzero")));
        assert!(!crosses(&bound, &ratio(39, 10).expect("nonzero")));
        assert!(!crosses(&bound, &integer(3)));
    }

    #[trace("FR-922-AC-6")]
    #[test]
    fn a_value_crosses_a_lower_bound_only_below_it() {
        let bound = Bound::AtLeast(integer(2));
        assert!(crosses(&bound, &ratio(19, 10).expect("nonzero")));
        assert!(!crosses(&bound, &integer(2)));
    }

    /// One state looping to itself with half and reaching the goal with half,
    /// each attempt costing 2: `E = 2 + E/2`, so `E = 4`.
    #[trace("FR-922-AC-6")]
    #[test]
    fn a_policy_over_a_retry_loop_solves_to_twice_its_delay() {
        let loop_move = Move {
            delay: integer(2),
            action: "attempt".to_owned(),
            branches: vec![
                (0, ratio(1, 2).expect("nonzero")),
                (1, ratio(1, 2).expect("nonzero")),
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
        let mut work = SearchWork {
            spent: 0,
            limit: 100,
            cancel: &cancel,
        };
        let values = evaluate(&grid, &inside, &policy, &mut work)
            .ok()
            .flatten()
            .expect("proper");
        assert_eq!(values[0], Some(integer(4)));
    }

    /// The same loop under an iteration limit of one unit: the elimination needs two
    /// unknown-row charges, so the solve stops naming `max_iterations`.
    #[trace("FR-922-AC-6")]
    #[test]
    fn an_elimination_over_its_iteration_limit_stops_naming_the_iteration_limit() {
        let loop_move = Move {
            delay: integer(2),
            action: "attempt".to_owned(),
            branches: vec![
                (0, ratio(1, 2).expect("nonzero")),
                (1, ratio(1, 2).expect("nonzero")),
            ],
        };
        let grid = Grid {
            states: Vec::new(),
            keys: vec!["a".to_owned(), "b".to_owned()],
            goal: vec![false, true],
            moves: vec![vec![loop_move], Vec::new()],
        };
        let cancel = Cancel::new();
        let mut work = SearchWork {
            spent: 0,
            limit: 1,
            cancel: &cancel,
        };
        let stop = evaluate(&grid, &[true, true], &[Some(0), None], &mut work)
            .expect_err("over the iteration limit");
        assert!(matches!(
            stop,
            Stop::Limit(ModelCheckLimit::ExactProbMaxIterations, 1)
        ));
    }

    /// A tripped cancellation stops the elimination before it solves.
    #[trace("FR-922-AC-6")]
    #[test]
    fn a_cancelled_elimination_stops_cancelled() {
        let grid = Grid {
            states: Vec::new(),
            keys: vec!["a".to_owned(), "b".to_owned()],
            goal: vec![false, true],
            moves: vec![
                vec![Move {
                    delay: integer(2),
                    action: "attempt".to_owned(),
                    branches: vec![(1, integer(1))],
                }],
                Vec::new(),
            ],
        };
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let mut work = SearchWork {
            spent: 0,
            limit: 100,
            cancel: &cancel,
        };
        let stop =
            evaluate(&grid, &[true, true], &[Some(0), None], &mut work).expect_err("cancelled");
        assert!(matches!(stop, Stop::Cancelled(_)));
    }
}
