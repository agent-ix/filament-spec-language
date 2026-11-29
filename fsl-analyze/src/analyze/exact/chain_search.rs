// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's search for the refuting chain of an expected-elapsed claim
//! (FR-922-AC-6, FR-921, QSL-3495 design 6a, ruling Q24).
//!
//! The search explores the model's concrete timed states on the delay grid
//! `1/N` through [`TimedSystem`] alone, solves the induced Markov decision
//! process by policy iteration in exact rationals and, when the solved
//! policy's value crosses the claim's threshold, states the policy as a finite
//! chain. `N` is raised until the value crosses or the limits stop the
//! search. Nothing here reads the checker: replay trusts none of it.

use std::collections::HashMap;

use super::*;
use filament_exact::{CancelCause, Integer};
use fsl_eval::simulation::model::TimedState;
use fsl_replay::{TimedChain, TimedChainBranch, TimedChainState};
use fsl_semantics::check::CheckedPredicate;
use num_integer::Integer as _;
use num_traits::ToPrimitive;

/// The refinements `N` the search tries, in order.
const REFINEMENTS: [i64; 7] = [1, 2, 4, 8, 16, 32, 64];

/// The most states a policy solve eliminates over; larger sets stop the
/// search at the state limit.
const SOLVE_STATES: usize = 256;

/// What the search found.
pub(super) enum Search {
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
    Declined,
    Limit(ModelCheckLimit, u64),
    Cancelled(CancelCause),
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
        for constraint in crate::exact_probabilistic::model_constraints(self.timed) {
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

    fn is_goal(&self, state: &TimedState) -> Result<bool, Stop> {
        let readings = self
            .system
            .state_predicates_with_cancel(
                state.discrete(),
                &[(self.predicate, self.binding)],
                self.cancel,
            )
            .map_err(|_| Stop::Declined)?;
        match readings.as_slice() {
            [fsl_eval::simulation::model::PredicateReading::True] => Ok(true),
            [fsl_eval::simulation::model::PredicateReading::False] => Ok(false),
            _ => Err(Stop::Declined),
        }
    }

    fn key(&self, state: &TimedState) -> Result<String, Stop> {
        self.timed
            .state_key(state)
            .map(|key| key.hex())
            .map_err(|_| Stop::Declined)
    }

    /// The states one action's draws reach from `delayed`, merged by key, in
    /// draw order; `None` for an action the checker could not name or read.
    fn outcomes(
        &self,
        delayed: &TimedState,
        action: &fsl_eval::simulation::model::Action,
    ) -> Result<Option<Vec<Outcome>>, Stop> {
        let steps = self.timed.steps(delayed).map_err(|_| Stop::Declined)?;
        let mut merged: Vec<Outcome> = Vec::new();
        for draw in &action.draws {
            let [(transition, discrete_post)] = draw.successors.as_slice() else {
                return Ok(None);
            };
            let wanted = self
                .system
                .state_key(discrete_post, fsl_foundation::IdentityLimits::default())
                .map_err(|_| Stop::Declined)?;
            let reached = steps.iter().find_map(|(step, post)| {
                let same = step.transition() == transition
                    && self
                        .system
                        .state_key(post.discrete(), fsl_foundation::IdentityLimits::default())
                        .is_ok_and(|key| key.0 == wanted.0);
                same.then_some(post)
            });
            let Some(post) = reached else {
                return Ok(None);
            };
            let key = self.key(post)?;
            if let Some(edge) = merged.iter_mut().find(|edge| edge.0 == key) {
                edge.2 = edge.2.add(&draw.probability);
            } else {
                merged.push((key, post.clone(), draw.probability.clone()));
            }
        }
        Ok(Some(merged))
    }

    /// Explore the concrete timed states from the initial one with every
    /// delay of the grid `1/refinement`.
    fn explore(&self, refinement: i64) -> Result<Grid, Stop> {
        let mut starts = self.timed.initial();
        let (Some(start), None) = (starts.pop(), starts.pop()) else {
            return Err(Stop::Declined);
        };
        let max_states = self.limits.model.limits.max_states;
        let max_transitions =
            u64::try_from(self.limits.model.limits.max_transitions).unwrap_or(u64::MAX);
        let ticks = self
            .horizon()
            .checked_mul(refinement)
            .ok_or(Stop::Declined)?;
        let mut grid = Grid {
            states: vec![start.clone()],
            keys: vec![self.key(&start)?],
            goal: Vec::new(),
            moves: Vec::new(),
        };
        let mut index: HashMap<String, usize> = HashMap::new();
        index.insert(grid.keys[0].clone(), 0);
        let mut transitions: u64 = 0;
        let mut at = 0;
        while at < grid.states.len() {
            if let Some(cause) = self.cancel.tripped() {
                return Err(Stop::Cancelled(cause));
            }
            let state = grid.states[at].clone();
            let goal = self.is_goal(&state)?;
            grid.goal.push(goal);
            let mut moves = Vec::new();
            if !goal {
                for tick in 0..=ticks {
                    let delay = ratio(tick, refinement).ok_or(Stop::Declined)?;
                    let Some(delayed) = self
                        .timed
                        .delay(&state, &delay)
                        .map_err(|_| Stop::Declined)?
                    else {
                        break;
                    };
                    let actions = self
                        .system
                        .actions_with_cancel(delayed.discrete(), self.cancel)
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
                        let Some(outcomes) = self.outcomes(&delayed, action)? else {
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
fn almost_sure(grid: &Grid) -> Vec<bool> {
    let count = grid.goal.len();
    let mut inside = vec![true; count];
    loop {
        let mut reach: Vec<bool> = grid.goal.clone();
        loop {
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
            return inside;
        }
        inside = reach;
    }
}

/// A policy that reaches the goal with probability 1 from every state of
/// `inside`: each state's first move that stays inside and enters a state
/// proven earlier.
fn proper_policy(grid: &Grid, inside: &[bool]) -> Vec<Option<usize>> {
    let count = grid.goal.len();
    let mut policy: Vec<Option<usize>> = vec![None; count];
    let mut done: Vec<bool> = grid.goal.clone();
    loop {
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
            return policy;
        }
    }
}

/// The expected elapsed time of `policy` from every state of `inside`, by
/// exact elimination; `None` when the policy is improper or too large.
fn evaluate(
    grid: &Grid,
    inside: &[bool],
    policy: &[Option<usize>],
) -> Option<Vec<Option<Rational>>> {
    let unknowns: Vec<usize> = (0..grid.goal.len())
        .filter(|state| inside[*state] && !grid.goal[*state])
        .collect();
    if unknowns.len() > SOLVE_STATES {
        return None;
    }
    let column = |state: usize| unknowns.iter().position(|at| *at == state);
    let width = unknowns.len() + 1;
    let mut rows: Vec<Vec<Rational>> = Vec::with_capacity(unknowns.len());
    for state in &unknowns {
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
    for at in 0..unknowns.len() {
        let pivot = (at..rows.len()).find(|row| !rows[*row][at].is_zero())?;
        rows.swap(pivot, at);
        let lead = rows[at][at].clone();
        let normalised: Vec<Rational> = rows[at]
            .iter()
            .map(|cell| cell.div(&lead))
            .collect::<Option<_>>()?;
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
    Some(values)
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
    cancel: &Cancel,
) -> Result<Option<Vec<Option<usize>>>, CancelCause> {
    let inside = almost_sure(grid);
    if !inside[0] {
        return Ok(None);
    }
    let maximise = matches!(bound, Bound::AtMost(_));
    let mut policy = proper_policy(grid, &inside);
    for _ in 0..=max_iterations {
        if let Some(cause) = cancel.tripped() {
            return Err(cause);
        }
        let Some(values) = evaluate(grid, &inside, &policy) else {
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
fn value_of(grid: &Grid, policy: &[Option<usize>]) -> Option<Rational> {
    let reachable = vec![true; grid.goal.len()];
    let mut restricted: Vec<Option<usize>> = policy.to_vec();
    // States the policy never reaches have no move; drop them from the solve.
    let mut seen = vec![false; grid.goal.len()];
    let mut stack = vec![0_usize];
    while let Some(state) = stack.pop() {
        if std::mem::replace(&mut seen[state], true) {
            continue;
        }
        if !grid.goal[state] {
            for (target, _) in &grid.moves[state][policy[state]?].branches {
                stack.push(*target);
            }
        }
    }
    for (state, kept) in seen.iter().enumerate() {
        if !kept {
            restricted[state] = None;
        }
    }
    let inside: Vec<bool> = seen.iter().zip(&reachable).map(|(a, b)| *a && *b).collect();
    evaluate(grid, &inside, &restricted)?[0].clone()
}

/// Search for a chain refuting the claim's bound.
pub(super) fn search(query: &Query<'_, '_, '_>) -> Search {
    for refinement in REFINEMENTS {
        let grid = match query.explore(refinement) {
            Ok(grid) => grid,
            Err(Stop::Declined) => return Search::NotFound,
            Err(Stop::Limit(limit, value)) => return Search::Limit(limit, value),
            Err(Stop::Cancelled(cause)) => return Search::Cancelled(cause),
        };
        let policy = match climb(
            &grid,
            query.bound,
            query.limits.max_policy_iterations,
            query.cancel,
        ) {
            Ok(Some(policy)) => policy,
            Ok(None) => continue,
            Err(cause) => return Search::Cancelled(cause),
        };
        let Some(value) = value_of(&grid, &policy) else {
            continue;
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
    pub(super) timed: &'r TimedSystem<'s, 'a>,
    pub(super) claim: &'r fsl_semantics::check::CheckedProbabilisticClaim,
    pub(super) route: TimedProbabilityRoute,
    pub(super) limits: &'r crate::exact_probabilistic::ExactProbLimits,
    pub(super) document_limits: ProbabilityDocumentLimits,
    pub(super) work: &'r WorkScope,
    pub(super) cancel: &'r Cancel,
    pub(super) subject: SubjectLimits<'r>,
    /// Whether the value route has already failed the bound, so that a stop of
    /// the search settles the item rather than leaving it to that route.
    pub(super) required: bool,
    /// A test-support alteration of the chain before the checker reads it.
    pub(super) tamper: Option<&'r dyn Fn(&mut TimedChain)>,
}

/// FR-922-AC-6: refute the claim's bound by a finite chain the checker
/// accepts. `None` when no chain is found (the caller's route decides).
#[implements("FR-922-AC-6", "FR-922-AC-7")]
pub(super) fn refute(request: &Refutation<'_, '_, '_>) -> Option<EngineReport> {
    let ProbForm::MeanTime { bound, until } = &request.claim.form else {
        return None;
    };
    let binding = claim_binding(request.system, request.claim)
        .ok()?
        .map(|binding| binding.reference);
    let query = Query {
        system: request.system,
        timed: request.timed,
        predicate: until,
        binding: binding.as_ref(),
        bound,
        limits: request.limits,
        cancel: request.cancel,
    };
    let chain = match search(&query) {
        Search::Found(mut chain) => {
            if let Some(tamper) = request.tamper {
                tamper(&mut chain);
            }
            chain
        }
        Search::NotFound => return None,
        Search::Limit(limit, value) => {
            return request.required.then(|| {
                settled(
                    &ExactProbBuildIssue::Limit { limit, value },
                    request.subject,
                )
            });
        }
        Search::Cancelled(cause) => {
            return Some(settled(
                &ExactProbBuildIssue::Cancelled(cause),
                request.subject,
            ));
        }
    };
    let identity = fsl_replay::probabilistic_claim_identity(request.claim).ok()?;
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
        identity: identity.clone(),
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
            unit: request.timed.source().unit_node.clone(),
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
    let checked = fsl_replay::reproduce_timed_chain_refutation(
        request.system,
        request.system.input().probabilistic.claims(),
        &identity,
        &bytes,
        request.document_limits,
        request.cancel,
        Some(request.work),
    );
    Some(match checked {
        Ok(reproduced) => {
            EngineReport::Exact(Box::new(ExactReport::RefutedByChain(Box::new(reproduced))))
        }
        // An honest limit of the checker's replay settles incomplete, naming
        // the setting; any other refusal of the producer's own chain is a
        // disagreement between the two.
        Err(ProbabilityDocumentError::Chain(fsl_replay::ChainRefusal::LimitReached)) => settled(
            &ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: u64::try_from(request.limits.model.limits.max_states).unwrap_or(u64::MAX),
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
        let values = evaluate(&grid, &inside, &policy).expect("proper");
        assert_eq!(values[0], Some(integer(4)));
    }
}
