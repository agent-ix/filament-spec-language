// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-202 subsystem counterexamples for a failing unwindowed `eventually`,
//! `until`, `always` or expected-reward claim. EN-5 selects the witness
//! scheduler (none under a workload), solves the chain it induces, writes a
//! `lower` or `upper`
//! certificate over that chain and settles `refuted` only after the core's
//! independent replay reproduces it.

use super::candidate::{rational_bytes, sort, CandidateBudget};
use super::*;
use crate::exact_probabilistic::Fail;
use crate::exact_probabilistic::ItemExec;
use crate::exact_probabilistic::{
    avoiding_policy, bottom_components, decide_reachability, decide_until, induced_chain,
    policy_action, ExactProbLimits, ProbStateId, ProductAction,
};
use fsl_replay::{subsystem_from_value_bound, SubsystemBoundKind};
use ix_trace_rs::implements;

enum Role {
    /// A failing `>=` unwindowed state event: a lower bound on its violation.
    Avoidance(Boundary),
    /// `expected ... <= θ`: a lower bound on the expected reward.
    RewardLower,
    /// `expected ... >= θ`: a proper upper bound on the expected reward.
    RewardUpper,
}

/// Values, optional ranks and scheduler of one induced-chain certificate.
struct Evidence {
    values: Vec<(usize, Rational)>,
    ranks: Option<Vec<(usize, u64)>>,
}

#[implements("FR-203-AC-31")]
#[implements("FR-203-AC-32")]
#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
#[allow(clippy::too_many_arguments)]
#[implements("FR-621-AC-37")]
pub(super) fn refute(
    system: &ModelSystem<'_>,
    checker: &ProbabilityCheckSubject<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    product: &ProbProduct,
    policy: &[Option<usize>],
    start: ProbStateId,
    values: &[ExtRational],
    binding: Option<&ObjectReference>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
    budget: &mut CandidateBudget,
    item: &mut ItemExec<'_>,
    tamper: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let label = |state: usize, at: usize| {
        product
            .labels
            .get(state)
            .and_then(|labels| labels.get(at))
            .copied()
            .unwrap_or(false)
    };
    let stutters = |state: ProbStateId| {
        product
            .outgoing(state)
            .iter()
            .all(|edge| matches!(edge.choice, ProductAction::TerminalStutter))
    };
    let count = product.states.len();
    let (role, threshold) = match &claim.form() {
        ProbForm::Reach { bound, target } => {
            let (accepting, threshold) = match bound {
                Bound::AtLeast(threshold) => (false, threshold),
                Bound::AtMost(threshold) => (true, threshold),
            };
            let boundary = match target {
                ReachTarget::Eventually(_) => {
                    let success = (0..count).map(|state| label(state, 0)).collect::<Vec<_>>();
                    Boundary {
                        stop: success.clone(),
                        success,
                        undecided_accepts: false,
                        accepting,
                    }
                }
                ReachTarget::Until(..) => {
                    let success = (0..count).map(|state| label(state, 1)).collect::<Vec<_>>();
                    let stop = product
                        .ids()
                        .map(|state| {
                            let index = state.index();
                            success[index] || !label(index, 0) || stutters(state)
                        })
                        .collect();
                    Boundary {
                        success,
                        stop,
                        undecided_accepts: false,
                        accepting,
                    }
                }
                ReachTarget::Always(_) => Boundary {
                    success: product
                        .ids()
                        .map(|state| label(state.index(), 0) && stutters(state))
                        .collect(),
                    stop: product
                        .ids()
                        .map(|state| !label(state.index(), 0) || stutters(state))
                        .collect(),
                    undecided_accepts: true,
                    accepting,
                },
            };
            (Role::Avoidance(boundary), threshold)
        }
        ProbForm::Probability {
            bound,
            event:
                Event::Formula {
                    formula,
                    timed_horizon: None,
                    ..
                },
        } if super::is_unbounded_eventually_formula(formula) => {
            let (accepting, threshold) = match bound {
                Bound::AtLeast(threshold) => (false, threshold),
                Bound::AtMost(threshold) => (true, threshold),
            };
            let success = (0..count).map(|state| label(state, 0)).collect::<Vec<_>>();
            let boundary = Boundary {
                stop: success.clone(),
                success,
                undecided_accepts: false,
                accepting,
            };
            (Role::Avoidance(boundary), threshold)
        }
        ProbForm::ExpectedReward {
            bound: Bound::AtMost(threshold),
            ..
        } => (Role::RewardLower, threshold),
        ProbForm::ExpectedReward {
            bound: Bound::AtLeast(threshold),
            ..
        } => (Role::RewardUpper, threshold),
        _ => return not_yet(NOT_YET),
    };
    let target = (0..count).map(|state| label(state, 0)).collect::<Vec<_>>();
    let stop = match &role {
        Role::Avoidance(boundary) => boundary.stop.clone(),
        Role::RewardLower | Role::RewardUpper => target.clone(),
    };
    let every = matches!(claim.scheduler(), ProbScheduler::Every);
    // Where the optimum is already extreme the solver's choice may be any
    // value-preserving action; keep the witness inside that region so the
    // undecided bottom component it reaches realizes the extreme. Under a
    // fairness set the caller's policy is already the checked fair one
    // (FR-200), and another value-preserving action may be unfair.
    let region = |extreme: i64, item: &mut ItemExec<'_>| -> Result<Vec<bool>, Fail> {
        let extreme =
            super::arithmetic::from_integer(item, &filament_exact::Integer::from(extreme))?;
        values
            .iter()
            .map(|value| match value {
                ExtRational::Finite(value) => {
                    Ok(super::arithmetic::compare(item, value, &extreme)?
                        != std::cmp::Ordering::Equal)
                }
                ExtRational::PlusInfinity => Ok(true),
            })
            .collect()
    };
    let solver_failure = |stop: Stop, item: &ItemExec<'_>| match stop {
        Stop::Solver(error) => unbounded_failure(error, limits, subject, item),
        Stop::Document(error) => document_failure(error, subject, item),
        Stop::Kernel => broken(),
    };
    let selected = match &role {
        Role::Avoidance(boundary)
            if every
                && claim.fairness().is_empty()
                && boundary.accepting == boundary.undecided_accepts =>
        {
            let region = match region(i64::from(boundary.accepting), item) {
                Ok(region) => region,
                Err(Fail::Stopped(record)) => return stopped(&record),
                Err(Fail::Kernel(_)) => return broken(),
            };
            avoiding_policy(product, &region, policy, false, item).map_err(Stop::from)
        }
        Role::RewardLower if every => {
            avoiding_policy(product, &target, policy, true, item).map_err(Stop::from)
        }
        _ => Ok(policy.to_vec()),
    };
    let selected = match selected {
        Ok(selected) => selected,
        Err(stop) => return solver_failure(stop, item),
    };
    let chain = match induced_chain(product, &selected, item) {
        Ok(chain) => chain,
        Err(crate::exact_probabilistic::WitnessError::Stopped(stop)) => {
            return stopped(&stop.0)
        }
        Err(_) => return broken(),
    };
    let reached = match reached(&chain, start, &stop, budget, item) {
        Ok(reached) => reached,
        Err(error) => return document_failure(error, subject, item),
    };
    let evidence = match &role {
        Role::Avoidance(boundary) => avoidance(
            &chain, start, boundary, &reached, threshold, limits, cancel, budget, item,
        ),
        Role::RewardLower | Role::RewardUpper => {
            let ProbForm::ExpectedReward { reward, .. } = &claim.form() else {
                return broken();
            };
            reward_bound(
                &chain,
                start,
                &target,
                &reached,
                reward.as_str(),
                threshold,
                matches!(role, Role::RewardUpper),
                limits,
                cancel,
                budget,
                item,
            )
        }
    };
    let evidence = match evidence {
        Ok(evidence) => evidence,
        // The claim was refuted (this route runs only for a bound the solved
        // values violate) yet the selected chain does not refute it: the
        // solver and the chain disagree, the engine's own fault.
        Err(stop) => return solver_failure(stop, item),
    };
    let evidence = match require_witness(evidence) {
        Ok(evidence) => evidence,
        Err(report) => return *report,
    };
    fn state_key(
        product: &ProbProduct,
        binding: Option<&ObjectReference>,
        budget: &mut CandidateBudget,
        item: &mut ItemExec<'_>,
        state: usize,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        let model = &product
            .states
            .get(state)
            .ok_or(ProbabilityDocumentError::Malformed)?
            .model;
        budget.key(item, binding, model)
    }
    let key = |budget: &mut CandidateBudget, item: &mut ItemExec<'_>, state: usize| {
        state_key(product, binding, budget, item, state)
    };
    let mut values = Vec::new();
    for (state, value) in &evidence.values {
        if !reached.get(*state).copied().unwrap_or(false) {
            continue;
        }
        if let Err(error) = budget.reserve(item, rational_bytes(value)) {
            return document_failure(error, subject, item);
        }
        let value = match super::arithmetic::owned_copy(item, value) {
            Ok(value) => value,
            Err(error) => {
                return document_failure(candidate::arithmetic_error(error), subject, item)
            }
        };
        match key(budget, item, *state) {
            Ok(state) => values.push(ExactProbabilityValue { state, value }),
            Err(error) => return document_failure(error, subject, item),
        }
    }
    if let Err(error) = sort(&mut values, |row| &row.state, item) {
        return document_failure(error, subject, item);
    }
    }
    let ranking = match &evidence.ranks {
        None => None,
        Some(ranks) => {
            let mut rows = Vec::new();
            for (state, rank) in ranks {
                if !reached.get(*state).copied().unwrap_or(false) {
                    continue;
                }
                match key(budget, item, *state) {
                    Ok(state) => rows.push((state, *rank)),
                    Err(error) => return document_failure(error, subject, item),
                }
            }
            if let Err(error) = sort(&mut rows, |row| &row.0, item) {
                return document_failure(error, subject, item);
            }
            }
            Some(rows)
        }
    };
    let mut scheduler = Vec::new();
    let mut spelled = Vec::new();
    if every {
        for state in product.ids() {
            if !reached[state.index()] || stop[state.index()] {
                continue;
            }
            let action = match policy_action(product, state, &selected, item) {
                Ok(action) => action,
                Err(crate::exact_probabilistic::WitnessError::Stopped(stop)) => {
                    return stopped(&stop.0)
                }
                Err(crate::exact_probabilistic::WitnessError::Limit { limit, value }) => {
                    return settled(ExactProbBuildIssue::Limit { limit, value }, subject, item)
                }
                Err(_) => return broken(),
            };
            let Some(action) = action else {
                continue;
            };
            let ProductAction::Identity(identity) = &action else {
                // Terminal stutter has no scheduler entry; other actions
                // belong to products this role does not refute.
                if matches!(
                    action,
                    ProductAction::TerminalStutter | ProductAction::PostState(_)
                ) {
                    continue;
                }
                return not_yet(NOT_YET);
            };
            let state_key = match key(budget, item, state.index()) {
                Ok(state_key) => state_key,
                Err(error) => return document_failure(error, subject, item),
            };
            let owned_identity = match system.clone_scheduled_identity_with_budget(
                identity,
                system.identity_limits(),
                &item.ctx(),
            ) {
                Ok(identity) => identity,
                Err(_) => return broken(),
            };
            let schedule = match fsl_replay::Schedule::of(system, &owned_identity) {
                Ok(schedule) => schedule,
                Err(error) => return document_failure(schedule_failure(error), subject, item),
            };
            spelled.push((
                fsl_eval::simulation::StateKey::from_canonical_bytes(state_key.as_bytes().to_vec()),
                owned_identity,
            ));
            scheduler.push((
                state_key,
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                    fsl_replay::ProductAction::Identity(schedule),
                ),
            ));
        }
        scheduler.sort_by(|a, b| a.0.cmp(&b.0));
    }
    let obligation = match crate::engine_kernel::claim_identity::claim_identity(claim) {
        Ok(item) => item,
        Err(error) => return graph_failure_at_claim(error, limits, subject, Some(claim), item),
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let base = match subsystem_base(
        system,
        claim,
        product,
        &obligation,
        start,
        &stop,
        &label,
        &stutters,
        document_limits,
        budget,
        item,
        &mut |budget, item, state| key(budget, item, state),
    ) {
        Ok(base) => base,
        Err(error) => return document_failure(error, subject, item),
    };
    let subsystem = match subsystem_from_value_bound(
        &base,
        if matches!(role, Role::RewardUpper) {
            SubsystemBoundKind::Upper
        } else {
            SubsystemBoundKind::Lower
        },
        &values,
        ranking.as_deref(),
        document_limits,
        cancel,
        None,
    ) {
        Ok(subsystem) => subsystem,
        Err(error) => return document_failure(error, subject, item),
    };
    let initial_key = match key(budget, item, start.index()) {
        Ok(initial_key) => initial_key,
        Err(error) => return document_failure(error, subject, item),
    };
    let initial_state = match super::model_initial_state(system, product, start, item) {
        Ok(Some(initial)) => initial,
        Ok(None) => return broken(),
        Err(stop) => {
            return EngineReport::Refused(crate::analyze::items::native_construction(stop))
        }
    };
    let mut witness = ProbabilisticCounterexample {
        item: item.clone(),
        binding: binding.cloned(),
        instance: None,
        initial: initial_state,
        initial_key,
        scheduler,
        paths: Vec::new(),
        subsystem: Some(Box::new(subsystem)),
    };
    if let Some(tamper) = tamper {
        tamper(&mut witness);
    }
    finish_replay(
        checker.replay_witness(
            &item,
            &witness,
            accounting::replay(accounting, limits),
            cancel,
        ),
        claim,
        system,
        ReplayWitness {
            witness: &witness,
            scheduler: &spelled,
        },
        limits,
        subject,
        cancel,
        item,
    )
}

/// Why producing a subsystem counterexample stopped.
enum Stop {
    /// An exact solve on the induced chain.
    Solver(UnboundedError),
    /// Cancellation, a stop of the execution context or candidate storage.
    Document(ProbabilityDocumentError),
    /// A kernel refusal, which is not a bounded stop.
    Kernel,
}

impl From<UnboundedError> for Stop {
    fn from(error: UnboundedError) -> Self {
        Self::Solver(error)
    }
}

impl From<ProbabilityDocumentError> for Stop {
    fn from(error: ProbabilityDocumentError) -> Self {
        Self::Document(error)
    }
}

impl From<Fail> for Stop {
    fn from(failure: Fail) -> Self {
        match failure {
            Fail::Stopped(record) => Self::Document(ProbabilityDocumentError::Stopped(record)),
            Fail::Kernel(_) => Self::Kernel,
        }
    }
}

/// The scheduler objective the claim fixes (FR-198): a workload has one
/// distribution; every scheduler takes the minimum for `>=` and the maximum
/// for `<=`.
fn claim_objective(scheduler: &ProbScheduler, bound: &Bound) -> ProbabilityObjective {
    match (scheduler, bound) {
        (ProbScheduler::Workload(_), _) => ProbabilityObjective::Workload,
        (ProbScheduler::Every, Bound::AtLeast(_)) => ProbabilityObjective::Minimum,
        (ProbScheduler::Every, Bound::AtMost(_)) => ProbabilityObjective::Maximum,
    }
}

/// The base objective of FR-203's counterexample-role certificate, from the
/// producer's own product: the stopped graph is every state reached from
/// `start` by a positive edge without leaving a `stop` state, its targets
/// the accepting stopped states, and for an `until` or `always` event its
/// failures; an expected reward names its declared reward and unit. The
/// checker derives the same base from its own graph and compares them.
#[implements("FR-203-AC-31", "FR-203-AC-38")]
#[allow(clippy::too_many_arguments)]
#[implements("FR-940-AC-39")]
fn subsystem_base(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    product: &ProbProduct,
    identity: &fsl_package_base::ObligationIdentity,
    start: ProbStateId,
    stop: &[bool],
    label: &dyn Fn(usize, usize) -> bool,
    stutters: &dyn Fn(ProbStateId) -> bool,
    limits: ProbabilityDocumentLimits,
    budget: &mut CandidateBudget,
    item: &mut ItemExec<'_>,
    key: &mut dyn FnMut(
        &mut CandidateBudget,
        &mut ItemExec<'_>,
        usize,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    let reached = reached(product, start, stop, budget, item)?;
    let (bound, event) = match &claim.form() {
        ProbForm::Reach {
            bound,
            target: ReachTarget::Until(..),
        } => (bound, Some(fsl_replay::ProbabilityStateEvent::Until)),
        ProbForm::Reach {
            bound,
            target: ReachTarget::Always(_),
        } => (bound, Some(fsl_replay::ProbabilityStateEvent::Always)),
        ProbForm::Reach { bound, .. }
        | ProbForm::Probability { bound, .. }
        | ProbForm::ExpectedReward { bound, .. } => (bound, None),
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    // `until`'s target is its second label; every other form's is its first.
    let success = |id: ProbStateId| match event {
        Some(fsl_replay::ProbabilityStateEvent::Until) => label(id.index(), 1),
        Some(fsl_replay::ProbabilityStateEvent::Always) => label(id.index(), 0) && stutters(id),
        None => label(id.index(), 0),
    };
    let failure = |state: usize| match event {
        Some(fsl_replay::ProbabilityStateEvent::Until) => !label(state, 1) && !label(state, 0),
        Some(fsl_replay::ProbabilityStateEvent::Always) => !label(state, 0),
        None => false,
    };
    let mut targets = Vec::new();
    let mut failures = Vec::new();
    for state in product.ids() {
        step(budget, item)?;
        let index = state.index();
        if !reached[index] {
            continue;
        }
        if success(state) {
            targets.push(key(budget, item, index)?);
        } else if failure(index) {
            failures.push(key(budget, item, index)?);
        }
    }
    sort(&mut targets, |key| key, item)?;
    targets.dedup();
    sort(&mut failures, |key| key, item)?;
    failures.dedup();
    let reward = match &claim.form() {
        ProbForm::ExpectedReward { reward, .. } => {
            let mut storage = 0;
            let objective = super::reward_admission::reward_objective(
                system,
                claim,
                reward,
                limits,
                item.cancel(),
                item,
                &mut storage,
            )?;
            Some(objective)
        }
        _ => None,
    };
    let workload = matches!(claim.scheduler(), ProbScheduler::Workload(_));
    Ok(ProbabilityCertificateDocument {
        cyclic_dtmc: workload && event.is_none(),
        identity: identity.clone(),
        targets,
        event,
        failures,
        reward,
        optimization: claim_objective(claim.scheduler(), bound),
        timed: None,
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    })
}

/// Poll the route's cancellation and deadline between graph steps.
fn step(budget: &mut CandidateBudget, item: &mut ItemExec<'_>) -> Result<(), ProbabilityDocumentError> {
    budget.poll(item).map_err(|_| budget.denied())
}

/// The states the chain reaches from `start`, stopping at targets.
#[implements("FR-203-AC-38")]
fn reached(
    chain: &ProbProduct,
    start: ProbStateId,
    target: &[bool],
    budget: &mut CandidateBudget,
    item: &mut ItemExec<'_>,
) -> Result<Vec<bool>, ProbabilityDocumentError> {
    let mut reached = vec![false; chain.states.len()];
    let mut pending = vec![start];
    reached[start.index()] = true;
    while let Some(state) = pending.pop() {
        step(budget, item)?;
        if target[state.index()] {
            continue;
        }
        for edge in chain.outgoing(state) {
            step(budget, item)?;
            if !edge.probability.is_zero() && !reached[edge.to.index()] {
                reached[edge.to.index()] = true;
                pending.push(edge.to);
            }
        }
    }
    Ok(reached)
}

/// Shortest positive-probability distance to a `goal` state over `through`,
/// by one breadth-first search over predecessor edges.
#[implements("FR-203-AC-38")]
fn distances(
    chain: &ProbProduct,
    goal: &[bool],
    through: &[bool],
    budget: &mut CandidateBudget,
    item: &mut ItemExec<'_>,
) -> Result<Vec<Option<u64>>, ProbabilityDocumentError> {
    let mut predecessors = vec![Vec::new(); chain.states.len()];
    for edge in &chain.edges {
        step(budget, item)?;
        if !edge.probability.is_zero() {
            predecessors[edge.to.index()].push(edge.from.index());
        }
    }
    let mut distance = goal
        .iter()
        .map(|goal| goal.then_some(0))
        .collect::<Vec<Option<u64>>>();
    let mut pending = (0..goal.len())
        .filter(|state| goal[*state])
        .collect::<std::collections::VecDeque<_>>();
    while let Some(state) = pending.pop_front() {
        step(budget, item)?;
        let next = distance[state].map_or(0, |rank| rank + 1);
        for &previous in &predecessors[state] {
            step(budget, item)?;
            if distance[previous].is_none() && through[previous] {
                distance[previous] = Some(next);
                pending.push_back(previous);
            }
        }
    }
    Ok(distance)
}

/// The claim's absorbing states on the chain and the side it is refuted on.
struct Boundary {
    /// Accepting decided states: the event, `until`'s target, or an `always`
    /// state that keeps `P` by terminal stutter.
    success: Vec<bool>,
    /// States where the replayed product stops: accepting and rejecting.
    stop: Vec<bool>,
    /// Whether a bottom component with no decided state accepts (`always`).
    undecided_accepts: bool,
    /// Refute a `<=` bound through the accepting union; otherwise a `>=`
    /// bound through the rejecting union.
    accepting: bool,
}

/// FSpec FR-412's lower values for the violating quantity: the probability
/// of reaching the union of the chain's bottom components classified on the
/// violating side, with ranks by distance to it.
#[allow(clippy::too_many_arguments)]
fn avoidance(
    chain: &ProbProduct,
    start: ProbStateId,
    boundary: &Boundary,
    reached: &[bool],
    threshold: &Rational,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    budget: &mut CandidateBudget,
    item: &mut ItemExec<'_>,
) -> Result<Option<Evidence>, Stop> {
    let mut adjacency = Vec::with_capacity(chain.states.len());
    for state in chain.ids() {
        step(budget, item)?;
        if boundary.stop[state.index()] {
            adjacency.push(vec![state.index()]);
            continue;
        }
        let mut successors = Vec::new();
        for edge in chain.outgoing(state) {
            step(budget, item)?;
            if !edge.probability.is_zero() {
                successors.push(edge.to.index());
            }
        }
        if successors.is_empty() {
            successors.push(state.index());
        }
        adjacency.push(successors);
    }
    let mut violated = vec![false; chain.states.len()];
    for component in bottom_components(&adjacency) {
        let accepts = if component.iter().any(|state| boundary.success[*state]) {
            true
        } else if component.iter().any(|state| boundary.stop[*state]) {
            false
        } else {
            boundary.undecided_accepts
        };
        if accepts == boundary.accepting {
            for state in component {
                violated[state] = true;
            }
        }
    }
    // Decided states outside the union absorb at value 0.
    let open = (0..chain.states.len())
        .map(|state| violated[state] || !boundary.stop[state])
        .collect::<Vec<_>>();
    let solved = decide_until(
        chain,
        &open,
        &violated,
        UnboundedObjective::Min,
        limits,
        item,
    )?;
    let computed = solved
        .values
        .iter()
        .map(|value| match value {
            ExtRational::Finite(value) => {
                super::arithmetic::copy(item, value).map_err(Stop::from)
            }
            ExtRational::PlusInfinity => Err(Stop::Solver(UnboundedError::InvalidState)),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let one = super::arithmetic::from_integer(
        item,
        &filament_exact::Integer::from(1_i64),
    )?;
    let past = if boundary.accepting {
        super::arithmetic::copy(item, threshold)?
    } else {
        super::arithmetic::sub(item, &one, threshold)?
    };
    let initial = computed
        .get(start.index())
        .ok_or(Stop::Solver(UnboundedError::InvalidState))?;
    if super::arithmetic::compare(item, initial, &past)?
        != std::cmp::Ordering::Greater
    {
        return Ok(None);
    }
    let positive = computed
        .iter()
        .enumerate()
        .map(|(state, value)| !value.is_zero() && open[state])
        .collect::<Vec<_>>();
    let distance = distances(chain, &violated, &positive, budget, item)?;
    let mut values = Vec::new();
    let mut ranks = Vec::new();
    // A `lower` certificate names its positive states; an unnamed one counts 0.
    for (state, reached) in reached.iter().enumerate() {
        let value = computed
            .get(state)
            .ok_or(Stop::Solver(UnboundedError::InvalidState))?;
        if *reached && !value.is_zero() {
            // A positive state with no path to the union cannot be ranked:
            // decline rather than emit evidence replay must reject.
            let Some(rank) = distance[state] else {
                return Ok(None);
            };
            values.push((state, super::arithmetic::owned_copy(item, value)?));
            ranks.push((state, rank));
        }
    }
    Ok(Some(Evidence {
        values,
        ranks: Some(ranks),
    }))
}

/// The expected reward on the induced chain. An upper bound needs it finite
/// at every reached state, with ranks by distance to the target. A lower
/// bound names infinite states at `K · Pr(never target)`, where `K` puts the
/// initial state above the bound: such values satisfy `x <= F(x)` because
/// the never-target probability is harmonic and every reward is nonnegative.
#[allow(clippy::too_many_arguments)]
fn reward_bound(
    chain: &ProbProduct,
    start: ProbStateId,
    target: &[bool],
    reached: &[bool],
    reward: &str,
    threshold: &Rational,
    upper: bool,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    budget: &mut CandidateBudget,
    item: &mut ItemExec<'_>,
) -> Result<Option<Evidence>, Stop> {
    let expected = decide_expected_reward(
        chain,
        target,
        reward,
        UnboundedObjective::Min,
        limits,
        item,
    )?;
    let one = super::arithmetic::from_integer(
        item,
        &filament_exact::Integer::from(1_i64),
    )?;
    let initial = expected.values.get(start.index());
    let mut values = Vec::new();
    if upper {
        let Some(ExtRational::Finite(initial)) = initial else {
            return Ok(None);
        };
        if super::arithmetic::compare(item, initial, threshold)?
            != std::cmp::Ordering::Less
        {
            return Ok(None);
        }
        for (state, reached) in reached.iter().enumerate() {
            if !*reached {
                continue;
            }
            let Some(ExtRational::Finite(value)) = expected.values.get(state) else {
                return Ok(None);
            };
            values.push((state, super::arithmetic::owned_copy(item, value)?));
        }
        let distance = distances(chain, target, &vec![true; target.len()], budget, item)?;
        let mut ranks = Vec::new();
        for (state, reached) in reached.iter().enumerate() {
            if *reached {
                let Some(rank) = distance[state] else {
                    return Ok(None);
                };
                ranks.push((state, rank));
            }
        }
        return Ok(Some(Evidence {
            values,
            ranks: Some(ranks),
        }));
    }
    let scale = match initial {
        Some(ExtRational::Finite(initial))
            if super::arithmetic::compare(item, initial, threshold)?
                == std::cmp::Ordering::Greater =>
        {
            None
        }
        Some(ExtRational::Finite(_)) => return Ok(None),
        Some(ExtRational::PlusInfinity) => {
            let reaches = decide_reachability(
                chain,
                target,
                UnboundedObjective::Min,
                limits,
                item,
            )?;
            let never = reaches
                .values
                .iter()
                .map(|value| match value {
                    ExtRational::Finite(value) => {
                        super::arithmetic::sub(item, &one, value)
                            .map_err(Stop::from)
                    }
                    ExtRational::PlusInfinity => {
                        Err(Stop::Solver(UnboundedError::InvalidState))
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            let avoided = never
                .get(start.index())
                .ok_or(Stop::Solver(UnboundedError::InvalidState))?;
            let scale = item
                .div(threshold, avoided)?
                .map(|ratio| item.add(&ratio, &one))
                .transpose()?;
            let Some(scale) = scale else {
                return Ok(None);
            };
            Some((
                scale,
                never,
            ))
        }
        None => return Err(UnboundedError::InvalidState.into()),
    };
    for (state, reached) in reached.iter().enumerate() {
        if !*reached {
            continue;
        }
        let value = match (expected.values.get(state), &scale) {
            (Some(ExtRational::Finite(value)), _) => {
                super::arithmetic::copy(item, value)?
            }
            (Some(ExtRational::PlusInfinity), Some((scale, never))) => {
                super::arithmetic::mul(item, scale, &never[state])?
            }
            _ => return Err(UnboundedError::InvalidState.into()),
        };
        values.push((state, super::arithmetic::owned_copy(item, &value)?));
    }
    Ok(Some(Evidence {
        values,
        ranks: None,
    }))
}

#[cfg(test)]
mod charge_tests {
    use super::*;
    use crate::exact_probabilistic::{ProbEdge, ProbKey, ProductKind};
    use filament_exact::{Cancel, StorageBox};
    use ix_trace_rs::trace;

    /// `s0 -> {s1, s2}` (both positive), `s1 -> s3`, and `s3 -> s1` with
    /// probability zero.
    fn chain() -> ProbProduct {
        let state = |model| ProbKey {
            binding: None,
            model: vec![model],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
            activation_binding: None,
        };
        let mut product = ProbProduct {
            states: (0..4).map(state).collect(),
            kind: ProductKind::Dtmc,
            edges: Vec::new(),
            initial: Vec::new(),
            decided: Vec::new(),
            labels: vec![Vec::new(); 4],
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let ids: Vec<_> = product.ids().collect();
        let edge = |from: usize, to: usize, probability: i64| ProbEdge {
            from: ids[from],
            choice: ProductAction::TerminalStutter,
            action: None,
            draw: None,
            to: ids[to],
            probability: fsl_replay_base::test_support::fixture_boxed_rational(
                u64::try_from(probability).expect("fixture probabilities are nonnegative"),
                1,
            ),
            elapsed: fsl_replay_base::test_support::fixture_boxed_rational(0, 1),
            rewards: StorageBox::admitted(
                Vec::new(),
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .unwrap_or_else(|error| std::panic::panic_any(error)),
        };
        product.edges = vec![edge(0, 1, 1), edge(0, 2, 1), edge(1, 3, 1), edge(3, 1, 0)];
        product
    }

    /// Run `pass` over the chain under a fresh execution root.
    fn run<T>(
        pass: impl FnOnce(
            &ProbProduct,
            &mut CandidateBudget<'_, '_>,
        ) -> Result<T, ProbabilityDocumentError>,
    ) -> Result<T, ProbabilityDocumentError> {
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000,
            storage_bytes: 1_000,
            states: 16,
            edges: 16,
            scalar_bits: 128,
            state_edge_visits: 32,
        };
        let cancel = Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let mut exec = ItemExec::new(root.exec(), u64::MAX);
        let mut budget = CandidateBudget::new(limits, &mut exec);
        pass(&chain(), &mut budget)
    }

    /// `reached` from `s0` stopping at the target `s2` takes up the four
    /// states, following the edges of `s0`, `s1` and `s3` but not the
    /// target's.
    #[trace("FR-203-AC-38")]
    #[test]
    fn the_witness_walk_reaches_every_state_through_followed_edges() {
        let reached = run(|product, budget| {
            let start = product.ids().next().expect("a start state");
            let target = [false, false, true, false];
            reached(product, start, &target, budget)
        })
        .unwrap_or_else(|error| std::panic::panic_any(error));
        assert_eq!(reached, [true, true, true, true]);
    }

    /// `distances` to the goal `s2` over every state: `s0` is its one
    /// predecessor at distance one, and `s1` and `s3` cannot reach it.
    #[trace("FR-203-AC-38")]
    #[test]
    fn the_distance_search_ranks_the_predecessors_of_the_goal() {
        let distance = run(|product, budget| {
            let goal = [false, false, true, false];
            distances(product, &goal, &[true; 4], budget)
        })
        .unwrap_or_else(|error| std::panic::panic_any(error));
        assert_eq!(distance, [Some(1), None, Some(0), None]);
    }

    /// A tripped cancellation stops the walk as cancelled, never as a
    /// verdict.
    #[trace("FR-203-AC-38")]
    #[test]
    fn a_cancelled_walk_stops_as_cancelled() {
        let limits = ProbabilityDocumentLimits {
            bytes: 1_000,
            storage_bytes: 1_000,
            states: 16,
            edges: 16,
            scalar_bits: 128,
            state_edge_visits: 32,
        };
        let cancel = Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let mut exec = ItemExec::new(root.exec(), u64::MAX);
        let mut budget = CandidateBudget::new(limits, &mut exec);
        cancel.cancel(filament_exact::CancelCause::Requested);
        let product = chain();
        let start = product.ids().next().expect("a start state");
        assert!(matches!(
            reached(&product, start, &[false; 4], &mut budget),
            Err(ProbabilityDocumentError::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        ));
    }
}
