// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-650's checker-side verification of the base plan-certificate transport.

use filament_exact::Rational;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, NativeCandidateError};
use fsl_eval::simulation::{StateKeyError, TransitionSystem};
use ix_trace_rs::implements;

use super::checker::{
    admission, expansion_stop, kernel_cause, limit_reached, native_failure,
    retained_family_incomplete_stop, stop_cause, Admission, Certificate, CertificateOutcome,
    CertificateRule, Entry, Kind as CertificateKind, PlanSearchError, PlanStopCause, Stop,
};
use super::types::{
    copy_monitors, zero, Direction, MonitorStep, ObjectiveEvaluation, ObjectiveKind, PlanLengths,
    PlanLimit, PlanRules, PlanScenario, PlanSearchLimits, PlanStep, PlanView, PreparedStep,
    StepTotal,
};
use super::weighted_timed;
use crate::certificate::exact_ops::{self, Route, RouteParts};

type CheckedWeightedCell = (weighted_timed::Cell, Vec<PlanScenario>);

#[implements("FR-755-AC-2", "FR-1012-AC-19")]
fn native_candidate_stop(original: NativeCandidateError, exec: &EvalContext<'_>) -> PlanStopCause {
    match original {
        NativeCandidateError::Preparation(original) => {
            native_failure(PlanSearchError::PackageInput(Box::new(original)))
        }
        NativeCandidateError::Identity(original) => stop_cause(original.into()),
        NativeCandidateError::ContractStopped(stop) => kernel_cause(stop),
        NativeCandidateError::Cancelled(cause) => PlanStopCause::Cancelled(cause),
        NativeCandidateError::Expansion(original) => {
            if let Some(cause) = exec.bounds().cancel().cause() {
                return PlanStopCause::Cancelled(cause);
            }
            match expansion_stop(original) {
                Stop::Cause(cause) => cause,
                Stop::Error(original) => native_failure(original),
            }
        }
    }
}

/// The check's stop for a state key that has no encoding or was stopped.
fn state_key_cause(original: StateKeyError) -> PlanStopCause {
    match original {
        StateKeyError::Encoding(original) => native_failure(PlanSearchError::Temporal(
            fsl_eval::temporal::TemporalRefusal::Encoding(original),
        )),
        StateKeyError::Stopped(stop) => kernel_cause(stop),
    }
}

#[implements("FR-259-AC-7")]
fn state_key(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    exec: &EvalContext<'_>,
) -> Result<Vec<u8>, PlanStopCause> {
    system
        .state_key(state, system.identity_limits(), exec)
        .map(|(key, _)| key)
        .map_err(state_key_cause)
}

#[implements("FR-259-AC-7")]
fn distribution_key(
    system: &ModelSystem<'_>,
    scenarios: &[PlanScenario],
    limits: PlanSearchLimits,
    exec: &EvalContext<'_>,
) -> Result<Vec<u8>, PlanStopCause> {
    let bound = limits.get(PlanLimit::MaxStateKeyBytes);
    match super::distribution::key(system, scenarios, bound, exec) {
        Ok(key) => Ok(key),
        Err(super::distribution::DistributionKeyError::Encoding(original)) => Err(native_failure(
            PlanSearchError::Temporal(fsl_eval::temporal::TemporalRefusal::Encoding(original)),
        )),
        Err(super::distribution::DistributionKeyError::Limit) => {
            Err(limit_reached(PlanLimit::MaxStateKeyBytes, bound))
        }
        Err(super::distribution::DistributionKeyError::Stopped(stop)) => Err(kernel_cause(stop)),
    }
}

/// The checker's own count of discrete entry and candidate visits against
/// `plan_search.max_check_work`.
struct CheckVisits {
    bound: u64,
    used: u64,
}

pub(super) struct CheckRequest<'call, 'model, 'exec, R> {
    pub(super) system: &'call ModelSystem<'model>,
    pub(super) rules: &'call mut R,
    pub(super) certificate: &'call Certificate,
    pub(super) lengths: PlanLengths,
    pub(super) limits: PlanSearchLimits,
    pub(super) exec: &'call mut EvalContext<'exec>,
    pub(super) plan_value: Option<&'call Rational>,
}

struct DeterministicSuccessorRequest<'call, 'model, 'exec, R> {
    system: &'call ModelSystem<'model>,
    rules: &'call mut R,
    certificate: &'call Certificate,
    entry: &'call Entry,
    index: usize,
    entries: &'call [Entry],
    states: &'call [ModelSimState],
    steps: &'call [PlanStep],
    visits: &'call mut CheckVisits,
    exec: &'call mut EvalContext<'exec>,
    dense_regions: Option<&'call mut [Option<super::timed_regions::Regions>]>,
}

impl CheckVisits {
    /// Count one visit. A cancel or deadline keeps its own cause; reaching the
    /// bound is the existing `max_check_work` limit.
    fn admit(&mut self, route: &(impl Route + ?Sized)) -> Result<(), PlanStopCause> {
        route.bounds().poll().map_err(kernel_cause)?;
        let next = self.used.saturating_add(1);
        if next > self.bound {
            return Err(limit_reached(PlanLimit::MaxCheckWork, self.bound));
        }
        self.used = next;
        Ok(())
    }
}

/// A copy of `state` admitted against the route, or the check's stop.
fn copy_state(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    route: &(impl Route + ?Sized),
) -> Result<ModelSimState, PlanStopCause> {
    system
        .clone_state_within(
            state,
            system.identity_limits(),
            route.bounds(),
            route.storage(),
        )
        .map_err(|original| {
            stop_cause(fsl_eval::automaton::PolicyStateError::NativeKey(original).into())
        })
}

/// A copy of `step` admitted against the route, or the check's stop.
fn copy_step(
    system: &ModelSystem<'_>,
    step: &PlanStep,
    route: &(impl Route + ?Sized),
) -> Result<PlanStep, PlanStopCause> {
    step.copy(system, route)
        .map_err(|original| stop_cause(original.into()))
}

/// Independently re-derive every certificate entry's successors and evaluate
/// the checked package's goal, policies and objective through the checker-owned
/// reader. `plan_value` is the reported plan's objective value, `None` for a
/// certificate of infeasibility.
///
/// # Errors
/// [`PlanStopCause`] when `max_check_work`, a value or storage bound or a
/// cancellation stops the check before a verdict.
#[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
#[implements("FR-259-AC-7")]
pub(crate) fn check<R: PlanRules>(
    request: CheckRequest<'_, '_, '_, R>,
) -> Result<CertificateOutcome, PlanStopCause> {
    let CheckRequest {
        system,
        rules,
        certificate,
        lengths,
        limits,
        exec,
        plan_value,
    } = request;
    let mut visits = CheckVisits {
        bound: limits.get(PlanLimit::MaxCheckWork),
        used: 0,
    };
    let reject = |rule, entry| Ok(CertificateOutcome::Rejected { rule, entry });
    let entries = &certificate.entries;
    // Rule `initial`: entry 0 is the initial node.
    let Some(start) = system
        .try_initial(exec)
        .map_err(|stop| match expansion_stop(stop) {
            Stop::Cause(cause) => cause,
            Stop::Error(original) => native_failure(original),
        })?
        .into_iter()
        .next()
    else {
        return reject(CertificateRule::Initial, 0);
    };
    if rules.has_empty_policy_instance(exec).map_err(stop_cause)? {
        return reject(CertificateRule::Initial, 0);
    }
    let Some(start_admissible) = invariants_hold(system, &start, exec)? else {
        return reject(CertificateRule::Initial, 0);
    };
    let mut monitors = rules.policy_states(exec).map_err(stop_cause)?;
    let mut start_rejected = !start_admissible;
    if start_admissible {
        for policy in 0..rules.policy_count() {
            if rules.is_dense_policy(policy) {
                let states = std::slice::from_ref(&start);
                let regions = native_word_regions(system, rules, states, &[], None, &[], exec)?;
                let viable = match regions {
                    Some(regions) => {
                        let word =
                            super::timed_regions::policies::history(exec, std::iter::once(&start))
                                .map_err(|original| stop_cause(original.into()))?;
                        super::timed_regions::policies::viable_prefix(
                            system,
                            exec,
                            rules,
                            &regions,
                            &[word],
                            Some(policy),
                        )
                        .map_err(stop_cause)?
                    }
                    None => false,
                };
                if !viable {
                    start_rejected = true;
                    break;
                }
            }
            match rules
                .policy_start(policy, &start, exec)
                .map_err(stop_cause)?
            {
                MonitorStep::Continue(monitor) => monitors.push(monitor),
                MonitorStep::Reject => {
                    start_rejected = true;
                    break;
                }
            }
        }
    }
    if start_rejected {
        // A start that breaks an invariant or a safety policy admits no
        // prefix: the only closed set is the empty one.
        return if entries.is_empty() && plan_value.is_none() {
            Ok(CertificateOutcome::Accepted)
        } else {
            reject(CertificateRule::Initial, 0)
        };
    }
    let Some(first) = entries.first() else {
        return reject(CertificateRule::Initial, 0);
    };
    let start_key = if rules.probabilistic() {
        let scenario = super::distribution::initial(
            copy_state(system, &start, &*exec)?,
            copy_monitors(&monitors, &*exec).map_err(kernel_cause)?,
            &*exec,
        )
        .map_err(kernel_cause)?;
        distribution_key(system, std::slice::from_ref(&scenario), limits, exec)?
    } else {
        state_key(system, &start, exec)?
    };
    let start_key_matches = start_key == first.key.state;
    if !start_key_matches
        || rules
            .compare_policy_states(&monitors, &first.monitors, exec)
            .map_err(stop_cause)?
            != std::cmp::Ordering::Equal
        || first.key.depth != 0
        || first.parent.is_some()
    {
        return reject(CertificateRule::Initial, 0);
    }
    let mut weighted =
        if let Some(timed) = rules.dense_timed_system().filter(|_| rules.probabilistic()) {
            let goals = rules.timed_goal_bounds(exec).map_err(stop_cause)?;
            let (timing, cell) = weighted_timed::Timing::initial(
                timed,
                exec,
                &start,
                goals,
                rules.dense_policy_bounds(),
            )
            .map_err(|original| stop_cause(original.into()))?;
            let Some(claimed) = &first.weighted_clock_cell else {
                return reject(CertificateRule::Initial, 0);
            };
            if !timing
                .agrees(timed, exec, &cell, claimed)
                .map_err(|original| stop_cause(original.into()))?
            {
                return reject(CertificateRule::Initial, 0);
            }
            let mut cells = Vec::new();
            fsl_eval::automaton::grow_policy_storage(&mut cells, entries.len(), exec)
                .map_err(|original| stop_cause(original.into()))?;
            cells.resize_with(entries.len(), || None);
            let Some(initial) = cells.first_mut() else {
                return reject(CertificateRule::Initial, 0);
            };
            let scenario = super::distribution::initial(
                copy_state(system, &start, &*exec)?,
                copy_monitors(&monitors, &*exec).map_err(kernel_cause)?,
                &*exec,
            )
            .map_err(kernel_cause)?;
            let mut scenarios = Vec::new();
            exact_ops::growth(&mut scenarios, 1, &*exec).map_err(kernel_cause)?;
            scenarios.push(scenario);
            *initial = Some((cell, scenarios));
            Some((timing, cells))
        } else {
            None
        };
    let mut dense_regions = if weighted.is_none() && rules.dense_timed_system().is_some() {
        let mut cells = Vec::new();
        fsl_eval::automaton::grow_policy_storage(&mut cells, entries.len(), exec)
            .map_err(|original| stop_cause(original.into()))?;
        cells.resize_with(entries.len(), || None);
        Some(cells)
    } else {
        None
    };
    for (index, entry) in entries.iter().enumerate() {
        visits.admit(&*exec)?;
        if !entry_has_valid_prefix(
            system,
            rules,
            entries,
            index,
            limits,
            &*exec,
            weighted
                .as_ref()
                .map(|(_, cells)| cells.get(index).is_some_and(Option::is_some)),
        )? {
            return reject(CertificateRule::Closure, index);
        }
        if let Some(regions) = &mut dense_regions {
            let Some(region) = regions.get_mut(index) else {
                return reject(CertificateRule::Closure, index);
            };
            if index > 0 && region.is_none() {
                return reject(CertificateRule::Closure, index);
            }
            if !lengths.contains(entry.key.depth) {
                *region = None;
            }
        }
        let (states, steps) = prefix(system, entries, index, &*exec)?;
        if entry.key.depth >= lengths.max() {
            continue;
        }
        if rules.probabilistic() {
            if !check_probabilistic_successors(
                ProbabilisticSuccessorContext {
                    system,
                    rules,
                    entry,
                    index,
                    entries,
                    states: &states,
                    steps: &steps,
                    certificate,
                    visits: &mut visits,
                    exec,
                    limits,
                },
                weighted
                    .as_mut()
                    .map(|(timing, cells)| (&*timing, cells.as_mut_slice())),
            )? {
                return reject(CertificateRule::Closure, index);
            }
            continue;
        }
        if let Some(rule) = check_deterministic_successors(DeterministicSuccessorRequest {
            system,
            rules,
            certificate,
            entry,
            index,
            entries,
            states: &states,
            steps: &steps,
            visits: &mut visits,
            exec,
            dense_regions: dense_regions.as_deref_mut(),
        })? {
            return reject(rule, index);
        }
    }
    let goals = check_entry_goals(
        EntryGoals {
            system,
            certificate,
            lengths,
            plan_value,
        },
        rules,
        &mut visits,
        exec,
        weighted
            .as_ref()
            .map(|(timing, cells)| (timing, cells.as_slice())),
        dense_regions.as_deref_mut(),
    )?;
    if let outcome @ CertificateOutcome::Rejected { .. } = goals {
        return Ok(outcome);
    }
    if certificate.kind == CertificateKind::Potential {
        let offset = rules
            .objective_offset(
                &PlanView {
                    states: std::slice::from_ref(&start),
                    steps: &[],
                    scenarios: &[],
                    probability: None,
                },
                exec,
            )
            .map_err(stop_cause)?;
        let initial = match first.value.as_ref().zip(offset) {
            Some((value, offset)) => rules
                .add_objective_values(value, &offset, exec)
                .map_err(stop_cause)?,
            None => None,
        };
        if initial.as_ref() != plan_value {
            return reject(CertificateRule::Initial, 0);
        }
    }
    Ok(CertificateOutcome::Accepted)
}

struct EntryGoals<'a, 'model> {
    system: &'a ModelSystem<'model>,
    certificate: &'a Certificate,
    lengths: PlanLengths,
    plan_value: Option<&'a Rational>,
}

/// Re-evaluate the goal at every entry whose step count is in the domain.
#[implements("FSpec-FR-808-AC-1", "FR-1012-AC-22", "FR-1012-AC-23")]
fn check_entry_goals<R: PlanRules>(
    goals: EntryGoals<'_, '_>,
    rules: &mut R,
    visits: &mut CheckVisits,
    exec: &mut EvalContext<'_>,
    weighted: Option<(&weighted_timed::Timing, &[Option<CheckedWeightedCell>])>,
    mut dense_regions: Option<&mut [Option<super::timed_regions::Regions>]>,
) -> Result<CertificateOutcome, PlanStopCause> {
    let EntryGoals {
        system,
        certificate,
        lengths,
        plan_value,
    } = goals;
    let entries = &certificate.entries;
    let reject = |rule, entry| Ok(CertificateOutcome::Rejected { rule, entry });
    let timed = rules.dense_timed_system().is_some();
    let elapsed = timed && rules.minimizes_elapsed();
    let fixed_word_policy = rules.has_fixed_word_policy();
    let mut witnessed_bound = false;
    for (index, entry) in entries.iter().enumerate() {
        let (states, steps) = prefix(system, entries, index, &*exec)?;
        let value = if !lengths.contains(entry.key.depth) {
            if !entry.timed_cells.is_empty() {
                return reject(CertificateRule::Closure, index);
            }
            None
        } else if timed {
            let timed_entry = TimedEntry {
                kind: certificate.objective,
                entry,
                states: &states,
                steps: &steps,
                weighted: weighted.and_then(|(timing, cells)| {
                    cells.get(index)?.as_ref().map(|cell| (timing, cell))
                }),
                dense_regions: dense_regions
                    .as_mut()
                    .and_then(|regions| regions.get_mut(index)?.take()),
            };
            let Some(value) = timed_value(system, rules, timed_entry, visits, exec)? else {
                return reject(CertificateRule::Closure, index);
            };
            value
        } else if goal_holds(
            rules,
            &states,
            &steps,
            &entry.monitors,
            &entry.scenarios,
            exec,
        )? {
            objective_value(
                rules,
                certificate.objective,
                &states,
                &steps,
                &entry.scenarios,
                exec,
            )?
        } else {
            None
        };
        let goal = value.is_some();
        witnessed_bound |= (elapsed || fixed_word_policy)
            && value
                .as_ref()
                .is_some_and(|value| Some(value) == plan_value);
        match certificate.kind {
            CertificateKind::Potential => {
                // Rule `goal`: pi(n) <= 0 at every node whose length is in
                // `D` and at which the goal holds.
                let at_most_zero = entry
                    .value
                    .as_ref()
                    .is_some_and(|pi| pi.is_zero() || pi.numerator().is_negative());
                if goal && !at_most_zero {
                    return reject(CertificateRule::Goal, index);
                }
            }
            CertificateKind::Closure => {
                // The checker re-evaluates the objective itself; a plan
                // whose objective is undefined is not a goal (FSpec FR-802).
                match plan_value {
                    None if goal => return reject(CertificateRule::GoalFree, index),
                    Some(plan) if goal => {
                        let improves = match &value {
                            Some(value) => {
                                let order =
                                    exact_ops::order(value, plan, &*exec).map_err(kernel_cause)?;
                                match rules.direction() {
                                    Direction::Minimize => order.is_lt(),
                                    Direction::Maximize => order.is_gt(),
                                }
                            }
                            None => false,
                        };
                        if improves {
                            return reject(CertificateRule::Improvement, index);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    if elapsed && plan_value.is_some() && !witnessed_bound {
        return reject(CertificateRule::Improvement, 0);
    }
    if fixed_word_policy && plan_value.is_some() && !witnessed_bound {
        return reject(CertificateRule::Goal, 0);
    }
    Ok(CertificateOutcome::Accepted)
}

/// Confirm that the entry names its actual state and an earlier parent.
#[implements("FR-755-AC-2")]
fn entry_has_valid_prefix<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &R,
    entries: &[Entry],
    index: usize,
    limits: PlanSearchLimits,
    exec: &EvalContext<'_>,
    weighted: Option<bool>,
) -> Result<bool, PlanStopCause> {
    let Some(entry) = entries.get(index) else {
        return Ok(false);
    };
    let clock_matches = match weighted {
        Some(admitted) => admitted && entry.weighted_clock_cell.is_some(),
        None => entry.weighted_clock_cell.is_none(),
    };
    if !clock_matches {
        return Ok(false);
    }
    if rules.probabilistic() {
        if distribution_key(system, &entry.scenarios, limits, exec)? != entry.key.state {
            return Ok(false);
        }
        let Some(outcome) = entry
            .scenarios
            .first()
            .and_then(|scenario| scenario.outcomes.first())
        else {
            return Ok(false);
        };
        if state_key(system, &outcome.state, exec)? != state_key(system, &entry.state, exec)? {
            return Ok(false);
        }
    } else if state_key(system, &entry.state, exec)? != entry.key.state {
        return Ok(false);
    }
    Ok(index == 0 || parent_records(entries, index))
}

/// Re-derive one non-probabilistic entry's complete admissible successor set.
#[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
#[implements("FR-259-AC-7")]
#[implements("FR-1012-AC-9", "FR-1012-AC-18", "FR-1012-AC-19")]
fn check_deterministic_successors<R: PlanRules>(
    request: DeterministicSuccessorRequest<'_, '_, '_, R>,
) -> Result<Option<CertificateRule>, PlanStopCause> {
    let DeterministicSuccessorRequest {
        system,
        rules,
        certificate,
        entry,
        index,
        entries,
        states,
        steps,
        visits,
        exec,
        mut dense_regions,
    } = request;
    let native = rules.native_operations();
    let mut derived = Vec::new();
    if let Some(operations) = &native {
        let candidates = native_candidates(system, entry, operations, rules, visits, exec)?;
        let prefix = PlanView {
            states,
            steps,
            scenarios: &[],
            probability: None,
        };
        for candidate in candidates {
            let NativeCandidate {
                transition,
                outcome,
                receiver,
                arguments,
                state,
            } = candidate;
            let step = PlanStep::from_native(transition, outcome, &receiver, arguments, exec)
                .map_err(stop_cause)?;
            let step = match rules
                .prepare_step(&prefix, &step, &state, exec)
                .map_err(stop_cause)?
            {
                Some(PreparedStep::Same) => step,
                Some(PreparedStep::Timed(prepared)) => *prepared,
                None => continue,
            };
            let key = rules.step_key(&step, exec).map_err(stop_cause)?;
            exact_ops::growth(&mut derived, 1, &*exec).map_err(kernel_cause)?;
            derived.push(((key, outcome), step, state));
        }
    } else {
        let expansion = match system.successors(&entry.state, exec) {
            Ok(expansion) => expansion,
            Err(_) => return Ok(Some(CertificateRule::Closure)),
        };
        // A contract conjunction with no value is no disabled step
        // (ADR-018 UE-6): a derivation resting on it is not a proof.
        if let Some(contract) = expansion
            .findings
            .iter()
            .find_map(fsl_eval::simulation::model::ModelFinding::undefined_contract)
        {
            return Err(PlanStopCause::ContractUndefined {
                clause: contract.clause,
                state: entry.key.state.clone(),
            });
        }
        exact_ops::growth(&mut derived, expansion.successors.len(), &*exec)
            .map_err(kernel_cause)?;
        for (transition, state) in &expansion.successors {
            let transition = system
                .clone_transition_within(
                    transition,
                    system.identity_limits(),
                    exec.bounds(),
                    exec.builder(),
                )
                .map_err(|original| {
                    stop_cause(fsl_eval::automaton::PolicyStateError::NativeKey(original).into())
                })?;
            let step = PlanStep::new(transition, None, &*exec).map_err(kernel_cause)?;
            let key = rules.step_key(&step, exec).map_err(stop_cause)?;
            derived.push(((key, None), step, copy_state(system, state, &*exec)?));
        }
        derived = sort_derived(rules, derived, exec)?;
    }
    let prefix_total = if certificate.objective == ObjectiveKind::StepSum {
        let Some(total) = step_total(rules, states, steps, exec)? else {
            return Ok(Some(CertificateRule::Closure));
        };
        Some(total)
    } else {
        None
    };
    let mut records = 0_usize;
    for (_, step, state) in derived {
        if native.is_none() {
            visits.admit(&*exec)?;
        }
        let region = if dense_regions.is_some() {
            let Some(region) =
                viable_dense_child(system, rules, states, steps, (&step, &state), exec)?
            else {
                continue;
            };
            Some(region)
        } else {
            None
        };
        match invariants_hold(system, &state, exec)? {
            Some(true) => {}
            Some(false) => continue,
            None => return Ok(Some(CertificateRule::Closure)),
        }
        let prefix = DeterministicPolicyCut {
            system,
            region: region.as_ref(),
            states,
            post: &state,
        };
        let Some(next_monitors) =
            advance_deterministic_policies(rules, prefix, &entry.monitors, &step, exec)?
        else {
            continue;
        };
        let (cost, accumulated) = if let Some(total) = &prefix_total {
            let (extended_states, extended_steps) =
                extended_prefix(system, states, steps, &state, &step, &*exec)?;
            let view = PlanView {
                states: &extended_states,
                steps: &extended_steps,
                scenarios: &[],
                probability: None,
            };
            let Some(cost) = rules
                .step_cost_typed(&view, steps.len(), exec)
                .map_err(stop_cause)?
            else {
                continue;
            };
            let Some(next) = rules
                .extend_step_sum(&view, total, &cost, exec)
                .map_err(stop_cause)?
            else {
                continue;
            };
            (cost.value, Some(next.value))
        } else {
            (zero(&*exec).map_err(kernel_cause)?, None)
        };
        records += 1;
        let Some((_, target)) = entry
            .successors
            .iter()
            .find(|(recorded, _)| *recorded == step)
        else {
            return Ok(Some(CertificateRule::Closure));
        };
        let Some(successor) = entries.get(*target) else {
            return Ok(Some(CertificateRule::Closure));
        };
        let state_key = state_key(system, &state, exec)?;
        // With no cost dominance the node keeps its accumulated value,
        // which the re-derived step must reproduce.
        let accumulated = entry.key.accumulated.as_ref().and(accumulated);
        let Some(depth) = entry.key.depth.checked_add(1) else {
            return Ok(Some(CertificateRule::Closure));
        };
        let node = SuccessorNode {
            state: &state_key,
            monitors: &next_monitors,
            depth,
            accumulated: accumulated.as_ref(),
            parent: (!certificate.merges).then_some(index),
        };
        if !successor_names_node(rules, successor, node, exec)? {
            return Ok(Some(CertificateRule::Closure));
        }
        if let Some(regions) = dense_regions.as_deref_mut() {
            let Some(target_region) = regions.get_mut(*target) else {
                return Ok(Some(CertificateRule::Closure));
            };
            if target_region.is_some() {
                return Ok(Some(CertificateRule::Closure));
            }
            *target_region = region;
        }
        if certificate.kind == CertificateKind::Potential
            && !descent_holds(rules, &cost, entry, successor, exec)?
        {
            return Ok(Some(CertificateRule::Descent));
        }
    }
    // Every record names a re-derived, admissible step.
    if records != entry.successors.len() {
        return Ok(Some(CertificateRule::Closure));
    }
    Ok(None)
}

/// One completed native candidate, its values copied under the route while
/// the evaluation context was lent to the candidate walk.
struct NativeCandidate {
    transition: filament_semantic_value::model_transition::ModelTransition,
    outcome: Option<u64>,
    receiver: filament_exact::ObjectReference,
    arguments: Vec<filament_exact::Value>,
    state: ModelSimState,
}

impl NativeCandidate {
    fn copy(
        system: &ModelSystem<'_>,
        transition: &filament_semantic_value::model_transition::ModelTransition,
        outcome: Option<u64>,
        receiver: &filament_exact::ObjectReference,
        arguments: &[filament_exact::Value],
        state: &ModelSimState,
        route: &(impl Route + ?Sized),
    ) -> Result<Self, PlanStopCause> {
        let mut copied = Vec::new();
        exact_ops::growth(&mut copied, arguments.len(), route).map_err(kernel_cause)?;
        for value in arguments {
            copied.push(
                value
                    .checked_copy(route.bounds(), route.storage())
                    .map_err(kernel_cause)?,
            );
        }
        Ok(Self {
            transition: system
                .clone_transition_within(
                    transition,
                    system.identity_limits(),
                    route.bounds(),
                    route.storage(),
                )
                .map_err(|original| {
                    stop_cause(fsl_eval::automaton::PolicyStateError::NativeKey(original).into())
                })?,
            outcome,
            receiver: receiver.clone(),
            arguments: copied,
            state: copy_state(system, state, route)?,
        })
    }
}

/// Walk the native candidates of `entry` and keep each completed one. Every
/// completed candidate is one visit against `max_check_work`.
#[implements("FR-1012-AC-19", "FR-090-AC-27")]
fn native_candidates<R: PlanRules>(
    system: &ModelSystem<'_>,
    entry: &Entry,
    operations: &[(filament_exact::EffectiveId, String)],
    rules: &R,
    visits: &mut CheckVisits,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<NativeCandidate>, PlanStopCause> {
    use fsl_eval::simulation::model::{
        ClauseOutcome, NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let parts = RouteParts::of(exec);
    let mut candidates = Vec::new();
    let mut denied = None;
    let guards = rules.native_timed_guards();
    let mut visitor = |event: Event<'_>| match event {
        Event::Begin(_) | Event::Disabled(_) => Control::Continue,
        Event::Completed {
            transition,
            receiver,
            arguments,
            state,
            outcome,
        } => {
            let kept = visits.admit(&parts).and_then(|()| {
                let candidate = NativeCandidate::copy(
                    system, transition, outcome, receiver, arguments, state, &parts,
                )?;
                exact_ops::growth(&mut candidates, 1, &parts).map_err(kernel_cause)?;
                candidates.push(candidate);
                Ok(())
            });
            match kept {
                Ok(()) => Control::Continue,
                Err(stop) => {
                    denied = Some(stop);
                    Control::Stop
                }
            }
        }
        Event::Undetermined {
            outcome, clause, ..
        } => {
            denied = Some(match &*outcome {
                ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {
                    // No disabled invocation (ADR-018 UE-6).
                    PlanStopCause::ContractUndefined {
                        clause: clause.to_owned(),
                        state: entry.key.state.clone(),
                    }
                }
                ClauseOutcome::KernelStopped(stop) => kernel_cause(stop.clone()),
                ClauseOutcome::Stopped(cause) => {
                    match expansion_stop(fsl_eval::simulation::ExpansionStop {
                        cause: *cause,
                        limit: None,
                        allocation_requested: None,
                        kernel: None,
                    }) {
                        Stop::Cause(cause) => cause,
                        Stop::Error(original) => native_failure(original),
                    }
                }
                ClauseOutcome::FamilyIncomplete(_) => {
                    match retained_family_incomplete_stop(outcome) {
                        Ok(cause) => cause,
                        Err(unexpected) => {
                            native_failure(PlanSearchError::RetainedNativeEvaluation(unexpected))
                        }
                    }
                }
                ClauseOutcome::Allocation { .. }
                | ClauseOutcome::KernelRefused(_)
                | ClauseOutcome::FamilyRefused(_)
                | ClauseOutcome::NotBoolean => {
                    native_failure(PlanSearchError::RetainedNativeEvaluation(outcome))
                }
            });
            Control::Stop
        }
    };
    let visited = match guards {
        Some(guards) => system.visit_timed_plan_candidates(
            &entry.state,
            operations,
            &guards,
            &mut visitor,
            exec,
        ),
        None => system.visit_plan_candidates(&entry.state, operations, &mut visitor, exec),
    };
    if let Some(stop) = denied {
        return Err(stop);
    }
    visited.map_err(|original| native_candidate_stop(original, exec))?;
    Ok(candidates)
}

/// `states` and `steps` with `post` and `step` appended, each copied under
/// the route.
fn extended_prefix(
    system: &ModelSystem<'_>,
    states: &[ModelSimState],
    steps: &[PlanStep],
    post: &ModelSimState,
    step: &PlanStep,
    route: &(impl Route + ?Sized),
) -> Result<(Vec<ModelSimState>, Vec<PlanStep>), PlanStopCause> {
    let mut extended_states = Vec::new();
    exact_ops::growth(&mut extended_states, states.len().saturating_add(1), route)
        .map_err(kernel_cause)?;
    for state in states.iter().chain(std::iter::once(post)) {
        extended_states.push(copy_state(system, state, route)?);
    }
    let mut extended_steps = Vec::new();
    exact_ops::growth(&mut extended_steps, steps.len().saturating_add(1), route)
        .map_err(kernel_cause)?;
    for prior in steps.iter().chain(std::iter::once(step)) {
        extended_steps.push(copy_step(system, prior, route)?);
    }
    Ok((extended_states, extended_steps))
}

/// The arguments needed to independently check one probabilistic entry.
struct ProbabilisticSuccessorContext<'a, 's, 'exec, R> {
    system: &'a ModelSystem<'s>,
    rules: &'a mut R,
    entry: &'a Entry,
    index: usize,
    entries: &'a [Entry],
    states: &'a [ModelSimState],
    steps: &'a [PlanStep],
    certificate: &'a Certificate,
    visits: &'a mut CheckVisits,
    exec: &'a mut EvalContext<'exec>,
    limits: PlanSearchLimits,
}

/// Re-derive one probabilistic entry's fixed actions and complete weighted
/// successor scenarios independently of search (FSpec FR-809).
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
#[implements("FSpec-FR-808-AC-1")]
#[implements("FR-259-AC-7")]
fn check_probabilistic_successors<R: PlanRules>(
    context: ProbabilisticSuccessorContext<'_, '_, '_, R>,
    mut weighted: Option<(&weighted_timed::Timing, &mut [Option<CheckedWeightedCell>])>,
) -> Result<bool, PlanStopCause> {
    let ProbabilisticSuccessorContext {
        system,
        rules,
        entry,
        index,
        entries,
        states,
        steps,
        certificate,
        visits,
        exec,
        limits,
    } = context;
    let region_stop =
        |original: fsl_eval::simulation::model::PlanRegionFailure| stop_cause(original.into());
    let mut action_sets = Vec::new();
    if let Some((_, cells)) = &weighted {
        let Some(Some((cell, _))) = cells.get(index) else {
            return Ok(false);
        };
        let guards = rules.native_timed_guards();
        let Some(operations) = rules.native_operations() else {
            return Ok(false);
        };
        for history in cell.support.iter().flatten() {
            let Some(state) = history.states.last() else {
                return Ok(false);
            };
            visits.admit(&*exec)?;
            let Some(actions) = checked_distribution(super::distribution::actions_at_with_guards(
                system,
                state,
                &operations,
                guards.as_deref(),
                exec,
            ))?
            else {
                return Ok(false);
            };
            exact_ops::growth(&mut action_sets, 1, &*exec).map_err(kernel_cause)?;
            action_sets.push(actions);
        }
    } else {
        let Some(actions) = checked_distribution(super::distribution::common_actions(
            system,
            &entry.scenarios,
            exec,
        ))?
        else {
            return Ok(false);
        };
        exact_ops::growth(&mut action_sets, 1, &*exec).map_err(kernel_cause)?;
        action_sets.push(actions);
    }
    let prefix_total = if certificate.objective == ObjectiveKind::StepSum {
        let Some(total) = step_total(rules, states, steps, exec)? else {
            return Ok(false);
        };
        Some(total)
    } else {
        None
    };
    let mut seen = Vec::new();
    exact_ops::growth(&mut seen, entry.successors.len(), &*exec).map_err(kernel_cause)?;
    seen.resize(entry.successors.len(), false);
    let Some(actions) = action_sets.first() else {
        return Ok(entry.successors.is_empty());
    };
    for action in actions {
        visits.admit(&*exec)?;
        let Some(draw) = action.draws.first() else {
            continue;
        };
        let candidate = PlanStep::from_action(action, draw, system, exec).map_err(stop_cause)?;
        let mut variants = Vec::new();
        if let Some((timing, cells)) = &weighted {
            let mut scheduled = Vec::new();
            exact_ops::growth(&mut scheduled, action_sets.len(), &*exec).map_err(kernel_cause)?;
            for candidates in &action_sets {
                let Some(found) = candidates
                    .iter()
                    .find(|other| other.identity == action.identity)
                else {
                    break;
                };
                scheduled.push(found);
            }
            if scheduled.len() != action_sets.len() {
                continue;
            }
            let Some(timed) = rules.dense_timed_system() else {
                return Ok(false);
            };
            let Some(Some((current, previous))) = cells.get(index) else {
                return Ok(false);
            };
            let Some(position) = steps.len().checked_add(1) else {
                return Ok(false);
            };
            let original = timing
                .advance(timed, exec, current, position, &scheduled)
                .map_err(region_stop)?;
            exact_ops::growth(&mut variants, original.len(), &*exec).map_err(kernel_cause)?;
            for cell in original {
                if (0..rules.policy_count()).any(|policy| rules.is_dense_policy(policy)) {
                    let regions = timing
                        .goal_regions(system, exec, &cell)
                        .map_err(region_stop)?;
                    let parents = super::timed_regions::policies::weighted_histories(
                        exec,
                        cell.history_words()
                            .map(|history| &history[..history.len().saturating_sub(1)]),
                    )
                    .map_err(region_stop)?;
                    if !super::timed_regions::policies::viable_prefix(
                        system, exec, rules, &regions, &parents, None,
                    )
                    .map_err(stop_cause)?
                    {
                        continue;
                    }
                }
                let scenarios =
                    weighted_timed::project_support(system, previous, &cell.support, exec)
                        .map_err(region_stop)?;
                variants.push((scenarios, Some(cell)));
            }
        } else {
            let Some(Some(scenarios)) =
                checked_distribution(super::distribution::advance_scenarios(
                    system,
                    &entry.scenarios,
                    &action.identity,
                    exec,
                ))?
            else {
                return Ok(false);
            };
            exact_ops::growth(&mut variants, 1, &*exec).map_err(kernel_cause)?;
            variants.push((scenarios, None));
        }
        for (mut scenarios, cell) in variants {
            let representative = scenarios
                .first()
                .and_then(|scenario| scenario.outcomes.first())
                .map(|outcome| copy_state(system, &outcome.state, &*exec))
                .transpose()?
                .ok_or_else(|| PlanStopCause::LimitReached {
                    limit: "max_state_key_bytes",
                    value: limits.get(PlanLimit::MaxStateKeyBytes),
                    setting: "plan_search.max_state_key_bytes".to_owned(),
                })?;
            let prefix = PlanView {
                states,
                steps,
                scenarios: &entry.scenarios,
                probability: None,
            };
            let step = if cell.is_some() {
                copy_step(system, &candidate, &*exec)?
            } else {
                match rules
                    .prepare_step(&prefix, &candidate, &representative, exec)
                    .map_err(stop_cause)?
                {
                    Some(PreparedStep::Same) => copy_step(system, &candidate, &*exec)?,
                    Some(PreparedStep::Timed(step)) => *step,
                    None => continue,
                }
            };
            let timing = weighted
                .as_ref()
                .zip(cell.as_ref())
                .map(|((timing, _), cell)| (*timing, cell));
            match advance_scenario_policies(system, exec, rules, timing, &step, &mut scenarios)? {
                Some(true) => {}
                Some(false) => continue,
                None => return Ok(false),
            }
            let (extended_states, extended_steps) =
                extended_prefix(system, states, steps, &representative, &step, &*exec)?;
            let (cost, accumulated) = if let Some(total) = &prefix_total {
                let view = PlanView {
                    states: &extended_states,
                    steps: &extended_steps,
                    scenarios: &scenarios,
                    probability: None,
                };
                let Some(cost) = rules
                    .step_cost_typed(&view, steps.len(), exec)
                    .map_err(stop_cause)?
                else {
                    continue;
                };
                let Some(next) = rules
                    .extend_step_sum(&view, total, &cost, exec)
                    .map_err(stop_cause)?
                else {
                    continue;
                };
                (cost.value, Some(next.value))
            } else {
                (zero(&*exec).map_err(kernel_cause)?, None)
            };
            let state_key = distribution_key(system, &scenarios, limits, exec)?;
            let found =
                recorded_successor(entry, entries, &seen, &step, &state_key, |successor| {
                    let Some((timing, _)) = &weighted else {
                        return Ok(true);
                    };
                    let Some(timed) = rules.dense_timed_system() else {
                        return Ok(false);
                    };
                    let Some((cell, claimed)) =
                        cell.as_ref().zip(successor.weighted_clock_cell.as_ref())
                    else {
                        return Ok(false);
                    };
                    timing
                        .agrees(timed, exec, cell, claimed)
                        .map_err(region_stop)
                })?;
            let Some((record, target, successor)) = found else {
                return Ok(false);
            };
            let next_monitors = scenarios
                .first()
                .and_then(|scenario| scenario.outcomes.first())
                .map(|outcome| outcome.monitors.as_slice())
                .unwrap_or_default();
            let Some(depth) = entry.key.depth.checked_add(1) else {
                return Ok(false);
            };
            let node = SuccessorNode {
                state: &state_key,
                monitors: next_monitors,
                depth,
                accumulated: entry.key.accumulated.as_ref().and(accumulated.as_ref()),
                parent: (!certificate.merges).then_some(index),
            };
            if !successor_names_node(rules, successor, node, exec)? {
                return Ok(false);
            }
            if certificate.kind == CertificateKind::Potential
                && !descent_holds(rules, &cost, entry, successor, exec)?
            {
                return Ok(false);
            }
            let Some(matched) = seen.get_mut(record) else {
                return Ok(false);
            };
            *matched = true;
            if let Some((_, cells)) = &mut weighted {
                let Some((target, cell)) = cells.get_mut(target).zip(cell) else {
                    return Ok(false);
                };
                if target.is_some() {
                    return Ok(false);
                }
                *target = Some((cell, scenarios));
            }
        }
    }
    Ok(seen.into_iter().all(|matched| matched))
}

/// Advance every outcome's policy monitors over `step`; `None` when an
/// outcome's invariants fail for a reason other than a limit.
#[implements("FR-755-AC-2", "FSpec-FR-809-AC-2")]
fn advance_scenario_policies<R: PlanRules>(
    system: &ModelSystem<'_>,
    exec: &mut EvalContext<'_>,
    rules: &mut R,
    timing: Option<(&weighted_timed::Timing, &weighted_timed::Cell)>,
    step: &PlanStep,
    scenarios: &mut [PlanScenario],
) -> Result<Option<bool>, PlanStopCause> {
    let region_stop =
        |original: fsl_eval::simulation::model::PlanRegionFailure| stop_cause(original.into());
    let mut viable = None;
    let mut next_dense = 0;
    let mut dense = None;
    for scenario in scenarios {
        for outcome in &mut scenario.outcomes {
            match invariants_hold(system, &outcome.state, exec)? {
                Some(true) => {}
                unsettled => return Ok(unsettled),
            }
            let mut next = rules.policy_states(exec).map_err(stop_cause)?;
            for (policy, monitor) in outcome.monitors.iter().enumerate() {
                if let Some((timing, cell)) =
                    timing.filter(|_| policy >= next_dense && rules.is_dense_policy(policy))
                {
                    if dense.is_none() {
                        let regions = timing
                            .goal_regions(system, exec, cell)
                            .map_err(region_stop)?;
                        let words = super::timed_regions::policies::weighted_histories(
                            exec,
                            cell.history_words(),
                        )
                        .map_err(region_stop)?;
                        dense = Some((regions, words));
                    }
                    if let Some((regions, words)) = &dense {
                        if !super::timed_regions::policies::advance_prefix(
                            system,
                            exec,
                            rules,
                            regions,
                            words,
                            policy,
                            &mut viable,
                        )
                        .map_err(stop_cause)?
                        {
                            return Ok(Some(false));
                        }
                        next_dense = policy + 1;
                    }
                }
                let elapsed = rules
                    .policy_elapsed(policy, step, exec)
                    .map_err(stop_cause)?;
                match rules
                    .policy_advance(policy, monitor, &elapsed, &outcome.state, exec)
                    .map_err(stop_cause)?
                {
                    MonitorStep::Continue(state) => {
                        exact_ops::growth(&mut next, 1, &*exec).map_err(kernel_cause)?;
                        next.push(state);
                    }
                    MonitorStep::Reject => return Ok(Some(false)),
                }
            }
            outcome.monitors = next;
        }
    }
    Ok(Some(true))
}

/// A derived successor: its step key and payload, the step, and the state.
type Derived<K, O> = ((K, O), PlanStep, ModelSimState);

/// Order derived successors by their FSpec FR-804 step keys. The order is
/// stable, and the first stop of an exact key comparison ends the check.
fn sort_derived<R: PlanRules, O>(
    rules: &mut R,
    mut derived: Vec<Derived<R::StepKey, O>>,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<Derived<R::StepKey, O>>, PlanStopCause> {
    let mut stopped = None;
    derived.sort_by(|left, right| {
        if stopped.is_some() {
            return std::cmp::Ordering::Equal;
        }
        rules
            .compare_step_keys(&left.0 .0, &right.0 .0, exec)
            .unwrap_or_else(|stop| {
                stopped = Some(stop);
                std::cmp::Ordering::Equal
            })
    });
    match stopped {
        Some(stop) => Err(stop_cause(stop)),
        None => Ok(derived),
    }
}

/// Find the first unused record for this checker-derived action and state.
fn recorded_successor<'entry>(
    source: &Entry,
    entries: &'entry [Entry],
    seen: &[bool],
    step: &PlanStep,
    state: &[u8],
    mut agrees: impl FnMut(&Entry) -> Result<bool, PlanStopCause>,
) -> Result<Option<(usize, usize, &'entry Entry)>, PlanStopCause> {
    for (record, ((recorded, target), matched)) in source.successors.iter().zip(seen).enumerate() {
        if *matched || recorded != step {
            continue;
        }
        let Some(successor) = entries.get(*target) else {
            return Ok(None);
        };
        if successor.key.state == state && agrees(successor)? {
            return Ok(Some((record, *target, successor)));
        }
    }
    Ok(None)
}

/// The node a re-derived successor must name.
struct SuccessorNode<'a> {
    state: &'a [u8],
    monitors: &'a [Vec<u8>],
    depth: u64,
    accumulated: Option<&'a Rational>,
    parent: Option<usize>,
}

#[implements("FR-755-AC-2")]
fn successor_names_node<R: PlanRules>(
    rules: &mut R,
    successor: &Entry,
    node: SuccessorNode<'_>,
    exec: &mut EvalContext<'_>,
) -> Result<bool, PlanStopCause> {
    let SuccessorNode {
        state,
        monitors,
        depth,
        accumulated,
        parent,
    } = node;
    Ok(successor.key.state == state
        && rules
            .compare_policy_states(&successor.key.monitors, monitors, exec)
            .map_err(stop_cause)?
            == std::cmp::Ordering::Equal
        && successor.key.depth == depth
        && successor.key.accumulated.as_ref() == accumulated
        && parent.is_none_or(|index| {
            successor
                .parent
                .as_ref()
                .is_some_and(|(owner, _)| *owner == index)
        }))
}

/// Rule descent: pi(n) is at most cost(a) + pi(n').
#[implements("FR-755-AC-2")]
fn descent_holds<R: PlanRules>(
    rules: &mut R,
    cost: &Rational,
    entry: &Entry,
    successor: &Entry,
    exec: &mut EvalContext<'_>,
) -> Result<bool, PlanStopCause> {
    Ok(match (&entry.value, &successor.value) {
        (_, None) => true,
        (None, Some(_)) => false,
        (Some(pi), Some(rest)) => {
            match rules
                .add_objective_values(cost, rest, exec)
                .map_err(stop_cause)?
            {
                Some(through) => !exact_ops::order(pi, &through, &*exec)
                    .map_err(kernel_cause)?
                    .is_gt(),
                None => false,
            }
        }
    })
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn checked_distribution<T>(
    result: Result<T, super::distribution::AdvanceError>,
) -> Result<Option<T>, PlanStopCause> {
    match result {
        Ok(result) => Ok(Some(result)),
        Err(super::distribution::AdvanceError::Expansion(stop)) => {
            Err(match expansion_stop(stop) {
                Stop::Cause(cause) => cause,
                Stop::Error(error) => native_failure(error),
            })
        }
        Err(super::distribution::AdvanceError::Invocation(original)) => {
            Err(stop_cause(original.into()))
        }
        Err(super::distribution::AdvanceError::Preparation(original)) => Err(native_failure(
            PlanSearchError::PackageInput(Box::new(original)),
        )),
        Err(super::distribution::AdvanceError::RetainedNativeEvaluation(original)) => Err(
            native_failure(PlanSearchError::RetainedNativeEvaluation(original)),
        ),
        Err(super::distribution::AdvanceError::RetainedFamilyIncomplete(source)) => Err(
            PlanStopCause::RetainedFamilySemanticIncomplete(source.into_source()),
        ),
        Err(super::distribution::AdvanceError::Undecided { state, clause }) => match clause {
            Some(clause) => Err(PlanStopCause::ContractUndefined { clause, state }),
            None => Ok(None),
        },
        Err(super::distribution::AdvanceError::StateKey(original)) => Err(native_failure(
            PlanSearchError::Temporal(fsl_eval::temporal::TemporalRefusal::Encoding(original)),
        )),
    }
}

/// Whether every state clause and invariant holds at `state`; `None` when
/// the evaluation fails for a reason other than a limit. A state whose
/// invariant cannot be decided ends the check with
/// [`PlanStopCause::InvariantUndetermined`]: a derivation resting on it is
/// not a proof, and the cause is distinct from a rejected certificate.
#[implements("FR-259-AC-7")]
fn invariants_hold(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    exec: &mut EvalContext<'_>,
) -> Result<Option<bool>, PlanStopCause> {
    match admission(system, state, exec) {
        Ok(Admission::Admitted) => Ok(Some(true)),
        Ok(Admission::Violated) => Ok(Some(false)),
        Ok(Admission::Undetermined(invariant)) => {
            let key = state_key(system, state, exec)?;
            Err(PlanStopCause::InvariantUndetermined {
                invariant,
                state: key,
            })
        }
        Err(stop) => match expansion_stop(stop) {
            Stop::Cause(cause) => Err(cause),
            Stop::Error(_) => Ok(None),
        },
    }
}

/// The objective value of the plan `states`/`steps`, recomputed: the step
/// cost sum or the objective expression; `None` when it is undefined.
fn objective_value<R: PlanRules>(
    rules: &mut R,
    kind: ObjectiveKind,
    states: &[ModelSimState],
    steps: &[PlanStep],
    scenarios: &[PlanScenario],
    exec: &mut EvalContext<'_>,
) -> Result<Option<Rational>, PlanStopCause> {
    let view = PlanView {
        states,
        steps,
        scenarios,
        probability: None,
    };
    match kind {
        ObjectiveKind::General => match rules
            .objective_evaluation(&view, exec)
            .map_err(stop_cause)?
        {
            ObjectiveEvaluation::Value(value) => Ok(Some(value)),
            ObjectiveEvaluation::Undefined | ObjectiveEvaluation::NaN => Ok(None),
        },
        ObjectiveKind::StepSum => {
            let Some(sum) = step_total(rules, states, steps, exec)? else {
                return Ok(None);
            };
            rules
                .step_sum_objective(&view, &sum.value, exec)
                .map_err(stop_cause)
        }
    }
}

/// Recompute the ordered sum independently of the recorded node values.
fn step_total<R: PlanRules>(
    rules: &mut R,
    states: &[ModelSimState],
    steps: &[PlanStep],
    exec: &mut EvalContext<'_>,
) -> Result<Option<StepTotal>, PlanStopCause> {
    let mut sum = StepTotal::from_rational(zero(&*exec).map_err(kernel_cause)?);
    for index in 0..steps.len() {
        let view = PlanView {
            states: &states[..=index + 1],
            steps: &steps[..=index],
            scenarios: &[],
            probability: None,
        };
        let Some(cost) = rules
            .step_cost_typed(&view, index, exec)
            .map_err(stop_cause)?
        else {
            return Ok(None);
        };
        let Some(total) = rules
            .extend_step_sum(&view, &sum, &cost, exec)
            .map_err(stop_cause)?
        else {
            return Ok(None);
        };
        sum = total;
    }
    Ok(Some(sum))
}

/// Whether entry `index`'s parent record names an earlier entry, one step
/// shallower, that records the step into `index`.
fn parent_records(entries: &[Entry], index: usize) -> bool {
    let entry = &entries[index];
    let Some((parent, step)) = &entry.parent else {
        return false;
    };
    *parent < index
        && entries[*parent].key.depth + 1 == entry.key.depth
        && entries[*parent]
            .successors
            .iter()
            .any(|(recorded, target)| recorded == step && *target == index)
}

#[implements("FR-755-AC-2", "FR-1012-AC-15")]
fn goal_holds<R: PlanRules>(
    rules: &mut R,
    states: &[ModelSimState],
    steps: &[PlanStep],
    monitors: &[Vec<u8>],
    scenarios: &[PlanScenario],
    exec: &mut EvalContext<'_>,
) -> Result<bool, PlanStopCause> {
    let view = PlanView {
        states,
        steps,
        scenarios,
        probability: None,
    };
    if !rules.goal(&view, exec).map_err(stop_cause)? {
        return Ok(false);
    }
    let Some(last) = states.last() else {
        return Ok(false);
    };
    if !scenarios.is_empty() {
        for scenario in scenarios {
            for outcome in &scenario.outcomes {
                for (policy, monitor) in outcome.monitors.iter().enumerate() {
                    if rules.is_dense_policy(policy) {
                        continue;
                    }
                    if !rules
                        .policy_accepts(policy, monitor, &view, &outcome.state, exec)
                        .map_err(stop_cause)?
                    {
                        return Ok(false);
                    }
                }
            }
        }
    } else {
        for (policy, monitor) in monitors.iter().enumerate() {
            if rules.is_dense_policy(policy) {
                continue;
            }
            if !rules
                .policy_accepts(policy, monitor, &view, last, exec)
                .map_err(stop_cause)?
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// The entry's timed reading: where its timestamps may fall, and how they
/// are read.
struct TimedEntry<'a> {
    kind: ObjectiveKind,
    entry: &'a Entry,
    states: &'a [ModelSimState],
    steps: &'a [PlanStep],
    weighted: Option<(&'a weighted_timed::Timing, &'a CheckedWeightedCell)>,
    dense_regions: Option<super::timed_regions::Regions>,
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19", "FSpec-FR-808-AC-3")]
fn timed_value<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &mut R,
    timed: TimedEntry<'_>,
    visits: &mut CheckVisits,
    exec: &mut EvalContext<'_>,
) -> Result<Option<Option<Rational>>, PlanStopCause> {
    let TimedEntry {
        kind,
        entry,
        states,
        steps,
        weighted,
        dense_regions,
    } = timed;
    let translate =
        |original: fsl_eval::simulation::model::PlanRegionFailure| stop_cause(original.into());
    let actual;
    let (states, scenarios) = if let Some((_, (cell, scenarios))) = weighted {
        actual = weighted_timed::representative_states(system, cell, exec).map_err(translate)?;
        (actual.as_slice(), scenarios.as_slice())
    } else {
        (states, entry.scenarios.as_slice())
    };
    let view = PlanView {
        states,
        steps,
        scenarios,
        probability: None,
    };
    let bounds = rules.timed_goal_bounds(exec).map_err(stop_cause)?;
    if bounds.is_empty() && !rules.goal(&view, exec).map_err(stop_cause)? {
        return Ok(entry.timed_cells.is_empty().then_some(None));
    }
    let minimizes_elapsed = rules.minimizes_elapsed();
    let dense_policies = (0..rules.policy_count()).any(|policy| rules.is_dense_policy(policy));
    let schedules = if let Some((timing, (cell, _))) = weighted {
        if dense_policies {
            let regions = timing.goal_regions(system, exec, cell).map_err(translate)?;
            let histories =
                super::timed_regions::policies::weighted_histories(exec, cell.history_words())
                    .map_err(translate)?;
            super::timed_regions::policies::from_regions(
                system,
                exec,
                rules,
                regions,
                &histories,
                minimizes_elapsed,
                &entry.timed_cells,
            )
            .map_err(stop_cause)?
        } else {
            timing
                .schedules(system, exec, cell, minimizes_elapsed, &entry.timed_cells)
                .map_err(translate)?
        }
    } else {
        let regions = if entry.key.depth == 0 {
            native_word_regions(system, rules, states, steps, None, &bounds, exec)?
        } else {
            dense_regions
        };
        let Some(regions) = regions else {
            return Ok(entry.timed_cells.is_empty().then_some(None));
        };
        if dense_policies {
            let history =
                super::timed_regions::policies::history(exec, states.iter()).map_err(translate)?;
            super::timed_regions::policies::from_regions(
                system,
                exec,
                rules,
                regions,
                &[history],
                minimizes_elapsed,
                &entry.timed_cells,
            )
            .map_err(stop_cause)?
        } else {
            super::timed_regions::schedules(
                system,
                exec,
                regions,
                minimizes_elapsed,
                &entry.timed_cells,
            )
            .map_err(translate)?
        }
    };
    let Some(schedules) = schedules else {
        return Ok(None);
    };
    let mut best: Option<Rational> = None;
    for (delays, elapsed, _) in schedules {
        visits.admit(&*exec)?;
        let mut scheduled = Vec::new();
        exact_ops::growth(&mut scheduled, steps.len(), &*exec).map_err(kernel_cause)?;
        for (step, delay) in steps.iter().zip(delays) {
            scheduled.push(copy_step(system, step, &*exec)?.with_delay(delay));
        }
        if !goal_holds(rules, states, &scheduled, &entry.monitors, scenarios, exec)? {
            continue;
        }
        let Some(value) = objective_value(rules, kind, states, &scheduled, scenarios, exec)? else {
            continue;
        };
        let value = if minimizes_elapsed {
            rules
                .objective_at_elapsed(
                    &PlanView {
                        states,
                        steps: &scheduled,
                        scenarios,
                        probability: None,
                    },
                    &elapsed,
                    exec,
                )
                .map_err(stop_cause)?
        } else {
            value
        };
        let replace = match &best {
            None => true,
            Some(previous) => {
                let order = exact_ops::order(&value, previous, &*exec).map_err(kernel_cause)?;
                match rules.direction() {
                    Direction::Minimize => order.is_lt(),
                    Direction::Maximize => order.is_gt(),
                }
            }
        };
        if replace {
            best = Some(value);
        }
    }
    Ok(Some(best))
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19", "FSpec-FR-808-AC-1")]
fn viable_dense_child<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &mut R,
    states: &[ModelSimState],
    steps: &[PlanStep],
    last: (&PlanStep, &ModelSimState),
    exec: &mut EvalContext<'_>,
) -> Result<Option<super::timed_regions::Regions>, PlanStopCause> {
    let bounds = rules.timed_goal_bounds(exec).map_err(stop_cause)?;
    let Some(region) =
        native_word_regions(system, rules, states, steps, Some(last), &bounds, exec)?
    else {
        return Ok(None);
    };
    if (0..rules.policy_count()).any(|policy| rules.is_dense_policy(policy)) {
        let parent = super::timed_regions::policies::history(exec, states.iter())
            .map_err(|original| stop_cause(original.into()))?;
        if !super::timed_regions::policies::viable_prefix(
            system,
            exec,
            rules,
            &region,
            &[parent],
            None,
        )
        .map_err(stop_cause)?
        {
            return Ok(None);
        }
    }
    Ok(Some(region))
}

struct DeterministicPolicyCut<'a, 'model> {
    system: &'a ModelSystem<'model>,
    region: Option<&'a super::timed_regions::Regions>,
    states: &'a [ModelSimState],
    post: &'a ModelSimState,
}

fn advance_deterministic_policies<R: PlanRules>(
    rules: &mut R,
    cut: DeterministicPolicyCut<'_, '_>,
    monitors: &[Vec<u8>],
    step: &PlanStep,
    exec: &mut EvalContext<'_>,
) -> Result<Option<Vec<Vec<u8>>>, PlanStopCause> {
    let DeterministicPolicyCut {
        system,
        region,
        states,
        post,
    } = cut;
    let mut next_monitors = rules.policy_states(exec).map_err(stop_cause)?;
    let mut viable = None;
    let mut words = None;
    for (policy, monitor) in monitors.iter().enumerate() {
        if let Some(region) = region.filter(|_| rules.is_dense_policy(policy)) {
            if words.is_none() {
                let mut word = super::timed_regions::policies::history(exec, states.iter())
                    .map_err(|original| stop_cause(original.into()))?;
                fsl_eval::automaton::grow_policy_storage(&mut word, 1, exec)
                    .map_err(|original| stop_cause(original.into()))?;
                word.push(post);
                words = Some([word]);
            }
            if let Some(words) = &words {
                if !super::timed_regions::policies::advance_prefix(
                    system,
                    exec,
                    rules,
                    region,
                    words,
                    policy,
                    &mut viable,
                )
                .map_err(stop_cause)?
                {
                    return Ok(None);
                }
            }
        }
        let elapsed = rules
            .policy_elapsed(policy, step, exec)
            .map_err(stop_cause)?;
        match rules
            .policy_advance(policy, monitor, &elapsed, post, exec)
            .map_err(stop_cause)?
        {
            MonitorStep::Continue(next) => {
                exact_ops::growth(&mut next_monitors, 1, &*exec).map_err(kernel_cause)?;
                next_monitors.push(next);
            }
            MonitorStep::Reject => return Ok(None),
        }
    }
    Ok(Some(next_monitors))
}

fn native_word_regions<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &R,
    states: &[ModelSimState],
    steps: &[PlanStep],
    last: Option<(&PlanStep, &ModelSimState)>,
    bounds: &[(bool, Rational)],
    exec: &mut EvalContext<'_>,
) -> Result<Option<super::timed_regions::Regions>, PlanStopCause> {
    use fsl_eval::automaton::{grow_policy_storage, AutomatonError};
    let bad = || {
        stop_cause(
            AutomatonError::Invariant {
                invariant: "checker-dense-word-retains-original-native-invocations",
            }
            .into(),
        )
    };
    let mut history = Vec::new();
    let size = states
        .len()
        .checked_add(usize::from(last.is_some()))
        .ok_or_else(bad)?;
    grow_policy_storage(&mut history, size, exec)
        .map_err(|original| stop_cause(original.into()))?;
    history.extend(states);
    history.extend(last.map(|(_, post)| post));
    let size = size.checked_sub(1).ok_or_else(bad)?;
    let mut calls = Vec::new();
    grow_policy_storage(&mut calls, size, exec).map_err(|original| stop_cause(original.into()))?;
    for step in steps.iter().chain(last.map(|(step, _)| step)) {
        let (receiver, arguments) = step.native_values().ok_or_else(bad)?;
        calls.push((step.invocation(), receiver, arguments));
    }
    let timed = rules.dense_timed_system().ok_or_else(bad)?;
    super::timed_regions::native_regions(
        system,
        exec,
        timed,
        history.iter().copied(),
        calls.into_iter(),
        bounds,
        rules.dense_policy_bounds(),
    )
    .map_err(|original| stop_cause(original.into()))
}

/// The representative prefix of entry `index`, read from the entries and
/// copied under the route. The walk is bounded by the entry's step count, so
/// a parent cycle cannot loop.
fn prefix(
    system: &ModelSystem<'_>,
    entries: &[Entry],
    mut index: usize,
    route: &(impl Route + ?Sized),
) -> Result<(Vec<ModelSimState>, Vec<PlanStep>), PlanStopCause> {
    let depth = usize::try_from(entries[index].key.depth).unwrap_or(usize::MAX);
    let mut states = Vec::new();
    exact_ops::growth(&mut states, 1, route).map_err(kernel_cause)?;
    states.push(copy_state(system, &entries[index].state, route)?);
    let mut steps = Vec::new();
    for _ in 0..depth {
        let Some((parent, step)) = &entries[index].parent else {
            break;
        };
        exact_ops::growth(&mut steps, 1, route).map_err(kernel_cause)?;
        steps.push(copy_step(system, step, route)?);
        index = *parent;
        exact_ops::growth(&mut states, 1, route).map_err(kernel_cause)?;
        states.push(copy_state(system, &entries[index].state, route)?);
    }
    states.reverse();
    steps.reverse();
    Ok((states, steps))
}
