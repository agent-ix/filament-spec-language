// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-650's checker-side verification of the base plan-certificate transport.

use filament_exact::{Cancel, Rational};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::setting::Setting;
use ix_trace_rs::implements;

use super::checker::{
    admission, expansion_stop, limit_reached, native_failure, retained_family_incomplete_stop,
    stop_cause, Admission, Certificate, CertificateOutcome, CertificateRule, Entry,
    Kind as CertificateKind, PlanSearchError, PlanStopCause, Stop,
};
use super::types::{
    Direction, MonitorStep, ObjectiveEvaluation, ObjectiveKind, PlanLengths, PlanLimit, PlanRules,
    PlanScenario, PlanSearchLimits, PlanStep, PlanView, RuleStop, StepTotal,
};
use super::weighted_timed;

type CheckedWeightedCell = (weighted_timed::Cell, Vec<PlanScenario>);

fn zero() -> Rational {
    Rational::from_integer(filament_exact::Integer::from(0_i64))
}

#[implements("FR-259-AC-7")]
fn state_key(system: &ModelSystem<'_>, state: &ModelSimState) -> Result<Vec<u8>, PlanStopCause> {
    system
        .state_key(state, system.identity_limits())
        .map(|(key, _)| key)
        .map_err(|original| {
            native_failure(PlanSearchError::Temporal(
                fsl_eval::temporal::TemporalRefusal::Encoding(original),
            ))
        })
}

#[implements("FR-259-AC-7")]
fn distribution_key(
    system: &ModelSystem<'_>,
    scenarios: &[PlanScenario],
    limits: PlanSearchLimits,
) -> Result<Vec<u8>, PlanStopCause> {
    let bound = limits.get(PlanLimit::MaxStateKeyBytes);
    match super::distribution::key(system, scenarios, bound) {
        Ok(key) => Ok(key),
        Err(super::distribution::DistributionKeyError::Encoding(original)) => Err(native_failure(
            PlanSearchError::Temporal(fsl_eval::temporal::TemporalRefusal::Encoding(original)),
        )),
        Err(super::distribution::DistributionKeyError::Limit) => {
            Err(limit_reached(PlanLimit::MaxStateKeyBytes, bound))
        }
        Err(super::distribution::DistributionKeyError::Capacity { requested }) => {
            Err(native_failure(PlanSearchError::NativeCopy(
                filament_exact::IdentityCopyError::Capacity { requested },
            )))
        }
    }
}

struct CheckMeter<'c> {
    budget: Budget,
    _cancel: &'c Cancel,
}

pub(super) struct CheckRequest<'call, 'model, R> {
    pub(super) system: &'call ModelSystem<'model>,
    pub(super) rules: &'call mut R,
    pub(super) certificate: &'call Certificate,
    pub(super) lengths: PlanLengths,
    pub(super) limits: PlanSearchLimits,
    pub(super) budget: Budget,
    pub(super) cancel: &'call Cancel,
    pub(super) plan_value: Option<&'call Rational>,
}

struct DeterministicSuccessorRequest<'call, 'model, 'meter, R> {
    system: &'call ModelSystem<'model>,
    rules: &'call mut R,
    certificate: &'call Certificate,
    entry: &'call Entry,
    index: usize,
    entries: &'call [Entry],
    states: &'call [ModelSimState],
    steps: &'call [PlanStep],
    meter: &'call mut CheckMeter<'meter>,
    cancel: &'call Cancel,
    dense_regions: Option<&'call mut [Option<super::timed_regions::Regions>]>,
}

impl CheckMeter<'_> {
    fn charge(&mut self) -> Result<(), PlanStopCause> {
        let bound = self.budget.held_bound(fsl_foundation::held_setting!(
            Setting::PlanSearchMaxCheckWork
        ));
        self.budget
            .charge(Setting::PlanSearchMaxCheckWork, 1)
            .map_err(|stop| match stop {
                BudgetStop::Cancelled(cause) => PlanStopCause::Cancelled(cause),
                BudgetStop::Limit(_) | BudgetStop::Accounting(_) | BudgetStop::NotHeld(_) => {
                    limit_reached(PlanLimit::MaxCheckWork, bound)
                }
            })
    }
}

/// Independently re-derive every certificate entry's successors and evaluate
/// the checked package's goal, policies and objective through the checker-owned
/// reader. `plan_value` is the reported plan's objective value, `None` for a
/// certificate of infeasibility.
///
/// # Errors
/// [`PlanStopCause`] when `max_check_work`, the evaluation meter or a
/// cancellation stops the check before a verdict.
#[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
#[implements("FR-259-AC-7")]
pub(crate) fn check<R: PlanRules>(
    request: CheckRequest<'_, '_, R>,
) -> Result<CertificateOutcome, PlanStopCause> {
    let CheckRequest {
        system,
        rules,
        certificate,
        lengths,
        limits,
        budget,
        cancel,
        plan_value,
    } = request;
    let mut meter = CheckMeter {
        budget,
        _cancel: cancel,
    };
    let reject = |rule, entry| Ok(CertificateOutcome::Rejected { rule, entry });
    let entries = &certificate.entries;
    // Rule `initial`: entry 0 is the initial node.
    let Some(start) = system
        .try_initial()
        .map_err(|stop| stop_cause(RuleStop::NativeConstruction(stop)))?
        .into_iter()
        .next()
    else {
        return reject(CertificateRule::Initial, 0);
    };
    if rules.has_empty_policy_instance().map_err(stop_cause)? {
        return reject(CertificateRule::Initial, 0);
    }
    let Some(start_admissible) = invariants_hold(system, &start)? else {
        return reject(CertificateRule::Initial, 0);
    };
    let mut monitors = rules.policy_states().map_err(stop_cause)?;
    let mut start_rejected = !start_admissible;
    if start_admissible {
        for policy in 0..rules.policy_count() {
            match rules.policy_start(policy, &start).map_err(stop_cause)? {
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
        let scenario = super::distribution::initial(start.clone(), monitors.clone());
        distribution_key(system, std::slice::from_ref(&scenario), limits)?
    } else {
        state_key(system, &start)?
    };
    let start_key_matches = start_key == first.key.state;
    if !start_key_matches
        || rules
            .compare_policy_states(&monitors, &first.monitors)
            .map_err(stop_cause)?
            != std::cmp::Ordering::Equal
        || first.key.depth != 0
        || first.parent.is_some()
    {
        return reject(CertificateRule::Initial, 0);
    }
    let mut weighted =
        if let Some(timed) = rules.dense_timed_system().filter(|_| rules.probabilistic()) {
            let goals = rules.timed_goal_bounds().map_err(stop_cause)?;
            let (timing, cell) = weighted_timed::Timing::initial(
                timed,
                cancel,
                &start,
                goals,
                rules.timed_policy_bounds(),
            )
            .map_err(|original| stop_cause(original.into()))?;
            let Some(claimed) = &first.weighted_clock_cell else {
                return reject(CertificateRule::Initial, 0);
            };
            if !timing
                .agrees(timed, cancel, &cell, claimed)
                .map_err(|original| stop_cause(original.into()))?
            {
                return reject(CertificateRule::Initial, 0);
            }
            let mut cells = Vec::new();
            fsl_eval::automaton::grow_policy_storage(
                &mut cells,
                entries.len(),
                &mut system.evaluation_meter(),
            )
            .map_err(|original| stop_cause(original.into()))?;
            cells.resize_with(entries.len(), || None);
            cells[0] = Some((
                cell,
                vec![super::distribution::initial(
                    start.clone(),
                    monitors.clone(),
                )],
            ));
            Some((timing, cells))
        } else {
            None
        };
    let mut dense_regions = if weighted.is_none() && rules.dense_timed_system().is_some() {
        let mut cells = Vec::new();
        fsl_eval::automaton::grow_policy_storage(
            &mut cells,
            entries.len(),
            &mut system.evaluation_meter(),
        )
        .map_err(|original| stop_cause(original.into()))?;
        cells.resize_with(entries.len(), || None);
        Some(cells)
    } else {
        None
    };
    for (index, entry) in entries.iter().enumerate() {
        meter.charge()?;
        let clock_cell_matches = match &weighted {
            Some((_, cells)) => cells[index].is_some() && entry.weighted_clock_cell.is_some(),
            None => entry.weighted_clock_cell.is_none(),
        };
        if !clock_cell_matches {
            return reject(CertificateRule::Closure, index);
        }
        // The entry's stored state is the state its key names, and (past
        // entry 0) its parent record names an earlier entry that records
        // the step into it.
        if rules.probabilistic() {
            let key_matches =
                distribution_key(system, &entry.scenarios, limits)? == entry.key.state;
            if !key_matches {
                return reject(CertificateRule::Closure, index);
            }
            let representative_matches = match entry
                .scenarios
                .first()
                .and_then(|scenario| scenario.outcomes.first())
            {
                Some(outcome) => {
                    state_key(system, &outcome.state)? == state_key(system, &entry.state)?
                }
                None => false,
            };
            if !representative_matches {
                return reject(CertificateRule::Closure, index);
            }
        } else if state_key(system, &entry.state)? != entry.key.state {
            return reject(CertificateRule::Closure, index);
        }
        if index > 0 && !parent_records(entries, index) {
            return reject(CertificateRule::Closure, index);
        }
        if let Some(regions) = &mut dense_regions {
            if index > 0 && regions[index].is_none() {
                return reject(CertificateRule::Closure, index);
            }
            if !lengths.contains(entry.key.depth) {
                regions[index] = None;
            }
        }
        let (states, steps) = prefix(entries, index);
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
                    meter: &mut meter,
                    limits,
                    cancel,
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
            meter: &mut meter,
            cancel,
            dense_regions: dense_regions.as_deref_mut(),
        })? {
            return reject(rule, index);
        }
    }
    // The goal-dependent rules re-evaluate the goal at every entry whose
    // step count is in the domain.
    let timed = rules.dense_timed_system().is_some();
    let elapsed = timed && rules.minimizes_elapsed();
    let mut witnessed_bound = false;
    for (index, entry) in entries.iter().enumerate() {
        let (states, steps) = prefix(entries, index);
        let value = if !lengths.contains(entry.key.depth) {
            if !entry.timed_cells.is_empty() {
                return reject(CertificateRule::Closure, index);
            }
            None
        } else if timed {
            let Some(value) = timed_value(
                system,
                rules,
                certificate.objective,
                entry,
                &states,
                &steps,
                &mut meter,
                limits,
                cancel,
                weighted
                    .as_ref()
                    .and_then(|(timing, cells)| cells[index].as_ref().map(|cell| (timing, cell))),
                dense_regions
                    .as_mut()
                    .and_then(|regions| regions[index].take()),
            )?
            else {
                return reject(CertificateRule::Closure, index);
            };
            value
        } else if goal_holds(
            rules,
            &states,
            &steps,
            &entry.monitors,
            &entry.scenarios,
            false,
        )? {
            objective_value(
                rules,
                certificate.objective,
                &states,
                &steps,
                &entry.scenarios,
            )?
        } else {
            None
        };
        let goal = value.is_some();
        witnessed_bound |= elapsed
            && value
                .as_ref()
                .is_some_and(|value| Some(value) == plan_value);
        match certificate.kind {
            CertificateKind::Potential => {
                // Rule `goal`: pi(n) <= 0 at every node whose length is in
                // `D` and at which the goal holds.
                let at_most_zero = entry.value.as_ref().is_some_and(|pi| *pi <= zero());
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
                        let improves = value.is_some_and(|value| match rules.direction() {
                            Direction::Minimize => value < *plan,
                            Direction::Maximize => value > *plan,
                        });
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
    if certificate.kind == CertificateKind::Potential {
        let offset = rules
            .objective_offset(&PlanView {
                states: std::slice::from_ref(&start),
                steps: &[],
                scenarios: &[],
                probability: None,
            })
            .map_err(stop_cause)?;
        let initial = match first.value.as_ref().zip(offset) {
            Some((value, offset)) => rules
                .add_objective_values(value, &offset)
                .map_err(stop_cause)?,
            None => None,
        };
        if initial.as_ref() != plan_value {
            return reject(CertificateRule::Initial, 0);
        }
    }
    Ok(CertificateOutcome::Accepted)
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
        meter,
        cancel,
        mut dense_regions,
    } = request;
    let native = rules.native_operations();
    let mut derived = Vec::new();
    if let Some(operations) = &native {
        use fsl_eval::simulation::model::{
            ClauseOutcome, NativeCandidateControl as Control, NativeCandidateEvent as Event,
        };
        let mut denied = None;
        let mut refused = false;
        let guards = rules.native_timed_guards();
        let mut visitor = |event: Event<'_>| {
                match event {
                    Event::Begin(_) | Event::Disabled(_) => Control::Continue,
                    Event::Completed {
                        transition,
                        receiver,
                        arguments,
                        state,
                        outcome,
                    } => match meter.charge() {
                        Ok(()) => {
                            let step = match PlanStep::from_native(
                                transition.clone(),
                                outcome,
                                receiver,
                                arguments,
                                system,
                            ) {
                                Ok(step) => step,
                                Err(stop) => {
                                    denied = Some(stop_cause(stop));
                                    return Control::Stop;
                                }
                            };
                            let prefix = PlanView {
                                states,
                                steps,
                                scenarios: &[],
                                probability: None,
                            };
                            let step = match rules.prepare_step(&prefix, &step, state) {
                                Ok(Some(step)) => step,
                                Ok(None) => return Control::Continue,
                                Err(stop) => {
                                    denied = Some(stop_cause(stop));
                                    return Control::Stop;
                                }
                            };
                            let key = match rules.step_key(&step) {
                                Ok(key) => key,
                                Err(stop) => {
                                    denied = Some(stop_cause(stop));
                                    return Control::Stop;
                                }
                            };
                            derived.push(((key, outcome), step, state.clone()));
                            Control::Continue
                        }
                        Err(stop) => {
                            denied = Some(stop);
                            Control::Stop
                        }
                    },
                    Event::Undetermined {
                        outcome, clause, ..
                    } => match &*outcome {
                        ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {
                            // No disabled invocation (ADR-018 UE-6).
                            denied = Some(PlanStopCause::ContractUndefined {
                                clause: clause.to_owned(),
                                state: entry.key.state.clone(),
                            });
                            Control::Stop
                        }
                        ClauseOutcome::Incomplete(incomplete) => {
                            denied = Some(PlanStopCause::LimitReached {
                                limit: incomplete.limit_kind.as_str(),
                                value: incomplete.limit,
                                setting: format!("accounting.{}", incomplete.limit_kind.as_str()),
                            });
                            Control::Stop
                        }
                        ClauseOutcome::FamilyIncomplete(_) => {
                            denied = Some(retained_family_incomplete_stop(outcome).expect(
                                "the original event was classified as semantic incomplete",
                            ));
                            Control::Stop
                        }
                        ClauseOutcome::Allocation { .. } => {
                            denied = Some(native_failure(
                                PlanSearchError::RetainedNativeEvaluation(outcome),
                            ));
                            Control::Stop
                        }
                        ClauseOutcome::KernelRefused(_)
                        | ClauseOutcome::FamilyRefused(_)
                        | ClauseOutcome::NotBoolean
                        | ClauseOutcome::Stopped(_) => {
                            refused = true;
                            Control::Stop
                        }
                    },
                }
        };
        let visited = match guards {
            Some(guards) => system.visit_timed_plan_candidates(
                &entry.state, operations, &guards, Some(cancel), &mut visitor,
            ),
            None => system.visit_plan_candidates(
                &entry.state, operations, Some(cancel), &mut visitor,
            ),
        };
        if let Some(stop) = denied {
            return Err(stop);
        }
        if let Err(original) = visited {
            use fsl_eval::simulation::model::NativeCandidateError;
            let stop = match original {
                NativeCandidateError::Preparation(original) => {
                    return Err(native_failure(PlanSearchError::PackageInput(Box::new(original))));
                }
                NativeCandidateError::Identity(original) => {
                    return Err(stop_cause(original.into()));
                }
                NativeCandidateError::Expansion(original) => original,
            };
            if let Some(cause) = cancel.cause() {
                return Err(PlanStopCause::Cancelled(cause));
            }
            match expansion_stop(stop, system) {
                Stop::Cause(cause) => return Err(cause),
                Stop::Error(_) => {
                    return Ok(Some(CertificateRule::Closure));
                }
            }
        }
        if refused {
            return Ok(Some(CertificateRule::Closure));
        }
    } else {
        let expansion = match system.successors(&entry.state) {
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
        derived = expansion
            .successors
            .into_iter()
            .map(|(step, state)| {
                let step = PlanStep::from(step);
                Ok(((rules.step_key(&step)?, None), step, state))
            })
            .collect::<Result<_, RuleStop>>()
            .map_err(stop_cause)?;
        derived.sort_by(|left, right| left.0.cmp(&right.0));
    }
    let prefix_total = if certificate.objective == ObjectiveKind::StepSum {
        let Some(total) = step_total(rules, states, steps)? else {
            return Ok(Some(CertificateRule::Closure));
        };
        Some(total)
    } else {
        None
    };
    let mut records = 0_usize;
    for (_, step, state) in derived {
        if native.is_none() {
            meter.charge()?;
        }
        let region = if dense_regions.is_some() {
            let bounds = rules.timed_goal_bounds().map_err(stop_cause)?;
            let Some(region) = native_word_regions(
                system,
                rules,
                states,
                steps,
                Some((&step, &state)),
                &bounds,
                cancel,
            )?
            else {
                continue;
            };
            Some(region)
        } else {
            None
        };
        match invariants_hold(system, &state)? {
            Some(true) => {}
            Some(false) => continue,
            None => return Ok(Some(CertificateRule::Closure)),
        }
        let mut next_monitors = rules.policy_states().map_err(stop_cause)?;
        let mut rejected = false;
        for (policy, monitor) in entry.monitors.iter().enumerate() {
            let elapsed = rules.policy_elapsed(policy, &step).map_err(stop_cause)?;
            match rules
                .policy_advance(policy, monitor, elapsed.as_ref(), &state)
                .map_err(stop_cause)?
            {
                MonitorStep::Continue(next) => next_monitors.push(next),
                MonitorStep::Reject => {
                    rejected = true;
                    break;
                }
            }
        }
        if rejected {
            continue;
        }
        let (cost, accumulated) = if let Some(total) = &prefix_total {
            let mut extended_states = states.to_vec();
            extended_states.push(state.clone());
            let mut extended_steps = steps.to_vec();
            extended_steps.push(step.clone());
            let view = PlanView {
                states: &extended_states,
                steps: &extended_steps,
                scenarios: &[],
                probability: None,
            };
            let Some(cost) = rules
                .step_cost_typed(&view, extended_steps.len() - 1)
                .map_err(stop_cause)?
            else {
                continue;
            };
            let Some(next) = rules
                .extend_step_sum(&view, total, &cost)
                .map_err(stop_cause)?
            else {
                continue;
            };
            (cost.value, Some(next.value))
        } else {
            (zero(), None)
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
        let state_key = state_key(system, &state)?;
        // With no cost dominance the node keeps its accumulated value,
        // which the re-derived step must reproduce.
        let accumulated = entry.key.accumulated.as_ref().and(accumulated);
        let names_node = successor.key.state == state_key
            && rules
                .compare_policy_states(&successor.key.monitors, &next_monitors)
                .map_err(stop_cause)?
                == std::cmp::Ordering::Equal
            && successor.key.depth == entry.key.depth + 1
            && successor.key.accumulated == accumulated
            && (certificate.merges
                || successor.parent.as_ref().map(|(parent, _)| *parent) == Some(index));
        if !names_node {
            return Ok(Some(CertificateRule::Closure));
        }
        if let Some(regions) = dense_regions.as_deref_mut() {
            if regions[*target].is_some() {
                return Ok(Some(CertificateRule::Closure));
            }
            regions[*target] = region;
        }
        if certificate.kind == CertificateKind::Potential {
            // Rule `descent`: pi(n) <= cost(a) + pi(n').
            let holds = match (&entry.value, &successor.value) {
                (_, None) => true,
                (None, Some(_)) => false,
                (Some(pi), Some(rest)) => rules
                    .add_objective_values(&cost, rest)
                    .map_err(stop_cause)?
                    .is_some_and(|through| *pi <= through),
            };
            if !holds {
                return Ok(Some(CertificateRule::Descent));
            }
        }
    }
    // Every record names a re-derived, admissible step.
    if records != entry.successors.len() {
        return Ok(Some(CertificateRule::Closure));
    }
    Ok(None)
}

/// The arguments needed to independently check one probabilistic entry.
struct ProbabilisticSuccessorContext<'a, 's, 'c, R> {
    system: &'a ModelSystem<'s>,
    rules: &'a mut R,
    entry: &'a Entry,
    index: usize,
    entries: &'a [Entry],
    states: &'a [ModelSimState],
    steps: &'a [PlanStep],
    certificate: &'a Certificate,
    meter: &'a mut CheckMeter<'c>,
    limits: PlanSearchLimits,
    cancel: &'a Cancel,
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
    use fsl_eval::automaton::grow_policy_storage;
    let ProbabilisticSuccessorContext {
        system,
        rules,
        entry,
        index,
        entries,
        states,
        steps,
        certificate,
        meter,
        limits,
        cancel,
    } = context;
    let storage_stop =
        |original: fsl_eval::automaton::PolicyStateError| stop_cause(original.into());
    let region_stop =
        |original: fsl_eval::simulation::model::PlanRegionFailure| stop_cause(original.into());
    let mut action_sets = Vec::new();
    if let Some((_, cells)) = &weighted {
        let Some((cell, _)) = &cells[index] else {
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
            meter.charge()?;
            let Some(actions) = checked_distribution(
                system,
                super::distribution::actions_at_with_guards(
                    system,
                    state,
                    &operations,
                    guards.as_deref(),
                    cancel,
                ),
            )?
            else {
                return Ok(false);
            };
            grow_policy_storage(&mut action_sets, 1, &mut system.evaluation_meter())
                .map_err(storage_stop)?;
            action_sets.push(actions);
        }
    } else {
        let Some(actions) = checked_distribution(
            system,
            super::distribution::common_actions(system, &entry.scenarios, cancel),
        )?
        else {
            return Ok(false);
        };
        grow_policy_storage(&mut action_sets, 1, &mut system.evaluation_meter())
            .map_err(storage_stop)?;
        action_sets.push(actions);
    }
    let prefix_total = if certificate.objective == ObjectiveKind::StepSum {
        let Some(total) = step_total(rules, states, steps)? else {
            return Ok(false);
        };
        Some(total)
    } else {
        None
    };
    let mut seen = Vec::new();
    grow_policy_storage(
        &mut seen,
        entry.successors.len(),
        &mut system.evaluation_meter(),
    )
    .map_err(storage_stop)?;
    seen.resize(entry.successors.len(), false);
    let Some(actions) = action_sets.first() else {
        return Ok(entry.successors.is_empty());
    };
    for action in actions {
        meter.charge()?;
        let Some(draw) = action.draws.first() else {
            continue;
        };
        let candidate = PlanStep::from_action(action, draw, system).map_err(stop_cause)?;
        let mut variants = Vec::new();
        if let Some((timing, cells)) = &weighted {
            let mut scheduled = Vec::new();
            grow_policy_storage(
                &mut scheduled,
                action_sets.len(),
                &mut system.evaluation_meter(),
            )
            .map_err(storage_stop)?;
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
            let Some((current, previous)) = &cells[index] else {
                return Ok(false);
            };
            let Some(position) = steps.len().checked_add(1) else {
                return Ok(false);
            };
            let original = timing
                .advance(timed, cancel, current, position, &scheduled)
                .map_err(region_stop)?;
            grow_policy_storage(
                &mut variants,
                original.len(),
                &mut system.evaluation_meter(),
            )
            .map_err(storage_stop)?;
            for cell in original {
                let scenarios = weighted_timed::project_support(system, previous, &cell.support)
                    .map_err(region_stop)?;
                variants.push((scenarios, Some(cell)));
            }
        } else {
            let Some(Some(scenarios)) = checked_distribution(
                system,
                super::distribution::advance_scenarios(
                    system,
                    &entry.scenarios,
                    &action.identity,
                    cancel,
                ),
            )?
            else {
                return Ok(false);
            };
            grow_policy_storage(&mut variants, 1, &mut system.evaluation_meter())
                .map_err(storage_stop)?;
            variants.push((scenarios, None));
        }
        for (mut scenarios, cell) in variants {
            let representative = scenarios
                .first()
                .and_then(|scenario| scenario.outcomes.first())
                .map(|outcome| outcome.state.clone())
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
                candidate.clone()
            } else {
                let Some(step) = rules
                    .prepare_step(&prefix, &candidate, &representative)
                    .map_err(stop_cause)?
                else {
                    continue;
                };
                step
            };
            let mut admissible = true;
            for scenario in &mut scenarios {
                for outcome in &mut scenario.outcomes {
                    match invariants_hold(system, &outcome.state)? {
                        Some(true) => {}
                        Some(false) => {
                            admissible = false;
                            break;
                        }
                        None => return Ok(false),
                    }
                    let mut next = rules.policy_states().map_err(stop_cause)?;
                    for (policy, monitor) in outcome.monitors.iter().enumerate() {
                        let elapsed = rules.policy_elapsed(policy, &step).map_err(stop_cause)?;
                        match rules
                            .policy_advance(policy, monitor, elapsed.as_ref(), &outcome.state)
                            .map_err(stop_cause)?
                        {
                            MonitorStep::Continue(state) => next.push(state),
                            MonitorStep::Reject => {
                                admissible = false;
                                break;
                            }
                        }
                    }
                    if !admissible {
                        break;
                    }
                    outcome.monitors = next;
                }
                if !admissible {
                    break;
                }
            }
            if !admissible {
                continue;
            }
            let mut extended_states = states.to_vec();
            extended_states.push(representative);
            let mut extended_steps = steps.to_vec();
            extended_steps.push(step.clone());
            let (cost, accumulated) = if let Some(total) = &prefix_total {
                let view = PlanView {
                    states: &extended_states,
                    steps: &extended_steps,
                    scenarios: &scenarios,
                    probability: None,
                };
                let Some(cost) = rules
                    .step_cost_typed(&view, extended_steps.len() - 1)
                    .map_err(stop_cause)?
                else {
                    continue;
                };
                let Some(next) = rules
                    .extend_step_sum(&view, total, &cost)
                    .map_err(stop_cause)?
                else {
                    continue;
                };
                (cost.value, Some(next.value))
            } else {
                (zero(), None)
            };
            let state_key = distribution_key(system, &scenarios, limits)?;
            let mut found = None;
            for (record, (recorded, target)) in entry.successors.iter().enumerate() {
                if seen[record] || *recorded != step {
                    continue;
                }
                let Some(successor) = entries.get(*target) else {
                    return Ok(false);
                };
                if successor.key.state != state_key {
                    continue;
                }
                if let Some((timing, _)) = &weighted {
                    let Some(timed) = rules.dense_timed_system() else {
                        return Ok(false);
                    };
                    let Some((cell, claimed)) =
                        cell.as_ref().zip(successor.weighted_clock_cell.as_ref())
                    else {
                        continue;
                    };
                    if !timing
                        .agrees(timed, cancel, cell, claimed)
                        .map_err(region_stop)?
                    {
                        continue;
                    }
                }
                found = Some((record, *target, successor));
                break;
            }
            let Some((record, target, successor)) = found else {
                return Ok(false);
            };
            let next_monitors = scenarios
                .first()
                .and_then(|scenario| scenario.outcomes.first())
                .map(|outcome| outcome.monitors.as_slice())
                .unwrap_or_default();
            let names_node = successor.key.state == state_key
                && rules
                    .compare_policy_states(&successor.key.monitors, next_monitors)
                    .map_err(stop_cause)?
                    == std::cmp::Ordering::Equal
                && successor.key.depth == entry.key.depth + 1
                && successor.key.accumulated == entry.key.accumulated.as_ref().and(accumulated)
                && (certificate.merges
                    || successor.parent.as_ref().map(|(parent, _)| *parent) == Some(index));
            if !names_node {
                return Ok(false);
            }
            if certificate.kind == CertificateKind::Potential {
                let holds = match (&entry.value, &successor.value) {
                    (_, None) => true,
                    (None, Some(_)) => false,
                    (Some(pi), Some(rest)) => rules
                        .add_objective_values(&cost, rest)
                        .map_err(stop_cause)?
                        .is_some_and(|through| *pi <= through),
                };
                if !holds {
                    return Ok(false);
                }
            }
            seen[record] = true;
            if let Some((_, cells)) = &mut weighted {
                if cells[target].is_some() {
                    return Ok(false);
                }
                let Some(cell) = cell else {
                    return Ok(false);
                };
                cells[target] = Some((cell, scenarios));
            }
        }
    }
    Ok(seen.into_iter().all(|matched| matched))
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn checked_distribution<T>(
    system: &ModelSystem<'_>,
    result: Result<T, super::distribution::AdvanceError>,
) -> Result<Option<T>, PlanStopCause> {
    match result {
        Ok(result) => Ok(Some(result)),
        Err(super::distribution::AdvanceError::Expansion(stop)) => {
            return Err(match expansion_stop(stop, system) {
                Stop::Cause(cause) => cause,
                Stop::Error(error) => native_failure(error),
            });
        }
        Err(super::distribution::AdvanceError::Invocation(original)) => {
            return Err(stop_cause(original.into()));
        }
        Err(super::distribution::AdvanceError::Preparation(original)) => {
            return Err(native_failure(PlanSearchError::PackageInput(Box::new(
                original,
            ))));
        }
        Err(super::distribution::AdvanceError::RetainedNativeEvaluation(original)) => {
            return Err(native_failure(PlanSearchError::RetainedNativeEvaluation(
                original,
            )));
        }
        Err(super::distribution::AdvanceError::RetainedFamilyIncomplete(source)) => {
            return Err(PlanStopCause::RetainedFamilySemanticIncomplete(
                source.into_source(),
            ));
        }
        Err(super::distribution::AdvanceError::Undecided { state, clause }) => {
            if let Some(clause) = clause {
                return Err(PlanStopCause::ContractUndefined { clause, state });
            }
            return Ok(None);
        }
        Err(super::distribution::AdvanceError::StateKey(original)) => {
            return Err(native_failure(PlanSearchError::Temporal(
                fsl_eval::temporal::TemporalRefusal::Encoding(original),
            )));
        }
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
) -> Result<Option<bool>, PlanStopCause> {
    match admission(system, state) {
        Ok(Admission::Admitted) => Ok(Some(true)),
        Ok(Admission::Violated) => Ok(Some(false)),
        Ok(Admission::Undetermined(invariant)) => {
            let key = state_key(system, state)?;
            Err(PlanStopCause::InvariantUndetermined {
                invariant,
                state: key,
            })
        }
        Err(stop) => match expansion_stop(stop, system) {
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
) -> Result<Option<Rational>, PlanStopCause> {
    match kind {
        ObjectiveKind::General => match rules
            .objective_evaluation(&PlanView {
                states,
                steps,
                scenarios,
                probability: None,
            })
            .map_err(stop_cause)?
        {
            ObjectiveEvaluation::Value(value) => Ok(Some(value)),
            ObjectiveEvaluation::Undefined | ObjectiveEvaluation::NaN => Ok(None),
        },
        ObjectiveKind::StepSum => {
            let Some(sum) = step_total(rules, states, steps)? else {
                return Ok(None);
            };
            rules
                .step_sum_objective(
                    &PlanView {
                        states,
                        steps,
                        scenarios,
                        probability: None,
                    },
                    &sum.value,
                )
                .map_err(stop_cause)
        }
    }
}

/// Recompute the ordered sum independently of the recorded node values.
fn step_total<R: PlanRules>(
    rules: &mut R,
    states: &[ModelSimState],
    steps: &[PlanStep],
) -> Result<Option<StepTotal>, PlanStopCause> {
    let mut sum = StepTotal::from_rational(zero());
    for index in 0..steps.len() {
        let view = PlanView {
            states: &states[..=index + 1],
            steps: &steps[..=index],
            scenarios: &[],
            probability: None,
        };
        let Some(cost) = rules.step_cost_typed(&view, index).map_err(stop_cause)? else {
            return Ok(None);
        };
        let Some(total) = rules
            .extend_step_sum(&view, &sum, &cost)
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
    checked_timed: bool,
) -> Result<bool, PlanStopCause> {
    let view = PlanView {
        states,
        steps,
        scenarios,
        probability: None,
    };
    if !rules.goal(&view).map_err(stop_cause)? {
        return Ok(false);
    }
    let Some(last) = states.last() else {
        return Ok(false);
    };
    if !scenarios.is_empty() {
        for scenario in scenarios {
            for outcome in &scenario.outcomes {
                for (policy, monitor) in outcome.monitors.iter().enumerate() {
                    if checked_timed && rules.timed_policy(policy) {
                        continue;
                    }
                    if !rules
                        .policy_accepts(policy, monitor, &view, &outcome.state)
                        .map_err(stop_cause)?
                    {
                        return Ok(false);
                    }
                }
            }
        }
    } else {
        for (policy, monitor) in monitors.iter().enumerate() {
            if !rules
                .policy_accepts(policy, monitor, &view, last)
                .map_err(stop_cause)?
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19", "FSpec-FR-808-AC-3")]
fn timed_value<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &mut R,
    kind: ObjectiveKind,
    entry: &Entry,
    states: &[ModelSimState],
    steps: &[PlanStep],
    meter: &mut CheckMeter<'_>,
    limits: PlanSearchLimits,
    cancel: &Cancel,
    weighted: Option<(&weighted_timed::Timing, &CheckedWeightedCell)>,
    dense_regions: Option<super::timed_regions::Regions>,
) -> Result<Option<Option<Rational>>, PlanStopCause> {
    use fsl_eval::automaton::grow_policy_storage;
    let translate =
        |original: fsl_eval::simulation::model::PlanRegionFailure| stop_cause(original.into());
    let actual;
    let (states, scenarios) = if let Some((_, (cell, scenarios))) = weighted {
        actual = weighted_timed::representative_states(system, cell).map_err(translate)?;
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
    let bounds = rules.timed_goal_bounds().map_err(stop_cause)?;
    if bounds.is_empty() && !rules.goal(&view).map_err(stop_cause)? {
        return Ok(entry.timed_cells.is_empty().then_some(None));
    }
    let minimizes_elapsed = rules.minimizes_elapsed();
    let maximum = limits.get(PlanLimit::MaxCheckWork);
    let schedules = if let Some((timing, (cell, _))) = weighted {
        let mut words = rules
            .weighted_negations(&cell.support, maximum)
            .map_err(stop_cause)?;
        timing
            .schedules(
                system,
                cancel,
                cell,
                &mut words,
                minimizes_elapsed,
                &entry.timed_cells,
            )
            .map_err(translate)?
    } else {
        let regions = if entry.key.depth == 0 {
            native_word_regions(system, rules, states, steps, None, &bounds, cancel)?
        } else {
            dense_regions
        };
        let Some(regions) = regions else {
            return Ok(entry.timed_cells.is_empty().then_some(None));
        };
        let mut words = rules.timed_negations(states, maximum).map_err(stop_cause)?;
        super::timed_regions::schedules(
            system,
            cancel,
            regions,
            &mut words,
            minimizes_elapsed,
            &entry.timed_cells,
        )
        .map_err(translate)?
    };
    let Some(schedules) = schedules else {
        return Ok(None);
    };
    let mut best = None;
    for (delays, elapsed, _) in schedules {
        meter.charge()?;
        let mut scheduled = Vec::new();
        grow_policy_storage(&mut scheduled, steps.len(), &mut system.evaluation_meter())
            .map_err(|original| stop_cause(original.into()))?;
        scheduled.extend(
            steps
                .iter()
                .cloned()
                .zip(delays)
                .map(|(step, delay)| step.with_delay(delay)),
        );
        if let Some((_, (cell, _))) = weighted {
            if (0..rules.policy_count()).any(|policy| rules.timed_policy(policy)) {
                let timed = rules.dense_timed_system().ok_or_else(|| {
                    stop_cause(fsl_eval::automaton::AutomatonError::Invariant {
                        invariant: "checker-weighted-plan-retains-its-native-dense-subject",
                    }.into())
                })?;
                let stamps =
                    fsl_eval::automaton::plan_stamps(system, scheduled.iter().map(PlanStep::delay))
                        .map_err(|original| stop_cause(original.into()))?;
                let mut diverges = true;
                for history in cell.support.iter().flatten() {
                    if !history.tail_diverges(timed, &stamps).map_err(translate)? {
                        diverges = false;
                        break;
                    }
                }
                if !diverges {
                    continue;
                }
            }
            for policy in 0..rules.policy_count() {
                if rules.timed_policy(policy)
                    && !rules
                        .weighted_policy_accepts(policy, &cell.support, &scheduled)
                        .map_err(stop_cause)?
                {
                    return Ok(None);
                }
            }
        }
        if !goal_holds(
            rules,
            states,
            &scheduled,
            &entry.monitors,
            scenarios,
            weighted.is_some(),
        )? {
            continue;
        }
        let Some(value) = objective_value(rules, kind, states, &scheduled, scenarios)? else {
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
                )
                .map_err(stop_cause)?
        } else {
            value
        };
        let replace = best
            .as_ref()
            .is_none_or(|previous| match rules.direction() {
                Direction::Minimize => &value < previous,
                Direction::Maximize => &value > previous,
            });
        if replace {
            best = Some(value);
        }
    }
    Ok(Some(best))
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19", "FSpec-FR-808-AC-1")]
fn native_word_regions<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &R,
    states: &[ModelSimState],
    steps: &[PlanStep],
    last: Option<(&PlanStep, &ModelSimState)>,
    bounds: &[(bool, Rational)],
    cancel: &Cancel,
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
    grow_policy_storage(&mut history, size, &mut system.evaluation_meter())
        .map_err(|original| stop_cause(original.into()))?;
    history.extend(states);
    history.extend(last.map(|(_, post)| post));
    let size = size.checked_sub(1).ok_or_else(bad)?;
    let mut calls = Vec::new();
    grow_policy_storage(&mut calls, size, &mut system.evaluation_meter())
        .map_err(|original| stop_cause(original.into()))?;
    for step in steps.iter().chain(last.map(|(step, _)| step)) {
        let (receiver, arguments) = step.native_values().ok_or_else(bad)?;
        calls.push((step.invocation(), receiver, arguments));
    }
    let timed = rules.dense_timed_system().ok_or_else(bad)?;
    super::timed_regions::native_regions(
        system,
        cancel,
        timed,
        history.iter().copied(),
        calls.into_iter(),
        bounds,
        rules.timed_policy_bounds(),
    )
    .map_err(|original| stop_cause(original.into()))
}

/// The representative prefix of entry `index`, read from the entries. The
/// walk is bounded by the entry's step count, so a parent cycle cannot loop.
fn prefix(entries: &[Entry], mut index: usize) -> (Vec<ModelSimState>, Vec<PlanStep>) {
    let mut states = vec![entries[index].state.clone()];
    let mut steps = Vec::new();
    for _ in 0..entries[index].key.depth {
        let Some((parent, step)) = &entries[index].parent else {
            break;
        };
        steps.push(step.clone());
        index = *parent;
        states.push(entries[index].state.clone());
    }
    states.reverse();
    steps.reverse();
    (states, steps)
}
