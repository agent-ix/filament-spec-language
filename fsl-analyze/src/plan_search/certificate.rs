// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-650's `potential` and `closure` certificates: the writer the
//! search calls after a complete exploration, and the core checker
//! (`check`), which re-derives every entry's successors through
//! [`ModelSystem`] and re-evaluates goal, policy and objective itself.

use filament_exact::{Cancel, Rational};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::setting::Setting;
use ix_trace_rs::implements;

use super::{
    limit_reached, zero, MonitorStep, NodeKey, ObjectiveKind, PlanLengths, PlanLimit, PlanRules,
    PlanSearchLimits, PlanStopCause, PlanView, Search,
};

/// Which certificate a result carries (FSpec FR-650, FR-802).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CertificateKind {
    /// A lower-bound map for a non-negative per-step sum.
    Potential,
    /// The complete set of admissible-prefix nodes.
    Closure,
}

impl CertificateKind {
    /// The wire name.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Potential => "potential",
            Self::Closure => "closure",
        }
    }
}

/// A certificate rule, by FSpec FR-650's rule names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CertificateRule {
    /// Every re-derived step has a record naming the right node.
    Closure,
    /// `pi(n) <= cost(a) + pi(n')` for every record.
    Descent,
    /// `pi(n) <= 0` at every goal node whose length is in the domain.
    Goal,
    /// Entry 0 is the initial node and `pi` of it is the plan's value.
    Initial,
    /// No goal node improves on the reported plan.
    Improvement,
    /// No node reaches the goal.
    GoalFree,
}

impl CertificateRule {
    /// The wire name.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Closure => "closure",
            Self::Descent => "descent",
            Self::Goal => "goal",
            Self::Initial => "initial",
            Self::Improvement => "improvement",
            Self::GoalFree => "goal-free",
        }
    }
}

/// The core checker's verdict.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CertificateOutcome {
    /// Every rule held at every entry.
    Accepted,
    /// The first failing rule and the entry it failed at.
    Rejected {
        /// The rule.
        rule: CertificateRule,
        /// The zero-based entry index.
        entry: usize,
    },
}

/// One certificate entry: its search node, value and successor records.
#[derive(Clone, Debug)]
pub struct Entry {
    key: NodeKey,
    state: ModelSimState,
    scenarios: Vec<super::PlanScenario>,
    monitors: Vec<Vec<u8>>,
    /// The entry that admitted this node and the step, for re-reading the
    /// node's representative prefix.
    parent: Option<(usize, super::PlanStep)>,
    /// `pi` for a potential certificate (`None` is no reachable goal); the
    /// goal node's objective value for a closure certificate.
    value: Option<Rational>,
    /// One record per enabled, prefix-admissible step, in step order: the
    /// step and the successor's entry index.
    successors: Vec<(super::PlanStep, usize)>,
}

/// A written certificate.
#[derive(Clone, Debug)]
pub struct Certificate {
    kind: CertificateKind,
    objective: ObjectiveKind,
    merges: bool,
    entries: Vec<Entry>,
}

impl Certificate {
    /// The number of entries.
    pub fn entries(&self) -> u64 {
        u64::try_from(self.entries.len()).unwrap_or(u64::MAX)
    }

    /// FR-755's tamper seam: remove one successor record before the core
    /// checker reads the certificate. Out-of-range indices change nothing.
    pub(crate) fn drop_successor(&mut self, entry: usize, successor: usize) {
        if let Some(entry) = self.entries.get_mut(entry) {
            if successor < entry.successors.len() {
                entry.successors.remove(successor);
            }
        }
    }

    /// A library test seam: give entry `entry` the state of entry `source`
    /// while its key stays, before the core checker reads the certificate.
    pub(crate) fn forge_state(&mut self, entry: usize, source: usize) {
        if let Some(state) = self.entries.get(source).map(|source| source.state.clone()) {
            if let Some(entry) = self.entries.get_mut(entry) {
                entry.state = state;
            }
        }
    }

    /// Substitute valid reached bytes without relying on a malformed codec.
    pub(crate) fn forge_policy_states<R: PlanRules>(
        &mut self,
        entry: usize,
        source: usize,
        rules: &mut R,
    ) -> Result<(), super::RuleStop> {
        if let Some(source) = self.entries.get(source) {
            let monitors = rules.copy_policy_states(&source.monitors)?;
            let key_monitors = rules.copy_policy_states(&monitors)?;
            if let Some(entry) = self.entries.get_mut(entry) {
                entry.key.monitors = key_monitors;
                entry.monitors = monitors;
            }
        }
        Ok(())
    }

    /// Replace only the recorded total, leaving the native path unchanged.
    pub(crate) fn forge_accumulated(&mut self, entry: usize, value: Rational) {
        if let Some(entry) = self.entries.get_mut(entry) {
            entry.key.accumulated = Some(value);
        }
    }

    /// Replace only the initial potential, without changing source offset.
    pub(crate) fn forge_initial_value(&mut self, value: Rational) {
        if let Some(entry) = self.entries.first_mut() {
            entry.value = Some(value);
        }
    }

    /// A library test seam: point entry `entry`'s parent record at the
    /// entry itself before the core checker reads the certificate.
    pub(crate) fn parent_cycle(&mut self, entry: usize) {
        if let Some(found) = self.entries.get_mut(entry) {
            if let Some((parent, _)) = &mut found.parent {
                *parent = entry;
            }
        }
    }
}

/// Write the certificate of a complete exploration, entries in the
/// canonical exploration order (layers by step count, each in FSpec
/// FR-801's within-layer order).
pub(crate) fn write<R: PlanRules>(
    search: &mut Search<'_, '_, R>,
    kind: CertificateKind,
) -> Result<Certificate, PlanStopCause> {
    let deepest = search
        .nodes
        .iter()
        .map(|node| node.depth)
        .max()
        .unwrap_or(0);
    let mut order = Vec::with_capacity(search.nodes.len());
    for depth in 0..=deepest {
        let mut layer: Vec<usize> = (0..search.nodes.len())
            .filter(|index| search.nodes[*index].depth == depth)
            .collect();
        search.order_layer(&mut layer);
        order.extend(layer);
    }
    let bound = search.request.limits.get(PlanLimit::MaxCertificateEntries);
    let entries = u64::try_from(order.len()).unwrap_or(u64::MAX);
    search
        .budget
        .admit_size(Setting::PlanSearchMaxCertificateEntries, entries)
        .map_err(|stop| match stop {
            BudgetStop::Cancelled(cause) => PlanStopCause::Cancelled(cause),
            BudgetStop::Limit(_) | BudgetStop::Accounting(_) => {
                limit_reached(PlanLimit::MaxCertificateEntries, bound)
            }
        })?;
    let mut position = vec![0; search.nodes.len()];
    for (entry, node) in order.iter().enumerate() {
        position[*node] = entry;
    }
    let potential = match kind {
        CertificateKind::Potential => Some(potentials(search)?),
        CertificateKind::Closure => None,
    };
    let entries = order
        .iter()
        .map(|&index| {
            let node = &search.nodes[index];
            Ok(Entry {
                key: node.key.with_monitors(
                    search
                        .rules
                        .copy_policy_states(&node.key.monitors)
                        .map_err(super::stop_cause)?,
                ),
                state: node.state.clone(),
                scenarios: node.scenarios.clone(),
                monitors: search
                    .rules
                    .copy_policy_states(&node.key.monitors)
                    .map_err(super::stop_cause)?,
                parent: node
                    .parent
                    .as_ref()
                    .map(|(parent, step)| (position[*parent], step.clone())),
                value: match &potential {
                    Some(pi) => pi[index].clone(),
                    None => node.goal.clone(),
                },
                successors: node
                    .successors
                    .iter()
                    .map(|(step, target, _)| (step.clone(), position[*target]))
                    .collect(),
            })
        })
        .collect::<Result<_, PlanStopCause>>()?;
    Ok(Certificate {
        kind,
        objective: search.kind,
        merges: search.rules.merges_prefixes(),
        entries,
    })
}

/// `pi(n)`: the least remaining cost to a goal node, `None` when none is
/// reachable within the length bound.
fn potentials<R: PlanRules>(
    search: &mut Search<'_, '_, R>,
) -> Result<Vec<Option<Rational>>, PlanStopCause> {
    let mut pi: Vec<Option<Rational>> = vec![None; search.nodes.len()];
    let deepest = search
        .nodes
        .iter()
        .map(|node| node.depth)
        .max()
        .unwrap_or(0);
    for depth in (0..=deepest).rev() {
        for index in 0..search.nodes.len() {
            let node = &search.nodes[index];
            if node.depth != depth {
                continue;
            }
            let mut best = node.goal.as_ref().map(|_| zero());
            for (_, target, cost) in &node.successors {
                if let Some(rest) = &pi[*target] {
                    if let Some(through) = search
                        .rules
                        .add_objective_values(cost, rest)
                        .map_err(super::stop_cause)?
                    {
                        if best.as_ref().is_none_or(|kept| through < *kept) {
                            best = Some(through);
                        }
                    }
                }
            }
            pi[index] = best;
        }
    }
    Ok(pi)
}

/// The checker's own meter: one `max_check_work` unit per entry read and
/// per successor re-derived.
struct CheckMeter<'c> {
    budget: Budget,
    _cancel: &'c Cancel,
}

impl CheckMeter<'_> {
    fn charge(&mut self) -> Result<(), PlanStopCause> {
        let bound = self.budget.bound(Setting::PlanSearchMaxCheckWork);
        self.budget
            .charge(Setting::PlanSearchMaxCheckWork, 1)
            .map_err(|stop| match stop {
                BudgetStop::Cancelled(cause) => PlanStopCause::Cancelled(cause),
                BudgetStop::Limit(_) | BudgetStop::Accounting(_) => {
                    limit_reached(PlanLimit::MaxCheckWork, bound)
                }
            })
    }
}

/// The current producer-local FR-650 check: re-derive every entry's
/// successors by exact evaluation of the model's operations and the policy
/// monitors, and check the certificate's rules through the producer's
/// [`PlanRules`] implementation. This is the named temporary exception in
/// ADR-040 D-9; the independent checked-package reader is tracked by
/// QSL-4411. `plan_value` is the reported plan's objective value, `None` for
/// a certificate of infeasibility.
///
/// # Errors
/// [`PlanStopCause`] when `max_check_work`, the evaluation meter or a
/// cancellation stops the check before a verdict.
#[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
pub(crate) fn check<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &mut R,
    certificate: &Certificate,
    lengths: PlanLengths,
    limits: PlanSearchLimits,
    budget: Budget,
    cancel: &Cancel,
    plan_value: Option<&Rational>,
) -> Result<CertificateOutcome, PlanStopCause> {
    let mut meter = CheckMeter {
        budget,
        _cancel: cancel,
    };
    let reject = |rule, entry| Ok(CertificateOutcome::Rejected { rule, entry });
    let entries = &certificate.entries;
    // Rule `initial`: entry 0 is the initial node.
    let Some(start) = system
        .try_initial()
        .map_err(|stop| super::stop_cause(super::RuleStop::NativeConstruction(stop)))?
        .into_iter()
        .next()
    else {
        return reject(CertificateRule::Initial, 0);
    };
    let Some(start_admissible) = invariants_hold(system, &start)? else {
        return reject(CertificateRule::Initial, 0);
    };
    let mut monitors = rules.policy_states().map_err(super::stop_cause)?;
    let mut start_rejected = !start_admissible;
    if start_admissible {
        for policy in 0..rules.policy_count() {
            match rules
                .policy_start(policy, &start)
                .map_err(super::stop_cause)?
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
    let start_key_matches = if rules.probabilistic() {
        let scenario = super::distribution::initial(start.clone(), monitors.clone());
        super::distribution::key(
            system,
            std::slice::from_ref(&scenario),
            limits.get(PlanLimit::MaxStateKeyBytes),
        )
        .is_ok_and(|key| key == first.key.state)
    } else {
        system
            .state_key(
                &start,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .is_ok_and(|(key, _)| key == first.key.state)
    };
    if !start_key_matches
        || rules
            .compare_policy_states(&monitors, &first.monitors)
            .map_err(super::stop_cause)?
            != std::cmp::Ordering::Equal
        || first.key.depth != 0
        || first.parent.is_some()
    {
        return reject(CertificateRule::Initial, 0);
    }
    for (index, entry) in entries.iter().enumerate() {
        meter.charge()?;
        // The entry's stored state is the state its key names, and (past
        // entry 0) its parent record names an earlier entry that records
        // the step into it.
        if rules.probabilistic() {
            let matches = super::distribution::key(
                system,
                &entry.scenarios,
                limits.get(PlanLimit::MaxStateKeyBytes),
            )
            .is_ok_and(|key| key == entry.key.state)
                && entry
                    .scenarios
                    .first()
                    .and_then(|scenario| scenario.outcomes.first())
                    .is_some_and(|outcome| {
                        system
                            .state_key(
                                &outcome.state,
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                            )
                            .is_ok_and(|(key, _)| {
                                system
                                    .state_key(
                                        &entry.state,
                                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                                    )
                                    .is_ok_and(|(representative, _)| key == representative)
                            })
                    });
            if !matches {
                return reject(CertificateRule::Closure, index);
            }
        } else {
            match system.state_key(
                &entry.state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            ) {
                Ok((key, _)) if key == entry.key.state => {}
                _ => return reject(CertificateRule::Closure, index),
            }
        }
        if index > 0 && !parent_records(entries, index) {
            return reject(CertificateRule::Closure, index);
        }
        let (states, steps) = prefix(entries, index);
        if entry.key.depth >= lengths.max() {
            continue;
        }
        if rules.probabilistic() {
            if !check_probabilistic_successors(ProbabilisticSuccessorContext {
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
            })? {
                return reject(CertificateRule::Closure, index);
            }
            continue;
        }
        let native = rules.native_operations();
        let mut derived = Vec::new();
        if let Some(operations) = &native {
            use fsl_eval::simulation::model::{
                ClauseOutcome, NativeCandidateControl as Control, NativeCandidateEvent as Event,
            };
            let mut denied = None;
            let mut refused = false;
            let visited = system.visit_plan_candidates(
                &entry.state,
                operations,
                Some(cancel),
                &mut |event| match event {
                    Event::Begin(_) | Event::Disabled(_) => Control::Continue,
                    Event::Completed {
                        transition,
                        receiver,
                        arguments,
                        state,
                        outcome,
                    } => match meter.charge() {
                        Ok(()) => {
                            let step = match super::PlanStep::from_native(
                                transition.clone(),
                                outcome,
                                receiver,
                                arguments,
                                system,
                            ) {
                                Ok(step) => step,
                                Err(stop) => {
                                    denied = Some(super::stop_cause(stop));
                                    return Control::Stop;
                                }
                            };
                            let prefix = super::PlanView {
                                states: &states,
                                steps: &steps,
                                scenarios: &[],
                                probability: None,
                            };
                            let step = match rules.prepare_step(&prefix, &step, state) {
                                Ok(Some(step)) => step,
                                Ok(None) => return Control::Continue,
                                Err(stop) => {
                                    denied = Some(super::stop_cause(stop));
                                    return Control::Stop;
                                }
                            };
                            let key = match rules.step_key(&step) {
                                Ok(key) => key,
                                Err(stop) => {
                                    denied = Some(super::stop_cause(stop));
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
                            denied = Some(super::retained_family_incomplete_stop(outcome).expect(
                                "the original event was classified as semantic incomplete",
                            ));
                            Control::Stop
                        }
                        ClauseOutcome::Allocation { .. } => {
                            denied = Some(PlanStopCause::NativeFailure(
                                super::PlanSearchError::RetainedNativeEvaluation(outcome),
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
                },
            );
            if let Some(stop) = denied {
                return Err(stop);
            }
            if let Err(stop) = visited {
                if let Some(cause) = cancel.cause() {
                    return Err(PlanStopCause::Cancelled(cause));
                }
                match super::expansion_stop(stop, system) {
                    super::Stop::Cause(cause) => return Err(cause),
                    super::Stop::Error(_) | super::Stop::Negative(_) => {
                        return reject(CertificateRule::Closure, index);
                    }
                }
            }
            if refused {
                return reject(CertificateRule::Closure, index);
            }
        } else {
            let expansion = match system.successors(&entry.state) {
                Ok(expansion) => expansion,
                Err(_) => return reject(CertificateRule::Closure, index),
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
                    let step = super::PlanStep::from(step);
                    Ok(((rules.step_key(&step)?, None), step, state))
                })
                .collect::<Result<_, super::RuleStop>>()
                .map_err(super::stop_cause)?;
            derived.sort_by(|left, right| left.0.cmp(&right.0));
        }
        let prefix_total = if certificate.objective == ObjectiveKind::StepSum {
            let Some(total) = step_total(rules, &states, &steps)? else {
                return reject(CertificateRule::Closure, index);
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
            match invariants_hold(system, &state)? {
                Some(true) => {}
                Some(false) => continue,
                None => return reject(CertificateRule::Closure, index),
            }
            let mut next_monitors = rules.policy_states().map_err(super::stop_cause)?;
            let mut rejected = false;
            for (policy, monitor) in entry.monitors.iter().enumerate() {
                match rules
                    .policy_advance(policy, monitor, &state)
                    .map_err(super::stop_cause)?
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
                let mut extended_states = states.clone();
                extended_states.push(state.clone());
                let mut extended_steps = steps.clone();
                extended_steps.push(step.clone());
                let view = PlanView {
                    states: &extended_states,
                    steps: &extended_steps,
                    scenarios: &[],
                    probability: None,
                };
                let Some(cost) = rules
                    .step_cost_typed(&view, extended_steps.len() - 1)
                    .map_err(super::stop_cause)?
                else {
                    continue;
                };
                let Some(next) = rules
                    .extend_step_sum(&view, total, &cost)
                    .map_err(super::stop_cause)?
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
                return reject(CertificateRule::Closure, index);
            };
            let Some(successor) = entries.get(*target) else {
                return reject(CertificateRule::Closure, index);
            };
            let Ok((state_key, _)) = system.state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            ) else {
                return reject(CertificateRule::Closure, index);
            };
            // With no cost dominance the node keeps its accumulated value,
            // which the re-derived step must reproduce.
            let accumulated = entry.key.accumulated.as_ref().and(accumulated);
            let names_node = successor.key.state == state_key
                && rules
                    .compare_policy_states(&successor.key.monitors, &next_monitors)
                    .map_err(super::stop_cause)?
                    == std::cmp::Ordering::Equal
                && successor.key.depth == entry.key.depth + 1
                && successor.key.accumulated == accumulated
                && (certificate.merges
                    || successor.parent.as_ref().map(|(parent, _)| *parent) == Some(index));
            if !names_node {
                return reject(CertificateRule::Closure, index);
            }
            if certificate.kind == CertificateKind::Potential {
                // Rule `descent`: pi(n) <= cost(a) + pi(n').
                let holds = match (&entry.value, &successor.value) {
                    (_, None) => true,
                    (None, Some(_)) => false,
                    (Some(pi), Some(rest)) => rules
                        .add_objective_values(&cost, rest)
                        .map_err(super::stop_cause)?
                        .is_some_and(|through| *pi <= through),
                };
                if !holds {
                    return reject(CertificateRule::Descent, index);
                }
            }
        }
        // Every record names a re-derived, admissible step.
        if records != entry.successors.len() {
            return reject(CertificateRule::Closure, index);
        }
    }
    // The goal-dependent rules re-evaluate the goal at every entry whose
    // step count is in the domain.
    for (index, entry) in entries.iter().enumerate() {
        let (states, steps) = prefix(entries, index);
        let mut goal = lengths.contains(entry.key.depth)
            && goal_holds(rules, &states, &steps, &entry.monitors, &entry.scenarios)?;
        let value = if goal {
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
        goal = value.is_some();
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
                            super::Direction::Minimize => value < *plan,
                            super::Direction::Maximize => value > *plan,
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
    if certificate.kind == CertificateKind::Potential {
        let offset = rules
            .objective_offset(&PlanView {
                states: std::slice::from_ref(&start),
                steps: &[],
                scenarios: &[],
                probability: None,
            })
            .map_err(super::stop_cause)?;
        let initial = match first.value.as_ref().zip(offset) {
            Some((value, offset)) => rules
                .add_objective_values(value, &offset)
                .map_err(super::stop_cause)?,
            None => None,
        };
        if initial.as_ref() != plan_value {
            return reject(CertificateRule::Initial, 0);
        }
    }
    Ok(CertificateOutcome::Accepted)
}

/// The arguments needed to independently check one probabilistic entry.
struct ProbabilisticSuccessorContext<'a, 's, 'c, R> {
    system: &'a ModelSystem<'s>,
    rules: &'a mut R,
    entry: &'a Entry,
    index: usize,
    entries: &'a [Entry],
    states: &'a [ModelSimState],
    steps: &'a [super::PlanStep],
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
fn check_probabilistic_successors<R: PlanRules>(
    context: ProbabilisticSuccessorContext<'_, '_, '_, R>,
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
        meter,
        limits,
        cancel,
    } = context;
    let actions = match super::distribution::common_actions(system, &entry.scenarios, cancel) {
        Ok(actions) => actions,
        Err(super::distribution::AdvanceError::Expansion(stop)) => {
            return Err(match super::expansion_stop(stop, system) {
                super::Stop::Cause(cause) => cause,
                super::Stop::Error(error) => PlanStopCause::NativeFailure(error),
                super::Stop::Negative(_) => {
                    PlanStopCause::NativeFailure(super::PlanSearchError::Expansion(stop))
                }
            });
        }
        Err(super::distribution::AdvanceError::NativeEvaluation(original)) => {
            return Err(PlanStopCause::NativeFailure(
                super::PlanSearchError::NativeEvaluation(original),
            ));
        }
        Err(super::distribution::AdvanceError::RetainedNativeEvaluation(original)) => {
            return Err(PlanStopCause::NativeFailure(
                super::PlanSearchError::RetainedNativeEvaluation(original),
            ));
        }
        Err(super::distribution::AdvanceError::RetainedFamilyIncomplete(source)) => {
            return Err(PlanStopCause::RetainedFamilySemanticIncomplete(source));
        }
        Err(super::distribution::AdvanceError::FamilyIncomplete(cause)) => {
            return Err(PlanStopCause::from_family_incomplete(cause));
        }
        Err(super::distribution::AdvanceError::Undecided { state, clause }) => {
            if let Some(clause) = clause {
                return Err(PlanStopCause::ContractUndefined { clause, state });
            }
            return Ok(false);
        }
        Err(super::distribution::AdvanceError::StateKey) => return Ok(false),
    };
    let prefix_total = if certificate.objective == ObjectiveKind::StepSum {
        let Some(total) = step_total(rules, states, steps)? else {
            return Ok(false);
        };
        Some(total)
    } else {
        None
    };
    let mut records = 0_usize;
    for action in actions {
        meter.charge()?;
        let Some(draw) = action.draws.first() else {
            continue;
        };
        let candidate = match super::PlanStep::from_action(&action, draw, system) {
            Ok(step) => step,
            Err(stop) => return Err(super::stop_cause(stop)),
        };
        let mut scenarios = match super::distribution::advance_scenarios(
            system,
            &entry.scenarios,
            &action.identity,
            cancel,
        ) {
            Ok(Some(scenarios)) => scenarios,
            Ok(None) => return Ok(false),
            Err(super::distribution::AdvanceError::Expansion(stop)) => {
                return Err(match super::expansion_stop(stop, system) {
                    super::Stop::Cause(cause) => cause,
                    super::Stop::Error(error) => PlanStopCause::NativeFailure(error),
                    super::Stop::Negative(_) => {
                        PlanStopCause::NativeFailure(super::PlanSearchError::Expansion(stop))
                    }
                });
            }
            Err(super::distribution::AdvanceError::NativeEvaluation(original)) => {
                return Err(PlanStopCause::NativeFailure(
                    super::PlanSearchError::NativeEvaluation(original),
                ));
            }
            Err(super::distribution::AdvanceError::RetainedNativeEvaluation(original)) => {
                return Err(PlanStopCause::NativeFailure(
                    super::PlanSearchError::RetainedNativeEvaluation(original),
                ));
            }
            Err(super::distribution::AdvanceError::RetainedFamilyIncomplete(source)) => {
                return Err(PlanStopCause::RetainedFamilySemanticIncomplete(source));
            }
            Err(super::distribution::AdvanceError::FamilyIncomplete(cause)) => {
                return Err(PlanStopCause::from_family_incomplete(cause));
            }
            Err(super::distribution::AdvanceError::Undecided { state, clause }) => {
                if let Some(clause) = clause {
                    return Err(PlanStopCause::ContractUndefined { clause, state });
                }
                return Ok(false);
            }
            Err(super::distribution::AdvanceError::StateKey) => return Ok(false),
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
                let mut next = rules.policy_states().map_err(super::stop_cause)?;
                for (policy, monitor) in outcome.monitors.iter().enumerate() {
                    match rules
                        .policy_advance(policy, monitor, &outcome.state)
                        .map_err(super::stop_cause)?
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
        let Some(step) = rules
            .prepare_step(&prefix, &candidate, &representative)
            .map_err(super::stop_cause)?
        else {
            continue;
        };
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
                .map_err(super::stop_cause)?
            else {
                continue;
            };
            let Some(next) = rules
                .extend_step_sum(&view, total, &cost)
                .map_err(super::stop_cause)?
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
            return Ok(false);
        };
        let Some(successor) = entries.get(*target) else {
            return Ok(false);
        };
        let state_key =
            super::distribution::key(system, &scenarios, limits.get(PlanLimit::MaxStateKeyBytes));
        let Ok(state_key) = state_key else {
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
                .map_err(super::stop_cause)?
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
                    .map_err(super::stop_cause)?
                    .is_some_and(|through| *pi <= through),
            };
            if !holds {
                return Ok(false);
            }
        }
    }
    Ok(records == entry.successors.len())
}

/// Whether every state clause and invariant holds at `state`; `None` when
/// the evaluation fails for a reason other than a limit. A state whose
/// invariant cannot be decided ends the check with
/// [`PlanStopCause::InvariantUndetermined`]: a derivation resting on it is
/// not a proof, and the cause is distinct from a rejected certificate.
fn invariants_hold(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
) -> Result<Option<bool>, PlanStopCause> {
    match super::admission(system, state) {
        Ok(super::Admission::Admitted) => Ok(Some(true)),
        Ok(super::Admission::Violated) => Ok(Some(false)),
        Ok(super::Admission::Undetermined(invariant)) => {
            let key = system
                .state_key(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .map(|(key, _)| key)
                .unwrap_or_default();
            Err(PlanStopCause::InvariantUndetermined {
                invariant,
                state: key,
            })
        }
        Err(stop) => match super::expansion_stop(stop, system) {
            super::Stop::Cause(cause) => Err(cause),
            super::Stop::Negative(_) | super::Stop::Error(_) => Ok(None),
        },
    }
}

/// The objective value of the plan `states`/`steps`, recomputed: the step
/// cost sum or the objective expression; `None` when it is undefined.
fn objective_value<R: PlanRules>(
    rules: &mut R,
    kind: ObjectiveKind,
    states: &[ModelSimState],
    steps: &[super::PlanStep],
    scenarios: &[super::PlanScenario],
) -> Result<Option<Rational>, PlanStopCause> {
    match kind {
        ObjectiveKind::General => rules
            .objective(&PlanView {
                states,
                steps,
                scenarios,
                probability: None,
            })
            .map_err(super::stop_cause),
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
                .map_err(super::stop_cause)
        }
    }
}

/// Recompute the ordered sum independently of the recorded node values.
fn step_total<R: PlanRules>(
    rules: &mut R,
    states: &[ModelSimState],
    steps: &[super::PlanStep],
) -> Result<Option<super::StepTotal>, PlanStopCause> {
    let mut sum = super::StepTotal::from_rational(zero());
    for index in 0..steps.len() {
        let view = PlanView {
            states: &states[..=index + 1],
            steps: &steps[..=index],
            scenarios: &[],
            probability: None,
        };
        let Some(cost) = rules
            .step_cost_typed(&view, index)
            .map_err(super::stop_cause)?
        else {
            return Ok(None);
        };
        let Some(total) = rules
            .extend_step_sum(&view, &sum, &cost)
            .map_err(super::stop_cause)?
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

fn goal_holds<R: PlanRules>(
    rules: &mut R,
    states: &[ModelSimState],
    steps: &[super::PlanStep],
    monitors: &[Vec<u8>],
    scenarios: &[super::PlanScenario],
) -> Result<bool, PlanStopCause> {
    let view = PlanView {
        states,
        steps,
        scenarios,
        probability: None,
    };
    if !rules.goal(&view).map_err(super::stop_cause)? {
        return Ok(false);
    }
    let Some(last) = states.last() else {
        return Ok(false);
    };
    if !scenarios.is_empty() {
        for scenario in scenarios {
            for outcome in &scenario.outcomes {
                for (policy, monitor) in outcome.monitors.iter().enumerate() {
                    if !rules
                        .policy_accepts(policy, monitor, &outcome.state)
                        .map_err(super::stop_cause)?
                    {
                        return Ok(false);
                    }
                }
            }
        }
    } else {
        for (policy, monitor) in monitors.iter().enumerate() {
            if !rules
                .policy_accepts(policy, monitor, last)
                .map_err(super::stop_cause)?
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// The representative prefix of entry `index`, read from the entries. The
/// walk is bounded by the entry's step count, so a parent cycle cannot loop.
fn prefix(entries: &[Entry], mut index: usize) -> (Vec<ModelSimState>, Vec<super::PlanStep>) {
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

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use filament_exact::{Cancel, Rational, ScalarLimits};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelSimulationRequest, PopulationUniverse,
    };
    use fsl_eval::simulation::TransitionSystem;
    use fsl_foundation::SourceIdentity;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::intake::admit_unit;
    use fsl_semantics::model::observation::{document_reference, DocumentRef, ObservationLimits};
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::*;
    use crate::plan_search::{
        Direction, MonitorStep, ObjectiveKind, PlanLengths, PlanRules, PlanSearchLimits, PlanStep,
        PlanStopCause, PlanView, RuleStop,
    };

    struct Rules;

    impl PlanRules for Rules {
        type StepKey = ();

        fn direction(&self) -> Direction {
            Direction::Minimize
        }

        fn objective_kind(&self) -> ObjectiveKind {
            ObjectiveKind::General
        }

        fn merges_prefixes(&self) -> bool {
            false
        }

        fn step_key(&mut self, _: &PlanStep) -> Result<Self::StepKey, RuleStop> {
            Ok(())
        }

        fn policy_count(&self) -> usize {
            0
        }

        fn policy_start(&mut self, _: usize, _: &ModelSimState) -> Result<MonitorStep, RuleStop> {
            unreachable!("the test has no policies")
        }

        fn policy_advance(
            &mut self,
            _: usize,
            _: &[u8],
            _: &ModelSimState,
        ) -> Result<MonitorStep, RuleStop> {
            unreachable!("the test has no policies")
        }

        fn policy_accepts(
            &mut self,
            _: usize,
            _: &[u8],
            _: &ModelSimState,
        ) -> Result<bool, RuleStop> {
            unreachable!("the test has no policies")
        }

        fn goal(&mut self, _: &PlanView<'_>) -> Result<bool, RuleStop> {
            Ok(false)
        }

        fn step_cost(&mut self, _: &PlanView<'_>, _: usize) -> Result<Option<Rational>, RuleStop> {
            Ok(Some(crate::plan_search::zero()))
        }

        fn objective(&mut self, _: &PlanView<'_>) -> Result<Option<Rational>, RuleStop> {
            Ok(None)
        }
    }

    fn with_system(test: impl FnOnce(&ModelSystem<'_>, ModelSimState)) {
        let domain = filament_specification::published_file(
            "proposals/planning-v1/fixtures/counter/model.semantic-ir.json",
        )
        .expect("FSpec publishes the planning counter model");
        let packages = fsl_model_intake::package_input([domain]).expect("the model package admits");
        let unit = b"language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.value.complete/v1\";\n\
            model M = \"example/plan-counter\";\n\
            function q using v(x: Integer): Integer pure { 6 mod x }\n\
            pre CanDivide using v on M::Counter::inc { q(self.value - 1) > 0 }\n";
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("agent-ix", "qsl3561"),
            "qsl3561.native",
            unit,
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("the unit parses");
        assert!(
            parsed.is_admissible(),
            "S1 diagnostics: {:?}",
            parsed.diagnostics()
        );
        let built = fsl_forms::build_unit(&parsed).expect("the unit forms build");
        let models = admit_unit(
            &built.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
        )
        .expect("the model selection admits")
        .with_parsed_operation_clauses(|text| {
            fsl_forms::parse_clause_text(
                &fsl_cst::ParserContext::new(),
                text,
                fsl_cst::SyntaxLimits::default(),
            )
        })
        .expect("the operation clause parses");
        let declarations = fsl_semantics::check::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "qsl3561".to_owned(),
            built,
            models,
            Vec::new(),
        )
        .expect("the unit assembles");
        let graph = declarations
            .check(
                CheckMode::Kernel,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the unit checks");
        let package = fsl_package::CheckedPackage::link(graph);
        let snapshot = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "s0"},
            "observation": "current",
            "model": {"identity": "example/plan-counter"},
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{
                "population": "ix://example/plan-counter/counters",
                "complete": true,
                "objects": [{
                    "key": "c",
                    "type": "ix://example/plan-counter/Counter",
                    "fields": {"value": {"integer": "1"}}
                }]
            }]
        })
        .to_string()
        .into_bytes();
        let reference = document_reference(&snapshot).expect("snapshot reference");
        let snapshots = BTreeMap::from([(reference, snapshot)]);
        let initial = vec![DocumentRef {
            authority: "test".to_owned(),
            identity: "s0".to_owned(),
        }];
        let system = ModelSystem::new(ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&package),
            packages: &packages,
            normalization: ModelNormalizationLimits::default(),
            snapshots: &snapshots,
            initial,
            universes: vec![PopulationUniverse {
                population: filament_checked::key::DeclarationKey {
                    package: "example/plan-counter".to_owned(),
                    node: "ix://example/plan-counter/counters".to_owned(),
                },
                keys: vec!["c".to_owned()],
            }],
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            meter: ScalarLimits {
                integer_bits: 1 << 20,
                decimal_digits: 1 << 20,
                scale_expansion: 1 << 20,
                text_input_bytes: 1 << 20,
                text_scalars: 1 << 20,
                normalized_scalars: 1 << 20,
                unit_edges: 1 << 20,
                value_occurrences: 1 << 20,
                work_units: 1 << 30,
                result_units: 1 << 30,
                projection_bytes: 1 << 30,
            },
            emit: fsl_package::EmitLimits::fixture(),
        })
        .expect("the model system admits");
        let initial = system
            .try_initial()
            .expect("the initial states construct")
            .into_iter()
            .next()
            .expect("one initial state");
        test(&system, initial);
    }

    #[test]
    #[trace("TC-2862", "FR-1012-AC-9")]
    fn qsl3561_checker_reports_reachable_undefined_contract() {
        with_system(|system, state| {
            let key = system
                .state_key(
                    &state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .expect("the initial state keys")
                .0;
            let certificate = Certificate {
                kind: CertificateKind::Closure,
                objective: ObjectiveKind::General,
                merges: false,
                entries: vec![Entry {
                    key: super::super::NodeKey {
                        state: key,
                        monitors: Vec::new(),
                        depth: 0,
                        accumulated: None,
                        prefix: None,
                    },
                    state,
                    scenarios: Vec::new(),
                    monitors: Vec::new(),
                    parent: None,
                    value: None,
                    successors: Vec::<(PlanStep, usize)>::new(),
                }],
            };
            let limits = PlanSearchLimits::default();
            let cancel = Cancel::new();
            let budget = Budget::from_settings(&limits, system.meter_limits(), &cancel);
            let stop = check(
                system,
                &mut Rules,
                &certificate,
                PlanLengths::new(0, 1).expect("valid lengths"),
                limits,
                budget,
                &cancel,
                None,
            )
            .expect_err("the checker refuses its undefined reachable expansion");
            assert!(matches!(
                stop,
                PlanStopCause::ContractUndefined { clause, .. } if clause == "CanDivide"
            ));
        });
    }
}
