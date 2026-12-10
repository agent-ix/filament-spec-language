// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-650's `potential` and `closure` certificate writer and the
//! neutral transport conversion handed to replay's independent checker.

use filament_exact::{Cancel, Rational, ScalarLimits};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::setting::Setting;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{CheckedSynthesis, TemporalClauseNode};

use super::{
    checker_stop_cause, certificate_outcome, limit_reached, zero, NodeKey, ObjectiveKind,
    PlanCertificateChecker, PlanLengths, PlanLimit, PlanRules, PlanSearchLimits, PlanStopCause,
    Search,
};

/// Production checker adapter bound to the checked package and synthesis
/// declaration. This lives at the analyzer/replay boundary; replay's planner
/// reader remains independent of the rank-2 checker.
pub struct CheckedPackagePlanCertificateChecker<'a> {
    package: &'a CheckedPackage,
    synthesis: &'a CheckedSynthesis,
    system: &'a ModelSystem<'a>,
    policies: Vec<&'a TemporalClauseNode>,
    scalar_limits: ScalarLimits,
}

impl<'a> CheckedPackagePlanCertificateChecker<'a> {
    /// Bind independent checking to the checked package and synthesis.
    pub fn new(
        package: &'a CheckedPackage,
        synthesis: &'a CheckedSynthesis,
        system: &'a ModelSystem<'a>,
        policies: Vec<&'a TemporalClauseNode>,
        scalar_limits: ScalarLimits,
    ) -> Self {
        Self {
            package,
            synthesis,
            system,
            policies,
            scalar_limits,
        }
    }
}

impl super::PlanCertificateChecker for CheckedPackagePlanCertificateChecker<'_> {
    fn check<R: PlanRules>(
        &mut self,
        _system: &ModelSystem<'_>,
        _rules: &mut R,
        _certificate: &Certificate,
        _lengths: PlanLengths,
        _limits: PlanSearchLimits,
        transport: &fsl_replay::plan_certificate_transport::PlanCertificateTransport,
        budget: Budget,
        cancel: &Cancel,
        plan_value: Option<&Rational>,
    ) -> Result<CertificateOutcome, PlanStopCause> {
        fsl_replay::check_plan_certificate(
            self.package,
            self.synthesis,
            self.system,
            self.policies.clone(),
            self.scalar_limits,
            transport,
            budget,
            cancel,
            plan_value,
        )
        .map(certificate_outcome)
        .map_err(checker_stop_cause)
    }
}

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

/// Convert the producer's certificate into replay's data-only, base-owned
/// representation before the independent checker reads it.
pub(crate) fn transport(
    certificate: &Certificate,
    lengths: PlanLengths,
    limits: PlanSearchLimits,
) -> fsl_replay::plan_certificate_transport::PlanCertificateTransport {
    use fsl_replay::plan_certificate_transport::{
        CertificateKind as TransportKind, CertificateNodeKey, CertificateObjective,
        CertificateOutcomeState, CertificateScenario, CertificateStep,
        PlanCertificateCheckConfig, PlanCertificateEntry, PlanCertificateTransport,
    };

    let step = |step: &super::PlanStep| CertificateStep {
        invocation: step.invocation().clone(),
        outcome_ordinal: step.outcome_ordinal(),
        delay: step.delay().clone(),
        objective_bound: step
            .objective_bound()
            .map(|(value, attained)| (value.clone(), attained)),
        native: step
            .native_values()
            .map(|(receiver, arguments)| (receiver.clone(), arguments.to_vec())),
        scheduled: step.scheduled_identity().cloned(),
    };

    PlanCertificateTransport {
        kind: match certificate.kind {
            CertificateKind::Potential => TransportKind::Potential,
            CertificateKind::Closure => TransportKind::Closure,
        },
        objective: match certificate.objective {
            ObjectiveKind::StepSum => CertificateObjective::StepSum,
            ObjectiveKind::General => CertificateObjective::General,
        },
        merges: certificate.merges,
        config: PlanCertificateCheckConfig {
            min_length: lengths.min(),
            max_length: lengths.max(),
            max_state_key_bytes: limits.get(PlanLimit::MaxStateKeyBytes),
            max_check_work: limits.get(PlanLimit::MaxCheckWork),
        },
        entries: certificate
            .entries
            .iter()
            .map(|entry| PlanCertificateEntry {
                key: CertificateNodeKey {
                    state: entry.key.state.clone(),
                    monitors: entry.key.monitors.clone(),
                    depth: entry.key.depth,
                    accumulated: entry.key.accumulated.clone(),
                    prefix: entry.key.prefix,
                },
                state: entry.state.clone(),
                scenarios: entry
                    .scenarios
                    .iter()
                    .map(|scenario| CertificateScenario {
                        outcomes: scenario
                            .outcomes
                            .iter()
                            .map(|outcome| CertificateOutcomeState {
                                state: outcome.state.clone(),
                                probability: outcome.probability.clone(),
                                monitors: outcome.monitors.clone(),
                            })
                            .collect(),
                    })
                    .collect(),
                monitors: entry.monitors.clone(),
                parent: entry
                    .parent
                    .as_ref()
                    .map(|(parent, transition)| (*parent, step(transition))),
                value: entry.value.clone(),
                successors: entry
                    .successors
                    .iter()
                    .map(|(transition, target)| (step(transition), *target))
                    .collect(),
            })
            .collect(),
    }
}

/// Write the certificate of a complete exploration, entries in the
/// canonical exploration order (layers by step count, each in FSpec
/// FR-801's within-layer order).
pub(crate) fn write<R: PlanRules>(
    search: &mut Search<'_, '_, R, impl PlanCertificateChecker>,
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
    search: &mut Search<'_, '_, R, impl PlanCertificateChecker>,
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
