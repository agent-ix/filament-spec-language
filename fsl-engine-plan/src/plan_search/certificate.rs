// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-650's `potential` and `closure` certificate writer and the
//! neutral transport conversion handed to replay's independent checker.

use filament_exact::Rational;
use fsl_eval::automaton::PolicyStateError;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelSimState;
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::setting::Setting;
use fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateSelection;
use fsl_replay_base::certificate::subject::vocabulary::CheckedSubject;
use fsl_replay_base::plan_certificate_transport::CertificateKind;
use ix_trace_rs::implements;

use crate::copy;
use crate::plan_source::PlanOperations;

use super::{
    certificate_outcome, kernel_stop_cause, limit_reached, zero, NodeKey, ObjectiveKind,
    PlanCertificateChecker, PlanLengths, PlanLimit, PlanSearchLimits, PlanStopCause, Search,
};

type CertificateResult<S, E, T> = Result<Certificate<S>, PlanStopCause<E, T>>;
type PotentialResult<E, T> = Result<Vec<Option<Rational>>, PlanStopCause<E, T>>;

/// Checker adapter bound to the checked package, synthesis declaration and
/// caller-selected independent checker. Only accounting is shared with search.
pub struct CheckedPackagePlanCertificateChecker<'a, E: std::fmt::Debug, T> {
    subject: CheckedSubject<'a>,
    selection: PlanCertificateSelection<'a>,
    map_stop: for<'c> fn(
        fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateCheckStop,
        &EvalContext<'c>,
    ) -> PlanStopCause<E, T>,
    checker: for<'r, 'c> fn(
        fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateCheckRequest<'r>,
        &mut EvalContext<'c>,
    ) -> Result<
        fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateOutcome,
        fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateCheckStop,
    >,
}

impl<'a, E: std::fmt::Debug, T> CheckedPackagePlanCertificateChecker<'a, E, T> {
    /// Bind the caller's independent checker to the checked package and synthesis.
    #[implements("FR-1051-AC-4")]
    pub fn new(
        subject: CheckedSubject<'a>,
        selection: PlanCertificateSelection<'a>,
        map_stop: for<'c> fn(
            fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateCheckStop,
            &EvalContext<'c>,
        ) -> PlanStopCause<E, T>,
        checker: for<'r, 'c> fn(
            fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateCheckRequest<'r>,
            &mut EvalContext<'c>,
        ) -> Result<
            fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateOutcome,
            fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateCheckStop,
        >,
    ) -> Self {
        Self {
            subject,
            selection,
            checker,
            map_stop,
        }
    }
}

impl<E: std::fmt::Debug, T> super::PlanCertificateChecker<E, T>
    for CheckedPackagePlanCertificateChecker<'_, E, T>
{
    #[implements("FR-755-AC-1", "FR-755-AC-2")]
    fn check(
        &mut self,
        transport: fsl_replay_base::plan_certificate_transport::PlanCertificateTransport,
        budget: Budget,
        plan_value: Option<&Rational>,
        exec: &mut EvalContext<'_>,
    ) -> Result<CertificateOutcome, PlanStopCause<E, T>> {
        (self.checker)(
            fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateCheckRequest {
                subject: &self.subject,
                selection: &self.selection,
                transport,
                budget,
                plan_value,
            },
            exec,
        )
        .map(certificate_outcome)
        .map_err(|stop| (self.map_stop)(stop, exec))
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
#[derive(Debug)]
pub struct Entry<S> {
    key: NodeKey,
    state: ModelSimState,
    scenarios: Vec<super::PlanScenario>,
    monitors: Vec<Vec<u8>>,
    timed_cells: Vec<fsl_replay_base::plan_certificate_transport::TimedCertificateCell>,
    weighted_clock_cell: Option<fsl_replay_base::plan_certificate_transport::TimedCertificateCell>,
    /// The entry that admitted this node and the step, for re-reading the
    /// node's representative prefix.
    parent: Option<(usize, S)>,
    /// `pi` for a potential certificate (`None` is no reachable goal); the
    /// goal node's objective value for a closure certificate.
    value: Option<Rational>,
    /// One record per enabled, prefix-admissible step, in step order: the
    /// step and the successor's entry index.
    successors: Vec<(S, usize)>,
}

/// A written certificate.
#[derive(Debug)]
pub struct Certificate<S> {
    kind: CertificateKind,
    objective: ObjectiveKind,
    merges: bool,
    entries: Vec<Entry<S>>,
}

impl<S> Certificate<S> {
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
            } else if successor - entry.successors.len() < entry.timed_cells.len() {
                entry.timed_cells.remove(successor - entry.successors.len());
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
    pub(crate) fn forge_policy_states<R, O: PlanOperations<R>>(
        &mut self,
        entry: usize,
        source: usize,
        rules: &mut R,
        ctx: &mut EvalContext<'_>,
        ops: &O,
    ) -> Result<(), O::Stop> {
        if let Some(source) = self.entries.get(source) {
            let monitors = ops.copy_policy_states(rules, ctx, &source.monitors)?;
            let key_monitors = ops.copy_policy_states(rules, ctx, &monitors)?;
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
pub(crate) fn transport<R, O: PlanOperations<R>>(
    ops: &O,
    certificate: Certificate<O::Step>,
    lengths: PlanLengths,
    limits: PlanSearchLimits,
) -> fsl_replay_base::plan_certificate_transport::PlanCertificateTransport {
    use fsl_replay_base::plan_certificate_transport::{
        CertificateNodeKey, CertificateObjective, CertificateOutcomeState, CertificateScenario,
        PlanCertificateCheckConfig, PlanCertificateEntry, PlanCertificateTransport,
    };

    let step = |step: O::Step| ops.certificate_step(step);

    PlanCertificateTransport {
        kind: certificate.kind,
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
            .into_iter()
            .map(|entry| PlanCertificateEntry {
                key: CertificateNodeKey {
                    state: entry.key.state,
                    monitors: entry.key.monitors,
                    depth: entry.key.depth,
                    accumulated: entry.key.accumulated,
                    prefix: entry.key.prefix,
                },
                state: entry.state,
                scenarios: entry
                    .scenarios
                    .into_iter()
                    .map(|scenario| CertificateScenario {
                        outcomes: scenario
                            .outcomes
                            .into_iter()
                            .map(|outcome| CertificateOutcomeState {
                                state: outcome.state,
                                probability: outcome.probability,
                                monitors: outcome.monitors,
                            })
                            .collect(),
                    })
                    .collect(),
                monitors: entry.monitors,
                timed_cells: entry.timed_cells,
                weighted_clock_cell: entry.weighted_clock_cell,
                parent: entry
                    .parent
                    .map(|(parent, transition)| (parent, step(transition))),
                value: entry.value,
                successors: entry
                    .successors
                    .into_iter()
                    .map(|(transition, target)| (step(transition), target))
                    .collect(),
            })
            .collect(),
    }
}

/// Write the certificate of a complete exploration, entries in the
/// canonical exploration order (layers by step count, each in FSpec
/// FR-801's within-layer order).
pub(crate) fn write<R, O: PlanOperations<R>>(
    search: &mut Search<'_, '_, '_, R, O, impl PlanCertificateChecker<O::Stop, O::Retained>>,
    kind: CertificateKind,
) -> CertificateResult<O::Step, O::Stop, O::Retained> {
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
        search.order_layer(&mut layer)?;
        order.extend(layer);
    }
    let bound = search.request.limits.get(PlanLimit::MaxCertificateEntries);
    let entries = u64::try_from(order.len()).unwrap_or(u64::MAX);
    search
        .budget
        .admit_size(Setting::PlanSearchMaxCertificateEntries, entries)
        .map_err(|stop| match stop {
            BudgetStop::Cancelled(cause) => PlanStopCause::Cancelled(cause),
            BudgetStop::Limit(_) | BudgetStop::Kernel(_) | BudgetStop::NotHeld(_) => {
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
    let mut entries = Vec::new();
    {
        let route = crate::route::RouteParts::of(search.ctx);
        crate::route::growth(&mut entries, order.len(), &route)
            .map_err(|stop| kernel_cause(search.ctx, stop))?;
    }
    for &index in &order {
        let monitors = search
            .ops
            .copy_policy_states(search.rules, search.ctx, &search.nodes[index].key.monitors)
            .map_err(|stop| search.ops.stop_cause(stop, search.ctx))?;
        let key_monitors = search
            .ops
            .copy_policy_states(search.rules, search.ctx, &monitors)
            .map_err(|stop| search.ops.stop_cause(stop, search.ctx))?;
        let node = &mut search.nodes[index];
        let ctx = &*search.ctx;
        let key = node
            .key
            .with_monitors(key_monitors, ctx)
            .map_err(|error| search.ops.stop_cause(O::Stop::from(error), search.ctx))?;
        let state = search
            .system
            .clone_state_with_budget(&node.state, search.system.identity_limits(), ctx)
            .map_err(|error| {
                search.ops.stop_cause(
                    O::Stop::from(PolicyStateError::NativeKey(error)),
                    search.ctx,
                )
            })?;
        let scenarios = copy::scenarios(&node.scenarios, search.system, ctx)
            .map_err(|error| search.ops.stop_cause(O::Stop::from(error), search.ctx))?;
        let value = match &potential {
            Some(pi) => copy::optional_rational(pi[index].as_ref(), ctx),
            None => copy::optional_rational(node.goal.as_ref(), ctx),
        }
        .map_err(|error| search.ops.stop_cause(O::Stop::from(error), search.ctx))?;
        let mut successors = Vec::new();
        crate::route::growth(
            &mut successors,
            node.successors.len(),
            &crate::route::RouteParts::of(ctx),
        )
        .map_err(|stop| kernel_cause(ctx, stop))?;
        for (step, target, _) in &node.successors {
            successors.push((
                search
                    .ops
                    .copy_step(ctx, step)
                    .map_err(|stop| search.ops.stop_cause(stop, search.ctx))?,
                position[*target],
            ));
        }
        let parent = match node.parent.as_ref() {
            Some((parent, step)) => Some((
                position[*parent],
                search
                    .ops
                    .copy_step(ctx, step)
                    .map_err(|stop| search.ops.stop_cause(stop, search.ctx))?,
            )),
            None => None,
        };
        entries.push(Entry {
            key,
            state,
            scenarios,
            monitors,
            timed_cells: std::mem::take(&mut node.timed_cells),
            weighted_clock_cell: node.weighted_evidence.take(),
            parent,
            value,
            successors,
        });
    }
    Ok(Certificate {
        kind,
        objective: search.kind,
        merges: search.ops.merges_prefixes(search.rules),
        entries,
    })
}

/// A kernel stop as a stop cause; a refusal that is no stop is the native
/// failure the search ends with.
fn kernel_cause<E: std::fmt::Debug, T>(
    ctx: &EvalContext<'_>,
    stop: filament_exact::Stop,
) -> PlanStopCause<E, T> {
    kernel_stop_cause(ctx, stop)
        .unwrap_or_else(|error| PlanStopCause::NativeFailure(Box::new(error)))
}

/// `pi(n)`: the least remaining cost to a goal node, `None` when none is
/// reachable within the length bound.
fn potentials<R, O: PlanOperations<R>>(
    search: &mut Search<'_, '_, '_, R, O, impl PlanCertificateChecker<O::Stop, O::Retained>>,
) -> PotentialResult<O::Stop, O::Retained> {
    let mut pi: Vec<Option<Rational>> = Vec::new();
    crate::route::growth(
        &mut pi,
        search.nodes.len(),
        &crate::route::RouteParts::of(search.ctx),
    )
    .map_err(|stop| kernel_cause(search.ctx, stop))?;
    pi.extend(std::iter::repeat_with(|| None).take(search.nodes.len()));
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
            let mut best = match &node.goal {
                Some(_) => Some(zero(search.ctx).map_err(|stop| kernel_cause(search.ctx, stop))?),
                None => None,
            };
            for (_, target, cost) in &node.successors {
                if let Some(rest) = &pi[*target] {
                    if let Some(through) = search
                        .ops
                        .add_objective_values(search.rules, search.ctx, cost, rest)
                        .map_err(|stop| search.ops.stop_cause(stop, search.ctx))?
                    {
                        let better = match &best {
                            None => true,
                            Some(kept) => {
                                crate::route::compare(
                                    &through,
                                    kept,
                                    &crate::route::RouteParts::of(search.ctx),
                                )
                                .map_err(|stop| kernel_cause(search.ctx, stop))?
                                    == std::cmp::Ordering::Less
                            }
                        };
                        if better {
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
