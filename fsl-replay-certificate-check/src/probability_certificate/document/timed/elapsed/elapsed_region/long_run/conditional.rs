// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original General activation conditioning and proper per-root reset replay.

use super::super::*;
use crate::probability_certificate::document::reset_product_key_with_budget;
use crate::probability_certificate::positive;
use crate::{
    ExactProbabilityValue, GeneralLongRunDocument, ProbabilityCertificatePart,
    ProbabilityConditional,
};
use ix_trace_rs::implements;

fn active(node: &SourceNode) -> bool {
    node.activation
        .as_ref()
        .is_some_and(|(_, phase)| *phase == ActivationPhase::Active)
}

/// Keep complete original controls and key bytes; this is a graph view, never
/// a newly authored claim with a fresh origin or clock valuation.
/// Fixed node/corner estimates and surrounding tree storage remain
/// unqualified; concrete field and vector copies use their original owners.
#[implements("FR-196-AC-15", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn phase_graph(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    is_active: bool,
    budget: &mut Budget<'_, '_>,
) -> Result<SourceGraph, Error> {
    let mut nodes = BTreeMap::new();
    let mut edges = 0_usize;
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        if active(node) != is_active {
            continue;
        }
        budget.retain(
            std::mem::size_of::<SourceNode>()
                .saturating_add(node.frame.corner.len().saturating_mul(128)),
        )?;
        let mut copied = node.fork_controls(timed, budget)?;
        // A waiting component can only use original actions whose complete
        // positive support stays waiting. Enabledness is still reconstructed
        // from the original physical frame by the fairness owner.
        for action in &node.actions {
            budget.work(action.successors.len().saturating_add(1))?;
            if !action.successors.iter().all(|(target, probability)| {
                !positive(probability)
                    || graph
                        .nodes
                        .get(target)
                        .is_some_and(|node| active(node) == is_active)
            }) {
                continue;
            }
            match &action.choice {
                ProductAction::Identity(_)
                | ProductAction::PostState(_)
                | ProductAction::TerminalStutter
                | ProductAction::UnitDelay
                | ProductAction::EnterIdleDelay
                | ProductAction::EnterIdleTail
                | ProductAction::IdleDelay
                | ProductAction::IdleObserve => (),
                ProductAction::Reset
                | ProductAction::WorkloadResolve { .. }
                | ProductAction::FreeDelays(_) => return Err(unavailable()),
            }
            budget.reserve_vector(&mut copied.actions, 1)?;
            edges = edges.saturating_add(action.successors.len());
            copied.actions.push(action.fork(budget)?);
        }
        nodes.insert(budget.key_copy(key)?, copied);
    }
    let mut law_cells = BTreeMap::new();
    for (key, cell) in &graph.law_cells {
        budget.work(1)?;
        if is_active && nodes.contains_key(key) {
            budget.retain(128)?;
            law_cells.insert(budget.key_copy(key)?, cell.fork(budget)?);
        }
    }
    let mut ready_plans = BTreeMap::new();
    for (key, plans) in &graph.ready_plans {
        budget.work(1)?;
        if is_active && nodes.contains_key(key) {
            let copied_key = budget.key_copy(key)?;
            let mut copied_plans = budget.vector(plans.len())?;
            for plan in plans {
                copied_plans.push(budget.key_copy(plan)?);
            }
            ready_plans.insert(copied_key, copied_plans);
        }
    }
    let mut zero_time_locks = BTreeSet::new();
    for key in &graph.zero_time_locks {
        budget.work(1)?;
        if nodes.contains_key(key) {
            budget.retain(128)?;
            zero_time_locks.insert(budget.key_copy(key)?);
        }
    }
    let mut source_locks = BTreeSet::new();
    for key in &graph.source_locks {
        budget.work(1)?;
        if nodes.contains_key(key) {
            budget.retain(128)?;
            source_locks.insert(budget.key_copy(key)?);
        }
    }
    Ok(SourceGraph {
        nodes,
        roots: Vec::new(),
        edges,
        pending_nodes: VecDeque::new(),
        law_cells,
        ready_plans,
        zero_time_locks,
        source_locks,
        residual_choice: graph.residual_choice,
        #[cfg(test)]
        key_attempts: 0,
        #[cfg(test)]
        last_key_bytes: 0,
        #[cfg(test)]
        max_key_bytes: 0,
    })
}

#[implements("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn predecessors(
    graph: &SourceGraph,
    targets: BTreeSet<ProbabilityProductKey>,
    budget: &mut Budget<'_, '_>,
) -> Result<BTreeSet<ProbabilityProductKey>, Error> {
    continuation::predecessors_where(graph, targets, |_, _| true, budget)
}

fn root_key(
    key: &ProbabilityProductKey,
    root: u32,
    roots: usize,
    budget: &mut Budget<'_, '_>,
) -> Result<ProbabilityProductKey, Error> {
    let identity = filament_semantic_value::identity_limits::IdentityLimits {
        input_bytes: budget.limits.bytes,
    };
    let mut admission = ProbabilityKeyAdmission::new(
        budget.meter,
        budget.storage,
        budget.limits.storage_bytes,
        budget.cancel,
    );
    reset_product_key_with_budget(key, root, roots, identity, &admission.meter().ctx())
        .map_err(|error| admission.refusal(error))
}

fn same_objective(
    left: &GeneralLongRunDocument,
    right: &GeneralLongRunDocument,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    if left.certificate.identity != right.certificate.identity {
        return Err(Error::IdentityMismatch);
    }
    if left.certificate.optimization != right.certificate.optimization {
        return Err(Error::OptimizationMismatch);
    }
    if left.unit != right.unit
        || left.scale != right.scale
        || left.reading != right.reading
        || right.conditional.is_some()
        || !fairness::same(
            &left.certificate.fairness,
            &right.certificate.fairness,
            budget.limits,
            budget.cancel,
            budget.meter,
            budget.storage,
        )?
    {
        return Err(Error::ObjectiveMismatch);
    }
    Ok(())
}

fn part(
    mut rejection: ProbabilityCertificateRejection,
    part: ProbabilityCertificatePart,
) -> ProbabilityCertificateRejection {
    if let ProbabilityCertificateLocus::ProductState(key) = rejection.at {
        rejection.at = ProbabilityCertificateLocus::ProductPart { key, part };
    }
    rejection
}

fn failed(
    key: &ProbabilityProductKey,
    rule: ProbabilityCertificateRule,
) -> Option<ProbabilityCertificateRejection> {
    Some(ProbabilityCertificateRejection {
        rule,
        at: ProbabilityCertificateLocus::ProductState(key.clone()),
    })
}

#[implements("FSpec-FR-412-AC-37", "FSpec-FR-412-AC-38", "FSpec-FR-412-AC-39")]
fn coverage<'a, 'b>(
    mut expected: impl Iterator<Item = &'a ProbabilityProductKey>,
    mut actual: impl Iterator<Item = &'b ProbabilityProductKey>,
    member: &'static str,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    loop {
        budget.work(1)?;
        match (expected.next(), actual.next()) {
            (Some(left), Some(right)) if left == right => {}
            (None, None) => return Ok(()),
            _ => return Err(Error::MalformedMember(member)),
        }
    }
}

struct Waiting<'a> {
    source: &'a ProbabilityProductKey,
    initial: &'a ProbabilityProductKey,
    root: u32,
    forced: bool,
    reset: bool,
}

/// Rebuild all original reachable waiting states separately for each original
/// root. A root with no fair activation continuation has no proper reset
/// scheduler and contributes no numeric value.
#[implements(
    "FR-196-AC-18",
    "FSpec-FR-412-AC-35",
    "FSpec-FR-412-AC-36",
    "FSpec-FR-412-AC-37",
    "FSpec-FR-412-AC-38",
    "FSpec-FR-412-AC-39"
)]
fn waiting_rows<'a>(
    graph: &'a SourceGraph,
    can_activate: &BTreeSet<ProbabilityProductKey>,
    resettable: &BTreeSet<ProbabilityProductKey>,
    roots: usize,
    budget: &mut Budget<'_, '_>,
) -> Result<BTreeMap<ProbabilityProductKey, Waiting<'a>>, Error> {
    let mut rows = BTreeMap::new();
    for (root, initial, _) in &graph.roots {
        budget.work(1)?;
        if !can_activate.contains(initial)
            || active(graph.nodes.get(initial).ok_or_else(unavailable)?)
        {
            continue;
        }
        let mut pending = VecDeque::from([initial]);
        let mut seen = BTreeSet::new();
        while let Some(source) = pending.pop_front() {
            budget.work(1)?;
            if !seen.insert(source) {
                continue;
            }
            let node = graph.nodes.get(source).ok_or_else(unavailable)?;
            if active(node) {
                continue;
            }
            budget.retain(source.as_bytes().len().saturating_add(256))?;
            let state = root_key(source, *root, roots, budget)?;
            if rows.len() >= budget.limits.states && !rows.contains_key(&state) {
                return Err(crate::probability_certificate::document::exceeded(
                    crate::ProbabilityDocumentLimit::States,
                    u64::try_from(budget.limits.states).unwrap_or(u64::MAX),
                    u64::try_from(rows.len())
                        .unwrap_or(u64::MAX)
                        .saturating_add(1),
                ));
            }
            rows.insert(
                state,
                Waiting {
                    source,
                    initial,
                    root: *root,
                    forced: !can_activate.contains(source),
                    reset: resettable.contains(source),
                },
            );
            // Coverage follows the original reachable graph even where the
            // reset construction replaces a nonactivating state's edges.
            for action in &node.actions {
                for (target, probability) in &action.successors {
                    budget.work(1)?;
                    if positive(probability) {
                        budget.retain(16)?;
                        pending.push_back(target);
                    }
                }
            }
        }
    }
    Ok(rows)
}

fn arithmetic(
    operation: filament_exact::RationalArithmetic<'_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Rational, Error> {
    let value = crate::probability_certificate::document::arithmetic(
        operation,
        budget.meter,
        budget.cancel,
    )?;
    crate::probability_certificate::document::check_scalar(&value, budget.limits)?;
    Ok(value)
}

struct ResetProof<'a> {
    graph: &'a SourceGraph,
    rows: &'a BTreeMap<ProbabilityProductKey, Waiting<'a>>,
    roots: usize,
    values: BTreeMap<&'a ProbabilityProductKey, &'a Rational>,
    ranks: BTreeMap<&'a ProbabilityProductKey, u64>,
    post: BTreeMap<&'a ProbabilityProductKey, &'a Rational>,
}

impl ResetProof<'_> {
    fn action(
        &self,
        row: &Waiting<'_>,
        action: Option<&ProductAction>,
        budget: &mut Budget<'_, '_>,
    ) -> Result<(Rational, Vec<ProbabilityProductKey>), Error> {
        let count = match action {
            None => 1,
            Some(choice) => self
                .graph
                .nodes
                .get(row.source)
                .ok_or_else(unavailable)?
                .selected_action(choice)?
                .successors
                .len(),
        };
        budget.retain(count.saturating_mul(256))?;
        let successors = match action {
            None if row.forced || row.reset => vec![(row.initial, budget.meter.integer(1)?)],
            None => return Err(Error::MalformedMember("policy")),
            Some(_) if row.forced => return Err(Error::MalformedMember("policy")),
            Some(choice) => self
                .graph
                .nodes
                .get(row.source)
                .ok_or_else(unavailable)?
                .selected_action(choice)?
                .successors
                .iter()
                .map(|(key, value)| Ok((key, budget.meter.copy(value)?)))
                .collect::<Result<_, Error>>()?,
        };
        let mut total = budget.meter.integer(0)?;
        let mut waiting = Vec::new();
        for (target, probability) in successors {
            budget.work(1)?;
            if !positive(&probability) {
                continue;
            }
            let value = if active(self.graph.nodes.get(target).ok_or_else(unavailable)?) {
                *self
                    .post
                    .get(target)
                    .ok_or(Error::MalformedMember("values"))?
            } else {
                let rooted = root_key(target, row.root, self.roots, budget)?;
                let value = *self
                    .values
                    .get(&rooted)
                    .ok_or(Error::MalformedMember("values"))?;
                waiting.push(rooted);
                value
            };
            let weighted = arithmetic(
                filament_exact::RationalArithmetic::Multiply(&probability, value),
                budget,
            )?;
            total = arithmetic(
                filament_exact::RationalArithmetic::Add(&total, &weighted),
                budget,
            )?;
        }
        Ok((total, waiting))
    }

    #[implements(
        "FR-196-AC-16",
        "FSpec-FR-412-AC-36",
        "FSpec-FR-412-AC-37",
        "FSpec-FR-412-AC-38",
        "FSpec-FR-412-AC-39"
    )]
    fn verify_policy(
        &self,
        policy: &[crate::LongRunPolicyRow],
        minimum: bool,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Option<ProbabilityCertificateRejection>, Error> {
        for (state, row) in self.rows {
            budget.work(1)?;
            let own = *self
                .values
                .get(state)
                .ok_or(Error::MalformedMember("values"))?;
            let choices = if row.forced {
                vec![None]
            } else {
                self.graph
                    .nodes
                    .get(row.source)
                    .ok_or_else(unavailable)?
                    .actions
                    .iter()
                    .map(|action| Some(&action.choice))
                    .chain(row.reset.then_some(None))
                    .collect::<Vec<_>>()
            };
            if choices.is_empty() {
                return Err(unavailable());
            }
            for choice in choices {
                let (expected, _) = self.action(row, choice, budget)?;
                if if minimum {
                    budget.meter.gt(own, &expected)?
                } else {
                    budget.meter.lt(own, &expected)?
                } {
                    return Ok(failed(state, ProbabilityCertificateRule::InequalityFails));
                }
            }
        }
        for selected in policy {
            let row = self
                .rows
                .get(&selected.state)
                .ok_or(Error::MalformedMember("policy"))?;
            let count = match &selected.choice {
                LongRunPolicyChoice::Deterministic(_) => 1,
                LongRunPolicyChoice::Randomized(distribution) => distribution.len(),
            };
            budget.retain(count.saturating_mul(256))?;
            let choices: Vec<(Option<&ProductAction>, Rational)> = match &selected.choice {
                LongRunPolicyChoice::Deterministic(action) => vec![(
                    (!matches!(action, ProductAction::Reset)).then_some(action),
                    budget.meter.integer(1)?,
                )],
                LongRunPolicyChoice::Randomized(distribution) => distribution
                    .iter()
                    .map(|(action, weight)| {
                        Ok((
                            (!matches!(action, ProductAction::Reset)).then_some(action),
                            budget.meter.copy(weight)?,
                        ))
                    })
                    .collect::<Result<_, Error>>()?,
            };
            let mut expected = budget.meter.integer(0)?;
            let mut progress = false;
            let rank = *self
                .ranks
                .get(&selected.state)
                .ok_or(Error::MalformedMember("ranking"))?;
            for (choice, probability) in choices {
                budget.work(1)?;
                let (own, waiting) = self.action(row, choice, budget)?;
                let product = arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&probability, &own),
                    budget,
                )?;
                expected = arithmetic(
                    filament_exact::RationalArithmetic::Add(&expected, &product),
                    budget,
                )?;
                // A terminal copy has implicit rank zero. Every positive
                // successor remains in the reconstructed complete support.
                let action = match choice {
                    None => None,
                    Some(choice) => Some(
                        self.graph
                            .nodes
                            .get(row.source)
                            .ok_or_else(unavailable)?
                            .selected_action(choice)?,
                    ),
                };
                let terminal = action.is_some_and(|action| {
                    action.successors.iter().any(|(key, probability)| {
                        positive(probability) && self.graph.nodes.get(key).is_some_and(active)
                    })
                });
                progress |= positive(&probability)
                    && (terminal
                        || waiting
                            .iter()
                            .any(|key| self.ranks.get(key).is_some_and(|next| *next < rank)));
            }
            if self.values.get(&selected.state).copied() != Some(&expected) {
                return Ok(failed(
                    &selected.state,
                    ProbabilityCertificateRule::InequalityFails,
                ));
            }
            if rank == 0 || !progress {
                return Ok(failed(
                    &selected.state,
                    ProbabilityCertificateRule::RankBroken,
                ));
            }
        }
        Ok(None)
    }
}

/// Qualify actual Waiting controls in an independently derived candidate set.
#[implements("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-421-AC-19")]
fn waiting_position_in(
    graph: &SourceGraph,
    locks: &BTreeSet<ProbabilityProductKey>,
    key: &ProbabilityProductKey,
    budget: &mut Budget<'_, '_>,
) -> Result<bool, Error> {
    budget.work(1)?;
    let node = graph.nodes.get(key).ok_or_else(unavailable)?;
    Ok(locks.contains(key)
        && matches!(
            node.activation.as_ref(),
            Some((_, ActivationPhase::Waiting))
        )
        && node.pending.is_none()
        && matches!(
            node.control,
            GeneralLongRunControl::Ready { .. } | GeneralLongRunControl::Tied { .. }
        ))
}

/// Visit original roots and positive observed posts only. A Tied control can
/// also arise from neutral bookkeeping, so its tag alone proves no position.
#[implements("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-421-AC-19")]
fn visit_waiting_positions(
    graph: &SourceGraph,
    locks: &BTreeSet<ProbabilityProductKey>,
    mut visit: impl FnMut(&ProbabilityProductKey, &mut Budget<'_, '_>) -> Result<bool, Error>,
    budget: &mut Budget<'_, '_>,
) -> Result<bool, Error> {
    if locks.is_empty() {
        return Ok(false);
    }
    for (_, key, _) in &graph.roots {
        budget.work(1)?;
        if matches!(
            graph.nodes.get(key).ok_or_else(unavailable)?.control,
            GeneralLongRunControl::Ready { .. }
        ) && waiting_position_in(graph, locks, key, budget)?
            && visit(key, budget)?
        {
            return Ok(true);
        }
    }
    for node in graph.nodes.values() {
        budget.work(1)?;
        for action in &node.actions {
            budget.work(1)?;
            if !action.observed {
                continue;
            }
            for (target, probability) in &action.successors {
                budget.work(1)?;
                if positive(probability)
                    && waiting_position_in(graph, locks, target, budget)?
                    && visit(target, budget)?
                {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

#[implements("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-421-AC-19")]
fn add_actual_waiting_ends(
    graph: &SourceGraph,
    locks: &BTreeSet<ProbabilityProductKey>,
    resettable: &mut BTreeSet<ProbabilityProductKey>,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    visit_waiting_positions(
        graph,
        locks,
        |key, budget| {
            if !resettable.contains(key) {
                budget.retain(128)?;
                resettable.insert(budget.key_copy(key)?);
            }
            Ok(false)
        },
        budget,
    )?;
    Ok(())
}

/// The original workload becomes residual when a legal Waiting end competes
/// with positive-support first activation. It has no workload probability.
#[implements("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-421-AC-19")]
pub(in super::super) fn has_competing_waiting_end(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    original: &CheckedProbabilisticClaim,
    _scale: u64,
    budget: &mut Budget<'_, '_>,
) -> Result<bool, Error> {
    if !original.activation().is_each() {
        return Ok(false);
    }
    // Source facts concern the original physical continuation relation.
    // A Given-forced zero-time suffix is only a numerical payoff fact.
    if !visit_waiting_positions(graph, &graph.source_locks, |_, _| Ok(true), budget)?
        && !visit_waiting_positions(graph, &graph.zero_time_locks, |_, _| Ok(true), budget)?
    {
        return Ok(false);
    }
    let mut targets = BTreeSet::new();
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        if active(node) {
            budget.retain(std::mem::size_of::<&ProbabilityProductKey>())?;
            targets.insert(key);
        }
    }
    let can_activate =
        continuation::predecessors_borrowed_where(graph, targets, |_, _| true, budget)?;
    visit_waiting_positions(
        graph,
        &graph.zero_time_locks,
        |key, budget| {
            if can_activate.contains(key) && !graph.source_locks.contains(key) {
                let node = graph.nodes.get(key).ok_or_else(unavailable)?;
                // No invariants and no urgency prove an unbounded physical
                // delay, independently of a Given-forced immediate operation.
                if !budget.quiescent(timed, &node.frame.state)? {
                    return Err(unavailable());
                }
            }
            Ok(false)
        },
        budget,
    )?;
    let competing = visit_waiting_positions(
        graph,
        &graph.source_locks,
        |key, _| Ok(can_activate.contains(key)),
        budget,
    )?;
    Ok(matches!(original.scheduler(), ProbScheduler::Workload(_)) && competing)
}

/// Divergent never-activation components retain their existing eligibility.
/// Both scheduler families may also end at an actual Waiting physical lock.
#[implements(
    "FR-196-AC-16",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-421-AC-19"
)]
fn resettable_waiting(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    original: &CheckedProbabilisticClaim,
    scale: u64,
    budget: &mut Budget<'_, '_>,
) -> Result<BTreeSet<ProbabilityProductKey>, Error> {
    let waiting = phase_graph(graph, timed, false, budget)?;
    let mut resettable = BTreeSet::new();
    // Accounting-only recurrence supplies no physical never-activation proof.
    for component in waiting.accepting_components(timed, original, scale, budget)? {
        resettable.extend(component.keys);
    }
    add_actual_waiting_ends(graph, &graph.source_locks, &mut resettable, budget)?;
    Ok(resettable)
}

/// Check the abstract active-history envelope and the proper reset optimum;
/// no separately optimized numerator/denominator ratio is accepted here.
#[implements(
    "FR-196-AC-16",
    "FR-196-AC-18",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-15",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-421-AC-19"
)]
pub(super) fn check(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    original: &CheckedProbabilisticClaim,
    offered: &GeneralLongRunDocument,
    budget: &mut Budget<'_, '_>,
) -> Result<Option<ProbabilityCertificateRejection>, Error> {
    budget.work(graph.nodes.len())?;
    if !graph
        .nodes
        .iter()
        .filter(|(_, node)| node.control.held())
        .map(|(key, _)| key)
        .eq(offered.certificate.predicate_states.iter())
    {
        return Err(Error::MalformedMember("predicate_states"));
    }
    if offered.certificate.optimization == crate::LongRunOptimization::Workload {
        return ratio(graph, timed, original, offered, budget);
    }
    let active_graph = phase_graph(graph, timed, true, budget)?;
    super::continuation_domain(&active_graph, timed, offered.scale, budget)?;
    let components = active_graph.accepting_components(timed, original, offered.scale, budget)?;
    let mut fair_targets = active_graph.physical_lock_keys(timed, offered.scale, budget)?;
    for component in components {
        fair_targets.extend(component.keys);
    }
    let can_activate = predecessors(graph, fair_targets, budget)?;
    let activating = graph
        .roots
        .iter()
        .find(|(_, key, _)| can_activate.contains(key));
    let Some(conditional) = &offered.conditional else {
        return Err(Error::MalformedMember("conditional"));
    };
    if matches!(conditional, ProbabilityConditional::Vacuous) {
        return Ok(activating
            .and_then(|(_, key, _)| failed(key, ProbabilityCertificateRule::InequalityFails)));
    }
    let ProbabilityConditional::Optimum { post, reset } = conditional else {
        return Err(Error::MalformedMember("conditional"));
    };
    if activating.is_none() {
        return Err(Error::MalformedMember("conditional"));
    }
    let ProbForm::LongRunFraction { bound, .. } = &original.form() else {
        return Err(Error::ObjectiveMismatch);
    };
    let minimum = matches!(
        bound,
        filament_checked::model::probabilistic::Bound::AtLeast(_)
    );
    let post = crate::probability_certificate::document::general_long_run::read_with_metadata(
        post,
        budget.limits,
        budget.cancel,
        budget.meter,
        budget.storage,
        |identity, unit, scale, optimization, reading| {
            if identity != &offered.certificate.identity {
                return Err(Error::IdentityMismatch);
            }
            if unit != &offered.unit
                || scale != offered.scale
                || optimization != offered.certificate.optimization
                || reading != offered.reading
            {
                return Err(Error::ObjectiveMismatch);
            }
            Ok(())
        },
    )?;
    same_objective(offered, &post, budget)?;
    if let Some(rejection) =
        super::check_graph_rows(&active_graph, timed, original, &post, minimum, budget)?
    {
        return Ok(Some(part(rejection, ProbabilityCertificatePart::Post)));
    }
    let root_count = graph
        .roots
        .iter()
        .map(|(root, _, _)| usize::try_from(*root).unwrap_or(usize::MAX))
        .max()
        .and_then(|root| root.checked_add(1))
        .ok_or(Error::KeySizeOverflow)?;
    let reset = crate::probability_certificate::document::general_long_run::read_reset_with_budget(
        reset,
        root_count,
        budget.limits,
        budget.cancel,
        budget.meter,
        budget.storage,
    )?;
    same_objective(offered, &reset, budget)?;
    if !reset.certificate.predicate_states.is_empty() {
        return Err(Error::MalformedMember("predicate_states"));
    }
    let resettable = resettable_waiting(graph, timed, original, offered.scale, budget)?;
    let rows = waiting_rows(graph, &can_activate, &resettable, root_count, budget)?;
    coverage(
        rows.keys(),
        reset.certificate.values.iter().map(|row| &row.state),
        "values",
        budget,
    )?;
    coverage(
        rows.keys(),
        reset.policy.iter().map(|row| &row.state),
        "policy",
        budget,
    )?;
    coverage(
        rows.keys(),
        reset.ranking.iter().map(|(key, _)| key),
        "ranking",
        budget,
    )?;
    budget.retain(
        reset
            .certificate
            .values
            .len()
            .saturating_add(reset.ranking.len())
            .saturating_add(post.certificate.values.len())
            .saturating_mul(128),
    )?;
    let proof = ResetProof {
        graph,
        rows: &rows,
        roots: root_count,
        values: reset
            .certificate
            .values
            .iter()
            .map(|row| (&row.state, &row.value))
            .collect(),
        ranks: reset
            .ranking
            .iter()
            .map(|(key, rank)| (key, *rank))
            .collect(),
        post: post
            .certificate
            .values
            .iter()
            .map(|row| (&row.state, &row.value))
            .collect(),
    };
    if let Some(rejection) = proof.verify_policy(&reset.policy, minimum, budget)? {
        return Ok(Some(part(rejection, ProbabilityCertificatePart::Reset)));
    }
    let mut expected = BTreeMap::new();
    for (root, key, _) in &graph.roots {
        budget.work(1)?;
        if !can_activate.contains(key) {
            continue;
        }
        let value = if active(graph.nodes.get(key).ok_or_else(unavailable)?) {
            *proof
                .post
                .get(key)
                .ok_or(Error::MalformedMember("values"))?
        } else {
            let rooted = root_key(key, *root, root_count, budget)?;
            *proof
                .values
                .get(&rooted)
                .ok_or(Error::MalformedMember("values"))?
        };
        budget.retain(128)?;
        expected.insert(key, value);
    }
    if !expected
        .keys()
        .copied()
        .eq(offered.certificate.values.iter().map(|row| &row.state))
    {
        return Err(Error::MalformedMember("values"));
    }
    for ExactProbabilityValue { state, value } in &offered.certificate.values {
        budget.work(1)?;
        if expected.get(state).copied() != Some(value) {
            return Ok(failed(state, ProbabilityCertificateRule::InequalityFails));
        }
    }
    Ok(None)
}

#[implements("FR-196-AC-15", "FR-204-AC-46", "FR-921-AC-33", "FSpec-FR-725-AC-15")]
fn activation_rows(
    graph: &SourceGraph,
    targets: &BTreeSet<ProbabilityProductKey>,
    can_activate: &BTreeSet<ProbabilityProductKey>,
    values: &BTreeMap<&ProbabilityProductKey, &Rational>,
    ranks: &BTreeMap<&ProbabilityProductKey, u64>,
    budget: &mut Budget<'_, '_>,
) -> Result<Option<ProbabilityCertificateRejection>, Error> {
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        let value = *values.get(key).ok_or(Error::MalformedMember("values"))?;
        let rank = *ranks.get(key).ok_or(Error::MalformedMember("ranking"))?;
        let mut valid = if targets.contains(key) {
            value == &budget.meter.integer(1)? && rank == 0
        } else if !can_activate.contains(key) {
            value == &budget.meter.integer(0)? && rank == 0
        } else {
            positive(value) && rank > 0
        };
        let mut progress = false;
        if !targets.contains(key) && can_activate.contains(key) {
            for action in &node.actions {
                let mut expected = budget.meter.integer(0)?;
                let mut advances = false;
                for (target, probability) in &action.successors {
                    budget.work(1)?;
                    let next = *values.get(target).ok_or(Error::MalformedMember("values"))?;
                    let weighted = arithmetic(
                        filament_exact::RationalArithmetic::Multiply(probability, next),
                        budget,
                    )?;
                    expected = arithmetic(
                        filament_exact::RationalArithmetic::Add(&expected, &weighted),
                        budget,
                    )?;
                    advances |= positive(probability)
                        && positive(next)
                        && ranks.get(target).is_some_and(|next| *next < rank);
                }
                valid &= &expected == value;
                progress |= advances;
            }
            if valid && !progress {
                return Ok(failed(key, ProbabilityCertificateRule::RankBroken)
                    .map(|r| part(r, ProbabilityCertificatePart::Denominator)));
            }
        }
        if !valid {
            return Ok(failed(key, ProbabilityCertificateRule::InequalityFails)
                .map(|r| part(r, ProbabilityCertificatePart::Denominator)));
        }
    }
    Ok(None)
}

/// A workload without original residual freedom uses one original chain.
/// The numerator is the full original inactive-false abstract envelope; locks
/// never erase original activation successors from the denominator graph.
#[implements(
    "FR-196-AC-15",
    "FR-204-AC-46",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-15",
    "FSpec-FR-725-AC-20",
    "FSpec-FR-421-AC-19"
)]
fn ratio(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    original: &CheckedProbabilisticClaim,
    offered: &GeneralLongRunDocument,
    budget: &mut Budget<'_, '_>,
) -> Result<Option<ProbabilityCertificateRejection>, Error> {
    if graph.residual_choice {
        return Err(Error::OptimizationMismatch);
    }
    super::continuation_domain(graph, timed, offered.scale, budget)?;
    let mut targets = BTreeSet::new();
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        if active(node) {
            budget.retain(key.as_bytes().len().saturating_add(128))?;
            targets.insert(key.clone());
        }
    }
    budget.retain(
        targets
            .iter()
            .map(|key| key.as_bytes().len().saturating_add(128))
            .sum(),
    )?;
    let can_activate = predecessors(graph, targets.clone(), budget)?;
    let activating = graph
        .roots
        .iter()
        .find(|(_, key, _)| can_activate.contains(key));
    let Some(conditional) = &offered.conditional else {
        return Err(Error::MalformedMember("conditional"));
    };
    if matches!(conditional, ProbabilityConditional::Vacuous) {
        return Ok(activating
            .and_then(|(_, key, _)| failed(key, ProbabilityCertificateRule::InequalityFails)));
    }
    let ProbabilityConditional::Ratio {
        numerator,
        denominator,
    } = conditional
    else {
        return Err(Error::MalformedMember("conditional"));
    };
    if activating.is_none() {
        return Err(Error::MalformedMember("conditional"));
    }
    let numerator = crate::probability_certificate::document::general_long_run::read_with_metadata(
        numerator,
        budget.limits,
        budget.cancel,
        budget.meter,
        budget.storage,
        |identity, unit, scale, optimization, reading| {
            if identity != &offered.certificate.identity {
                return Err(Error::IdentityMismatch);
            }
            if unit != &offered.unit || scale != offered.scale || reading != offered.reading {
                return Err(Error::ObjectiveMismatch);
            }
            if optimization != crate::LongRunOptimization::Workload {
                return Err(Error::OptimizationMismatch);
            }
            Ok(())
        },
    )?;
    same_objective(offered, &numerator, budget)?;
    let minimum = offered.reading == crate::ProbabilityLimitReading::Liminf;
    if let Some(rejection) =
        super::check_graph_rows(graph, timed, original, &numerator, minimum, budget)?
    {
        return Ok(Some(part(rejection, ProbabilityCertificatePart::Numerator)));
    }
    let denominator =
        crate::probability_certificate::document::read_general_activation_with_budget(
            denominator,
            budget.limits,
            budget.cancel,
            budget.meter,
            budget.storage,
        )?;
    if denominator.identity != offered.certificate.identity {
        return Err(Error::IdentityMismatch);
    }
    let Some(objective) = &denominator.timed else {
        return Err(Error::ObjectiveMismatch);
    };
    if objective.unit != offered.unit || objective.scale != offered.scale {
        return Err(Error::ObjectiveMismatch);
    }
    coverage(
        targets.iter(),
        denominator.targets.iter(),
        "targets",
        budget,
    )?;
    coverage(
        graph.nodes.keys(),
        denominator.values.iter().map(|row| &row.state),
        "values",
        budget,
    )?;
    coverage(
        graph.nodes.keys(),
        denominator.ranking.iter().map(|(key, _)| key),
        "ranking",
        budget,
    )?;
    budget.retain(denominator.values.len().saturating_mul(256))?;
    let values = denominator
        .values
        .iter()
        .map(|row| (&row.state, &row.value))
        .collect::<BTreeMap<_, _>>();
    let ranks = denominator
        .ranking
        .iter()
        .map(|(key, rank)| (key, *rank))
        .collect::<BTreeMap<_, _>>();
    if let Some(rejection) =
        activation_rows(graph, &targets, &can_activate, &values, &ranks, budget)?
    {
        return Ok(Some(rejection));
    }
    budget.retain(numerator.certificate.values.len().saturating_mul(128))?;
    let numerators = numerator
        .certificate
        .values
        .iter()
        .map(|row| (&row.state, &row.value))
        .collect::<BTreeMap<_, _>>();
    let mut expected = BTreeMap::new();
    for (_, key, _) in &graph.roots {
        budget.work(1)?;
        let denominator = *values.get(key).ok_or(Error::MalformedMember("values"))?;
        if denominator.is_zero() {
            if can_activate.contains(key) {
                return Ok(failed(key, ProbabilityCertificateRule::InequalityFails)
                    .map(|r| part(r, ProbabilityCertificatePart::Denominator)));
            }
            continue;
        }
        let numerator = *numerators
            .get(key)
            .ok_or(Error::MalformedMember("values"))?;
        let quotient = arithmetic(
            filament_exact::RationalArithmetic::Divide(numerator, denominator),
            budget,
        )?;
        budget.retain(128)?;
        expected.insert(key, quotient);
    }
    coverage(
        expected.keys().copied(),
        offered.certificate.values.iter().map(|row| &row.state),
        "values",
        budget,
    )?;
    for row in &offered.certificate.values {
        if expected.get(&row.state) != Some(&row.value) {
            return Ok(failed(
                &row.state,
                ProbabilityCertificateRule::InequalityFails,
            ));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::probability_certificate::document::timed::elapsed::elapsed_region::long_run::owner_bound;
    use crate::probability_certificate::{ProbabilityBounds, ProbabilityCheck};
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn fixture_eval(fixture: &FixtureContext) -> fsl_eval::context::EvalContext<'_> {
        fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "fixture.builder",
                pending: "fixture.pending",
            },
        )
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn native_product_key_copy_keeps_octets_spent_prefix_and_exact_byte_ceiling() {
        workload_stop(0, true, |graph, _, _, _, budget| {
            let key = &graph.roots[0].1;
            let bytes = u64::try_from(key.as_bytes().len()).unwrap();
            assert!(bytes > 0);
            let prefix = *budget.storage;
            assert!(
                prefix > 0,
                "the native source was acquired by this original caller"
            );
            let check = budget.meter;
            let fill = owner_bound::leave(check, bytes - 1);
            let record = owner_bound::stop(check, budget.key_copy(key));
            assert_eq!(
                owner_bound::needed(&record),
                Some(check.storage().bound() + 1),
                "the request is the canonical INPUT octets"
            );
            assert_eq!(*budget.storage, prefix);
            drop(fill);
            let fill = owner_bound::leave(check, bytes);
            let copied = budget.key_copy(key).unwrap();
            assert_eq!(copied.as_bytes(), key.as_bytes());
            assert_ne!(copied.as_bytes().as_ptr(), key.as_bytes().as_ptr());
            drop(fill);
            let fill = owner_bound::leave(check, 0);
            owner_bound::stop(check, budget.key_copy(key));
            assert_eq!(*budget.storage, prefix);
            drop(fill);
            assert_eq!(
                copied.as_bytes(),
                key.as_bytes(),
                "refusal preserves both independent owned keys"
            );
        });
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn native_product_key_copy_is_bounded_by_storage_not_spent_visits_and_keeps_the_first_deadline() {
        use filament_exact::CancelCause;
        workload_stop(0, true, |graph, _, _, _, budget| {
            let key = &graph.roots[0].1;
            assert!(!key.as_bytes().is_empty());
            while budget.meter.visit().is_ok() {}
            let spent = *budget.storage;
            // A byte copy is not a stage visit: with the visits spent, the
            // storage owner is what bounds it.
            let check = budget.meter;
            let fill = owner_bound::leave(check, 0);
            let record = owner_bound::stop(check, budget.key_copy(key));
            assert_eq!(
                owner_bound::needed(&record),
                Some(check.storage().bound() + u64::try_from(key.as_bytes().len()).unwrap())
            );
            assert_eq!(*budget.storage, spent);
            drop(fill);
            budget.cancel.cancel(CancelCause::Deadline);
            budget.cancel.cancel(CancelCause::Requested);
            assert!(matches!(
                budget.key_copy(key),
                Err(Error::Stopped(record))
                    if record.cause == fsl_foundation::stop_record::StopCause::Deadline
            ));
            assert_eq!(
                *budget.storage, spent,
                "the native first poll precedes work and byte retention"
            );
        });
    }

    #[trace("FR-196-AC-15", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn native_phase_views_keep_complete_source_keys_and_selected_original_controls() {
        workload_stop(0, true, |graph, timed, _, _, budget| {
            for is_active in [false, true] {
                let view = phase_graph(graph, timed, is_active, budget).unwrap();
                let expected = graph
                    .nodes
                    .iter()
                    .filter(|(_, node)| active(node) == is_active)
                    .map(|(key, _)| key.as_bytes())
                    .collect::<Vec<_>>();
                let actual = view
                    .nodes
                    .keys()
                    .map(ProbabilityProductKey::as_bytes)
                    .collect::<Vec<_>>();
                assert!(!expected.is_empty());
                assert_eq!(actual, expected);
                assert!(
                    view.roots.is_empty(),
                    "a phase view does not manufacture a new origin"
                );
                assert_eq!(view.residual_choice, graph.residual_choice);
                for (key, node) in &view.nodes {
                    let original = &graph.nodes[key];
                    assert_eq!(node.control, original.control);
                    assert_eq!(node.binding, original.binding);
                    assert_eq!(node.activation, original.activation);
                    assert_eq!(node.pending, original.pending);
                    assert_eq!(node.tail, original.tail);
                    assert_eq!(node.frame.state.anchor(), original.frame.state.anchor());
                    assert_eq!(
                        node.frame.state.reached_by(),
                        original.frame.state.reached_by()
                    );
                    for action in &node.actions {
                        assert!(original.actions.iter().any(|candidate| candidate.choice
                            == action.choice
                            && candidate.successors == action.successors
                            && candidate.elapsed == action.elapsed
                            && candidate.taken == action.taken
                            && candidate.observed == action.observed));
                        assert!(action.successors.iter().all(
                            |(target, probability)| !fixture_less(
                                &fixture_rational(0, 1),
                                probability
                            ) || view.nodes.contains_key(target)
                        ));
                    }
                }
                let expected_laws = graph
                    .law_cells
                    .keys()
                    .filter(|key| is_active && view.nodes.contains_key(*key))
                    .map(ProbabilityProductKey::as_bytes)
                    .collect::<Vec<_>>();
                assert_eq!(
                    view.law_cells
                        .keys()
                        .map(ProbabilityProductKey::as_bytes)
                        .collect::<Vec<_>>(),
                    expected_laws
                );
                let expected_plans = graph
                    .ready_plans
                    .keys()
                    .filter(|key| is_active && view.nodes.contains_key(*key))
                    .map(ProbabilityProductKey::as_bytes)
                    .collect::<Vec<_>>();
                assert_eq!(
                    view.ready_plans
                        .keys()
                        .map(ProbabilityProductKey::as_bytes)
                        .collect::<Vec<_>>(),
                    expected_plans
                );
                for (key, plans) in &view.ready_plans {
                    assert_eq!(plans, &graph.ready_plans[key]);
                }
                for (original, retained) in [
                    (&graph.zero_time_locks, &view.zero_time_locks),
                    (&graph.source_locks, &view.source_locks),
                ] {
                    assert_eq!(
                        retained
                            .iter()
                            .map(ProbabilityProductKey::as_bytes)
                            .collect::<Vec<_>>(),
                        original
                            .iter()
                            .filter(|key| view.nodes.contains_key(*key))
                            .map(ProbabilityProductKey::as_bytes)
                            .collect::<Vec<_>>()
                    );
                }
            }
        });
    }

    #[trace(
        "FR-196-AC-16",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-421-AC-19"
    )]
    #[test]
    fn native_owned_predecessors_and_waiting_ends_keep_original_reset_provenance() {
        workload_stop(0, true, |graph, _, _, _, budget| {
            assert_eq!(graph.roots.len(), 1);
            let mut ends = BTreeSet::new();
            add_actual_waiting_ends(graph, &graph.source_locks, &mut ends, budget).unwrap();
            assert!(!ends.is_empty());
            let count = ends.len();
            add_actual_waiting_ends(graph, &graph.source_locks, &mut ends, budget).unwrap();
            assert_eq!(ends.len(), count, "existing owned ends are not duplicated");
            let targets = graph
                .nodes
                .iter()
                .filter(|(_, node)| active(node))
                .map(|(key, _)| key.clone())
                .collect::<BTreeSet<_>>();
            assert!(!targets.is_empty());
            let can_activate = predecessors(graph, targets.clone(), budget).unwrap();
            assert!(ends.iter().all(|key| can_activate.contains(key)));
            let restricted =
                continuation::predecessors_where(graph, targets.clone(), |_, _| false, budget)
                    .unwrap();
            assert_eq!(
                restricted, targets,
                "the actual native edge predicate controls owned predecessor selection"
            );
            let rows =
                waiting_rows(graph, &can_activate, &ends, graph.roots.len(), budget).unwrap();
            for key in &ends {
                let original = &graph.nodes[key];
                assert_eq!(
                    original.activation.as_ref().map(|(_, phase)| *phase),
                    Some(ActivationPhase::Waiting)
                );
                assert!(original.pending.is_none());
                let rooted = root_key(key, graph.roots[0].0, graph.roots.len(), budget).unwrap();
                assert_eq!(rooted.as_bytes(), key.as_bytes());
                assert_eq!(rows[&rooted].source.as_bytes(), key.as_bytes());
                assert_eq!(
                    rows[&rooted].initial.as_bytes(),
                    graph.roots[0].1.as_bytes()
                );
                assert_eq!(rows[&rooted].root, graph.roots[0].0);
                assert!(
                    rows[&rooted].reset && !rows[&rooted].forced,
                    "a genuine observed Waiting end retains its optional original-root Reset"
                );
            }
        });
    }

    fn fixture_world() -> crate::timed_world::World {
        let document =
            crate::timed_world::document(&["x"], &[("raise", &["late"]), ("lower", &["late"])]);
        let body = format!(
            "{}\
            pre RaiseReady using v on M::Call::raise {{ not self.late and self.x > 0 ms }}\n\
            post Raised using v on M::Call::raise {{ self.late = true }}\n\
            pre LowerReady using v on M::Call::lower {{ self.late and self.x > 0 ms }}\n\
            post Lowered using v on M::Call::lower {{ self.late = false }}\n\
            probabilistic Each using inf on M over (c: M::Call) under every scheduler \
            on each (q: M::Call) when (q.late) {{ long_run_fraction holds(q.late) \
            weighted by delay >= rational(1, 2) }}\n",
            crate::timed_world::DENSE
        );
        crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body)
    }

    fn fixture(
        world: &crate::timed_world::World,
        budget: &mut Budget<'_, '_>,
        eval: &mut fsl_eval::context::EvalContext<'_>,
    ) -> SourceGraph {
        let system = world.system();
        let claim = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Each")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, claim.subject(), eval).unwrap();
        enumerate_every_free(&timed, claim, 1, &[1], budget).unwrap()
    }

    #[trace("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_waiting_lock_end_is_optional_at_an_original_observed_position() {
        let world =
            crate::timed_world::general_waiting_lock_world(">= rational(3,4)", "<= rational(3,4)");
        let system = world.system();
        let original = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Lower")
            .unwrap();
        let fixture = FixtureContext::new();
        let mut eval = fixture_eval(&fixture);
        let timed = TimedSystem::for_subject(&system, original.subject(), &eval).unwrap();
        let cancel = filament_exact::Cancel::new();
        let limits =
            crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
        let graph = enumerate_every(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
        assert_eq!(
            graph.roots.len(),
            1,
            "the half branches are one stochastic root"
        );
        let half = fixture_rational(1, 2);
        assert!(graph
            .nodes
            .values()
            .flat_map(|node| &node.actions)
            .any(|action| action.successors.len() == 2
                && action
                    .successors
                    .iter()
                    .all(|(_, probability)| probability == &half)));
        let locks = graph
            .physical_lock_keys(&timed, grid.scale, &mut budget)
            .unwrap();
        let waiting = graph
            .nodes
            .iter()
            .filter(|(key, node)| {
                locks.contains(*key)
                    && !active(node)
                    && node.pending.is_none()
                    && matches!(node.control, GeneralLongRunControl::Ready { .. })
            })
            .map(|(key, _)| key.clone())
            .collect::<Vec<_>>();
        assert_eq!(
            waiting.len(),
            1,
            "the independent source proves the bounded Waiting branch"
        );
        let waiting = &waiting[0];
        assert!(
            !locks.contains(&graph.roots[0].1),
            "the other branch has a divergent idle continuation"
        );
        assert!(
            !graph.nodes[waiting].actions.is_empty(),
            "ending does not require a local dead end"
        );
        let targets = graph
            .nodes
            .iter()
            .filter(|(_, node)| active(node))
            .map(|(key, _)| key.clone())
            .collect();
        let can_activate = predecessors(&graph, targets, &mut budget).unwrap();
        assert!(
            can_activate.contains(waiting),
            "the continuing finite activation remains reachable"
        );
        let resettable =
            resettable_waiting(&graph, &timed, original, grid.scale, &mut budget).unwrap();
        assert!(resettable.contains(waiting));
        assert!(resettable.iter().all(|key| !active(&graph.nodes[key])));
        let rows = waiting_rows(&graph, &can_activate, &resettable, 1, &mut budget).unwrap();
        let key = root_key(waiting, 0, 1, &mut budget).unwrap();
        assert_eq!(&key, waiting, "single-root source octets are unchanged");
        assert!(
            rows[&key].reset && !rows[&key].forced,
            "the lock adds an optional reset alongside its original activation actions"
        );
        assert_eq!(rows[&key].initial, &graph.roots[0].1);
        assert_eq!(rows[&key].root, graph.roots[0].0);
    }

    #[trace(
        "FR-196-AC-16",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-421-AC-19"
    )]
    #[test]
    fn general_waiting_end_requires_actual_positive_observation_without_pending_draw() {
        let world =
            crate::timed_world::general_waiting_lock_world(">= rational(3,4)", "<= rational(3,4)");
        let system = world.system();
        let original = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Lower")
            .unwrap();
        let fixture = FixtureContext::new();
        let mut eval = fixture_eval(&fixture);
        let timed = TimedSystem::for_subject(&system, original.subject(), &eval).unwrap();
        let cancel = filament_exact::Cancel::new();
        let limits =
            crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
        let mut graph =
            enumerate_every(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
        let locks = graph
            .physical_lock_keys(&timed, grid.scale, &mut budget)
            .unwrap();
        let waiting = graph
            .nodes
            .iter()
            .find(|(key, node)| {
                locks.contains(*key)
                    && !active(node)
                    && node.pending.is_none()
                    && matches!(node.control, GeneralLongRunControl::Ready { .. })
            })
            .unwrap()
            .0
            .clone();
        let mut ends = BTreeSet::new();
        add_actual_waiting_ends(&graph, &locks, &mut ends, &mut budget).unwrap();
        assert!(ends.contains(&waiting));
        ends.clear();
        add_actual_waiting_ends(&graph, &BTreeSet::new(), &mut ends, &mut budget).unwrap();
        assert!(
            ends.is_empty(),
            "actual provenance alone is not a lock proof"
        );
        // Keep the independently proved physical fact, and exercise only the
        // receipt's observation/control prerequisites with private source data.
        for node in graph.nodes.values_mut() {
            for action in &mut node.actions {
                if action
                    .successors
                    .iter()
                    .any(|(target, _)| target == &waiting)
                {
                    action.observed = false;
                }
            }
        }
        let fire = graph
            .nodes
            .iter()
            .find(|(_, node)| matches!(node.control, GeneralLongRunControl::Fire { .. }))
            .unwrap()
            .0
            .clone();
        let operation = graph
            .nodes
            .values()
            .find_map(|node| match &node.control {
                GeneralLongRunControl::Operation { identity, .. } => Some(identity.clone()),
                _ => None,
            })
            .unwrap();
        graph.nodes.get_mut(&waiting).unwrap().control = GeneralLongRunControl::Tied {
            held: false,
            fire: fire.clone(),
            remaining: vec![(*operation).clone()],
        };
        ends.clear();
        add_actual_waiting_ends(&graph, &locks, &mut ends, &mut budget).unwrap();
        assert!(
            !ends.contains(&waiting),
            "a Tied reached by bookkeeping alone is not an actual position"
        );
        let incoming = graph
            .nodes
            .iter()
            .find_map(|(key, node)| {
                node.actions
                    .iter()
                    .enumerate()
                    .find(|(_, action)| {
                        action
                            .successors
                            .iter()
                            .any(|(target, _)| target == &waiting)
                    })
                    .map(|(index, _)| (key.clone(), index))
            })
            .unwrap();
        let original_successors = graph.nodes[&incoming.0].actions[incoming.1]
            .successors
            .iter()
            .map(|(target, probability)| (target.clone(), probability.fixture_copy()))
            .collect::<Vec<_>>();
        {
            let action = &mut graph.nodes.get_mut(&incoming.0).unwrap().actions[incoming.1];
            action.observed = true;
            for (target, probability) in &mut action.successors {
                if target == &waiting {
                    *probability = fixture_rational(0, 1);
                }
            }
        }
        ends.clear();
        add_actual_waiting_ends(&graph, &locks, &mut ends, &mut budget).unwrap();
        assert!(
            !ends.contains(&waiting),
            "zero mass cannot authenticate an actual post"
        );
        graph.nodes.get_mut(&incoming.0).unwrap().actions[incoming.1].successors =
            original_successors;
        ends.clear();
        add_actual_waiting_ends(&graph, &locks, &mut ends, &mut budget).unwrap();
        assert!(
            ends.contains(&waiting),
            "a positive observed post authenticates Tied"
        );
        graph.nodes.get_mut(&waiting).unwrap().pending = Some(Vec::new());
        ends.clear();
        add_actual_waiting_ends(&graph, &locks, &mut ends, &mut budget).unwrap();
        assert!(
            !ends.contains(&waiting),
            "even an empty current argument draw is pending"
        );
        graph.nodes.get_mut(&waiting).unwrap().pending = None;
        for control in [
            GeneralLongRunControl::Free {
                held: false,
                ready: graph.roots[0].1.clone(),
            },
            GeneralLongRunControl::Given {
                held: false,
                ready: graph.roots[0].1.clone(),
                given: Vec::new(),
            },
            GeneralLongRunControl::Fire {
                held: false,
                ready: graph.roots[0].1.clone(),
                given: Vec::new(),
                tie: vec![(*operation).clone()],
            },
            GeneralLongRunControl::Wait {
                held: false,
                fire: fire.clone(),
            },
            GeneralLongRunControl::Operation {
                held: false,
                physical_pre: fire,
                identity: operation,
            },
        ] {
            graph.nodes.get_mut(&waiting).unwrap().control = control;
            ends.clear();
            add_actual_waiting_ends(&graph, &locks, &mut ends, &mut budget).unwrap();
            assert!(
                !ends.contains(&waiting),
                "virtual/dispatch stages never gain an end from the physical fact"
            );
        }
        graph.nodes.get_mut(&waiting).unwrap().control =
            GeneralLongRunControl::Ready { held: false };
        graph
            .nodes
            .get_mut(&waiting)
            .unwrap()
            .activation
            .as_mut()
            .unwrap()
            .1 = ActivationPhase::Active;
        ends.clear();
        add_actual_waiting_ends(&graph, &locks, &mut ends, &mut budget).unwrap();
        assert!(
            !ends.contains(&waiting),
            "first-true actual post is already Active before ending"
        );
        graph
            .nodes
            .get_mut(&waiting)
            .unwrap()
            .activation
            .as_mut()
            .unwrap()
            .1 = ActivationPhase::Waiting;
        ends.clear();
        add_actual_waiting_ends(&graph, &locks, &mut ends, &mut budget).unwrap();
        assert!(
            ends.contains(&waiting),
            "restoring Waiting restores the original end"
        );
    }

    fn workload_stop(
        initial_phase: u8,
        waiting_bound: bool,
        check: impl FnOnce(
            &mut SourceGraph,
            &TimedSystem<'_, '_>,
            &CheckedProbabilisticClaim,
            u64,
            &mut Budget<'_, '_>,
        ),
    ) {
        let world = crate::timed_world::general_workload_waiting_lock_world(
            initial_phase,
            waiting_bound,
            ">= rational(3,4)",
            "<= rational(3,4)",
        );
        let system = world.system();
        let original = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Lower")
            .unwrap();
        let fixture = FixtureContext::new();
        let mut eval = fixture_eval(&fixture);
        let timed = TimedSystem::for_subject(&system, original.subject(), &eval).unwrap();
        let cancel = crate::Cancel::new();
        let limits =
            crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
        let mut graph =
            enumerate_every(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
        check(&mut graph, &timed, original, grid.scale, &mut budget);
    }

    #[trace("FSpec-FR-421-AC-19", "FR-196-AC-16", "FR-921-AC-33")]
    #[test]
    fn general_workload_end_requires_a_competing_original_waiting_physical_lock() {
        for (initial, bounded, competing) in [
            (0, true, true),
            (2, true, true),
            (3, true, false),
            (0, false, false),
        ] {
            workload_stop(initial, bounded, |graph, timed, original, scale, budget| {
                assert_eq!(graph.roots.len(), 1, "DG19 is one stochastic root");
                assert_eq!(
                    has_competing_waiting_end(graph, timed, original, scale, budget).unwrap(),
                    competing,
                    "initial={initial}, Waiting bounded={bounded}"
                );
                assert_eq!(
                    graph.residual_choice, competing,
                    "the original objective owner includes exactly the competing end"
                );
                let mut ends = BTreeSet::new();
                add_actual_waiting_ends(graph, &graph.source_locks, &mut ends, budget).unwrap();
                assert_eq!(!ends.is_empty(), competing);
                if competing {
                    let targets = graph
                        .nodes
                        .iter()
                        .filter(|(_, node)| active(node))
                        .map(|(key, _)| key.clone())
                        .collect();
                    let can_activate = predecessors(graph, targets, budget).unwrap();
                    let resettable =
                        resettable_waiting(graph, timed, original, scale, budget).unwrap();
                    let rows = waiting_rows(graph, &can_activate, &resettable, 1, budget).unwrap();
                    for key in ends {
                        assert!(
                            can_activate.contains(&key),
                            "finite activate remains enabled"
                        );
                        assert!(!graph.nodes[&key].actions.is_empty());
                        let rooted = root_key(&key, 0, 1, budget).unwrap();
                        assert!(
                            rows[&rooted].reset && !rows[&rooted].forced,
                            "legal end adds an optional Reset without deleting activation"
                        );
                        assert_eq!(rows[&rooted].initial, &graph.roots[0].1);
                    }
                } else if initial == 3 {
                    assert!(
                        active(&graph.nodes[&graph.roots[0].1]),
                        "initial Bad is already Active before an end"
                    );
                } else {
                    assert!(
                        visit_waiting_positions(
                            graph,
                            &graph.zero_time_locks,
                            |_, _| Ok(true),
                            budget
                        )
                        .unwrap(),
                        "Given0 numerical payoff must not be reused as physical end evidence"
                    );
                    visit_waiting_positions(
                        graph,
                        &graph.zero_time_locks,
                        |key, budget| {
                            assert!(
                                budget
                                    .quiescent(timed, &graph.nodes[key].frame.state)
                                    .unwrap(),
                                "DG19 retains a genuine unbounded physical delay at Waiting"
                            );
                            Ok(false)
                        },
                        budget,
                    )
                    .unwrap();
                }
            });
        }
    }

    #[trace("FSpec-FR-421-AC-19", "FR-921-AC-33")]
    #[test]
    fn general_workload_missing_physical_end_proof_cannot_authenticate_a_chain() {
        workload_stop(2, true, |graph, timed, original, scale, budget| {
            let root = &graph.roots[0].1;
            assert!(graph.source_locks.contains(root));
            assert!(graph.zero_time_locks.contains(root));
            assert!(
                !budget
                    .quiescent(timed, &graph.nodes[root].frame.state)
                    .unwrap(),
                "the original Waiting invariant blocks an unbounded physical delay"
            );
            graph.source_locks.clear();
            assert!(
                matches!(has_competing_waiting_end(graph, timed, original, scale, budget),
                Err(Error::Build(issue)) if matches!(*issue, crate::ExactProbBuildIssue::RegionNotBuilt(_))),
                "absence of a sufficient fact is unavailable, never evidence of no stopping choice"
            );
        });
    }

    #[trace("FSpec-FR-421-AC-19", "FR-921-AC-33")]
    #[test]
    fn general_workload_residual_end_rejects_a_chain_ratio_before_part_replay() {
        workload_stop(0, true, |graph, timed, original, scale, budget| {
            assert!(
                graph.residual_choice,
                "the original source authenticates the family"
            );
            let offered = GeneralLongRunDocument {
                certificate: crate::LongRunProbabilityDocument {
                    identity: crate::ObligationIdentity::new(crate::fixture_node(1), None, 0),
                    optimization: crate::LongRunOptimization::Workload,
                    fairness: Vec::new(),
                    predicate_states: graph
                        .nodes
                        .iter()
                        .filter(|(_, node)| node.control.held())
                        .map(|(key, _)| key.clone())
                        .collect(),
                    values: Vec::new(),
                    components: Vec::new(),
                },
                unit: timed.source().unit_node().clone(),
                scale,
                reading: crate::ProbabilityLimitReading::Liminf,
                ranking: Vec::new(),
                policy: Vec::new(),
                conditional: Some(ProbabilityConditional::Ratio {
                    numerator: b"null".to_vec(),
                    denominator: b"null".to_vec(),
                }),
            };
            assert!(
                matches!(
                    check(graph, timed, original, &offered, budget),
                    Err(Error::OptimizationMismatch)
                ),
                "a chain role cannot silently choose a stopping policy or denominator"
            );
        });
    }

    #[trace("FSpec-FR-421-AC-19", "FR-196-AC-16", "FR-921-AC-33")]
    #[test]
    fn general_workload_waiting_reset_must_be_proper_and_retain_every_original_action() {
        workload_stop(2, true, |graph, timed, original, scale, budget| {
            let targets = graph
                .nodes
                .iter()
                .filter(|(_, node)| active(node))
                .map(|(key, _)| key.clone())
                .collect();
            let can_activate = predecessors(graph, targets, budget).unwrap();
            let resettable = resettable_waiting(graph, timed, original, scale, budget).unwrap();
            let rows = waiting_rows(graph, &can_activate, &resettable, 1, budget).unwrap();
            let root = root_key(&graph.roots[0].1, 0, 1, budget).unwrap();
            assert!(rows[&root].reset && !rows[&root].forced);
            let zero = fixture_rational(0, 1);
            let one = fixture_rational(1, 1);
            let values = rows.keys().map(|key| (key, &zero)).collect();
            let ranks = rows.keys().map(|key| (key, 1)).collect();
            let post = graph
                .nodes
                .iter()
                .filter(|(_, node)| active(node))
                .map(|(key, _)| (key, &zero))
                .collect();
            let mut proof = ResetProof {
                graph,
                rows: &rows,
                roots: 1,
                values,
                ranks,
                post,
            };
            let policy = [crate::LongRunPolicyRow {
                state: root.clone(),
                choice: LongRunPolicyChoice::Deterministic(ProductAction::Reset),
            }];
            assert!(
                matches!(
                    proof.verify_policy(&policy, true, budget).unwrap(),
                    Some(ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::RankBroken,
                        ..
                    })
                ),
                "an all-end policy does not attain a conditional value"
            );
            let virtual_row = rows.values().find(|row| !row.reset && !row.forced).unwrap();
            assert!(
                matches!(
                    proof.action(virtual_row, None, budget),
                    Err(Error::MalformedMember("policy"))
                ),
                "an accounting row has no optional end even in a physical lock"
            );
            proof.values.insert(&root, &one);
            assert!(matches!(proof.verify_policy(&policy, true, budget).unwrap(),
                Some(ProbabilityCertificateRejection { rule: ProbabilityCertificateRule::InequalityFails, .. })),
                "the preserved activation continuation bounds the minimum even when Reset is selected");
        });
    }

    #[trace(
        "FR-196-AC-15",
        "FR-204-AC-46",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-15",
        "FSpec-FR-725-AC-20"
    )]
    #[test]
    fn general_workload_activation_rows_reject_wrong_denominator_targets_values_and_progress() {
        let world = crate::timed_world::general_original_share_world(
            true,
            ">= rational(1, 10)",
            "<= rational(1, 4)",
        );
        let system = world.system();
        let original = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Lower")
            .unwrap();
        let fixture = FixtureContext::new();
        let mut eval = fixture_eval(&fixture);
        let timed = TimedSystem::for_subject(&system, original.subject(), &eval).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.states = 16384;
        limits.edges = 65536;
        limits.storage_bytes = 512_000_000;
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
        let mut graph =
            enumerate_stages(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
        free::qualify(&mut graph, &timed, grid.scale, &mut budget).unwrap();
        let targets = graph
            .nodes
            .iter()
            .filter(|(_, node)| active(node))
            .map(|(key, _)| key.clone())
            .collect::<BTreeSet<_>>();
        let can_activate = predecessors(&graph, targets.clone(), &mut budget).unwrap();
        let dead = graph
            .nodes
            .keys()
            .filter(|key| !can_activate.contains(*key))
            .cloned()
            .collect::<BTreeSet<_>>();
        let can_fail = predecessors(&graph, dead, &mut budget).unwrap();
        let half = fixture_rational(1, 2);
        let zero = fixture_rational(0, 1);
        let one = fixture_rational(1, 1);
        // One independent Boolean B draw is the only activation event.
        let values = graph
            .nodes
            .keys()
            .map(|key| {
                (
                    key.clone(),
                    if !can_activate.contains(key) {
                        zero.fixture_copy()
                    } else if can_fail.contains(key) {
                        half.fixture_copy()
                    } else {
                        one.fixture_copy()
                    },
                )
            })
            .collect::<BTreeMap<_, _>>();
        let mut ranks = graph
            .nodes
            .keys()
            .filter(|key| targets.contains(*key) || !can_activate.contains(*key))
            .map(|key| (key.clone(), 0_u64))
            .collect::<BTreeMap<_, _>>();
        while ranks.len() < graph.nodes.len() {
            let mut additions = Vec::new();
            for (key, node) in &graph.nodes {
                if ranks.contains_key(key) {
                    continue;
                }
                if let Some(rank) = node
                    .actions
                    .iter()
                    .flat_map(|action| &action.successors)
                    .filter(|(target, probability)| {
                        fixture_less(&zero, probability) && fixture_less(&zero, &values[target])
                    })
                    .filter_map(|(target, _)| ranks.get(target))
                    .min()
                {
                    additions.push((key.clone(), rank + 1));
                }
            }
            assert!(
                !additions.is_empty(),
                "every positive row has an actual finite path to first activation"
            );
            ranks.extend(additions);
        }
        let verify = |values: &BTreeMap<ProbabilityProductKey, Rational>,
                      ranks: &BTreeMap<ProbabilityProductKey, u64>,
                      budget: &mut Budget<'_, '_>| {
            let values = values.iter().collect::<BTreeMap<_, _>>();
            let ranks = ranks
                .iter()
                .map(|(key, rank)| (key, *rank))
                .collect::<BTreeMap<_, _>>();
            activation_rows(&graph, &targets, &can_activate, &values, &ranks, budget)
        };
        assert!(verify(&values, &ranks, &mut budget).unwrap().is_none());
        let root = graph.roots[0].1.clone();
        assert_eq!(values[&root], half);
        let fire = graph.nodes.iter().find(|(_, node)| matches!(&node.control, GeneralLongRunControl::Fire { tie, .. } if tie.len() == 3)).unwrap().0;
        let numerator = workload::tests::terminal_mass(&graph, fire, &mut BTreeSet::new());
        assert_eq!(numerator, fixture_rational(1, 12));
        assert_eq!(fixture_add(&numerator, &numerator), fixture_rational(1, 6));
        let mut forged = values
            .iter()
            .map(|(key, value)| (key.clone(), value.fixture_copy()))
            .collect::<BTreeMap<_, _>>();
        forged.insert(root.clone(), one.fixture_copy());
        assert!(matches!(
            verify(&forged, &ranks, &mut budget).unwrap(),
            Some(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::InequalityFails,
                at: ProbabilityCertificateLocus::ProductPart {
                    part: ProbabilityCertificatePart::Denominator,
                    ..
                }
            })
        ));
        forged.insert(root, zero.fixture_copy());
        assert!(
            verify(&forged, &ranks, &mut budget).unwrap().is_some(),
            "reachable activation is not a zero denominator or vacuity"
        );
        let forged_ranks = ranks
            .iter()
            .map(|(key, rank)| (key.clone(), if *rank > 0 { 1 } else { 0 }))
            .collect();
        assert!(matches!(
            verify(&values, &forged_ranks, &mut budget).unwrap(),
            Some(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::RankBroken,
                ..
            })
        ));
        let held = graph
            .nodes
            .iter()
            .filter(|(_, node)| node.control.held())
            .map(|(key, _)| key)
            .collect::<Vec<_>>();
        assert!(
            coverage(targets.iter(), held.into_iter(), "targets", &mut budget).is_err(),
            "P states are not first activation targets"
        );
        assert!(coverage(
            graph.nodes.keys(),
            graph.nodes.keys().skip(1),
            "values",
            &mut budget
        )
        .is_err());
    }

    #[trace("FR-196-AC-16", "FR-921-AC-33")]
    #[test]
    fn general_reset_numerics_require_proper_policy_and_every_action_bound() {
        let world = fixture_world();
        let source = world.system();
        let cancel = filament_exact::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.states = 16384;
        limits.edges = 65536;
        limits.storage_bytes = 512_000_000;
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let fixture_context = FixtureContext::new();
        let mut eval = fixture_eval(&fixture_context);
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let mut graph = fixture(&world, &mut budget, &mut eval);
        let waiting = graph
            .nodes
            .iter()
            .find(|(_, node)| !active(node))
            .unwrap()
            .0
            .clone();
        let terminal = graph
            .nodes
            .iter()
            .find(|(_, node)| active(node))
            .unwrap()
            .0
            .clone();
        graph.nodes.get_mut(&waiting).unwrap().actions = vec![
            SourceAction::deterministic(
                ProductAction::TerminalStutter,
                waiting.clone(),
                fixture_rational(0, 1),
                None,
                false,
                meter,
            )
            .expect("a deterministic fixture action is admitted"),
            SourceAction::deterministic(
                ProductAction::IdleDelay,
                terminal.clone(),
                fixture_rational(0, 1),
                None,
                true,
                meter,
            )
            .expect("a deterministic fixture action is admitted"),
        ];
        let half = fixture_rational(1, 2);
        let rows = BTreeMap::from([(
            waiting.clone(),
            Waiting {
                source: &waiting,
                initial: &waiting,
                root: 0,
                forced: false,
                reset: true,
            },
        )]);
        let mut run = |value: Rational, choice| {
            let proof = ResetProof {
                graph: &graph,
                rows: &rows,
                roots: 1,
                values: BTreeMap::from([(&waiting, &value)]),
                ranks: BTreeMap::from([(&waiting, 1)]),
                post: BTreeMap::from([(&terminal, &half)]),
            };
            proof
                .verify_policy(
                    &[crate::LongRunPolicyRow {
                        state: waiting.clone(),
                        choice,
                    }],
                    true,
                    &mut budget,
                )
                .unwrap()
        };
        assert!(
            matches!(
                run(
                    fixture_rational(0, 1),
                    LongRunPolicyChoice::Deterministic(ProductAction::TerminalStutter)
                ),
                Some(ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::RankBroken,
                    ..
                })
            ),
            "remaining forever at value zero cannot attain a conditional minimum"
        );
        assert_eq!(
            run(
                half.fixture_copy(),
                LongRunPolicyChoice::Deterministic(ProductAction::IdleDelay)
            ),
            None
        );
        assert!(
            matches!(
                run(
                    fixture_rational(1, 1),
                    LongRunPolicyChoice::Deterministic(ProductAction::TerminalStutter)
                ),
                Some(ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::InequalityFails,
                    ..
                })
            ),
            "the unselected terminal action still constrains the purported optimum"
        );
        assert!(
            matches!(
                run(
                    half.fixture_copy(),
                    LongRunPolicyChoice::Deterministic(ProductAction::Reset)
                ),
                Some(ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::RankBroken,
                    ..
                })
            ),
            "resetting forever is also improper"
        );
    }

    #[trace(
        "FR-196-AC-18",
        "FSpec-FR-412-AC-35",
        "FSpec-FR-412-AC-36",
        "FSpec-FR-412-AC-37",
        "FSpec-FR-412-AC-38",
        "FSpec-FR-412-AC-39"
    )]
    #[test]
    fn general_reset_convergence_keeps_original_root_and_vacuous_roots_have_no_value() {
        let world = fixture_world();
        let source = world.system();
        let cancel = filament_exact::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.states = 16384;
        limits.edges = 65536;
        limits.storage_bytes = 512_000_000;
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let fixture_context = FixtureContext::new();
        let mut eval = fixture_eval(&fixture_context);
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let mut graph = fixture(&world, &mut budget, &mut eval);
        let keys = graph
            .nodes
            .iter()
            .filter(|(_, node)| !active(node))
            .map(|(key, _)| key.clone())
            .take(4)
            .collect::<Vec<_>>();
        assert_eq!(keys.len(), 4);
        let terminal = graph
            .nodes
            .iter()
            .find(|(_, node)| active(node))
            .unwrap()
            .0
            .clone();
        for source in &keys[..2] {
            graph.nodes.get_mut(source).unwrap().actions = vec![SourceAction::deterministic(
                ProductAction::IdleDelay,
                keys[2].clone(),
                fixture_rational(0, 1),
                None,
                true,
                meter,
            )
            .expect("a deterministic fixture action is admitted")];
        }
        graph.nodes.get_mut(&keys[2]).unwrap().actions = vec![SourceAction::deterministic(
            ProductAction::IdleDelay,
            terminal.clone(),
            fixture_rational(0, 1),
            None,
            true,
            meter,
        )
        .expect("a deterministic fixture action is admitted")];
        graph.nodes.get_mut(&keys[3]).unwrap().actions = vec![SourceAction::deterministic(
            ProductAction::TerminalStutter,
            keys[3].clone(),
            fixture_rational(0, 1),
            None,
            false,
            meter,
        )
        .expect("a deterministic fixture action is admitted")];
        graph.roots = vec![
            (0, keys[0].clone(), None),
            (1, keys[1].clone(), None),
            (2, keys[3].clone(), None),
        ];
        let can_activate = keys[..3]
            .iter()
            .cloned()
            .chain([terminal.clone()])
            .collect::<BTreeSet<_>>();
        let resettable = BTreeSet::from([keys[2].clone()]);
        let rows = waiting_rows(&graph, &can_activate, &resettable, 3, &mut budget).unwrap();
        assert_eq!(
            rows.len(),
            4,
            "two root-specific initial rows and two copies of the converged state"
        );
        let root0 = root_key(&keys[0], 0, 3, &mut budget).unwrap();
        let root1 = root_key(&keys[1], 1, 3, &mut budget).unwrap();
        let shared0 = root_key(&keys[2], 0, 3, &mut budget).unwrap();
        let shared1 = root_key(&keys[2], 1, 3, &mut budget).unwrap();
        let vacuous = root_key(&keys[3], 2, 3, &mut budget).unwrap();
        assert!(!rows.contains_key(&vacuous));
        assert!(rows.contains_key(&shared0) && rows.contains_key(&shared1));
        for member in ["values", "policy", "ranking"] {
            let complete = rows.keys().cloned().collect::<Vec<_>>();
            let missing = complete[..complete.len() - 1].to_vec();
            assert!(
                matches!(coverage(rows.keys(), missing.iter(), member, &mut budget),
                Err(Error::MalformedMember(at)) if at == member)
            );
            let mut extra = complete.clone();
            extra.push(vacuous.clone());
            assert!(
                matches!(coverage(rows.keys(), extra.iter(), member, &mut budget),
                Err(Error::MalformedMember(at)) if at == member)
            );
            let mut duplicate = complete.clone();
            duplicate.insert(1, complete[0].clone());
            assert!(
                matches!(coverage(rows.keys(), duplicate.iter(), member, &mut budget),
                Err(Error::MalformedMember(at)) if at == member)
            );
        }
        let lower = fixture_rational(1, 4);
        let upper = fixture_rational(3, 4);
        let proof = ResetProof {
            graph: &graph,
            rows: &rows,
            roots: 3,
            values: BTreeMap::from([(&root0, &lower), (&root1, &upper)]),
            ranks: BTreeMap::new(),
            post: BTreeMap::new(),
        };
        assert_eq!(
            proof.action(&rows[&shared0], None, &mut budget).unwrap().0,
            lower
        );
        assert_eq!(
            proof.action(&rows[&shared1], None, &mut budget).unwrap().0,
            upper
        );
    }
    #[trace(
        "FR-196-AC-16",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-15",
        "FSpec-FR-725-AC-16"
    )]
    #[test]
    fn unknown_active_continuation_cannot_certify_conditional_vacuity() {
        let world = fixture_world();
        let system = world.system();
        let original = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Each")
            .unwrap();
        let fixture_context = FixtureContext::new();
        let mut eval = fixture_eval(&fixture_context);
        let timed = TimedSystem::for_subject(&system, original.subject(), &eval).unwrap();
        let cancel = filament_exact::Cancel::new();
        let limits =
            crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let mut graph = fixture(&world, &mut budget, &mut eval);
        assert!(
            graph.nodes.values().any(active),
            "the original source really activates"
        );
        graph.zero_time_locks.clear();
        graph.source_locks.clear();
        for (key, node) in &mut graph.nodes {
            if active(node) {
                node.actions = vec![SourceAction::deterministic(
                    ProductAction::TerminalStutter,
                    key.clone(),
                    fixture_rational(0, 1),
                    None,
                    false,
                    meter,
                )
                .expect("a deterministic fixture action is admitted")];
            }
        }
        let offered = crate::GeneralLongRunDocument {
            certificate: crate::LongRunProbabilityDocument {
                identity: crate::ObligationIdentity::new(crate::fixture_node(1), None, 0),
                optimization: crate::LongRunOptimization::Minimum,
                fairness: Vec::new(),
                predicate_states: graph
                    .nodes
                    .iter()
                    .filter(|(_, node)| node.control.held())
                    .map(|(key, _)| key.clone())
                    .collect(),
                values: Vec::new(),
                components: Vec::new(),
            },
            unit: timed.source().unit_node().clone(),
            scale: 1,
            reading: crate::ProbabilityLimitReading::Liminf,
            ranking: Vec::new(),
            policy: Vec::new(),
            conditional: Some(crate::ProbabilityConditional::Vacuous),
        };
        assert!(
            matches!(check(&graph, &timed, original, &offered, &mut budget),
            Err(Error::Build(issue)) if matches!(*issue, crate::ExactProbBuildIssue::RegionNotBuilt(_))),
            "missing active continuation proof leaves General unavailable before vacuity"
        );
    }
}
