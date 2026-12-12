// SPDX-License-Identifier: AGPL-3.0-or-later
//! Signed terminal values on the producer's proper maximal-component quotient.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::{
    Cancel, Charge, ChargePoint, Identifier, Integer, Meter, Rational, Value, WorkScope,
};
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_replay_base::model_check::limits::ModelCheckLimit;
use ix_trace_rs::implements;

use crate::exact_probabilistic::{action_steps, rows};

use super::super::{
    ExactProbLimits, MeasurePhase, MonitorState, MonitorVerdict, ProbProduct, ProductAction,
    ProductRefusal, ProductStop,
};
use super::{choices, components, fault, is_entry, mecs, one, project, zero, Analysis, Choice};

/// Exact values and a finite quotient recipe, expressed in original indices.
pub struct Solution {
    /// Original product root whose strategy and activation reachability were selected.
    pub initial: super::super::ProbStateId,
    cyclic_only: bool,
    pub values: Vec<Rational>,
    pub recipe: Vec<(usize, ProductAction)>,
    pub witness_states: BTreeSet<usize>,
    pub tight_activates: bool,
    selected_actions: Vec<Option<usize>>,
}

impl Solution {
    /// All leaves of an acyclic selected strategy, including nonviolating draws.
    #[implements("FR-877-AC-9", "FR-877-AC-10", "FR-877-AC-22")]
    pub fn finite_paths(
        &self,
        product: &ProbProduct,
        limits: &ExactProbLimits,
        cancel: &Cancel,
        work: &WorkScope,
    ) -> Result<Option<super::super::super::ProducedWitness>, ProductRefusal> {
        use super::super::super::{ProbStateId, ProducedPath, ProducedStep, ProducedWitness};
        let mut budget = Budget {
            meter: work.meter(),
            cancel,
            bits: limits.max_rational_bits,
            bytes: limits.document.storage_bytes,
        };
        budget.step()?;
        if self.cyclic_only {
            return Ok(None);
        }
        if limits.max_witness_paths == 0 {
            return Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxWitnessPaths,
                value: 0,
            }));
        }
        let mut storage = PathStorage {
            used: 0,
            limit: limits.document.storage_bytes,
        };
        storage.items::<super::super::ProbKey>(product.states.len())?;
        storage.items::<super::super::ProbEdge>(product.edges.len())?;
        storage.items::<Rational>(self.values.len())?;
        for value in &self.values {
            budget.step()?;
            storage.reserve(rational_bound_bytes(value.max_part_bits()))?;
        }
        for state in &product.states {
            budget.step()?;
            storage.reserve(state.model.capacity())?;
            if let Some(key) = &state.certificate_state {
                storage.reserve(key.as_bytes().len().saturating_mul(2))?;
            }
        }
        for edge in &product.edges {
            budget.step()?;
            storage.reserve(step_storage(
                &edge.choice,
                edge.draw.as_deref(),
                &edge.probability,
                &edge.elapsed,
                &edge.rewards,
            ))?;
            if let Some(identity) = &edge.action {
                storage.reserve(identity_storage(identity))?;
            }
        }
        storage.items::<(usize, ProductAction)>(self.recipe.len())?;
        for (_, action) in &self.recipe {
            budget.step()?;
            let Some(bytes) = action_storage(action) else {
                return Ok(None);
            };
            storage.reserve(bytes)?;
        }
        // This covers the maps, adjacency, SCC work lists and their tree/Vec
        // bookkeeping. Keep reservations until extraction returns, including
        // transient prefixes that have left the frontier.
        storage.items::<usize>(product.states.len().saturating_mul(128))?;
        storage.items::<usize>(product.edges.len().saturating_mul(8))?;
        let selected: BTreeMap<_, _> = self
            .recipe
            .iter()
            .map(|(state, action)| (*state, action))
            .collect();
        let terminal: BTreeSet<_> = product
            .decided
            .iter()
            .map(|(state, _)| state.index())
            .collect();
        let mut adjacency = vec![Vec::new(); product.states.len()];
        let mut induced = BTreeMap::new();
        for state in &self.witness_states {
            if terminal.contains(state) {
                continue;
            }
            let Some(action) = selected.get(state) else {
                return Ok(None);
            };
            let outgoing = product.outgoing(ProbStateId(*state));
            storage.items::<ProducedStep>(outgoing.len())?;
            for edge in outgoing {
                storage.reserve(step_storage(
                    action,
                    edge.draw.as_deref(),
                    &edge.probability,
                    &edge.elapsed,
                    &edge.rewards,
                ))?;
                budget.step()?;
            }
            let Some(steps) = action_steps(product, ProbStateId(*state), action) else {
                return Ok(None);
            };
            adjacency[*state] = steps.iter().map(|step| step.to.index()).collect();
            induced.insert(*state, steps);
        }
        for component in components(&adjacency, &self.witness_states, &mut || budget.step())? {
            if component.len() > 1
                || component
                    .first()
                    .is_some_and(|state| adjacency[*state].contains(state))
            {
                return Ok(None);
            }
        }
        let start = self.initial.index();
        type Frame = (usize, Vec<ProducedStep>, Rational);
        storage.items::<Frame>(1)?;
        storage.reserve(rational_bound_bytes(1))?;
        let mut queue = Vec::new();
        queue
            .try_reserve_exact(1)
            .map_err(|_| allocation_refusal())?;
        queue.push((start, Vec::<ProducedStep>::new(), one()));
        let mut paths = Vec::new();
        while let Some((state, steps, probability)) = queue.pop() {
            budget.step()?;
            if terminal.contains(&state) {
                if u64::try_from(paths.len()).unwrap_or(u64::MAX) >= limits.max_witness_paths {
                    return Err(ProductRefusal::Stopped(ProductStop::Limit {
                        limit: ModelCheckLimit::ExactProbMaxWitnessPaths,
                        value: limits.max_witness_paths,
                    }));
                }
                storage.items::<ProducedPath>(1)?;
                paths
                    .try_reserve_exact(1)
                    .map_err(|_| allocation_refusal())?;
                paths.push(ProducedPath { steps, probability });
                continue;
            }
            let outgoing = induced
                .get(&state)
                .ok_or_else(|| fault("elapsed-complete-path-choice"))?;
            for edge in outgoing {
                budget.step()?;
                let mut bytes = step_storage(
                    &edge.action,
                    edge.draw.as_deref(),
                    &edge.probability,
                    &edge.elapsed,
                    &edge.rewards,
                );
                for step in &steps {
                    budget.step()?;
                    bytes = bytes.saturating_add(step_storage(
                        &step.action,
                        step.draw.as_deref(),
                        &step.probability,
                        &step.elapsed,
                        &step.rewards,
                    ));
                }
                // Reserve the entire owned prefix and the product's unreduced
                // scalar upper bound before either multiplication or copying.
                storage.reserve(bytes)?;
                storage.reserve(rational_bound_bytes(
                    probability
                        .max_part_bits()
                        .saturating_add(edge.probability.max_part_bits()),
                ))?;
                storage.items::<Frame>(1)?;
                let mass = probability.mul(&edge.probability);
                budget.value(&mass)?;
                let mut path = Vec::new();
                path.try_reserve_exact(steps.len().saturating_add(1))
                    .map_err(|_| allocation_refusal())?;
                for step in &steps {
                    budget.copy(step_storage(
                        &step.action,
                        step.draw.as_deref(),
                        &step.probability,
                        &step.elapsed,
                        &step.rewards,
                    ))?;
                    path.push(step.clone());
                }
                budget.copy(step_storage(
                    &edge.action,
                    edge.draw.as_deref(),
                    &edge.probability,
                    &edge.elapsed,
                    &edge.rewards,
                ))?;
                path.push(edge.clone());
                queue
                    .try_reserve_exact(1)
                    .map_err(|_| allocation_refusal())?;
                queue.push((edge.to.index(), path, mass));
            }
        }
        storage.items::<(ProbStateId, ProductAction)>(self.recipe.len())?;
        let mut entries = Vec::new();
        entries
            .try_reserve_exact(self.recipe.len())
            .map_err(|_| allocation_refusal())?;
        for (state, action) in &self.recipe {
            let bytes =
                action_storage(action).ok_or_else(|| fault("elapsed-finite-action-storage"))?;
            storage.reserve(bytes)?;
            budget.copy(bytes)?;
            entries.push((ProbStateId(*state), action.clone()));
        }
        Ok(Some(ProducedWitness { entries, paths }))
    }
}

/// Conservative reservations cover both retained output and transient copies.
/// Keeping a reservation after a frame is dropped never understates live use.
struct PathStorage {
    used: u64,
    limit: u64,
}

impl PathStorage {
    #[implements("FR-877-AC-10")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ProductRefusal> {
        let next = u64::try_from(bytes)
            .ok()
            .and_then(|bytes| self.used.checked_add(bytes));
        let Some(next) = next.filter(|next| *next <= self.limit) else {
            return Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: self.limit,
            }));
        };
        self.used = next;
        Ok(())
    }

    #[implements("FR-877-AC-10")]
    fn items<T>(&mut self, count: usize) -> Result<(), ProductRefusal> {
        self.reserve(count.saturating_mul(std::mem::size_of::<T>()))
    }
}

#[implements("FR-877-AC-10")]
fn allocation_refusal() -> ProductRefusal {
    ProductRefusal::Expansion(fsl_eval::simulation::ExpansionStop {
        allocation_requested: None,
        cause: filament_semantic_value::catalog::CatalogCode::new(
            "resource_exhausted",
            "allocation-failed",
        ),
        limit: None,
    })
}

#[implements("FR-877-AC-10")]
pub(super) fn rational_bound_bytes(bits: u64) -> usize {
    usize::try_from(bits.div_ceil(64).saturating_mul(16)).unwrap_or(usize::MAX)
}

#[implements("FR-877-AC-10")]
fn action_storage(action: &ProductAction) -> Option<usize> {
    if let ProductAction::FreeDelays(rows) = action {
        let mut bytes = std::mem::size_of_val(rows.as_slice());
        for row in rows {
            bytes = bytes
                .saturating_add(std::mem::size_of_val(row.given.as_slice()))
                .saturating_add(std::mem::size_of_val(row.free.as_slice()));
            for (identity, _) in &row.given {
                bytes = bytes.saturating_add(identity_storage(identity));
            }
            for (identity, _) in &row.free {
                bytes = bytes.saturating_add(identity_storage(identity));
            }
        }
        return Some(bytes);
    }
    let identity = match action {
        ProductAction::Identity(identity) | ProductAction::WorkloadResolve { identity, .. } => {
            identity
        }
        ProductAction::TerminalStutter
        | ProductAction::UnitDelay
        | ProductAction::EnterIdleTail => return Some(0),
        _ => return None,
    };
    Some(identity_storage(identity))
}

#[implements("FR-877-AC-10")]
pub(super) fn identity_storage(identity: &fsl_eval::simulation::model::ScheduledIdentity) -> usize {
    // Universe node payloads are Arc-backed; cloning adds the Box slot only.
    // Effective declaration chains, object text and argument values are owned.
    let chain = identity.receiver.object_type().owner_chain();
    let mut bytes = identity
        .operation
        .len()
        .saturating_add(std::mem::size_of::<filament_exact::NodeKey>())
        .saturating_add(identity.receiver.object().as_str().len())
        .saturating_add(std::mem::size_of_val(chain))
        .saturating_add(std::mem::size_of_val(identity.arguments.as_slice()));
    for original in chain {
        bytes = bytes
            .saturating_add(original.package().len())
            .saturating_add(original.node().len());
    }
    for value in &identity.arguments {
        bytes = bytes.saturating_add(value.retained_bytes());
    }
    bytes
}

#[implements("FR-877-AC-10")]
fn step_storage(
    action: &ProductAction,
    draw: Option<&[Value]>,
    probability: &Rational,
    elapsed: &Rational,
    rewards: &[(Identifier, Value)],
) -> usize {
    let mut bytes = std::mem::size_of::<super::super::super::ProducedStep>()
        .saturating_add(action_storage(action).unwrap_or(usize::MAX))
        .saturating_add(rational_bound_bytes(probability.max_part_bits()))
        .saturating_add(rational_bound_bytes(elapsed.max_part_bits()))
        .saturating_add(std::mem::size_of_val(rewards));
    for value in draw.into_iter().flatten() {
        bytes = bytes.saturating_add(value.retained_bytes());
    }
    for (name, value) in rewards {
        bytes = bytes
            .saturating_add(name.as_str().len())
            .saturating_add(value.retained_bytes());
    }
    bytes
}

struct Budget<'a> {
    meter: Meter,
    cancel: &'a Cancel,
    bits: u64,
    bytes: u64,
}

impl Budget<'_> {
    #[implements("FR-877-AC-10")]
    fn step(&mut self) -> Result<(), ProductRefusal> {
        if self.cancel.poll() {
            if let Some(cause) = self.cancel.tripped() {
                return Err(ProductRefusal::Stopped(ProductStop::Cancelled(cause)));
            }
        }
        self.meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::one()))
            .map_err(|error| ProductRefusal::predicate_refused(ClauseOutcome::Incomplete(error)))
    }

    #[implements("FR-877-AC-10")]
    fn copy(&mut self, bytes: usize) -> Result<(), ProductRefusal> {
        self.step()?;
        self.meter
            .charge(
                Charge::new(ChargePoint::GraphEdge)
                    .work(Integer::from(u64::try_from(bytes).unwrap_or(u64::MAX))),
            )
            .map_err(|error| ProductRefusal::predicate_refused(ClauseOutcome::Incomplete(error)))
    }

    #[implements("FR-877-AC-10")]
    fn value(&mut self, value: &Rational) -> Result<(), ProductRefusal> {
        self.step()?;
        if value.max_part_bits() > self.bits {
            return Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                value: self.bits,
            }));
        }
        Ok(())
    }

    #[implements("FR-877-AC-10")]
    fn matrix(&mut self, rows: usize) -> Result<Vec<Vec<Rational>>, ProductRefusal> {
        self.step()?;
        let bytes = rows
            .checked_add(1)
            .and_then(|columns| rows.checked_mul(columns))
            .and_then(|cells| cells.checked_mul(std::mem::size_of::<Rational>()))
            .and_then(|bytes| u64::try_from(bytes).ok());
        if bytes.is_none_or(|bytes| bytes > self.bytes) {
            return Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: self.bytes,
            }));
        }
        Ok(vec![vec![zero(); rows + 1]; rows])
    }
}

#[derive(Clone)]
struct OptionRow {
    edges: Vec<(usize, Rational)>,
    origin: Option<(usize, ProductAction)>,
}

struct Node {
    members: Vec<usize>,
    options: Vec<OptionRow>,
    reward: Option<Rational>,
}

#[implements("FR-877-AC-13")]
fn activated(product: &ProbProduct, state: usize) -> bool {
    matches!(
        product.states[state].monitor,
        Some(MonitorState::Measure {
            phase: MeasurePhase::Active | MeasurePhase::Complete | MeasurePhase::Censored,
            ..
        })
    )
}

#[implements("FR-877-AC-8", "FR-877-AC-10")]
fn terminal(
    product: &ProbProduct,
    state: usize,
    q: &Rational,
    verdict: Option<MonitorVerdict>,
) -> Option<Rational> {
    let Some(MonitorState::Measure { phase, .. }) = product.states[state].monitor else {
        return None;
    };
    match phase {
        MeasurePhase::Complete => verdict.map(|verdict| {
            (if verdict == MonitorVerdict::Accept {
                one()
            } else {
                zero()
            })
            .sub(q)
        }),
        MeasurePhase::Censored => Some(zero().sub(q)),
        MeasurePhase::Inactive | MeasurePhase::Unactivated
            if verdict.is_some() || is_entry(&product.states[state]) =>
        {
            Some(zero())
        }
        MeasurePhase::Active if verdict.is_some() || is_entry(&product.states[state]) => {
            Some(zero().sub(q))
        }
        _ => None,
    }
}

#[implements("FR-877-AC-8", "FR-877-AC-14")]
fn expect(
    option: &OptionRow,
    values: &[Rational],
    budget: &mut Budget<'_>,
) -> Result<Rational, ProductRefusal> {
    let mut sum = zero();
    for (next, probability) in &option.edges {
        let weighted = probability.mul(&values[*next]);
        budget.value(&weighted)?;
        sum = sum.add(&weighted);
        budget.value(&sum)?;
    }
    Ok(sum)
}

#[implements("FR-877-AC-8", "FR-877-AC-14")]
fn matrix_solve(
    mut rows: Vec<Vec<Rational>>,
    budget: &mut Budget<'_>,
) -> Result<Vec<Rational>, ProductRefusal> {
    let count = rows.len();
    for column in 0..count {
        budget.step()?;
        let pivot = (column..count)
            .find(|row| !rows[*row][column].is_zero())
            .ok_or_else(|| fault("elapsed-transient-system-nonsingular"))?;
        rows.swap(column, pivot);
        let divisor = rows[column][column].clone();
        for entry in &mut rows[column][column..=count] {
            *entry = entry
                .div(&divisor)
                .ok_or_else(|| fault("elapsed-pivot-nonzero"))?;
            budget.value(entry)?;
        }
        let (before, pivot_and_after) = rows.split_at_mut(column);
        let (pivot_row, after) = pivot_and_after.split_at_mut(1);
        let pivot_row = &pivot_row[0];
        for row in before.iter_mut().chain(after.iter_mut()) {
            if row[column].is_zero() {
                continue;
            }
            let factor = row[column].clone();
            for (entry, pivot_entry) in row[column..=count]
                .iter_mut()
                .zip(&pivot_row[column..=count])
            {
                *entry = entry.sub(&factor.mul(pivot_entry));
                budget.value(entry)?;
            }
        }
    }
    Ok(rows.into_iter().map(|row| row[count].clone()).collect())
}

#[implements("FR-877-AC-14")]
fn evaluate(
    nodes: &[Node],
    policy: &[usize],
    budget: &mut Budget<'_>,
) -> Result<Vec<Rational>, ProductRefusal> {
    let adjacency: Vec<Vec<usize>> = nodes
        .iter()
        .enumerate()
        .map(|(state, node)| {
            if node.reward.is_some() {
                Vec::new()
            } else {
                node.options[policy[state]]
                    .edges
                    .iter()
                    .map(|(to, _)| *to)
                    .collect()
            }
        })
        .collect();
    let domain = (0..nodes.len()).collect();
    let mut values = vec![zero(); nodes.len()];
    for component in components(&adjacency, &domain, &mut || budget.step())?
        .into_iter()
        .rev()
    {
        budget.step()?;
        if component.len() == 1 {
            let state = component[0];
            if let Some(value) = &nodes[state].reward {
                values[state] = value.clone();
                continue;
            }
            if !adjacency[state].contains(&state) {
                values[state] = expect(&nodes[state].options[policy[state]], &values, budget)?;
                budget.value(&values[state])?;
                continue;
            }
        }
        let positions: BTreeMap<_, _> = component
            .iter()
            .enumerate()
            .map(|(index, state)| (*state, index))
            .collect();
        let size = component.len();
        let mut rows = budget.matrix(size)?;
        for (row, state) in component.iter().enumerate() {
            rows[row][row] = one();
            for (next, probability) in &nodes[*state].options[policy[*state]].edges {
                if let Some(column) = positions.get(next) {
                    rows[row][*column] = rows[row][*column].sub(probability);
                } else {
                    rows[row][size] = rows[row][size].add(&probability.mul(&values[*next]));
                }
            }
        }
        let solution = matrix_solve(rows, budget)?;
        for (state, value) in component.into_iter().zip(solution) {
            values[state] = value;
        }
    }
    Ok(values)
}

/// Quotient all nonterminal components and optimize the exact signed reward.
#[implements(
    "FR-877-AC-8",
    "FR-877-AC-13",
    "FR-877-AC-14",
    "FR-877-AC-15",
    "FR-877-AC-16",
    "FR-877-AC-18"
)]
#[implements("FR-877-AC-20", "FR-877-AC-21", "FR-877-AC-22")]
pub fn solve(
    product: &ProbProduct,
    q: &Rational,
    maximum: bool,
    analysis: Option<&Analysis>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: &WorkScope,
) -> Result<Solution, ProductRefusal> {
    let initial = product
        .initial
        .first()
        .ok_or_else(|| fault("elapsed-initial-state"))?
        .2;
    solve_at(product, initial, q, maximum, analysis, limits, cancel, work)
}

/// Preserve all numeric values while selecting a strategy from this original root.
#[allow(clippy::too_many_arguments)]
#[implements("FR-877-AC-13", "FR-877-AC-20", "FR-877-AC-21", "FR-877-AC-22")]
pub fn solve_at(
    product: &ProbProduct,
    initial: super::super::ProbStateId,
    q: &Rational,
    maximum: bool,
    analysis: Option<&Analysis>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: &WorkScope,
) -> Result<Solution, ProductRefusal> {
    if !product
        .initial
        .iter()
        .any(|(_, _, state)| *state == initial)
    {
        return Err(fault("elapsed-selected-root-is-initial"));
    }
    let evaluation =
        rows::Evaluation::of(product).map_err(|_| fault("elapsed-objective-row-kernels"))?;
    let mixed = analysis.is_some_and(|analysis| analysis.mixed)
        || evaluation.product.states.len() != product.states.len();
    let mut solution = solve_normalized(
        &evaluation.product,
        initial,
        q,
        maximum,
        analysis,
        limits,
        cancel,
        work,
        mixed,
    )?;
    if !mixed {
        return Ok(solution);
    }
    let graph = choices(&evaluation.product);
    let mut recipe = Vec::new();
    let mut reached = BTreeSet::new();
    let mut pending = VecDeque::from([initial]);
    let mut budget = Budget {
        meter: work.meter(),
        cancel,
        bits: limits.max_rational_bits,
        bytes: limits.document.storage_bytes,
    };
    while let Some(state) = pending.pop_front() {
        budget.step()?;
        if !reached.insert(state.index()) {
            continue;
        }
        if terminal(
            product,
            state.index(),
            q,
            product
                .decided
                .iter()
                .find_map(|(at, verdict)| (*at == state).then_some(*verdict)),
        )
        .is_some()
        {
            continue;
        }
        let Some(index) = solution.selected_actions[state.index()] else {
            if activated(product, state.index()) || !solution.values[state.index()].is_zero() {
                return Err(fault("elapsed-mixed-only-inactive-zero-stay"));
            }
            continue;
        };
        let choice = &graph[state.index()][index].action;
        let action = if matches!(choice, ProductAction::FreeDelays(rows) if rows.is_empty()) {
            rows::free_delays_choice(product, state, &solution.selected_actions)
                .ok_or_else(|| fault("elapsed-mixed-complete-policy"))?
        } else {
            choice.clone()
        };
        let steps = action_steps(product, state, &action)
            .ok_or_else(|| fault("elapsed-mixed-normalized-policy"))?;
        pending.extend(steps.into_iter().map(|step| step.to));
        recipe.push((state.index(), action));
    }
    recipe.sort_by_key(|(state, _)| *state);
    solution.values = evaluation.restrict(solution.values);
    solution.selected_actions = Vec::new();
    solution.recipe = recipe;
    solution.witness_states = reached;
    Ok(solution)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-877-AC-20", "FR-877-AC-21", "FR-877-AC-22")]
fn solve_normalized(
    product: &ProbProduct,
    initial: super::super::ProbStateId,
    q: &Rational,
    maximum: bool,
    analysis: Option<&Analysis>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: &WorkScope,
    expand_policy: bool,
) -> Result<Solution, ProductRefusal> {
    let mut budget = Budget {
        meter: work.meter(),
        cancel,
        bits: limits.max_rational_bits,
        bytes: limits.document.storage_bytes,
    };
    budget.step()?;
    let graph = choices(product);
    let decided: BTreeMap<_, _> = product
        .decided
        .iter()
        .map(|(state, verdict)| (state.index(), *verdict))
        .collect();
    let rewards: Vec<_> = (0..graph.len())
        .map(|state| terminal(product, state, q, decided.get(&state).copied()))
        .collect();
    for value in rewards.iter().flatten() {
        budget.value(value)?;
    }
    let domain = rewards
        .iter()
        .enumerate()
        .filter_map(|(state, reward)| reward.is_none().then_some(state))
        .collect();
    let components = mecs(&graph, domain, &mut || budget.step())?;
    let mut index = vec![usize::MAX; graph.len()];
    let mut nodes: Vec<Node> = Vec::new();
    for component in &components {
        let number = nodes.len();
        for state in component {
            index[*state] = number;
        }
        nodes.push(Node {
            members: component.clone(),
            options: Vec::new(),
            reward: None,
        });
    }
    for state in 0..graph.len() {
        if index[state] == usize::MAX {
            index[state] = nodes.len();
            nodes.push(Node {
                members: vec![state],
                options: Vec::new(),
                reward: rewards[state].clone(),
            });
        }
    }
    let zero_node = nodes.len();
    nodes.push(Node {
        members: Vec::new(),
        options: Vec::new(),
        reward: Some(zero()),
    });
    for (number, node) in nodes.iter_mut().take(zero_node).enumerate() {
        budget.step()?;
        if node.reward.is_some() {
            continue;
        }
        let members: BTreeSet<_> = node.members.iter().copied().collect();
        let component = number < components.len();
        let mut options = Vec::new();
        for state in &node.members {
            for choice in &graph[*state] {
                let inside = choice
                    .edges
                    .iter()
                    .filter(|(to, _)| component && members.contains(to))
                    .fold(zero(), |sum, (_, p)| sum.add(p));
                let escape = one().sub(&inside);
                if escape.is_zero() {
                    continue;
                }
                let mut outside = BTreeMap::<usize, Rational>::new();
                for (to, probability) in &choice.edges {
                    if component && members.contains(to) {
                        continue;
                    }
                    let probability = probability
                        .div(&escape)
                        .ok_or_else(|| fault("elapsed-exit-positive"))?;
                    budget.value(&probability)?;
                    let entry = outside.entry(index[*to]).or_insert_with(zero);
                    *entry = entry.add(&probability);
                    budget.value(entry)?;
                }
                options.push(OptionRow {
                    edges: outside.into_iter().collect(),
                    origin: Some((*state, choice.action.clone())),
                });
            }
        }
        if component && node.members.iter().all(|state| !activated(product, *state)) {
            let can_stay = if let Some(analysis) = analysis.filter(|analysis| analysis.region) {
                let keys = node
                    .members
                    .iter()
                    .map(|state| project(&product.states[*state]))
                    .collect::<Result<BTreeSet<_>, _>>()?;
                analysis.source.can_stay(&keys, &mut || budget.step())?
            } else {
                product.edges.iter().any(|edge| {
                    members.contains(&edge.from.index())
                        && members.contains(&edge.to.index())
                        && !edge.elapsed.is_zero()
                        && graph[edge.from.index()].iter().any(|choice| {
                            super::super::same_action(&choice.action, &edge.choice)
                                && choice.edges.iter().all(|(to, _)| members.contains(to))
                        })
                })
            };
            if can_stay {
                options.push(OptionRow {
                    edges: vec![(zero_node, one())],
                    origin: None,
                });
            }
        }
        if options.is_empty() {
            return Err(fault("elapsed-component-has-exit-or-admitted-stay"));
        }
        node.options = options;
    }
    let proper_graph: Vec<Vec<Choice>> = nodes
        .iter()
        .map(|node| {
            node.options
                .iter()
                .map(|option| Choice {
                    action: ProductAction::TerminalStutter,
                    edges: option.edges.clone(),
                })
                .collect()
        })
        .collect();
    let nonterminal = nodes
        .iter()
        .enumerate()
        .filter_map(|(state, node)| node.reward.is_none().then_some(state))
        .collect();
    if !mecs(&proper_graph, nonterminal, &mut || budget.step())?.is_empty() {
        return Err(fault("elapsed-quotient-all-choice-absorbing"));
    }
    let mut policy = vec![0; nodes.len()];
    let mut values = Vec::new();
    for iteration in 0..=limits.max_policy_iterations {
        if iteration == limits.max_policy_iterations {
            return Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxPolicyIterations,
                value: iteration,
            }));
        }
        values = evaluate(&nodes, &policy, &mut budget)?;
        let mut changed = false;
        for (state, node) in nodes.iter().enumerate() {
            if node.reward.is_some() {
                continue;
            }
            let mut best = values[state].clone();
            for (action, option) in node.options.iter().enumerate() {
                let candidate = expect(option, &values, &mut budget)?;
                if maximum && candidate > best || !maximum && candidate < best {
                    policy[state] = action;
                    best = candidate;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let start = initial.index();
    let mut reached = BTreeSet::from([index[start]]);
    let mut queue = VecDeque::from([index[start]]);
    let mut parent: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
    let mut active_target = None;
    while let Some(state) = queue.pop_front() {
        if nodes[state]
            .members
            .iter()
            .any(|member| activated(product, *member))
        {
            active_target = Some(state);
            break;
        }
        for (action, option) in nodes[state].options.iter().enumerate() {
            if expect(option, &values, &mut budget)? != values[state] {
                continue;
            }
            for (next, probability) in &option.edges {
                if !probability.is_zero() && reached.insert(*next) {
                    parent.insert(*next, (state, action));
                    queue.push_back(*next);
                }
            }
        }
    }
    let tight_activates = active_target.is_some();
    if maximum && values[index[start]].is_zero() {
        if let Some(mut cursor) = active_target {
            while let Some((state, action)) = parent.get(&cursor).copied() {
                policy[state] = action;
                cursor = state;
            }
        }
    }
    let mut closure = BTreeSet::new();
    let mut queue = VecDeque::from([index[start]]);
    let mut recipe = Vec::new();
    let mut witness_states = BTreeSet::new();
    let mut selected_actions = if expand_policy {
        vec![None; graph.len()]
    } else {
        Vec::new()
    };
    while let Some(state) = queue.pop_front() {
        if !closure.insert(state) {
            continue;
        }
        witness_states.extend(nodes[state].members.iter().copied());
        if nodes[state].reward.is_some() {
            continue;
        }
        let option = &nodes[state].options[policy[state]];
        if let Some(origin) = &option.origin {
            recipe.push(origin.clone());
            if expand_policy {
                route_to_exit(
                    &graph,
                    &nodes[state].members,
                    origin,
                    &mut selected_actions,
                    &mut budget,
                )?;
            }
        }
        queue.extend(
            option
                .edges
                .iter()
                .filter(|(_, p)| !p.is_zero())
                .map(|(next, _)| *next),
        );
    }
    Ok(Solution {
        initial,
        cyclic_only: analysis.is_some_and(|analysis| analysis.source.lattice),
        values: index
            .into_iter()
            .map(|state| values[state].clone())
            .collect(),
        recipe,
        witness_states,
        tight_activates,
        selected_actions,
    })
}

#[implements("FR-877-AC-21", "FR-877-AC-22")]
fn route_to_exit(
    graph: &[Vec<Choice>],
    members: &[usize],
    origin: &(usize, ProductAction),
    selected: &mut [Option<usize>],
    budget: &mut Budget<'_>,
) -> Result<(), ProductRefusal> {
    let domain: BTreeSet<_> = members.iter().copied().collect();
    let mut reverse = BTreeMap::<usize, Vec<(usize, usize)>>::new();
    for state in members {
        budget.step()?;
        for (action, choice) in graph[*state].iter().enumerate() {
            if choice.edges.iter().all(|(next, _)| domain.contains(next)) {
                for (next, mass) in &choice.edges {
                    if !mass.is_zero() {
                        reverse.entry(*next).or_default().push((*state, action));
                    }
                }
            }
        }
    }
    selected[origin.0] = Some(
        graph[origin.0]
            .iter()
            .position(|choice| super::super::same_action(&choice.action, &origin.1))
            .ok_or_else(|| fault("elapsed-exit-action-present"))?,
    );
    let mut reached = BTreeSet::from([origin.0]);
    let mut pending = VecDeque::from([origin.0]);
    while let Some(state) = pending.pop_front() {
        budget.step()?;
        for (previous, action) in reverse.get(&state).into_iter().flatten() {
            if reached.insert(*previous) {
                selected[*previous] = Some(*action);
                pending.push_back(*previous);
            }
        }
    }
    if reached != domain {
        return Err(fault("elapsed-component-routes-to-selected-exit"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact_probabilistic::ProbBuild;
    use crate::{timed_hand_models, timed_world::World};
    use filament_exact::CancelCause;
    use fsl_eval::simulation::model::TimedSystem;
    use ix_trace_rs::trace;

    fn ratio(n: i64, d: i64) -> Rational {
        Rational::new(n.into(), d.into()).expect("positive denominator")
    }

    fn fixture(form: &str) -> World {
        timed_hand_models::skew(&timed_hand_models::every(
            "Probe",
            &format!(
                "quantile 0.5 of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) {form}"
            ),
        ))
    }

    fn built(
        world: &World,
        cancel: &Cancel,
    ) -> (ProbProduct, Option<Analysis>, ExactProbLimits, WorkScope) {
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Probe");
        let timed = TimedSystem::for_subject(&system, &claim.subject()).expect("named dense time");
        let mut limits = ExactProbLimits::default();
        limits.model.limits.max_states = 16_384;
        limits.model.limits.max_transitions = 131_072;
        limits.document.storage_bytes = 256 << 20;
        let work = WorkScope::new(system.meter_limits());
        let (built, analysis) = super::super::build(
            &system,
            timed,
            claim,
            &limits,
            cancel,
            true,
            crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        )
        .expect("the actual producer regions close");
        let ProbBuild::Built(product) = built else {
            panic!("complete product")
        };
        (product, analysis, limits, work)
    }

    #[trace("FR-877-AC-14")]
    #[test]
    fn signed_transient_pair_preserves_both_exact_values() {
        let world = fixture("<= 1 ms");
        let cancel = Cancel::new();
        let work = WorkScope::new(world.system().meter_limits());
        let limits = ExactProbLimits::default();
        let mut budget = Budget {
            meter: work.meter(),
            cancel: &cancel,
            bits: limits.max_rational_bits,
            bytes: limits.document.storage_bytes,
        };
        // A exits to reward +1/2 or visits B, each with probability 1/2.
        // B exits to reward -1/2 or visits A, each with probability 1/2.
        // Thus A - B/2 = 1/4 and B - A/2 = -1/4.
        let rows = vec![
            vec![one(), ratio(-1, 2), ratio(1, 4)],
            vec![ratio(-1, 2), one(), ratio(-1, 4)],
        ];
        assert_eq!(
            matrix_solve(rows, &mut budget).expect("the transient chain has unique values"),
            vec![ratio(1, 6), ratio(-1, 6)]
        );
    }

    #[trace("FR-877-AC-7")]
    #[test]
    fn producer_skew_derives_all_six_raw_cdf_extrema() {
        let half = ratio(1, 2);
        for (form, lower, upper) in [
            ("<= 1 ms", zero(), half.clone()),
            ("<= 1.5 ms", half.clone(), one()),
            (">= 1.5 ms", zero(), half.clone()),
        ] {
            let world = fixture(form);
            let cancel = Cancel::new();
            let (product, analysis, limits, work) = built(&world, &cancel);
            assert!(
                product.decided.iter().all(|(at, _)| matches!(
                    product.states[at.index()].monitor,
                    Some(MonitorState::Measure {
                        phase: MeasurePhase::Complete,
                        ..
                    })
                )),
                "every terminal in this hand subject activates and completes"
            );
            let start = product.initial[0].2.index();
            for (maximum, expected) in [(false, lower), (true, upper)] {
                let solution = solve(
                    &product,
                    &half,
                    maximum,
                    analysis.as_ref(),
                    &limits,
                    &cancel,
                    &work,
                )
                .expect("the exact producer solver prices either objective");
                // Every proper policy has activation mass 1 on this acyclic
                // subject, so undoing the legitimate q=.5 shift gives its CDF.
                assert_eq!(
                    solution.values[start].add(&half),
                    expected,
                    "{form}, maximum={maximum}"
                );
            }
        }
    }

    #[trace("FR-877-AC-9", "FR-877-AC-10")]
    #[test]
    fn finite_paths_reserves_working_storage_before_materializing_a_tree() {
        let world = fixture("<= 1 ms");
        let cancel = Cancel::new();
        let (product, analysis, mut limits, work) = built(&world, &cancel);
        let solution = solve(
            &product,
            &ratio(1, 2),
            false,
            analysis.as_ref(),
            &limits,
            &cancel,
            &work,
        )
        .expect("the hand minimum refutes");
        let honest = solution
            .finite_paths(&product, &limits, &cancel, &work)
            .expect("the full tree fits")
            .expect("acyclic selected policy");
        assert_eq!(honest.paths.len(), 2);
        assert_eq!(
            honest
                .paths
                .iter()
                .fold(zero(), |mass, path| mass.add(&path.probability)),
            one()
        );
        limits.document.storage_bytes = 1;
        assert!(matches!(
            solution.finite_paths(&product, &limits, &cancel, &work),
            Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: 1
            }))
        ));
        // The graph/solution were constructed before this deliberately smaller
        // evidence allowance, so the failure belongs to finite extraction.
    }

    #[trace("FR-877-AC-10")]
    #[test]
    fn finite_paths_preserves_cancellation_and_work_limits() {
        let world = fixture("<= 1 ms");
        let cancel = Cancel::new();
        let (product, analysis, limits, work) = built(&world, &cancel);
        let solution = solve(
            &product,
            &ratio(1, 2),
            false,
            analysis.as_ref(),
            &limits,
            &cancel,
            &work,
        )
        .expect("the hand minimum refutes");
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            solution.finite_paths(&product, &limits, &cancel, &work),
            Err(ProductRefusal::Stopped(ProductStop::Cancelled(
                CancelCause::Requested
            )))
        ));
        let mut meter_limits = world.system().meter_limits();
        meter_limits.work_units = 1;
        let work = WorkScope::new(meter_limits);
        assert!(matches!(
            solution.finite_paths(&product, &limits, &Cancel::new(), &work),
            Err(ProductRefusal::PredicateRefused(outcome))
                if matches!(outcome.as_ref(), ClauseOutcome::Incomplete(_))
        ));
    }
}
