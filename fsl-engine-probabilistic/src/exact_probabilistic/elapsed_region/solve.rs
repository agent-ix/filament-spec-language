// SPDX-License-Identifier: AGPL-3.0-or-later
//! Signed terminal values on the producer's proper maximal-component quotient.

use crate::exact_probabilistic::Q;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::exact_probabilistic::item::ItemExec;
use crate::exact_probabilistic::unbounded::{solve_sparse, Dense, SparseSystem, UnboundedError};
use filament_exact::{Identifier, Rational, Value};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::implements;

use crate::exact_probabilistic::{action_steps, rows};

use super::super::{
    ExactProbLimits, MeasurePhase, MonitorState, MonitorVerdict, ProbProduct, ProductAction,
    ProductRefusal, ProductStop,
};
use super::{choices, components, fault, is_entry, mecs, project, Analysis, Choice};

/// Exact values and a finite quotient recipe, expressed in original indices.
pub struct Solution {
    /// Original product root whose strategy and activation reachability were selected.
    pub initial: super::super::ProbStateId,
    cyclic_only: bool,
    pub values: Vec<Q>,
    pub recipe: Vec<(usize, ProductAction)>,
    pub witness_states: BTreeSet<usize>,
    pub tight_activates: bool,
    /// The solved maximum is zero and no initial state can activate through
    /// positive support of tight choices in the original free-delay graph.
    pub strict_zero_covered: bool,
    selected_actions: Vec<Option<usize>>,
}

impl Solution {
    /// All leaves of an acyclic selected strategy, including nonviolating draws.
    #[implements("FR-877-AC-9", "FR-877-AC-10", "FR-877-AC-22")]
    pub fn finite_paths(
        &self,
        product: &ProbProduct,
        limits: &ExactProbLimits,
        item: &ItemExec<'_>,
    ) -> Result<Option<super::super::super::ProducedWitness>, ProductRefusal> {
        use super::super::super::{ProbStateId, ProducedPath, ProducedStep, ProducedWitness};
        let mut budget = Budget {
            item,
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
        storage.items::<Q>(self.values.len())?;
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
                edge.draw.as_deref().map(Vec::as_slice),
                &edge.probability,
                &edge.elapsed,
                &edge.rewards,
                item,
            )?)?;
            if let Some(identity) = &edge.action {
                storage.reserve(identity_storage(identity, item)?)?;
            }
        }
        storage.items::<(usize, ProductAction)>(self.recipe.len())?;
        for (_, action) in &self.recipe {
            budget.step()?;
            let Some(bytes) = action_storage(action, item)? else {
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
                    edge.draw.as_deref().map(Vec::as_slice),
                    &edge.probability,
                    &edge.elapsed,
                    &edge.rewards,
                    item,
                )?)?;
                budget.step()?;
            }
            let Some(steps) = action_steps(product, ProbStateId(*state), action, item)
                .map_err(|error| super::witness_refusal(error, "elapsed-finite-action-steps"))?
            else {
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
        type Frame = (usize, Vec<ProducedStep>, Q);
        storage.items::<Frame>(1)?;
        storage.reserve(rational_bound_bytes(1))?;
        let mut queue = Vec::new();
        queue
            .try_reserve_exact(1)
            .map_err(|_| allocation_refusal())?;
        queue.push((start, Vec::<ProducedStep>::new(), item.one()?));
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
                    edge.draw.as_deref().map(Vec::as_slice),
                    &edge.probability,
                    &edge.elapsed,
                    &edge.rewards,
                    item,
                )?;
                for step in &steps {
                    budget.step()?;
                    bytes = bytes.saturating_add(step_storage(
                        &step.action,
                        step.draw.as_deref().map(Vec::as_slice),
                        &step.probability,
                        &step.elapsed,
                        &step.rewards,
                        item,
                    )?);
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
                let mass = item.mul(&probability, &edge.probability)?;
                budget.value(&mass)?;
                let mut path = Vec::new();
                path.try_reserve_exact(steps.len().saturating_add(1))
                    .map_err(|_| allocation_refusal())?;
                for step in &steps {
                    budget.copy()?;
                    path.push(step.clone());
                }
                budget.copy()?;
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
            let bytes = action_storage(action, item)?
                .ok_or_else(|| fault("elapsed-finite-action-storage"))?;
            storage.reserve(bytes)?;
            budget.copy()?;
            entries.push((ProbStateId(*state), action.clone()));
        }
        Ok(Some(ProducedWitness { entries, paths }))
    }

    /// Validate the exact transformed payoff of the full finite path tree.
    /// A path set whose distinct draws share a product-key walk is left to
    /// the witness checker, which can price the canonicalized walk itself.
    #[implements("FR-877-AC-9", "FR-877-AC-13", "FR-203-AC-42")]
    pub fn finite_refutes(
        &self,
        product: &ProbProduct,
        produced: &super::super::super::ProducedWitness,
        q: &Rational,
        maximum: bool,
        limits: &ExactProbLimits,
        item: &ItemExec<'_>,
    ) -> Result<bool, ProductRefusal> {
        let mut budget = Budget {
            item,
            bits: limits.max_rational_bits,
            bytes: limits.document.storage_bytes,
        };
        let mut mass = item.zero()?;
        let mut activation = item.zero()?;
        let mut signed = item.zero()?;
        let mut steps = 0_usize;
        for path in &produced.paths {
            budget.poll()?;
            steps = steps.saturating_add(path.steps.len());
            if steps > limits.model.limits.max_transitions
                || path.probability.is_zero()
                || path.probability.numerator().is_negative()
            {
                return Ok(false);
            }
            let last = path.steps.last().map_or(self.initial, |step| step.to);
            let verdict = product
                .decided
                .binary_search_by_key(&last.index(), |(state, _)| state.index())
                .ok()
                .map(|at| product.decided[at].1);
            let Some(value) = terminal(product, last.index(), q, verdict, item)? else {
                return Ok(false);
            };
            mass = item.add(&mass, &path.probability)?;
            budget.value(&mass)?;
            if activated(product, last.index()) {
                activation = item.add(&activation, &path.probability)?;
                budget.value(&activation)?;
            }
            let weighted = item.mul(&path.probability, &value)?;
            budget.value(&weighted)?;
            signed = item.add(&signed, &weighted)?;
            budget.value(&signed)?;
        }
        let negative = signed.numerator().is_negative();
        let misses = if maximum { !negative } else { negative };
        if mass != item.one()?
            || activation.is_zero()
            || self.values.get(self.initial.index()) != Some(&signed)
            || !misses
        {
            return Ok(false);
        }

        let mut storage = PathStorage {
            used: 0,
            limit: budget.bytes,
        };
        storage.items::<&super::super::super::ProducedPath>(produced.paths.len())?;
        let _lease = item.kernel(item.storage().reserve(storage.used))?;
        let mut ordered = Vec::new();
        ordered
            .try_reserve_exact(produced.paths.len())
            .map_err(|_| allocation_refusal())?;
        ordered.extend(&produced.paths);
        ordered.sort_unstable_by(|left, right| {
            left.steps
                .iter()
                .map(|step| step.to.index())
                .cmp(right.steps.iter().map(|step| step.to.index()))
        });
        for pair in ordered.windows(2) {
            budget.poll()?;
            if pair[0]
                .steps
                .iter()
                .map(|step| step.to)
                .eq(pair[1].steps.iter().map(|step| step.to))
            {
                return Ok(false);
            }
        }
        Ok(true)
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
    ProductRefusal::expansion(fsl_eval::simulation::ExpansionFailure::fault(
        filament_semantic_value::catalog::CatalogCode::new(
            "resource_exhausted",
            "allocation-failed",
        ),
    ))
}

#[implements("FR-877-AC-10")]
pub(super) fn rational_bound_bytes(bits: u64) -> usize {
    usize::try_from(bits.div_ceil(64).saturating_mul(16)).unwrap_or(usize::MAX)
}

#[implements("FR-877-AC-10")]
fn action_storage(
    action: &ProductAction,
    item: &ItemExec<'_>,
) -> Result<Option<usize>, ProductRefusal> {
    if let ProductAction::FreeDelays(rows) = action {
        let mut bytes = std::mem::size_of_val(rows.as_slice());
        for row in rows.iter() {
            bytes = bytes
                .saturating_add(std::mem::size_of_val(row.given.as_slice()))
                .saturating_add(std::mem::size_of_val(row.free.as_slice()));
            for (identity, _) in &row.given {
                bytes = bytes.saturating_add(identity_storage(identity, item)?);
            }
            for (identity, _) in &row.free {
                bytes = bytes.saturating_add(identity_storage(identity, item)?);
            }
        }
        return Ok(Some(bytes));
    }
    let identity = match action {
        ProductAction::Identity(identity) | ProductAction::WorkloadResolve { identity, .. } => {
            identity
        }
        ProductAction::TerminalStutter
        | ProductAction::UnitDelay
        | ProductAction::EnterIdleTail => return Ok(Some(0)),
        _ => return Ok(None),
    };
    Ok(Some(identity_storage(identity, item)?))
}

#[implements("FR-877-AC-10")]
pub(super) fn identity_storage(
    identity: &fsl_eval::simulation::model::ScheduledIdentity,
    item: &ItemExec<'_>,
) -> Result<usize, ProductRefusal> {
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
        bytes = bytes.saturating_add(value_storage(value, item)?);
    }
    Ok(bytes)
}

/// The bytes `value` retains, measured under the item's bounds.
#[implements("FR-877-AC-10")]
fn value_storage(value: &Value, item: &ItemExec<'_>) -> Result<usize, ProductRefusal> {
    Ok(item.kernel(value.checked_retained_bytes(item.bounds()))?)
}

#[implements("FR-877-AC-10")]
fn step_storage(
    action: &ProductAction,
    draw: Option<&[Value]>,
    probability: &Rational,
    elapsed: &Rational,
    rewards: &[(Identifier, Value)],
    item: &ItemExec<'_>,
) -> Result<usize, ProductRefusal> {
    let mut bytes = std::mem::size_of::<super::super::super::ProducedStep>()
        .saturating_add(action_storage(action, item)?.unwrap_or(usize::MAX))
        .saturating_add(rational_bound_bytes(probability.max_part_bits()))
        .saturating_add(rational_bound_bytes(elapsed.max_part_bits()))
        .saturating_add(std::mem::size_of_val(rewards));
    for value in draw.into_iter().flatten() {
        bytes = bytes.saturating_add(value_storage(value, item)?);
    }
    for (name, value) in rewards {
        bytes = bytes
            .saturating_add(name.as_str().len())
            .saturating_add(value_storage(value, item)?);
    }
    Ok(bytes)
}

struct Budget<'a, 'i> {
    item: &'a ItemExec<'i>,
    bits: u64,
    bytes: u64,
}

impl Budget<'_, '_> {
    #[implements("FR-877-AC-10")]
    fn step(&mut self) -> Result<(), ProductRefusal> {
        self.item
            .visit()
            .map_err(|record| ProductRefusal::Stopped(ProductStop::Record(record)))
    }

    #[implements("FR-877-AC-10")]
    fn poll(&mut self) -> Result<(), ProductRefusal> {
        self.item
            .poll()
            .map_err(|record| ProductRefusal::Stopped(ProductStop::Record(record)))
    }

    #[implements("FR-877-AC-10")]
    fn copy(&mut self) -> Result<(), ProductRefusal> {
        self.poll()
    }

    #[implements("FR-877-AC-10")]
    fn value(&mut self, value: &Rational) -> Result<(), ProductRefusal> {
        self.poll()?;
        if value.max_part_bits() > self.bits {
            return Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                value: self.bits,
            }));
        }
        Ok(())
    }

    #[implements("FR-877-AC-10")]
    fn solve_refusal(&self, error: UnboundedError) -> ProductRefusal {
        match error {
            UnboundedError::MaxWorkingBytes => ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: self.bytes,
            }),
            UnboundedError::MaxRationalBits => ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                value: self.bits,
            }),
            UnboundedError::Stopped(record) => {
                ProductRefusal::Stopped(ProductStop::Record(record.0))
            }
            _ => fault("elapsed-transient-system-nonsingular"),
        }
    }
}

#[derive(Clone)]
struct OptionRow {
    edges: Vec<(usize, Q)>,
    origin: Option<(usize, ProductAction)>,
}

struct Node {
    members: Vec<usize>,
    options: Vec<OptionRow>,
    reward: Option<Q>,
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
    item: &ItemExec<'_>,
) -> Result<Option<Q>, ProductRefusal> {
    let Some(MonitorState::Measure { phase, .. }) = product.states[state].monitor else {
        return Ok(None);
    };
    Ok(match phase {
        MeasurePhase::Complete => match verdict {
            Some(verdict) => {
                let reward = if verdict == MonitorVerdict::Accept {
                    item.one()?
                } else {
                    item.zero()?
                };
                Some(item.sub(&reward, q)?)
            }
            None => None,
        },
        MeasurePhase::Censored => Some(item.neg(q)?),
        MeasurePhase::Inactive | MeasurePhase::Unactivated
            if verdict.is_some() || is_entry(&product.states[state]) =>
        {
            Some(item.zero()?)
        }
        MeasurePhase::Active if verdict.is_some() || is_entry(&product.states[state]) => {
            Some(item.neg(q)?)
        }
        _ => None,
    })
}

#[implements("FR-877-AC-8", "FR-877-AC-14")]
fn expect<'v>(
    edges: &[(usize, Q)],
    value: impl Fn(usize) -> &'v Q,
    budget: &mut Budget<'_, '_>,
) -> Result<Q, ProductRefusal> {
    let item = budget.item;
    let mut sum = item.zero()?;
    for (next, probability) in edges {
        let weighted = item.mul(probability, value(*next))?;
        budget.value(&weighted)?;
        sum = item.add(&sum, &weighted)?;
        budget.value(&sum)?;
    }
    Ok(sum)
}

/// Check the original rows from every initial, including negative-valued
/// roots. Quotient membership alone does not establish this coverage.
#[implements("FR-877-AC-11", "FR-877-AC-13", "FR-203-AC-42")]
fn tight_initials_inactive(
    product: &ProbProduct,
    graph: &[Vec<Choice>],
    rewards: &[Option<Q>],
    (quotient, values): (&[usize], &[Q]),
    budget: &mut Budget<'_, '_>,
) -> Result<bool, ProductRefusal> {
    let item = budget.item;
    let mut storage = PathStorage {
        used: 0,
        limit: budget.bytes,
    };
    storage.items::<bool>(graph.len())?;
    storage.items::<usize>(graph.len())?;
    let _lease = item.kernel(item.storage().reserve(storage.used))?;
    let mut visited = Vec::new();
    let mut pending = Vec::new();
    visited
        .try_reserve_exact(graph.len())
        .map_err(|_| allocation_refusal())?;
    pending
        .try_reserve_exact(graph.len())
        .map_err(|_| allocation_refusal())?;
    visited.resize(graph.len(), false);
    for (_, _, initial) in &product.initial {
        budget.poll()?;
        if !visited[initial.index()] {
            visited[initial.index()] = true;
            pending.push(initial.index());
        }
    }
    while let Some(state) = pending.pop() {
        budget.poll()?;
        if activated(product, state) {
            return Ok(false);
        }
        if rewards[state].is_some() {
            continue;
        }
        for choice in &graph[state] {
            budget.poll()?;
            let expected = expect(&choice.edges, |next| &values[quotient[next]], budget)?;
            if expected == values[quotient[state]] {
                for (next, probability) in &choice.edges {
                    budget.poll()?;
                    if !probability.is_zero() && !visited[*next] {
                        visited[*next] = true;
                        pending.push(*next);
                    }
                }
            }
        }
    }
    Ok(true)
}

#[implements("FR-877-AC-8", "FR-877-AC-14", "FR-198-AC-3", "FR-203-AC-28")]
fn evaluate(
    nodes: &[Node],
    policy: &[usize],
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<Q>, ProductRefusal> {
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
    let item = budget.item;
    let one = item.one()?;
    let domain = (0..nodes.len()).collect();
    let mut values = vec![item.zero()?; nodes.len()];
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
                values[state] = expect(
                    &nodes[state].options[policy[state]].edges,
                    |next| &values[next],
                    budget,
                )?;
                budget.value(&values[state])?;
                continue;
            }
        }
        let positions: BTreeMap<_, _> = component
            .iter()
            .enumerate()
            .map(|(index, state)| (*state, index))
            .collect();
        let dense = Dense {
            max_bytes: budget.bytes,
            max_rational_bits: budget.bits,
        };
        let mut rows = SparseSystem::new(component.len(), dense, item)
            .map_err(|error| budget.solve_refusal(error))?;
        for (row, state) in component.iter().enumerate() {
            budget.step()?;
            rows.update(row, row, &one, false, None, item)
                .map_err(|error| budget.solve_refusal(error))?;
            for (next, probability) in &nodes[*state].options[policy[*state]].edges {
                budget.poll()?;
                if let Some(column) = positions.get(next) {
                    rows.update(row, *column, probability, true, None, item)
                        .map_err(|error| budget.solve_refusal(error))?;
                } else {
                    let weighted = item.mul(probability, &values[*next])?;
                    rows.add_rhs(row, &weighted, item)
                        .map_err(|error| budget.solve_refusal(error))?;
                }
            }
        }
        let solution = solve_sparse(rows, item).map_err(|error| budget.solve_refusal(error))?;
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
    item: &ItemExec<'_>,
) -> Result<Solution, ProductRefusal> {
    let initial = product
        .initial
        .first()
        .ok_or_else(|| fault("elapsed-initial-state"))?
        .2;
    solve_at(product, initial, q, maximum, analysis, limits, item)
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
    item: &ItemExec<'_>,
) -> Result<Solution, ProductRefusal> {
    if !product
        .initial
        .iter()
        .any(|(_, _, state)| *state == initial)
    {
        return Err(fault("elapsed-selected-root-is-initial"));
    }
    let evaluation = rows::Evaluation::of(product, item)
        .map_err(|error| super::rows_refusal(error, "elapsed-objective-row-kernels"))?;
    let mixed = analysis.is_some_and(|analysis| analysis.mixed)
        || evaluation.product.states.len() != product.states.len();
    let mut solution = solve_normalized(
        &evaluation.product,
        initial,
        q,
        maximum,
        analysis,
        limits,
        item,
        mixed,
    )?;
    if !mixed {
        return Ok(solution);
    }
    let graph = choices(&evaluation.product, item)?;
    let mut recipe = Vec::new();
    let mut reached = BTreeSet::new();
    let mut pending = VecDeque::from([initial]);
    let mut budget = Budget {
        item,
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
            item,
        )?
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
            rows::free_delays_choice(product, state, &solution.selected_actions, item)?
                .ok_or_else(|| fault("elapsed-mixed-complete-policy"))?
        } else {
            choice.clone()
        };
        let steps = action_steps(product, state, &action, item)
            .map_err(|error| super::witness_refusal(error, "elapsed-mixed-normalized-policy"))?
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
#[implements("FR-877-AC-11", "FR-203-AC-42")]
fn solve_normalized(
    product: &ProbProduct,
    initial: super::super::ProbStateId,
    q: &Rational,
    maximum: bool,
    analysis: Option<&Analysis>,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
    expand_policy: bool,
) -> Result<Solution, ProductRefusal> {
    let mut budget = Budget {
        item,
        bits: limits.max_rational_bits,
        bytes: limits.document.storage_bytes,
    };
    budget.step()?;
    let graph = choices(product, item)?;
    let decided: BTreeMap<_, _> = product
        .decided
        .iter()
        .map(|(state, verdict)| (state.index(), *verdict))
        .collect();
    let zero = item.zero()?;
    let one = item.one()?;
    let rewards: Vec<Option<Q>> = (0..graph.len())
        .map(|state| terminal(product, state, q, decided.get(&state).copied(), item))
        .collect::<Result<_, _>>()?;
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
        reward: Some(zero.clone()),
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
                let mut inside = zero.clone();
                for (_, p) in choice
                    .edges
                    .iter()
                    .filter(|(to, _)| component && members.contains(to))
                {
                    inside = item.add(&inside, p)?;
                }
                let escape = item.sub(&one, &inside)?;
                if escape.is_zero() {
                    continue;
                }
                let mut outside = BTreeMap::<usize, Q>::new();
                for (to, probability) in &choice.edges {
                    if component && members.contains(to) {
                        continue;
                    }
                    let probability = item
                        .div(probability, &escape)?
                        .ok_or_else(|| fault("elapsed-exit-positive"))?;
                    budget.value(&probability)?;
                    let entry = outside.entry(index[*to]).or_insert_with(|| zero.clone());
                    let sum = item.add(entry, &probability)?;
                    *entry = sum;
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
                    edges: vec![(zero_node, one.clone())],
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
                let candidate = expect(&option.edges, |next| &values[next], &mut budget)?;
                let better = if maximum {
                    item.gt(&candidate, &best)?
                } else {
                    item.lt(&candidate, &best)?
                };
                if better {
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
    let strict_zero_covered = maximum
        && !item.evidence_mode().is_checked()
        && !expand_policy
        && analysis.is_some_and(|analysis| !analysis.source.lattice)
        && product
            .initial
            .first()
            .is_some_and(|(_, _, first)| *first == initial)
        && product
            .initial
            .iter()
            .any(|(_, _, root)| values[index[root.index()]].is_zero())
        && product.initial.iter().all(|(_, _, root)| {
            let value = &values[index[root.index()]];
            value.is_zero() || value.numerator().is_negative()
        })
        && tight_initials_inactive(product, &graph, &rewards, (&index, &values), &mut budget)?;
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
            if expect(&option.edges, |next| &values[next], &mut budget)? != values[state] {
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
        strict_zero_covered,
        selected_actions,
    })
}

#[implements("FR-877-AC-21", "FR-877-AC-22")]
fn route_to_exit(
    graph: &[Vec<Choice>],
    members: &[usize],
    origin: &(usize, ProductAction),
    selected: &mut [Option<usize>],
    budget: &mut Budget<'_, '_>,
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

#[cfg(feature = "test-support")]
pub(super) fn run_scenario<
    'model,
    S: crate::exact_probabilistic::private_scenarios::Scenario<'model>,
>(
    name: &str,
    scenario: &mut S,
) -> bool {
    tests::run_scenario(name, scenario)
}

#[cfg(any(test, feature = "test-support"))]
#[path = "solve_tests.rs"]
mod tests;
