// SPDX-License-Identifier: AGPL-3.0-or-later
//! Signed terminal values on the producer's proper maximal-component quotient.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::{Cancel, Charge, ChargePoint, Integer, Meter, Rational, WorkScope};
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_replay::ModelCheckLimit;
use ix_trace_rs::implements;

use super::super::{
    ExactProbLimits, MeasurePhase, MonitorState, MonitorVerdict, ProbProduct, ProductAction,
    ProductRefusal, ProductStop,
};
use super::{choices, components, fault, is_entry, mecs, one, project, zero, Analysis, Choice};

/// Exact values and a finite quotient recipe, expressed in original indices.
pub(crate) struct Solution {
    cyclic_only: bool,
    pub(crate) values: Vec<Rational>,
    pub(crate) recipe: Vec<(usize, ProductAction)>,
    pub(crate) witness_states: BTreeSet<usize>,
    pub(crate) tight_activates: bool,
}

impl Solution {
    /// All leaves of an acyclic selected strategy, including nonviolating draws.
    #[implements("FR-877-AC-9")]
    pub(crate) fn finite_paths(
        &self,
        product: &ProbProduct,
        limits: &ExactProbLimits,
        cancel: &Cancel,
        work: &WorkScope,
    ) -> Result<Option<super::super::super::ProducedWitness>, ProductRefusal> {
        if self.cyclic_only {
            return Ok(None);
        }
        use super::super::super::{ProbStateId, ProducedPath, ProducedStep, ProducedWitness};
        let mut budget = Budget {
            meter: work.meter(),
            cancel,
            bits: limits.max_rational_bits,
            bytes: limits.document.storage_bytes,
        };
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
        for state in &self.witness_states {
            if terminal.contains(state) {
                continue;
            }
            let Some(action) = selected.get(state) else {
                return Ok(None);
            };
            adjacency[*state] = product
                .outgoing(ProbStateId(*state))
                .iter()
                .filter(|edge| {
                    !edge.probability.is_zero() && super::super::same_action(&edge.choice, action)
                })
                .map(|edge| edge.to.index())
                .collect();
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
        let start = product
            .initial
            .first()
            .ok_or_else(|| fault("elapsed-witness-initial"))?
            .2
            .index();
        let mut queue = vec![(start, Vec::<ProducedStep>::new(), one())];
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
                paths.push(ProducedPath { steps, probability });
                continue;
            }
            let action = selected
                .get(&state)
                .ok_or_else(|| fault("elapsed-complete-path-choice"))?;
            for edge in product.outgoing(ProbStateId(state)).iter().filter(|edge| {
                !edge.probability.is_zero() && super::super::same_action(&edge.choice, action)
            }) {
                let mut path = steps.clone();
                path.push(ProducedStep {
                    action: edge.choice.clone(),
                    draw: edge.draw.clone(),
                    probability: edge.probability.clone(),
                    elapsed: edge.elapsed.clone(),
                    to: edge.to,
                    rewards: edge.rewards.clone(),
                });
                let mass = probability.mul(&edge.probability);
                budget.value(&mass)?;
                queue.push((edge.to.index(), path, mass));
            }
        }
        Ok(Some(ProducedWitness {
            entries: self
                .recipe
                .iter()
                .map(|(state, action)| (ProbStateId(*state), action.clone()))
                .collect(),
            paths,
        }))
    }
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
        if let Some(cause) = self.cancel.tripped() {
            return Err(ProductRefusal::Stopped(ProductStop::Cancelled(cause)));
        }
        self.meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::one()))
            .map_err(|error| ProductRefusal::PredicateRefused(ClauseOutcome::Incomplete(error)))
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
        for entry in column..=count {
            rows[column][entry] = rows[column][entry]
                .div(&divisor)
                .ok_or_else(|| fault("elapsed-pivot-nonzero"))?;
            budget.value(&rows[column][entry])?;
        }
        for row in 0..count {
            if row == column || rows[row][column].is_zero() {
                continue;
            }
            let factor = rows[row][column].clone();
            for entry in column..=count {
                rows[row][entry] = rows[row][entry].sub(&factor.mul(&rows[column][entry]));
                budget.value(&rows[row][entry])?;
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
pub(crate) fn solve(
    product: &ProbProduct,
    q: &Rational,
    maximum: bool,
    analysis: Option<&Analysis>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: &WorkScope,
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
    for number in 0..zero_node {
        budget.step()?;
        if nodes[number].reward.is_some() {
            continue;
        }
        let members: BTreeSet<_> = nodes[number].members.iter().copied().collect();
        let component = number < components.len();
        let mut options = Vec::new();
        for state in &nodes[number].members {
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
        if component
            && nodes[number]
                .members
                .iter()
                .all(|state| !activated(product, *state))
        {
            let can_stay = if let Some(analysis) = analysis.filter(|analysis| analysis.region) {
                let keys = nodes[number]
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
        nodes[number].options = options;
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
    let start = product
        .initial
        .first()
        .ok_or_else(|| fault("elapsed-initial-state"))?
        .2
        .index();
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
        cyclic_only: analysis.is_some_and(|analysis| analysis.source.lattice),
        values: index
            .into_iter()
            .map(|state| values[state].clone())
            .collect(),
        recipe,
        witness_states,
        tight_activates,
    })
}
