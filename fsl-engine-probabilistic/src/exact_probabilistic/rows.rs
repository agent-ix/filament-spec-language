// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204's row-factored operator at a `FreeDelays` state.
//!
//! The digital product builds, at a state where given-delay and free-delay
//! identities race together, one row choice per drawn given vector `g` and
//! free assignment `a`, its edges carrying `P(g)` times the race's mass
//! (FR-196). The semantic actions are the functions from rows to row choices,
//! and FR-204 decides the state by
//! `Σ_g P(g) · opt_a Q(g, a)`, never by enumerating the functions.
//!
//! The evaluators (FR-197, FR-198) realize that operator by evaluating an
//! [`Evaluation`] of the product: each row of a `FreeDelays` state becomes
//! one evaluation node after the product's states, the state moves to row
//! `g`'s node with probability `P(g)`, and the node chooses among the row's
//! choices with their edges scaled by `1 / P(g)`. The node's value is
//! `opt_a Q(g, a)`, so the state's value is the row-factored operator, and a
//! graph precomputation reads the state's support as the union of its rows'
//! supports. The nodes exist only inside the evaluators: the product, its
//! keys and its transition count are unchanged.

use crate::exact_probabilistic::Q;
use std::borrow::Cow;

use fsl_replay_base::product_action::copy_identity;
use ix_trace_rs::implements;

use super::item::{is_positive, Fail, ItemExec};
use super::{
    ActionChoice, FreeDelayRow, ProbEdge, ProbProduct, ProbStateId, ProductAction, SchedulerChoice,
};

/// Why the product's `FreeDelays` edges do not evaluate as rows.
#[derive(Debug)]
pub(super) enum RowsError {
    /// The edges do not form rows: a row-choice edge with a body without
    /// exactly one row, a repeated row, or row choices of one row with
    /// different given-vector masses.
    Malformed,
    /// The item stopped or refused an exact operation.
    Failed(Fail),
}

impl From<Fail> for RowsError {
    fn from(fail: Fail) -> Self {
        Self::Failed(fail)
    }
}

/// One row of a `FreeDelays` state: its row choices in canonical order, each
/// its body and its edges.
type Row<'p> = Vec<(&'p FreeDelayRow, Vec<&'p ProbEdge>)>;

/// The rows of the `FreeDelays` state whose edges are `edges`, in canonical
/// order; `None` when the state is not a `FreeDelays` state.
#[implements("FR-204-AC-9", "FR-877-AC-21")]
fn rows_of<'p>(
    edges: &'p [ProbEdge],
    item: &ItemExec<'_>,
) -> Result<Option<Vec<Row<'p>>>, RowsError> {
    item.poll()
        .map_err(|record| RowsError::Failed(Fail::Stopped(record)))?;
    let mut rows: Vec<Row<'_>> = Vec::new();
    for edge in edges {
        item.poll()
            .map_err(|record| RowsError::Failed(Fail::Stopped(record)))?;
        let Some(body) = row_choice(edge)? else {
            continue;
        };
        let same_choice = rows
            .last()
            .and_then(|row| row.last())
            .is_some_and(|(last, _)| *last == body);
        if same_choice {
            if let Some((_, choice_edges)) = rows.last_mut().and_then(|row| row.last_mut()) {
                choice_edges.push(edge);
            }
            continue;
        }
        let same_row = rows
            .last()
            .and_then(|row| row.first())
            .is_some_and(|(first, _)| first.given == body.given);
        if same_row {
            if let Some(row) = rows.last_mut() {
                row.push((body, vec![edge]));
            }
            continue;
        }
        for row in &rows {
            item.poll()
                .map_err(|record| RowsError::Failed(Fail::Stopped(record)))?;
            if row
                .first()
                .is_some_and(|(first, _)| first.given == body.given)
            {
                return Err(RowsError::Malformed);
            }
        }
        rows.push(vec![(body, vec![edge])]);
    }
    Ok((!rows.is_empty()).then_some(rows))
}

/// Whether the state has unexpanded row choices, possibly beside ordinary
/// source-control or objective-tail choices.
#[implements("FR-877-AC-21")]
pub(super) fn has_rows(
    product: &ProbProduct,
    state: ProbStateId,
    item: &ItemExec<'_>,
) -> Result<bool, Fail> {
    for edge in product.outgoing(state) {
        item.poll().map_err(Fail::Stopped)?;
        if matches!(&edge.choice, ProductAction::FreeDelays(rows) if !rows.is_empty()) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Ordinary root choices in evaluator order; its row dispatch follows them.
#[implements("FR-877-AC-21")]
pub(super) fn ordinary_choices<'p>(
    product: &'p ProbProduct,
    state: ProbStateId,
    item: &ItemExec<'_>,
) -> Result<Vec<&'p ProductAction>, Fail> {
    let mut choices = Vec::new();
    for edge in product.outgoing(state) {
        item.poll().map_err(Fail::Stopped)?;
        if matches!(edge.choice, ProductAction::FreeDelays(_)) {
            continue;
        }
        let mut present = false;
        for choice in &choices {
            item.poll().map_err(Fail::Stopped)?;
            if *choice == &edge.choice {
                present = true;
                break;
            }
        }
        if !present {
            choices.push(&edge.choice);
        }
    }
    Ok(choices)
}

/// The one-row body of a row-choice edge; `None` for another kind of
/// choice.
fn row_choice(edge: &ProbEdge) -> Result<Option<&FreeDelayRow>, RowsError> {
    match &edge.choice {
        ProductAction::FreeDelays(rows) => match rows.as_slice() {
            [row] => Ok(Some(row)),
            _ => Err(RowsError::Malformed),
        },
        _ => Ok(None),
    }
}

/// The probability of a row's given vector: the mass of each of its row
/// choices, which must agree and be positive.
fn given_mass(row: &Row<'_>, item: &ItemExec<'_>) -> Result<Q, RowsError> {
    let mut masses = Vec::with_capacity(row.len());
    for (_, edges) in row {
        item.poll().map_err(Fail::Stopped)?;
        let mut sum = item.zero()?;
        for edge in edges {
            item.poll().map_err(Fail::Stopped)?;
            sum = item.add(&sum, &edge.probability)?;
        }
        masses.push(sum);
    }
    let mut masses = masses.into_iter();
    let mass = masses.next().ok_or(RowsError::Malformed)?;
    if !is_positive(&mass) {
        return Err(RowsError::Malformed);
    }
    for other in masses {
        item.poll().map_err(Fail::Stopped)?;
        if other != mass {
            return Err(RowsError::Malformed);
        }
    }
    Ok(mass)
}

/// A product as its evaluators read it: unchanged without a `FreeDelays`
/// state, otherwise with one evaluation node per row after its states.
pub(super) struct Evaluation<'p> {
    /// The product the evaluators run on.
    pub(super) product: Cow<'p, ProbProduct>,
    /// The `FreeDelays` state each evaluation node belongs to, in node order.
    parents: Vec<ProbStateId>,
    /// The number of the product's own states.
    states: usize,
}

impl<'p> Evaluation<'p> {
    /// The evaluation of `product`.
    #[implements("FR-877-AC-21", "FR-204-AC-9")]
    pub(super) fn of(product: &'p ProbProduct, item: &ItemExec<'_>) -> Result<Self, RowsError> {
        let states = product.states.len();
        // A product without row choices, or one that already carries its row
        // nodes (a dispatch edge), is its own evaluation.
        let mut own = true;
        for edge in &product.edges {
            item.poll().map_err(Fail::Stopped)?;
            if let ProductAction::FreeDelays(rows) = &edge.choice {
                if rows.is_empty() {
                    own = true;
                    break;
                }
                own = false;
            }
        }
        if own {
            return Ok(Self {
                product: Cow::Borrowed(product),
                parents: Vec::new(),
                states,
            });
        }
        let mut edges = Vec::with_capacity(product.edges.len());
        let mut node_edges = Vec::new();
        let mut parents = Vec::new();
        let zero = item.zero()?;
        let no_rewards = item.boxed(Vec::new())?;
        for state in product.ids() {
            let outgoing = product.outgoing(state);
            let Some(rows) = rows_of(outgoing, item)? else {
                for edge in outgoing {
                    item.poll().map_err(Fail::Stopped)?;
                    edges.push(edge.clone());
                }
                continue;
            };
            for edge in outgoing {
                item.poll().map_err(Fail::Stopped)?;
                if !matches!(edge.choice, ProductAction::FreeDelays(_)) {
                    edges.push(edge.clone());
                }
            }
            for row in &rows {
                item.poll().map_err(Fail::Stopped)?;
                let mass = given_mass(row, item)?;
                let node = ProbStateId(states + parents.len());
                parents.push(state);
                edges.push(ProbEdge {
                    from: state,
                    choice: ProductAction::FreeDelays(item.boxed(Vec::new())?),
                    action: None,
                    draw: None,
                    to: node,
                    probability: mass.clone(),
                    elapsed: zero.clone(),
                    rewards: no_rewards.clone(),
                });
                for (_, choice_edges) in row {
                    for edge in choice_edges {
                        item.poll().map_err(Fail::Stopped)?;
                        let mut scaled = (*edge).clone();
                        scaled.from = node;
                        scaled.probability = item
                            .div(&edge.probability, &mass)?
                            .ok_or(RowsError::Malformed)?;
                        node_edges.push(scaled);
                    }
                }
            }
        }
        edges.append(&mut node_edges);
        let mut evaluation = Self {
            product: Cow::Borrowed(product),
            parents,
            states,
        };
        let keys = evaluation
            .extend(&product.states)
            .ok_or(RowsError::Malformed)?;
        let labels = if product.labels.is_empty() {
            Vec::new()
        } else {
            evaluation
                .extend(&product.labels)
                .ok_or(RowsError::Malformed)?
        };
        evaluation.product = Cow::Owned(ProbProduct {
            states: keys,
            kind: product.kind,
            edges,
            initial: {
                let mut initial = Vec::with_capacity(product.initial.len());
                for state in &product.initial {
                    item.poll().map_err(Fail::Stopped)?;
                    initial.push(state.clone());
                }
                initial
            },
            decided: {
                let mut decided = Vec::with_capacity(product.decided.len());
                for state in &product.decided {
                    item.poll().map_err(Fail::Stopped)?;
                    decided.push(*state);
                }
                decided
            },
            labels,
            fairness_operations: {
                let mut operations = Vec::with_capacity(product.fairness_operations.len());
                for operation in &product.fairness_operations {
                    item.poll().map_err(Fail::Stopped)?;
                    operations.push(operation.clone());
                }
                operations
            },
            fairness: {
                let mut fairness = Vec::with_capacity(product.fairness.len());
                for constraint in &product.fairness {
                    item.poll().map_err(Fail::Stopped)?;
                    fairness.push(constraint.clone());
                }
                fairness
            },
        });
        Ok(evaluation)
    }

    /// The product state an evaluation state stands for: itself, or the
    /// `FreeDelays` state a row node belongs to.
    pub(super) fn state_of(&self, state: ProbStateId) -> ProbStateId {
        state
            .index()
            .checked_sub(self.states)
            .and_then(|node| self.parents.get(node).copied())
            .unwrap_or(state)
    }

    /// Whether `state` is one of the product's own states.
    pub(super) fn is_product_state(&self, state: ProbStateId) -> bool {
        state.index() < self.states
    }

    /// A per-state vector of the product extended to the evaluation: each
    /// node takes its state's entry. `None` when `per_state` does not have
    /// one entry per product state.
    pub(super) fn extend<T: Clone>(&self, per_state: &[T]) -> Option<Vec<T>> {
        if per_state.len() != self.states {
            return None;
        }
        let mut extended = per_state.to_vec();
        for parent in &self.parents {
            extended.push(per_state.get(parent.index())?.clone());
        }
        Some(extended)
    }

    /// A per-node vector of the evaluation restricted to the product's
    /// states.
    pub(super) fn restrict<T>(&self, mut per_node: Vec<T>) -> Vec<T> {
        per_node.truncate(self.states);
        per_node
    }
}

/// The index of the first evaluation node of the `FreeDelays` state `state`'s
/// rows, and the rows; `None` when `state` is not a `FreeDelays` state.
#[implements("FR-204-AC-9", "FR-877-AC-21")]
fn rows_at<'p>(
    product: &'p ProbProduct,
    state: ProbStateId,
    item: &ItemExec<'_>,
) -> Result<Option<(usize, Vec<Row<'p>>)>, Fail> {
    let mut node = product.states.len();
    for earlier in product.ids().take_while(|earlier| *earlier < state) {
        item.poll().map_err(Fail::Stopped)?;
        let rows = match rows_of(product.outgoing(earlier), item) {
            Ok(rows) => rows,
            Err(RowsError::Malformed) => return Ok(None),
            Err(RowsError::Failed(fail)) => return Err(fail),
        };
        node += rows.map_or(0, |rows| rows.len());
    }
    item.poll().map_err(Fail::Stopped)?;
    let rows = match rows_of(product.outgoing(state), item) {
        Ok(Some(rows)) => rows,
        Ok(None) | Err(RowsError::Malformed) => return Ok(None),
        Err(RowsError::Failed(fail)) => return Err(fail),
    };
    Ok(Some((node, rows)))
}

/// The whole `FreeDelays` action a policy takes at `state` (FR-204, FR-202):
/// for each row in order, the row choice the policy selects at the row's
/// evaluation node. `policy` is an evaluator's policy, whose entries after the
/// product's states select, row by row in state order, a row choice by its
/// index. `None` when `state` is not a `FreeDelays` state or the policy does
/// not select a choice for every row.
///
/// # Errors
///
/// The item's stop when copying the chosen rows stops.
#[implements("FR-204-AC-9", "FR-204-AC-11", "FR-877-AC-21")]
pub fn free_delays_choice(
    product: &ProbProduct,
    state: ProbStateId,
    policy: &[Option<usize>],
    item: &ItemExec<'_>,
) -> Result<Option<ProductAction>, Fail> {
    let Some((node, rows)) = rows_at(product, state, item)? else {
        return Ok(None);
    };
    let ordinary = ordinary_choices(product, state, item)?.len();
    if ordinary > 0 && policy.get(state.index()).copied().flatten() != Some(ordinary) {
        return Ok(None);
    }
    let mut chosen = Vec::with_capacity(rows.len());
    for (offset, row) in rows.iter().enumerate() {
        let Some(index) = policy.get(node + offset).copied().flatten() else {
            return Ok(None);
        };
        let Some((body, _)) = row.get(index) else {
            return Ok(None);
        };
        chosen.push(copy_row(body, item)?);
    }
    Ok(Some(ProductAction::FreeDelays(item.boxed(chosen)?)))
}

/// An owned copy of `row`, its identities copied under the item's bounds.
fn copy_row(row: &FreeDelayRow, item: &ItemExec<'_>) -> Result<FreeDelayRow, Fail> {
    let mut given = Vec::with_capacity(row.given.len());
    for (identity, delay) in &row.given {
        given.push((
            item.kernel(copy_identity(identity, item.bounds(), item.storage()))?,
            *delay,
        ));
    }
    let mut free = Vec::with_capacity(row.free.len());
    for (identity, delay) in &row.free {
        free.push((
            item.kernel(copy_identity(identity, item.bounds(), item.storage()))?,
            *delay,
        ));
    }
    Ok(FreeDelayRow { given, free })
}

/// Why a randomized policy gives no entry.
#[derive(Debug)]
pub(super) enum DistributionFault {
    /// Not a `FreeDelays` state, a row without a selected choice, an
    /// out-of-range choice, or a distribution FR-202 refuses.
    NoChoice,
    /// The entry exceeds the configured or analyzer-owned expansion bound.
    TooMany,
    /// The item stopped or refused an exact operation.
    Failed(Fail),
}

impl From<Fail> for DistributionFault {
    fn from(fail: Fail) -> Self {
        Self::Failed(fail)
    }
}

/// The exact randomized `FreeDelays` action a randomized policy takes at
/// `state` (FR-204 "Evidence": randomized exact-rational entries): each
/// row's [`SchedulerChoice`] is a distribution over the row's choices, and
/// the entry is the product measure over the whole actions, so every row has
/// the distribution the policy gives it. The alternatives are in canonical
/// order (rows in order, each row's choices by index) and stay within
/// `max_alternatives` and the cumulative row-copy budget.
///
/// # Errors
///
/// [`DistributionFault`] when `state` is not a `FreeDelays` state, the policy
/// does not select a choice for every row, a row's distribution is refused
/// by [`scheduler_distribution`], or the product has too many alternatives.
#[implements("FR-202-AC-3", "FR-877-AC-21")]
pub(super) fn free_delays_distribution(
    product: &ProbProduct,
    state: ProbStateId,
    policy: &[Option<SchedulerChoice>],
    max_alternatives: usize,
    max_row_copies: usize,
    item: &ItemExec<'_>,
) -> Result<Vec<(ProductAction, Q)>, DistributionFault> {
    const NO_CHOICE: DistributionFault = DistributionFault::NoChoice;
    let (node, rows) = rows_at(product, state, item)?.ok_or(NO_CHOICE)?;
    let ordinary = ordinary_choices(product, state, item)?;
    let one = item.one()?;
    let root = if ordinary.is_empty() {
        vec![(0, one.clone())]
    } else {
        scheduler_distribution(
            policy
                .get(state.index())
                .and_then(Option::as_ref)
                .ok_or(NO_CHOICE)?,
            item,
        )?
        .ok_or(NO_CHOICE)?
    };
    if root.iter().any(|(index, _)| *index > ordinary.len()) {
        return Err(NO_CHOICE);
    }
    let root_ordinary: Vec<_> = root
        .iter()
        .filter(|(index, _)| *index < ordinary.len())
        .map(|(index, mass)| ((*ordinary[*index]).clone(), mass.clone()))
        .collect();
    let Some((_, dispatch_mass)) = root.iter().find(|(index, _)| *index == ordinary.len()) else {
        return (root_ordinary.len() <= max_alternatives)
            .then_some(root_ordinary)
            .ok_or(DistributionFault::TooMany);
    };
    // Preflight the entire product before constructing any whole-action
    // vectors. The caller's transition limit is not a safe allocation bound
    // for this Cartesian representation.
    let mut alternatives = 1usize;
    let mut expanded_row_copies = 0usize;
    for (offset, row) in rows.iter().enumerate() {
        let choice = policy
            .get(node + offset)
            .and_then(Option::as_ref)
            .ok_or(NO_CHOICE)?;
        let weighted = scheduler_distribution(choice, item)?.ok_or(NO_CHOICE)?;
        for (index, _) in &weighted {
            row.get(*index).ok_or(NO_CHOICE)?;
        }
        let Some(next_alternatives) = alternatives.checked_mul(weighted.len()) else {
            return Err(DistributionFault::TooMany);
        };
        let Some(row_copies) = next_alternatives.checked_mul(offset + 1) else {
            return Err(DistributionFault::TooMany);
        };
        let Some(total_row_copies) = expanded_row_copies.checked_add(row_copies) else {
            return Err(DistributionFault::TooMany);
        };
        if next_alternatives.saturating_add(root_ordinary.len()) > max_alternatives
            || total_row_copies > max_row_copies
        {
            return Err(DistributionFault::TooMany);
        }
        alternatives = next_alternatives;
        expanded_row_copies = total_row_copies;
    }

    let mut actions: Vec<(Vec<FreeDelayRow>, Q)> = vec![(Vec::new(), one)];
    for (offset, row) in rows.iter().enumerate() {
        let choice = policy
            .get(node + offset)
            .and_then(Option::as_ref)
            .ok_or(NO_CHOICE)?;
        let weighted = scheduler_distribution(choice, item)?.ok_or(NO_CHOICE)?;
        let Some(product_len) = actions.len().checked_mul(weighted.len()) else {
            return Err(DistributionFault::TooMany);
        };
        let mut next = Vec::new();
        next.try_reserve_exact(product_len)
            .map_err(|_| DistributionFault::TooMany)?;
        for (chosen, mass) in &actions {
            for (index, weight) in &weighted {
                let (body, _) = row.get(*index).ok_or(NO_CHOICE)?;
                let mut extended = Vec::with_capacity(chosen.len() + 1);
                for earlier in chosen {
                    extended.push(copy_row(earlier, item)?);
                }
                extended.push(copy_row(body, item)?);
                next.push((extended, item.mul(mass, weight)?));
            }
        }
        actions = next;
    }
    let mut combined = root_ordinary;
    for (rows, mass) in actions {
        combined.push((
            ProductAction::FreeDelays(item.boxed(rows)?),
            item.mul(&mass, dispatch_mass)?,
        ));
    }
    Ok(combined)
}

/// The alternatives of a scheduler choice by action index, ascending
/// (FR-202's canonical choice order); `None` when an index repeats, a
/// probability is zero or negative, or the probabilities do not sum to 1.
///
/// # Errors
///
/// The item's stop when summing the probabilities stops.
pub(super) fn scheduler_distribution(
    choice: &SchedulerChoice,
    item: &ItemExec<'_>,
) -> Result<Option<Vec<(usize, Q)>>, Fail> {
    let mut weighted: Vec<(usize, Q)> = match choice {
        SchedulerChoice::Deterministic(ActionChoice(index)) => vec![(*index, item.one()?)],
        SchedulerChoice::Randomized(alternatives) => alternatives
            .iter()
            .map(|(ActionChoice(index), probability)| (*index, probability.clone()))
            .collect(),
    };
    weighted.sort_by_key(|(index, _)| *index);
    if weighted.windows(2).any(|pair| pair[0].0 == pair[1].0)
        || weighted
            .iter()
            .any(|(_, probability)| !is_positive(probability))
    {
        return Ok(None);
    }
    let mut total = item.zero()?;
    for (_, probability) in &weighted {
        total = item.add(&total, probability)?;
    }
    Ok((total == item.one()?).then_some(weighted))
}
