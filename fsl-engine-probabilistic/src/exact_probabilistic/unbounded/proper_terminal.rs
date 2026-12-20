// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proper terminal-payoff optimization for the original conditional reset process.

use super::*;
use crate::exact_probabilistic::item::is_positive;
use filament_exact::StorageLease;

/// Lease `bytes` of the item's storage until the lease drops.
#[implements("FR-203-AC-29")]
fn lease(item: &ItemExec<'_>, bytes: usize) -> Result<StorageLease, UnboundedError> {
    let bytes = u64::try_from(bytes).map_err(|_| UnboundedError::MaxWorkingBytes)?;
    Ok(item.kernel(item.storage().reserve(bytes))?)
}

/// `value`, refused when a part exceeds the solve's bit bound.
#[implements("FR-196-AC-16", "FR-203-AC-29", "FR-201-AC-52")]
fn bounded(value: Q, limits: &ExactProbLimits) -> Result<Q, UnboundedError> {
    if value.max_part_bits() > limits.max_rational_bits {
        return Err(UnboundedError::MaxRationalBits);
    }
    Ok(value)
}

/// Optimize over proper policies only. Initial policy construction and the
/// final witness use positive-probability ranks, never a zero payoff for a
/// policy that remains in a waiting component. Strict improvements preserve
/// properness: a new closed class would contain a strict decrease/increase
/// in the old harmonic values, contradicting its stationary expectation.
#[implements("FR-196-AC-16", "FR-201-AC-52", "FR-203-AC-29")]
pub fn solve(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedResult, UnboundedError> {
    if terminal.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    let count = terminal.len();
    let _states = lease(
        item,
        count.saturating_mul(5 * std::mem::size_of::<usize>() + std::mem::size_of::<Q>()),
    )?;
    let _edges = lease(
        item,
        product.edges.len().saturating_mul(
            2 * (std::mem::size_of::<Choice<'_>>() + std::mem::size_of::<&ProbEdge>()),
        ),
    )?;
    let graph = Graph::with_terminals(product, terminal, item)?;
    let mut rank = terminal
        .iter()
        .map(|value| value.as_ref().map(|_| 0_u64))
        .collect::<Vec<_>>();
    let mut policy = vec![None; count];
    loop {
        let mut changed = false;
        for state in 0..count {
            poll(item)?;
            if rank[state].is_some() {
                continue;
            }
            for (action, choice) in graph.choices[state].iter().enumerate() {
                let mut next = None;
                for edge in &choice.edges {
                    poll(item)?;
                    if is_positive(&edge.probability) {
                        if let Some(value) = rank[edge.to.index()] {
                            next = Some(next.map_or(value, |old: u64| old.min(value)));
                        }
                    }
                }
                if let Some(value) = next {
                    rank[state] = Some(value.checked_add(1).ok_or(UnboundedError::InvalidState)?);
                    policy[state] = Some(action);
                    changed = true;
                    break;
                }
            }
        }
        if !changed {
            break;
        }
    }
    if rank.iter().any(Option::is_none) {
        return Err(UnboundedError::MissingAction);
    }
    let transient = terminal
        .iter()
        .enumerate()
        .filter_map(|(state, value)| value.is_none().then_some(state))
        .collect::<Vec<_>>();
    let mut local = vec![None; count];
    for (column, state) in transient.iter().enumerate() {
        local[*state] = Some(column);
    }
    let dense = Dense::new(limits);
    let one = item.one()?;
    let zero = item.zero()?;
    let mut iterations = 0;
    loop {
        poll(item)?;
        let rows = transient.len();
        let cells = rows
            .checked_mul(rows.saturating_add(1))
            .ok_or(UnboundedError::MaxWorkingBytes)?;
        let cell_bytes = usize::try_from(limits.max_rational_bits.div_ceil(8))
            .map_err(|_| UnboundedError::MaxWorkingBytes)?;
        let _matrix_bytes = lease(
            item,
            cells
                .checked_mul(DENSE_CELL_BYTES.saturating_add(4 * cell_bytes))
                .ok_or(UnboundedError::MaxWorkingBytes)?,
        )?;
        let mut matrix = dense_system(rows, dense, item)?;
        for (row, state) in transient.iter().copied().enumerate() {
            matrix[row][row] = one.clone();
            let action = policy[state].ok_or(UnboundedError::MissingAction)?;
            for edge in &graph.choices[state][action].edges {
                poll(item)?;
                if let Some(value) = &terminal[edge.to.index()] {
                    let contribution = bounded(item.mul(&edge.probability, value)?, limits)?;
                    matrix[row][rows] =
                        bounded(item.add(&matrix[row][rows], &contribution)?, limits)?;
                } else {
                    let column = local[edge.to.index()].ok_or(UnboundedError::InvalidState)?;
                    matrix[row][column] =
                        bounded(item.sub(&matrix[row][column], &edge.probability)?, limits)?;
                }
            }
        }
        let solved = solve_linear(matrix, dense, item)?;
        let _values = lease(item, count.saturating_mul(std::mem::size_of::<Q>()))?;
        let mut values = terminal
            .iter()
            .map(|value| value.clone().unwrap_or_else(|| zero.clone()))
            .collect::<Vec<_>>();
        for (state, value) in transient.iter().zip(solved) {
            values[*state] = value;
        }
        let mut changed = false;
        for state in &transient {
            poll(item)?;
            let mut selected = policy[*state].ok_or(UnboundedError::MissingAction)?;
            let mut selected_value = values[*state].clone();
            for (action, choice) in graph.choices[*state].iter().enumerate() {
                let mut value = zero.clone();
                for edge in &choice.edges {
                    let contribution = bounded(
                        item.mul(&edge.probability, &values[edge.to.index()])?,
                        limits,
                    )?;
                    value = bounded(item.add(&value, &contribution)?, limits)?;
                }
                let better = match objective {
                    UnboundedObjective::Min => item.lt(&value, &selected_value)?,
                    UnboundedObjective::Max => item.gt(&value, &selected_value)?,
                };
                if better {
                    selected = action;
                    selected_value = value;
                }
            }
            if policy[*state] != Some(selected) {
                policy[*state] = Some(selected);
                changed = true;
            }
        }
        if !changed {
            return Ok(UnboundedResult {
                values: values.into_iter().map(ExtRational::Finite).collect(),
                policy,
                policy_iterations: iterations,
            });
        }
        iterations += 1;
        if iterations > limits.max_policy_iterations {
            return Err(UnboundedError::MaxPolicyIterations);
        }
    }
}
