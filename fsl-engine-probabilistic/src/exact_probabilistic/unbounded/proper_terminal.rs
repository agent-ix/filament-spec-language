// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proper terminal-payoff optimization for the original conditional reset process.

use super::*;
use crate::exact_probabilistic::route::{ProbabilityFunding, ProbabilityOperations};
use filament_exact::RationalArithmetic;
use fsl_eval::simulation::model::{ModelKeyError, ModelRestoreBudget};
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;
use ix_trace_rs::implements;

#[implements("FR-203-AC-29")]
fn denied<'fund>(admission: &mut impl ProbabilityFunding<'fund>) -> UnboundedError {
    match admission.refusal(ModelKeyError::Denied) {
        ProbabilityDocumentError::Accounting(error) => UnboundedError::Accounting(error),
        ProbabilityDocumentError::Cancelled(cause) => UnboundedError::Cancelled(cause),
        ProbabilityDocumentError::Limit { .. } => UnboundedError::MaxWorkingBytes,
        _ => UnboundedError::InvalidState,
    }
}

#[implements("FR-203-AC-29")]
fn reserve<'fund>(
    admission: &mut impl ProbabilityFunding<'fund>,
    bytes: usize,
) -> Result<(), UnboundedError> {
    admission.reserve(bytes).map_err(|_| denied(admission))
}

#[implements("FR-203-AC-29")]
fn tick<'fund>(admission: &mut impl ProbabilityFunding<'fund>) -> Result<(), UnboundedError> {
    admission.work(1).map_err(|_| denied(admission))
}

#[implements("FR-196-AC-16", "FR-203-AC-29", "FR-201-AC-52")]
fn arithmetic<'fund>(
    operation: RationalArithmetic<'_>,
    limit: u64,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<Rational, UnboundedError> {
    tick(admission)?;
    let bits = filament_exact::rational_arithmetic_bits(operation)
        .to_u64()
        .ok_or(UnboundedError::MaxWorkingBytes)?;
    reserve(
        admission,
        usize::try_from(bits.div_ceil(8)).map_err(|_| UnboundedError::MaxWorkingBytes)?,
    )?;
    let value =
        match filament_exact::evaluate_rational_arithmetic(operation, None, admission.meter()) {
            filament_exact::Outcome::Completed(value) => value,
            filament_exact::Outcome::Incomplete(error) => {
                tick(admission)?;
                return Err(UnboundedError::Accounting(Box::new(error)));
            }
            filament_exact::Outcome::Undefined(_) | filament_exact::Outcome::Refused(_) => {
                return Err(UnboundedError::InvalidState)
            }
        };
    if value.max_part_bits() > limit {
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
pub fn solve<N: ProbabilityOperations>(
    product: &ProbProduct,
    terminal: &[Option<Rational>],
    objective: UnboundedObjective,
    controls: crate::exact_probabilistic::ExactProbabilityControls<'_, '_>,
    meter: &mut Meter,
    storage: &mut u64,
    operations: N,
) -> Result<UnboundedResult, UnboundedError> {
    let crate::exact_probabilistic::ExactProbabilityControls { limits, cancel } = controls;
    if terminal.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    let count = terminal.len();
    let mut admission = operations.admission(meter, storage, limits.document.storage_bytes, cancel);
    reserve(
        &mut admission,
        count.saturating_mul(5 * std::mem::size_of::<usize>() + std::mem::size_of::<Rational>()),
    )?;
    reserve(
        &mut admission,
        product.edges.len().saturating_mul(
            2 * (std::mem::size_of::<Choice<'_>>() + std::mem::size_of::<&ProbEdge>()),
        ),
    )?;
    let graph = Graph::with_terminals(product, terminal)?;
    let mut rank = terminal
        .iter()
        .map(|value| value.as_ref().map(|_| 0_u64))
        .collect::<Vec<_>>();
    let mut policy = vec![None; count];
    loop {
        let mut changed = false;
        for state in 0..count {
            tick(&mut admission)?;
            if rank[state].is_some() {
                continue;
            }
            for (action, choice) in graph.choices[state].iter().enumerate() {
                let mut next = None;
                for edge in &choice.edges {
                    tick(&mut admission)?;
                    if edge.probability > zero() {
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
    let mut iterations = 0;
    loop {
        tick(&mut admission)?;
        let rows = transient.len();
        let cells = rows
            .checked_mul(rows.saturating_add(1))
            .ok_or(UnboundedError::MaxWorkingBytes)?;
        let cell_bytes = usize::try_from(limits.max_rational_bits.div_ceil(8))
            .map_err(|_| UnboundedError::MaxWorkingBytes)?;
        reserve(
            &mut admission,
            cells
                .checked_mul(DENSE_CELL_BYTES.saturating_add(4 * cell_bytes))
                .ok_or(UnboundedError::MaxWorkingBytes)?,
        )?;
        let mut matrix = dense_system(rows, Dense::new(limits, cancel))?;
        for (row, state) in transient.iter().copied().enumerate() {
            matrix[row][row] = one();
            let action = policy[state].ok_or(UnboundedError::MissingAction)?;
            for edge in &graph.choices[state][action].edges {
                tick(&mut admission)?;
                if let Some(value) = &terminal[edge.to.index()] {
                    let contribution = arithmetic(
                        RationalArithmetic::Multiply(&edge.probability, value),
                        limits.max_rational_bits,
                        &mut admission,
                    )?;
                    matrix[row][rows] = arithmetic(
                        RationalArithmetic::Add(&matrix[row][rows], &contribution),
                        limits.max_rational_bits,
                        &mut admission,
                    )?;
                } else {
                    let column = local[edge.to.index()].ok_or(UnboundedError::InvalidState)?;
                    matrix[row][column] = arithmetic(
                        RationalArithmetic::Subtract(&matrix[row][column], &edge.probability),
                        limits.max_rational_bits,
                        &mut admission,
                    )?;
                }
            }
        }
        let solved = solve_linear_accounted(
            matrix,
            Dense::new(limits, cancel),
            limits.max_rational_bits,
            admission.meter(),
        )?;
        reserve(
            &mut admission,
            count.saturating_mul(std::mem::size_of::<Rational>()),
        )?;
        let mut values = terminal
            .iter()
            .map(|value| value.clone().unwrap_or_else(zero))
            .collect::<Vec<_>>();
        for (state, value) in transient.iter().zip(solved) {
            values[*state] = value;
        }
        let mut changed = false;
        for state in &transient {
            tick(&mut admission)?;
            let mut selected = policy[*state].ok_or(UnboundedError::MissingAction)?;
            let mut selected_value = values[*state].clone();
            for (action, choice) in graph.choices[*state].iter().enumerate() {
                let mut value = zero();
                for edge in &choice.edges {
                    let contribution = arithmetic(
                        RationalArithmetic::Multiply(&edge.probability, &values[edge.to.index()]),
                        limits.max_rational_bits,
                        &mut admission,
                    )?;
                    value = arithmetic(
                        RationalArithmetic::Add(&value, &contribution),
                        limits.max_rational_bits,
                        &mut admission,
                    )?;
                }
                let better = match objective {
                    UnboundedObjective::Min => value < selected_value,
                    UnboundedObjective::Max => value > selected_value,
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
