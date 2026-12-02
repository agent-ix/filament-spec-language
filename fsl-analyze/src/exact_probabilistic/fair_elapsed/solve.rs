// SPDX-License-Identifier: AGPL-3.0-or-later
//! Metered policy improvement on an already uniformly proper root graph.

use filament_exact::{OrderingOperator, Rational, RationalArithmetic};
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_replay::ModelCheckLimit;
use ix_trace_rs::implements;

use super::proper::Context;
use super::{fault, one, zero};
use crate::exact_probabilistic::unbounded::{
    solve_linear_accounted, Dense, Graph, UnboundedError, UnboundedObjective,
};
use crate::exact_probabilistic::{ExactProbLimits, ProductRefusal, ProductStop};

#[implements("FR-198-AC-11", "FR-198-AC-15")]
fn numeric_error(error: UnboundedError, limits: &ExactProbLimits) -> ProductRefusal {
    let (limit, value) = match error {
        UnboundedError::MaxPolicyIterations => (
            ModelCheckLimit::ExactProbMaxPolicyIterations,
            limits.max_policy_iterations,
        ),
        UnboundedError::MaxRationalBits => (
            ModelCheckLimit::ExactProbMaxRationalBits,
            limits.max_rational_bits,
        ),
        UnboundedError::MaxWorkingBytes => (
            ModelCheckLimit::CertificateMaxWorkingBytes,
            limits.document.storage_bytes,
        ),
        UnboundedError::Cancelled(cause) => {
            return ProductRefusal::Stopped(ProductStop::Cancelled(cause));
        }
        UnboundedError::Accounting(error) => {
            return ProductRefusal::PredicateRefused(ClauseOutcome::Incomplete(*error));
        }
        UnboundedError::InvalidState
        | UnboundedError::MissingAction
        | UnboundedError::InvalidProbability
        | UnboundedError::Singular
        | UnboundedError::WorkLimit
        | UnboundedError::MissingReward
        | UnboundedError::ZeroWeightComponent => return fault("uniformly-proper-root-equations"),
    };
    ProductRefusal::Stopped(ProductStop::Limit { limit, value })
}

/// All policies must already have passed the all-action rank proof. Every
/// selected policy's transient equations are then nonsingular. Strict policy
/// improvements terminate; equality keeps the current action, so ties cannot
/// cycle. Each pass spends the same item meter and policy-iteration allowance.
#[implements("FR-198-AC-11", "FR-198-AC-15")]
pub(super) fn solve(
    graph: &Graph<'_>,
    target: &[bool],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cx: &mut Context<'_>,
) -> Result<Vec<Rational>, ProductRefusal> {
    cx.step()?;
    let count = graph.product.states.len();
    if target.len() != count || graph.choices.len() != count {
        return Err(fault("root-solve-domain"));
    }
    let mut local = cx.filled(count, usize::MAX)?;
    let mut transient = cx.filled(count, 0_usize)?;
    let mut size = 0;
    for state in 0..count {
        cx.step()?;
        if !target[state] {
            if graph.choices[state].is_empty() {
                return Err(fault("root-solve-proper-actions"));
            }
            local[state] = size;
            transient[size] = state;
            size += 1;
        }
    }
    transient.truncate(size);
    let mut values = cx.filled(count, zero())?;
    if size == 0 {
        return Ok(values);
    }
    let mut policy = cx.filled(count, 0_usize)?;
    let columns = size
        .checked_add(1)
        .ok_or_else(|| fault("root-matrix-dimensions"))?;
    let cells = size
        .checked_mul(columns)
        .ok_or_else(|| fault("root-matrix-dimensions"))?;
    // The rational matrix, its integer image and elimination intermediates
    // coexist. The kernel rejects an intermediate above max_bits before
    // allocating it. Reserve its configured bound once, reused by all passes.
    cx.reserve::<Vec<Rational>>(size)?;
    cx.reserve::<Rational>(cells)?;
    let scalar_bytes = limits
        .max_rational_bits
        .div_ceil(64)
        .checked_mul(16)
        .and_then(|bytes| bytes.checked_mul(8))
        .and_then(|bytes| usize::try_from(bytes).ok());
    cx.reserve::<u8>(
        scalar_bytes
            .and_then(|bytes| bytes.checked_mul(cells))
            .unwrap_or(usize::MAX),
    )?;
    for _ in 0..limits.max_policy_iterations {
        cx.step()?;
        let mut matrix = Vec::new();
        matrix
            .try_reserve_exact(size)
            .map_err(|_| super::allocation_refusal())?;
        for (row, state) in transient.iter().copied().enumerate() {
            cx.step()?;
            let mut equation = Vec::new();
            equation
                .try_reserve_exact(columns)
                .map_err(|_| super::allocation_refusal())?;
            equation.resize(columns, zero());
            equation[row] = one();
            for edge in &graph.choices[state][policy[state]].edges {
                cx.step()?;
                let weighted = cx.arithmetic(RationalArithmetic::Multiply(
                    &edge.probability,
                    &edge.elapsed,
                ))?;
                equation[size] =
                    cx.arithmetic(RationalArithmetic::Add(&equation[size], &weighted))?;
                let to = edge.to.index();
                if !target[to] {
                    equation[local[to]] = cx.arithmetic(RationalArithmetic::Subtract(
                        &equation[local[to]],
                        &edge.probability,
                    ))?;
                }
            }
            matrix.push(equation);
        }
        let solution = solve_linear_accounted(
            matrix,
            Dense::new(limits, cx.cancel),
            limits.max_rational_bits,
            cx.meter,
        )
        .map_err(|error| numeric_error(error, limits))?;
        for (state, value) in transient.iter().copied().zip(solution) {
            cx.value(&value)?;
            values[state] = value;
        }
        let mut changed = false;
        for state in transient.iter().copied() {
            cx.step()?;
            for (choice, action) in graph.choices[state].iter().enumerate() {
                cx.step()?;
                let mut candidate = zero();
                for edge in &action.edges {
                    cx.step()?;
                    let total = cx.arithmetic(RationalArithmetic::Add(
                        &edge.elapsed,
                        &values[edge.to.index()],
                    ))?;
                    let weighted =
                        cx.arithmetic(RationalArithmetic::Multiply(&edge.probability, &total))?;
                    candidate = cx.arithmetic(RationalArithmetic::Add(&candidate, &weighted))?;
                }
                let improves = match objective {
                    UnboundedObjective::Min => {
                        cx.order(OrderingOperator::Less, &candidate, &values[state])?
                    }
                    UnboundedObjective::Max => {
                        cx.order(OrderingOperator::Greater, &candidate, &values[state])?
                    }
                };
                if improves {
                    policy[state] = choice;
                    changed = true;
                }
            }
        }
        if !changed {
            return Ok(values);
        }
    }
    Err(numeric_error(UnboundedError::MaxPolicyIterations, limits))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact_probabilistic::unbounded::default_refinement_meter;
    use crate::exact_probabilistic::{
        ProbEdge, ProbKey, ProbProduct, ProbStateId, ProductAction, ProductKind,
    };
    use filament_exact::{Cancel, Integer};
    use ix_trace_rs::trace;

    fn key(tag: u8) -> ProbKey {
        ProbKey {
            binding: None,
            activation_binding: None,
            model: vec![tag],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
        }
    }

    fn edge(to: usize, tag: u8, delay: i64, probability: Rational) -> ProbEdge {
        ProbEdge {
            from: ProbStateId(0),
            to: ProbStateId(to),
            choice: ProductAction::PostState(Box::new(key(tag))),
            action: None,
            draw: None,
            probability,
            elapsed: Rational::from_integer(Integer::from(delay)),
            rewards: Vec::new(),
        }
    }

    #[trace("FR-198-AC-11", "FR-922-AC-15", "FR-922-AC-16")]
    #[test]
    fn bounded_root_equations_preserve_retry_expectations_on_both_sides() {
        let half =
            Rational::new(Integer::one(), Integer::from(2_i64)).expect("nonzero denominator");
        let product = ProbProduct {
            states: vec![key(0), key(1)],
            kind: ProductKind::Mdp,
            edges: vec![
                edge(0, 0, 1, half.clone()),
                edge(1, 0, 1, half.clone()),
                edge(0, 1, 2, half.clone()),
                edge(1, 1, 2, half),
            ],
            initial: Vec::new(),
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let cancel = Cancel::new();
        let mut meter = default_refinement_meter(&cancel);
        let mut retained = 0;
        let limits = ExactProbLimits::default();
        let mut cx = Context {
            meter: &mut meter,
            cancel: &cancel,
            retained: &mut retained,
            max_bytes: limits.document.storage_bytes,
            max_bits: limits.max_rational_bits,
        };
        let graph = super::super::kernel::graph(&product, &mut cx).expect("bounded grouping");
        assert!(
            super::super::proper::all_action_ranks(&graph, &[false, true], 0, &mut cx)
                .expect("complete rank scan")
                .is_some()
        );
        let minimum = solve(
            &graph,
            &[false, true],
            UnboundedObjective::Min,
            &limits,
            &mut cx,
        )
        .expect("minimum root solve");
        let maximum = solve(
            &graph,
            &[false, true],
            UnboundedObjective::Max,
            &limits,
            &mut cx,
        )
        .expect("maximum root solve");
        assert_eq!(
            minimum,
            vec![Rational::from_integer(Integer::from(2_i64)), zero()]
        );
        assert_eq!(
            maximum,
            vec![Rational::from_integer(Integer::from(4_i64)), zero()]
        );
        super::super::correspondence::check(
            &graph,
            &[false, true],
            &minimum,
            UnboundedObjective::Min,
            &mut cx,
        )
        .expect("every minimum row has correct cost");
        super::super::correspondence::check(
            &graph,
            &[false, true],
            &maximum,
            UnboundedObjective::Max,
            &mut cx,
        )
        .expect("every maximum row has correct cost");
        let mut forged = product.clone();
        forged.edges[0].elapsed = Rational::from_integer(Integer::from(2_i64));
        let forged_graph =
            super::super::kernel::graph(&forged, &mut cx).expect("same finite topology");
        assert!(
            super::super::correspondence::check(
                &forged_graph,
                &[false, true],
                &minimum,
                UnboundedObjective::Min,
                &mut cx
            )
            .is_err(),
            "changed elapsed destroys tightness"
        );
    }
}
