// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker terminal valuation, including strict lower quantiles.

use super::{arithmetic, completed, control, tick, zero};
use filament_exact::{
    Integer, OrderedOperands, OrderingOperator, Rational, RationalArithmetic,
};
use fsl_eval::probabilistic::{
    Accumulator, Amount, MeasureComparison, MeasureError, MeasurePayoff, MonitorState,
};
use fsl_foundation::exec::Exec;
use ix_trace_rs::implements;

#[implements("FR-1043-AC-1", "FR-1043-AC-3", "FR-1043-AC-5")]
pub(in crate::probability_certificate) fn terminal(
    payoff: &MeasurePayoff,
    state: MonitorState,
    sums: &Accumulator,
    exec: &Exec<'_>,
) -> Result<Option<Rational>, MeasureError> {
    tick(exec)?;
    if !control::is_decided(state) {
        return Ok(None);
    }
    if matches!(payoff, MeasurePayoff::Fraction) {
        return fraction(sums, exec).map(Some);
    }
    let (activated, amount) = match sums {
        Accumulator::Steps { activated, amount } | Accumulator::Reward { activated, amount } => {
            (*activated, Some(amount))
        }
        Accumulator::CountFraction { .. } | Accumulator::WeightedFraction { .. } => (true, None),
    };
    let one = Rational::from_integer(Integer::one());
    if matches!(payoff, MeasurePayoff::Activated) {
        return Ok(Some(if activated { one } else { zero() }));
    }
    if !activated {
        return Ok(Some(zero()));
    }
    let (comparison, bound) = match payoff {
        MeasurePayoff::Event(comparison, bound)
        | MeasurePayoff::Satisfied(comparison, bound)
        | MeasurePayoff::Shifted(comparison, bound, _) => (*comparison, bound),
        MeasurePayoff::Activated | MeasurePayoff::Fraction => {
            return Err(MeasureError::Broken("comparison-payoff"))
        }
    };
    let operator = match comparison {
        MeasureComparison::Le => OrderingOperator::LessOrEqual,
        MeasureComparison::Lt => OrderingOperator::Less,
        MeasureComparison::Ge => OrderingOperator::GreaterOrEqual,
    };
    let satisfies = match amount {
        Some(Amount::Exact(value)) => completed(
            exec,
            filament_exact::order_numbers(
                operator,
                OrderedOperands::Rationals(value, bound),
                exec.bounds(),
                exec.storage().budget(),
            ),
            )?,
        Some(Amount::AboveBound | Amount::Censored) => comparison == MeasureComparison::Ge,
        None => {
            let value = fraction(sums, exec)?;
            completed(
                exec,
                filament_exact::order_numbers(
                    operator,
                    OrderedOperands::Rationals(&value, bound),
                    exec.bounds(),
                    exec.storage().budget(),
                ),
                )?
        }
    };
    let indicator = if satisfies { one } else { zero() };
    Ok(Some(match payoff {
        MeasurePayoff::Shifted(_, _, level) => {
            arithmetic(RationalArithmetic::Subtract(&indicator, level), exec)?
        }
        MeasurePayoff::Event(_, _)
        | MeasurePayoff::Satisfied(_, _)
        | MeasurePayoff::Activated
        | MeasurePayoff::Fraction => indicator,
    }))
}

fn fraction(sums: &Accumulator, exec: &Exec<'_>) -> Result<Rational, MeasureError> {
    let (numerator, denominator) = match sums {
        Accumulator::CountFraction {
            true_count,
            position_count,
        } => (
            Rational::from_integer(Integer::from(*true_count)),
            Rational::from_integer(Integer::from(*position_count)),
        ),
        Accumulator::WeightedFraction {
            true_sum,
            total_sum,
        } => (true_sum.clone(), total_sum.clone()),
        Accumulator::Steps { .. } | Accumulator::Reward { .. } => {
            return Err(MeasureError::Broken("fraction-payoff-holds-fraction"))
        }
    };
    arithmetic(RationalArithmetic::Divide(&numerator, &denominator), exec)
}
