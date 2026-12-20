// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker terminal valuation, including strict lower quantiles.

use super::{arithmetic, completed, control, whole};
use crate::probability_certificate::ProbabilityCheck;
use filament_exact::{OrderedOperands, OrderingOperator, Rational, RationalArithmetic};
use fsl_eval::probabilistic::{
    Accumulator, Amount, MeasureComparison, MeasureError, MeasurePayoff, MonitorState,
};
use ix_trace_rs::implements;

#[implements("FR-1043-AC-1", "FR-1043-AC-3", "FR-1043-AC-5")]
pub(in crate::probability_certificate) fn terminal(
    payoff: &MeasurePayoff,
    state: MonitorState,
    sums: &Accumulator,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<Rational>, MeasureError> {
    if !control::is_decided(state) {
        return Ok(None);
    }
    if matches!(payoff, MeasurePayoff::Fraction) {
        return fraction(sums, meter).map(Some);
    }
    let (activated, amount) = match sums {
        Accumulator::Steps { activated, amount } | Accumulator::Reward { activated, amount } => {
            (*activated, Some(amount))
        }
        Accumulator::CountFraction { .. } | Accumulator::WeightedFraction { .. } => (true, None),
    };
    if matches!(payoff, MeasurePayoff::Activated) {
        return Ok(Some(whole(u64::from(activated), meter)?));
    }
    if !activated {
        return Ok(Some(whole(0, meter)?));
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
        Some(Amount::Exact(value)) => {
            completed(meter.order(operator, OrderedOperands::Rationals(value, bound)))?
        }
        Some(Amount::AboveBound | Amount::Censored) => comparison == MeasureComparison::Ge,
        None => {
            let value = fraction(sums, meter)?;
            completed(meter.order(operator, OrderedOperands::Rationals(&value, bound)))?
        }
    };
    let indicator = whole(u64::from(satisfies), meter)?;
    Ok(Some(match payoff {
        MeasurePayoff::Shifted(_, _, level) => {
            arithmetic(RationalArithmetic::Subtract(&indicator, level), meter)?
        }
        MeasurePayoff::Event(_, _)
        | MeasurePayoff::Satisfied(_, _)
        | MeasurePayoff::Activated
        | MeasurePayoff::Fraction => indicator,
    }))
}

fn fraction(sums: &Accumulator, meter: &ProbabilityCheck<'_>) -> Result<Rational, MeasureError> {
    let (numerator, denominator) = match sums {
        Accumulator::CountFraction {
            true_count,
            position_count,
        } => (whole(*true_count, meter)?, whole(*position_count, meter)?),
        Accumulator::WeightedFraction {
            true_sum,
            total_sum,
        } => {
            return arithmetic(RationalArithmetic::Divide(true_sum, total_sum), meter);
        }
        Accumulator::Steps { .. } | Accumulator::Reward { .. } => {
            return Err(MeasureError::Broken("fraction-payoff-holds-fraction"))
        }
    };
    arithmetic(RationalArithmetic::Divide(&numerator, &denominator), meter)
}
