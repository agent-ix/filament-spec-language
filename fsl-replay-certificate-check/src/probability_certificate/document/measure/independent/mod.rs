// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned bounded measure transitions, payoff and key reconstruction.

pub(in crate::probability_certificate) mod control;
pub(in crate::probability_certificate) mod key;
pub(in crate::probability_certificate) mod payoff;
pub(in crate::probability_certificate) mod restore;

use filament_exact::{Integer, Meter, Outcome, Rational, RationalArithmetic};
use fsl_eval::probabilistic::MeasureError;

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

fn tick(meter: &mut Meter) -> Result<(), MeasureError> {
    meter
        .charge(
            filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                .work(Integer::one()),
        )
        .map_err(|error| MeasureError::Accounting(Box::new(error)))
}

fn completed<T>(outcome: Outcome<T>) -> Result<T, MeasureError> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Incomplete(error) => Err(MeasureError::Accounting(Box::new(error))),
        Outcome::Undefined(cause) => Err(MeasureError::Undefined(Box::new(cause))),
        Outcome::Refused(_) => Err(MeasureError::Broken("measure-arithmetic-defined")),
    }
}

fn arithmetic(
    operation: RationalArithmetic<'_>,
    meter: &mut Meter,
) -> Result<Rational, MeasureError> {
    completed(filament_exact::evaluate_rational_arithmetic(
        operation, None, meter,
    ))
}
