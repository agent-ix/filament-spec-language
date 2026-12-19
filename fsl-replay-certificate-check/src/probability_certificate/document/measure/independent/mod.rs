// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned bounded measure transitions, payoff and key reconstruction.

pub(in crate::probability_certificate) mod control;
pub(in crate::probability_certificate) mod key;
pub(in crate::probability_certificate) mod payoff;
pub(in crate::probability_certificate) mod restore;

use crate::probability_certificate::ProbabilityCheck;
use filament_exact::{Integer, Outcome, Rational, RationalArithmetic};
use fsl_eval::probabilistic::MeasureError;

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

fn tick(meter: &ProbabilityCheck<'_>) -> Result<(), MeasureError> {
    meter.visit().map_err(measure_stop)
}

/// A probability stop as the measure error that carries its record.
fn measure_stop(error: super::super::super::ProbabilityDocumentError) -> MeasureError {
    match error {
        super::super::super::ProbabilityDocumentError::Stopped(stop) => MeasureError::Stopped(stop),
        _ => MeasureError::Broken("measure-visit-stop"),
    }
}

fn completed<T>(outcome: Outcome<T>) -> Result<T, MeasureError> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(filament_exact::Stop::Semantic(
            filament_exact::SemanticStop::Undefined(cause),
        )) => Err(MeasureError::Undefined(Box::new(cause))),
        Outcome::Stopped(filament_exact::Stop::Semantic(_)) => {
            Err(MeasureError::Broken("measure-arithmetic-defined"))
        }
        Outcome::Stopped(stop) => Err(MeasureError::KernelStop(Box::new(stop))),
    }
}

fn arithmetic(
    operation: RationalArithmetic<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Rational, MeasureError> {
    completed(meter.arithmetic(operation))
}
