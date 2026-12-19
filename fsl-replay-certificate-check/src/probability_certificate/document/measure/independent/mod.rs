// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned bounded measure transitions, payoff and key reconstruction.

pub(in crate::probability_certificate) mod control;
pub(in crate::probability_certificate) mod key;
pub(in crate::probability_certificate) mod payoff;
pub(in crate::probability_certificate) mod restore;

use filament_exact::{Integer, Outcome, Rational, RationalArithmetic, SemanticStop, Stop};
use fsl_eval::probabilistic::MeasureError;
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::NotAStop;

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

fn tick(exec: &Exec<'_>) -> Result<(), MeasureError> {
    exec.poll().map_err(MeasureError::Stopped)
}

fn completed<T>(exec: &Exec<'_>, outcome: Outcome<T>) -> Result<T, MeasureError> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => match exec.stop_record(stop) {
            Ok(record) => Err(MeasureError::Stopped(record)),
            Err(NotAStop(Stop::Semantic(SemanticStop::Undefined(cause)))) => {
                Err(MeasureError::Undefined(Box::new(cause)))
            }
            Err(NotAStop(_)) => Err(MeasureError::Broken("measure-arithmetic-defined")),
        },
    }
}

fn arithmetic(
    operation: RationalArithmetic<'_>,
    exec: &Exec<'_>,
) -> Result<Rational, MeasureError> {
    completed(
        exec,
        filament_exact::evaluate_rational_arithmetic(
            operation,
            None,
            exec.bounds(),
            exec.storage().budget(),
        ),
    )
}
