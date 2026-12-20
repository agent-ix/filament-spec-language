// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned bounded measure transitions, payoff and key reconstruction.
//!
//! The functions here count no visits: each caller takes the visit of a
//! control step or payoff on its check first, so a visit stop keeps its
//! stop record and never becomes a measure error.

pub(in crate::probability_certificate) mod control;
pub(in crate::probability_certificate) mod key;
pub(in crate::probability_certificate) mod payoff;
pub(in crate::probability_certificate) mod restore;

use crate::certificate::exact_ops;
use crate::probability_certificate::ProbabilityCheck;
use filament_exact::{Integer, Outcome, Rational, RationalArithmetic, StorageBox};
use fsl_eval::probabilistic::MeasureError;

/// The whole number `value` under the check's bounds.
fn whole(value: u64, meter: &ProbabilityCheck<'_>) -> Result<Rational, MeasureError> {
    exact_ops::whole(&Integer::from(value), meter).map_err(MeasureError::from)
}

/// An admitted amount of `value` under the check's bounds and storage.
fn boxed(
    value: Rational,
    meter: &ProbabilityCheck<'_>,
) -> Result<StorageBox<Rational>, MeasureError> {
    StorageBox::admitted(value, meter.bounds(), meter.storage()).map_err(MeasureError::from)
}

/// An admitted zero amount.
fn zero(meter: &ProbabilityCheck<'_>) -> Result<StorageBox<Rational>, MeasureError> {
    boxed(whole(0, meter)?, meter)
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
        Outcome::Stopped(stop) => Err(MeasureError::from(stop)),
    }
}

fn arithmetic(
    operation: RationalArithmetic<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Rational, MeasureError> {
    completed(meter.arithmetic(operation))
}
