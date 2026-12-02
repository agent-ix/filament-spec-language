// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite covered controller and its causal summable source perturbations.

#[cfg(test)]
use super::law_cell;
use super::{approximation, unavailable, AcceptingComponent, Budget, Error, SourceGraph};
use crate::LongRunProbabilityComponent;
use filament_exact::{Integer, Rational};
use ix_trace_rs::implements;

pub(super) struct GeometricController {
    #[cfg(test)]
    pub(super) finite: approximation::FiniteApproximation,
    /// Total absolute scaled-timestamp error over the original history.
    #[cfg(test)]
    error: Rational,
    /// Next summable increment, chosen after finite.rate was established.
    #[cfg(test)]
    next: Rational,
}

/// Accuracy of the finite mixture and its physical-time perturbations.
pub(super) struct Accuracy<'a> {
    pub(super) delta: &'a Rational,
    pub(super) epsilon: &'a Rational,
}

/// Source graph/law/activation completeness and top routing are separate
/// prerequisites. This constructs an actual finite controller and error
/// schedule; it is not a public certificate-check acceptance entry.
#[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
pub(super) fn controller(
    graph: &SourceGraph,
    component: &AcceptingComponent,
    core: &LongRunProbabilityComponent,
    minimum: bool,
    accuracy: Accuracy<'_>,
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<Option<GeometricController>, Error> {
    let Accuracy { delta, epsilon } = accuracy;
    let zero = Rational::from_integer(Integer::from(0_u64));
    let one = Rational::from_integer(Integer::from(1_u64));
    if epsilon <= &zero || epsilon >= &one || scale == 0 {
        return Err(unavailable());
    }
    let Some(finite) = approximation::construct(graph, component, core, minimum, delta, budget)?
    else {
        return Ok(None);
    };
    if finite.rate <= zero {
        return Err(unavailable());
    }
    // FIRST c_delta, THEN eta. Both numerator and denominator may move by
    // twice the absolute timestamp radius per virtual edge. With eta_total
    // = epsilon * scale * c_delta / 32, the covered positive denominator
    // remains positive and that geometric ratio error is at most epsilon/4.
    let scaled_rate = arithmetic(
        filament_exact::RationalArithmetic::Multiply(
            &finite.rate,
            &Rational::from_integer(Integer::from(scale)),
        ),
        budget,
    )?;
    let product = arithmetic(
        filament_exact::RationalArithmetic::Multiply(&scaled_rate, epsilon),
        budget,
    )?;
    let total = arithmetic(
        filament_exact::RationalArithmetic::Divide(
            &product,
            &Rational::from_integer(Integer::from(32_u64)),
        ),
        budget,
    )?;
    let _next_increment = arithmetic(
        filament_exact::RationalArithmetic::Divide(
            &total,
            &Rational::from_integer(Integer::from(2_u64)),
        ),
        budget,
    )?;
    Ok(Some(GeometricController {
        #[cfg(test)]
        finite,
        #[cfg(test)]
        error: zero,
        #[cfg(test)]
        next: _next_increment,
    }))
}

#[cfg(test)]
impl GeometricController {
    /// Inputs contain ONLY current public Given information and reset origins
    /// from original history. Whole current-draw/post-tree legality is already
    /// carried by `cell`; future draws never occur while choosing proposals.
    /// Actual carries preserve old absolute origins; every integral reset or
    /// Fresh write uses this chosen event timestamp minus its original value,
    /// so the same error bound holds simultaneously for every future post.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    pub(super) fn assignment(
        &mut self,
        cell: &law_cell::LawCell,
        endpoint: &[Rational],
        known: &[Rational],
        budget: &mut Budget<'_>,
    ) -> Result<Option<Vec<Rational>>, Error> {
        let result = cell.realize_assignment(endpoint, known, &self.error, &self.next, budget)?;
        if result.is_some() {
            self.error = arithmetic(
                filament_exact::RationalArithmetic::Add(&self.error, &self.next),
                budget,
            )?;
            self.next = arithmetic(
                filament_exact::RationalArithmetic::Divide(
                    &self.next,
                    &Rational::from_integer(Integer::from(2_u64)),
                ),
                budget,
            )?;
        }
        Ok(result)
    }
}

fn arithmetic(
    operation: filament_exact::RationalArithmetic<'_>,
    budget: &mut Budget<'_>,
) -> Result<Rational, Error> {
    let value = crate::probability_certificate::document::arithmetic(
        operation,
        budget.meter,
        budget.cancel,
    )?;
    crate::probability_certificate::document::check_scalar(&value, budget.limits)?;
    Ok(value)
}
