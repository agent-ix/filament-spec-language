// SPDX-License-Identifier: AGPL-3.0-or-later
//! Symbolic one-dimensional delay cells, derived without sampling a law.

use filament_checked::model::task::ClockOp;
use filament_exact::Rational;
use fsl_eval::simulation::model::PlaceConstraint;
use ix_trace_rs::implements;

use super::proper::Budget;
use crate::probability_certificate::document::ProbabilityDocumentError as Error;

/// An exact interval; `None` is an unbounded upper end.
pub(super) struct Interval {
    pub(super) lower: Rational,
    pub(super) lower_included: bool,
    pub(super) upper: Option<(Rational, bool)>,
}

impl Interval {
    pub(super) fn nonnegative() -> Self {
        Self {
            lower: super::zero(),
            lower_included: true,
            upper: None,
        }
    }

    pub(super) fn empty(&self, budget: &mut Budget<'_>) -> Result<bool, Error> {
        let Some((upper, included)) = &self.upper else {
            return Ok(false);
        };
        let order = budget.compare(upper, &self.lower)?;
        Ok(order.is_lt() || (order.is_eq() && !(self.lower_included && *included)))
    }

    pub(super) fn contains(
        &self,
        value: &Rational,
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        let lower = budget.compare(value, &self.lower)?;
        let above = lower.is_gt() || (lower.is_eq() && self.lower_included);
        let below = match &self.upper {
            None => true,
            Some((upper, included)) => {
                let order = budget.compare(value, upper)?;
                order.is_lt() || (order.is_eq() && *included)
            }
        };
        Ok(above && below)
    }

    pub(super) fn copy(&self, budget: &mut Budget<'_>) -> Result<Self, Error> {
        Ok(Self {
            lower: budget.copy(&self.lower)?,
            lower_included: self.lower_included,
            upper: self
                .upper
                .as_ref()
                .map(|(upper, included)| -> Result<_, Error> {
                    Ok((budget.copy(upper)?, *included))
                })
                .transpose()?,
        })
    }

    pub(super) fn covers(&self, cell: &Self, budget: &mut Budget<'_>) -> Result<bool, Error> {
        let lower = budget.compare(&self.lower, &cell.lower)?;
        let above =
            lower.is_lt() || (lower.is_eq() && (self.lower_included || !cell.lower_included));
        let below = match (&self.upper, &cell.upper) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some((left, left_included)), Some((right, right_included))) => {
                let order = budget.compare(left, right)?;
                order.is_gt() || (order.is_eq() && (*left_included || !*right_included))
            }
        };
        Ok(above && below && !self.empty(budget)? && !cell.empty(budget)?)
    }

    /// Intersect an advancing clock `d` with its source-derived constraint.
    /// All model clocks at a U0 root are exactly zero, so no representative
    /// subtraction or rounding enters the interval endpoints.
    #[implements("FR-921-AC-37", "FR-921-AC-29")]
    pub(super) fn constrain(
        &mut self,
        constraint: &PlaceConstraint,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        budget.scalar(constraint.bound())?;
        match constraint.op() {
            ClockOp::Greater | ClockOp::GreaterOrEqual => {
                self.raise(
                    constraint.bound(),
                    constraint.op() == ClockOp::GreaterOrEqual,
                    budget,
                )?;
            }
            ClockOp::Less | ClockOp::LessOrEqual => {
                self.lower(
                    constraint.bound(),
                    constraint.op() == ClockOp::LessOrEqual,
                    budget,
                )?;
            }
            ClockOp::Equal => {
                self.raise(constraint.bound(), true, budget)?;
                self.lower(constraint.bound(), true, budget)?;
            }
        }
        Ok(())
    }

    fn raise(
        &mut self,
        value: &Rational,
        included: bool,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        budget.work(1)?;
        match budget.compare(value, &self.lower)? {
            std::cmp::Ordering::Greater => {
                self.lower = budget.copy(value)?;
                self.lower_included = included;
            }
            std::cmp::Ordering::Equal => self.lower_included &= included,
            std::cmp::Ordering::Less => {}
        }
        Ok(())
    }

    fn lower(
        &mut self,
        value: &Rational,
        included: bool,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        budget.work(1)?;
        match &mut self.upper {
            Some((upper, upper_included)) => match budget.compare(value, upper)? {
                std::cmp::Ordering::Less => {
                    *upper = budget.copy(value)?;
                    *upper_included = included;
                }
                std::cmp::Ordering::Equal => *upper_included &= included,
                std::cmp::Ordering::Greater => {}
            },
            None => self.upper = Some((budget.copy(value)?, included)),
        }
        Ok(())
    }

    #[implements("FR-921-AC-37", "FR-921-AC-29")]
    pub(super) fn meet(&self, other: &Self, budget: &mut Budget<'_>) -> Result<Self, Error> {
        let mut result = self.copy(budget)?;
        result.raise(&other.lower, other.lower_included, budget)?;
        if let Some((upper, included)) = &other.upper {
            result.lower(upper, *included, budget)?;
        }
        Ok(result)
    }
}

/// Partition the complete union of draw windows at every guard and
/// post-feasibility boundary. A point is separate from both adjacent open
/// cells, so an endpoint's distinct law cannot replace a one-sided law.
#[implements("FR-921-AC-37", "FR-922-AC-11", "FR-921-AC-29")]
pub(super) fn cells(
    windows: &[Vec<Interval>],
    budget: &mut Budget<'_>,
) -> Result<Vec<Interval>, Error> {
    let mut boundaries = Vec::new();
    for draw in windows {
        budget.work(1)?;
        for interval in draw {
            budget.work(1)?;
            let lower = budget.copy(&interval.lower)?;
            budget.push(&mut boundaries, lower)?;
            let Some((upper, _)) = &interval.upper else {
                // A pregoal unbounded operation interval cannot belong to U0.
                return Err(super::outside());
            };
            let upper = budget.copy(upper)?;
            budget.push(&mut boundaries, upper)?;
        }
    }
    // Insertion sort has an explicit charge at every comparison and movement.
    for at in 1..boundaries.len() {
        let mut cursor = at;
        while cursor > 0 {
            budget.work(1)?;
            if !budget
                .compare(&boundaries[cursor - 1], &boundaries[cursor])?
                .is_gt()
            {
                break;
            }
            boundaries.swap(cursor - 1, cursor);
            cursor -= 1;
        }
    }
    budget.work(boundaries.len())?;
    boundaries.dedup();
    let mut result = Vec::new();
    for (index, boundary) in boundaries.iter().enumerate() {
        budget.work(1)?;
        let point = Interval {
            lower: budget.copy(boundary)?,
            lower_included: true,
            upper: Some((budget.copy(boundary)?, true)),
        };
        if complete(windows, &point, budget)? {
            budget.push(&mut result, point)?;
        }
        if let Some(next) = boundaries.get(index + 1) {
            let open = Interval {
                lower: budget.copy(boundary)?,
                lower_included: false,
                upper: Some((budget.copy(next)?, false)),
            };
            if complete(windows, &open, budget)? {
                budget.push(&mut result, open)?;
            }
        }
    }
    Ok(result)
}

/// No draw is dropped. Boundary completeness makes an open cell's membership
/// constant, and these inequalities establish containment of its entire span.
#[implements("FR-921-AC-37")]
fn complete(
    windows: &[Vec<Interval>],
    cell: &Interval,
    budget: &mut Budget<'_>,
) -> Result<bool, Error> {
    if windows.is_empty() || cell.empty(budget)? {
        return Ok(false);
    }
    for draw in windows {
        budget.work(1)?;
        let mut covered = false;
        for interval in draw {
            budget.work(1)?;
            covered |= interval.covers(cell, budget)?;
        }
        if !covered {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Cancel, Integer};
    use ix_trace_rs::trace;

    fn number(value: u64) -> Rational {
        Rational::from_integer(Integer::from(value))
    }

    fn bounded(lower: u64, lower_included: bool, upper: u64, upper_included: bool) -> Interval {
        Interval {
            lower: number(lower),
            lower_included,
            upper: Some((number(upper), upper_included)),
        }
    }

    fn funded<T>(run: impl FnOnce(&mut Budget<'_>) -> T) -> T {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        run(&mut Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        })
    }

    #[trace("FR-921-AC-37", "FR-922-AC-11")]
    #[test]
    fn every_guard_boundary_retains_its_punctual_cell() {
        funded(|budget| {
            let windows = vec![vec![bounded(1, true, 2, true), bounded(2, true, 3, true)]];
            let result = cells(&windows, budget).unwrap();
            assert_eq!(result.len(), 5);
            let point = &result[2];
            assert_eq!(point.lower, number(2));
            assert!(point.lower_included);
            assert_eq!(point.upper, Some((number(2), true)));
            assert_eq!(result[1].upper, Some((number(2), false)));
            assert_eq!(result[3].lower, number(2));
            assert!(!result[3].lower_included);
        });
    }

    #[trace("FR-921-AC-37", "FR-922-AC-16")]
    #[test]
    fn strict_draw_window_excludes_the_endpoint_from_the_full_law() {
        funded(|budget| {
            let windows = vec![
                vec![bounded(1, true, 2, true)],
                vec![bounded(1, false, 2, true)],
            ];
            let result = cells(&windows, budget).unwrap();
            assert_eq!(result.len(), 2);
            assert_eq!(result[0].lower, number(1));
            assert!(!result[0].lower_included);
            assert_eq!(result[0].upper, Some((number(2), false)));
            assert_eq!(result[1].lower, number(2));
            assert!(result[1].lower_included);
            assert!(!result[0].contains(&number(1), budget).unwrap());
        });
    }

    #[trace("FR-921-AC-37")]
    #[test]
    fn missing_positive_draw_is_not_dropped_or_renormalized() {
        funded(|budget| {
            let windows = vec![vec![bounded(1, true, 2, true)], Vec::new()];
            assert!(cells(&windows, budget).unwrap().is_empty());
        });
    }

    #[trace("FR-921-AC-37", "FR-198-AC-14")]
    #[test]
    fn future_named_window_is_found_although_zero_is_disabled() {
        funded(|budget| {
            let mut window = Interval::nonnegative();
            window
                .constrain(
                    &PlaceConstraint::new(0, ClockOp::GreaterOrEqual, number(1)),
                    budget,
                )
                .unwrap();
            assert!(!window.empty(budget).unwrap());
            assert!(!window.contains(&number(0), budget).unwrap());
            assert!(window.contains(&number(10), budget).unwrap());
            assert!(window.upper.is_none());
        });
    }
}
