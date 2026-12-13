// SPDX-License-Identifier: AGPL-3.0-or-later

use ix_trace_rs::implements;

/// The step interval a package operator carries; a timed interval has none.
#[implements("FR-940-AC-39", "FR-940-AC-58")]
pub(crate) fn checked_interval(
    interval: &crate::CheckedOperationInterval,
) -> Option<filament_checked::model::temporal::CheckedInterval> {
    use filament_semantic_value::bound::{TemporalInterval, TemporalUpper};

    match interval {
        crate::CheckedOperationInterval::Integer { lower, upper } => {
            let upper = match upper {
                None => TemporalUpper::Open,
                Some(upper) => TemporalUpper::Finite(upper.to_u64()?),
            };
            Some(filament_checked::model::temporal::CheckedInterval::Steps(
                TemporalInterval::new(lower.to_u64()?, upper).ok()?,
            ))
        }
        crate::CheckedOperationInterval::Timed {
            lower,
            upper,
            lower_end,
            upper_end,
        } => {
            let rational = |value: &crate::CheckedOperationRational| {
                filament_exact::Rational::new(value.numerator.clone(), value.denominator.clone())
                    .ok()
            };
            let lower = rational(lower)?;
            let lower_closed = *lower_end == crate::CheckedIntervalEnd::Closed;
            let interval = match upper {
                Some(upper) => filament_semantic_value::bound::TimedInterval::new(
                    lower,
                    lower_closed,
                    rational(upper)?,
                    *upper_end == crate::CheckedIntervalEnd::Closed,
                ),
                None => {
                    filament_semantic_value::bound::TimedInterval::unbounded(lower, lower_closed)
                }
            }
            .ok()?;
            Some(filament_checked::model::temporal::CheckedInterval::Timed(
                interval,
            ))
        }
    }
}
