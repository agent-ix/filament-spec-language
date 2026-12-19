// SPDX-License-Identifier: AGPL-3.0-or-later

use ix_trace_rs::implements;

/// The step interval a package operator carries; a timed interval has none.
/// A stop of the caller's `bounds` or `storage` is returned as the stop.
#[implements("FR-940-AC-39", "FR-940-AC-58")]
pub(crate) fn checked_interval(
    interval: &crate::CheckedOperationInterval,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<filament_checked::model::temporal::CheckedInterval>, filament_exact::Stop> {
    use filament_semantic_value::bound::{
        TemporalInterval, TemporalUpper, TimedInterval, TimedIntervalError,
    };

    match interval {
        crate::CheckedOperationInterval::Integer { lower, upper } => {
            let upper = match upper {
                None => TemporalUpper::Open,
                Some(upper) => match upper.to_u64() {
                    Some(upper) => TemporalUpper::Finite(upper),
                    None => return Ok(None),
                },
            };
            let Some(lower) = lower.to_u64() else {
                return Ok(None);
            };
            Ok(TemporalInterval::new(lower, upper)
                .ok()
                .map(filament_checked::model::temporal::CheckedInterval::Steps))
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
            let Some(lower) = rational(lower) else {
                return Ok(None);
            };
            let lower_closed = *lower_end == crate::CheckedIntervalEnd::Closed;
            let interval = match upper {
                Some(upper) => {
                    let Some(upper) = rational(upper) else {
                        return Ok(None);
                    };
                    TimedInterval::new(
                        lower,
                        lower_closed,
                        upper,
                        *upper_end == crate::CheckedIntervalEnd::Closed,
                        bounds,
                        storage,
                    )
                }
                None => TimedInterval::unbounded(lower, lower_closed, bounds),
            };
            match interval {
                Ok(interval) => Ok(Some(
                    filament_checked::model::temporal::CheckedInterval::Timed(interval),
                )),
                Err(TimedIntervalError::Stopped(stop)) => Err(stop),
                Err(TimedIntervalError::Invalid(_)) => Ok(None),
            }
        }
    }
}
