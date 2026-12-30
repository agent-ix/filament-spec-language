// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded ordering of exact rationals.
//!
//! `Rational` has no `Ord`: deciding the order of two values admits their
//! sizes against the caller's bounds first. These helpers give the
//! `Ordering` of two rationals and a fallible sort over any bounded
//! comparison, so a holder of rationals orders them without its own
//! comparator.

use std::cmp::Ordering;

use filament_exact::{
    order_numbers, Bounds, OrderedOperands, OrderingOperator, Outcome, Rational, Stop,
};

/// The order of `left` and `right` under `bounds`.
///
/// # Errors
///
/// The kernel stop of the bounded ordering.
pub fn rational_compare(
    left: &Rational,
    right: &Rational,
    bounds: &Bounds,
) -> Result<Ordering, Stop> {
    let less = match order_numbers(
        OrderingOperator::Less,
        OrderedOperands::Rationals(left, right),
        bounds,
    ) {
        Outcome::Completed(less) => less,
        Outcome::Stopped(stop) => return Err(stop),
    };
    // Both operands passed the size admission above, so the structural
    // equality of the canonical parts runs within the admitted sizes.
    Ok(if less {
        Ordering::Less
    } else if left == right {
        Ordering::Equal
    } else {
        Ordering::Greater
    })
}

/// Sort `items` in place into ascending `compare` order; equal items keep
/// their relative order. Each item is placed by a binary search over the
/// items before it.
///
/// # Errors
///
/// The first stop `compare` returns; `items` is then left in some
/// permutation of its input.
pub fn try_sort_by<T>(
    items: &mut [T],
    mut compare: impl FnMut(&T, &T) -> Result<Ordering, Stop>,
) -> Result<(), Stop> {
    for next in 1..items.len() {
        let (mut low, mut high) = (0, next);
        while low < high {
            let middle = low + (high - low) / 2;
            if compare(&items[next], &items[middle])?.is_lt() {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        items[low..=next].rotate_right(1);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use filament_exact::{Cancel, CancelCause, Integer, ValueLimits};
    use ix_trace_rs::trace;

    use super::*;
    use crate::timed::test_context;

    fn ratio(numerator: i64, denominator: i64, bounds: &Bounds) -> Rational {
        Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            bounds,
        )
        .expect("a small ratio is within the test limits")
    }

    #[test]
    fn rationals_order_by_value_not_by_their_parts() {
        let (bounds, _) = test_context();
        let third = ratio(1, 3, &bounds);
        let half = ratio(1, 2, &bounds);
        let also_half = ratio(2, 4, &bounds);
        let negative = ratio(-5, 2, &bounds);
        let compare = |left: &Rational, right: &Rational| {
            rational_compare(left, right, &bounds).expect("within limits")
        };

        assert_eq!(compare(&third, &half), Ordering::Less);
        assert_eq!(compare(&half, &third), Ordering::Greater);
        assert_eq!(compare(&half, &also_half), Ordering::Equal);
        assert_eq!(compare(&negative, &third), Ordering::Less);
    }

    #[test]
    #[trace("FR-277-AC-3")]
    fn ordering_enforces_value_limits_and_observes_long_work_cancellation() {
        let (bounds, _) = test_context();
        let limits = ValueLimits {
            integer_bits: 65_536,
            scale_expansion: 8192,
            ..*bounds.limits()
        };
        let bounds = Bounds::new(limits, Cancel::new());
        let small = ratio(1, 3, &bounds);
        let large = Integer::power_of_ten(8192, &bounds).unwrap();
        let large = Rational::from_parts(&large, &Integer::one(), &bounds).unwrap();
        assert_eq!(
            rational_compare(&small, &large, &bounds).unwrap(),
            Ordering::Less
        );
        let narrow = Bounds::new(
            ValueLimits {
                integer_bits: 8,
                ..*bounds.limits()
            },
            Cancel::new(),
        );
        assert!(matches!(
            rational_compare(&small, &large, &narrow),
            Err(Stop::ValueLimit { .. })
        ));
        bounds.cancel().cancel(CancelCause::Requested);
        assert!(matches!(
            rational_compare(&small, &large, &bounds),
            Err(Stop::Cancelled {
                cause: CancelCause::Requested
            })
        ));
    }

    #[test]
    fn a_fallible_sort_is_stable_and_stops_at_the_first_stop() {
        let (bounds, _) = test_context();
        let mut items: Vec<(Rational, u8)> = [(3, 0), (1, 1), (2, 2), (1, 3)]
            .into_iter()
            .map(|(value, tag)| (ratio(value, 1, &bounds), tag))
            .collect();
        try_sort_by(&mut items, |left, right| {
            rational_compare(&left.0, &right.0, &bounds)
        })
        .expect("within limits");
        let tags: Vec<u8> = items.iter().map(|item| item.1).collect();
        assert_eq!(tags, [1, 3, 2, 0]);

        let narrow = Bounds::new(
            ValueLimits {
                integer_bits: 0,
                ..*bounds.limits()
            },
            Cancel::new(),
        );
        assert!(matches!(
            try_sort_by(&mut items, |left, right| {
                rational_compare(&left.0, &right.0, &narrow)
            }),
            Err(Stop::ValueLimit { .. })
        ));
    }
}
