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
    StorageBudget,
};

/// The order of `left` and `right`, decided by one bounded ordering under
/// `bounds` and `storage`.
///
/// # Errors
///
/// The kernel stop of the bounded ordering (a size limit, the storage
/// budget, or cancellation); no order is decided then.
pub fn rational_compare(
    left: &Rational,
    right: &Rational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Ordering, Stop> {
    let less = match order_numbers(
        OrderingOperator::Less,
        OrderedOperands::Rationals(left, right),
        bounds,
        storage,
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

    use super::*;
    use crate::timed::test_context;

    fn ratio(
        numerator: i64,
        denominator: i64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Rational {
        Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            bounds,
            storage,
        )
        .expect("a small ratio is within the test limits")
    }

    #[test]
    fn rationals_order_by_value_not_by_their_parts() {
        let (bounds, storage) = test_context();
        let third = ratio(1, 3, &bounds, &storage);
        let half = ratio(1, 2, &bounds, &storage);
        let also_half = ratio(2, 4, &bounds, &storage);
        let negative = ratio(-5, 2, &bounds, &storage);
        let compare = |left: &Rational, right: &Rational| {
            rational_compare(left, right, &bounds, &storage).expect("within limits")
        };

        assert_eq!(compare(&third, &half), Ordering::Less);
        assert_eq!(compare(&half, &third), Ordering::Greater);
        assert_eq!(compare(&half, &also_half), Ordering::Equal);
        assert_eq!(compare(&negative, &third), Ordering::Less);
    }

    #[test]
    fn a_cancelled_or_undersized_ordering_returns_the_stop_and_holds_no_bytes() {
        let (bounds, storage) = test_context();
        let small = ratio(1, 3, &bounds, &storage);
        let large = ratio(1 << 40, 3, &bounds, &storage);
        let held = storage.live();

        let order = rational_compare(&small, &large, &bounds, &storage).expect("within limits");
        assert_eq!(order, Ordering::Less);
        assert_eq!(
            storage.live(),
            held,
            "an ordering holds no bytes after it returns"
        );

        let cancelled = Bounds::new(*bounds.limits(), Cancel::new());
        cancelled.cancel().cancel(CancelCause::Requested);
        assert!(rational_compare(&small, &large, &cancelled, &storage).is_err());

        let narrow = Bounds::new(
            ValueLimits {
                integer_bits: 8,
                ..*bounds.limits()
            },
            Cancel::new(),
        );
        assert!(rational_compare(&small, &large, &narrow, &storage).is_err());
        assert_eq!(storage.live(), held, "a stopped ordering holds no bytes");
    }

    #[test]
    fn a_fallible_sort_is_stable_and_stops_at_the_first_stop() {
        let (bounds, storage) = test_context();
        let mut items: Vec<(Rational, u8)> = [(3, 0), (1, 1), (2, 2), (1, 3)]
            .into_iter()
            .map(|(value, tag)| (ratio(value, 1, &bounds, &storage), tag))
            .collect();
        try_sort_by(&mut items, |left, right| {
            rational_compare(&left.0, &right.0, &bounds, &storage)
        })
        .expect("within limits");
        let tags: Vec<u8> = items.iter().map(|item| item.1).collect();
        assert_eq!(tags, [1, 3, 2, 0]);

        let cancelled = Bounds::new(*bounds.limits(), Cancel::new());
        cancelled.cancel().cancel(CancelCause::Requested);
        assert!(try_sort_by(&mut items, |left, right| {
            rational_compare(&left.0, &right.0, &cancelled, &storage)
        })
        .is_err());
    }
}
