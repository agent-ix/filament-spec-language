// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free data shared by timed automata and timed model evaluation.

use filament_checked::model::task::ClockOp;
use filament_exact::{Bounds, Rational, Stop, StorageBudget};
use ix_trace_rs::implements;

/// Gives a clock value by place index without coupling the kernel to a model.
pub trait ClockValues {
    /// The exact value of `place`, or `None` when it is outside the valuation.
    fn clock_value(&self, place: usize) -> Option<&Rational>;
}

impl ClockValues for [Rational] {
    fn clock_value(&self, place: usize) -> Option<&Rational> {
        self.get(place)
    }
}

/// An atomic comparison over one clock-place index.
///
/// It is not `Clone`: a copy of its bound is a bounded operation, so a holder
/// that shares one wraps it in a `StorageBox`.
#[derive(Debug)]
pub struct PlaceConstraint {
    place: usize,
    op: ClockOp,
    bound: Rational,
}

impl PlaceConstraint {
    /// `place op bound`, over the place index named by the caller.
    pub fn new(place: usize, op: ClockOp, bound: Rational) -> Self {
        Self { place, op, bound }
    }

    /// The constrained place index.
    pub fn place(&self) -> usize {
        self.place
    }

    /// The comparison.
    pub fn op(&self) -> ClockOp {
        self.op
    }

    /// The exact comparison bound.
    pub fn bound(&self) -> &Rational {
        &self.bound
    }

    /// Whether the value at this constraint's place satisfies the comparison.
    /// A missing place has no value and does not satisfy the constraint.
    ///
    /// # Errors
    ///
    /// The kernel stop of the bounded comparison.
    #[implements("FR-242-AC-1")]
    pub fn holds<V: ClockValues + ?Sized>(
        &self,
        values: &V,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        match values.clock_value(self.place) {
            Some(value) => self.op.holds(value, &self.bound, bounds, storage),
            None => Ok(false),
        }
    }
}

/// Generous limits and a storage owner for tests of the claim automata.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn test_context() -> (Bounds, StorageBudget) {
    use filament_exact::{Cancel, StorageClass, ValueLimits};
    let limits = ValueLimits {
        integer_bits: 4096,
        decimal_digits: 4096,
        scale_expansion: 4096,
        text_input_bytes: 4096,
        text_scalars: 4096,
        normalized_scalars: 4096,
        unit_edges: 64,
        value_occurrences: 4096,
    };
    (
        Bounds::new(limits, Cancel::new()),
        StorageBudget::new(StorageClass::Workspace, 1 << 28),
    )
}

/// The whole-number rational `value`, for tests.
#[cfg(test)]
pub(crate) fn whole(value: i64, bounds: &Bounds, storage: &StorageBudget) -> Rational {
    use filament_exact::Integer;
    Rational::from_parts(&Integer::from(value), &Integer::one(), bounds, storage)
        .expect("a small whole number is within the test limits")
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    #[trace("FR-242-AC-1")]
    #[test]
    fn clock_comparisons_preserve_strict_closed_and_equal_boundaries() {
        let (bounds, storage) = test_context();
        let holds = |op: ClockOp, left: &Rational, right: &Rational| {
            op.holds(left, right, &bounds, &storage)
                .expect("within limits")
        };
        let below = whole(1, &bounds, &storage);
        let at = whole(2, &bounds, &storage);
        let above = whole(3, &bounds, &storage);

        assert!(holds(ClockOp::Less, &below, &at));
        assert!(!holds(ClockOp::Less, &at, &at));
        assert!(holds(ClockOp::LessOrEqual, &at, &at));
        assert!(holds(ClockOp::Equal, &at, &at));
        assert!(!holds(ClockOp::Equal, &below, &at));
        assert!(holds(ClockOp::GreaterOrEqual, &at, &at));
        assert!(holds(ClockOp::Greater, &above, &at));
        assert!(!holds(ClockOp::Greater, &at, &at));

        let constraint = PlaceConstraint::new(0, ClockOp::LessOrEqual, whole(2, &bounds, &storage));
        assert_eq!(constraint.holds(&[at][..], &bounds, &storage), Ok(true));
        assert_eq!(constraint.holds(&[][..], &bounds, &storage), Ok(false));
    }
}
