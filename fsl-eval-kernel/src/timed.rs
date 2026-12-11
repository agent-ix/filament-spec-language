// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free data shared by timed automata and timed model evaluation.

use filament_exact::Rational;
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

/// A comparison between a clock value and an exact bound.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ClockOp {
    /// Strictly less than the bound.
    Less,
    /// Less than or equal to the bound.
    LessOrEqual,
    /// Equal to the bound.
    Equal,
    /// Greater than or equal to the bound.
    GreaterOrEqual,
    /// Strictly greater than the bound.
    Greater,
}

impl ClockOp {
    /// Whether `value` satisfies this comparison with `bound`.
    #[implements("FR-242-AC-1")]
    pub fn holds(self, value: &Rational, bound: &Rational) -> bool {
        match self {
            Self::Less => value < bound,
            Self::LessOrEqual => value <= bound,
            Self::Equal => value == bound,
            Self::GreaterOrEqual => value >= bound,
            Self::Greater => value > bound,
        }
    }
}

/// An atomic comparison over one clock-place index.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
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
    #[implements("FR-242-AC-1")]
    pub fn holds<V: ClockValues + ?Sized>(&self, values: &V) -> bool {
        values
            .clock_value(self.place)
            .is_some_and(|value| self.op.holds(value, &self.bound))
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::Integer;
    use ix_trace_rs::trace;

    use super::*;

    fn whole(value: i64) -> Rational {
        Rational::from_integer(Integer::from(value))
    }

    #[trace("FR-242-AC-1")]
    #[test]
    fn clock_comparisons_preserve_strict_closed_and_equal_boundaries() {
        let below = whole(1);
        let at = whole(2);
        let above = whole(3);

        assert!(ClockOp::Less.holds(&below, &at));
        assert!(!ClockOp::Less.holds(&at, &at));
        assert!(ClockOp::LessOrEqual.holds(&at, &at));
        assert!(ClockOp::Equal.holds(&at, &at));
        assert!(!ClockOp::Equal.holds(&below, &at));
        assert!(ClockOp::GreaterOrEqual.holds(&at, &at));
        assert!(ClockOp::Greater.holds(&above, &at));
        assert!(!ClockOp::Greater.holds(&at, &at));

        let constraint = PlaceConstraint::new(0, ClockOp::LessOrEqual, at.clone());
        assert!(constraint.holds(&[at.clone()][..]));
        assert!(!constraint.holds(&[][..]));
    }
}
