// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kani proofs for the range-inference interval kernel.

use super::{relate_interval, End, Interval, Machine, Relation, Stop};
use ix_trace_rs::trace;

/// The value of a machine-arithmetic step, which never stops.
fn done<T>(result: Result<T, Stop>) -> T {
    match result {
        Ok(value) => value,
        Err(_) => unreachable!("machine arithmetic does not stop"),
    }
}

fn any_interval() -> Interval<i64> {
    let end = || match kani::any::<u8>() % 3 {
        0 => End::NegativeInfinity,
        1 => End::Finite(kani::any_where(|value: &i64| (-8..=8).contains(value))),
        _ => End::PositiveInfinity,
    };
    let lower = end();
    let upper = end();
    kani::assume(lower <= upper);
    // Exclude singleton infinity markers: every admitted interval then has
    // at least one integer member, so set inclusion has an integer witness.
    kani::assume(lower != End::PositiveInfinity);
    kani::assume(upper != End::NegativeInfinity);
    Interval { lower, upper }
}

fn contains(interval: &Interval<i64>, value: i64) -> bool {
    interval.lower <= End::Finite(value) && End::Finite(value) <= interval.upper
}

fn contains_wide(interval: &Interval<i64>, value: i128) -> bool {
    let above_lower = match &interval.lower {
        End::NegativeInfinity => true,
        End::Finite(lower) => i128::from(*lower) <= value,
        End::PositiveInfinity => false,
    };
    let below_upper = match &interval.upper {
        End::NegativeInfinity => false,
        End::Finite(upper) => value <= i128::from(*upper),
        End::PositiveInfinity => true,
    };
    above_lower && below_upper
}

#[kani::proof]
#[kani::unwind(20)]
#[trace("FR-065-AC-10", "FR-065-AC-11")]
fn interval_add_is_sound() {
    let left = any_interval();
    let right = any_interval();
    let sum = done(left.add(&right, &Machine));
    let x = kani::any::<i64>();
    let y = kani::any::<i64>();
    if contains(&left, x) && contains(&right, y) {
        assert!(contains_wide(&sum, i128::from(x) + i128::from(y)));
    }
}

#[kani::proof]
#[kani::unwind(20)]
#[trace("FR-065-AC-10", "FR-065-AC-11")]
fn interval_mul_is_sound() {
    let left = any_interval();
    let right = any_interval();
    let product = done(left.mul(&right, &Machine));
    let x = kani::any::<i64>();
    let y = kani::any::<i64>();
    if contains(&left, x) && contains(&right, y) {
        assert!(contains_wide(&product, i128::from(x) * i128::from(y)));
    }
    assert_eq!(
        done(End::<i64>::Finite(0).mul(&End::PositiveInfinity, &Machine)),
        End::Finite(0)
    );
}

#[kani::proof]
#[kani::unwind(20)]
#[trace("FR-065-AC-10", "FR-065-AC-11")]
fn interval_negate_is_sound() {
    let interval = any_interval();
    let negated = done(interval.negate(&Machine));
    let value = kani::any::<i64>();
    if contains(&interval, value) {
        assert!(contains_wide(&negated, -i128::from(value)));
    }
    assert_eq!(done(negated.negate(&Machine)), interval);
}

#[kani::proof]
#[kani::unwind(20)]
#[trace("FR-065-AC-10", "FR-065-AC-11")]
fn interval_lattice_laws() {
    let left = any_interval();
    let right = any_interval();
    let value = kani::any::<i64>();
    let left_has = contains(&left, value);
    let right_has = contains(&right, value);
    assert_eq!(
        contains(&done(left.intersect(&right, &Machine)), value),
        left_has && right_has
    );
    assert!(!(left_has || right_has) || contains(&done(left.hull(&right, &Machine)), value));
    assert_eq!(
        left.within(&right),
        right.lower <= left.lower && left.upper <= right.upper
    );
    assert!(!left.within(&right) || !left_has || right_has);
    if !left.within(&right) {
        let outside = if left.lower < right.lower {
            match (&left.lower, &right.lower) {
                (End::Finite(value), _) => i128::from(*value),
                (End::NegativeInfinity, End::Finite(value)) => match &left.upper {
                    End::Finite(upper) if upper < value => i128::from(*upper),
                    _ => i128::from(*value) - 1,
                },
                _ => unreachable!(),
            }
        } else {
            match (&left.upper, &right.upper) {
                (End::Finite(value), _) => i128::from(*value),
                (End::PositiveInfinity, End::Finite(value)) => match &left.lower {
                    End::Finite(lower) if lower > value => i128::from(*lower),
                    _ => i128::from(*value) + 1,
                },
                _ => unreachable!(),
            }
        };
        assert!(contains_wide(&left, outside));
        assert!(!contains_wide(&right, outside));
    }
    assert!(done(left.intersect(&right, &Machine)).within(&left));
    assert!(done(left.intersect(&right, &Machine)).within(&right));
    assert!(left.within(&done(left.hull(&right, &Machine))));
    assert!(right.within(&done(left.hull(&right, &Machine))));
}

#[kani::proof]
#[kani::unwind(20)]
#[trace("FR-065-AC-11")]
fn interval_relate_keeps_satisfying_members() {
    let interval = any_interval();
    let literal = kani::any_where(|value: &i64| (-8..=8).contains(value));
    let value = kani::any::<i64>();
    let relation = match kani::any::<u8>() % 6 {
        0 => Relation::Less,
        1 => Relation::LessOrEqual,
        2 => Relation::Greater,
        3 => Relation::GreaterOrEqual,
        4 => Relation::Equal,
        _ => Relation::NotEqual,
    };
    let refined = done(relate_interval(
        done(interval.copy(&Machine)),
        relation,
        &literal,
        &Machine,
    ));
    let satisfies = match relation {
        Relation::Less => value < literal,
        Relation::LessOrEqual => value <= literal,
        Relation::Greater => value > literal,
        Relation::GreaterOrEqual => value >= literal,
        Relation::Equal => value == literal,
        Relation::NotEqual => value != literal,
    };
    if contains(&interval, value) && satisfies {
        assert!(contains(&refined, value));
    }
}
