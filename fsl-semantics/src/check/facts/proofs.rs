// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kani proofs for the range-inference interval kernel.

use super::{relate_interval, End, Interval, Relation};
use ix_trace_rs::trace;

fn any_interval() -> Interval<i64> {
    let end = || match kani::any::<u8>() % 3 {
        0 => End::NegativeInfinity,
        1 => End::Finite(kani::any_where(|value: &i64| (-8..=8).contains(value))),
        _ => End::PositiveInfinity,
    };
    let lower = end();
    let upper = end();
    kani::assume(lower <= upper);
    Interval { lower, upper }
}

fn contains(interval: &Interval<i64>, value: i64) -> bool {
    interval.lower <= End::Finite(value) && End::Finite(value) <= interval.upper
}

#[kani::proof]
#[kani::unwind(20)]
#[trace("FR-065-AC-10", "FR-065-AC-11")]
fn interval_add_is_sound() {
    let left = any_interval();
    let right = any_interval();
    let sum = left.add(&right);
    let x = kani::any_where(|value: &i64| (-8..=8).contains(value));
    let y = kani::any_where(|value: &i64| (-8..=8).contains(value));
    if contains(&left, x) && contains(&right, y) {
        assert!(contains(&sum, x + y));
    }
}

#[kani::proof]
#[kani::unwind(20)]
#[trace("FR-065-AC-10", "FR-065-AC-11")]
fn interval_mul_is_sound() {
    let left = any_interval();
    let right = any_interval();
    let product = left.mul(&right);
    let x = kani::any_where(|value: &i64| (-8..=8).contains(value));
    let y = kani::any_where(|value: &i64| (-8..=8).contains(value));
    if contains(&left, x) && contains(&right, y) {
        assert!(contains(&product, x * y));
    }
    assert_eq!(
        End::<i64>::Finite(0).mul(&End::PositiveInfinity),
        End::Finite(0)
    );
}

#[kani::proof]
#[kani::unwind(20)]
#[trace("FR-065-AC-10", "FR-065-AC-11")]
fn interval_negate_is_sound() {
    let interval = any_interval();
    let negated = interval.negate();
    for value in -8..=8 {
        if contains(&interval, value) {
            assert!(contains(&negated, -value));
        }
    }
    assert_eq!(negated.negate(), interval);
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
        contains(&left.intersect(&right), value),
        left_has && right_has
    );
    assert_eq!(contains(&left.hull(&right), value), left_has || right_has);
    assert_eq!(
        left.within(&right),
        right.lower <= left.lower && left.upper <= right.upper
    );
    assert!(!left.within(&right) || !left_has || right_has);
    assert!(left.intersect(&right).within(&left));
    assert!(left.intersect(&right).within(&right));
    assert!(left.within(&left.hull(&right)));
    assert!(right.within(&left.hull(&right)));
}

#[kani::proof]
#[kani::unwind(20)]
#[trace("FR-065-AC-11")]
fn interval_relate_keeps_satisfying_members() {
    let interval = any_interval();
    let literal = kani::any_where(|value: &i64| (-8..=8).contains(value));
    let relation = match kani::any::<u8>() % 6 {
        0 => Relation::Less,
        1 => Relation::LessOrEqual,
        2 => Relation::Greater,
        3 => Relation::GreaterOrEqual,
        4 => Relation::Equal,
        _ => Relation::NotEqual,
    };
    let refined = relate_interval(interval.clone(), relation, &literal);
    for value in -8..=8 {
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
}
