// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ownership and exact boundaries of task-region intersections.

use super::*;
use ix_trace_rs::trace;

fn cut(i: usize, j: usize, value: i64, strict: bool) -> Cut {
    (i, j, BigInt::from(value), strict)
}

#[trace("FR-238-AC-2", "FR-249-AC-8")]
#[test]
fn implied_sibling_cuts_borrow_even_an_owned_parent() {
    let parent: Cow<'_, Dbm> = Cow::Owned(Dbm::zero(2));
    let (region, meet) = narrowed_views(parent.as_ref(), parent.as_ref(), &[cut(1, 0, 3, false)])
        .expect("valid cut")
        .expect("nonempty");
    assert!(matches!(region, Cow::Borrowed(_)));
    assert!(matches!(meet, Cow::Borrowed(_)));
    assert!(std::ptr::eq(region.as_ref(), parent.as_ref()));
    assert!(std::ptr::eq(meet.as_ref(), parent.as_ref()));
    assert!(
        narrowed_views(parent.as_ref(), parent.as_ref(), &[cut(0, 1, 0, true)])
            .expect("valid strict cut")
            .is_none()
    );
    assert_eq!(parent.as_ref(), &Dbm::zero(2));
}

#[trace("FR-238-AC-2", "FR-249-AC-8")]
#[test]
fn tightening_siblings_own_distinct_matrices_and_keep_their_parent() {
    let parent: Cow<'_, Dbm> = Cow::Owned(Dbm::universe(2));
    let original = parent.as_ref().clone();
    let point = |value| {
        narrowed_views(
            parent.as_ref(),
            parent.as_ref(),
            &[cut(1, 0, value, false), cut(0, 1, -value, false)],
        )
        .expect("valid whole-clock class")
        .expect("nonempty")
    };
    let (one, meet_one) = point(1);
    let (two, meet_two) = point(2);
    assert!(matches!(one, Cow::Owned(_)));
    assert!(matches!(meet_one, Cow::Owned(_)));
    for (value, region, meet) in [(1, &one, &meet_one), (2, &two, &meet_two)] {
        assert_eq!(region.as_ref(), meet.as_ref());
        assert_eq!(region.bound(1, 0), Ok(&Bound::le(BigInt::from(value))));
        assert_eq!(region.bound(0, 1), Ok(&Bound::le(BigInt::from(-value))));
    }
    let (child, _) = narrowed_views(one.as_ref(), meet_one.as_ref(), &[cut(1, 0, 3, false)])
        .expect("implied child")
        .expect("nonempty");
    assert!(matches!(child, Cow::Borrowed(_)));
    assert!(std::ptr::eq(child.as_ref(), one.as_ref()));
    assert_eq!(parent.as_ref(), &original);
}

#[trace("FR-238-AC-2", "FR-238-AC-4")]
#[test]
fn saturated_and_strict_diagonal_meets_keep_their_correlations() {
    let region = Dbm::universe(3);
    let mut correlated = Dbm::zero(3);
    correlated.up();
    let (saturated, meet) = narrowed_views(
        &region,
        &correlated,
        &[cut(0, 1, -2, true), cut(0, 2, -2, true)],
    )
    .expect("valid saturated classes")
    .expect("nonempty");
    assert_eq!(saturated.bound(1, 2), Ok(&Bound::Infinite));
    assert_eq!(meet.bound(1, 2), Ok(&Bound::le(BigInt::zero())));
    assert_eq!(meet.bound(2, 1), Ok(&Bound::le(BigInt::zero())));
    assert!(
        narrowed_views(saturated.as_ref(), meet.as_ref(), &[cut(1, 2, 0, true)])
            .expect("strict diagonal")
            .is_none()
    );
    let (equal, _) = narrowed_views(
        saturated.as_ref(),
        meet.as_ref(),
        &[cut(1, 2, 0, false), cut(2, 1, 0, false)],
    )
    .expect("equal fractional parts")
    .expect("equality remains admitted");
    assert_eq!(equal.bound(1, 2), Ok(&Bound::le(BigInt::zero())));
}

#[trace("FR-238-AC-2")]
#[test]
fn empty_and_invalid_cut_controls_keep_the_existing_order() {
    let universe = Dbm::universe(2);
    let mut empty = universe.clone();
    empty
        .constrain(1, 0, Bound::lt(BigInt::zero()))
        .expect("valid empty cut");
    assert!(matches!(
        narrowed_views(&empty, &empty, &[cut(2, 0, 0, false)]),
        Err(super::super::dbm::DbmError::ClockOutOfRange { clock: 2, dim: 2 })
    ));
    assert!(narrowed_views(&universe, &empty, &[cut(1, 0, 3, false)])
        .expect("already empty meet")
        .is_none());
    let (region, meet) = narrowed_views(&empty, &universe, &[cut(0, 1, 0, false)])
        .expect("valid cut outside the subset invariant")
        .expect("an empty region alone does not prune");
    assert!(region.is_empty());
    assert!(!meet.is_empty());
    assert!(narrowed_views(
        &universe,
        &universe,
        &[cut(1, 0, 1, false), cut(0, 1, -2, false)],
    )
    .expect("sequential contradiction")
    .is_none());
    let (region, meet) = narrowed_views(&empty, &empty, &[])
        .expect("no cuts")
        .expect("no cut probes emptiness");
    assert!(region.is_empty() && meet.is_empty());
}
