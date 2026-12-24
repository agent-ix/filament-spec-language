// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::owner_bound;
use super::*;
use crate::probability_certificate::ProbabilityBounds;
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

fn fraction(numerator: i64, denominator: u64) -> Rational {
    let fixture = FixtureContext::new();
    Rational::from_parts(
        &fixture_integer_value(i128::from(numerator)),
        &fixture_integer_value(i128::from(denominator)),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap()
}

fn valuation(clocks: Vec<Rational>) -> ClockValuation {
    let fixture = FixtureContext::new();
    ClockValuation::new(clocks, fixture.bounds(), fixture.storage()).unwrap()
}

fn assert_marginals(cell: &LawCell, fixed: &[(usize, Rational)], budget: &mut Budget<'_, '_>) {
    for (coordinate, value) in fixed {
        for (left, right, value) in [
            (
                *coordinate,
                0,
                crate::certificate::exact_ops::copy_rational(value, budget.meter).unwrap(),
            ),
            (
                0,
                *coordinate,
                crate::certificate::exact_ops::rational(
                    filament_exact::RationalArithmetic::Negate(value),
                    budget.meter,
                )
                .unwrap(),
            ),
        ] {
            if let Some((bound, strict)) = budget.bound(&cell.relation, left, right).unwrap() {
                let bound = Rational::from_parts(
                    &bound,
                    &Integer::one(),
                    budget.meter.bounds(),
                    budget.meter.storage(),
                )
                .unwrap();
                assert!(
                    if strict {
                        crate::certificate::exact_ops::order(&value, &bound, budget.meter)
                            .unwrap()
                            .is_lt()
                    } else {
                        !crate::certificate::exact_ops::order(&value, &bound, budget.meter)
                            .unwrap()
                            .is_gt()
                    },
                    "the independent coordinate interval admits the chosen point"
                );
            }
        }
    }
}

#[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
#[test]
fn reused_ready_coordinates_keep_strict_cross_origin_and_saturated_branch_membership() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 23;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let cases = [
        (
            vec![
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 2,
                },
            ],
            vec![
                (valuation(vec![fraction(1, 4), fraction(3, 4)]), Some(false)),
                (valuation(vec![fraction(3, 4), fraction(1, 4)]), None),
            ],
            false,
        ),
        (
            vec![ClockPlace::Saturated, ClockPlace::Saturated],
            vec![
                (
                    valuation(vec![fraction(1001, 4), fraction(1001, 4)]),
                    Some(true),
                ),
                (
                    valuation(vec![fraction(1001, 4), fraction(1003, 4)]),
                    Some(false),
                ),
                (
                    valuation(vec![fraction(1003, 4), fraction(1001, 4)]),
                    Some(false),
                ),
            ],
            true,
        ),
    ];
    for (places, points, saturated) in cases {
        let region = CheckerRegion::from_places(&[2, 2], &places).unwrap();
        let (mut cell, ages) =
            LawCell::new_for_actual_ready(&region, &[0, 1], &[2, 2], 2, 1, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        let branches = cell
            .split_age_equality(&ages[0], &ages[1], &mut budget)
            .unwrap();
        if saturated {
            assert_eq!(branches.len(), 3);
        }
        for (ready, expected) in points {
            let fixed = cell
                .ready_projection(&ready, None, 1, &mut budget)
                .unwrap()
                .unwrap();
            assert_eq!(
                fixed.len(),
                3,
                "zero and both original source origins remain fixed"
            );
            if saturated {
                assert!(
                    fixed
                        .iter()
                        .skip(1)
                        .all(|(_, value)| value.numerator().is_negative()),
                    "large native saturated ages retain negative origins without clamping"
                );
            }
            let mut matching = Vec::new();
            for (truth, branch) in &branches {
                let ordinary = branch.contains_ready(&ready, 1, &mut budget).unwrap();
                let reused = branch
                    .contains_ready_with_projection(&fixed, &mut budget)
                    .unwrap();
                assert_eq!(reused, ordinary);
                if reused {
                    matching.push(*truth);
                }
            }
            assert_eq!(
                matching,
                expected.into_iter().collect::<Vec<_>>(),
                "the same fixed Ready must still satisfy EACH current strict cross-origin relation"
            );
        }
    }
    let saturated = CheckerRegion::from_places(&[2], &[ClockPlace::Saturated]).unwrap();
    let (mut legacy, _) = LawCell::new(&saturated, &[0], &[2], 1, 1, &mut budget).unwrap();
    legacy.minimum(&[0], &mut budget).unwrap();
    let boundary = valuation(vec![fraction(1, 1)]);
    assert!(
        legacy
            .ready_projection(&boundary, None, 1, &mut budget)
            .unwrap()
            .is_none(),
        "the legacy Above mapping keeps the strict saturation boundary"
    );
    let above = valuation(vec![fraction(3, 2)]);
    let fixed = legacy
        .ready_projection(&above, None, 1, &mut budget)
        .unwrap()
        .unwrap();
    assert_eq!(
        fixed.len(),
        1,
        "a forgotten Above value does not acquire a source origin"
    );
    assert!(legacy.contains_ready(&above, 1, &mut budget).unwrap());
    assert!(legacy
        .contains_ready_with_projection(&fixed, &mut budget)
        .unwrap());
}

#[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
#[test]
fn reused_ready_owner_preserves_original_vector_denial_empty_cell_and_cancel() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 23;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(&[2], &[ClockPlace::Integer(0)]).unwrap();
    let (mut cell, _) =
        LawCell::new_for_actual_ready(&region, &[0], &[2], 1, 1, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    let ready = valuation(vec![fraction(0, 1)]);
    let fixed = cell
        .ready_projection(&ready, None, 1, &mut budget)
        .unwrap()
        .unwrap();
    let mut empty = cell.fork(&mut budget).unwrap();
    empty
        .bound(0, 0, &fixture_integer_value(-1), false, &mut budget)
        .unwrap();
    assert!(empty.relation.is_empty());
    let spent = *budget.storage;
    budget.limits.storage_bytes = spent;
    let bytes =
        u64::try_from(cell.proposals[0] * std::mem::size_of::<(usize, Rational)>()).unwrap();
    assert!(
        matches!(cell.ready_projection(&ready, None, 1, &mut budget),
            Err(Error::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound, actual })
                if bound == spent && actual == spent + bytes)
    );
    assert_eq!(
        *budget.storage, spent,
        "the original fixed-coordinate vector stops before allocation"
    );
    assert!(!empty
        .contains_ready_with_projection(&fixed, &mut budget)
        .unwrap());
    assert_eq!(*budget.storage, spent);
    cancel.cancel(filament_exact::CancelCause::Deadline);
    cancel.cancel(filament_exact::CancelCause::Requested);
    for branch in [&cell, &empty] {
        assert!(matches!(
            branch.contains_ready_with_projection(&fixed, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
    }
    assert!(matches!(
        cell.ready_projection(&ready, None, 1, &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
    ));
    assert_eq!(*budget.storage, spent);
}

#[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn consumed_native_atom_keeps_every_strict_partition_and_final_original_storage() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 23;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
    let (mut cell, ages) = LawCell::new(&region, &[0], &[3], 1, 1, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    let atom = PlaceConstraint::new(
        0,
        filament_checked::model::task::ClockOp::Equal,
        fraction(1, 1),
    );
    let borrowed = cell.split_atom(None, &ages, &atom, 1, &mut budget).unwrap();
    let proposals = cell.proposals.as_ptr();
    let source_ages = cell.source_ages.as_ptr();
    let consumed = cell
        .split_atom_owned(None, &ages, &atom, 1, &mut budget)
        .unwrap();
    assert_eq!(consumed.len(), 3);
    assert_eq!(
        consumed.iter().map(|(truth, _)| *truth).collect::<Vec<_>>(),
        vec![true, false, false]
    );
    assert_eq!(consumed[2].1.proposals.as_ptr(), proposals);
    assert_eq!(consumed[2].1.source_ages.as_ptr(), source_ages);
    let ready = valuation(vec![fraction(0, 1)]);
    for elapsed in [
        fraction(0, 1),
        fraction(1, 2),
        fraction(1, 1),
        fraction(3, 2),
        fraction(2, 1),
    ] {
        let mut old_matches = Vec::new();
        let mut new_matches = Vec::new();
        for ((old_truth, old), (new_truth, new)) in borrowed.iter().zip(&consumed) {
            let old_holds = old
                .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
                .unwrap();
            let new_holds = new
                .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
                .unwrap();
            assert_eq!(new_holds, old_holds);
            if old_holds {
                old_matches.push(*old_truth);
            }
            if new_holds {
                new_matches.push(*new_truth);
            }
        }
        assert_eq!(old_matches, vec![elapsed == fraction(1, 1)]);
        assert_eq!(
            new_matches, old_matches,
            "consumption cannot omit either strict false side"
        );
    }
}

#[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn consumed_native_atom_preserves_spent_prefix_and_first_denial_before_cancel() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 23;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
    let (mut cell, ages) = LawCell::new(&region, &[0], &[3], 1, 1, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    let cancelled = cell.fork(&mut budget).unwrap();
    let spent = *budget.storage;
    budget.limits.storage_bytes = spent;
    let bytes = u64::try_from(3 * std::mem::size_of::<(bool, LawCell)>()).unwrap();
    let atom = PlaceConstraint::new(
        0,
        filament_checked::model::task::ClockOp::Equal,
        fraction(1, 1),
    );
    assert!(
        matches!(cell.split_atom_owned(None, &ages, &atom, 1, &mut budget),
            Err(Error::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound, actual })
                if bound == spent && actual == spent + bytes)
    );
    assert_eq!(
        *budget.storage, spent,
        "result-vector refusal precedes any branch acquisition"
    );
    cancel.cancel(filament_exact::CancelCause::Deadline);
    cancel.cancel(filament_exact::CancelCause::Requested);
    assert!(matches!(
        cancelled.split_atom_owned(None, &ages, &atom, 1, &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
    ));
    assert_eq!(*budget.storage, spent);
}

#[trace("FR-204-AC-45", "FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
#[test]
fn native_truth_only_age_intersection_matches_full_partition_without_false_branch_storage() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 23;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
    let (mut cell, ages) = LawCell::new(&region, &[0], &[3], 1, 1, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    let fixed = Age::Fixed(fixture_integer_value(1));
    let all = cell
        .split_age_equality(&ages[0], &fixed, &mut budget)
        .unwrap();
    assert_eq!(all.len(), 3);
    let mut equal = cell.fork(&mut budget).unwrap();
    assert!(equal
        .constrain_age_equality(&ages[0], &fixed, &mut budget)
        .unwrap());
    let ready = valuation(vec![fraction(0, 1)]);
    for elapsed in [fraction(1, 2), fraction(1, 1), fraction(3, 2)] {
        let expected = all.iter().filter(|(truth, _)| *truth).any(|(_, branch)| {
            branch
                .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
                .unwrap()
        });
        assert_eq!(
            equal
                .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
                .unwrap(),
            expected
        );
        assert_eq!(expected, elapsed == fraction(1, 1));
    }
    let spent = *budget.storage;
    assert!(cell
        .constrain_age_equality(&ages[0], &ages[0], &mut budget)
        .unwrap());
    assert_eq!(
        *budget.storage, spent,
        "entailed equality acquires no discarded false partitions"
    );
    // The full partition takes its result vector from the check's owner.
    let bytes = u64::try_from(3 * std::mem::size_of::<(bool, LawCell)>()).unwrap();
    let check = budget.meter;
    let fill = owner_bound::leave(check, bytes - 1);
    let record = owner_bound::stop(
        check,
        cell.split_age_equality(&ages[0], &ages[0], &mut budget),
    );
    assert_eq!(
        owner_bound::needed(&record),
        Some(check.storage().bound() + 1)
    );
    drop(fill);
    assert!(
        cell.constrain_age_equality(&Age::Above(fixture_integer_value(2)), &ages[0], &mut budget)
            .is_err(),
        "forgotten saturation cannot be promoted to equality"
    );
    cancel.cancel(filament_exact::CancelCause::Deadline);
    assert!(matches!(
        cell.constrain_age_equality(&ages[0], &ages[0], &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
    ));
    assert_eq!(*budget.storage, spent);
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-18")]
#[test]
fn original_ready_projection_keeps_the_winner_existential_before_minimum() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(
        &[2, 2],
        &[
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            ClockPlace::Open {
                integer: 0,
                class: 2,
            },
        ],
    )
    .unwrap();
    let (mut cell, _) = LawCell::new(&region, &[0, 1], &[2, 2], 2, 2, &mut budget).unwrap();
    let ready = valuation(vec![fraction(1, 4), fraction(3, 4)]);
    let reversed = valuation(vec![fraction(3, 4), fraction(1, 4)]);
    assert!(cell.original_tie.is_empty());
    assert!(cell.contains_ready(&ready, 1, &mut budget).unwrap());
    assert!(!cell.contains_ready(&reversed, 1, &mut budget).unwrap());
    assert!(
        !cell
            .contains_ready_fire(&ready, &fraction(1, 2), 1, &mut budget)
            .unwrap(),
        "a fixed fire still requires an original minimum"
    );
    cell.minimum(&[0], &mut budget).unwrap();
    cell.bound(
        0,
        cell.winner,
        &fixture_integer_value(i128::from(-i64::try_from(cell.shift).unwrap())),
        true,
        &mut budget,
    )
    .unwrap();
    cell.bound(
        cell.winner,
        0,
        &fixture_integer_value(i128::try_from(cell.shift + 1).unwrap()),
        true,
        &mut budget,
    )
    .unwrap();
    assert!(cell.contains_ready(&ready, 1, &mut budget).unwrap());
    assert!(cell
        .contains_ready_fire(&ready, &fraction(1, 2), 1, &mut budget)
        .unwrap());
    for elapsed in [fraction(0, 1), fraction(1, 1)] {
        assert!(!cell
            .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
            .unwrap());
    }
    assert!(
        cell.contains_ready(&ready, 1, &mut budget).unwrap(),
        "an incompatible supplied firing time cannot remove an existential source fiber"
    );
    assert!(
        !cell.contains_ready(&reversed, 1, &mut budget).unwrap(),
        "source origins remain fixed jointly even while firing is existential"
    );
}

#[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
#[test]
fn original_ready_projection_retains_spent_prefix_and_first_cancellation() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 29;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(
        &[2],
        &[ClockPlace::Open {
            integer: 0,
            class: 1,
        }],
    )
    .unwrap();
    let (cell, _) = LawCell::new(&region, &[0], &[2], 1, 1, &mut budget).unwrap();
    let ready = valuation(vec![fraction(1, 4)]);
    let prefix = *budget.storage;
    assert!(cell.contains_ready(&ready, 1, &mut budget).unwrap());
    let bytes = *budget.storage - prefix;
    assert!(bytes > 0 && prefix > 29);
    let spent = *budget.storage;
    budget.limits.storage_bytes = spent + bytes - 1;
    assert!(matches!(
        cell.contains_ready(&ready, 1, &mut budget),
        Err(Error::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            ..
        })
    ));
    assert_eq!(*budget.storage, spent);
    budget.limits.storage_bytes = spent + bytes;
    assert!(cell.contains_ready(&ready, 1, &mut budget).unwrap());
    assert_eq!(*budget.storage, spent + bytes);
    let spent = *budget.storage;
    budget.limits.storage_bytes = spent;
    cancel.cancel(filament_exact::CancelCause::Deadline);
    assert!(matches!(
        cell.contains_ready(&ready, 1, &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
    ));
    cancel.cancel(filament_exact::CancelCause::Requested);
    assert!(matches!(
        cell.contains_ready(&ready, 1, &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
    ));
    assert_eq!(*budget.storage, spent);
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-18")]
#[test]
fn original_ready_fire_membership_checks_joint_strict_origin_and_winner_constraints() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(
        &[2, 2],
        &[
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            ClockPlace::Open {
                integer: 0,
                class: 2,
            },
        ],
    )
    .unwrap();
    let (mut cell, ages) = LawCell::new(&region, &[0, 1], &[2, 2], 2, 2, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    let (Age::Origin(left), Age::Origin(right)) = (&ages[0], &ages[1]) else {
        panic!("real source origins");
    };
    let valid = valuation(vec![fraction(1, 4), fraction(3, 4)]);
    assert!(cell
        .contains_ready_fire(&valid, &fraction(1, 2), 1, &mut budget)
        .unwrap());
    let swapped = valuation(vec![fraction(3, 4), fraction(1, 4)]);
    assert_marginals(
        &cell,
        &[
            (*left, fraction(5, 4)),
            (*right, fraction(7, 4)),
            (cell.winner, fraction(5, 2)),
        ],
        &mut budget,
    );
    assert!(
        !cell
            .contains_ready_fire(&swapped, &fraction(1, 2), 1, &mut budget)
            .unwrap(),
        "opposite source fraction order fails only the joint origin relation"
    );
    // The fired age of the first clock is strictly below 1. Its source
    // and winning-time intervals separately still admit the boundary.
    cell.bound(
        cell.winner,
        *left,
        &fixture_integer_value(1),
        true,
        &mut budget,
    )
    .unwrap();
    assert!(cell
        .contains_ready_fire(&valid, &fraction(1, 2), 1, &mut budget)
        .unwrap());
    assert_marginals(
        &cell,
        &[
            (*left, fraction(7, 4)),
            (*right, fraction(5, 4)),
            (cell.winner, fraction(11, 4)),
        ],
        &mut budget,
    );
    assert!(
        !cell
            .contains_ready_fire(&valid, &fraction(3, 4), 1, &mut budget)
            .unwrap(),
        "strict origin/winner equality is not admitted through closure or separate intervals"
    );
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-18", "FR-204-AC-45")]
#[test]
fn original_ready_fire_membership_retains_nonintegral_source_mapping_and_scale() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(
        &[4, 4],
        &[
            ClockPlace::Integer(1),
            ClockPlace::Open {
                integer: 2,
                class: 1,
            },
        ],
    )
    .unwrap();
    let (mut cell, mut ages) = LawCell::new(&region, &[0, 1], &[4, 4], 2, 2, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    ages[0] = Age::Inactive;
    ages[1] = Age::Fixed(fixture_integer_value(77));
    let actual = valuation(vec![fraction(1, 2), fraction(5, 4)]);
    assert!(
        cell.contains_ready_fire(&actual, &fraction(1, 8), 2, &mut budget)
            .unwrap(),
        "later Ready and fire times need not be integral in physical or scaled units"
    );
    assert!(
        !cell
            .contains_ready_fire(
                &valuation(vec![fraction(3, 4), fraction(5, 4)]),
                &fraction(1, 8),
                2,
                &mut budget
            )
            .unwrap(),
        "the exact original point equality is retained"
    );
    let (mut reordered, _) = LawCell::new(&region, &[1, 0], &[4, 4], 2, 2, &mut budget).unwrap();
    reordered.minimum(&[0], &mut budget).unwrap();
    assert!(
        reordered
            .contains_ready_fire(
                &valuation(vec![fraction(5, 4), fraction(1, 2)]),
                &fraction(1, 8),
                2,
                &mut budget,
            )
            .unwrap(),
        "native live order is retained independently of all-slot order"
    );
    let copied = cell.fork(&mut budget).unwrap();
    assert_eq!(copied.source_ages, cell.source_ages);
    assert!(copied
        .contains_ready_fire(&actual, &fraction(1, 8), 2, &mut budget)
        .unwrap());
    assert!(
        cell.contains_initial_fire(&fraction(1, 8), 2, &mut budget)
            .is_err(),
        "a later Ready remains outside the initial wrapper"
    );
    assert!(!cell
        .contains_ready_fire(&actual, &fraction(1, 8), 0, &mut budget)
        .unwrap());
    assert!(cell
        .contains_ready_fire(
            &valuation(vec![fraction(1, 2)]),
            &fraction(1, 8),
            2,
            &mut budget
        )
        .is_err());
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-18")]
#[test]
fn original_ready_fire_membership_ignores_absent_slots_and_keeps_strict_saturation() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region =
        CheckerRegion::from_places(&[3, 2], &[ClockPlace::Integer(0), ClockPlace::Saturated])
            .unwrap();
    let (mut cell, _) = LawCell::new(&region, &[1, 3], &[3, 2], 4, 1, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    assert_eq!(
        cell.source_ages,
        vec![
            Age::Inactive,
            Age::Origin(1),
            Age::Inactive,
            Age::Above(fixture_integer_value(1))
        ]
    );
    let actual = valuation(vec![
        fraction(99, 1),
        fraction(0, 1),
        fraction(-7, 1),
        fraction(3, 2),
    ]);
    assert!(
        cell.contains_ready_fire(&actual, &fraction(1, 3), 1, &mut budget)
            .unwrap(),
        "absent native slots create no advancing origin and SAT retains its actual inequality"
    );
    assert!(
        !cell
            .contains_ready_fire(
                &valuation(vec![
                    fraction(99, 1),
                    fraction(0, 1),
                    fraction(-7, 1),
                    fraction(1, 1),
                ]),
                &fraction(1, 3),
                1,
                &mut budget
            )
            .unwrap(),
        "the saturation threshold itself is not saturated"
    );
    assert!(
        !cell
            .contains_ready_fire(
                &valuation(vec![
                    fraction(99, 1),
                    fraction(1, 1),
                    fraction(-7, 1),
                    fraction(3, 2),
                ]),
                &fraction(1, 3),
                1,
                &mut budget
            )
            .unwrap(),
        "the live slot is not a compacted or absent slot"
    );
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-18")]
#[test]
fn original_initial_fire_wrapper_matches_the_joint_zero_point_owner() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region =
        CheckerRegion::from_places(&[3, 3], &[ClockPlace::Integer(0), ClockPlace::Integer(0)])
            .unwrap();
    let (mut cell, _) = LawCell::new(&region, &[0, 2], &[3, 3], 3, 2, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    cell.bound(
        0,
        cell.winner,
        &fixture_integer_value(i128::from(-i64::try_from(cell.shift).unwrap())),
        true,
        &mut budget,
    )
    .unwrap();
    cell.bound(
        cell.winner,
        0,
        &fixture_integer_value(i128::try_from(cell.shift + 1).unwrap()),
        true,
        &mut budget,
    )
    .unwrap();
    let point = valuation(vec![fraction(0, 1), fraction(99, 1), fraction(0, 1)]);
    for (delay, accepted) in [
        (fraction(0, 1), false),
        (fraction(1, 2), true),
        (fraction(1, 1), false),
    ] {
        assert_eq!(
            cell.contains_ready_fire(&point, &delay, 1, &mut budget)
                .unwrap(),
            accepted
        );
        assert_eq!(
            cell.contains_initial_fire(&delay, 1, &mut budget).unwrap(),
            accepted,
            "the zero-point wrapper keeps the same strict and existential law"
        );
    }
}

#[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
#[test]
fn original_ready_fire_membership_retains_spent_prefix_and_first_native_stops() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 17;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(
        &[2],
        &[ClockPlace::Open {
            integer: 0,
            class: 1,
        }],
    )
    .unwrap();
    let (mut cell, _) = LawCell::new(&region, &[0], &[2], 1, 2, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    budget.work(7).unwrap();
    let ready = valuation(vec![fraction(1, 4)]);
    let delay = fraction(1, 2);
    let prefix = *budget.storage;
    assert!(prefix > 17);
    assert!(cell
        .contains_ready_fire(&ready, &delay, 1, &mut budget)
        .unwrap());
    let bytes = *budget.storage - prefix;
    assert!(bytes > 0);
    let spent = *budget.storage;
    budget.limits.storage_bytes = spent + bytes - 1;
    assert!(
        matches!(cell.contains_ready_fire(&ready, &delay, 1, &mut budget),
            Err(Error::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound, actual })
                if bound == spent + bytes - 1 && actual == spent + bytes)
    );
    assert_eq!(
        *budget.storage, spent,
        "the point buffer is denied before any growth"
    );
    budget.limits.storage_bytes = spent + bytes;
    assert!(cell
        .contains_ready_fire(&ready, &delay, 1, &mut budget)
        .unwrap());
    assert_eq!(*budget.storage, spent + bytes);
    let original_bits = budget.limits.scalar_bits;
    budget.limits.scalar_bits = 1;
    let spent = *budget.storage;
    assert!(matches!(
        cell.contains_ready_fire(&ready, &delay, 1, &mut budget),
        Err(Error::Limit {
            limit: ProbabilityDocumentLimit::RationalBits,
            bound: 1,
            ..
        })
    ));
    assert_eq!(
        *budget.storage, spent,
        "input representation refusal precedes staging"
    );
    budget.limits.scalar_bits = original_bits;
    cancel.cancel(filament_exact::CancelCause::Requested);
    assert!(matches!(
        cell.contains_ready_fire(&ready, &delay, 1, &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Requested))
    ));
    assert_eq!(*budget.storage, spent);
}

#[trace("FR-196-AC-30", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
#[test]
fn original_fire_membership_preserves_strict_rational_time_and_existential_proposals() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let ready = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
    let (mut cell, _) = LawCell::new(&ready, &[0], &[3], 1, 2, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    cell.bound(
        0,
        cell.winner,
        &fixture_integer_value(i128::from(-i64::try_from(cell.shift).unwrap())),
        true,
        &mut budget,
    )
    .unwrap();
    cell.bound(
        cell.winner,
        0,
        &fixture_integer_value(i128::try_from(cell.shift + 1).unwrap()),
        true,
        &mut budget,
    )
    .unwrap();
    assert!(
        cell.contains_initial_fire(&fraction(1, 2), 1, &mut budget)
            .unwrap(),
        "the second proposal remains existentially later than the rational winner"
    );
    for endpoint in [0_u64, 1_u64] {
        assert!(
            !cell
                .contains_initial_fire(
                    &fraction(i64::try_from(endpoint).unwrap(), 1),
                    1,
                    &mut budget
                )
                .unwrap(),
            "strict source boundaries are not replaced by their closure"
        );
    }
    let later = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(1)]).unwrap();
    let (mut later, _) = LawCell::new(&later, &[0], &[3], 1, 1, &mut budget).unwrap();
    later.minimum(&[0], &mut budget).unwrap();
    assert!(
        later
            .contains_initial_fire(&fraction(1, 1), 1, &mut budget)
            .is_err(),
        "a later Ready point is not silently substituted for the original zero point"
    );
}

#[trace("FR-204-AC-45", "FSpec-FR-725-AC-16")]
#[test]
fn general_law_cell_bounds_fund_only_the_copy_the_constraint_uses() {
    let cancel = Cancel::new();
    let mut limits = crate::probability_certificate::document::tests::limits();
    limits.scalar_bits = 65_536;
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 23;
    let relation = Zone::universe(2, meter).unwrap();
    let array = u64::try_from(4 * std::mem::size_of::<Option<Integer>>()).unwrap();
    let mut cell = LawCell {
        relation,
        shift: 0,
        proposals: vec![1],
        winner: 1,
        original_tie: vec![1],
        source_ages: Vec::new(),
    };
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    // Nonnegativity already implies 0-x <= 0; no matrix copy occurs.
    budget.limits.storage_bytes = *budget.storage;
    cell.bound(0, 1, &fixture_integer_value(0), false, &mut budget)
        .unwrap();
    assert_eq!(*budget.storage, 23);
    let original = cell.relation.copy(meter).unwrap();
    budget.limits.storage_bytes = *budget.storage + array - 1;
    assert!(matches!(
        cell.bound(1, 0, &fixture_integer_value(2), false, &mut budget),
        Err(Error::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            ..
        })
    ));
    assert_eq!(*budget.storage, 23);
    assert_eq!(cell.relation, original);
    budget.limits.storage_bytes += 1;
    cell.bound(1, 0, &fixture_integer_value(2), false, &mut budget)
        .unwrap();
    assert_eq!(
        *budget.storage,
        23 + array,
        "inline cells do not allocate the configured 65536-bit maximum"
    );
    let closed = cell.relation.copy(meter).unwrap();
    // Repeating the same bound remains a no-copy operation at a spent ceiling.
    cell.bound(1, 0, &fixture_integer_value(2), false, &mut budget)
        .unwrap();
    assert_eq!(*budget.storage, 23 + array);
    budget.limits.storage_bytes = *budget.storage;
    budget
        .constrain(&mut cell.relation, 1, 0, &fixture_integer_value(2), false)
        .unwrap();
    assert_eq!(
        *budget.storage,
        23 + array,
        "corner constraints reuse the same actual-copy owner"
    );
    let fork_bytes = array + 2 * u64::try_from(std::mem::size_of::<usize>()).unwrap();
    budget.limits.storage_bytes = *budget.storage + fork_bytes;
    let fork = cell.fork(&mut budget).unwrap();
    assert_eq!(fork.relation, closed);
    assert_eq!(fork.proposals, cell.proposals);
    assert_eq!(fork.original_tie, cell.original_tie);
    assert_eq!(*budget.storage, 23 + array + fork_bytes);
    cancel.cancel(filament_exact::CancelCause::Deadline);
    assert!(matches!(
        cell.bound(1, 0, &fixture_integer_value(2), false, &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
    ));
    assert_eq!(cell.relation, closed);
}

#[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
#[test]
fn general_workload_two_proposals_share_original_origins_and_distinguish_open_windows() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(
        &[2, 2],
        &[
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
        ],
    )
    .unwrap();
    let (base, ages) = LawCell::new(&region, &[0, 1], &[2, 2], 2, 1, &mut budget).unwrap();
    let (Age::Origin(left), Age::Origin(right)) = (&ages[0], &ages[1]) else {
        panic!("original live origins");
    };
    let mut a = base.fork(&mut budget).unwrap();
    let q = a.proposals[0];
    a.bound(q, *left, &fixture_integer_value(1), false, &mut budget)
        .unwrap();
    a.bound(*left, q, &fixture_integer_value(-1), false, &mut budget)
        .unwrap();
    let mut b = base.fork(&mut budget).unwrap();
    b.bound(q, *right, &fixture_integer_value(1), false, &mut budget)
        .unwrap();
    b.bound(*right, q, &fixture_integer_value(-1), false, &mut budget)
        .unwrap();
    assert!(
        a.same_unique_proposal(&b, 0, &mut budget).unwrap(),
        "different origin names denote the same exact point throughout this source region"
    );
    let mut another = base.fork(&mut budget).unwrap();
    another.given(0, 1, &mut budget).unwrap();
    assert!(
        !a.same_unique_proposal(&another, 0, &mut budget).unwrap(),
        "distinct lawful point windows are residual choices"
    );
    assert!(
        !base.same_unique_proposal(&base, 0, &mut budget).unwrap(),
        "an interval is not made deterministic by a shared rounded corner"
    );
    let mut empty = base.fork(&mut budget).unwrap();
    empty
        .bound(*left, 0, &fixture_integer_value(0), false, &mut budget)
        .unwrap();
    assert!(
        empty
            .same_unique_proposal(&another, 0, &mut budget)
            .unwrap(),
        "empty same-Ready intersections contribute no alternative"
    );
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-18")]
#[test]
fn general_law_cell_strict_free_winner_keeps_its_original_law_at_a_rounded_given_endpoint() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(&[], &[]).unwrap();
    let (mut cell, ages) = LawCell::new(&region, &[], &[], 0, 2, &mut budget).unwrap();
    assert!(ages.is_empty());
    cell.given(0, 1, &mut budget).unwrap();
    cell.minimum(&[1], &mut budget).unwrap();
    // The free proposal is strictly positive and below the fixed Given1.
    let free = cell.proposals[1];
    cell.bound(
        0,
        free,
        &fixture_integer_value(i128::from(-i64::try_from(cell.shift).unwrap())),
        true,
        &mut budget,
    )
    .unwrap();
    assert!(cell
        .commit_region(
            ClockPlace::Open {
                integer: 0,
                class: 1
            },
            1,
            &mut budget
        )
        .unwrap());
    let closed = cell.close_lawful(&mut budget).unwrap().unwrap();
    assert_eq!(closed.original_tie, vec![1]);
    let mut endpoint = closed.relation;
    let one = fixture_integer_value(i128::try_from(cell.shift + 1).unwrap());
    endpoint.constrain(free, 0, &one, false, meter).unwrap();
    endpoint
        .constrain(
            0,
            free,
            &fixture_integer_value(i128::from(-i64::try_from(cell.shift + 1).unwrap())),
            false,
            meter,
        )
        .unwrap();
    assert!(
        !endpoint.is_empty(),
        "the same numerical endpoint can contain the original strict winner"
    );
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn general_law_cell_contradictory_whole_strict_cells_do_not_acquire_closure_edges() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region = CheckerRegion::from_places(&[], &[]).unwrap();
    let (mut cell, _) = LawCell::new(&region, &[], &[], 0, 2, &mut budget).unwrap();
    cell.given(0, 1, &mut budget).unwrap();
    cell.given(1, 1, &mut budget).unwrap();
    cell.minimum(&[1], &mut budget).unwrap();
    assert!(cell.close_lawful(&mut budget).unwrap().is_none());
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-14", "FSpec-FR-725-AC-18")]
#[test]
fn general_law_cell_prefire_region_authenticates_joint_model_commit_fraction_order() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let source = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
    let (mut cell, ages) = LawCell::new(&source, &[0], &[3], 1, 2, &mut budget).unwrap();
    cell.given(0, 1, &mut budget).unwrap();
    cell.minimum(&[1], &mut budget).unwrap();
    let honest = CheckerRegion::from_places(
        &[3, 2],
        &[
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
        ],
    )
    .unwrap();
    let forged = CheckerRegion::from_places(
        &[3, 2],
        &[
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            ClockPlace::Open {
                integer: 0,
                class: 2,
            },
        ],
    )
    .unwrap();
    let mut altered = cell.fork(&mut budget).unwrap();
    assert!(cell
        .prefire_region(&honest, &[0], &[3, 2], &ages, 1, &mut budget)
        .unwrap());
    assert!(!altered
        .prefire_region(&forged, &[0], &[3, 2], &ages, 1, &mut budget)
        .unwrap());
}

#[trace(
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FR-204-AC-20"
)]
#[test]
fn actual_saturated_source_origins_preserve_values_larger_than_shift() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let region =
        CheckerRegion::from_places(&[2, 2], &[ClockPlace::Saturated, ClockPlace::Saturated])
            .unwrap();
    let (_, old) = LawCell::new(&region, &[0, 1], &[2, 2], 2, 1, &mut budget).unwrap();
    assert!(old.iter().all(|age| matches!(age, Age::Above(_))));
    let (mut cell, ages) =
        LawCell::new_for_actual_ready(&region, &[0, 1], &[2, 2], 2, 1, &mut budget).unwrap();
    assert!(ages.iter().all(|age| matches!(age, Age::Origin(_))));
    cell.minimum(&[0], &mut budget).unwrap();
    let equal = valuation(vec![fraction(1001, 4), fraction(1001, 4)]);
    let distinct = valuation(vec![fraction(1001, 4), fraction(1003, 4)]);
    assert!(cell.contains_ready(&equal, 1, &mut budget).unwrap());
    assert!(
        cell.contains_ready(&distinct, 1, &mut budget).unwrap(),
        "both origins are negative; saturation cannot clamp either actual age"
    );
    let split = cell
        .split_age_equality(&ages[0], &ages[1], &mut budget)
        .unwrap();
    for (ready, expected) in [(&equal, true), (&distinct, false)] {
        let mut matches = Vec::new();
        for (truth, branch) in &split {
            if branch
                .contains_ready_fire(ready, &fraction(7, 4), 1, &mut budget)
                .unwrap()
            {
                matches.push(*truth);
            }
        }
        assert_eq!(matches, vec![expected], "old saturated source identities keep their exact native value equality at a later event");
    }
    let reset = Age::Fixed(fixture_integer_value(0));
    let mut legal = 0;
    for (truth, branch) in cell
        .split_age_equality(&ages[0], &reset, &mut budget)
        .unwrap()
    {
        if branch.contains_ready(&distinct, 1, &mut budget).unwrap() {
            legal += 1;
            assert!(
                !truth,
                "a nonnegative wait cannot equate a large carried source age with reset0"
            );
        }
    }
    assert_eq!(legal, 1);
}

#[trace(
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FR-204-AC-20"
)]
#[test]
fn symbolic_native_age_equality_partitions_one_joint_source_and_winner() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 23;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let source = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
    let (mut cell, ages) = LawCell::new(&source, &[0], &[3], 1, 1, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    let branches = cell
        .split_age_equality(&ages[0], &Age::Fixed(fixture_integer_value(1)), &mut budget)
        .unwrap();
    assert_eq!(branches.len(), 3);
    let ready = valuation(vec![fraction(0, 1)]);
    for elapsed in [
        fraction(0, 1),
        fraction(1, 2),
        fraction(1, 1),
        fraction(3, 2),
        fraction(2, 1),
    ] {
        let mut matches = Vec::new();
        for (truth, branch) in &branches {
            if branch
                .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
                .unwrap()
            {
                matches.push(*truth);
            }
        }
        assert_eq!(
            matches,
            vec![elapsed == fraction(1, 1)],
            "strict inequality sides cannot overlap equality"
        );
    }
    assert!(
        cell.split_age_equality(&Age::Above(fixture_integer_value(2)), &ages[0], &mut budget)
            .is_err(),
        "a forgotten saturated value cannot acquire an equality witness"
    );
    let spent = *budget.storage;
    cancel.cancel(filament_exact::CancelCause::Deadline);
    budget.limits.storage_bytes = spent;
    assert!(matches!(
        cell.split_age_equality(&ages[0], &ages[0], &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
    ));
    let atom = PlaceConstraint::new(
        0,
        filament_checked::model::task::ClockOp::Equal,
        fraction(1, 1),
    );
    assert!(matches!(
        cell.split_atom(None, &ages, &atom, 1, &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
    ));
    cancel.cancel(filament_exact::CancelCause::Requested);
    assert!(matches!(
        cell.split_age_equality(&ages[0], &ages[0], &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
    ));
    assert_eq!(*budget.storage, spent);
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn general_law_cell_original_equality_atom_has_disjoint_complete_strict_branches() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let source = CheckerRegion::from_places(&[5], &[ClockPlace::Integer(0)]).unwrap();
    let (mut cell, ages) = LawCell::new(&source, &[0], &[5], 1, 2, &mut budget).unwrap();
    cell.given(0, 4, &mut budget).unwrap();
    cell.minimum(&[1], &mut budget).unwrap();
    let atom = PlaceConstraint::new(
        0,
        filament_checked::model::task::ClockOp::Equal,
        fraction(1, 1),
    );
    let branches = cell.split_atom(None, &ages, &atom, 2, &mut budget).unwrap();
    assert_eq!(
        branches.len(),
        3,
        "x=1, x<1 and x>1 all have lawful waits before Given2"
    );
    for ticks in 0..=4_u64 {
        let mut matches = 0;
        for (truth, branch) in &branches {
            let mut point = branch.fork(&mut budget).unwrap();
            point
                .equal_constant(
                    point.winner,
                    &fixture_integer_value(i128::try_from(point.shift + ticks).unwrap()),
                    &mut budget,
                )
                .unwrap();
            if !point.relation.is_empty() {
                matches += 1;
                assert_eq!(*truth, ticks == 2);
            }
        }
        assert_eq!(
            matches,
            usize::from(ticks < 4),
            "original strict minimum at tick {ticks}"
        );
    }
}
#[trace("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
#[test]
fn general_causal_assignment_preserves_the_original_law_on_both_sides_of_one_rounded_endpoint() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let source = CheckerRegion::from_places(&[], &[]).unwrap();
    let zero = fraction(0, 1);
    let one = fraction(1, 1);
    let two = fraction(2, 1);
    let eta = fraction(1, 16);
    // No model ages: [0, absolute plan anchor, Given1, free proposal, winner].
    let endpoint = vec![
        fraction(0, 1),
        fraction(1, 1),
        fraction(2, 1),
        fraction(2, 1),
        fraction(2, 1),
    ];
    for (original, free_wins) in [(vec![1_usize], true), (vec![0_usize], false)] {
        let (mut cell, _) = LawCell::new(&source, &[], &[], 0, 2, &mut budget).unwrap();
        cell.given(0, 1, &mut budget).unwrap();
        cell.minimum(&original, &mut budget).unwrap();
        assert!(cell
            .covers_ready(&source, &[], &[], 0, &mut budget)
            .unwrap());
        let result = cell
            .realize_assignment(
                &endpoint,
                std::slice::from_ref(&one),
                &zero,
                &eta,
                &mut budget,
            )
            .unwrap()
            .unwrap();
        assert_eq!(result[1], one);
        assert_eq!(
            result[2], two,
            "current Given draw is fixed, never perturbed or redrawn"
        );
        if free_wins {
            assert!(
                crate::certificate::exact_ops::order(&result[3], &result[2], meter)
                    .unwrap()
                    .is_lt()
            );
            assert_eq!(result[4], result[3]);
        } else {
            assert!(
                crate::certificate::exact_ops::order(&result[3], &result[2], meter)
                    .unwrap()
                    .is_gt()
            );
            assert_eq!(result[4], result[2]);
        }
        assert_eq!(
            cell.original_tie, original,
            "equal rounded endpoints never manufacture a tie"
        );
        for (value, rounded) in result.iter().zip(&endpoint) {
            let below = crate::certificate::exact_ops::rational(
                filament_exact::RationalArithmetic::Subtract(value, rounded),
                meter,
            )
            .unwrap();
            let above = crate::certificate::exact_ops::rational(
                filament_exact::RationalArithmetic::Subtract(rounded, value),
                meter,
            )
            .unwrap();
            assert!(crate::certificate::exact_ops::order(&below, &eta, meter)
                .unwrap()
                .is_le());
            assert!(crate::certificate::exact_ops::order(&above, &eta, meter)
                .unwrap()
                .is_le());
        }
    }
}
#[trace("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
#[test]
fn original_proposal_region_uses_its_own_timestamp_and_preserves_the_minimum() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let source = CheckerRegion::from_places(&[4], &[ClockPlace::Integer(0)]).unwrap();
    let (mut cell, ages) = LawCell::new(&source, &[0], &[4], 1, 2, &mut budget).unwrap();
    cell.given(0, 1, &mut budget).unwrap();
    cell.given(1, 2, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    let later =
        CheckerRegion::from_places(&[4, 4], &[ClockPlace::Integer(2), ClockPlace::Integer(2)])
            .unwrap();
    let mut winner = cell.fork(&mut budget).unwrap();
    assert!(
        !winner
            .prefire_region(&later, &[0], &[4, 4], &ages, 3, &mut budget)
            .unwrap(),
        "the original winner is at 1, not the later proposal at 2"
    );
    assert!(cell
        .region_at(Some(1), &later, &[0], &[4, 4], &ages, 3, &mut budget)
        .unwrap());
    assert_eq!(
        cell.original_tie,
        [0],
        "observing a nonwinner never recomputes the minimum"
    );
    assert!(cell.close_lawful(&mut budget).unwrap().is_some());
    assert!(cell
        .region_at(Some(2), &later, &[0], &[4, 4], &ages, 3, &mut budget)
        .is_err());
    assert!(
        cell.region_at(Some(1), &later, &[0], &[4, 4], &ages, 2, &mut budget)
            .is_err(),
        "an invented smaller timer cap is not native region metadata"
    );
}

#[trace("FR-204-AC-11", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn original_proposal_region_keeps_joint_model_timer_ranks_and_strict_open_ends() {
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let source = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
    let (mut cell, ages) = LawCell::new(&source, &[0], &[3], 1, 2, &mut budget).unwrap();
    cell.given(0, 0, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    let honest = CheckerRegion::from_places(
        &[3, 3],
        &[
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
        ],
    )
    .unwrap();
    let forged = CheckerRegion::from_places(
        &[3, 3],
        &[
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            ClockPlace::Open {
                integer: 0,
                class: 2,
            },
        ],
    )
    .unwrap();
    let mut altered = cell.fork(&mut budget).unwrap();
    assert!(
        !altered
            .region_at(Some(1), &forged, &[0], &[3, 3], &ages, 2, &mut budget)
            .unwrap(),
        "the same original zero model clock and timer cannot acquire different fractions"
    );
    assert!(cell
        .region_at(Some(1), &honest, &[0], &[3, 3], &ages, 2, &mut budget)
        .unwrap());
    assert!(cell.close_lawful(&mut budget).unwrap().is_some());
    cell.given(1, 0, &mut budget).unwrap();
    assert!(
        cell.close_lawful(&mut budget).unwrap().is_none(),
        "the common closure endpoint 0 is not a lawful actual proposal in (0,1)"
    );
}

#[trace(
    "FR-204-AC-11",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
#[test]
fn joint_proposal_order_restricts_the_same_strict_cell_before_closure() {
    use std::cmp::Ordering;
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let source = CheckerRegion::from_places(&[], &[]).unwrap();
    let (mut cell, ages) = LawCell::new(&source, &[], &[], 0, 3, &mut budget).unwrap();
    cell.given(0, 0, &mut budget).unwrap();
    cell.minimum(&[0], &mut budget).unwrap();
    let open = CheckerRegion::from_places(
        &[2],
        &[ClockPlace::Open {
            integer: 0,
            class: 1,
        }],
    )
    .unwrap();
    for racer in [1, 2] {
        assert!(cell
            .region_at(Some(racer), &open, &[], &[2], &ages, 1, &mut budget)
            .unwrap());
    }
    let mut equal = cell.fork(&mut budget).unwrap();
    assert!(equal
        .proposal_order(1, 2, Ordering::Equal, &mut budget)
        .unwrap());
    assert!(!equal
        .proposal_order(1, 2, Ordering::Greater, &mut budget)
        .unwrap());
    assert!(cell
        .proposal_order(1, 2, Ordering::Less, &mut budget)
        .unwrap());
    let mut closed = cell.close_lawful(&mut budget).unwrap().unwrap();
    let left = cell.proposals[1];
    let right = cell.proposals[2];
    budget
        .constrain(
            &mut closed.relation,
            left,
            right,
            &fixture_integer_value(0),
            false,
        )
        .unwrap();
    budget
        .constrain(
            &mut closed.relation,
            right,
            left,
            &fixture_integer_value(0),
            false,
        )
        .unwrap();
    let origin = fixture_integer_value(i128::try_from(cell.shift).unwrap());
    for proposal in [left, right] {
        budget
            .constrain(&mut closed.relation, proposal, 0, &origin, false)
            .unwrap();
        budget
            .constrain(
                &mut closed.relation,
                0,
                proposal,
                &fixture_integer_value(i128::from(-i64::try_from(cell.shift).unwrap())),
                false,
            )
            .unwrap();
    }
    assert!(
        !closed.relation.is_empty(),
        "the native closed DBM admits the shared zero-delay corner"
    );
    assert_eq!(closed.original_tie, [0]);
    assert_eq!(cell.original_tie, [0]);
    assert!(
        !cell
            .proposal_order(1, 2, Ordering::Equal, &mut budget)
            .unwrap(),
        "that closure equality cannot satisfy the original strict joint assignment"
    );
    assert!(cell
        .proposal_order(3, 1, Ordering::Less, &mut budget)
        .is_err());
}
#[trace("FR-204-AC-45", "FR-202-AC-8")]
#[test]
fn native_class_successor_callbacks_keep_one_paid_budget_prefix_before_append_denial() {
    use std::cell::RefCell;
    let cancel = Cancel::new();
    let limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 23;
    let budget = RefCell::new(Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    });
    let source = CheckerRegion::from_places(&[2], &[ClockPlace::Integer(0)])
        .unwrap()
        .with_race_clock(2)
        .unwrap();
    let mut chain = Vec::new();
    let result = crate::probability_certificate::document::timed::run::class_row_successors(
        source,
        1,
        1,
        0,
        &mut chain,
        || budget.borrow_mut().work(1),
        |region| {
            let mut budget = budget.borrow_mut();
            let next = region
                .successor_with_budget(&budget.meter.ctx())
                .map_err(|_| Error::Malformed)?;
            budget.retain(next.retained_bytes())?;
            Ok(next)
        },
        |chain, region| {
            let mut budget = budget.borrow_mut();
            budget.limits.storage_bytes = *budget.storage;
            budget.reserve_vector(chain, 1)?;
            chain.push(region);
            Ok(())
        },
    );
    assert!(matches!(
        result,
        Err(Error::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            ..
        })
    ));
    assert!(
        chain.is_empty() && chain.capacity() == 0,
        "append refuses before allocating the native chain"
    );
    assert!(
        *budget.borrow().storage > 23,
        "the original admitted native successor remains paid, without a fresh ledger or refund"
    );
}

/// Runs `operation` under a storage bound and a visit bound, and returns its
/// result with the storage it left charged.
fn charged(
    storage_bytes: u64,
    state_edge_visits: u64,
    operation: &dyn Fn(&mut Budget<'_, '_>) -> Result<(), Error>,
) -> (Result<(), Error>, u64) {
    let cancel = Cancel::new();
    let mut limits = crate::probability_certificate::document::tests::limits();
    limits.storage_bytes = storage_bytes;
    limits.state_edge_visits = state_edge_visits;
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut storage = 0;
    let result = operation(&mut Budget {
        limits,
        cancel: &cancel,
        meter: &own_check,
        storage: &mut storage,
    });
    (result, storage)
}

/// Every helper whose result the caller keeps charges exactly the bytes it
/// keeps, and refuses one byte below them with nothing charged.
#[trace("FR-204-AC-45")]
#[test]
fn every_retaining_helper_charges_the_bytes_the_caller_keeps() {
    let zone = |dim: usize| dim * dim * std::mem::size_of::<Option<Integer>>();
    type Operation = Box<dyn Fn(&mut Budget<'_, '_>) -> Result<(), Error>>;
    // Building the input is charged to a budget of its own.
    fn input(dim: usize) -> Zone {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        Zone::universe(dim, &own_check).unwrap()
    }
    let region =
        CheckerRegion::from_places(&[2, 2], &[ClockPlace::Integer(0), ClockPlace::Integer(1)])
            .unwrap();
    let region_bytes = region.retained_bytes();
    let table: Vec<(&str, usize, Operation)> = vec![
        ("vector", 7 * 8, Box::new(|b| b.vector::<u64>(7).map(drop))),
        (
            "reserve_vector",
            3 * 8,
            Box::new(|b| b.reserve_vector(&mut Vec::<u64>::new(), 3)),
        ),
        (
            "copy_slice",
            5 * 4,
            Box::new(|b| b.copy_slice(&[1_u32; 5]).map(drop)),
        ),
        (
            "key_copy",
            9,
            Box::new(|b| {
                b.key_copy(&ProbabilityProductKey::from_canonical_bytes(vec![0; 9]))
                    .map(drop)
            }),
        ),
        (
            "region_copy",
            region_bytes,
            Box::new(move |b| b.region_copy(&region).map(drop)),
        ),
        (
            "zone_copy",
            zone(3),
            Box::new(|b| b.zone_copy(&input(3)).map(drop)),
        ),
        ("universe", zone(4), Box::new(|b| b.universe(4).map(drop))),
        (
            "universe_with_source_origins",
            zone(4),
            Box::new(|b| b.universe_with_source_origins(4, 2).map(drop)),
        ),
        (
            "reindex",
            zone(2),
            Box::new(|b| b.reindex(&input(3), &[0, 2]).map(drop)),
        ),
        (
            "closed_hull",
            zone(3),
            Box::new(|b| b.closed_hull(&input(3)).map(drop)),
        ),
    ];
    let visits = crate::probability_certificate::document::tests::limits().state_edge_visits;
    for (name, bytes, operation) in &table {
        let bytes = u64::try_from(*bytes).unwrap();
        assert!(bytes > 0, "{name}");
        let (result, kept) = charged(bytes, visits, operation.as_ref());
        assert!(result.is_ok(), "{name}: {result:?}");
        assert_eq!(kept, bytes, "{name}");
        let (result, kept) = charged(bytes - 1, visits, operation.as_ref());
        let refused = match &result {
            Err(Error::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound,
                actual,
            }) => Some((*bound, *actual)),
            // The check's own storage owner has the same bound, and a helper
            // that builds its result first meets that owner first.
            Err(Error::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                    && record.setting == Some("exact_prob.storage_bytes") =>
            {
                record.bound.zip(owner_bound::needed(record))
            }
            _ => None,
        };
        assert_eq!(refused, Some((bytes - 1, bytes)), "{name}: {result:?}");
        assert_eq!(kept, 0, "{name}");
    }
}

/// A helper that walks its input counts the walk before it reserves output, so
/// a check with no visit left stops with nothing charged.
#[trace("FR-204-AC-45")]
#[test]
fn a_copy_with_no_visit_left_stops_before_it_charges_storage() {
    let key = ProbabilityProductKey::from_canonical_bytes(vec![0; 9]);
    let operations: [(&str, &dyn Fn(&mut Budget<'_, '_>) -> Result<(), Error>); 3] = [
        ("copy_slice", &|b| b.copy_slice(&[1_u32; 5]).map(drop)),
        ("key_copy", &|b| b.key_copy(&key).map(drop)),
        ("reserve_vector", &|b| {
            b.reserve_vector(&mut vec![1_u64; 2], 1)
        }),
    ];
    for (name, operation) in operations {
        let (result, kept) = charged(1 << 20, 0, operation);
        assert!(
            matches!(
                &result,
                Err(Error::Stopped(record)) if record.setting
                    == Some(crate::probability_certificate::MAX_STATE_EDGE_VISITS)
            ),
            "{name}: {result:?}"
        );
        assert_eq!(kept, 0, "{name}");
    }
}
