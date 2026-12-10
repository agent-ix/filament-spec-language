// SPDX-License-Identifier: AGPL-3.0-or-later
//! Nested guard constraints retain their recursive pre-order.

use filament_checked::model::task::ClockOp;
use filament_checked::model::timed::CheckedClockConstraint;
use filament_checked::model::timed::CheckedClockGuardPart;
use filament_checked::model::timed::ClockId;
use filament_exact::{Integer, Rational};
use ix_trace_rs::trace;

fn part(label: usize, children: Vec<Vec<CheckedClockGuardPart>>) -> CheckedClockGuardPart {
    let constraint = filament_checked::construct::checked_clock_constraint(
        ClockId::from_index(label),
        Vec::new(),
        Vec::new(),
        None,
        ClockOp::Less,
        Rational::from_integer(Integer::from(1_i64)),
        None,
    );
    let built = filament_checked::construct::checked_clock_guard_part(
        None,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        false,
        vec![constraint],
        children
            .into_iter()
            .map(|parts| filament_checked::construct::checked_clock_family(Vec::new(), true, parts))
            .collect(),
    );
    assert!(!built.clocks().is_empty(), "a nonempty constraint part");
    built
}

/// The recursive body replaced by `constraints_of`.
fn recursive<'a>(part: &'a CheckedClockGuardPart, found: &mut Vec<&'a CheckedClockConstraint>) {
    found.extend(part.clocks());
    for family in part.families() {
        for child in family.parts() {
            recursive(child, found);
        }
    }
}

#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_constraints_match_recursive() {
    for depth in 0..40 {
        let mut nested = part(0, Vec::new());
        for level in 0..depth {
            nested = part(
                level * 3 + 1,
                vec![
                    vec![part(level * 3 + 2, Vec::new()), nested],
                    vec![part(level * 3 + 3, Vec::new())],
                ],
            );
        }
        let mut expected = Vec::new();
        recursive(&nested, &mut expected);
        let mut actual = Vec::new();
        crate::exact_probabilistic::model_constraints::constraints_of_for_test(
            &nested,
            &mut actual,
        );
        assert_eq!(actual, expected, "depth {depth}");
        assert_eq!(actual.len(), 1 + depth * 3);
    }
}

#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_constraints_deep() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let depth = 100_000;
            let mut nested = part(0, Vec::new());
            for level in 1..=depth {
                nested = part(level, vec![vec![nested]]);
            }
            let mut actual = Vec::new();
            crate::exact_probabilistic::model_constraints::constraints_of_for_test(
                &nested,
                &mut actual,
            );
            assert_eq!(actual.len(), depth + 1);
            for (constraint, expected) in actual.iter().zip((0..=depth).rev()) {
                assert_eq!(constraint.clock().index(), expected);
            }
        })
        .expect("small stack thread")
        .join()
        .expect("every nested constraint is visited and dropped");
}
