// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-45 (closed form): evidence forged for a set that is
//! not schedulable is not reproduced by the recomputation.

use fsl_replay::{
    ClosedFormCheck, ClosedFormDisagreement, ClosedFormOutcome, SchedulingPolicy, TaskSet,
};
use ix_trace_rs::trace;

use super::{check, id, run, schedulable, set_name, task};

fn pair(second_wcet: i64) -> TaskSet {
    TaskSet::new(
        set_name("Pair"),
        vec![task("a", 2, 5, 1), task("b", second_wcet, 7, 2)],
    )
    .expect("an admitted task set")
}

/// R-45: fixed priority, `a = (C 2, T = D 5)` over `b = (C 4, T = D 7)`.
///
/// Hand derivation: the response time of `b` is the least fixpoint of
/// `R = 4 + ceil(R / 5) * 2`: `R = 4, 6, 8, 8`, so `R = 8 > 7` and `b` misses;
/// the set is not schedulable although its utilization 2/5 + 4/7 is below 1.
/// The set with `b = (C 3)` is schedulable (`R = 3, 5, 5`, `5 <= 7`). The
/// forged evidence is that neighbour's outcome, `Schedulable` with its stated
/// fixpoints, offered for the false set: the recomputation starts `b`'s chain
/// at 4, not 3, and disagrees at an iterate of `b`. Analysis of the false set
/// is a miss, never a schedule.
#[trace("FR-1051-AC-16")]
#[test]
fn r45_evidence_forged_for_a_missed_deadline_disagrees_at_an_iterate() {
    let neighbour = schedulable(pair(3), SchedulingPolicy::FixedPriority);
    let outcome = run(&neighbour);
    assert!(
        matches!(outcome, ClosedFormOutcome::Schedulable(_)),
        "{outcome:?}"
    );
    assert_eq!(check(&neighbour, &outcome), ClosedFormCheck::Agrees);
    let false_set = schedulable(pair(4), SchedulingPolicy::FixedPriority);
    assert!(
        matches!(run(&false_set), ClosedFormOutcome::Miss(_)),
        "analysis finds the miss"
    );
    let ClosedFormCheck::Disagrees(ClosedFormDisagreement::Iterate { task, .. }) =
        check(&false_set, &outcome)
    else {
        panic!("the forged evidence disagrees at an iterate");
    };
    assert_eq!(task, id("b"));
}
