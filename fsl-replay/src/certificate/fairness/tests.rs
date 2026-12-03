// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hand-derived finite-loop and edge predicates, without a producer oracle.

use super::*;
use fsl_eval::fairness::Vertex;
use ix_trace_rs::trace;

fn ids<const N: usize>(values: [u64; N]) -> BTreeSet<Identity> {
    values.into_iter().map(Identity::new).collect()
}
fn enablement<const N: usize>(strength: Strength, members: [u64; N]) -> Constraint {
    Constraint {
        members: ids(members),
        obligation: Obligation::Enablement(strength),
    }
}
fn step<const N: usize>(enabled: [u64; N], label: EdgeLabel) -> LoopStep {
    LoopStep {
        enabled: ids(enabled),
        label,
    }
}
fn taken(identity: u64) -> EdgeLabel {
    EdgeLabel::Transition(Identity::new(identity))
}
fn visibility() -> Constraint {
    Constraint {
        members: ids([1]),
        obligation: Obligation::Visibility { loads: ids([1, 2]) },
    }
}

#[test]
#[trace("FR-131-AC-1", "FR-339-AC-1", "FR-339-AC-2")]
fn one_operation_member_can_discharge_whole_but_not_each() {
    // upd(a)=0, upd(b)=1: both enabled forever; only upd(a) is taken.
    let steps = [step([0, 1], taken(0))];
    assert_eq!(
        check_loop(&steps, &[enablement(Strength::Strong, [0, 1])]),
        Ok(LassoFairness::Fair)
    );
    assert_eq!(
        check_loop(&steps, &[enablement(Strength::Weak, [0, 1])]),
        Ok(LassoFairness::Fair)
    );
    for strength in [Strength::Weak, Strength::Strong] {
        assert_eq!(
            check_loop(
                &steps,
                &[enablement(strength, [0]), enablement(strength, [1]),]
            ),
            Ok(LassoFairness::Unfair { constraint: 1 })
        );
    }
}

#[test]
#[trace("FR-131-AC-1", "FR-131-AC-2")]
fn intermittent_enablement_separates_weak_and_strong() {
    // acquire(1)=0 is enabled at one repeating position, disabled at another,
    // and never taken. Its perpetual starvation is legal only under weak.
    let steps = [step([0], taken(2)), step([], taken(3))];
    assert_eq!(
        check_loop(&steps, &[enablement(Strength::Weak, [0])]),
        Ok(LassoFairness::Fair)
    );
    assert_eq!(
        check_loop(&steps, &[enablement(Strength::Strong, [0])]),
        Ok(LassoFairness::Unfair { constraint: 0 })
    );
    let disabled = [step([], taken(2)), step([], taken(3))];
    assert_eq!(
        check_loop(&disabled, &[enablement(Strength::Strong, [0])]),
        Ok(LassoFairness::Fair)
    );
    let discharged = [step([0], taken(0)), step([], taken(3))];
    assert_eq!(
        check_loop(&discharged, &[enablement(Strength::Strong, [0])]),
        Ok(LassoFairness::Fair)
    );
}

#[test]
#[trace("FR-131-AC-1")]
fn the_first_failing_constraint_retains_input_order() {
    let steps = [step([0, 7, 8], taken(0))];
    let constraints = [
        enablement(Strength::Strong, [0]),
        enablement(Strength::Weak, [8]),
        enablement(Strength::Strong, [7]),
    ];
    assert_eq!(
        check_loop(&steps, &constraints),
        Ok(LassoFairness::Unfair { constraint: 1 })
    );
    assert_eq!(
        check_loop(&steps, &constraints[1..]),
        Ok(LassoFairness::Unfair { constraint: 0 })
    );
}

#[test]
#[trace("FR-131-AC-2", "FR-339-AC-7")]
fn terminal_stutter_neither_takes_nor_enables_any_constraint() {
    let weak = enablement(Strength::Weak, [0]);
    let strong = enablement(Strength::Strong, [0]);
    let visibility = visibility();
    for constraint in [&weak, &strong, &visibility] {
        assert!(!is_taken_by(constraint, EdgeLabel::Stutter));
        assert!(!is_owed_by(constraint, EdgeLabel::Stutter));
    }
    assert_eq!(is_enabled_in(&weak, &ids([])), Some(false));
    assert_eq!(is_enabled_in(&strong, &ids([])), Some(false));
    assert_eq!(is_enabled_in(&visibility, &ids([0, 1, 2])), None);
    assert_eq!(
        check_loop(&[step([], EdgeLabel::Stutter)], &[weak, strong, visibility]),
        Ok(LassoFairness::Fair)
    );
}

#[test]
#[trace("FR-339-AC-3")]
fn stale_load_requires_a_fresh_load_but_load_free_loop_is_fair() {
    // Load 2 sees a stale message; load 1 sees the mo-last message.
    let constraint = visibility();
    assert!(covers(&constraint, Identity::new(1)));
    assert!(!covers(&constraint, Identity::new(2)));
    assert!(is_owed_by(&constraint, taken(1)));
    assert!(is_owed_by(&constraint, taken(2)));
    assert!(!is_owed_by(&constraint, taken(3)));
    assert_eq!(
        check_loop(&[step([], taken(2))], &[visibility()]),
        Ok(LassoFairness::Unfair { constraint: 0 })
    );
    assert_eq!(
        check_loop(&[step([], taken(2)), step([], taken(1))], &[visibility()]),
        Ok(LassoFairness::Fair)
    );
    assert_eq!(
        check_loop(&[step([], taken(3))], &[visibility()]),
        Ok(LassoFairness::Fair)
    );
}

#[test]
#[trace("FR-339-AC-3")]
fn visibility_refinement_removes_only_selected_transition_edges() {
    let removed = ids([2]);
    let stale = Edge {
        target: Vertex::new(0),
        label: taken(2),
    };
    let fresh = Edge {
        target: Vertex::new(0),
        label: taken(1),
    };
    let stutter = Edge {
        target: Vertex::new(0),
        label: EdgeLabel::Stutter,
    };
    assert!(!edge_is_live(&stale, &removed));
    assert!(edge_is_live(&fresh, &removed));
    assert!(edge_is_live(&stutter, &removed));
    assert!(edge_is_live(&stale, &ids([])));
}

#[test]
#[trace("FR-131-AC-1")]
fn empty_loop_refuses_instead_of_becoming_an_unfair_lasso() {
    assert_eq!(check_loop(&[], &[]), Err(FairnessError::EmptyLoop));
    assert_eq!(
        check_loop(&[], &[enablement(Strength::Strong, [0])]),
        Err(FairnessError::EmptyLoop)
    );
}
