// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204-AC-38: a workload orders the identities tied at an instant, and two
//! orders that reach one product key are two paths of the refutation (FR-202:
//! paths are pairwise prefix-free). Each order counts once.

use fsl_replay::{ProbabilisticCounterexample, ProbabilityWitnessPath};
use ix_trace_rs::trace;

use super::{is_refuted, settle, settle_witness_tampered, PROFILES};
use crate::timed_world::{self, World};

/// `one` and `two` are both drawn at 1 ms, so they tie, and the workload orders
/// them by the weights `first` and `second`. Each sets its own flag and neither
/// disables the other, so both orders reach the one state holding both flags.
///
/// FSpec FR-421 "Delays": the identities that draw the least delay fire in the
/// order `W`'s weights draw, so `one` is first with probability
/// `first / (first + second)` and `two` first with the rest. Both flags are set
/// at 1 ms in both orders, so `Pr(eventually[0 ms, 4 ms] both) = 1`, and each
/// order alone holds only its own share.
fn tied(first: u32, second: u32, bound: &str) -> World {
    let body = format!(
        "{}\
         pre One using v on M::Call::one {{ not self.inflight }}\n\
         post OneDone using v on M::Call::one {{ self.inflight = true }}\n\
         delay M::Call::one ~ discrete {{ 1 ms: 1 }};\n\
         pre Two using v on M::Call::two {{ not self.late }}\n\
         post TwoDone using v on M::Call::two {{ self.late = true }}\n\
         delay M::Call::two ~ discrete {{ 1 ms: 1 }};\n\
         workload All on M {{ weight Call::one = {first}; weight Call::two = {second}; }}\n\
         probabilistic Both using ev on M over (c: M::Call) under All on origin \
         {{ probability <= {bound} [ eventually[0 ms, 4 ms] holds(c.inflight and c.late) ] }}\n",
        timed_world::DENSE,
    );
    timed_world::world(
        &timed_world::document(&["x"], &[("one", &["inflight"]), ("two", &["late"])]),
        PROFILES,
        &body,
    )
}

/// The witness of the refutation of `tied`, checked to hold both orders.
#[track_caller]
fn both_orders(world: &World) -> ProbabilisticCounterexample {
    let record = settle(world, "Both");
    assert!(is_refuted(&record), "{record:#?}");
    let witness = record
        .probabilistic_counterexample
        .expect("the refutation carries its witness")
        .evidence()
        .clone();
    let [left, right] = witness.paths.as_slice() else {
        panic!("one path per order: {witness:#?}");
    };
    let keys = |path: &ProbabilityWitnessPath| {
        path.steps
            .iter()
            .map(|step| step.post_key.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(keys(left), keys(right), "the orders meet in one key");
    let operations = |path: &ProbabilityWitnessPath| {
        path.steps
            .iter()
            .filter_map(|step| step.action.as_ref())
            .map(|action| action.operation.clone())
            .collect::<Vec<_>>()
    };
    assert_ne!(operations(left), operations(right), "{witness:#?}");
    witness
}

/// With equal weights each order holds `1/2`, which does not exceed `0.6`; the
/// two hold `1`, and the refutation reproduces with both.
#[trace("TC-639", "FR-204-AC-38")]
#[test]
fn a_refutation_that_needs_both_orders_of_a_tie_replays() {
    both_orders(&tied(1, 1, "0.6"));
}

/// With weights 1 and 3 the orders hold `1/4` and `3/4`; neither exceeds `0.8`.
#[trace("TC-639", "FR-204-AC-38")]
#[test]
fn the_orders_of_a_tie_with_unequal_weights_replay() {
    both_orders(&tied(1, 3, "0.8"));
}

/// A path listed twice is one run however it is respelled, so a witness that
/// lists one is not reproduced: as a third path, with the draws of the third
/// left out, with one order listed twice in place of the two, and with a copy
/// that claims the other order's operation but keeps its own transition.
#[trace("TC-637", "FR-202-AC-2")]
#[test]
fn a_duplicated_order_of_a_tie_is_refused() {
    type Forge = fn(&mut Vec<ProbabilityWitnessPath>);
    let forgeries: [Forge; 4] = [
        |paths| paths.push(paths[0].clone()),
        |paths| {
            let mut copy = paths[0].clone();
            for step in &mut copy.steps {
                step.draw = None;
            }
            paths.push(copy);
        },
        |paths| paths[1] = paths[0].clone(),
        |paths| {
            let other = paths[1].clone();
            let mut copy = paths[0].clone();
            for (step, from) in copy.steps.iter_mut().zip(other.steps) {
                step.action = from.action;
            }
            paths[1] = copy;
        },
    ];
    let world = tied(1, 1, "0.6");
    both_orders(&world);
    for forge in forgeries {
        let record =
            settle_witness_tampered(&world, "Both", move |witness| forge(&mut witness.paths));
        assert!(!is_refuted(&record), "{record:#?}");
        assert!(record.probabilistic_counterexample.is_none(), "{record:#?}");
    }
}
