// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16 R-57: an admissible refutation of a true authored finite
//! hyperproperty fails its semantic replay, after an honest false control.

use fsl_replay::replay_finite_hyper_refutation;
use fsl_replay_base::limits::default_value_limits;
use ix_trace_rs::trace;

use super::{ctx, deterministic_population, refutation, Native, DET};

/// Hand derivation: at position 0 a and b share input 0/output 0; c has
/// input 2. At position 1 all inputs equal 1. The false document gives c
/// output 2 against a/b output 1, so the first false pair is (a,c) at 1.
/// The true document gives all three output 1 there. Every pair satisfies
/// Det, while all forged witness identities and its joint position remain
/// real members of the admitted population and checked clause.
#[trace("FR-1051-AC-16", "FR-898-AC-6")]
#[test]
fn r57_a_refutation_forged_for_a_deterministic_population_is_not_reproduced() {
    let counterexample = refutation();
    let false_native = Native::new(DET, deterministic_population((1, 2)));
    let false_bounds = false_native.bounds();
    assert!(replay_finite_hyper_refutation(
        &false_native.request(default_value_limits()),
        &counterexample,
        &mut ctx(&false_bounds)
    )
    .expect("the honest false clause evaluates over its actual population"));

    let true_native = Native::new(DET, deterministic_population((1, 1)));
    let traces = [[(0, 0), (1, 1)], [(0, 0), (1, 1)], [(2, 0), (1, 1)]];
    for (left_index, left) in traces.iter().enumerate() {
        for (right_index, right) in traces.iter().enumerate() {
            for position in 0..2 {
                assert!(
                    left[position].0 != right[position].0 || left[position].1 == right[position].1,
                    "pair ({left_index},{right_index}) holds at {position} by hand"
                );
            }
        }
    }
    let true_bounds = true_native.bounds();
    assert!(!replay_finite_hyper_refutation(
        &true_native.request(default_value_limits()),
        &counterexample,
        &mut ctx(&true_bounds)
    )
    .expect("valid native identity, record, occurrence and position admit before semantic non-reproduction"));
}
