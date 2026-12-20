// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real invariant entry over every reachable checked Money value.

use super::*;

#[trace("FR-366-AC-4")]
#[test]
fn value_invariants_change_with_the_actual_money_value() {
    for (amount, expected) in [(-1, false), (1, true)] {
        let mut documents = documents_with(&fixture_f(|_| {}), &order_unit("requote"));
        let object = order_json("o1", money_json(amount), &[1, 1], Some(1), vec![]);
        let observations = invoked(
            &mut documents,
            &[object],
            "i1",
            "requote",
            json!({"amount": money_json(1)}),
        );
        let result = documents
            .package
            .evaluate_value_invariants(
                &observations,
                &mut route::root(&route::bounds()),
                &mut invariant_output_owner(),
            )
            .expect("the actual invariant evaluator runs on admitted observations");
        assert_eq!(
            result.outcome,
            if expected {
                ValueInvariantOutcome::True
            } else {
                ValueInvariantOutcome::False
            }
        );
        let results = rows(&result);
        assert_eq!(
            results.len(),
            6,
            "discount, two history entries, quoted, total and parameter"
        );
        let quoted = object_path(&observations, "s1", "o1", vec![member("quoted")]);
        let mut comparison_owner = invariant_output_owner();
        assert_eq!(
            results
                .iter()
                .filter(|(_, path, _)| {
                    fsl_foundation::runtime_value_path::runtime_value_path_equal(
                        path,
                        &quoted,
                        &kernel::bounds(),
                        &kernel::storage(),
                        &mut comparison_owner,
                    )
                    .expect("actual invariant path comparison is funded")
                })
                .map(|(_, _, holds)| *holds)
                .collect::<Vec<_>>(),
            [expected]
        );
    }
}
