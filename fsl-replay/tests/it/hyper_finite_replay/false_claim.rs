// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-57 (finite hyper refutation): a refutation forged
//! for a true finite hyperproperty is not reproduced.

use fsl_eval::hyper::{
    FiniteFalseTuple, FiniteQuantifier::Forall, FiniteTrace, FiniteTraceClosure,
    FiniteTracePopulation, FiniteTupleOutcome,
};
use fsl_replay::replay_finite_hyper_refutation;
use ix_trace_rs::trace;

use super::determinism;

/// R-57: the population `a = b = (0 0, 1 1)` and `c = (2 0, 1 1)` is
/// deterministic: equal inputs have equal outputs.
///
/// Hand derivation: the only input shared between two traces at one joint
/// position is 1 at position 1 (`a`, `b` and `c` all read input 1 there) and
/// every trace outputs 1 for it; at position 0 the inputs 0, 0 and 2 differ
/// between `a` and `c`. So `determinism` is true at every pair of traces,
/// the claim holds, and the same population with `c = (2 0, 1 2)` is the
/// one the honest refutation `(a, c)` at position 1 belongs to (outputs 1 and
/// 2 for input 1). That honest tuple, offered against the true population,
/// reads true at position 1 and is not reproduced.
#[trace("FR-1051-AC-16")]
#[test]
fn r57_a_refutation_forged_for_a_deterministic_population_is_not_reproduced() {
    let population = |last: (u8, u8)| {
        FiniteTracePopulation::new(
            "population-3",
            "example/Obs",
            FiniteTraceClosure::Closed,
            vec![
                FiniteTrace {
                    identity: "a".into(),
                    records: vec![(0, 0), (1, 1)],
                },
                FiniteTrace {
                    identity: "b".into(),
                    records: vec![(0, 0), (1, 1)],
                },
                FiniteTrace {
                    identity: "c".into(),
                    records: vec![(2, 0), last],
                },
            ],
        )
        .expect("the three trace identities are distinct")
    };
    let quantifiers = [(Forall, "a".into()), (Forall, "b".into())];
    let refutation = [FiniteFalseTuple {
        traces: vec!["a".into(), "c".into()],
        position: 1,
    }];
    assert!(
        replay_finite_hyper_refutation(
            &population((1, 2)),
            3,
            &quantifiers,
            &refutation,
            determinism
        ),
        "the honest refutation reproduces on the nondeterministic population"
    );

    let true_population = population((1, 1));
    let traces = ["a", "b", "c"];
    for left in traces {
        for right in traces {
            let tuple: Vec<&FiniteTrace<(u8, u8)>> = [left, right]
                .iter()
                .map(|identity| {
                    true_population
                        .traces
                        .iter()
                        .find(|trace| trace.identity == *identity)
                        .expect("a trace of the population")
                })
                .collect();
            assert_eq!(
                determinism(&tuple),
                FiniteTupleOutcome::True,
                "({left}, {right}): the claim holds on the population"
            );
        }
    }
    assert!(!replay_finite_hyper_refutation(
        &true_population,
        3,
        &quantifiers,
        &refutation,
        determinism,
    ));
}
