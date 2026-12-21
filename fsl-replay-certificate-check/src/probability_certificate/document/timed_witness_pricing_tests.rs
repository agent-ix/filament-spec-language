// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod witness_pricing_tests {
    use super::*;
    use crate::probability_certificate::{ProbabilityBounds, ProbabilityCheck};
    use fsl_replay_base::test_support::prelude::fixture_rational;

    fn key(name: &str) -> ProbabilityProductKey {
        ProbabilityProductKey::from_canonical_bytes(name.as_bytes().to_vec())
    }

    fn part(numerator: i64, denominator: i64) -> Rational {
        fixture_rational(numerator, denominator)
    }

    fn edge(target: &str, numerator: i64, denominator: i64) -> ProbabilityEdge {
        ProbabilityEdge {
            target: key(target),
            probability: part(numerator, denominator),
        }
    }

    type GraphState<'a> = (&'a str, Option<bool>, Vec<Vec<ProbabilityEdge>>);

    fn graph(states: Vec<GraphState<'_>>) -> CheckerGraph {
        CheckerGraph {
            initial_states: vec![key("I")],
            initial: key("I"),
            actions_by_state: None,
            states: states
                .into_iter()
                .map(|(name, terminal, choices)| (key(name), CheckerState { terminal, choices }))
                .collect(),
            scheduler_actions: Default::default(),
        }
    }

    fn path(steps: &[&str]) -> Vec<ProbabilityProductKey> {
        steps.iter().map(|step| key(step)).collect()
    }

    fn elapsed_price(
        graph: &CheckerGraph,
        violating: &[&str],
        activated: &[&str],
        q: Rational,
        strict: bool,
        sequences: &[Vec<ProbabilityProductKey>],
    ) -> Option<(Vec<usize>, Rational)> {
        let cancel = Cancel::new();
        let limits = super::super::tests::limits();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let meter = ProbabilityCheck::start(&bounds);
        let violating = violating.iter().map(|name| key(name)).collect();
        let activated = activated.iter().map(|name| key(name)).collect();
        let payoff = Payoff::Elapsed {
            violating: &violating,
            activated: &activated,
            q: &q,
            strict,
        };
        price_paths(
            graph,
            &BTreeMap::new(),
            &payoff,
            sequences,
            &mut |_, _| Ok(false),
            4096,
            Checking {
                cancel: &cancel,
                meter: &meter,
            },
        )
        .expect("the graph prices")
    }

    /// FR-877: a `>=` refutation is the non-strict `max >= 0`, so a counted
    /// mass exactly `q` of the decided mass refutes, while a `<=` refutation is
    /// the strict `min < 0`, so the same equality does not.
    #[test]
    fn an_elapsed_refutation_is_non_strict_for_at_least_and_strict_for_at_most() {
        let graph = graph(vec![
            ("I", None, vec![vec![edge("a", 1, 2), edge("b", 1, 2)]]),
            ("a", Some(false), vec![]),
            ("b", Some(false), vec![]),
        ]);
        let sequences = [path(&["a"])];
        let both = ["a", "b"];
        assert_eq!(
            elapsed_price(&graph, &["a"], &both, part(1, 2), true, &sequences),
            Some((vec![0], part(1, 2)))
        );
        assert_eq!(
            elapsed_price(&graph, &["a"], &both, part(3, 5), true, &sequences),
            None
        );
        assert_eq!(
            elapsed_price(&graph, &["a"], &both, part(1, 2), false, &sequences),
            None
        );
        assert_eq!(
            elapsed_price(&graph, &["a"], &both, part(3, 5), false, &sequences),
            Some((vec![0], part(1, 2)))
        );
    }

    /// FR-877: only decided measures weigh against `q`; mass that ends in a
    /// state no measure decided is neither counted nor part of the activated
    /// mass, and a path to a decided measure the refutation does not count is
    /// no evidence.
    #[test]
    fn an_elapsed_refutation_prices_against_the_decided_mass_only() {
        let graph = graph(vec![
            (
                "I",
                None,
                vec![vec![edge("a", 1, 4), edge("b", 1, 4), edge("c", 1, 2)]],
            ),
            ("a", Some(false), vec![]),
            ("b", Some(false), vec![]),
            ("c", Some(false), vec![]),
        ]);
        let both = ["a", "b"];
        assert_eq!(
            elapsed_price(&graph, &["a"], &both, part(1, 2), true, &[path(&["a"])]),
            Some((vec![0], part(1, 4)))
        );
        assert_eq!(
            elapsed_price(&graph, &["a"], &both, part(1, 2), true, &[path(&["b"])]),
            None
        );
        assert_eq!(
            elapsed_price(&graph, &["a"], &both, part(1, 2), true, &[path(&["c"])]),
            None
        );
    }

    fn price(
        graph: &CheckerGraph,
        threshold: Rational,
        sequences: &[Vec<ProbabilityProductKey>],
    ) -> Option<(Vec<usize>, Rational)> {
        let cancel = Cancel::new();
        let limits = super::super::tests::limits();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let meter = ProbabilityCheck::start(&bounds);
        price_witness_paths(
            graph,
            &BTreeMap::new(),
            false,
            &threshold,
            sequences,
            &mut |_, _| Ok(false),
            4096,
            &cancel,
            &meter,
        )
        .expect("the graph prices")
    }

    /// The tie's two orderings: `A` fires the operation that retries at once, `B`
    /// fires the one that loses half the time and retries later.
    fn tie() -> CheckerGraph {
        graph(vec![
            (
                "I",
                None,
                vec![
                    vec![edge("ACC", 1, 1)],
                    vec![edge("L", 1, 2), edge("REJ", 1, 2)],
                ],
            ),
            ("L", None, vec![vec![edge("ACC2", 1, 1)]]),
            ("ACC", Some(true), vec![]),
            ("ACC2", Some(true), vec![]),
            ("REJ", Some(false), vec![]),
        ])
    }

    /// A witness whose path takes the NON-retrying ordering and still ends in
    /// an accepted state selects that ordering, whose mass is below the bound,
    /// so it does not refute; the honest path selects the other ordering.
    #[test]
    fn a_path_of_the_non_failing_ordering_that_ends_accepted_does_not_refute() {
        let graph = tie();
        assert_eq!(price(&graph, part(3, 5), &[path(&["L", "ACC2"])]), None);
        assert_eq!(
            price(&graph, part(3, 5), &[path(&["ACC"])]),
            Some((vec![0], part(1, 1)))
        );
    }

    /// A selected positive-probability child that cycles back to the initial
    /// state cannot be priced as zero mass and must refuse the path evidence.
    #[test]
    fn a_cyclic_selected_child_refuses_deadline_path_pricing() {
        let graph = graph(vec![
            ("I", None, vec![vec![edge("X", 1, 2), edge("F", 1, 2)]]),
            ("X", None, vec![vec![edge("I", 1, 1)]]),
            ("F", Some(true), vec![]),
        ]);

        assert_eq!(price(&graph, part(1, 4), &[path(&["X", "I", "F"])]), None);
    }

    /// A path whose first step is no outcome of the chosen choice is dropped
    /// from the evidence, and the choices and the mass are re-derived from the
    /// kept path alone: here dropping it changes the choice at `T`, the mass
    /// falls to the bound and the witness no longer refutes.
    #[test]
    fn evidence_is_priced_from_the_validated_paths_alone() {
        let graph = graph(vec![
            (
                "I",
                None,
                vec![
                    vec![edge("T", 1, 1)],
                    vec![edge("T", 1, 1)],
                    vec![edge("X", 1, 1)],
                ],
            ),
            ("X", None, vec![vec![edge("T", 1, 1)]]),
            (
                "T",
                None,
                vec![
                    vec![edge("a", 1, 4), edge("REJ", 3, 4)],
                    vec![edge("a", 1, 2), edge("b", 1, 2)],
                ],
            ),
            ("a", Some(true), vec![]),
            ("b", Some(true), vec![]),
            ("REJ", Some(false), vec![]),
        ]);
        let kept = path(&["T", "a"]);
        let dropped = path(&["X", "T", "b"]);
        // The two together choose the second choice at `T` (mass 1), but the
        // dropped path leaves, and the kept one alone ties back to the first.
        assert_eq!(price(&graph, part(1, 2), &[kept.clone(), dropped]), None);
        // Alone, the kept path prices the first choice at `T`.
        assert_eq!(
            price(&graph, part(1, 5), &[kept]),
            Some((vec![0], part(1, 4)))
        );
    }
}
