// SPDX-License-Identifier: AGPL-3.0-or-later
//! Timed automata consume clauses produced by the real source checker.

use filament_exact::{Integer, Rational};
use fsl_eval::automaton::{
    bounded_formula_verdict, AutomatonError, Letter, TimedClaim, WindowRefusal,
};
use fsl_eval::temporal::{AtomReading, TemporalOutcome};
use ix_trace_rs::trace;

fn stamps(values: &[u64]) -> Vec<Rational> {
    values
        .iter()
        .copied()
        .map(|value| Rational::from_integer(Integer::from(value)))
        .collect()
}

fn same_outcome(actual: TemporalOutcome, expected: TemporalOutcome, case: &str) {
    match (actual, expected) {
        (TemporalOutcome::Holds, TemporalOutcome::Holds)
        | (TemporalOutcome::Pending, TemporalOutcome::Pending) => {}
        (TemporalOutcome::Violated { at: actual }, TemporalOutcome::Violated { at: expected }) => {
            assert_eq!(actual, expected, "{case}");
        }
        (actual, expected) => panic!("{case}: automaton {actual:?}, evaluator {expected:?}"),
    }
}

#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn checker_built_window_corpus_matches_timed_reference() {
    let formulas = [
        // Future unary operators, closed and open finite intervals.
        "always[0 ms, 1 ms] holds(c.level = 1)",
        "eventually(0 ms, 1 ms] holds(c.level = 1)",
        // Binary future operators and a nested connective/polarity path.
        "holds(c.level = 1) until[1 ms, 2 ms] holds(c.level = 1)",
        "holds(c.level = 1) release[0 ms, 1 ms] holds(c.level = 1)",
        "always[0 ms, 1 ms] (holds(c.level = 1) implies not holds(c.level = 1))",
        "eventually[0 ms, 1 ms] (holds(c.level = 1) and holds(c.level = 1))",
        // Past unary and binary operators, including a punctual interval.
        "once[1 ms, 1 ms] holds(c.level = 1)",
        "historically[0 ms, 1 ms] holds(c.level = 1)",
        "holds(c.level = 1) since[1 ms, 2 ms] holds(c.level = 1)",
        "holds(c.level = 1) triggered[0 ms, 1 ms] holds(c.level = 1)",
    ];
    let traces = [
        ([0_u64, 1, 2, 4], [1_i64, 0, 1, 0]),
        ([0_u64, 1, 2, 4], [0_i64, 1, 0, 1]),
        ([0_u64, 2, 3, 5], [1_i64, 1, 0, 1]),
    ];

    for body in formulas {
        let fixture = crate::timed_trace::timed(body);
        for (trace_stamps, levels) in traces {
            let rational_stamps = stamps(&trace_stamps);
            let mut read = |_: _, position: usize| {
                if levels[position] == 1 {
                    AtomReading::True
                } else {
                    AtomReading::False
                }
            };
            let actual = bounded_formula_verdict(
                fixture.source_clause.formula(),
                &rational_stamps,
                &mut read,
            )
            .unwrap_or_else(|error| panic!("{body} should be readable: {error:?}"));
            let expected = crate::timed_trace::at(body, &trace_stamps, &levels, 0);
            same_outcome(actual, expected, body);
        }
    }

    // The bounded window engine deliberately refuses unbounded intervals;
    // the timed reference evaluator still reads them at their declared lower
    // bound.
    assert!(matches!(
        crate::timed_trace::at(
            "once[1 ms, *] holds(c.level = 1)",
            &[0, 1, 2, 4],
            &[1, 0, 0, 0],
            2,
        ),
        TemporalOutcome::Holds
    ));
}

#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn checker_built_claim_corpus_checks_operator_and_refusal_boundaries() {
    let formulas = [
        "eventually[0 ms, 1 ms] holds(c.level = 1)",
        "always(0 ms, 1 ms] holds(c.level = 1)",
        "holds(c.level = 1) until[1 ms, 2 ms] holds(c.level = 1)",
        "holds(c.level = 1) release[0 ms, 1 ms] holds(c.level = 1)",
        "once[1 ms, *] holds(c.level = 1)",
        "historically[0 ms, 1 ms] holds(c.level = 1)",
        "holds(c.level = 1) since[1 ms, 2 ms] holds(c.level = 1)",
        "holds(c.level = 1) triggered[0 ms, 1 ms] holds(c.level = 1)",
        "eventually[0 ms, 1 ms] (holds(c.level = 1) or not holds(c.level = 1))",
    ];

    for body in formulas {
        let fixture = crate::timed_trace::timed(body);
        let mut claim = TimedClaim::new(&fixture.source_clause, 64)
            .unwrap_or_else(|error| panic!("{body} should lower: {error:?}"));
        let initial = claim.initial().expect("the initial state is reachable");
        let false_edges = claim
            .successors(initial, Letter::from_bits(0))
            .expect("the false letter is read");
        let true_edges = claim
            .successors(initial, Letter::from_bits(1))
            .expect("the true letter is read");
        assert!(
            false_edges.len() + true_edges.len() <= 64,
            "{body}: reached more than the declared state bound"
        );
        if body == "eventually[0 ms, 1 ms] holds(c.level = 1)" {
            assert_eq!(false_edges.len(), 1);
            assert!(true_edges.is_empty());
        }
    }

    let past_over_future =
        crate::timed_trace::timed("once[0 ms, 1 ms] eventually[0 ms, 1 ms] holds(c.level = 1)");
    assert!(matches!(
        TimedClaim::new(&past_over_future.source_clause, 64),
        Err(AutomatonError::PastOverFuture)
    ));

    let repeated_punctual = crate::timed_trace::timed(
        "eventually[1 ms, 1 ms] eventually[1 ms, 1 ms] holds(c.level = 1)",
    );
    assert!(matches!(
        TimedClaim::new(&repeated_punctual.source_clause, 64),
        Err(AutomatonError::RepeatedPunctualInterval)
    ));

    let nested_window =
        crate::timed_trace::timed("always[0 ms, 1 ms] eventually[0 ms, 1 ms] holds(c.level = 1)");
    assert!(matches!(
        bounded_formula_verdict(
            nested_window.source_clause.formula(),
            &stamps(&[0, 1, 2]),
            &mut |_, _| AtomReading::True,
        ),
        Err(WindowRefusal::NestedWindow)
    ));

    let no_interval = crate::timed_trace::timed("eventually holds(c.level = 1)");
    assert!(matches!(
        bounded_formula_verdict(
            no_interval.source_clause.formula(),
            &stamps(&[0, 1, 2]),
            &mut |_, _| AtomReading::True,
        ),
        Err(WindowRefusal::UnsupportedForm)
    ));

    let unbounded = crate::timed_trace::timed("once[1 ms, *] holds(c.level = 1)");
    assert!(matches!(
        bounded_formula_verdict(
            unbounded.source_clause.formula(),
            &stamps(&[0, 1, 2]),
            &mut |_, _| AtomReading::True,
        ),
        Err(WindowRefusal::UnsupportedForm)
    ));
}
