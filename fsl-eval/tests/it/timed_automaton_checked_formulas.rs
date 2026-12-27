// SPDX-License-Identifier: AGPL-3.0-or-later
//! Timed automata consume clauses produced by the real source checker.

use filament_exact::{Integer, Rational};
use fsl_eval::automaton::{
    bounded_formula_verdict, AutomatonError, Letter, TimedClaim, TimedClaimError, WindowRefusal,
};
use fsl_eval::temporal::{AtomReading, TemporalLetters, TemporalOutcome};
use fsl_eval_kernel::automaton::test_support::{
    compare_claim_oracle, compare_window_oracle, ClaimOracleOutcome, WindowOracleOutcome,
};
use ix_trace_rs::trace;

fn stamps(values: &[u64]) -> Vec<Rational> {
    values
        .iter()
        .copied()
        .map(|value| crate::support::kernel::whole(Integer::from(value)))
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

fn random_state_source(stream: &mut super::Stream, depth: u32) -> String {
    if depth == 0 || stream.below(4) == 0 {
        return match stream.below(3) {
            0 => "true".to_owned(),
            1 => "false".to_owned(),
            _ => "holds(c.level = 1)".to_owned(),
        };
    }
    match stream.below(4) {
        0 => format!("not ({})", random_state_source(stream, depth - 1)),
        1 => format!(
            "({}) and ({})",
            random_state_source(stream, depth - 1),
            random_state_source(stream, depth - 1)
        ),
        2 => format!(
            "({}) or ({})",
            random_state_source(stream, depth - 1),
            random_state_source(stream, depth - 1)
        ),
        _ => format!(
            "({}) implies ({})",
            random_state_source(stream, depth - 1),
            random_state_source(stream, depth - 1)
        ),
    }
}

#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn checker_built_cases_match_private_recursive_kernel_oracles() {
    let mut stream = super::Stream(0x9e37_79b9_7f4a_7c15);
    let mut claim_bodies = Vec::with_capacity(4_000);
    let mut claim_expected = Vec::with_capacity(4_000);
    let mut claim_deep = Vec::with_capacity(4_000);
    for index in 0..4_000 {
        let inner = super::random_past(&mut stream, 3);
        match index % 4 {
            0 | 1 => {
                claim_bodies.push(inner);
                claim_expected.push(ClaimOracleOutcome::Accepted);
            }
            2 => {
                claim_bodies.push(format!(
                    "once[0 ms, 1 ms] (eventually[0 ms, 1 ms] ({inner}))"
                ));
                claim_expected.push(ClaimOracleOutcome::PastOverFuture);
            }
            _ => {
                claim_bodies.push(format!(
                    "eventually[1 ms, 1 ms] (once[1 ms, 1 ms] ({inner}))"
                ));
                claim_expected.push(ClaimOracleOutcome::RepeatedPunctualInterval);
            }
        }
        claim_deep.push(stream.below(2) == 0);
    }
    let claim_clauses = super::timed_bodies(&claim_bodies);
    assert_eq!(claim_clauses.len(), 4_000);
    let mut accepted = 0;
    let mut refused = 0;
    for (index, ((clause, expected), deep)) in claim_clauses
        .iter()
        .zip(claim_expected)
        .zip(claim_deep)
        .enumerate()
    {
        let actual = compare_claim_oracle(
            clause,
            0x9e37_79b9_7f4a_7c15 ^ u64::try_from(index).expect("small index"),
            deep,
        );
        assert_eq!(
            actual, expected,
            "claim case {index}: {}",
            claim_bodies[index]
        );
        match actual {
            ClaimOracleOutcome::Accepted => accepted += 1,
            ClaimOracleOutcome::PastOverFuture | ClaimOracleOutcome::RepeatedPunctualInterval => {
                refused += 1
            }
        }
    }
    assert!(
        accepted > 500 && refused > 500,
        "{accepted} accepted, {refused} refused"
    );

    let mut window_stream = super::Stream(0x9e37_79b9_7f4a_7c15);
    let mut window_bodies = Vec::with_capacity(4_000);
    let mut window_expected = Vec::with_capacity(4_000);
    for index in 0..4_000 {
        let state = random_state_source(&mut window_stream, 4);
        match index % 5 {
            0 | 1 => {
                window_bodies.push(state);
                window_expected.push(WindowOracleOutcome::Built);
            }
            2 => {
                window_bodies.push(format!("eventually[0 ms, 2 ms] ({state})"));
                window_expected.push(WindowOracleOutcome::Built);
            }
            3 => {
                window_bodies.push(format!(
                    "eventually[0 ms, 2 ms] (always[1 ms, 3 ms) ({state}))"
                ));
                window_expected.push(WindowOracleOutcome::NestedWindow);
            }
            _ => {
                window_bodies.push(format!("eventually[1 ms, *] ({state})"));
                window_expected.push(WindowOracleOutcome::UnsupportedForm);
            }
        }
    }
    let window_clauses = super::timed_bodies(&window_bodies);
    assert_eq!(window_clauses.len(), 4_000);
    let mut built = 0;
    let mut window_refused = 0;
    for (index, (clause, expected)) in window_clauses.iter().zip(window_expected).enumerate() {
        let actual = compare_window_oracle(
            clause,
            0x7f4a_7c15_9e37_79b9 ^ u64::try_from(index).expect("small index"),
        );
        assert_eq!(
            actual, expected,
            "window case {index}: {}",
            window_bodies[index]
        );
        match actual {
            WindowOracleOutcome::Built => built += 1,
            WindowOracleOutcome::NestedWindow | WindowOracleOutcome::UnsupportedForm => {
                window_refused += 1
            }
        }
    }
    assert!(
        built > 500 && window_refused > 500,
        "{built} built, {window_refused} refused"
    );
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
        // Two events at the same watermark exercise the closed/open boundary
        // ordering without changing their sequence positions.
        ([0_u64, 1, 1, 2], [1_i64, 0, 1, 0]),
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
                &crate::ctx(),
            )
            .unwrap_or_else(|error| panic!("{body} should be readable: {error:?}"));
            let expected = crate::timed_trace::at(body, &trace_stamps, &levels, 0);
            same_outcome(actual, expected, body);
        }
    }

    // Preserve the former 4,000-input randomized oracle at the checked-source
    // boundary. The private recursive walker is kernel-only; here each seeded
    // source formula is checked normally and the public bounded evaluator is
    // compared with the public timed reference evaluator.
    let mut stream = super::Stream(0x9e37_79b9_7f4a_7c15);
    let mut compared = 0;
    let mut refused = 0;
    for index in 0..4_000 {
        let body = super::random_formula(&mut stream, 3);
        let fixture = super::timed(&body);
        let (trace_stamps, levels) = traces[index % traces.len()];
        let rational_stamps = stamps(&trace_stamps);
        let mut letters = super::Levels {
            fixture: &fixture,
            levels: levels.to_vec(),
            undefined_at: None,
        };
        let mut meter = crate::ctx();
        let mut read = |atom, position: usize| {
            letters
                .atom(
                    atom,
                    super::TemporalPosition::new(u64::try_from(position).expect("small position")),
                    &mut meter,
                )
                .expect("the checked source atom is readable")
        };
        match bounded_formula_verdict(
            fixture.source_clause.formula(),
            &rational_stamps,
            &mut read,
            &crate::ctx(),
        ) {
            Ok(actual) => {
                let expected = super::at_fixture(&fixture, &trace_stamps, &levels, 0);
                same_outcome(actual, expected, &body);
                compared += 1;
            }
            Err(WindowRefusal::UnsupportedForm | WindowRefusal::NestedWindow) => refused += 1,
            Err(other) => panic!("{body}: unexpected bounded-window refusal {other:?}"),
        }
    }
    assert_eq!(compared + refused, 4_000);
    assert!(
        compared > 0 && refused > 0,
        "{compared} compared, {refused} refused"
    );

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
        let mut claim = TimedClaim::new(
            &fixture.source_clause,
            64,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .unwrap_or_else(|error| panic!("{body} should lower: {error:?}"));
        let initial = claim
            .initial(crate::shared_bounds(), &crate::builder())
            .expect("the initial state is reachable");
        let false_edges = claim
            .successors(
                initial,
                Letter::from_bits(0),
                crate::shared_bounds(),
                &crate::builder(),
            )
            .expect("the false letter is read");
        let true_edges = claim
            .successors(
                initial,
                Letter::from_bits(1),
                crate::shared_bounds(),
                &crate::builder(),
            )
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

    // Retain the seeded randomized 4,000-formula claim/evaluator oracle using
    // checker-built source and the public timed semantics. Unsupported timed
    // profiles and repeated punctual intervals remain explicit refusals.
    let mut stream = super::Stream(0x9e37_79b9_7f4a_7c15);
    let (mut compared, mut refused) = (0, 0);
    for _ in 0..4_000 {
        let body = super::random_formula(&mut stream, 3);
        let fixture = super::timed(&body);
        match TimedClaim::new(
            &fixture.source_clause,
            1 << 20,
            crate::shared_bounds(),
            &crate::builder(),
        ) {
            Ok(_) => {
                let (held, violated) = super::agreement(&fixture, &body, &mut stream, 1, 6);
                assert_eq!(held + violated, 1, "{body}");
                compared += 1;
            }
            Err(TimedClaimError::Automaton(
                AutomatonError::ProfileNotTranslated { .. }
                | AutomatonError::RepeatedPunctualInterval
                | AutomatonError::PastOverFuture,
            )) => refused += 1,
            Err(other) => panic!("{body}: unexpected timed-claim refusal {other:?}"),
        }
    }
    assert_eq!(compared + refused, 4_000);
    assert!(
        compared > 0 && refused > 0,
        "{compared} compared, {refused} refused"
    );

    let past_over_future =
        crate::timed_trace::timed("once[0 ms, 1 ms] eventually[0 ms, 1 ms] holds(c.level = 1)");
    assert!(matches!(
        TimedClaim::new(
            &past_over_future.source_clause,
            64,
            crate::shared_bounds(),
            &crate::builder()
        ),
        Err(TimedClaimError::Automaton(AutomatonError::PastOverFuture))
    ));

    let repeated_punctual = crate::timed_trace::timed(
        "eventually[1 ms, 1 ms] eventually[1 ms, 1 ms] holds(c.level = 1)",
    );
    assert!(matches!(
        TimedClaim::new(
            &repeated_punctual.source_clause,
            64,
            crate::shared_bounds(),
            &crate::builder()
        ),
        Err(TimedClaimError::Automaton(
            AutomatonError::RepeatedPunctualInterval
        ))
    ));

    let nested_window =
        crate::timed_trace::timed("always[0 ms, 1 ms] eventually[0 ms, 1 ms] holds(c.level = 1)");
    assert!(matches!(
        bounded_formula_verdict(
            nested_window.source_clause.formula(),
            &stamps(&[0, 1, 2]),
            &mut |_, _| AtomReading::True,
            &crate::ctx(),
        ),
        Err(WindowRefusal::NestedWindow)
    ));

    let no_interval = crate::timed_trace::timed("eventually holds(c.level = 1)");
    assert!(matches!(
        bounded_formula_verdict(
            no_interval.source_clause.formula(),
            &stamps(&[0, 1, 2]),
            &mut |_, _| AtomReading::True,
            &crate::ctx(),
        ),
        Err(WindowRefusal::UnsupportedForm)
    ));

    let unbounded = crate::timed_trace::timed("once[1 ms, *] holds(c.level = 1)");
    assert!(matches!(
        bounded_formula_verdict(
            unbounded.source_clause.formula(),
            &stamps(&[0, 1, 2]),
            &mut |_, _| AtomReading::True,
            &crate::ctx(),
        ),
        Err(WindowRefusal::UnsupportedForm)
    ));
}
