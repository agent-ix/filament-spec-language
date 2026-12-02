// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2064's comparison harness checks. These tests exercise only the harness
//! comparison logic; the intentionally wrong no_std stub below is not an
//! evaluator implementation and does not cover the real evaluator comparison.

#[derive(Clone, Copy)]
struct Case<'a> {
    case_id: &'a str,
    input: u8,
}

#[derive(Debug, Eq, PartialEq)]
struct RunRecord {
    outcome: u8,
    charge_log: Vec<&'static str>,
}

#[derive(Debug, Eq, PartialEq)]
struct Divergence<'a> {
    case_id: &'a str,
    pair: &'static str,
}

/// Collects record mismatches in corpus order, retaining each case identity.
fn compare_cases<'a, Output>(
    cases: &'a [Case<'_>],
    std_evaluator: impl Fn(u8) -> Output,
    other_evaluator: impl Fn(u8) -> Output,
) -> Vec<Divergence<'a>>
where
    Output: PartialEq,
{
    let mut divergences = Vec::new();
    for case in cases {
        if std_evaluator(case.input) != other_evaluator(case.input) {
            divergences.push(Divergence {
                case_id: case.case_id,
                pair: "std/no_std",
            });
        }
    }
    divergences
}

/// A faulty evaluator stub produces named mismatches in corpus order.
#[test]
fn wrong_evaluator_stub_names_the_first_differing_case() {
    let cases = [
        Case {
            case_id: "fr402/count-1",
            input: 1,
        },
        Case {
            case_id: "fr402/count-2",
            input: 2,
        },
        Case {
            case_id: "fr402/count-3",
            input: 3,
        },
    ];

    let std_evaluator = |input: u8| RunRecord {
        outcome: input,
        charge_log: vec!["function.call", "integer.add"],
    };
    let deliberately_wrong_stub = |input: u8| match input {
        1 => RunRecord {
            outcome: input,
            charge_log: vec!["function.call", "integer.add"],
        },
        2 => RunRecord {
            outcome: input,
            charge_log: vec!["function.call"],
        },
        _ => RunRecord {
            outcome: 0,
            charge_log: vec!["function.call", "integer.add"],
        },
    };

    let divergences = compare_cases(&cases, std_evaluator, deliberately_wrong_stub);
    assert_eq!(
        divergences,
        [
            Divergence {
                case_id: "fr402/count-2",
                pair: "std/no_std",
            },
            Divergence {
                case_id: "fr402/count-3",
                pair: "std/no_std",
            },
        ]
    );
}

/// Compare every checked-in corpus case through the real std and no_std
/// implementations once IR-590 supplies the no_std evaluator.
#[test]
#[ignore = "QSL-2064: needs IR-590's no_std checked-package evaluator"]
fn corpus_cases_give_equal_outcome_and_charge_log() {
    panic!("QSL-2064: implement after IR-590 provides the no_std evaluator");
}

/// Compare deterministic generated cases through both real implementations
/// once IR-590 supplies the no_std evaluator.
#[test]
#[ignore = "QSL-2064: needs IR-590's no_std checked-package evaluator"]
fn generated_packages_give_equal_outcome_and_charge_log() {
    panic!("QSL-2064: implement after IR-590 provides the no_std evaluator");
}
