// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-562, FR-561: the JIT returns the interpreter's outcome, value-limit
//! refusal and cancellation class at each parameter's range ends.

use ix_trace_rs::trace;

use std::num::NonZeroU64;

use filament_eval::{SessionLimits, StopAtStep};
use filament_exact::{CancelCause, ValueLimits};

use crate::common::{
    int, interpreted, interpreted_stopping, jitted, jitted_stopping, package_of, prepare, ROOMY,
};

const SOURCE: &str = "\
 function add using v(a: Int[0, 100], b: Int[0, 100]): Integer pure { a + b }\n\
 function mixed using v(a: Int[-50, 50], b: Int[-50, 50]): Integer pure { -(a * b) - a }\n\
 function wide using v(a: Int[-3037000499, 3037000499], b: Int[-3037000499, 3037000499]): Integer pure { a * b }\n\
 function modulo using v(a: Int[-50, 50], b: Int[1, 7]): Boolean pure { (a * 3 - b) mod 5 >= 2 }\n\
 function wrap using v(a: Int[0, 9], b: Int[0, 9]): Integer pure { let s = a + b in if s > 9 then s - 9 else s }\n\
 function flag using v(p: Boolean, a: Int[0, 9]): Integer pure { if p then a else 0 - a }\n\
 function literal using v(): Integer pure { 7 * 6 }\n\
 function same using v(a: Int[0, 9], b: Int[0, 9]): Boolean pure { a = b }\n\
 function differ using v(a: Int[0, 9], b: Int[0, 9]): Boolean pure { a != b }\n\
 function logic using v(p: Boolean, q: Boolean): Boolean pure { (p and q) or (not p implies q) }\n\
 function both using v(p: Boolean, a: Int[0, 9]): Boolean pure { p and a > 4 }\n\
 function twice using v(a: Int[0, 9]): Integer pure { add(a, a) + add(a, 1) }\n\
 function chain using v(a: Int[0, 9]): Integer pure { twice(a) * 2 }\n";

/// Range-end argument tuples for a function of two bounded integers.
fn ends(low: i64, high: i64) -> Vec<Vec<filament_exact::Value>> {
    let points = [low, low + 1, 0.clamp(low, high), high - 1, high];
    points
        .iter()
        .flat_map(|a| points.iter().map(|b| vec![int(*a), int(*b)]))
        .collect()
}

fn booleans(
    arguments: impl Fn(filament_exact::Value, filament_exact::Value) -> Vec<filament_exact::Value>,
) -> Vec<Vec<filament_exact::Value>> {
    [true, false]
        .iter()
        .flat_map(|p| {
            [true, false].iter().map(|q| {
                (
                    filament_exact::Value::Boolean(*p),
                    filament_exact::Value::Boolean(*q),
                )
            })
        })
        .map(|(p, q)| arguments(p, q))
        .collect()
}

fn cases() -> Vec<(&'static str, Vec<Vec<filament_exact::Value>>)> {
    vec![
        ("add", ends(0, 100)),
        ("mixed", ends(-50, 50)),
        ("wide", ends(-3_037_000_499, 3_037_000_499)),
        (
            "modulo",
            [-50, -7, 0, 7, 50]
                .iter()
                .flat_map(|a| (1..=7).map(move |b| vec![int(*a), int(b)]))
                .collect(),
        ),
        ("wrap", ends(0, 9)),
        (
            "flag",
            [true, false]
                .iter()
                .flat_map(|p| {
                    [0, 4, 9]
                        .iter()
                        .map(move |a| vec![filament_exact::Value::Boolean(*p), int(*a)])
                })
                .collect(),
        ),
        ("literal", vec![vec![]]),
        ("same", ends(0, 9)),
        ("differ", ends(0, 9)),
        ("logic", booleans(|p, q| vec![p, q])),
        (
            "both",
            booleans(|p, _| vec![p, int(7)])
                .into_iter()
                .chain(booleans(|p, _| vec![p, int(2)]))
                .collect(),
        ),
        ("twice", (0..10).map(|a| vec![int(a)]).collect()),
        ("chain", (0..10).map(|a| vec![int(a)]).collect()),
    ]
}

#[trace("TC-1385")]
#[test]
fn every_supported_function_returns_the_interpreters_outcome() {
    let package = package_of(SOURCE);
    let names: Vec<_> = cases().iter().map(|(n, _)| *n).collect();
    let prepared = prepare(&package, &names);
    let unsupported = crate::common::unsupported_names(&prepared);
    assert!(unsupported.is_empty(), "unsupported: {unsupported:?}");
    for (function, tuples) in cases() {
        for arguments in tuples {
            let want = interpreted(&package, function, &arguments, ROOMY);
            let got = jitted(&prepared, &package, function, &arguments, ROOMY);
            assert_eq!(got.result, want.result, "{function} {arguments:?}");
            assert!(!got.cancelled, "{function} {arguments:?}");
        }
    }
}

#[trace("FR-561-AC-10")]
#[test]
fn typed_operation_paths_match_for_ten_thousand_inputs() {
    let package = package_of(SOURCE);
    let prepared = prepare(&package, &["add"]);
    for a in 0..100 {
        for b in 0..100 {
            let arguments = [int(a), int(b)];
            let want = interpreted(&package, "add", &arguments, ROOMY);
            let got = jitted(&prepared, &package, "add", &arguments, ROOMY);
            assert_eq!(got.result, want.result, "a={a}, b={b}");
            assert!(!got.cancelled, "a={a}, b={b}");
        }
    }
}

/// Under a narrow integer width a result that does not fit is refused by the
/// value-limit rule, and the JIT returns the interpreter's refusal at every
/// width, so an over-limit value is the same outcome in both backends.
#[trace("TC-1385")]
#[test]
fn a_value_limit_refusal_matches_the_interpreter() {
    let package = package_of(SOURCE);
    let names: Vec<_> = cases().iter().map(|(n, _)| *n).collect();
    let prepared = prepare(&package, &names);
    let mut refused = 0;
    for integer_bits in [4, 8, 16, 32, 40, 64] {
        let limits = ValueLimits {
            integer_bits,
            ..ROOMY
        };
        for (function, tuples) in cases() {
            for arguments in tuples {
                let want = interpreted(&package, function, &arguments, limits);
                let got = jitted(&prepared, &package, function, &arguments, limits);
                assert_eq!(
                    got.result, want.result,
                    "{function} {arguments:?} integer_bits={integer_bits}"
                );
                assert!(!got.cancelled, "{function} {arguments:?}");
                if want.result.contains("ValueLimit") {
                    refused += 1;
                }
            }
        }
    }
    assert!(refused > 0, "no case met the narrow integer width");
}

/// A stop injected before dispatch `n` is a cancellation, never a verdict:
/// it carries a stop record of dispatch `n`, repeats exactly, and once `n`
/// is past the last dispatch the call completes with the interpreter's value.
#[trace("TC-1385")]
#[test]
fn a_stop_at_a_step_is_a_cancellation_and_reproduces() {
    let package = package_of(SOURCE);
    let names: Vec<_> = cases().iter().map(|(n, _)| *n).collect();
    let prepared = prepare(&package, &names);
    let mut stopped = 0;
    for (function, tuples) in cases() {
        let arguments = crate::common::copied(tuples.last().expect("a tuple"));
        let want = interpreted(&package, function, &arguments, ROOMY);
        let mut completed = false;
        for step in 1..=64_u64 {
            let at = Some(StopAtStep {
                step: NonZeroU64::new(step).expect("a step"),
                cause: CancelCause::Requested,
            });
            let run = |stop_at| {
                jitted_stopping(
                    &prepared,
                    &package,
                    function,
                    &arguments,
                    ROOMY,
                    SessionLimits::default(),
                    stop_at,
                )
            };
            let got = run(at);
            if got.cancelled {
                stopped += 1;
                assert_ne!(got.result, want.result, "{function} step {step}");
                if let Some(record) = &got.stop {
                    assert_eq!(record.steps, step, "{function} step {step}");
                }
                let again = run(at);
                assert_eq!(got.result, again.result, "{function} step {step}");
            } else {
                assert_eq!(got.result, want.result, "{function} step {step}");
                completed = true;
                break;
            }
        }
        assert!(completed, "{function} never completed within 64 steps");
    }
    assert!(stopped > 0, "no function was stopped at a step");
}

/// The interpreter reports the same cancellation class for a stop injected
/// at its first dispatch.
#[trace("TC-1385")]
#[test]
fn a_stop_at_the_first_step_is_a_cancellation_in_both_backends() {
    let package = package_of(SOURCE);
    let prepared = prepare(&package, &["add", "twice"]);
    let at = Some(StopAtStep {
        step: NonZeroU64::MIN,
        cause: CancelCause::Requested,
    });
    for (function, arguments) in [("add", vec![int(3), int(4)]), ("twice", vec![int(3)])] {
        let want = interpreted_stopping(&package, function, &arguments, ROOMY, at);
        let got = jitted_stopping(
            &prepared,
            &package,
            function,
            &arguments,
            ROOMY,
            SessionLimits::default(),
            at,
        );
        assert!(want.cancelled, "{function} interpreter {}", want.result);
        assert!(got.cancelled, "{function} jit {}", got.result);
    }
}

/// Result comparison sees the value, not only its kind: two decimals, records
/// or texts of the right kind that differ are different results.
#[test]
fn a_differing_value_of_the_same_kind_is_detected() {
    use crate::common::{decimal, same_value};
    use filament_exact::Value;
    let one = Value::Decimal(decimal(1, 0));
    assert!(same_value(&one, &Value::Decimal(decimal(1, 0))));
    assert!(!same_value(&one, &Value::Decimal(decimal(2, 0))));

    let package = package_of(
        "function one using v(): Decimal[-10, 10; 0, 0; nearest-even] pure { decimal(1, 0) }\n\
         function two using v(): Decimal[-10, 10; 0, 0; nearest-even] pure { decimal(2, 0) }\n",
    );
    let prepared = prepare(&package, &["one", "two"]);
    let interpreted_one = interpreted(&package, "one", &[], ROOMY);
    assert!(interpreted_one.result == jitted(&prepared, &package, "one", &[], ROOMY).result);
    assert!(interpreted_one.result != jitted(&prepared, &package, "two", &[], ROOMY).result);
}
