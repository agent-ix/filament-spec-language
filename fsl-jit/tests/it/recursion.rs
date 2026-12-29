// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1056: recursive JIT calls use heap activations and preserve interpreter behavior.

use std::num::NonZeroU64;
use std::time::{Duration, Instant};

use filament_eval::execution::PreparedEntries;
use filament_eval::{CallFailure, StopAtStep};
use filament_exact::{Bounds, Cancel, CancelCause};
use ix_trace_rs::trace;

use crate::common::{
    int, interpreted, jitted, jitted_over, jitted_stopping, jitted_with_session, package_of,
    prepare, unsupported_names, ROOMY,
};

/// The depth the heap-frame checks recurse to, far past any native stack.
const DEEP: u64 = 1_000_000;

/// Live occurrences a recursion of `depth` holds at its bottom: it runs
/// `depth + 1` frames (n = depth down to 0), each its one argument plus itself.
const fn live_occurrences_for_depth(depth: u64) -> u64 {
    2 * (depth + 1)
}

/// The default session limits with the live-occurrence limit sized for `depth`.
fn session_for_depth(depth: u64) -> filament_eval::SessionLimits {
    filament_eval::SessionLimits {
        live_occurrences: live_occurrences_for_depth(depth),
        ..filament_eval::SessionLimits::default()
    }
}

fn median(mut samples: Vec<Duration>) -> Duration {
    samples.sort_unstable();
    samples[samples.len() / 2]
}

/// Paired payback probe for QSL-5064. It reports each prepared entry
/// separately so an aggregate speedup cannot hide a workload that never
/// repays its JIT preparation cost.
#[trace("FR-294-AC-3", "FR-560-AC-7")]
#[test]
#[ignore = "51-pair release measurement for QSL-5064"]
fn qsl_5064_prepared_entry_reuse_measurement() {
    use std::fmt::Write;

    let mut source = String::from(
        "type Total = Integer;\
         function bounded_entry using v(n: Int[0, 100]): Int[0, 100] pure { n }\
         function even using v(n: Int[0, 100]): Boolean pure decreases(n) { if n = 0 then true else odd(n - 1) }\
         function odd using v(n: Int[0, 100]): Boolean pure decreases(n) { if n = 0 then false else even(n - 1) }\
         function input_values using v(n: Int[0, 4]): Sequence<Total> pure { sequence[n] }\
         function folded using v(n: Int[0, 4]): Integer pure { fold<Total>(acc, x in input_values(n): acc + x, identity: 0) }\n",
    );
    for index in (0..1_000).rev() {
        let body = if index == 999 {
            "n".to_owned()
        } else {
            format!("chain_{}(n)", index + 1)
        };
        writeln!(
            source,
            "function chain_{index} using v(n: Int[0, 1]): Integer pure {{ {body} }}"
        )
        .expect("the chain declaration formats");
    }
    let package = package_of(&source);
    let workloads = [
        ("bounded", "bounded_entry", vec![int(5)]),
        ("mutual", "even", vec![int(24)]),
        ("fold", "folded", vec![int(4)]),
        ("chain", "chain_0", vec![int(1)]),
    ];

    for (shape, entry, arguments) in workloads {
        let prepare_start = Instant::now();
        let prepared = prepare(&package, &[entry]);
        let prepare_elapsed = prepare_start.elapsed();
        assert!(unsupported_names(&prepared).is_empty());

        let interpreter_start = Instant::now();
        let interpreter_first = interpreted(&package, entry, &arguments, ROOMY);
        let interpreter_first_elapsed = interpreter_start.elapsed();
        let jit_start = Instant::now();
        let jit_first = jitted(&prepared, &package, entry, &arguments, ROOMY);
        let jit_first_elapsed = jit_start.elapsed();
        assert!(
            interpreter_first.result.contains("Completed"),
            "{shape} interpreter first call must complete"
        );
        assert!(
            jit_first.result.contains("Completed"),
            "{shape} JIT first call must complete"
        );
        assert_eq!(
            jit_first.result, interpreter_first.result,
            "{shape} first call"
        );

        let mut interpreter_samples = Vec::with_capacity(51);
        let mut jit_samples = Vec::with_capacity(51);
        for pair in 0..51 {
            let (interpreter_elapsed, jit_elapsed) = if pair % 2 == 0 {
                let start = Instant::now();
                let interpreted = interpreted(&package, entry, &arguments, ROOMY);
                let interpreter_elapsed = start.elapsed();
                let start = Instant::now();
                let jitted = jitted(&prepared, &package, entry, &arguments, ROOMY);
                let jit_elapsed = start.elapsed();
                assert!(
                    interpreted.result.contains("Completed"),
                    "{shape} pair {pair}"
                );
                assert!(jitted.result.contains("Completed"), "{shape} pair {pair}");
                assert_eq!(jitted.result, interpreted.result, "{shape} pair {pair}");
                (interpreter_elapsed, jit_elapsed)
            } else {
                let start = Instant::now();
                let jitted = jitted(&prepared, &package, entry, &arguments, ROOMY);
                let jit_elapsed = start.elapsed();
                let start = Instant::now();
                let interpreted = interpreted(&package, entry, &arguments, ROOMY);
                let interpreter_elapsed = start.elapsed();
                assert!(
                    interpreted.result.contains("Completed"),
                    "{shape} pair {pair}"
                );
                assert!(jitted.result.contains("Completed"), "{shape} pair {pair}");
                assert_eq!(jitted.result, interpreted.result, "{shape} pair {pair}");
                (interpreter_elapsed, jit_elapsed)
            };
            interpreter_samples.push(interpreter_elapsed);
            jit_samples.push(jit_elapsed);
        }
        let interpreter_median = median(interpreter_samples);
        let jit_median = median(jit_samples);
        let saved = interpreter_median.saturating_sub(jit_median);
        let first_call_cost =
            (prepare_elapsed + jit_first_elapsed).saturating_sub(interpreter_first_elapsed);
        let payback_calls = if first_call_cost.is_zero() {
            Some(0)
        } else if saved.is_zero() {
            None
        } else {
            Some(first_call_cost.as_nanos().div_ceil(saved.as_nanos()))
        };
        let total_calls_to_payback = payback_calls.map(|additional| additional.saturating_add(1));
        eprintln!(
            "QSL-5064 {shape}: prepare={prepare_elapsed:?}, generated_code_bytes={}, page_rounded_code_bytes={}, retained_clause_metadata_entries={}, retained_operand_records={}, retained_operand_shallow_bytes={}, interpreter_first={interpreter_first_elapsed:?}, jit_first={jit_first_elapsed:?}, interpreter_median={interpreter_median:?}, jit_median={jit_median:?}, total_calls_to_payback={total_calls_to_payback:?}, unsupported_entries={}",
            prepared.generated_code_bytes(),
            prepared.generated_code_bytes().div_ceil(4096) * 4096,
            prepared.retained_clause_metadata_entries(),
            prepared.retained_operand_records(),
            prepared.retained_operand_shallow_bytes(),
            prepared.unsupported().len()
        );
    }
}

#[trace("FR-1056-AC-1", "FR-295-AC-3", "FR-262-AC-1")]
#[test]
fn recursive_count_matches_interpreter() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let package = package_of(
                "function recursive_count using v(n: Int[0, 1000000]): Integer pure decreases(n) {\
                 if n = 0 then 0 else recursive_count(n - 1) + 1\
                 }",
            );
            let prepared = prepare(&package, &["recursive_count"]);
            assert!(unsupported_names(&prepared).is_empty());
            for depth in [10, 20] {
                let arguments = [int(depth)];
                let expected = interpreted(&package, "recursive_count", &arguments, ROOMY);
                let actual = jitted(&prepared, &package, "recursive_count", &arguments, ROOMY);
                assert_eq!(actual.result, expected.result);
            }
            for depth in [10_000, DEEP] {
                let counted = jitted_with_session(
                    &prepared,
                    &package,
                    "recursive_count",
                    &[int(depth as i64)],
                    ROOMY,
                    session_for_depth(depth),
                );
                assert!(
                    counted.result.contains(&format!("Integer({depth})")),
                    "{}",
                    counted.result
                );
            }
        })
        .expect("the small-stack thread starts")
        .join()
        .expect("self recursion completes on the limited native stack");
}

#[trace("FR-1056-AC-1", "FR-1056-AC-2", "FR-295-AC-3")]
#[test]
fn tail_mutual_recursion_uses_small_native_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let package = package_of(
                "function even using v(n: Int[0, 1000000]): Boolean pure decreases(n) {\
                 if n = 0 then true else odd(n - 1)\
                 }\
                 function odd using v(n: Int[0, 1000000]): Boolean pure decreases(n) {\
                 if n = 0 then false else even(n - 1)\
                 }",
            );
            let prepared = prepare(&package, &["even", "odd"]);
            assert!(unsupported_names(&prepared).is_empty());
            for depth in [10, 20] {
                let arguments = [int(depth)];
                let expected = interpreted(&package, "even", &arguments, ROOMY);
                let actual = jitted(&prepared, &package, "even", &arguments, ROOMY);
                assert_eq!(actual.result, expected.result);
            }
            for depth in [10_000, DEEP] {
                let parity = jitted_with_session(
                    &prepared,
                    &package,
                    "even",
                    &[int(depth as i64)],
                    ROOMY,
                    session_for_depth(depth),
                );
                assert!(parity.result.contains("Boolean(true)"), "{}", parity.result);
            }
        })
        .expect("the small-stack thread starts")
        .join()
        .expect("mutual recursion completes on the limited native stack");
}

#[trace("FR-1056-AC-2")]
#[test]
fn long_acyclic_call_chain_uses_bounded_native_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let mut declarations = String::new();
            for index in (0..15_000).rev() {
                let body = if index == 14_999 {
                    "0".to_owned()
                } else {
                    format!("chain_{}(n)", index + 1)
                };
                declarations.push_str(&format!(
                    "function chain_{index} using v(n: Int[0, 1]): Integer pure {{ {body} }}\n"
                ));
            }
            let package = package_of(&declarations);
            let prepared = prepare(&package, &["chain_0"]);
            assert!(unsupported_names(&prepared).is_empty());
            let arguments = [int(1)];
            let expected = interpreted(&package, "chain_0", &arguments, ROOMY);
            let actual = jitted(&prepared, &package, "chain_0", &arguments, ROOMY);
            assert_eq!(actual.result, expected.result);
        })
        .expect("the small-stack thread starts")
        .join()
        .expect("the acyclic chain completes on the small native stack");
}

#[trace("FR-560-AC-9")]
#[test]
fn checked_expression_depth_does_not_grow_the_preparation_stack() {
    use std::fmt::Write;

    for depth in [10_000, 100_000] {
        let mut declaration = "function deep using v(x: Int[0, 1]): Int[0, 1] pure { ".to_owned();
        // A deep binding chain exercises lowering depth directly. It keeps
        // the fixture's exact arithmetic and generated machine code small.
        let mut previous = "x".to_owned();
        for index in 0..depth {
            let binding = format!("binding_{index}");
            write!(declaration, "let {binding} = {previous} in ").unwrap();
            previous = binding;
        }
        write!(declaration, "{previous} }}").unwrap();
        let package = package_of(&declaration);
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(512 * 1024)
                .spawn_scoped(scope, || {
                    use fsl_eval::execution::{ExecutionBackend, PrepareFailure, PrepareLimits};
                    let prepared = match fsl_jit::Jit.prepare(
                        &package,
                        &crate::common::select(&["deep"]),
                        &PrepareLimits::default(),
                        &Cancel::new(),
                    ) {
                        Ok(prepared) => prepared,
                        Err(PrepareFailure::Limit(_)) => return,
                        Err(error) => panic!("depth {depth} failed preparation: {error:?}"),
                    };
                    assert!(
                        unsupported_names(&prepared).is_empty(),
                        "checked expression depth {depth} is supported"
                    );
                    let args = [int(1)];
                    let expected = interpreted(&package, "deep", &args, ROOMY);
                    let actual = jitted(&prepared, &package, "deep", &args, ROOMY);
                    assert_eq!(actual.result, expected.result, "checked depth {depth}");
                })
                .expect("the small-stack thread starts")
                .join()
                .expect("deep checked expressions complete without overflowing the stack");
        });
    }
}

#[trace("FR-1056-AC-1", "FR-1056-AC-3", "FR-295-AC-3")]
#[test]
fn non_tail_recursive_sum_uses_heap_continuations() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let package = package_of(
                "type Total = Integer;\
                 function recursive_total using v(n: Int[0, 1000000]): Integer pure decreases(n) {\
                 if n = 0 then 0 else recursive_total(n - 1) + n\
                 }\
                 function nested using v(n: Int[0, 1000000]): Integer pure decreases(n) {\
                 if n = 0 then 0 else nested(n - 1) + n + 1\
                 }\
                 function twice using v(n: Int[0, 16]): Integer pure decreases(n) {\
                 if n = 0 then 1 else twice(n - 1) + twice(n - 1)\
                 }\
                 function negated using v(n: Int[0, 16]): Integer pure decreases(n) {\
                 if n = 0 then 1 else -negated(n - 1)\
                 }\
                 function input_values using v(n: Int[0, 4]): Sequence<Total> pure {\
                 sequence[n]\
                 }\
                 function recurse_yes using v(n: Int[0, 16]): Boolean pure decreases(n) {\
                 if n = 0 then true else recurse_test(n - 1)\
                 }\
                 function recurse_test using v(n: Int[0, 16]): Boolean pure decreases(n) {\
                 if n = 0 then false else if recurse_yes(n - 1) then true else false\
                 }\
                 function collected using v(n: Int[0, 4]): Integer pure decreases(n) {\
                 if n = 0 then 0 else let values: Sequence<Integer>[1, 1] = sequence[collected(n - 1)] in size(values)\
                 }\
                 function queried using v(n: Int[0, 4]): Integer pure decreases(n) {\
                 if n = 0 then 0 else sum<Total>(x in input_values(n): queried(n - 1) + x)\
                 }\
                 function folded using v(n: Int[0, 4]): Integer pure decreases(n) {\
                 if n = 0 then 0 else fold<Total>(acc, x in input_values(n): acc + folded(n - 1), identity: 0)\
                 }",
            );
            let prepared = prepare(
                &package,
                &[
                    "recursive_total",
                    "nested",
                    "twice",
                    "negated",
                    "input_values",
                    "recurse_yes",
                    "recurse_test",
                    "collected",
                    "queried",
                    "folded",
                ],
            );
            assert!(unsupported_names(&prepared).is_empty());
            for depth in [10, 20] {
                let arguments = [int(depth)];
                let expected = interpreted(&package, "recursive_total", &arguments, ROOMY);
                let actual = jitted(&prepared, &package, "recursive_total", &arguments, ROOMY);
                assert_eq!(actual.result, expected.result);
            }
            let needed = live_occurrences_for_depth(DEEP);
            let deep = [int(DEEP as i64)];
            for depth in [10_000, DEEP] {
                let completed = jitted_with_session(
                    &prepared, &package, "recursive_total", &[int(depth as i64)],
                    ROOMY, session_for_depth(depth),
                );
                let sum = depth * (depth + 1) / 2;
                assert!(completed.result.contains(&format!("Integer({sum})")), "{}", completed.result);
            }
            // Control: the default session limit stops the same call, as a limit
            // and not as a native-stack overflow.
            assert!(needed > filament_eval::SessionLimits::default().live_occurrences);
            let stopped = jitted(&prepared, &package, "recursive_total", &deep, ROOMY);
            assert!(
                stopped.result.contains("limit: LiveOccurrences"),
                "{}",
                stopped.result
            );
            let arguments = [int(32)];
            let expected = interpreted(&package, "nested", &arguments, ROOMY);
            let actual = jitted(&prepared, &package, "nested", &arguments, ROOMY);
            assert_eq!(actual.result, expected.result);
            for depth in [1, 4, 8] {
                let arguments = [int(depth)];
                let expected = interpreted(&package, "recurse_test", &arguments, ROOMY);
                let actual = jitted(&prepared, &package, "recurse_test", &arguments, ROOMY);
                assert_eq!(actual.result, expected.result);
            }
            for depth in [1, 4, 8] {
                let arguments = [int(depth)];
                let expected = interpreted(&package, "twice", &arguments, ROOMY);
                let actual = jitted(&prepared, &package, "twice", &arguments, ROOMY);
                assert_eq!(actual.result, expected.result);
            }
            for depth in [1, 4, 8] {
                let arguments = [int(depth)];
                let expected = interpreted(&package, "negated", &arguments, ROOMY);
                let actual = jitted(&prepared, &package, "negated", &arguments, ROOMY);
                assert_eq!(actual.result, expected.result);
            }
            for depth in [1, 4, 8] {
                let arguments = [int(depth)];
                let expected = interpreted(&package, "selected", &arguments, ROOMY);
                let actual = jitted(&prepared, &package, "selected", &arguments, ROOMY);
                assert_eq!(actual.result, expected.result);
            }
            for function in ["collected", "queried", "folded"] {
                for depth in [1, 3] {
                    let arguments = [int(depth)];
                    let expected = interpreted(&package, function, &arguments, ROOMY);
                    let actual = jitted(&prepared, &package, function, &arguments, ROOMY);
                    assert_eq!(actual.result, expected.result, "{function}({depth})");
                }
            }
        })
        .expect("the small-stack thread starts")
        .join()
        .expect("non-tail recursion completes on the limited native stack");
}

#[trace("FR-1056-AC-3", "FR-098-AC-27", "FR-100-AC-20", "FR-294-AC-9")]
#[test]
fn recursive_sum_stops_at_a_step_with_its_frames_and_cleans_up_after_cancellation() {
    let package = package_of(
        "function recursive_total using v(n: Int[0, 1000000]): Integer pure decreases(n) {\
         if n = 0 then 0 else recursive_total(n - 1) + n\
         }",
    );
    let prepared = prepare(&package, &["recursive_total"]);
    let arguments = [int(32)];

    // A reached dispatch boundary retains the cause and open native frames.
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let at = Some(StopAtStep {
            step: NonZeroU64::new(40).expect("a step"),
            cause,
        });
        let stopped = jitted_stopping(
            &prepared,
            &package,
            "recursive_total",
            &arguments,
            ROOMY,
            filament_eval::SessionLimits::default(),
            at,
        );
        assert!(stopped.cancelled, "{}", stopped.result);
        let record = stopped.stop.expect("a stop carries its record");
        assert_eq!(record.steps, 40);
        assert!(
            matches!(record.canonical.as_ref().map(|common| common.cause),
            Some(found) if found == filament_exact::StopCause::from(cause))
        );
        assert!(
            record.frames.len() > 1,
            "a recursive stop retains its open frames: {record:?}"
        );
    }
    let expected = interpreted(&package, "recursive_total", &arguments, ROOMY);
    let again = jitted(&prepared, &package, "recursive_total", &arguments, ROOMY);
    assert_eq!(again.result, expected.result);

    // A handle tripped before the call stops it before any dispatch.
    let pre_cancel = Cancel::new();
    pre_cancel.cancel(CancelCause::Requested);
    let stopped_before_growth = call_under(&prepared, &pre_cancel, 32);
    assert!(matches!(
        stopped_before_growth,
        Err(CallFailure::Cancelled(CancelCause::Requested))
    ));

    assert!(
        jitted(&prepared, &package, "recursive_total", &[int(4)], ROOMY)
            .result
            .contains("Completed")
    );
}

/// One `recursive_total(n)` call whose bounds carry `cancel`, under a session
/// roomy enough that only the cancellation can stop it.
fn call_under(
    prepared: &fsl_jit::PreparedJit<'_>,
    cancel: &Cancel,
    n: i64,
) -> Result<filament_eval::Evaluation, CallFailure> {
    jitted_over(
        prepared,
        "recursive_total",
        &[int(n)],
        &Bounds::new(ROOMY, cancel.clone()),
        session_for_depth(1_000_000),
        None,
    )
}
