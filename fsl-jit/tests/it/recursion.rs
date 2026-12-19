// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1056: recursive JIT calls use heap activations and preserve interpreter behavior.

use std::num::NonZeroU64;

use filament_eval::{CallFailure, FamilyOutcome, StopAtStep};
use filament_exact::{Bounds, Cancel, CancelCause, Outcome, Stop};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::execution::{CallLimits, PreparedCall, PreparedEntries};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::common::{
    int, interpreted, jitted, jitted_stopping, jitted_with_session, package_of, prepare,
    unsupported_names, with_exec, ROOMY,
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

#[trace("FR-1056-AC-1", "FR-295-AC-3", "FR-262-AC-1")]
#[test]
fn recursive_count_matches_interpreter() {
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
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
            let deep = [int(DEEP as i64)];
            let counted = jitted_with_session(
                &prepared,
                "recursive_count",
                &deep,
                ROOMY,
                session_for_depth(DEEP),
            );
            assert!(
                counted.result.contains("Integer(1000000)"),
                "{}",
                counted.result
            );
        })
        .expect("the small-stack thread starts")
        .join()
        .expect("self recursion completes on the limited native stack");
}

#[trace("FR-1056-AC-1", "FR-1056-AC-2", "FR-295-AC-3")]
#[test]
fn tail_mutual_recursion_uses_small_native_stack() {
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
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
            let deep = [int(DEEP as i64)];
            let parity = jitted_with_session(
                &prepared,
                &package,
                "even",
                &deep,
                ROOMY,
                session_for_depth(DEEP),
            );
            assert!(parity.result.contains("Boolean(true)"), "{}", parity.result);
        })
        .expect("the small-stack thread starts")
        .join()
        .expect("mutual recursion completes on the limited native stack");
}

#[trace("FR-1056-AC-2")]
#[test]
fn long_acyclic_call_chain_keeps_its_native_calls() {
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(|| {
            let mut declarations = String::new();
            for index in (0..256).rev() {
                let body = if index == 255 {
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
            let sized = session_for_depth(DEEP);
            let completed =
                jitted_with_session(&prepared, &package, "recursive_total", &deep, ROOMY, sized);
            assert!(
                completed.result.contains("Integer(500000500000)"),
                "{}",
                completed.result
            );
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

#[trace("FR-1056-AC-3", "FR-098-AC-27", "FR-100-AC-20")]
#[trace("FR-1056-AC-3", "FR-098-AC-27", "FR-100-AC-20")]
#[test]
fn recursive_sum_stops_at_a_step_with_its_frames_and_cleans_up_after_cancellation() {
    let package = package_of(
        "function recursive_total using v(n: Int[0, 1000000]): Integer pure decreases(n) {\
         if n = 0 then 0 else recursive_total(n - 1) + n\
         }",
    );
    let prepared = prepare(&package, &["recursive_total"]);
    let arguments = [int(32)];

    // A stop injected inside the recursion is a cancellation that keeps the
    // open frames of the recursion when it arose, and the next call is clean.
    let at = Some(StopAtStep {
        step: NonZeroU64::new(40).expect("a step"),
        cause: CancelCause::Requested,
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
        record.frames.len() > 1,
        "a recursive stop retains its open frames: {record:?}"
    );
    let expected = interpreted(&package, "recursive_total", &arguments, ROOMY);
    let again = jitted(&prepared, &package, "recursive_total", &arguments, ROOMY);
    assert_eq!(again.result, expected.result);

    // A handle tripped before the call stops it before any dispatch.
    let pre_cancel = Cancel::new();
    pre_cancel.cancel(CancelCause::Requested);
    let stopped_before_growth = call_under(&prepared, &package, &pre_cancel, 32);
    assert!(matches!(
        stopped_before_growth,
        Err(CallFailure::Cancelled(CancelCause::Requested))
    ));

    // A cancellation requested from another thread while the recursion runs
    // stops it with a cancellation, never a verdict.
    let polls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let polls_for_cancel = polls.clone();
    let cancel = Cancel::observing(move || {
        polls_for_cancel.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    });
    let cancel_for_thread = cancel.clone();
    let polls_for_thread = polls.clone();
    let finished = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let finished_for_thread = finished.clone();
    let canceller = std::thread::spawn(move || {
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
        while polls_for_thread.load(std::sync::atomic::Ordering::Relaxed) < 100
            && !finished_for_thread.load(std::sync::atomic::Ordering::Relaxed)
            && std::time::Instant::now() < deadline
        {
            std::thread::yield_now();
        }
        if !finished_for_thread.load(std::sync::atomic::Ordering::Relaxed)
            && polls_for_thread.load(std::sync::atomic::Ordering::Relaxed) >= 100
        {
            cancel_for_thread.cancel(CancelCause::Requested);
        }
    });
    let stopped = call_under(&prepared, &package, &cancel, 1_000_000);
    finished.store(true, std::sync::atomic::Ordering::Relaxed);
    canceller
        .join()
        .expect("the cancellation request completes");
    let cancelled = match &stopped {
        Err(CallFailure::Cancelled(CancelCause::Requested)) => true,
        Ok(evaluation) => matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        ),
        Err(_) => false,
    };
    assert!(cancelled, "{stopped:?}");
    assert!(
        jitted(&prepared, &package, "recursive_total", &[int(4)], ROOMY)
            .result
            .contains("Completed")
    );
}

/// One `recursive_total(n)` call whose bounds carry `cancel`.
fn call_under(
    prepared: &fsl_jit::PreparedJit<'_>,
    package: &fsl_package::CheckedPackage,
    cancel: &Cancel,
    n: i64,
) -> Result<filament_eval::Evaluation, CallFailure> {
    let bounds = Bounds::new(ROOMY, cancel.clone());
    let mut run = SuppliedRun::new(SuppliedLimits::default(), cancel.clone()).expect("a run");
    with_exec(package, &bounds, None, |exec| {
        prepared.call(
            PreparedCall {
                entry: &crate::common::name("recursive_total"),
                arguments: &[int(n)],
                environment: &ObjectEnvironment::default(),
                limits: &CallLimits {
                    session: Default::default(),
                },
                run: &mut run,
            },
            exec,
        )
    })
}
