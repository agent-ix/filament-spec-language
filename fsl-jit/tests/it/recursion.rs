// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1056: recursive JIT calls use heap activations and preserve interpreter behavior.

use filament_eval::CallFailure;
use filament_exact::{Cancel, CancelCause, LimitKind, Meter, Value};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::execution::{CallLimits, PreparedCall, PreparedEntries};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::common::{
    int, interpreted, jitted, jitted_with_session, package_of, prepare, unsupported_names,
    UNLIMITED,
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
                let expected = interpreted(&package, "recursive_count", &arguments, UNLIMITED);
                let actual = jitted(&prepared, "recursive_count", &arguments, UNLIMITED);
                assert_eq!(actual.result, expected.result);
                assert_eq!(actual.charges, expected.charges);
            }
            let deep = [int(DEEP as i64)];
            let counted = jitted_with_session(
                &prepared,
                "recursive_count",
                &deep,
                UNLIMITED,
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
                let expected = interpreted(&package, "even", &arguments, UNLIMITED);
                let actual = jitted(&prepared, "even", &arguments, UNLIMITED);
                assert_eq!(actual.result, expected.result);
                assert_eq!(actual.charges, expected.charges);
            }
            let deep = [int(DEEP as i64)];
            let parity =
                jitted_with_session(&prepared, "even", &deep, UNLIMITED, session_for_depth(DEEP));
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
            let expected = interpreted(&package, "chain_0", &arguments, UNLIMITED);
            let actual = jitted(&prepared, "chain_0", &arguments, UNLIMITED);
            assert_eq!(actual.result, expected.result);
            assert_eq!(actual.charges, expected.charges);
        })
        .expect("the small-stack thread starts")
        .join()
        .expect("the acyclic chain completes on the small native stack");
}

#[trace("FR-1056-AC-1", "FR-1056-AC-3", "FR-295-AC-3", "NFR-130-AC-4")]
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
                let expected = interpreted(&package, "recursive_total", &arguments, UNLIMITED);
                let actual = jitted(&prepared, "recursive_total", &arguments, UNLIMITED);
                assert_eq!(actual.result, expected.result);
                assert_eq!(actual.charges, expected.charges);
            }
            let needed = live_occurrences_for_depth(DEEP);
            let deep = [int(DEEP as i64)];
            let sized = session_for_depth(DEEP);
            let completed =
                jitted_with_session(&prepared, "recursive_total", &deep, UNLIMITED, sized);
            assert!(
                completed.result.contains("Integer(500000500000)"),
                "{}",
                completed.result
            );
            // Control: the default session limit stops the same call, as a limit
            // and not as a native-stack overflow.
            assert!(needed > filament_eval::SessionLimits::default().live_occurrences);
            let stopped = jitted(&prepared, "recursive_total", &deep, UNLIMITED);
            assert!(
                stopped.result.contains("limit_kind: LiveOccurrences"),
                "{}",
                stopped.result
            );
            let arguments = [int(32)];
            let expected = interpreted(&package, "nested", &arguments, UNLIMITED);
            let actual = jitted(&prepared, "nested", &arguments, UNLIMITED);
            assert_eq!(actual.result, expected.result);
            assert_eq!(actual.charges, expected.charges);
            for depth in [1, 4, 8] {
                let arguments = [int(depth)];
                let expected = interpreted(&package, "recurse_test", &arguments, UNLIMITED);
                let actual = jitted(&prepared, "recurse_test", &arguments, UNLIMITED);
                assert_eq!(actual.result, expected.result);
                assert_eq!(actual.charges, expected.charges);
            }
            for depth in [1, 4, 8] {
                let arguments = [int(depth)];
                let expected = interpreted(&package, "twice", &arguments, UNLIMITED);
                let actual = jitted(&prepared, "twice", &arguments, UNLIMITED);
                assert_eq!(actual.result, expected.result);
                assert_eq!(actual.charges, expected.charges);
            }
            for depth in [1, 4, 8] {
                let arguments = [int(depth)];
                let expected = interpreted(&package, "negated", &arguments, UNLIMITED);
                let actual = jitted(&prepared, "negated", &arguments, UNLIMITED);
                assert_eq!(actual.result, expected.result);
                assert_eq!(actual.charges, expected.charges);
            }
            for depth in [1, 4, 8] {
                let arguments = [int(depth)];
                let expected = interpreted(&package, "selected", &arguments, UNLIMITED);
                let actual = jitted(&prepared, "selected", &arguments, UNLIMITED);
                assert_eq!(actual.result, expected.result);
                assert_eq!(actual.charges, expected.charges);
            }
            for function in ["collected", "queried", "folded"] {
                for depth in [1, 3] {
                    let arguments = [int(depth)];
                    let expected = interpreted(&package, function, &arguments, UNLIMITED);
                    let actual = jitted(&prepared, function, &arguments, UNLIMITED);
                    assert_eq!(actual.result, expected.result, "{function}({depth})");
                    assert_eq!(actual.charges, expected.charges, "{function}({depth})");
                }
            }
        })
        .expect("the small-stack thread starts")
        .join()
        .expect("non-tail recursion completes on the limited native stack");
}

#[trace("FR-1056-AC-3", "FR-098-AC-27", "FR-100-AC-20")]
#[test]
fn recursive_sum_preserves_work_boundary_and_cleans_up_after_cancellation() {
    let package = package_of(
        "function recursive_total using v(n: Int[0, 1000000]): Integer pure decreases(n) {\
         if n = 0 then 0 else recursive_total(n - 1) + n\
         }",
    );
    let prepared = prepare(&package, &["recursive_total"]);
    let arguments = [int(32)];
    let work = interpreted_work_units(&package, "recursive_total", &arguments);
    let mut limits = UNLIMITED;
    limits.work_units = work - 1;
    let mut meter = Meter::new(limits);
    let cancel = Cancel::new();
    let mut run = SuppliedRun::new(SuppliedLimits::default(), cancel.clone()).expect("a run");
    let stopped = prepared
        .call_metered(fsl_eval::execution::PreparedCall {
            entry: &crate::common::name("recursive_total"),
            arguments: &arguments,
            environment: &ObjectEnvironment::default(),
            limits: &fsl_eval::execution::CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            meter: &mut meter,
            run: &mut run,
            cancel: &cancel,
        })
        .expect("a metered recursion stop is an evaluation");
    assert!(
        stopped.frame_depth > 0,
        "a recursive stop retains its open frame depth after cleanup"
    );

    for budget in [work, work - 1] {
        let mut limits = UNLIMITED;
        limits.work_units = budget;
        let expected = interpreted(&package, "recursive_total", &arguments, limits);
        let actual = jitted(&prepared, "recursive_total", &arguments, limits);
        if budget == work {
            assert_eq!(actual.result, expected.result);
        } else {
            assert!(expected.result.contains("Incomplete("));
            assert!(actual.result.contains("Incomplete("));
        }
        assert_eq!(actual.charges, expected.charges);
    }

    let pre_cancel = Cancel::new();
    pre_cancel.cancel(CancelCause::Requested);
    let mut pre_cancel_run =
        SuppliedRun::new(SuppliedLimits::default(), pre_cancel.clone()).expect("a run");
    let entry = crate::common::name("recursive_total");
    let arguments = [int(32)];
    let environment = ObjectEnvironment::default();
    let limits = CallLimits {
        session: Default::default(),
    };
    let mut meter = filament_exact::Meter::new(UNLIMITED).with_cancel(pre_cancel.clone());
    let stopped_before_growth = prepared.call(PreparedCall {
        entry: &entry,
        arguments: &arguments,
        environment: &environment,
        limits: &limits,
        meter: &mut meter,
        run: &mut pre_cancel_run,
        cancel: &pre_cancel,
    });
    assert!(matches!(
        stopped_before_growth,
        Err(CallFailure::Cancelled(CancelCause::Requested))
    ));

    let observed_charges = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let observed_charges_for_cancel = observed_charges.clone();
    let cancel = Cancel::observing(move || {
        observed_charges_for_cancel.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    });
    let cancel_for_thread = cancel.clone();
    let observed_for_thread = observed_charges.clone();
    let finished = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let finished_for_thread = finished.clone();
    let canceller = std::thread::spawn(move || {
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
        while observed_for_thread.load(std::sync::atomic::Ordering::Relaxed) < 100
            && !finished_for_thread.load(std::sync::atomic::Ordering::Relaxed)
            && std::time::Instant::now() < deadline
        {
            std::thread::yield_now();
        }
        if !finished_for_thread.load(std::sync::atomic::Ordering::Relaxed)
            && observed_for_thread.load(std::sync::atomic::Ordering::Relaxed) >= 100
        {
            cancel_for_thread.cancel(CancelCause::Requested);
        }
    });
    let mut run = SuppliedRun::new(SuppliedLimits::default(), cancel.clone()).expect("a run");
    let entry = crate::common::name("recursive_total");
    let arguments = [int(1_000_000)];
    let environment = ObjectEnvironment::default();
    let limits = CallLimits {
        session: Default::default(),
    };
    let mut meter = filament_exact::Meter::new(UNLIMITED).with_cancel(cancel.clone());
    let stopped = prepared.call(PreparedCall {
        entry: &entry,
        arguments: &arguments,
        environment: &environment,
        limits: &limits,
        meter: &mut meter,
        run: &mut run,
        cancel: &cancel,
    });
    finished.store(true, std::sync::atomic::Ordering::Relaxed);
    canceller
        .join()
        .expect("the cancellation request completes");
    assert!(matches!(
        stopped,
        Err(CallFailure::Cancelled(CancelCause::Requested))
    ));
    assert!(jitted(&prepared, "recursive_total", &[int(4)], UNLIMITED)
        .result
        .contains("Ok"));
}

fn interpreted_work_units(
    package: &fsl_package::CheckedPackage,
    function: &str,
    arguments: &[Value],
) -> u64 {
    let mut meter = Meter::new(UNLIMITED);
    let cancel = Cancel::new();
    let mut run = SuppliedRun::new(SuppliedLimits::default(), cancel).expect("a run");
    let _ = package.call_supplied(
        &crate::common::name(function),
        arguments.to_vec(),
        &ObjectEnvironment::default(),
        &mut meter,
        &mut run,
    );
    meter.consumed(LimitKind::WorkUnits)
}
