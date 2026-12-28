// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-294, FR-561, FR-568: prepare limits, cancellation, kernel statuses
//! passed up unchanged, and the confinement of `unsafe`.

use filament_eval::CallFailure;
use filament_exact::{Cancel, CancelCause, Integer, Value};
use fsl_foundation::Setting;
use fsl_eval::execution::{ExecutionBackend, PrepareFailure, PrepareLimits, PreparedEntries};
use fsl_jit::Jit;
use ix_trace_rs::trace;

use crate::common::{
    int, interpreted, jitted, jitted_call, package_of, prepare, select, ROOMY,
};

const SOURCE: &str = "\
 function narrow using v(a: Int[0, 9], b: Int[0, 9]): Int[0, 18] pure { a + b }\n\
 function id using v(a: Int[0, 9]): Integer pure { a + 0 }\n";

mod backend_conformance {
    use super::*;

    #[trace(
        "TC-778",
        "FR-294-AC-8",
        "FR-294-AC-9",
        "FR-255-AC-81",
        "FR-568-AC-2"
    )]
    #[test]
    fn call_session_limit_is_enforced() {
        use filament_eval::FamilyOutcome;
        use filament_exact::{LimitKind, Needed, Outcome, Stop};
        use fsl_eval::execution::{CallLimits, PreparedCall};
        use fsl_semantics::model::object_environment::ObjectEnvironment;
        use crate::common::{bounds, name, supplied_run, with_ctx};

        let package = package_of("function seven using v(): Integer pure { 7 }");
        let prepared = prepare(&package, &["seven"]);
        let selected = name("seven");
        let entry = prepared.entry(&selected).expect("the translated borrowed entry");
        for bound in [0, 1] {
            let bounds = bounds(ROOMY);
            let limits = CallLimits { session: filament_eval::SessionLimits {
                live_occurrences: bound, held: 0, held_frames: 0,
            }};
            let environment = ObjectEnvironment::default();
            for borrowed in [true, false] {
                let mut run = supplied_run(&bounds);
                let result = with_ctx(&bounds, None, |ctx| {
                    if borrowed {
                        entry.call(&[], &environment, &limits, ctx, &mut run)
                    } else {
                        prepared.call(PreparedCall {
                            entry: &selected, arguments: &[], environment: &environment,
                            limits: &limits, ctx, run: &mut run, cancel: bounds.cancel(),
                        })
                    }
                }).expect("the call admits");
                if bound == 0 {
                    use filament_exact::{StopCause, StopNeeded, StopUnit};
                    assert!(matches!(result.outcome, FamilyOutcome::Evaluated(Outcome::Stopped(
                        Stop::ValueLimit { limit: LimitKind::LiveOccurrences, bound: 0, needed: Needed::Exact(1) }
                    ))));
                    let canonical = result.stop.expect("the frame denial retains a stop")
                        .canonical.expect("the stop has the common record");
                    assert_eq!(canonical.cause, StopCause::LiveFrames);
                    assert_eq!(canonical.setting, Some("evaluation.live_occurrences"));
                    assert_eq!(canonical.bound, Some(0));
                    assert_eq!(canonical.needed, Some(StopNeeded { amount: Needed::Exact(1), unit: StopUnit::Frames }));
                } else {
                    let FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) = result.outcome else {
                        panic!("one occurrence admits a nullary frame");
                    };
                    assert_eq!(value, Integer::from(7_i64));
                }
            }
        }
    }
}

#[trace("TC-1385")]
#[test]
fn a_declared_result_bound_gives_the_interpreters_outcome() {
    let package = package_of(SOURCE);
    let prepared = prepare(&package, &["narrow"]);
    for (a, b) in [(0, 0), (4, 5), (9, 9)] {
        let arguments = [int(a), int(b)];
        let want = interpreted(&package, "narrow", &arguments, ROOMY);
        let got = jitted(&prepared, &package, "narrow", &arguments, ROOMY);
        assert_eq!(got.result, want.result, "{a} {b}");
    }
}

/// A call whose cancellation handle is already tripped stops before any
/// dispatch with `Cancelled`, never a verdict, and the handle is the caller's
/// own: the next call under a fresh handle completes.
#[trace("TC-1382")]
#[test]
fn a_call_with_a_cancelled_handle_returns_cancelled_requested() {
    let package = package_of(SOURCE);
    let prepared = prepare(&package, &["id"]);
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let bounds = filament_exact::Bounds::new(crate::common::ROOMY, cancel);
    let result = crate::common::jitted_over(
        &prepared,
        "id",
        &[int(1)],
        &bounds,
        filament_eval::SessionLimits::default(),
        None,
    );
    assert!(matches!(
        result,
        Err(CallFailure::Cancelled(CancelCause::Requested))
    ));
    assert!(jitted_call(&prepared, &package, "id", &[int(1)]).is_ok());
}

#[trace("FR-295-AC-3")]
#[test]
fn prepare_stops_at_a_compile_work_unit_or_code_byte_limit() {
    let package = package_of(SOURCE);
    for limits in [
        PrepareLimits {
            compile_steps: 0,
            ..PrepareLimits::default()
        },
        PrepareLimits {
            code_bytes: 0,
            ..PrepareLimits::default()
        },
    ] {
        let result = Jit.prepare(&package, &select(&["id"]), &limits, &Cancel::new());
        assert!(matches!(result, Err(PrepareFailure::Limit(_))));
    }
}

/// One executable code byte is below the minimum generated entry and returns
/// the named preparation limit (FR-295-AC-3).
#[trace("FR-295-AC-3")]
#[test]
fn prepare_code_bytes_one_is_a_typed_limit_refusal() {
    let package = package_of(SOURCE);
    let result = Jit.prepare(
        &package,
        &select(&["id"]),
        &PrepareLimits {
            code_bytes: 1,
            ..PrepareLimits::default()
        },
        &Cancel::new(),
    );
    assert!(matches!(
        result,
        Err(PrepareFailure::Limit(limit)) if limit.setting() == Setting::PrepareCodeBytes
    ));
}

#[test]
fn prepare_with_a_cancelled_handle_is_cancelled() {
    let package = package_of(SOURCE);
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let result = Jit.prepare(
        &package,
        &select(&["id"]),
        &PrepareLimits::default(),
        &cancel,
    );
    assert!(matches!(
        result,
        Err(PrepareFailure::Cancelled(CancelCause::Requested))
    ));
}

#[test]
#[trace("TC-778", "FR-294-AC-9")]
fn prepare_observes_the_original_handle_at_executable_memory_admission() {
    let package = package_of(SOURCE);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        let mut reached = false;
        let result = Jit.prepare_with_executable_memory_provider_for_test(
            &package, &select(&["id"]), &PrepareLimits::default(), &cancel,
            || {
                reached = true;
                cancel.cancel(cause);
                true
            },
        );
        assert!(reached, "preparation reached the permission boundary");
        assert!(matches!(result, Err(PrepareFailure::Cancelled(found)) if found == cause));
    }
}

#[test]
#[trace("TC-778", "FR-294-AC-9")]
fn reached_kernel_and_result_copy_boundaries_observe_the_original_cancel() {
    use filament_eval::FamilyOutcome;
    use filament_exact::{Bounds, Outcome, Stop, StopCause};
    use fsl_jit::CallCheckpoint;
    use std::sync::{atomic::{AtomicBool, Ordering}, Arc};

    let package = package_of(
        "function total using v(n: Int[0, 1000]): Integer pure decreases(n) {\
         if n = 0 then 0 else total(n - 1) + n }",
    );
    let control = prepare(&package, &["total"]);
    let result = jitted(&control, &package, "total", &[int(4)], ROOMY);
    assert!(result.result.contains("Completed"), "{}", result.result);

    for checkpoint in [CallCheckpoint::KernelOperation, CallCheckpoint::ResultCopied] {
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            let original = cancel.clone();
            let reached = Arc::new(AtomicBool::new(false));
            let observed = Arc::clone(&reached);
            let prepared = prepare(&package, &["total"]).with_call_checkpoint(move |point| {
                if point == checkpoint && !observed.swap(true, Ordering::Relaxed) {
                    original.cancel(cause);
                }
            });
            let evaluation = crate::common::jitted_over(
                &prepared, "total", &[int(4)], &Bounds::new(ROOMY, cancel.clone()),
                filament_eval::SessionLimits::default(), None,
            ).expect("the selected native body reports its reached stop");
            assert!(reached.load(Ordering::Relaxed));
            assert_eq!(cancel.cause(), Some(cause));
            assert!(matches!(evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled { cause: found }))
                if found == cause
            ));
            let stop = evaluation.stop.expect("a reached compiled frame has a record");
            assert!(stop.steps > 0);
            assert_eq!(stop.canonical.expect("the common record").cause, StopCause::from(cause));
        }
    }
}

/// FR-568: no `unsafe` outside `exec.rs`. `make arch-lint-unsafe` checks the
/// whole workspace; this is the in-crate check of the same rule.
#[trace("TC-1400")]
#[test]
fn unsafe_code_appears_only_in_the_exec_module() {
    let sources = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut directories = vec![sources.clone()];
    while let Some(directory) = directories.pop() {
        for entry in std::fs::read_dir(directory).expect("source directory exists") {
            let entry = entry.expect("a source entry");
            let path = entry.path();
            let file_type = entry.file_type().expect("source entry type");
            if file_type.is_dir() {
                directories.push(path);
                continue;
            }
            if !file_type.is_file()
                || path.extension().and_then(|extension| extension.to_str()) != Some("rs")
            {
                continue;
            }
            let text = std::fs::read_to_string(&path).expect("readable");
            let code: String = text
                .lines()
                .filter(|line| !line.trim_start().starts_with("//"))
                .collect::<Vec<_>>()
                .join("\n");
            let uses_unsafe = code.contains("unsafe ") || code.contains("unsafe{");
            let allows = code.contains("allow(unsafe_code)");
            let is_exec = path == sources.join("exec.rs");
            let is_lib = path == sources.join("lib.rs");
            assert_eq!(uses_unsafe, is_exec, "{path:?}");
            assert!(!allows || is_lib, "{path:?}");
        }
    }
}

const SIGNATURE_SOURCE: &str = " function id using v(a: Int[0, 9]): Integer pure { a + 0 }\n";

/// A test hook records a wrong signature: the call returns `Fault` without
/// entering the code.
#[trace("TC-1400", "FR-568-AC-3", "FR-568-AC-5")]
#[test]
fn an_entry_with_a_wrongly_recorded_signature_returns_fault_without_being_called() {
    let package = package_of(SIGNATURE_SOURCE);
    let mut prepared = prepare(&package, &["id"]);
    prepared.record_signature_for_test(&crate::common::name("id"), 2, true);
    let result = jitted_call(&prepared, &package, "id", &[int(1)]);
    let Err(CallFailure::Fault(fault)) = result else {
        panic!("expected a Fault");
    };
    assert_eq!(fault.invariant(), "jit-entry-signature-mismatch");
}

/// A test entry returns a status outside the closed status type: `Fault`
/// and no value.
#[trace("TC-1400", "FR-568-AC-3")]
#[test]
fn a_status_outside_the_closed_status_type_returns_fault_and_no_value() {
    let package = package_of(SIGNATURE_SOURCE);
    let mut prepared = prepare(&package, &["id"]);
    prepared.return_out_of_range_status_for_test(&crate::common::name("id"));
    let result = jitted_call(&prepared, &package, "id", &[int(1)]);
    let Err(CallFailure::Fault(fault)) = result else {
        panic!("expected a Fault");
    };
    assert_eq!(fault.invariant(), "jit-entry-status-out-of-range");
}

/// The signature recorded at generation is read from the declared Cranelift
/// signature: one pointer parameter and a `u32` result.
#[trace("TC-1400")]
#[test]
fn a_generated_entry_records_the_entry_signature() {
    let package = package_of(SIGNATURE_SOURCE);
    let prepared = prepare(&package, &["id"]);
    assert_eq!(
        prepared.recorded_signature_for_test(&crate::common::name("id")),
        Some((1, true))
    );
}

const EDGE_SOURCE: &str = "\
 function narrow_mod using v(a: Int[0, 10], b: Int[0, 4000000000000000000]): Integer pure { (a mod 5) * b }\n\
 function fitting_mod using v(a: Int[0, 10], b: Int[0, 1000000000000000000]): Integer pure { (a mod 5) * b }\n\
 function unread using v(x: Int[0, 100000000000000000000]): Boolean pure { true }\n\
 function other using v(a: Int[0, 9]): Integer pure { a + 1 }\n";

/// The remainder is not monotone: `a mod 5` is 0 at both ends of `[0, 10]`
/// and 4 between them, so a product with `b` must not be judged to fit 64
/// bits from the ends. Exact values retain the result outside that interval.
#[trace("FR-560-AC-2", "FR-295-AC-1")]
#[test]
fn a_remainder_times_a_large_operand_is_not_judged_to_fit_from_the_interval_ends() {
    let package = package_of(EDGE_SOURCE);
    let prepared = prepare(&package, &["narrow_mod", "fitting_mod"]);
    assert!(crate::common::unsupported_names(&prepared).is_empty());
    let wide_arguments = [int(9), int(4_000_000_000_000_000_000)];
    let want = interpreted(&package, "narrow_mod", &wide_arguments, ROOMY);
    let got = jitted(&prepared, &package, "narrow_mod", &wide_arguments, ROOMY);
    assert_eq!(got.result, want.result);
    let arguments = [int(9), int(1_000_000_000_000_000_000)];
    let want = interpreted(&package, "fitting_mod", &arguments, ROOMY);
    let got = jitted(&prepared, &package, "fitting_mod", &arguments, ROOMY);
    assert_eq!(got.result, want.result);
}

/// A parameter the body does not read, of a type wider than 64 bits, is
/// admitted and ignored exactly as the interpreter does.
#[test]
fn an_unread_wide_parameter_is_not_a_fault() {
    let package = package_of(EDGE_SOURCE);
    let prepared = prepare(&package, &["unread"]);
    assert!(crate::common::unsupported_names(&prepared).is_empty());
    let big = Value::Integer(Integer::from(1_i128 << 65));
    let want = interpreted(&package, "unread", std::slice::from_ref(&big), ROOMY);
    let got = jitted(
        &prepared,
        &package,
        "unread",
        std::slice::from_ref(&big),
        ROOMY,
    );
    assert_eq!(got.result, want.result);
}

/// A function the caller did not select at `prepare` is a caller condition,
/// not a backend fault.
#[test]
fn a_function_not_selected_at_prepare_is_refused_not_faulted() {
    let package = package_of(EDGE_SOURCE);
    let prepared = prepare(&package, &["other"]);
    let result = jitted_call(&prepared, &package, "unread", &[int(1)]);
    assert!(matches!(result, Err(CallFailure::Input(_))), "{result:?}");
}

const WIDE_SOURCE: &str = "\
 record Wide { w: Int[0, 100000000000000000000]; }\n\
 function wide_read using v(a: Int[0, 100000000000000000000]): Boolean pure { a > 0 }\n\
 function calls_wide using v(): Boolean pure { wide_read(5) }\n\
 function wide_field using v(r: Wide): Boolean pure { r.w > 0 }\n\
 function calls_wide_field using v(): Boolean pure { wide_field(Wide{w: 9223372036854775808}) }\n";

/// Wide bounded values and their callers use the same exact representation.
#[trace("FR-560-AC-2", "FR-295-AC-1")]
#[test]
fn a_read_wide_integer_is_translated_without_substitution() {
    let package = package_of(WIDE_SOURCE);
    let names = ["wide_read", "calls_wide", "wide_field", "calls_wide_field"];
    let prepared = prepare(&package, &names);
    assert!(crate::common::unsupported_names(&prepared).is_empty());
    for (name, arguments) in [
        (
            "wide_read",
            vec![Value::Integer(Integer::from(1_i128 << 65))],
        ),
        ("calls_wide", vec![]),
        ("calls_wide_field", vec![]),
    ] {
        let want = interpreted(&package, name, &arguments, ROOMY);
        let got = jitted(&prepared, &package, name, &arguments, ROOMY);
        assert_eq!(got.result, want.result);
    }
}

const GUARDED_SOURCE: &str = "\
 profile law = \"filament.value.integer-division.euclidean/v1\";\n\
 function narrow_div using v(b: Int[-5, 5], c: Int[0, 4000000000000000000]): Integer pure { if b != 0 then (10 div b) * c else 0 }\n\
 function fitting_div using v(b: Int[-5, 5], c: Int[0, 900000000000000000]): Integer pure { if b != 0 then (10 div b) * c else 0 }\n\
 function from_zero using v(b: Int[0, 5]): Integer pure { if b != 0 then 10 div b else 0 }\n\
 function nonnegative_mod using v(a: Int[0, 10], b: Int[-9223372036854775808, 0]): Integer pure { (a mod 5) + b }\n";

/// A guarded divisor that spans 0 reaches its extreme quotients at -1 and 1,
/// not at its ends, so the product is not judged to fit 64 bits from the ends.
#[trace("FR-560-AC-2", "FR-295-AC-1")]
#[test]
fn a_quotient_by_a_divisor_spanning_zero_is_bounded_at_both_signs() {
    let package = package_of(GUARDED_SOURCE);
    let prepared = prepare(&package, &["narrow_div", "fitting_div", "from_zero"]);
    assert!(crate::common::unsupported_names(&prepared).is_empty());
    let arguments = [int(1), int(4_000_000_000_000_000_000)];
    let want = interpreted(&package, "narrow_div", &arguments, ROOMY);
    let got = jitted(&prepared, &package, "narrow_div", &arguments, ROOMY);
    assert_eq!(got.result, want.result);
    for b in -5..=5 {
        let arguments = [int(b), int(900_000_000_000_000_000)];
        let want = interpreted(&package, "fitting_div", &arguments, ROOMY);
        let got = jitted(&prepared, &package, "fitting_div", &arguments, ROOMY);
        assert_eq!(got.result, want.result, "{b}");
    }
    for b in 0..=5 {
        let want = interpreted(&package, "from_zero", &[int(b)], ROOMY);
        let got = jitted(&prepared, &package, "from_zero", &[int(b)], ROOMY);
        assert_eq!(got.result, want.result, "{b}");
    }
}

/// `mod` is never negative, so adding it to the least 64-bit integer stays
/// inside 64 bits and the entry is translated.
#[trace("TC-1385")]
#[test]
fn a_modulus_has_a_nonnegative_result_interval() {
    let package = package_of(GUARDED_SOURCE);
    let prepared = prepare(&package, &["nonnegative_mod"]);
    assert!(
        crate::common::unsupported_names(&prepared).is_empty(),
        "{:?}",
        prepared.unsupported()
    );
    for a in 0..=10 {
        for b in [i64::MIN, 0] {
            let arguments = [int(a), int(b)];
            let want = interpreted(&package, "nonnegative_mod", &arguments, ROOMY);
            let got = jitted(&prepared, &package, "nonnegative_mod", &arguments, ROOMY);
            assert_eq!(got.result, want.result, "{a} {b}");
        }
    }
}

/// Each function's sum fits 64 bits only when the remainder takes its law's
/// one-sided interval (`p`: dividend and divisor positive; `n`: divisor
/// negative; `z`: dividend not positive; `m`: dividend of both signs).
const REMAINDER_FUNCTIONS: &str = "\
 function p using v(a: Int[0, 10], d: Int[2, 5], b: Int[-9223372036854775808, 0]): Integer pure { (a rem d) + b }\n\
 function n using v(a: Int[0, 10], d: Int[-5, -2], b: Int[0, 9223372036854775807]): Integer pure { (a rem d) + b }\n\
 function z using v(a: Int[-10, 0], d: Int[2, 5], b: Int[0, 9223372036854775807]): Integer pure { (a rem d) + b }\n\
 function m using v(a: Int[-10, 10], d: Int[2, 5], b: Int[-9223372036854775808, 0]): Integer pure { (a rem d) + b }\n";

/// Each law preserves the exact remainder and the outcome at wide sum boundaries.
#[trace("FR-560-AC-2", "FR-295-AC-1")]
#[test]
fn a_remainder_has_the_interval_of_the_selected_law() {
    for law in ["euclidean", "floor", "truncating"] {
        let package = package_of(&format!(
            " profile law = \"filament.value.integer-division.{law}/v1\";\n{REMAINDER_FUNCTIONS}"
        ));
        let prepared = prepare(&package, &["p", "n", "z", "m"]);
        assert!(
            crate::common::unsupported_names(&prepared).is_empty(),
            "{law}"
        );
        for (function, dividends, divisors, addends) in [
            ("p", [0, 9, 10], [2, 5], [i64::MIN, 0]),
            ("n", [0, 9, 10], [-5, -2], [4, i64::MAX]),
            ("z", [-10, -9, 0], [2, 5], [4, i64::MAX]),
            ("m", [-9, 0, 9], [2, 5], [i64::MIN, 0]),
        ] {
            for a in dividends {
                for d in divisors {
                    for b in addends {
                        let arguments = [int(a), int(d), int(b)];
                        let want = interpreted(&package, function, &arguments, ROOMY);
                        let got = jitted(&prepared, &package, function, &arguments, ROOMY);
                        assert_eq!(got.result, want.result, "{law} {function} {a} {d} {b}");
                    }
                }
            }
        }
    }
}
