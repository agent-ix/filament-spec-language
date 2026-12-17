// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-294, FR-561, FR-568: prepare limits, cancellation, kernel statuses
//! passed up unchanged, and the confinement of `unsafe`.

use filament_eval::CallFailure;
use filament_exact::{Cancel, CancelCause, Integer, Value};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::execution::{
    ExecutionBackend, PrepareFailure, PrepareLimits, PreparedCall, PreparedEntries,
};
use fsl_foundation::Setting;
use fsl_jit::Jit;
use ix_trace_rs::trace;

use crate::common::{
    int, interpreted, jitted, jitted_call, package_of, prepare, select, UNLIMITED,
};

const SOURCE: &str = "\
 function narrow using v(a: Int[0, 9], b: Int[0, 9]): Int[0, 18] pure { a + b }\n\
 function id using v(a: Int[0, 9]): Integer pure { a + 0 }\n";

mod backend_conformance {
    use super::*;

    #[trace("FR-294-AC-8")]
    #[test]
    fn call_session_limit_is_enforced() {
        let package = package_of("function seven using v(): Integer pure { 7 }");
        let prepared = prepare(&package, &["seven"]);
        let cancel = Cancel::new();
        let mut meter = filament_exact::Meter::new(UNLIMITED);
        let mut run = SuppliedRun::new(SuppliedLimits::default(), cancel.clone()).unwrap();
        let result = prepared
            .call(PreparedCall {
                entry: &crate::common::name("seven"),
                arguments: &[],
                environment: &fsl_semantics::model::object_environment::ObjectEnvironment::default(
                ),
                limits: &fsl_eval::execution::CallLimits {
                    session: filament_eval::SessionLimits {
                        live_occurrences: 0,
                        held: 0,
                    },
                },
                meter: &mut meter,
                run: &mut run,
                cancel: &cancel,
            })
            .expect("session limit stops with an evaluation");
        assert!(matches!(result.outcome,
            filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Incomplete(ref stop))
                if stop.limit_kind == filament_exact::LimitKind::LiveOccurrences));
    }
}

#[trace("TC-1385")]
#[test]
fn a_declared_result_bound_gives_the_interpreters_outcome_and_charges() {
    let package = package_of(SOURCE);
    let prepared = prepare(&package, &["narrow"]);
    for (a, b) in [(0, 0), (4, 5), (9, 9)] {
        let arguments = [int(a), int(b)];
        let want = interpreted(&package, "narrow", &arguments, UNLIMITED);
        let got = jitted(&prepared, "narrow", &arguments, UNLIMITED);
        assert_eq!(got.result, want.result, "{a} {b}");
        assert_eq!(got.charges, want.charges, "{a} {b} charges");
    }
}

#[trace("TC-1382")]
#[test]
fn a_call_with_a_cancelled_handle_returns_cancelled_requested() {
    let package = package_of(SOURCE);
    let prepared = prepare(&package, &["id"]);
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let entry = crate::common::name("id");
    let arguments = [int(1)];
    let environment = Default::default();
    let limits = fsl_eval::execution::CallLimits {
        session: Default::default(),
    };
    let mut meter = filament_exact::Meter::new(UNLIMITED).with_cancel(cancel.clone());
    let mut run = SuppliedRun::new(SuppliedLimits::default(), cancel.clone()).expect("a run");
    let result = fsl_eval::execution::PreparedEntries::call(
        &prepared,
        PreparedCall {
            entry: &entry,
            arguments: &arguments,
            environment: &environment,
            limits: &limits,
            meter: &mut meter,
            run: &mut run,
            cancel: &cancel,
        },
    );
    assert!(matches!(
        result,
        Err(CallFailure::Cancelled(CancelCause::Requested))
    ));
    assert!(jitted_call(&prepared, "id", &[int(1)]).is_ok());
}

#[trace("FR-295-AC-3")]
#[test]
fn prepare_stops_at_a_compile_work_unit_or_code_byte_limit() {
    let package = package_of(SOURCE);
    for limits in [
        PrepareLimits {
            compile_work_units: 0,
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
    let result = jitted_call(&prepared, "id", &[int(1)]);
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
    let result = jitted_call(&prepared, "id", &[int(1)]);
    let Err(CallFailure::Fault(fault)) = result else {
        panic!("expected a Fault");
    };
    assert_eq!(fault.invariant(), "jit-entry-status-out-of-range");
}

/// The signature recorded at generation is read from the declared Cranelift
/// signature: one pointer parameter and a `u32` result.
#[trace("TC-1400", "FR-568-AC-2", "FR-568-AC-5")]
#[test]
fn a_generated_entry_records_the_entry_signature() {
    let package = package_of(SIGNATURE_SOURCE);
    let prepared = prepare(&package, &["id"]);
    assert_eq!(
        prepared.recorded_signature_for_test(&crate::common::name("id")),
        Some((1, true))
    );
}

#[trace("FR-561-AC-4")]
#[test]
fn cancellation_after_entry_start_is_observed_at_its_first_meter_charge() {
    use std::sync::mpsc;

    let package = package_of("function add using v(a: Integer): Integer pure { a + 1 }\n");
    let prepared = prepare(&package, &["add"]);
    let (entered_tx, entered_rx) = mpsc::sync_channel::<()>(0);
    let (release_tx, release_rx) = mpsc::sync_channel::<()>(0);
    let first_charge = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let observed = std::sync::Arc::clone(&first_charge);
    let release_rx = std::sync::Mutex::new(release_rx);
    let cancel = Cancel::observing(move || {
        if !observed.swap(true, std::sync::atomic::Ordering::AcqRel) {
            let _ = entered_tx.send(());
            let _ = release_rx
                .lock()
                .expect("the observer release lock is not poisoned")
                .recv();
        }
    });

    std::thread::scope(|scope| {
        let controller_cancel = cancel.clone();
        let controller = scope.spawn(move || {
            entered_rx
                .recv()
                .expect("the first meter charge is reached");
            controller_cancel.cancel(CancelCause::Requested);
            release_tx.send(()).expect("the observer is released");
        });
        let entry = crate::common::name("add");
        let arguments = [Value::Integer(Integer::from(1_i64))];
        let environment = Default::default();
        let limits = fsl_eval::execution::CallLimits {
            session: Default::default(),
        };
        let mut meter = filament_exact::Meter::new(UNLIMITED).with_cancel(cancel.clone());
        let mut run =
            SuppliedRun::new(SuppliedLimits::default(), cancel.clone()).expect("the run starts");
        let result = PreparedEntries::call(
            &prepared,
            PreparedCall {
                entry: &entry,
                arguments: &arguments,
                environment: &environment,
                limits: &limits,
                meter: &mut meter,
                run: &mut run,
                cancel: &cancel,
            },
        );
        controller
            .join()
            .expect("the cancellation controller completes");
        assert!(matches!(
            result,
            Err(CallFailure::Cancelled(CancelCause::Requested))
        ));
    });
}

#[trace("TC-1383", "FR-561-AC-3")]
#[test]
fn prepared_relocations_target_only_the_kernel_shim_or_prepared_blocks() {
    let package = package_of(
        "function add using v(a: Integer, b: Integer): Integer pure { a + b }\n\
         function caller using v(a: Integer, b: Integer): Integer pure { add(a, b) }\n",
    );
    let prepared = prepare(&package, &["caller"]);
    let records = prepared.relocations_for_test();
    assert!(!records.blocks.is_empty(), "compiled blocks have records");
    assert!(
        records
            .blocks
            .iter()
            .flat_map(|block| &block.relocations)
            .any(|relocation| relocation.target_function == Some((0, records.kernel_shim))),
        "at least one block calls the imported kernel shim"
    );
    assert!(
        records.unexpected_call_targets().is_empty(),
        "unexpected targets: {:?}",
        records.unexpected_call_targets()
    );

    let mut wrong_direct_target = records.clone();
    let caller = wrong_direct_target.blocks[0].function;
    wrong_direct_target.blocks[0]
        .relocations
        .push(fsl_jit::RelocationForTest {
            block: caller,
            offset: u32::MAX,
            kind: "test-direct-call".to_owned(),
            target_function: Some((0, u32::MAX)),
            local_label: false,
            target: "u0:4294967295".to_owned(),
        });
    assert!(
        wrong_direct_target
            .unexpected_call_targets()
            .iter()
            .any(|finding| finding.contains("u0:4294967295")),
        "the negative direct-target control is rejected"
    );

    let mut frame_pointer_call = records.clone();
    frame_pointer_call.blocks[0].indirect_calls_without_function_relocation += 1;
    assert!(
        frame_pointer_call
            .unexpected_call_targets()
            .iter()
            .any(|finding| finding.contains("indirect call")),
        "the negative writable-pointer control is rejected"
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
    let want = interpreted(&package, "narrow_mod", &wide_arguments, UNLIMITED);
    let got = jitted(&prepared, "narrow_mod", &wide_arguments, UNLIMITED);
    assert_eq!(got.result, want.result);
    assert_eq!(got.charges, want.charges);
    let arguments = [int(9), int(1_000_000_000_000_000_000)];
    let want = interpreted(&package, "fitting_mod", &arguments, UNLIMITED);
    let got = jitted(&prepared, "fitting_mod", &arguments, UNLIMITED);
    assert_eq!(got.result, want.result);
    assert_eq!(got.charges, want.charges);
}

/// A parameter the body does not read, of a type wider than 64 bits, is
/// admitted and ignored exactly as the interpreter does.
#[test]
fn an_unread_wide_parameter_is_not_a_fault() {
    let package = package_of(EDGE_SOURCE);
    let prepared = prepare(&package, &["unread"]);
    assert!(crate::common::unsupported_names(&prepared).is_empty());
    let big = Value::Integer(Integer::from(1_i128 << 65));
    let want = interpreted(&package, "unread", std::slice::from_ref(&big), UNLIMITED);
    let got = jitted(&prepared, "unread", std::slice::from_ref(&big), UNLIMITED);
    assert_eq!(got.result, want.result);
    assert_eq!(got.charges, want.charges);
}

/// A function the caller did not select at `prepare` is a caller condition,
/// not a backend fault.
#[test]
fn a_function_not_selected_at_prepare_is_refused_not_faulted() {
    let package = package_of(EDGE_SOURCE);
    let prepared = prepare(&package, &["other"]);
    let result = jitted_call(&prepared, "unread", &[int(1)]);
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
        let want = interpreted(&package, name, &arguments, UNLIMITED);
        let got = jitted(&prepared, name, &arguments, UNLIMITED);
        assert_eq!(got.result, want.result);
        assert_eq!(got.charges, want.charges);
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
    let want = interpreted(&package, "narrow_div", &arguments, UNLIMITED);
    let got = jitted(&prepared, "narrow_div", &arguments, UNLIMITED);
    assert_eq!(got.result, want.result);
    assert_eq!(got.charges, want.charges);
    for b in -5..=5 {
        let arguments = [int(b), int(900_000_000_000_000_000)];
        let want = interpreted(&package, "fitting_div", &arguments, UNLIMITED);
        let got = jitted(&prepared, "fitting_div", &arguments, UNLIMITED);
        assert_eq!(got.result, want.result, "{b}");
        assert_eq!(got.charges, want.charges, "{b} charges");
    }
    for b in 0..=5 {
        let want = interpreted(&package, "from_zero", &[int(b)], UNLIMITED);
        let got = jitted(&prepared, "from_zero", &[int(b)], UNLIMITED);
        assert_eq!(got.result, want.result, "{b}");
        assert_eq!(got.charges, want.charges, "{b} charges");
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
            let want = interpreted(&package, "nonnegative_mod", &arguments, UNLIMITED);
            let got = jitted(&prepared, "nonnegative_mod", &arguments, UNLIMITED);
            assert_eq!(got.result, want.result, "{a} {b}");
            assert_eq!(got.charges, want.charges, "{a} {b} charges");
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

/// Each law preserves the exact remainder and charges at wide sum boundaries.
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
                        let want = interpreted(&package, function, &arguments, UNLIMITED);
                        let got = jitted(&prepared, function, &arguments, UNLIMITED);
                        assert_eq!(got.result, want.result, "{law} {function} {a} {d} {b}");
                        assert_eq!(got.charges, want.charges, "{law} {function} {a} {d} {b}");
                    }
                }
            }
        }
    }
}
