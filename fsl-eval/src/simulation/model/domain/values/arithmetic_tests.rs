// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original raw Integer kernels through their real request owner, not a
//! scalar evaluation policy, reconstructed arithmetic or complete H run.

use super::copy_tests::with_native_routes;
use super::text_tests::{CopyAdmission, LIMITS};
use super::Values;
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use filament_exact::{Cancel, CancelCause, Integer, Value};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::trace;

#[derive(Clone, Copy)]
enum Operation {
    Add,
    Sub,
    Mul,
}
impl Operation {
    fn original(self, left: &Integer, right: &Integer) -> Integer {
        match self {
            Self::Add => left.add(right),
            Self::Sub => left.sub(right),
            Self::Mul => left.mul(right),
        }
    }
}

struct Invocation<'a> {
    operation: Operation,
    left: &'a Integer,
    right: &'a Integer,
    retained: u64,
    work: u64,
    cancelled: bool,
    late_cancel: bool,
    physical_failure: bool,
}

fn invoke(
    input: Invocation<'_>,
) -> (
    Result<Integer, ModelKeyExpansionError>,
    DiagnosticUsage,
    Option<BudgetStop>,
    usize,
    usize,
) {
    let Invocation {
        operation,
        left,
        right,
        retained,
        work,
        cancelled,
        late_cancel,
        physical_failure,
    } = input;
    let request = Cancel::new();
    let _polls = request.count_charges();
    let owner = DiagnosticBudget::new(
        retained,
        filament_exact::ScalarLimits {
            work_units: work,
            ..LIMITS
        },
        &request,
    );
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let mut admission = CopyAdmission {
        owner: &owner,
        stopped: None,
        arm_after_permission: None,
        cancel_at_permission: false,
        physical_requests: 0,
        physical_bytes: 0,
        fail_physical: physical_failure,
    };
    let result = owner.with_invocation_meter(|meter| {
        let mut values = Values {
            meter,
            budget: &mut admission,
            record: &|_| panic!("raw Integer adds no semantic scalar charge"),
            stopped: None,
        };
        let run = |values: &mut Values<'_>| match operation {
            Operation::Add => values.integer_add(left, right),
            Operation::Sub => values.integer_sub(left, right),
            Operation::Mul => values.integer_mul(left, right),
        };
        let value = run(&mut values);
        // The real native Vec reservation directly follows successful
        // permission. Disarm before any caller/owner/teardown operation.
        fsv_failing_allocator::disarm();
        if late_cancel && value.is_none() {
            owner.cancel(CancelCause::Requested);
            assert!(run(&mut values).is_none());
        }
        values.required(value)
    });
    assert_eq!(
        request.charges(),
        0,
        "ordinary verdict usage stays untouched"
    );
    assert_eq!(request.tripped(), None);
    (
        result,
        owner.usage(),
        admission.stopped,
        admission.physical_requests,
        admission.physical_bytes,
    )
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn source_and_bare_raw_integer_kernels_preserve_original_values_and_exact_owner_bounds() {
    with_native_routes(|route, input| {
        let Value::Integer(left) = input else {
            return;
        };
        let right = Integer::one();
        for operation in [Operation::Add, Operation::Sub, Operation::Mul] {
            // Ordinary original native arithmetic is the independent datum
            // oracle, outside this measured request, with no guessed tariff.
            let expected = operation.original(&left, &right);
            let (full, cost, stopped, requests, _) = invoke(Invocation {
                operation,
                left: &left,
                right: &right,
                retained: 100_000,
                work: 100_000,
                cancelled: false,
                late_cancel: false,
                physical_failure: false,
            });
            assert_eq!(
                full.expect("original funded arithmetic"),
                expected,
                "{route}"
            );
            assert!(stopped.is_none());
            assert!(cost.work_units > 0);
            for extra in [0, 1] {
                let (exact, actual, stopped, actual_requests, _) = invoke(Invocation {
                    operation,
                    left: &left,
                    right: &right,
                    retained: cost.retained_bytes + extra,
                    work: cost.work_units + extra,
                    cancelled: false,
                    late_cancel: false,
                    physical_failure: false,
                });
                assert_eq!(exact.expect("N/N+1 exact original grant"), expected);
                assert_eq!(actual, cost);
                assert_eq!(actual_requests, requests);
                assert!(stopped.is_none());
            }
            let (denied, prefix, stopped, _, _) = invoke(Invocation {
                operation,
                left: &left,
                right: &right,
                retained: cost.retained_bytes,
                work: cost.work_units - 1,
                cancelled: false,
                late_cancel: true,
                physical_failure: false,
            });
            assert!(matches!(
                denied,
                Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
            ));
            assert!(matches!(stopped, Some(BudgetStop::Accounting(_))));
            assert!(prefix.work_units < cost.work_units);
            assert!(prefix.retained_bytes <= cost.retained_bytes);
            if cost.retained_bytes != 0 {
                let (denied, prefix, stopped, _, _) = invoke(Invocation {
                    operation,
                    left: &left,
                    right: &right,
                    retained: cost.retained_bytes - 1,
                    work: cost.work_units,
                    cancelled: false,
                    late_cancel: true,
                    physical_failure: false,
                });
                assert!(matches!(
                    denied,
                    Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
                ));
                assert!(
                    matches!(stopped, Some(BudgetStop::Limit(ref limit)) if limit.setting() == fsl_foundation::Setting::AnalysisRetainedBytes)
                );
                assert!(prefix.retained_bytes < cost.retained_bytes);
            }
            let (cancelled, prefix, stopped, requests, _) = invoke(Invocation {
                operation,
                left: &left,
                right: &right,
                retained: cost.retained_bytes,
                work: cost.work_units,
                cancelled: true,
                late_cancel: false,
                physical_failure: false,
            });
            assert!(matches!(
                cancelled,
                Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
            ));
            assert_eq!(prefix.work_units, 0);
            assert_eq!(prefix.retained_bytes, 0);
            assert_eq!(requests, 0);
            assert_eq!(stopped, Some(BudgetStop::Cancelled(CancelCause::Requested)));
        }
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn raw_zero_initialization_is_a_native_slot_even_without_physical_capacity() {
    with_native_routes(|route, input| {
        let Value::Integer(zero) = input else {
            return;
        };
        if !zero.is_zero() {
            return;
        }
        for operation in [Operation::Add, Operation::Sub, Operation::Mul] {
            let (result, usage, stopped, requests, bytes) = invoke(Invocation {
                operation,
                left: &zero,
                right: &zero,
                retained: 8,
                work: 1,
                cancelled: false,
                late_cancel: false,
                physical_failure: false,
            });
            assert!(
                result.expect("native inline zero result").is_zero(),
                "{route}"
            );
            assert_eq!(
                usage.work_units, 1,
                "native dispatch; no legacy integer_work replay"
            );
            assert_eq!(
                usage.retained_bytes, 8,
                "native initialized u32 slot rounded once to logical64"
            );
            assert_eq!(requests, 0);
            assert_eq!(bytes, 0);
            assert!(stopped.is_none());
            let (denied, prefix, stopped, requests, _) = invoke(Invocation {
                operation,
                left: &zero,
                right: &zero,
                retained: 0,
                work: 1,
                cancelled: false,
                late_cancel: true,
                physical_failure: false,
            });
            assert!(matches!(
                denied,
                Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
            ));
            assert_eq!(prefix.work_units, 1);
            assert_eq!(prefix.retained_bytes, 0);
            assert!(matches!(stopped, Some(BudgetStop::Limit(_))));
            assert_eq!(requests, 0);
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_wide_subtraction_allocator_failure_preserves_twenty_requested_and_twenty_four_initialized(
) {
    let mut routes = 0;
    with_native_routes(|route, input| {
        let Value::Integer(wide) = input else {
            return;
        };
        if wide.magnitude_bits() != 129 {
            return;
        }
        routes += 1;
        let one = Integer::one();
        let (result, prefix, stopped, requests, physical) = invoke(Invocation {
            operation: Operation::Sub,
            left: &wide,
            right: &one,
            retained: 100_000,
            work: 100_000,
            cancelled: false,
            late_cancel: true,
            physical_failure: true,
        });
        assert!(
            matches!(
                result,
                Err(ModelKeyExpansionError::Key(ModelKeyError::Encoding(
                    EncodingRefusal::Allocation { requested: 20 }
                )))
            ),
            "{route}"
        );
        assert_eq!(requests, 1);
        assert_eq!(physical, 20, "original five-u32 native target");
        assert_eq!(
            prefix.retained_bytes, 24,
            "actual initialized native five limbs, not physical20"
        );
        assert!(prefix.work_units > 0);
        assert!(
            stopped.is_none(),
            "native allocator refusal is not a budget denial"
        );
    });
    assert_eq!(
        routes, 2,
        "real checked Source and strict Bare wide inputs both reached"
    );
}
