// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original buffer admission with native values; physical input capacity is
//! fixture setup, not newly initialized retained output.

use filament_exact::{Cancel, CancelCause, Value};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use ix_trace_rs::trace;

use super::copy_tests::with_native_routes;
use super::text_tests::{CopyAdmission, LIMITS};
use super::Values;
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_foundation::diagnostic::EncodingRefusal;

#[trace("FR-226-AC-13")]
#[test]
fn source_and_bare_buffer_appends_admit_only_initialized_native_slots() {
    with_native_routes(|route, input| {
        let slot = std::mem::size_of::<Value>();
        for capacity in [0, 4] {
            for slack in [0, 1] {
                let cancel = Cancel::new();
                let _polls = cancel.count_charges();
                let owner = DiagnosticBudget::new((2 * slot + slack) as u64, LIMITS, &cancel);
                let mut admission = CopyAdmission {
                    owner: &owner,
                    stopped: None,
                    arm_after_permission: None,
                    cancel_at_permission: false,
                    physical_requests: 0,
                    physical_bytes: 0,
                    fail_physical: false,
                };
                let mut output = Vec::with_capacity(capacity);
                // These are original native input copies prepared before the
                // measured buffer-only operation; this is no copy-stage claim.
                let inputs = [input.clone(), input.clone()];
                owner.with_invocation_meter(|meter| {
                    let mut values = Values {
                        meter,
                        budget: &mut admission,
                        record: &|_| panic!("buffer admission invokes no scalar evaluator"),
                        stopped: None,
                    };
                    for input in inputs {
                        values
                            .room(&mut output, 1)
                            .expect("exact initialized slot grant");
                        output.push(input);
                    }
                    assert!(values.stopped.is_none());
                    values
                        .room(&mut output, 0)
                        .expect("zero append changes nothing");
                });
                assert_eq!(output.len(), 2, "{route}");
                assert_eq!(owner.usage().retained_bytes, (2 * slot) as u64, "{route}");
                assert_eq!(owner.usage().work_units, 0);
                assert_eq!(
                    admission.physical_requests,
                    if capacity == 0 { 2 } else { 0 }
                );
                assert_eq!(
                    admission.physical_bytes,
                    if capacity == 0 { 3 * slot } else { 0 }
                );
                assert!(admission.stopped.is_none());
                assert_eq!(cancel.charges(), 0, "verdict accounting is untouched");
            }
        }
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn native_buffer_denial_keeps_the_initialized_prefix_before_late_cancel() {
    with_native_routes(|route, input| {
        let slot = std::mem::size_of::<Value>();
        for retained in [0, slot, 2 * slot - 1] {
            let cancel = Cancel::new();
            let owner = DiagnosticBudget::new(retained as u64, LIMITS, &cancel);
            let mut admission = CopyAdmission {
                owner: &owner,
                stopped: None,
                arm_after_permission: None,
                cancel_at_permission: false,
                physical_requests: 0,
                physical_bytes: 0,
                fail_physical: false,
            };
            let mut output = Vec::with_capacity(4);
            let original_buffer = output.as_ptr();
            let inputs = [input.clone(), input.clone()].into_iter();
            owner.with_invocation_meter(|meter| {
                let mut values = Values {
                    meter,
                    budget: &mut admission,
                    record: &|_| panic!("buffer admission invokes no scalar evaluator"),
                    stopped: None,
                };
                for input in inputs {
                    if values.room(&mut output, 1).is_none() {
                        break;
                    }
                    output.push(input);
                }
                assert!(matches!(
                    values.stopped,
                    Some(ModelKeyExpansionError::Key(ModelKeyError::Denied))
                ));
                owner.cancel(CancelCause::Requested);
                assert!(values.room(&mut output, 1).is_none());
                assert!(matches!(
                    values.stopped,
                    Some(ModelKeyExpansionError::Key(ModelKeyError::Denied))
                ));
            });
            assert_eq!(output.len(), usize::from(retained >= slot), "{route}");
            assert_eq!(
                output.as_ptr(),
                original_buffer,
                "spare capacity is not physical growth"
            );
            assert_eq!(owner.usage().retained_bytes, (output.len() * slot) as u64);
            assert!(
                matches!(admission.stopped, Some(BudgetStop::Limit(ref limit)) if limit.setting() == fsl_foundation::Setting::AnalysisRetainedBytes)
            );
            assert_eq!(admission.physical_requests, 0);
        }
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn native_buffer_physical_failure_keeps_actual_request_and_prior_logical_admission() {
    let cancel = Cancel::new();
    let slot = std::mem::size_of::<Value>();
    let owner = DiagnosticBudget::new(slot as u64, LIMITS, &cancel);
    let mut admission = CopyAdmission {
        owner: &owner,
        stopped: None,
        arm_after_permission: None,
        cancel_at_permission: false,
        physical_requests: 0,
        physical_bytes: 0,
        fail_physical: true,
    };
    let mut output = Vec::<Value>::new();
    owner.with_invocation_meter(|meter| {
        let mut values = Values {
            meter, budget: &mut admission,
            record: &|_| panic!("buffer admission invokes no scalar evaluator"),
            stopped: None,
        };
        let result = values.room(&mut output, 1);
        // Original physical try_reserve_exact is the first operation after
        // the successful real permission; disarm before owner/teardown work.
        fsv_failing_allocator::disarm();
        assert!(result.is_none());
        assert!(matches!(values.stopped, Some(ModelKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }))) if requested == slot));
        owner.cancel(CancelCause::Requested);
        assert!(values.room(&mut output, 1).is_none());
        assert!(matches!(values.stopped, Some(ModelKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }))) if requested == slot));
    });
    assert!(output.is_empty());
    assert_eq!(output.capacity(), 0);
    assert_eq!(owner.usage().retained_bytes, slot as u64);
    assert_eq!(admission.physical_requests, 1);
    assert_eq!(admission.physical_bytes, slot);
    assert!(
        admission.stopped.is_none(),
        "allocator failure is no quota denial"
    );
}

#[trace("FR-226-AC-13")]
#[test]
fn reference_domain_capacity_is_not_filtered_initialized_length() {
    use super::super::ReferenceDomains;
    use std::cell::RefCell;

    with_native_routes(|route, input| {
        let slot = std::mem::size_of::<Value>();
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new((2 * slot) as u64, LIMITS, &cancel);
        let mut admission = CopyAdmission {
            owner: &owner,
            stopped: None,
            arm_after_permission: None,
            cancel_at_permission: false,
            physical_requests: 0,
            physical_bytes: 0,
            fail_physical: false,
        };
        let inputs = [input.clone(), input.clone()];
        owner.with_invocation_meter(|meter| {
            let references = ReferenceDomains {
                objects: &[],
                clocks: &[],
                populations: None,
                clock_populations: None,
                tester_quantities: false,
                fund: None,
                stopped: RefCell::new(None),
                values: RefCell::new(Some(Values {
                    meter,
                    budget: &mut admission,
                    record: &|_| panic!("slot admission invokes no scalar evaluator"),
                    stopped: None,
                })),
            };
            let mut output = references
                .capacity::<Value>(8)
                .expect("original input upper bound");
            assert!(output.capacity() >= 8);
            assert!(output.is_empty());
            assert_eq!(
                owner.usage().retained_bytes,
                0,
                "uninitialized capacity is not LEN"
            );
            for input in inputs {
                references
                    .room(&mut output, 1)
                    .expect("one actual selected slot");
                output.push(input);
            }
            assert_eq!(output.len(), 2, "{route}");
            assert_eq!(owner.usage().retained_bytes, (2 * slot) as u64);
            assert_eq!(
                owner.usage().work_units,
                3,
                "capacity acquisition then two actual appends"
            );
            assert!(references
                .finish(Some(output))
                .expect("actual buffer admission")
                .is_some());
        });
        assert_eq!(
            admission.physical_requests, 1,
            "spare capacity needs no further permission"
        );
        assert_eq!(admission.physical_bytes, 8 * slot);
        assert!(admission.stopped.is_none());
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn origin_funded_domain_without_physical_capability_refuses_before_allocation() {
    use super::super::{ReferenceDomains, ReferenceOriginProjectionError};
    use std::cell::{Cell, RefCell};

    let calls = Cell::new(0);
    let fund = |_: usize, _: u64| -> Result<(), ReferenceOriginProjectionError> {
        calls.set(calls.get() + 1);
        Ok(())
    };
    // This is deliberately an invalid private construction configuration,
    // not a mock owner denying a grant and not a supported ordinary route.
    let references = ReferenceDomains {
        objects: &[],
        clocks: &[],
        populations: None,
        clock_populations: None,
        tester_quantities: false,
        fund: Some(&fund),
        stopped: RefCell::new(None),
        values: RefCell::new(None),
    };
    let mut output = Vec::<Value>::new();
    assert!(references.room(&mut output, 1).is_none());
    assert_eq!(output.capacity(), 0);
    assert_eq!(output.len(), 0);
    let original = references
        .finish(Some(output))
        .expect_err("no physical authority");
    assert!(
        matches!(original, ModelKeyExpansionError::Expansion(stop) if stop.cause == super::super::super::BROKEN)
    );
    assert_eq!(calls.get(), 1, "only original initialization admission ran");
}

#[trace("FR-226-AC-13")]
#[test]
fn native_buffer_cancellation_preserves_its_actual_initialization_prefix() {
    let slot = std::mem::size_of::<Value>();
    for at_permission in [false, true] {
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(slot as u64, LIMITS, &cancel);
        if !at_permission {
            owner.cancel(CancelCause::Requested);
        }
        let mut admission = CopyAdmission {
            owner: &owner,
            stopped: None,
            arm_after_permission: None,
            cancel_at_permission: at_permission,
            physical_requests: 0,
            physical_bytes: 0,
            fail_physical: false,
        };
        let mut output = Vec::<Value>::new();
        owner.with_invocation_meter(|meter| {
            let mut values = Values {
                meter,
                budget: &mut admission,
                record: &|_| panic!("slot admission invokes no scalar evaluator"),
                stopped: None,
            };
            assert!(values.room(&mut output, 1).is_none());
            assert!(matches!(
                values.stopped,
                Some(ModelKeyExpansionError::Key(ModelKeyError::Denied))
            ));
        });
        assert!(output.is_empty());
        assert_eq!(output.capacity(), 0);
        assert_eq!(
            owner.usage().retained_bytes,
            if at_permission { slot as u64 } else { 0 }
        );
        assert_eq!(admission.physical_requests, usize::from(at_permission));
        assert_eq!(
            admission.stopped,
            Some(BudgetStop::Cancelled(CancelCause::Requested))
        );
    }
}
