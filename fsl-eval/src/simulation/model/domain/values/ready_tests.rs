// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original support copier and native inputs. These component controls
//! exercise the actual request owner, not a mocked H or Clone recovery.
use super::super::Domain;
use super::copy_tests::with_native_routes;
use super::text_tests::{CopyAdmission, LIMITS};
use crate::simulation::model::probabilistic::{RandomSupport, SupportItem};
use crate::simulation::model::{DiagnosticValueBuild, ModelKeyError, ModelKeyExpansionError};
use crate::simulation::{ ExpansionStop};
use fsl_foundation::diagnostic::EncodingRefusal;
use filament_exact::{Cancel, CancelCause, Integer, Rational, Value};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
use ix_trace_rs::trace;
use std::cell::RefCell;

fn support(values: Vec<Value>) -> RandomSupport {
    let probability = Rational::new(Integer::one(), Integer::from(values.len()))
        .expect("nonempty native support");
    RandomSupport {
        position: 0,
        items: values
            .into_iter()
            .map(|value| SupportItem {
                value,
                weight: Rational::from_integer(Integer::one()),
                probability: probability.clone(),
            })
            .collect(),
    }
}
fn copy(
    input: &RandomSupport,
    retained: u64,
    work: u64,
    arm: Option<usize>,
    late: bool,
) -> (
    Result<Domain, ExpansionStop>,
    Option<ModelKeyExpansionError>,
    Option<BudgetStop>,
    DiagnosticUsage,
) {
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
    let admission = RefCell::new(CopyAdmission {
        owner: &owner,
        stopped: None,
        arm_after_permission: arm,
        cancel_at_permission: false,
        physical_requests: 0,
        physical_bytes: 0,
        fail_physical: false,
    });
    let first = RefCell::new(None);
    let construct = |build: &mut DiagnosticValueBuild<'_>| {
        let result = owner.with_invocation_meter(|meter| {
            let result = build(
                meter,
                filament_eval::SessionLimits {
                    live_occurrences: 100_000,
                    held: 0,
                },
                &mut *admission.borrow_mut(),
            );
            fsv_failing_allocator::disarm(); // Before invocation/owner teardown.
            result
        });
        match result {
            Ok(value) => Ok(value),
            Err(original) => {
                if first.borrow().is_none() {
                    *first.borrow_mut() = Some(original);
                }
                Err(crate::simulation::model::walk::stop(
                    crate::simulation::model::EXHAUSTED,
                ))
            }
        }
    };
    let result = Domain::listed_with_origins(input, &construct, &|_| {
        panic!("copying evaluates no scalar clause")
    });
    if result.is_err() && late {
        owner.cancel(CancelCause::Requested);
    }
    assert_eq!(request.charges(), 0);
    assert_eq!(request.tripped(), None);
    let stopped = admission.borrow_mut().stopped.take();
    (result, first.into_inner(), stopped, owner.usage())
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn late_native_support_child_denial_does_not_admit_unwritten_parent_slots() {
    let mut routes = 0;
    with_native_routes(|route, input| {
        let Value::Integer(wide) = &input else {
            return;
        };
        if wide.magnitude_bits() != 129 {
            return;
        }
        routes += 1;
        let prefix = support(vec![Value::Integer(Integer::one())]);
        let (copied, failed, stopped, first_cost) = copy(&prefix, 100_000, 100_000, None, false);
        assert!(matches!(copied, Ok(Domain::Listed(ref values)) if values.len() == 1));
        assert!(failed.is_none() && stopped.is_none());
        let input = support(vec![Value::Integer(Integer::one()), input]);
        // First child+parent finished; only second-child dispatch fits.
        let (copied, failed, stopped, actual) =
            copy(&input, 100_000, first_cost.work_units + 1, None, true);
        assert!(copied.is_err(), "{route}");
        assert!(matches!(
            failed,
            Some(ModelKeyExpansionError::Key(ModelKeyError::Denied))
        ));
        assert!(matches!(stopped, Some(BudgetStop::Accounting(_))));
        assert_eq!(
            actual.retained_bytes, first_cost.retained_bytes,
            "no unwritten/future parent slot"
        );
        assert_eq!(actual.work_units, first_cost.work_units + 1);
    });
    assert_eq!(routes, 2, "actual checked Source and strict Bare input");
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn real_second_support_child_allocator_failure_preserves_only_the_ready_parent_prefix() {
    let mut routes = 0;
    with_native_routes(|route, input| {
        let Value::Integer(wide) = &input else {
            return;
        };
        if wide.magnitude_bits() != 129 {
            return;
        }
        routes += 1;
        let prefix = support(vec![Value::Integer(Integer::one())]);
        let (_, _, _, first_cost) = copy(&prefix, 100_000, 100_000, None, false);
        let input = support(vec![Value::Integer(Integer::one()), input]);
        // Capacity for two Value slots is not20; first child is inline.
        // Only the second child's original final physical permit arms fsv.
        let (copied, failed, stopped, actual) = copy(&input, 100_000, 100_000, Some(20), true);
        assert!(copied.is_err(), "{route}");
        assert!(matches!(
            failed,
            Some(ModelKeyExpansionError::Key(ModelKeyError::Encoding(
                EncodingRefusal::Allocation { requested: 20 }
            )))
        ));
        assert!(
            stopped.is_none(),
            "native physical refusal is no quota denial"
        );
        assert_eq!(
            actual.retained_bytes,
            first_cost.retained_bytes + 24,
            "second child's real copy admitted; unwritten parent slot excluded"
        );
        assert!(actual.work_units > first_cost.work_units);
    });
    assert_eq!(routes, 2);
}

#[trace("FR-226-AC-13")]
#[test]
fn native_support_parent_denial_follows_ready_child_without_future_slot_fees() {
    let mut routes = 0;
    with_native_routes(|route, input| {
        let Value::Integer(wide) = &input else {
            return;
        };
        if wide.magnitude_bits() != 129 {
            return;
        }
        routes += 1;
        let input = support(vec![Value::Integer(Integer::one()), input]);
        let (full, _, _, cost) = copy(&input, 100_000, 100_000, None, false);
        assert!(matches!(full, Ok(Domain::Listed(ref values)) if values.len() == 2));
        for extra in [0, 1] {
            let (full, first, stopped, actual) = copy(
                &input,
                cost.retained_bytes + extra,
                cost.work_units + extra,
                None,
                false,
            );
            let Domain::Listed(ref values) = full.expect("native N/N+1 grants") else {
                panic!("support domain");
            };
            assert_eq!(values.len(), 2);
            for (actual, expected) in values.iter().zip(&input.items) {
                assert!(matches!(
                    (actual, &expected.value),
                    (Value::Integer(_), Value::Integer(_))
                ));
                {
                    let mut owner = fsl_foundation::budget::OutputAdmission::new(
                        fsl_foundation::budget::OutputAdmissionLimits {
                            work_units: 1_000_000,
                            output_bytes: 1_000_000,
                        },
                    );
                    assert_eq!(
                        filament_exact::compare_keys_with_funding(
                            actual,
                            &expected.value,
                            &mut |request| owner.admit_value_funding(request)
                        )
                        .expect("the finite fixture comparison admits"),
                        Some(std::cmp::Ordering::Equal)
                    );
                }
            }
            assert_eq!(actual, cost);
            assert!(first.is_none() && stopped.is_none());
        }
        let (denied, first, stopped, actual) =
            copy(&input, cost.retained_bytes - 1, cost.work_units, None, true);
        assert!(denied.is_err(), "{route}");
        assert!(matches!(
            first,
            Some(ModelKeyExpansionError::Key(ModelKeyError::Denied))
        ));
        assert!(
            matches!(stopped, Some(BudgetStop::Limit(ref limit)) if limit.setting() == fsl_foundation::Setting::AnalysisRetainedBytes)
        );
        assert_eq!(
            actual.work_units, cost.work_units,
            "both actual children ready before parent denial"
        );
        assert_eq!(
            actual.retained_bytes,
            cost.retained_bytes - std::mem::size_of::<Value>() as u64
        );
    });
    assert_eq!(routes, 2);
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_text_character_appends_charge_utf8_length_even_with_spare_capacity() {
    use super::text_tests::native_text;
    use super::Values;
    for reserved in [false, true] {
        let input = native_text(filament_exact::TextProfile::BinaryUtf8, reserved);
        let expected = input.payload().as_str();
        for capacity in [0, 32] {
            for retained in [0, expected.len() - 1, expected.len(), expected.len() + 1] {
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
                let mut output = String::with_capacity(capacity);
                owner.with_invocation_meter(|meter| {
                    let mut values = Values {
                        meter,
                        budget: &mut admission,
                        record: &|_| panic!("text append evaluates no scalar clause"),
                        stopped: None,
                    };
                    for character in expected.chars() {
                        if values.push_char(&mut output, character).is_none() {
                            break;
                        }
                    }
                    if retained < expected.len() {
                        assert!(matches!(
                            values.stopped,
                            Some(ModelKeyExpansionError::Key(ModelKeyError::Denied))
                        ));
                        owner.cancel(CancelCause::Requested);
                        assert!(values.push_char(&mut output, 'x').is_none());
                    }
                });
                if retained >= expected.len() {
                    assert_eq!(output, expected);
                    assert_eq!(owner.usage().work_units, expected.chars().count() as u64);
                    assert!(admission.stopped.is_none());
                } else {
                    assert!(expected.starts_with(&output));
                    assert!(matches!(admission.stopped, Some(BudgetStop::Limit(_))));
                }
                assert_eq!(owner.usage().retained_bytes, output.len() as u64);
                if capacity != 0 || retained == 0 {
                    assert_eq!(admission.physical_requests, 0);
                }
                assert_eq!(cancel.charges(), 0);
            }
        }
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn real_text_append_allocation_preserves_only_the_actual_character_prefix() {
    use super::text_tests::native_text;
    use super::Values;
    let input = native_text(filament_exact::TextProfile::BinaryUtf8, false);
    let first = input
        .payload()
        .as_str()
        .chars()
        .next()
        .expect("native input");
    let cancel = Cancel::new();
    let owner = DiagnosticBudget::new(100_000, LIMITS, &cancel);
    let mut admission = CopyAdmission {
        owner: &owner,
        stopped: None,
        arm_after_permission: Some(first.len_utf8()),
        cancel_at_permission: false,
        physical_requests: 0,
        physical_bytes: 0,
        fail_physical: false,
    };
    let mut output = String::new();
    owner.with_invocation_meter(|meter| {
        let mut values = Values {
            meter,
            budget: &mut admission,
            record: &|_| panic!("text append evaluates no scalar clause"),
            stopped: None,
        };
        let result = values.push_char(&mut output, first);
        fsv_failing_allocator::disarm();
        assert!(result.is_none());
        assert!(matches!(values.stopped, Some(ModelKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }))) if requested == first.len_utf8()));
        owner.cancel(CancelCause::Requested);
        assert!(values.push_char(&mut output, 'x').is_none());
        assert!(matches!(values.stopped, Some(ModelKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }))) if requested == first.len_utf8()));
    });
    assert!(output.is_empty());
    assert_eq!(owner.usage().retained_bytes, first.len_utf8() as u64);
    assert_eq!(owner.usage().work_units, 1);
    assert_eq!(admission.physical_requests, 1);
    assert!(admission.stopped.is_none());
    assert_eq!(cancel.charges(), 0);
}
