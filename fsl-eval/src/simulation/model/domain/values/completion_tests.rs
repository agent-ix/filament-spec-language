// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real kernel/request controls; no substituted H/Walk or Clone recovery.
use super::copy_tests::{
    assert_original_scalar_copy, assert_original_scalar_copy_bounds, with_native_routes,
    with_native_text_routes,
};
use super::text_tests::{CopyAdmission, LIMITS};
use super::Values;
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use filament_exact::{Cancel, CancelCause, Integer, NonZeroInteger, Value};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticStop, DiagnosticUsage};
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::trace;
use std::cell::RefCell;

#[derive(Clone, Copy, Debug)]
enum Operation {
    Pow,
    Abs,
    Floor,
    Compare,
    Render,
    Count,
    Parse(u128),
}
#[derive(Debug, Eq, PartialEq)]
enum Native {
    One(Integer),
    Pair(Integer, Integer),
    Order(std::cmp::Ordering),
    Text(String),
    Count(u128),
}
impl Operation {
    fn original(self, value: &Integer, three: &Integer) -> Native {
        match self {
            Self::Pow => Native::One(value.pow(three)),
            Self::Abs => Native::One(value.abs()),
            Self::Floor => {
                let (q, r) = value.div_mod_floor(NonZeroInteger::try_from(three).expect("nonzero"));
                Native::Pair(q, r)
            }
            Self::Compare => Native::Order(value.cmp(three)),
            Self::Render => Native::Text(value.to_string()),
            Self::Count => Native::Count(value.to_string().parse().unwrap_or(u128::MAX)),
            Self::Parse(index) => Native::One(
                index
                    .to_string()
                    .parse::<Integer>()
                    .expect("a u128 decimal is an exact integer"),
            ),
        }
    }
    fn run(self, value: &Integer, three: &Integer, values: &mut Values<'_>) -> Option<Native> {
        match self {
            Self::Pow => values.integer_pow(value, three).map(Native::One),
            Self::Abs => values.integer_abs(value).map(Native::One),
            Self::Floor => values
                .integer_div_mod_floor(value, NonZeroInteger::try_from(three).expect("nonzero"))
                .map(|(q, r)| Native::Pair(q, r)),
            Self::Compare => values.integer_order(value, three).map(Native::Order),
            Self::Render => values.integer_text(value).map(Native::Text),
            Self::Count => values.count_u128(value).map(Native::Count),
            Self::Parse(index) => values.index_integer(index).map(Native::One),
        }
    }
}
fn measured<T>(
    retained: u64,
    work: u64,
    cancelled: bool,
    fail: bool,
    late: bool,
    mut run: impl FnMut(&mut Values<'_>) -> Option<T>,
) -> (
    Result<T, ModelKeyExpansionError>,
    DiagnosticUsage,
    Option<BudgetStop>,
    usize,
    usize,
    Option<DiagnosticStop>,
) {
    let cancel = Cancel::new();
    let _polls = cancel.count_charges();
    let owner = DiagnosticBudget::new(
        retained,
        filament_exact::ScalarLimits {
            work_units: work,
            ..LIMITS
        },
        &cancel,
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
        fail_physical: fail,
    };
    let native = RefCell::new(None);
    let result = owner.with_invocation_meter(|meter| {
        let mut values = Values {
            meter,
            budget: &mut admission,
            record: &|original| {
                if native.borrow().is_none() {
                    *native.borrow_mut() = Some(original);
                }
            },
            stopped: None,
        };
        let result = run(&mut values);
        fsv_failing_allocator::disarm();
        if result.is_none() && late {
            owner.cancel(CancelCause::Requested);
            assert!(run(&mut values).is_none());
        }
        values.required(result)
    });
    assert_eq!(cancel.charges(), 0, "verdict accounting unchanged");
    assert_eq!(cancel.tripped(), None);
    (
        result,
        owner.usage(),
        admission.stopped,
        admission.physical_requests,
        admission.physical_bytes,
        native.into_inner(),
    )
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn source_and_bare_remaining_integer_kernels_keep_original_data_and_native_event_bounds() {
    let mut routes = 0;
    with_native_routes(|route, input| {
        let Value::Integer(input) = input else {
            return;
        };
        routes += 1;
        let three = Integer::from(3_i64);
        let index = input.to_string().parse().unwrap_or(u128::MAX); // Fixture setup only.
        for operation in [
            Operation::Pow,
            Operation::Abs,
            Operation::Floor,
            Operation::Compare,
            Operation::Render,
            Operation::Count,
            Operation::Parse(index),
        ] {
            let value = if matches!(operation, Operation::Abs | Operation::Floor) {
                input.neg()
            } else {
                input.clone()
            };
            let expected = operation.original(&value, &three); // Original oracle outside measurement.
            let (actual, cost, first, _, _, native) =
                measured(1_000_000, 1_000_000, false, false, false, |values| {
                    operation.run(&value, &three, values)
                });
            assert_eq!(
                actual.expect("original native kernel"),
                expected,
                "{route}/{operation:?}"
            );
            assert!(first.is_none());
            assert!(native.is_none());
            for extra in [0, 1] {
                let (actual, usage, first, _, _, native) = measured(
                    cost.retained_bytes + extra,
                    cost.work_units + extra,
                    false,
                    false,
                    false,
                    |values| operation.run(&value, &three, values),
                );
                assert_eq!(actual.expect("native N/N+1"), expected);
                assert_eq!(usage, cost);
                assert!(first.is_none());
                assert!(native.is_none());
            }
            for (retained, work) in [
                (cost.retained_bytes.checked_sub(1), Some(cost.work_units)),
                (Some(cost.retained_bytes), cost.work_units.checked_sub(1)),
            ] {
                let (Some(retained), Some(work)) = (retained, work) else {
                    continue;
                };
                let (actual, prefix, first, _, _, native) =
                    measured(retained, work, false, false, true, |values| {
                        operation.run(&value, &three, values)
                    });
                assert!(actual.is_err());
                assert!(
                    matches!(
                        first,
                        Some(BudgetStop::Limit(_) | BudgetStop::Accounting(_))
                    ) || matches!(native, Some(DiagnosticStop::KernelAccounting { record, .. }) if record.limit_kind == filament_exact::LimitKind::WorkUnits)
                );
                assert!(prefix.retained_bytes <= cost.retained_bytes);
                assert!(prefix.work_units <= cost.work_units);
            }
            let (actual, prefix, first, _, _, native) =
                measured(0, 0, true, false, false, |values| {
                    operation.run(&value, &three, values)
                });
            assert!(actual.is_err());
            assert!(
                matches!(first, Some(BudgetStop::Cancelled(_)))
                    || matches!(
                        native,
                        Some(DiagnosticStop::Budget(BudgetStop::Cancelled(_)))
                    )
            );
            assert_eq!(prefix.retained_bytes, 0);
            assert_eq!(prefix.work_units, 0);
        }
    });
    assert_eq!(
        routes, 6,
        "three checked native inputs on Source and strict Bare"
    );
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_remaining_integer_buffers_keep_native_allocation_before_late_cancel() {
    let mut routes = 0;
    with_native_routes(|route, input| {
        let Value::Integer(input) = input else {
            return;
        };
        if input.magnitude_bits() != 129 {
            return;
        }
        routes += 1;
        let three = Integer::from(3_i64);
        for operation in [
            Operation::Pow,
            Operation::Abs,
            Operation::Floor,
            Operation::Render,
            Operation::Parse(u128::MAX),
        ] {
            let value = if matches!(operation, Operation::Abs | Operation::Floor) {
                input.neg()
            } else {
                input.clone()
            };
            let (failed, prefix, first, requests, physical, native) =
                measured(1_000_000, 1_000_000, false, true, true, |values| {
                    operation.run(&value, &three, values)
                });
            let Err(ModelKeyExpansionError::Key(ModelKeyError::Encoding(
                EncodingRefusal::Allocation { requested },
            ))) = failed
            else {
                panic!("native allocation {route}/{operation:?}");
            };
            assert!(requested > 0);
            assert_eq!(requests, 1);
            assert_eq!(physical, requested, "first target and additional coincide");
            assert!(prefix.retained_bytes > 0);
            match operation {
                Operation::Pow | Operation::Abs => {
                    assert_eq!(requested, 20, "original first five-u32 magnitude copy");
                    assert_eq!(
                        prefix.retained_bytes, 24,
                        "five initialized numeric limbs, no capacity-as-LEN"
                    );
                }
                Operation::Render => {
                    assert_eq!(requested, 4, "original first radix chunk block");
                    assert_eq!(
                        prefix.retained_bytes, 8,
                        "one actual initialized radix chunk; no future output bytes"
                    );
                }
                Operation::Parse(_) => {
                    assert_eq!(requested, 39, "original u128::MAX spelling buffer");
                    assert_eq!(
                        prefix.retained_bytes, 39,
                        "actual spelling only; native parse has not run"
                    );
                }
                Operation::Floor => {}
                Operation::Compare | Operation::Count => {
                    panic!("not an allocation fixture operation")
                }
            }
            assert!(first.is_none(), "actual allocation is no quota denial");
            assert!(native.is_none());
        }
    });
    assert_eq!(routes, 2);
}

type DomainAttempt = (
    Result<(u128, Value), crate::simulation::ExpansionStop>,
    Option<ModelKeyExpansionError>,
    Option<BudgetStop>,
    DiagnosticUsage,
    Option<DiagnosticStop>,
);

fn domain_attempt(
    domain: &super::super::Domain,
    retained: u64,
    work: u64,
    cancelled: bool,
) -> DomainAttempt {
    use crate::simulation::model::DiagnosticValueBuild;
    let cancel = Cancel::new();
    let _polls = cancel.count_charges();
    let owner = DiagnosticBudget::new(
        retained,
        filament_exact::ScalarLimits {
            work_units: work,
            ..LIMITS
        },
        &cancel,
    );
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let admission = RefCell::new(CopyAdmission {
        owner: &owner,
        stopped: None,
        arm_after_permission: None,
        cancel_at_permission: false,
        physical_requests: 0,
        physical_bytes: 0,
        fail_physical: false,
    });
    let first = RefCell::new(None);
    let native = RefCell::new(None);
    let record = |original| {
        if native.borrow().is_none() {
            *native.borrow_mut() = Some(original);
        }
    };
    let construct = |build: &mut DiagnosticValueBuild<'_>| {
        let result = owner.with_invocation_meter(|meter| {
            build(
                meter,
                filament_eval::SessionLimits {
                    live_occurrences: 100_000,
                    held: 0,
                },
                &mut *admission.borrow_mut(),
            )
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
    let fund = |_, _| panic!("actual scalar Text domain has no reference-origin columns");
    let result = (|| {
        let len = domain.len_with_origins(&fund, &construct, &record)?;
        let (value, origins) = domain
            .nth_with_origins(1, &fund, &construct, &record, &|_| {
                panic!("no Text reference projection")
            })?
            .expect("original declared Text domain has native rank1");
        assert!(origins.is_empty());
        Ok((len, value))
    })();
    let stopped = admission.borrow_mut().stopped.take();
    assert_eq!(cancel.charges(), 0);
    assert_eq!(cancel.tripped(), None);
    (
        result,
        first.into_inner(),
        stopped,
        owner.usage(),
        native.into_inner(),
    )
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn real_source_bare_text_domain_length_and_choice_use_original_paid_pow_divide_and_decimal_path() {
    let mut routes = 0;
    with_native_text_routes(|route, input| {
        assert_original_scalar_copy(route, &input);
        assert_original_scalar_copy_bounds(&input);
        let Value::Text(input) = input else {
            return;
        };
        routes += 1;
        assert_eq!(
            input.text_type().profile(),
            filament_exact::TextProfile::UnicodeScalars
        );
        let domain = super::super::Domain::of(
            &filament_exact::ValueType::Text(*input.text_type()),
            &[],
            &filament_semantic_value::declaration::TypeEnvironment::default(),
            &std::collections::BTreeMap::new(),
        )
        .expect("original declared native bounded domain");
        let expected = (
            domain.len(),
            domain.nth(1).expect("original ordinary native rank1"),
        );
        let (actual, first, stopped, cost, native) =
            domain_attempt(&domain, 10_000_000, 10_000_000, false);
        let actual = actual.expect("actual original paid len/nth");
        assert_eq!(actual.0, expected.0, "{route}");
        assert!(
            matches!((&actual.1, &expected.1), (Value::Text(a), Value::Text(b)) if a.text_type() == b.text_type())
        );
        {
            let mut owner = fsl_foundation::budget::OutputAdmission::new(
                fsl_foundation::budget::OutputAdmissionLimits {
                    work_units: 1_000_000,
                    output_bytes: 1_000_000,
                },
            );
            assert_eq!(
                filament_exact::compare_keys_with_funding(&actual.1, &expected.1, &mut |request| {
                    owner.admit_value_funding(request)
                })
                .expect("the finite fixture comparison admits"),
                Some(std::cmp::Ordering::Equal)
            );
        }
        assert!(first.is_none() && stopped.is_none() && native.is_none());
        for extra in [0, 1] {
            let (actual, first, stopped, usage, native) = domain_attempt(
                &domain,
                cost.retained_bytes + extra,
                cost.work_units + extra,
                false,
            );
            let actual = actual.expect("same native N/N+1");
            assert_eq!(actual.0, expected.0);
            assert!(
                matches!((&actual.1, &expected.1), (Value::Text(a), Value::Text(b)) if a.text_type() == b.text_type())
            );
            {
                let mut owner = fsl_foundation::budget::OutputAdmission::new(
                    fsl_foundation::budget::OutputAdmissionLimits {
                        work_units: 1_000_000,
                        output_bytes: 1_000_000,
                    },
                );
                assert_eq!(
                    filament_exact::compare_keys_with_funding(
                        &actual.1,
                        &expected.1,
                        &mut |request| owner.admit_value_funding(request)
                    )
                    .expect("the finite fixture comparison admits"),
                    Some(std::cmp::Ordering::Equal)
                );
            }
            assert_eq!(usage, cost);
            assert!(first.is_none() && stopped.is_none() && native.is_none());
        }
        for (retained, work) in [
            (0, cost.work_units),
            (cost.retained_bytes - 1, cost.work_units),
            (cost.retained_bytes, cost.work_units - 1),
        ] {
            let (actual, first, stopped, prefix, native) =
                domain_attempt(&domain, retained, work, false);
            assert!(
                actual.is_err(),
                "real owner stop must not become saturated len or empty choice"
            );
            assert!(first.is_some());
            assert!(
                matches!(
                    stopped,
                    Some(BudgetStop::Limit(_) | BudgetStop::Accounting(_))
                ) || matches!(native,Some(DiagnosticStop::KernelAccounting{record,..})if record.limit_kind==filament_exact::LimitKind::WorkUnits)
            );
            assert!(prefix.retained_bytes <= cost.retained_bytes);
            assert!(prefix.work_units <= cost.work_units);
        }
        let (actual, first, stopped, prefix, native) = domain_attempt(&domain, 0, 0, true);
        assert!(actual.is_err() && first.is_some());
        assert!(
            matches!(stopped, Some(BudgetStop::Cancelled(_)))
                || matches!(
                    native,
                    Some(DiagnosticStop::Budget(BudgetStop::Cancelled(_)))
                )
        );
        assert_eq!(prefix.retained_bytes, 0);
        assert_eq!(prefix.work_units, 0);
    });
    assert_eq!(
        routes, 2,
        "actual checked source and strict Bare declared Text"
    );
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_integer_render_scalar_bound_precedes_native_scratch_and_late_cancel() {
    let mut routes = 0;
    with_native_routes(|route, input| {
        let Value::Integer(input) = input else {
            return;
        };
        if input.magnitude_bits() != 129 {
            return;
        }
        routes += 1;
        let cancel = Cancel::new();
        let _polls = cancel.count_charges();
        let owner = DiagnosticBudget::new(
            1_000_000,
            filament_exact::ScalarLimits {
                integer_bits: 128,
                ..LIMITS
            },
            &cancel,
        );
        let mut admission = CopyAdmission {
            owner: &owner,
            stopped: None,
            arm_after_permission: None,
            cancel_at_permission: false,
            physical_requests: 0,
            physical_bytes: 0,
            fail_physical: false,
        };
        let native = RefCell::new(None);
        owner.with_invocation_meter(|meter| {
            let mut values = Values {
                meter,
                budget: &mut admission,
                record: &|original| {
                    assert!(
                        native.borrow().is_none(),
                        "closed first stop must not reenter scalar work"
                    );
                    *native.borrow_mut() = Some(original);
                },
                stopped: None,
            };
            assert!(values.integer_text(&input).is_none(), "{route}");
            owner.cancel(CancelCause::Requested);
            assert!(values.integer_text(&input).is_none());
        });
        assert!(
            matches!(native.into_inner(),Some(DiagnosticStop::KernelAccounting{configured_limit:128,record})if record.limit_kind==filament_exact::LimitKind::IntegerBits)
        );
        assert!(admission.stopped.is_none());
        assert_eq!(admission.physical_requests, 0);
        assert_eq!(owner.usage().retained_bytes, 0);
        assert_eq!(cancel.charges(), 0);
    });
    assert_eq!(routes, 2);
}
