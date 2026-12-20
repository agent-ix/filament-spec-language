// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual source/Bare row references through the original chooser and request
//! constructor. These are component bounds, not full H or Box/Clone recovery.

use super::super::admission::ProjectionStop;
use super::super::over_domain_tests::fixture;
use super::super::producer::Producers;
use super::super::source_tests::{assert_values_equal, LIMITS, SESSION};
use super::ValueConstructionStop;
use crate::simulation::model::{DiagnosticValueBuild, ExpansionLimits, ModelSystem};
use crate::simulation::ExpansionStop;
use filament_checked::key::DeclarationKey;
use filament_exact::{Cancel, CancelCause, Value, ValueType};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticStop, DiagnosticUsage};
use fsl_semantics::model::object_environment::ReferenceOrigins;
use ix_trace_rs::trace;
use std::cell::RefCell;

struct Attempt {
    result: Result<(), ExpansionStop>,
    first: Option<ValueConstructionStop>,
    native: Option<DiagnosticStop>,
    actual: Vec<Value>,
    expected: Vec<Value>,
    usage: DiagnosticUsage,
}

fn unwind() -> ExpansionStop {
    ExpansionStop {
        cause: crate::simulation::model::BROKEN,
        limit: None,
        allocation_requested: None,
        kernel: None,
    }
}

fn attempt(
    package_route: bool,
    retained: u64,
    work: u64,
    cancelled: bool,
    late_cancel: bool,
) -> Attempt {
    let mut actual = None;
    fixture("Reference<M::ConfigVersion>", |source, bare| {
        let system = if package_route { bare } else { source };
        actual = Some(attempt_model(
            system.model,
            retained,
            work,
            cancelled,
            late_cancel,
        ));
    });
    actual.expect("the authentic fixture invokes its component")
}

fn attempt_model(
    model: ModelSystem<'_>,
    retained: u64,
    work: u64,
    cancelled: bool,
    late_cancel: bool,
) -> Attempt {
    let observed = model
        .precheck_observation()
        .expect("original first-state generation succeeds")
        .expect("original admitted first state");
    let observation = model
        .observation_of(observed)
        .expect("original observation");
    let declaration = DeclarationKey {
        package: "example/config-version".to_owned(),
        node: "ix://example/config-version/ConfigVersion".to_owned(),
    };
    let target = model
        .type_identity(&declaration)
        .expect("original checked object type");
    let value_type = ValueType::Reference(target);
    // Original ordinary row factory/domain is the independent oracle, outside
    // this request. No hand-built effective/universe/object identities.
    let expected = model
        .values_of(&value_type, observed, &mut model.budget())
        .expect("original native rows")
        .expect("original finite reference domain");
    assert!(
        !expected.is_empty(),
        "the fixture actually reaches reference rows"
    );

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
    let diagnostic = model.for_diagnostics(
        &owner,
        ExpansionLimits {
            max_candidates: 100,
        },
    );
    let observed = diagnostic
        .precheck_observation()
        .expect("the original cached first state remains available")
        .expect("the fixture contains its admitted first state");
    let producers = RefCell::new(Producers::new(&owner));
    let first = RefCell::new(None);
    let construct_origins = |raw| match producers.borrow_mut().construct_origins(raw) {
        Ok(origins) => Ok(origins),
        Err(original) => {
            if first.borrow().is_none() {
                *first.borrow_mut() = Some(ValueConstructionStop::Projection(original));
            }
            Err(unwind())
        }
    };
    let construct_value = |build: &mut DiagnosticValueBuild<'_>| match producers
        .borrow_mut()
        .construct_value(build, SESSION)
    {
        Ok(value) => Ok(value),
        Err(original) => {
            if first.borrow().is_none() {
                *first.borrow_mut() = Some(original);
            }
            Err(unwind())
        }
    };
    let actual = RefCell::new(Vec::new());
    let visitor = |value,
                   _origins: ReferenceOrigins,
                   _counter: &mut crate::simulation::model::CandidateCount| {
        actual.borrow_mut().push(value);
        Ok(())
    };
    let mut candidates = diagnostic.budget();
    let mut invoke = || {
        diagnostic.visit_diagnostic_values(
            crate::simulation::model::DiagnosticValueInputs {
                observed,
                observation: &observation,
                identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
                value_type: &value_type,
                candidates: &mut candidates,
                construct_origins: &construct_origins,
                construct_value: &construct_value,
            },
            &visitor,
        )
    };
    let result = invoke();
    if result.is_err() && late_cancel {
        let before = owner.usage();
        let count = actual.borrow().len();
        owner.cancel(CancelCause::Requested);
        assert!(invoke().is_err());
        assert_eq!(
            owner.usage(),
            before,
            "later cancellation grants no work/storage"
        );
        assert_eq!(
            actual.borrow().len(),
            count,
            "no value follows a denied prefix"
        );
    }
    let native = diagnostic.take_diagnostic_stop();
    assert_eq!(
        cancel.charges(),
        0,
        "ordinary verdict counters stay unchanged"
    );
    assert_eq!(cancel.tripped(), None);
    Attempt {
        result,
        first: first.into_inner(),
        native,
        actual: actual.into_inner(),
        expected,
        usage: owner.usage(),
    }
}

fn assert_budget_denial(actual: &Attempt) {
    assert!(actual.result.is_err());
    assert!(
        matches!(
            &actual.first,
            Some(ValueConstructionStop::Projection(ProjectionStop::Owned(
                BudgetStop::Limit(_) | BudgetStop::Accounting(_)
            )))
        ) || matches!(
            &actual.native,
            Some(DiagnosticStop::Budget(
                BudgetStop::Limit(_) | BudgetStop::Accounting(_)
            ))
        ),
        "the real first owner denial must survive: {:?}, {:?}",
        actual.first,
        actual.native
    );
    assert_values_equal(
        actual.actual.as_slice(),
        &actual.expected[..actual.actual.len()],
    );
}

#[trace("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn source_and_strict_bare_reference_rows_preserve_original_triple_order_and_owner_bounds() {
    let mut native_results = Vec::new();
    for package_route in [false, true] {
        let full = attempt(package_route, 100_000_000, 10_000_000, false, false);
        assert!(full.result.is_ok(), "{:?}, {:?}", full.first, full.native);
        assert!(full.first.is_none());
        assert!(full.native.is_none());
        assert_values_equal(&full.actual, &full.expected);
        for value in &full.actual {
            let Value::Reference(reference) = value else {
                panic!("original Reference domain must yield original native references")
            };
            assert!(matches!(reference.object().as_str(), "c1" | "c2"));
        }
        let n = full.usage;
        assert!(n.retained_bytes > 0 && n.work_units > 0);
        for extra in [0, 1] {
            let exact = attempt(
                package_route,
                n.retained_bytes + extra,
                n.work_units + extra,
                false,
                false,
            );
            assert!(
                exact.result.is_ok(),
                "{:?}, {:?}",
                exact.first,
                exact.native
            );
            assert_values_equal(&exact.actual, &full.actual);
            assert_eq!(
                exact.usage, n,
                "capacity is not an extra logical-length fee"
            );
        }
        for (retained, work) in [
            (0, 10_000_000),
            (100_000_000, 0),
            (n.retained_bytes - 1, 10_000_000),
            (100_000_000, n.work_units - 1),
        ] {
            let denied = attempt(package_route, retained, work, false, true);
            assert_budget_denial(&denied);
            assert!(denied.usage.retained_bytes <= retained);
            assert!(denied.usage.work_units <= work);
        }
        native_results.push(full.actual);
    }
    assert_values_equal(&native_results[0], &native_results[1]);
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn cancelled_original_reference_row_production_has_no_value_or_owner_debit() {
    for package_route in [false, true] {
        let actual = attempt(package_route, 100_000_000, 10_000_000, true, false);
        assert!(actual.result.is_err());
        assert!(actual.actual.is_empty());
        assert_eq!(actual.usage.retained_bytes, 0);
        assert_eq!(actual.usage.work_units, 0);
        assert!(
            matches!(
                actual.first,
                Some(ValueConstructionStop::Projection(ProjectionStop::Owned(
                    BudgetStop::Cancelled(CancelCause::Requested)
                )))
            ) || matches!(
                actual.native,
                Some(DiagnosticStop::Budget(BudgetStop::Cancelled(
                    CancelCause::Requested
                )))
            )
        );
    }
}
