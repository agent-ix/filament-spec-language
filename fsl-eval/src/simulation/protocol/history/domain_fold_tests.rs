// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine stored Source/Bare domains through the request constructor. The
//! original domain/oracle and native fixture setup are outside measurement.
//! These controls do not qualify private walk Task events or whole H.

use super::producer::Producers;
use super::source_tests::{assert_values_equal, LIMITS, SESSION};
use super::values::ValueConstructionStop;
use crate::simulation::model::{DiagnosticValueBuild, ExpansionLimits};
use crate::simulation::protocol::{ProtocolSystem, Sc};
use crate::simulation::ExpansionStop;
use filament_exact::{Cancel, CancelCause, Value};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticStop, DiagnosticUsage};
use fsl_semantics::model::object_environment::ReferenceOrigins;
use ix_trace_rs::trace;
use std::cell::RefCell;
use std::collections::BTreeMap;

struct Attempt {
    result: Result<(), ExpansionStop>,
    first: Option<ValueConstructionStop>,
    native: Option<DiagnosticStop>,
    values: Vec<Value>,
    expected: Vec<Value>,
    usage: DiagnosticUsage,
}
fn unwind() -> ExpansionStop {
    crate::simulation::ExpansionStop {
        cause: crate::simulation::model::EXHAUSTED,
        limit: None,
        allocation_requested: None,
        kernel: None,
    }
}
fn attempt(
    system: ProtocolSystem<'_, Sc>,
    retained: u64,
    work: u64,
    cancel_after: Option<usize>,
) -> Attempt {
    let expected: Vec<_> = system.over_values.iter().collect();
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
    if cancel_after == Some(0) {
        owner.cancel(CancelCause::Requested);
    }
    let model = system.model.for_diagnostics(
        &owner,
        ExpansionLimits {
            max_candidates: 1000,
        },
    );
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
    let values = RefCell::new(Vec::new());
    let visitor = |value, origins: ReferenceOrigins| {
        assert!(
            origins.is_empty(),
            "the original stored scalar domain carries no invented population"
        );
        values.borrow_mut().push(value);
        if cancel_after == Some(values.borrow().len()) {
            owner.cancel(CancelCause::Requested);
        }
        Ok(())
    };
    let mut candidates = model.budget();
    let result = model.visit_diagnostic_over_values(
        &system.over_values,
        &mut candidates,
        &construct_origins,
        &construct_value,
        &visitor,
    );
    let native = model.take_diagnostic_stop();
    assert_eq!(request.charges(), 0);
    assert_eq!(
        request.tripped(),
        None,
        "ordinary verdict token stays unchanged"
    );
    Attempt {
        result,
        first: first.into_inner(),
        native,
        values: values.into_inner(),
        expected,
        usage: owner.usage(),
    }
}
fn original_owner_stop(actual: &Attempt) -> bool {
    matches!(
        &actual.first,
        Some(ValueConstructionStop::Projection(
            super::admission::ProjectionStop::Owned(
                BudgetStop::Limit(_) | BudgetStop::Accounting(_) | BudgetStop::Cancelled(_)
            )
        ))
    ) || matches!(
        &actual.native,
        Some(DiagnosticStop::Budget(
            BudgetStop::Limit(_) | BudgetStop::Accounting(_) | BudgetStop::Cancelled(_)
        ))
    )
}

#[trace("FR-120-AC-22", "FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn source_and_bare_shared_fold_choices_match_original_nested_domain_order() {
    for (ty, length) in [
        ("Boolean", 2),
        ("Option<Option<Boolean>>", 4),
        ("Sequence<Option<Boolean>>[0, 2]", 13),
    ] {
        super::over_domain_tests::fixture(ty, |source, bare| {
            let source = attempt(source, 100_000_000, 100_000_000, None);
            let bare = attempt(bare, 100_000_000, 100_000_000, None);
            for actual in [&source, &bare] {
                assert!(actual.result.is_ok(), "{:?}", actual.result);
                assert!(actual.first.is_none(), "{:?}", actual.first);
                assert!(actual.native.is_none(), "{:?}", actual.native);
                assert_values_equal(&actual.values, &actual.expected);
                assert_eq!(actual.values.len(), length);
            }
            assert_values_equal(&source.values, &bare.values);
        });
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn shared_fold_real_request_zero_exact_and_neighbor_grants_keep_native_prefix() {
    let ty = "Sequence<Option<Boolean>>[0, 2]";
    let mut costs = BTreeMap::new();
    super::over_domain_tests::fixture(ty, |source, bare| {
        for (route, system) in [("source", source), ("bare", bare)] {
            let full = attempt(system, 100_000_000, 100_000_000, None);
            assert!(full.result.is_ok());
            assert_values_equal(&full.values, &full.expected);
            assert!(full.usage.work_units > 0 && full.usage.retained_bytes > 0);
            costs.insert(route, full.usage);
        }
    });
    for extra in [0, 1] {
        super::over_domain_tests::fixture(ty, |source, bare| {
            for (route, system) in [("source", source), ("bare", bare)] {
                let cost = costs[route];
                let exact = attempt(
                    system,
                    cost.retained_bytes + extra,
                    cost.work_units + extra,
                    None,
                );
                assert!(exact.result.is_ok());
                assert_values_equal(&exact.values, &exact.expected);
                assert_eq!(exact.usage, cost);
            }
        });
    }
    for deny_work in [false, true] {
        for zero in [false, true] {
            super::over_domain_tests::fixture(ty, |source, bare| {
                for (route, system) in [("source", source), ("bare", bare)] {
                    let cost = costs[route];
                    let retained = if deny_work {
                        cost.retained_bytes
                    } else if zero {
                        0
                    } else {
                        cost.retained_bytes - 1
                    };
                    let work = if !deny_work {
                        cost.work_units
                    } else if zero {
                        0
                    } else {
                        cost.work_units - 1
                    };
                    let denied = attempt(system, retained, work, None);
                    assert!(denied.result.is_err());
                    assert!(
                        original_owner_stop(&denied),
                        "actual first owner stop is retained"
                    );
                    assert!(denied.values.len() <= denied.expected.len());
                    assert_values_equal(&denied.expected[..denied.values.len()], &denied.values);
                    assert!(
                        denied.usage.retained_bytes <= retained && denied.usage.work_units <= work
                    );
                }
            });
        }
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn shared_fold_real_request_cancellation_preserves_only_completed_native_choices() {
    for after in [0, 1] {
        super::over_domain_tests::fixture("Option<Option<Boolean>>", |source, bare| {
            for system in [source, bare] {
                let cancelled = attempt(system, 100_000_000, 100_000_000, Some(after));
                assert!(cancelled.result.is_err());
                assert!(original_owner_stop(&cancelled));
                assert_eq!(cancelled.values.len(), after);
                assert_values_equal(&cancelled.values, &cancelled.expected[..after]);
                if after == 0 {
                    assert_eq!(cancelled.usage.retained_bytes, 0);
                }
            }
        });
    }
}

#[trace("FR-120-AC-22", "FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn original_stored_record_selectors_survive_paid_source_and_bare_unranking() {
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
record Choice { flag: Boolean; payload: Option<Boolean>; }
protocol Flow using p over (input: Choice) on origin {
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#;
    super::over_domain_tests::fixture_source(source, |source, bare| {
        let source = attempt(source, 100_000_000, 100_000_000, None);
        let bare = attempt(bare, 100_000_000, 100_000_000, None);
        for actual in [&source, &bare] {
            assert!(actual.result.is_ok(), "{:?}", actual.result);
            assert!(actual.first.is_none(), "{:?}", actual.first);
            assert!(actual.native.is_none(), "{:?}", actual.native);
            assert_eq!(actual.values.len(), 6);
            assert_values_equal(&actual.values, &actual.expected);
        }
        assert_values_equal(&source.values, &bare.values);
    });
}
