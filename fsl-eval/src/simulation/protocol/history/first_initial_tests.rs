// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual first-state lower producer and request constructor. Setup/ordinary
//! oracle are outside measurement; no H/six/whole-setup/Clone recovery claim.

use super::producer::Producers;
use super::source_tests::{assert_values_equal, LIMITS, SESSION};
use super::values::ValueConstructionStop;
use crate::simulation::model::{
    DiagnosticValueBuild, ExpansionLimits, ModelSimState, ModelSimulationRequest, ModelSystem,
    PopulationUniverse,
};
use crate::simulation::ExpansionStop;
use filament_exact::{Cancel, CancelCause};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticStop, DiagnosticUsage};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{ObservationLimits, SelectedAnchor};
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::trace;
use std::cell::RefCell;
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
enum Input {
    Snapshot,
    Product,
    EmptyImage,
}
struct Attempt {
    result: Result<Option<ModelSimState>, ExpansionStop>,
    first: Option<ValueConstructionStop>,
    native: Option<DiagnosticStop>,
    usage: DiagnosticUsage,
    #[cfg(feature = "test-support")]
    produced: u64,
}
fn same_state(actual: &ModelSimState, expected: &ModelSimState) {
    assert_eq!(
        actual.state().populations.len(),
        expected.state().populations.len()
    );
    for ((population, objects), (original_population, original_objects)) in actual
        .state()
        .populations
        .iter()
        .zip(&expected.state().populations)
    {
        assert_eq!(population, original_population);
        assert_eq!(objects.len(), original_objects.len());
        for ((key, object), (original_key, original)) in objects.iter().zip(original_objects.iter())
        {
            assert_eq!(key, original_key);
            assert_eq!(object.type_identity, original.type_identity);
            assert_eq!(object.fields.len(), original.fields.len());
            for ((field, value), (original_field, original_value)) in
                object.fields.iter().zip(&original.fields)
            {
                assert_eq!(field, original_field);
                assert_values_equal(
                    std::slice::from_ref(value),
                    std::slice::from_ref(original_value),
                );
            }
        }
    }
    assert_eq!(actual.provenance(), expected.provenance());
    match (actual.origin_custody(), expected.origin_custody()) {
        (Some((actual, writes)), Some((expected, original_writes))) => {
            assert!(
                actual.shares_storage_with(expected),
                "original sealed roots stay original"
            );
            assert_eq!(writes.is_some(), original_writes.is_some());
        }
        (None, None) => {}
        _ => panic!("no source custody invented or discarded"),
    }
}
fn measured(model: ModelSystem<'_>, retained: u64, work: u64, cancelled: bool) -> Attempt {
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
    let model = model.for_diagnostics(
        &owner,
        ExpansionLimits {
            max_candidates: 10_000,
        },
    );
    let producers = RefCell::new(Producers::new(&owner));
    let first = RefCell::new(None);
    let construct = |build: &mut DiagnosticValueBuild<'_>| match producers
        .borrow_mut()
        .construct_value(build, SESSION)
    {
        Ok(value) => Ok(value),
        Err(original) => {
            if first.borrow().is_none() {
                *first.borrow_mut() = Some(original);
            }
            Err(crate::simulation::ExpansionStop {
                cause: crate::simulation::model::EXHAUSTED,
                limit: None,
                allocation_requested: None,
            })
        }
    };
    #[cfg(feature = "test-support")]
    let before = model.generated_initial_count();
    let result = model.first_initial_with_constructor(&construct);
    let usage = owner.usage();
    #[cfg(feature = "test-support")]
    let produced = model.generated_initial_count() - before;
    let native = model.take_diagnostic_stop();
    assert_eq!(request.charges(), 0, "ordinary verdict token is unchanged");
    assert_eq!(request.tripped(), None);
    Attempt {
        result,
        first: first.into_inner(),
        native,
        usage,
        #[cfg(feature = "test-support")]
        produced,
    }
}
fn with_models(input: Input, mut run: impl FnMut(&str, ModelSystem<'_>)) {
    // SAME frozen source/strict-Bare fixture; visibility-only S5 companion.
    super::over_domain_tests::fixture("Boolean", |source, bare| {
        for (route, system) in [("source", source), ("bare", bare)] {
            match input {
                Input::Snapshot => run(route, system.model),
                Input::EmptyImage => {
                    let model = system
                        .model
                        .with_initial_states(std::iter::empty::<(ModelState, SelectedAnchor)>())
                        .expect("native refinement's explicit empty initial-state image");
                    run(route, model);
                }
                Input::Product => {
                    let packages = fsl_model_intake::package_input([include_bytes!(
                        "../../../../../examples/config-version/model.semantic-ir.json"
                    )
                    .as_slice()])
                    .expect("same actual model package input");
                    let documents = BTreeMap::new();
                    let population = system
                        .model
                        .populations()
                        .first()
                        .expect("original selected declaration")
                        .key
                        .clone();
                    let model = ModelSystem::new_for_initial_domain(ModelSimulationRequest {
                        input: system.model.input().clone(),
                        packages: &packages,
                        snapshots: &documents,
                        initial: Vec::new(),
                        universes: vec![PopulationUniverse {
                            population,
                            keys: vec!["c1".to_owned(), "c2".to_owned()],
                        }],
                        limits: crate::simulation::model::SubjectRunLimits {
                            normalization: ModelNormalizationLimits::default(),
                            observation: ObservationLimits::default(),
                            expansion: ExpansionLimits {
                                max_candidates: 10_000,
                            },
                            evaluation_live_occurrences: 1_048_576,
                            accounting_work_units: 1_000_000,
                            meter: LIMITS,
                            emit: fsl_package::EmitLimits::fixture(),
                        },
                    })
                    .expect("original complete finite product constructor");
                    run(route, model);
                }
            }
        }
    });
}
fn original_denial(attempt: &Attempt) -> bool {
    matches!(
        &attempt.first,
        Some(ValueConstructionStop::Projection(
            super::admission::ProjectionStop::Owned(
                BudgetStop::Limit(_) | BudgetStop::Accounting(_) | BudgetStop::Cancelled(_)
            )
        ))
    ) || matches!(
        &attempt.native,
        Some(DiagnosticStop::Budget(
            BudgetStop::Limit(_) | BudgetStop::Accounting(_) | BudgetStop::Cancelled(_)
        ))
    )
}

#[trace("FR-120-AC-37", "FR-126-AC-26", "FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn source_and_strict_bare_first_state_uses_original_native_order_and_custody() {
    for input in [Input::Snapshot, Input::Product] {
        with_models(input, |route, model| {
            let mut original = model.generated_initial();
            let expected = original
                .next()
                .expect("ordinary native first member")
                .expect("native first state generation succeeds");
            let second = original
                .next()
                .transpose()
                .expect("native second state generation succeeds");
            drop(original);
            if matches!(input, Input::Product) {
                assert!(
                    second.is_some(),
                    "real multi-member product, not a singleton substitute"
                );
                assert!(
                    expected.origin_custody().is_none(),
                    "native generated basis has no input P custody"
                );
                assert_eq!(
                    expected
                        .state()
                        .populations
                        .values()
                        .next()
                        .expect("population")
                        .len(),
                    2
                );
            } else {
                assert!(
                    expected.origin_custody().is_some(),
                    "actual admitted snapshot retains authentic original indices"
                );
            }
            let attempt = measured(model, 10_000_000, 10_000_000, false);
            let actual = attempt
                .result
                .expect("real controlled first pull")
                .expect("one first native state");
            same_state(&actual, &expected);
            assert!(attempt.first.is_none(), "{route}");
            assert!(attempt.native.is_none());
            #[cfg(feature = "test-support")]
            assert_eq!(attempt.produced, 1, "only actual first pull is generated");
        });
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn first_native_state_exact_grants_keep_denial_and_cancellation_distinct_from_exhaustion() {
    for input in [Input::Snapshot, Input::Product] {
        let mut costs = BTreeMap::new();
        with_models(input, |route, model| {
            let full = measured(model, 10_000_000, 10_000_000, false);
            assert!(matches!(full.result, Ok(Some(_))));
            assert!(full.usage.work_units > 0 && full.usage.retained_bytes > 0);
            costs.insert(route.to_owned(), full.usage);
        });
        for extra in [0, 1] {
            with_models(input, |route, model| {
                let cost = costs[route];
                let exact = measured(
                    model,
                    cost.retained_bytes + extra,
                    cost.work_units + extra,
                    false,
                );
                assert!(matches!(exact.result, Ok(Some(_))), "{route}");
                assert_eq!(exact.usage, cost);
                assert!(exact.first.is_none());
                assert!(exact.native.is_none());
            });
        }
        for deny_work in [false, true] {
            with_models(input, |route, model| {
                let cost = costs[route];
                let denied = measured(
                    model,
                    cost.retained_bytes - u64::from(!deny_work),
                    cost.work_units - u64::from(deny_work),
                    false,
                );
                assert!(
                    denied.result.is_err(),
                    "a real owner stop is never an empty native domain"
                );
                assert!(
                    original_denial(&denied),
                    "original typed native owner cause: {route}"
                );
                assert!(denied.usage.retained_bytes <= cost.retained_bytes);
                assert!(denied.usage.work_units <= cost.work_units);
            });
        }
        with_models(input, |route, model| {
            let cancelled = measured(model, 0, 0, true);
            assert!(cancelled.result.is_err(), "{route}");
            assert!(original_denial(&cancelled));
            assert_eq!(cancelled.usage.retained_bytes, 0);
            assert_eq!(cancelled.usage.work_units, 0);
            #[cfg(feature = "test-support")]
            assert_eq!(cancelled.produced, 0);
        });
    }
}

#[trace("FR-125-AC-9", "FR-126-AC-26", "FR-226-AC-13")]
#[test]
fn native_empty_initial_image_is_exhaustion_without_a_fabricated_first_state() {
    with_models(Input::EmptyImage, |route, model| {
        assert!(
            model.generated_initial().next().is_none(),
            "original ordinary exhaustion"
        );
        let actual = measured(model, 10_000, 10_000, false);
        assert!(matches!(actual.result, Ok(None)), "{route}");
        assert!(actual.first.is_none());
        assert!(actual.native.is_none());
        assert_eq!(actual.usage.retained_bytes, 0);
        #[cfg(feature = "test-support")]
        assert_eq!(actual.produced, 0);
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_first_state_cache_reuses_success_and_genuine_exhaustion_without_regeneration() {
    // These actual freshly minted native products have no warmed first cache.
    for input in [Input::Product, Input::EmptyImage] {
        with_models(input, |route, model| {
            let cancel = Cancel::new();
            let owner = DiagnosticBudget::new(10_000_000, LIMITS, &cancel);
            let mut model = model.for_diagnostics(
                &owner,
                ExpansionLimits {
                    max_candidates: 10_000,
                },
            );
            assert!(model.prepared_precheck_state().is_none(), "{route}");
            let producers = RefCell::new(Producers::new(&owner));
            let first = RefCell::new(None);
            let construct = |build: &mut DiagnosticValueBuild<'_>| match producers
                .borrow_mut()
                .construct_value(build, SESSION)
            {
                Ok(value) => Ok(value),
                Err(original) => {
                    if first.borrow().is_none() {
                        *first.borrow_mut() = Some(original);
                    }
                    Err(crate::simulation::ExpansionStop {
                        cause: crate::simulation::model::EXHAUSTED,
                        limit: None,
                        allocation_requested: None,
                    })
                }
            };
            #[cfg(feature = "test-support")]
            let before = model.generated_initial_count();
            model
                .prepare_precheck_state_with_constructor(&construct)
                .expect("original controlled FIRST");
            let prepared = model
                .prepared_precheck_state()
                .expect("original cache was published");
            let pointer = prepared.map(|state| state as *const ModelSimState);
            assert_eq!(pointer.is_some(), matches!(input, Input::Product));
            let prefix = owner.usage();
            owner.cancel(CancelCause::Requested);
            model
                .prepare_precheck_state_with_constructor(&|_| {
                    panic!("cached first product must not run a new constructor")
                })
                .expect("actual cached product needs no new native operation");
            let again = model
                .prepared_precheck_state()
                .expect("same cache")
                .map(|state| state as *const ModelSimState);
            assert_eq!(again, pointer, "same retained native state object");
            assert_eq!(owner.usage(), prefix);
            assert!(first.borrow().is_none());
            assert!(model.take_diagnostic_stop().is_none());
            assert_eq!(cancel.charges(), 0);
            #[cfg(feature = "test-support")]
            assert_eq!(
                model.generated_initial_count() - before,
                u64::from(matches!(input, Input::Product))
            );
        });
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_first_state_cache_never_publishes_preparation_denial_as_exhaustion() {
    with_models(Input::Product, |route, model| {
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(
            0,
            filament_exact::ScalarLimits {
                work_units: 0,
                ..LIMITS
            },
            &cancel,
        );
        let mut model = model.for_diagnostics(
            &owner,
            ExpansionLimits {
                max_candidates: 10_000,
            },
        );
        let producers = RefCell::new(Producers::new(&owner));
        let first = RefCell::new(None);
        let construct = |build: &mut DiagnosticValueBuild<'_>| match producers
            .borrow_mut()
            .construct_value(build, SESSION)
        {
            Ok(value) => Ok(value),
            Err(original) => {
                if first.borrow().is_none() {
                    *first.borrow_mut() = Some(original);
                }
                Err(crate::simulation::ExpansionStop {
                    cause: crate::simulation::model::EXHAUSTED,
                    limit: None,
                    allocation_requested: None,
                })
            }
        };
        assert!(
            model
                .prepare_precheck_state_with_constructor(&construct)
                .is_err(),
            "{route}"
        );
        assert!(
            model.prepared_precheck_state().is_none(),
            "no forged cached None"
        );
        assert!(matches!(
            &*first.borrow(),
            Some(ValueConstructionStop::Projection(
                super::admission::ProjectionStop::Owned(BudgetStop::Accounting(_))
            ))
        ));
        let prefix = owner.usage();
        owner.cancel(CancelCause::Requested);
        assert_eq!(owner.usage(), prefix);
        assert_eq!(prefix.retained_bytes, 0);
        assert_eq!(prefix.work_units, 0);
        assert_eq!(cancel.charges(), 0);
    });
}

mod staged;

mod native_scalar;
