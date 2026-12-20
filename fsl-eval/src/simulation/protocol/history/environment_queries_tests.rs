// SPDX-License-Identifier: AGPL-3.0-or-later
//! The actual Domain reference query and real request construction adapter.
//! Native System/first-O fixture preparation is outside the measured query.
//! These controls do not qualify whole SDK context roots or H completion.

use std::cell::{Cell, RefCell};

use filament_exact::{Cancel, CancelCause, EffectiveId, OriginalDeclarationKey, Value, ValueType};
use fsl_foundation::budget::{DiagnosticBudget, DiagnosticStop, DiagnosticUsage};
use fsl_semantics::model::object_environment::ReferenceOrigins;
use ix_trace_rs::trace;

use super::producer::Producers;
use super::source_tests::{LIMITS, SESSION};
use super::values::ValueConstructionStop;
use crate::simulation::model::{DiagnosticValueBuild, ExpansionLimits};
use crate::simulation::protocol::{ProtocolSystem, Sc};
use crate::simulation::ExpansionStop;

struct Query {
    result: Result<(), ExpansionStop>,
    first: Option<ValueConstructionStop>,
    native: Option<DiagnosticStop>,
    count: usize,
    usage: DiagnosticUsage,
}

fn attempt(
    system: ProtocolSystem<'_, Sc>,
    retained: u64,
    work: u64,
    unknown: bool,
    cancelled: bool,
) -> Query {
    let Some(Value::Reference(reference)) = system.over_values.stored_single() else {
        panic!("the original object OVER singleton")
    };
    let expected = reference.clone();
    let target = if unknown {
        EffectiveId::new(
            None,
            OriginalDeclarationKey::new("query-fixture", "not-a-declared-object-type"),
        )
    } else {
        reference.object_type().clone()
    };
    let target = ValueType::Reference(target);
    // This is ordinary fixture preparation of the SAME actual retained first
    // state/O. It is not a diagnostic fallback, a replacement observation or a
    // claim that the model's whole private parent storage is already funded.
    let state = system
        .model
        .precheck_observation()
        .expect("original first-state generation succeeds")
        .expect("native first state");
    drop(
        system
            .model
            .observation_of(state)
            .expect("original first-state observation"),
    );
    let request = Cancel::new();
    let _polls = request.count_charges();
    let mut limits = LIMITS;
    limits.work_units = work;
    let owner = DiagnosticBudget::new(retained, limits, &request);
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let model = system.model.for_diagnostics(
        &owner,
        ExpansionLimits {
            max_candidates: 100,
        },
    );
    let Some(Ok(Some((observed, observation)))) = model.prepared_precheck_context() else {
        panic!("get-only authentic ordinary fixture context")
    };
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
    let count = Cell::new(0usize);
    let visitor = |value,
                   _origins: ReferenceOrigins,
                   _counter: &mut crate::simulation::model::CandidateCount| {
        // This is a test observer, with no diagnostic output allocation. The
        // original chooser alone decides values; no reference/P is inferred.
        assert!(!unknown);
        let Value::Reference(actual) = value else {
            panic!("the original reference domain returns an actual reference")
        };
        assert_eq!(actual, expected);
        count.set(count.get() + 1);
        Ok(())
    };
    let mut candidates = model.budget();
    let result = model.visit_diagnostic_values(
        crate::simulation::model::DiagnosticValueInputs {
            observed,
            observation,
            identity: filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: filament_semantic_value::identity_limits::DEFAULT_IDENTITY_INPUT_BYTES,
            },
            value_type: &target,
            candidates: &mut candidates,
            construct_origins: &construct_origins,
            construct_value: &construct_value,
        },
        &visitor,
    );
    let native = model.take_diagnostic_stop();
    assert_eq!(request.charges(), 0, "no verdict-owner polling");
    assert_eq!(request.tripped(), None);
    Query {
        result,
        first: first.into_inner(),
        native,
        count: count.get(),
        usage: owner.usage(),
    }
}

fn unwind() -> ExpansionStop {
    ExpansionStop {
        cause: crate::simulation::model::EXHAUSTED,
        limit: None,
        allocation_requested: None,
        kernel: None,
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_borrowed_query_keeps_source_bare_true_and_genuine_false_distinct_from_failure() {
    for unknown in [false, true] {
        super::over_domain_tests::fixture("M::ConfigVersion", |source, package| {
            for actual in [source, package] {
                let result = attempt(actual, 100_000_000, 10_000_000, unknown, false);
                assert!(result.result.is_ok(), "{:?}", result.result);
                assert!(result.first.is_none());
                assert!(result.native.is_none());
                assert_eq!(result.count, usize::from(!unknown));
            }
        });
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn original_native_reference_query_keeps_zero_exact_work_storage_and_cancel_prefixes() {
    let mut exact = Vec::new();
    super::over_domain_tests::fixture("M::ConfigVersion", |source, package| {
        for actual in [source, package] {
            let result = attempt(actual, 100_000_000, 10_000_000, false, false);
            assert!(result.result.is_ok() && result.first.is_none() && result.native.is_none());
            assert!(result.usage.work_units > 0 && result.usage.retained_bytes > 0);
            exact.push(result.usage);
        }
    });
    for (route, expected) in exact.iter().enumerate() {
        for bytes in [
            0,
            expected.retained_bytes - 1,
            expected.retained_bytes,
            expected.retained_bytes + 1,
        ] {
            super::over_domain_tests::fixture("M::ConfigVersion", |source, package| {
                let actual = if route == 0 { source } else { package };
                let result = attempt(actual, bytes, 10_000_000, false, false);
                let completed =
                    result.result.is_ok() && result.first.is_none() && result.native.is_none();
                assert_eq!(completed, bytes >= expected.retained_bytes);
                assert!(result.usage.retained_bytes <= bytes);
                if !completed {
                    assert!(result.first.is_some() || result.native.is_some());
                }
            });
        }
        for work in [
            0,
            expected.work_units - 1,
            expected.work_units,
            expected.work_units + 1,
        ] {
            super::over_domain_tests::fixture("M::ConfigVersion", |source, package| {
                let actual = if route == 0 { source } else { package };
                let result = attempt(actual, 100_000_000, work, false, false);
                let completed =
                    result.result.is_ok() && result.first.is_none() && result.native.is_none();
                assert_eq!(completed, work >= expected.work_units);
                assert!(result.usage.work_units <= work);
                if !completed {
                    assert!(result.first.is_some() || result.native.is_some());
                }
            });
        }
        super::over_domain_tests::fixture("M::ConfigVersion", |source, package| {
            let actual = if route == 0 { source } else { package };
            let result = attempt(actual, 100_000_000, 10_000_000, false, true);
            assert!(!result.result.is_ok() || result.first.is_some() || result.native.is_some());
            assert_eq!(result.usage.retained_bytes, 0);
        });
    }
}
