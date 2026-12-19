// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native observer/closure constructor controls, not an H oracle.

use filament_exact::{Cancel, CancelCause, FieldValue, Value, ValueFundingRequest};
use fsl_foundation::budget::{
    admit_value_funding_request, BudgetStop, DiagnosticBudget, DiagnosticUsage,
};
use fsl_semantics::model::observation::{
    DocumentRef, ModelFacts, Observation, ObservationPreparationError,
};
use ix_trace_rs::trace;

use super::admission::ProjectionStop;
use super::values::{NativeValues, ValueConstructionStop};
use crate::simulation::protocol::{ProtocolSystem, Sc};

type NativeObservation = Result<(Observation, ModelFacts), ObservationPreparationError>;

fn prepare(
    system: &ProtocolSystem<'_, Sc>,
    bytes: u64,
    work: u64,
    cancel: bool,
) -> (
    Result<NativeObservation, ValueConstructionStop>,
    DiagnosticUsage,
) {
    // Original first-state generation is fixture setup, outside this measured
    // observer component. The full paid generator/factory has separate tests.
    let state = system
        .model
        .precheck_observation()
        .expect("original first-state generation succeeds")
        .expect("original first state");
    let mut limits = super::source_tests::LIMITS;
    limits.work_units = work;
    let owner = DiagnosticBudget::new(bytes, limits, &Cancel::new());
    if cancel {
        owner.cancel(CancelCause::Requested);
    }
    let mut values = NativeValues::new(&owner);
    let fields = system.model.try_for_each_prepared_field_product(
        &mut |units| {
            let units = usize::try_from(units).map_err(|_| super::driver::overflow())?;
            super::driver::work(&owner, units)
        },
        &mut |fields| values.retain_state_fields(fields),
        &mut |original| {
            ProjectionStop::ObservationPreparation(ObservationPreparationError::Native(original))
        },
    );
    if let Err(original) = fields {
        return (
            Err(ValueConstructionStop::Projection(original)),
            owner.usage(),
        );
    }
    let mut identity = Some(DocumentRef {
        authority: "test".to_owned(),
        identity: "closure-component".to_owned(),
    });
    let mut produced = None;
    let construction = values.construct_value(
        &mut |_, _, admission| {
            produced = Some(
                system
                    .model
                    .reference_model()
                    .prepared_observation_with_budget(
                        state.state(),
                        identity.take().expect("original document moves once"),
                        admission,
                    ),
            );
            Ok(None)
        },
        super::source_tests::SESSION,
    );
    let result = match construction {
        Err(original) => Err(original),
        Ok(None) => Ok(produced.expect("actual metadata constructor invoked once")),
        Ok(Some(_)) => panic!("the observer returns metadata, not a Value"),
    };
    (result, owner.usage())
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FR-120-AC-29")]
#[test]
fn source_and_strict_bare_observer_reuse_native_policy_with_exact_first_denials() {
    super::over_domain_tests::fixture("Boolean", |source, bare| {
        for system in [&source, &bare] {
            let state = system
                .model
                .precheck_observation()
                .expect("original first-state generation succeeds")
                .expect("native first state");
            let oracle = system
                .model
                .reference_model()
                .observation(
                    state.state(),
                    DocumentRef {
                        authority: "test".to_owned(),
                        identity: "closure-component".to_owned(),
                    },
                )
                .expect("original ordinary observation outside diagnostic grant");
            assert!(
                system.model.prepared_precheck_context().is_none(),
                "no native O was installed by this component fixture"
            );
            let (result, exact) = prepare(system, 100_000_000, 1_000_000, false);
            let Ok(Ok((observation, facts))) = result else {
                panic!("actual paid native observer")
            };
            // Native semantic equality is only this assertion's ordinary
            // oracle; it is not a production comparator or funding claim.
            assert_eq!(
                observation.environment.objects(),
                oracle.environment.objects()
            );
            let mut roots = 0usize;
            facts
                .try_for_each_node_with_work(
                    &mut |_| Ok::<_, core::convert::Infallible>(()),
                    &mut |_| {
                        roots += 1;
                        Ok(())
                    },
                )
                .unwrap();
            assert!(
                roots > 0,
                "retain the actual facts product, not a guessed root list"
            );
            assert!(exact.retained_bytes > 0 && exact.work_units > 0);
            for bytes in [
                0,
                exact.retained_bytes - 1,
                exact.retained_bytes,
                exact.retained_bytes + 1,
            ] {
                let (result, usage) = prepare(system, bytes, exact.work_units + 1, false);
                assert_eq!(
                    matches!(result.as_ref(), Ok(Ok(_))),
                    bytes >= exact.retained_bytes
                );
                if bytes < exact.retained_bytes {
                    assert!(matches!(
                        result,
                        Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                            BudgetStop::Limit(_)
                        )))
                    ));
                    assert!(usage.retained_bytes <= bytes);
                }
            }
            for work in [
                0,
                exact.work_units - 1,
                exact.work_units,
                exact.work_units + 1,
            ] {
                let (result, usage) = prepare(system, exact.retained_bytes, work, false);
                assert_eq!(
                    matches!(result.as_ref(), Ok(Ok(_))),
                    work >= exact.work_units
                );
                if work < exact.work_units {
                    assert!(matches!(
                        result,
                        Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                            BudgetStop::Accounting(_)
                        )))
                    ));
                    assert!(usage.work_units <= work);
                }
            }
            let (result, usage) = prepare(system, exact.retained_bytes, exact.work_units, true);
            assert!(matches!(
                result,
                Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                    BudgetStop::Cancelled(CancelCause::Requested)
                )))
            ));
            assert_eq!(
                usage,
                DiagnosticUsage {
                    retained_bytes: 0,
                    work_units: 0
                }
            );
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_closure_preserves_each_cancelled_prefix_and_original_physical_request() {
    super::source_tests::with_fixture(|source, value, _origins| {
        let Value::Reference(reference) = value else {
            panic!("authentic native reference")
        };
        let types = source.checked().scope().types();
        let run = |deny_at: Option<usize>, fail_allocation: bool| {
            // Original typed native inputs and test observations are set up
            // before injection. No DiagnosticPreparationBudget is replaced.
            let objects = vec![(
                reference.clone(),
                vec![
                    (
                        "versionNumber",
                        FieldValue::Present(Value::Integer(1_u64.into())),
                    ),
                    ("parent", FieldValue::Absent),
                ],
            )];
            let verdict = Cancel::new();
            let owner = DiagnosticBudget::new(10_000_000, super::source_tests::LIMITS, &verdict);
            let mut values = NativeValues::new(&owner);
            let mut objects = Some(objects);
            let mut requested = None;
            let mut native = None;
            let mut failed = None;
            let mut seen = 0usize;
            let construction = values.construct_value(
                &mut |_, _, admission| {
                    let objects = objects.take().expect("the actual constructor runs once");
                    for (reference, _) in &objects {
                        admission
                            .retain_node_input(reference.universe().root_type())
                            .map_err(|_| crate::simulation::model::crate::simulation::protocol::history::admission::unwound())?;
                    }
                    native = Some(
                        filament_semantic_value::object_closure::ObjectClosure::new_with_funding(
                            types,
                            objects,
                            &[],
                            &mut |request| {
                                if deny_at == Some(seen) {
                                    owner.cancel(CancelCause::Requested);
                                }
                                seen = seen.checked_add(1).expect("finite native fixture events");
                                admit_value_funding_request(
                                    request,
                                    admission,
                                    &mut || ObservationPreparationError::Denied,
                                    &mut || ObservationPreparationError::SizeOverflow,
                                )?;
                                if let ValueFundingRequest::Reserve { bytes } = request {
                                    if fail_allocation && bytes > 0 && requested.is_none() {
                                        requested = Some(bytes);
                                        fsv_failing_allocator::arm(0);
                                    }
                                }
                                Ok::<_, ObservationPreparationError>(())
                            },
                        )
                        .map_err(ObservationPreparationError::from),
                    );
                    // Before any constructor-adapter teardown/assertion.
                    failed = fsv_failing_allocator::disarm();
                    Ok(None)
                },
                super::source_tests::SESSION,
            );
            (
                construction,
                native,
                seen,
                requested,
                failed,
                owner.usage(),
                verdict.tripped(),
            )
        };
        // Warm only original native lookup caches; test event ordinals are
        // observations, never a replacement allowance or production ceiling.
        let warm = run(None, false);
        assert!(matches!(warm.0, Ok(None)) && matches!(warm.1, Some(Ok(_))));
        let full = run(None, false);
        assert!(matches!(full.0, Ok(None)) && matches!(full.1, Some(Ok(_))));
        let events = full.2;
        assert!(events > 0 && full.5.work_units > 0 && full.5.retained_bytes > 0);
        for prefix in 0..events {
            let (construction, native, seen, _, failed, usage, verdict) = run(Some(prefix), false);
            assert!(matches!(
                construction,
                Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                    BudgetStop::Cancelled(CancelCause::Requested)
                )))
            ));
            assert!(matches!(
                native,
                Some(Err(ObservationPreparationError::Denied))
            ));
            assert_eq!(
                seen,
                prefix + 1,
                "no request follows first actual owner denial"
            );
            assert_eq!(failed, None);
            assert_eq!(
                verdict, None,
                "native diagnostic cancellation never trips verdict"
            );
            assert!(
                usage.retained_bytes <= full.5.retained_bytes
                    && usage.work_units <= full.5.work_units
            );
        }
        let (construction, native, _, requested, failed, _, verdict) = run(None, true);
        assert!(
            matches!(construction, Ok(None)),
            "no owner marker replaces original allocator failure"
        );
        let Some(Err(ObservationPreparationError::ObjectClosure(
            filament_semantic_value::object_closure::ObjectClosureFundingRefusal::Allocation {
                request,
            },
        ))) = native
        else {
            panic!("original funded closure allocation refusal")
        };
        let requested = requested.expect("actual nonzero native permission");
        assert_eq!(failed, Some(requested));
        assert_eq!(
            request.unit(),
            filament_semantic_value::declaration::StorageUnit::Bytes
        );
        assert_eq!(
            request.amount(),
            requested,
            "actual native request remains unchanged"
        );
        assert_eq!(verdict, None);
    });
}

/// Primitive protocol translation under the REAL construction adapter. These
/// are request-boundary unit cases; the native emission/ordering test above
/// separately exercises the actual SDK, without claiming these inputs came
/// from an opaque native algorithm.
#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_initialization_translation_keeps_incremental_rounding_and_overflow() {
    let owner = DiagnosticBudget::new(1_000_000, super::source_tests::LIMITS, &Cancel::new());
    let mut values = NativeValues::new(&owner);
    let mut deltas = [0u64; 4];
    let outcome = values.construct_value(
        &mut |_, _, admission| {
            for (index, previous) in [0, 1, 2, 3].into_iter().enumerate() {
                let before = owner.usage().retained_bytes;
                admit_value_funding_request(
                    ValueFundingRequest::InitializeInteger {
                        previous_limbs32: previous,
                        initialized_limbs32: 1,
                    },
                    admission,
                    &mut || crate::simulation::model::crate::simulation::protocol::history::admission::unwound(),
                    &mut || crate::simulation::model::ModelKeyError::SizeOverflow,
                )?;
                deltas[index] = owner.usage().retained_bytes - before;
            }
            Ok(None)
        },
        super::source_tests::SESSION,
    );
    assert!(matches!(outcome, Ok(None)));
    assert_eq!(deltas, [8, 0, 8, 0]);
    let before = owner.usage();
    let overflow = values.construct_value(
        &mut |_, _, admission| {
            admit_value_funding_request(
                ValueFundingRequest::InitializeInteger {
                    previous_limbs32: usize::MAX,
                    initialized_limbs32: 1,
                },
                admission,
                &mut || crate::simulation::model::crate::simulation::protocol::history::admission::unwound(),
                &mut || crate::simulation::model::ModelKeyError::SizeOverflow,
            )?;
            Ok(None)
        },
        super::source_tests::SESSION,
    );
    assert!(matches!(
        overflow,
        Err(ValueConstructionStop::Projection(ProjectionStop::Native(
            crate::simulation::model::ModelKeyError::SizeOverflow
        )))
    ));
    assert_eq!(
        owner.usage().retained_bytes,
        before.retained_bytes,
        "overflow never fabricates initialization or physical capacity"
    );
}
