// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real source/VM point authority and first native read controls.

use std::collections::BTreeMap;

use filament_exact::{Cancel, Value};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::budget::{DiagnosticBudget, DiagnosticContextUnavailable, DiagnosticStop};
use fsl_foundation::diagnostic::{DiagnosticEvaluation, DiagnosticFrameError, ProtocolFrame};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use super::bindings::Binding;
use super::diagnostics::prepare_source_points;
use super::producer::{Producers, Site};
use super::source::Source;
use super::source_tests::{with_fixture, LIMITS, SESSION};
use crate::simulation::model::ModelEvaluator;

fn empty_frame() -> ProtocolFrame<fsl_semantics::model::object_environment::ReferenceOrigins> {
    ProtocolFrame {
        frame: Vec::new(),
        reference_origins: Vec::new(),
        unavailable: BTreeMap::new(),
        binder_slots: BTreeMap::new(),
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_native_first_read_precedes_later_ready_slot_denial_and_cancellation() {
    with_fixture(|source, _, _| {
        let run = |grant| {
            let owner = DiagnosticBudget::new(grant, LIMITS, &Cancel::new());
            let mut producers = Producers::new(&owner);
            let protocol = source
                .checked()
                .protocol("Frames")
                .expect("original checked protocol");
            let body = &protocol.obligations().captures()[2].initializer();
            let points =
                prepare_source_points(source.checked(), &[body], &owner, &mut producers, SESSION)
                    .unwrap_or_else(|_| panic!("actual original prefrontier point preparation"));
            let observation = ObjectEnvironment::default();
            let native = Source {
                evaluator: source,
                keys: source
                    .checked()
                    .protocol_node_keys("Frames")
                    .expect("original binder identities"),
                observation: &observation,
                session: SESSION,
                identity: IdentityLimits::default(),
                owner: &owner,
            };
            // This is genuine capacity-only preflight; the ready verdict slot
            // is still uninitialized while the ORIGINAL native VM executes.
            let mut seen = super::driver::capacity::<crate::value::ClauseSetOutcome>(1, &owner)
                .expect("actual capacity preflight");
            let original = native
                .evaluate_with_points(
                    body,
                    &[Binding::Unvisited, Binding::Unvisited, Binding::Rejected],
                    &mut producers,
                    &points,
                )
                .expect("genuine native first-read result");
            assert!(matches!(
                &original,
                DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::ContextUnavailable(
                        DiagnosticContextUnavailable::RequiredProducerContextUnavailable
                    ),
                    location: Some(_),
                    ..
                }
            ));
            let selected = points.selected_index().expect("genuine stopped point");
            let selection = points.take_selection();
            let prefix = owner.usage();
            let failed = std::cell::RefCell::new(None);
            let result = super::operation::with_clause_storage(&failed, original, &mut || {
                let result = producers.construct_value(
                    &mut |_, _, admission| {
                        filament_exact::Reservation::reserve(
                            admission,
                            std::mem::size_of::<crate::value::ClauseSetOutcome>(),
                        )
                        .map_err(|_| {
                            crate::simulation::model::ModelKeyExpansionError::Key(
                                crate::simulation::model::ModelKeyError::Denied,
                            )
                        })?;
                        seen.push(crate::value::ClauseSetOutcome::Undecided);
                        Ok(None)
                    },
                    SESSION,
                );
                match result {
                    Ok(None) => Ok(()),
                    Ok(Some(_)) => panic!("ready metadata returns no Value"),
                    Err(super::values::ValueConstructionStop::Projection(original)) => {
                        super::operation::remember(
                            &failed,
                            super::native::Stop::Projection(original),
                        );
                        owner.cancel(filament_exact::CancelCause::Requested);
                        Err(filament_eval::CallFailure::Fault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "test",
                                "same-private-metadata-unwind",
                            ),
                        ))
                    }
                    Err(super::values::ValueConstructionStop::Expansion(_)) => {
                        panic!("no expansion in primitive ready-slot grant")
                    }
                }
            });
            let stopped = match result {
                Ok(original) => {
                    assert!(failed.borrow().is_none(), "adequate metadata returns actual result for original conjunction reduction");
                    assert_eq!(seen.len(), 1);
                    original
                }
                Err(_) => {
                    assert!(seen.is_empty(), "refused slot was never initialized");
                    selection
                        .restore(&owner)
                        .expect("same actual point owner; no lookup/refill/poll");
                    assert_eq!(points.selected_index(), Some(selected));
                    let Some(super::native::Stop::Evaluation(original)) = failed.into_inner()
                    else {
                        panic!(
                            "the earlier original native result must win the SAME first-stop slot"
                        )
                    };
                    assert_eq!(owner.usage().retained_bytes, prefix.retained_bytes);
                    original
                }
            };
            assert!(matches!(stopped, DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::ContextUnavailable(DiagnosticContextUnavailable::RequiredProducerContextUnavailable),
                location: Some(_), ..
            }), "later real slot refusal/cancellation cannot replace original native category or genuine point");
            prefix.retained_bytes
        };
        let prefix = run(100_000_000);
        run(prefix);
    });
}

fn evaluate_actual_points(
    evaluator: &dyn ModelEvaluator,
    body: &filament_checked::CheckedBody,
    frame: ProtocolFrame<fsl_semantics::model::object_environment::ReferenceOrigins>,
    current: &ObjectEnvironment,
    invocation: (filament_eval::SessionLimits, IdentityLimits),
    admission: (
        &DiagnosticBudget,
        &crate::value::PreparedDiagnosticPoints<'_>,
        &mut Producers<'_>,
    ),
) -> Result<
    DiagnosticEvaluation<fsl_semantics::model::object_environment::ReferenceOrigins>,
    super::native::Stop,
> {
    let (owner, points, producers) = admission;
    producers
        .with_copy_inputs(|budget| {
            evaluator.evaluate_protocol_slot_with_points_diagnostic(
                body,
                frame,
                current,
                invocation,
                owner,
                (points, budget),
            )
        })
        .map_err(super::native::Stop::Projection)?
        .map_err(super::native::Stop::Frame)
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_source_point_port_accepts_original_and_rejects_equal_foreign_authorities() {
    with_fixture(|source, _, _| {
        with_fixture(|foreign, _, _| {
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(100_000_000, LIMITS, &request);
            let mut producers = Producers::new(&owner);
            let original_protocol = source
                .checked()
                .protocol("Frames")
                .expect("original protocol");
            let foreign_protocol = foreign
                .checked()
                .protocol("Frames")
                .expect("equal independently checked protocol");
            let body = &original_protocol.obligations().captures()[1].initializer();
            let foreign_body = &foreign_protocol.obligations().captures()[1].initializer();
            assert_eq!(body.root().location(), foreign_body.root().location());
            let points =
                prepare_source_points(source.checked(), &[body], &owner, &mut producers, SESSION)
                    .unwrap_or_else(|_| panic!("same real source-point preparer and retainer"));
            let observation = ObjectEnvironment::default();
            let result = evaluate_actual_points(
                source,
                body,
                empty_frame(),
                &observation,
                (SESSION, IdentityLimits::default()),
                (&owner, &points, &mut producers),
            )
            .unwrap_or_else(|_| panic!("original raw native runner"));
            assert!(matches!(
                result,
                DiagnosticEvaluation::Completed {
                    value: Value::Boolean(true),
                    ..
                }
            ));
            let before = owner.usage();
            let result = evaluate_actual_points(
                foreign,
                foreign_body,
                empty_frame(),
                &observation,
                (SESSION, IdentityLimits::default()),
                (&owner, &points, &mut producers),
            );
            assert!(
                matches!(
                    result,
                    Err(super::native::Stop::Frame(DiagnosticFrameError::Fault(_)))
                ),
                "equal locations do not confer graph authority"
            );
            assert_eq!(
                owner.usage(),
                before,
                "foreign graph rejected before native invocation"
            );
            let result = evaluate_actual_points(
                source,
                foreign_body,
                empty_frame(),
                &observation,
                (SESSION, IdentityLimits::default()),
                (&owner, &points, &mut producers),
            );
            assert!(
                matches!(
                    result,
                    Err(super::native::Stop::Frame(DiagnosticFrameError::Fault(_)))
                ),
                "original graph cannot authenticate a foreign equal body"
            );
            let other_owner = DiagnosticBudget::new(100_000_000, LIMITS, &request);
            let before = other_owner.usage();
            let result = evaluate_actual_points(
                source,
                body,
                empty_frame(),
                &observation,
                (SESSION, IdentityLimits::default()),
                (&other_owner, &points, &mut producers),
            );
            assert!(
                matches!(
                    result,
                    Err(super::native::Stop::Frame(DiagnosticFrameError::Fault(_)))
                ),
                "same request cancellation is not the same diagnostic ledger"
            );
            assert_eq!(other_owner.usage(), before);
        });
    });
}

#[trace("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_source_point_refill_keeps_original_lazy_read_location_and_cause() {
    with_fixture(|source, value, origins| {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(100_000_000, LIMITS, &request);
        let mut producers = Producers::new(&owner);
        let protocol = source
            .checked()
            .protocol("Frames")
            .expect("actual protocol");
        let bodies: Vec<_> = protocol
            .obligations()
            .captures()
            .iter()
            .map(|capture| capture.initializer())
            .collect();
        let points =
            prepare_source_points(source.checked(), &bodies, &owner, &mut producers, SESSION)
                .unwrap_or_else(|_| panic!("actual original point table"));
        let over = producers
            .promote(Site::Over, Some(value), origins, &[])
            .expect("actual over root");
        let observation = ObjectEnvironment::default();
        let native = Source {
            evaluator: source,
            keys: source
                .checked()
                .protocol_node_keys("Frames")
                .expect("actual binder identities"),
            observation: &observation,
            session: SESSION,
            identity: IdentityLimits::default(),
            owner: &owner,
        };
        let first = &protocol.obligations().captures()[0].initializer();
        let DiagnosticEvaluation::Completed { value, origins } = native
            .evaluate_with_points(first, &[Binding::Produced(over)], &mut producers, &points)
            .expect("actual saved reference")
        else {
            panic!("saved capture completes");
        };
        let saved = producers
            .promote(
                Site::Capture(0),
                Some(value),
                origins,
                &[Binding::Produced(over)],
            )
            .expect("same real retained capture");
        let body = &protocol.obligations().captures()[2].initializer();
        for (missing, expected) in [
            (
                Binding::Unvisited,
                DiagnosticContextUnavailable::DependencyUnvisited,
            ),
            (
                Binding::Rejected,
                DiagnosticContextUnavailable::RequiredProducerContextUnavailable,
            ),
        ] {
            let roots = [Binding::Produced(over), Binding::Produced(saved), missing];
            let actual = native
                .evaluate_with_points(body, &roots, &mut producers, &points)
                .expect("native first read; second invocation refills consumed row");
            assert!(
                points.selected_index().is_some(),
                "actual failed native read selected its ready point"
            );
            let original = native
                .evaluate(body, &roots, &mut producers)
                .expect("original native reference route");
            match (actual, original) {
                (
                    DiagnosticEvaluation::Stopped {
                        cause: DiagnosticStop::ContextUnavailable(actual),
                        location: Some(location),
                        ..
                    },
                    DiagnosticEvaluation::Stopped {
                        cause: DiagnosticStop::ContextUnavailable(original),
                        location: Some(original_location),
                        ..
                    },
                ) => {
                    assert_eq!(actual, expected);
                    assert_eq!(original, expected);
                    assert_eq!(location, original_location);
                }
                _ => panic!(
                    "both routes retain original typed first-read cause and genuine location"
                ),
            }
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_source_point_preparation_and_vm_share_exact_retained_and_work_bounds() {
    with_fixture(|source, _, _| {
        let body = &source
            .checked()
            .protocol("Frames")
            .expect("original protocol")
            .obligations()
            .captures()[1]
            .initializer();
        let run = |retained, work| {
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(
                retained,
                filament_exact::ScalarLimits {
                    work_units: work,
                    ..LIMITS
                },
                &request,
            );
            let mut producers = Producers::new(&owner);
            let observation = ObjectEnvironment::default();
            let result = match prepare_source_points(
                source.checked(),
                &[body],
                &owner,
                &mut producers,
                SESSION,
            ) {
                Ok(points) => evaluate_actual_points(
                    source,
                    body,
                    empty_frame(),
                    &observation,
                    (SESSION, IdentityLimits::default()),
                    (&owner, &points, &mut producers),
                ),
                Err(original) => Err(original),
            };
            (result, owner.usage())
        };
        let (measured, usage) = run(100_000_000, LIMITS.work_units);
        assert!(matches!(
            measured,
            Ok(DiagnosticEvaluation::Completed {
                value: Value::Boolean(true),
                ..
            })
        ));
        assert!(usage.retained_bytes > 0 && usage.work_units > 0);
        for bound in [
            0,
            usage.retained_bytes - 1,
            usage.retained_bytes,
            usage.retained_bytes + 1,
        ] {
            let (result, actual) = run(bound, LIMITS.work_units);
            assert!(actual.retained_bytes <= bound);
            if bound < usage.retained_bytes {
                assert!(
                    native_budget_failure(&result),
                    "retained denial preserves the original owner cause"
                );
            } else {
                assert!(matches!(
                    result,
                    Ok(DiagnosticEvaluation::Completed {
                        value: Value::Boolean(true),
                        ..
                    })
                ));
                assert_eq!(actual, usage);
            }
        }
        for bound in [
            0,
            usage.work_units - 1,
            usage.work_units,
            usage.work_units + 1,
        ] {
            let (result, actual) = run(100_000_000, bound);
            assert!(actual.work_units <= bound);
            if bound < usage.work_units {
                assert!(
                    native_budget_failure(&result),
                    "work denial preserves the original owner cause"
                );
            } else {
                assert!(matches!(
                    result,
                    Ok(DiagnosticEvaluation::Completed {
                        value: Value::Boolean(true),
                        ..
                    })
                ));
                assert_eq!(actual, usage);
            }
        }
    });
}

#[trace("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_local_reference_and_origin_copies_use_the_request_retainer_before_clone() {
    with_fixture(|source, value, origins| {
        let protocol = source
            .checked()
            .protocol("Frames")
            .expect("actual protocol");
        let body = &protocol.obligations().captures()[0].initializer();
        let original_population = origins.population().expect("actual selected origin");
        let run = |retained, work| {
            // Actual admitted input ownership precedes each independent request.
            let input = value.clone();
            let input_origins = origins.clone();
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(
                retained,
                filament_exact::ScalarLimits {
                    work_units: work,
                    ..LIMITS
                },
                &request,
            );
            let mut producers = Producers::new(&owner);
            let result = (|| {
                let points = prepare_source_points(
                    source.checked(),
                    &[body],
                    &owner,
                    &mut producers,
                    SESSION,
                )?;
                let input = producers
                    .promote(Site::Over, Some(input), input_origins, &[])
                    .map_err(super::native::Stop::Projection)?;
                let observation = ObjectEnvironment::default();
                let native = Source {
                    evaluator: source,
                    keys: source
                        .checked()
                        .protocol_node_keys("Frames")
                        .expect("actual binders"),
                    observation: &observation,
                    session: SESSION,
                    identity: IdentityLimits::default(),
                    owner: &owner,
                };
                native
                    .evaluate_with_points(
                        body,
                        &[Binding::Produced(input)],
                        &mut producers,
                        &points,
                    )
                    .map_err(super::native::Stop::Source)
            })();
            if let Ok(DiagnosticEvaluation::Completed {
                value: Value::Reference(reference),
                origins,
            }) = &result
            {
                let Value::Reference(original) = &value else {
                    panic!("actual input reference")
                };
                assert_eq!(reference, original);
                assert_eq!(origins.population(), Some(original_population));
            }
            assert_eq!(request.tripped(), None);
            (result, owner.usage())
        };
        let (result, measured) = run(100_000_000, LIMITS.work_units);
        assert!(matches!(
            result,
            Ok(DiagnosticEvaluation::Completed {
                value: Value::Reference(_),
                ..
            })
        ));
        for retained in [
            0,
            measured.retained_bytes - 1,
            measured.retained_bytes,
            measured.retained_bytes + 1,
        ] {
            let (result, actual) = run(retained, LIMITS.work_units);
            if retained < measured.retained_bytes {
                assert!(native_budget_failure(&result));
                assert!(actual.retained_bytes <= retained);
            } else {
                assert!(matches!(
                    result,
                    Ok(DiagnosticEvaluation::Completed {
                        value: Value::Reference(_),
                        ..
                    })
                ));
                assert_eq!(actual, measured);
            }
        }
        for work in [
            0,
            measured.work_units - 1,
            measured.work_units,
            measured.work_units + 1,
        ] {
            let (result, actual) = run(100_000_000, work);
            if work < measured.work_units {
                assert!(native_budget_failure(&result));
                assert!(actual.work_units <= work);
            } else {
                assert!(matches!(
                    result,
                    Ok(DiagnosticEvaluation::Completed {
                        value: Value::Reference(_),
                        ..
                    })
                ));
                assert_eq!(actual, measured);
            }
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_clause_point_moves_across_later_true_and_is_discarded_after_native_false() {
    with_fixture(|source, value, origins| {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(100_000_000, LIMITS, &request);
        let mut producers = Producers::new(&owner);
        let protocol = source
            .checked()
            .protocol("Frames")
            .expect("actual protocol");
        let bodies: Vec<_> = protocol
            .obligations()
            .captures()
            .iter()
            .map(|entry| entry.initializer())
            .collect();
        let points =
            prepare_source_points(source.checked(), &bodies, &owner, &mut producers, SESSION)
                .unwrap_or_else(|_| panic!("the actual native point preparer"));
        let over = producers
            .promote(Site::Over, Some(value), origins, &[])
            .unwrap();
        let current = ObjectEnvironment::default();
        let native = Source {
            evaluator: source,
            keys: source
                .checked()
                .protocol_node_keys("Frames")
                .expect("actual binder identities"),
            observation: &current,
            session: SESSION,
            identity: IdentityLimits::default(),
            owner: &owner,
        };
        let missing = [
            Binding::Produced(over),
            Binding::Rejected,
            Binding::Unvisited,
        ];
        let original = native
            .evaluate_with_points(bodies[2], &missing, &mut producers, &points)
            .unwrap();
        assert!(matches!(
            &original,
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::ContextUnavailable(
                    DiagnosticContextUnavailable::DependencyUnvisited
                ),
                ..
            }
        ));
        let first = points
            .selected_index()
            .expect("the genuine missing local selected its row");
        let before = owner.usage();
        let selection = points.take_selection();
        assert_eq!(owner.usage(), before);
        assert_eq!(points.selected_index(), None);
        let later = native
            .evaluate_with_points(
                bodies[1],
                &[Binding::Produced(over)],
                &mut producers,
                &points,
            )
            .unwrap();
        let DiagnosticEvaluation::Completed { value, origins } = later else {
            panic!("the original later native clause is true");
        };
        assert!(matches!(&value, Value::Boolean(true)));
        assert_eq!(points.selected_index(), None);
        let before = owner.usage();
        selection.restore(&owner).unwrap();
        assert_eq!(
            owner.usage(),
            before,
            "restoring a native row does no new work/storage/refill"
        );
        assert_eq!(points.selected_index(), Some(first));
        assert!(matches!(
            original,
            DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::ContextUnavailable(
                    DiagnosticContextUnavailable::DependencyUnvisited
                ),
                ..
            }
        ));
        let selection = points.take_selection();
        let flag = producers
            .promote(
                Site::Capture(1),
                Some(value),
                origins,
                &[Binding::Produced(over)],
            )
            .unwrap();
        let false_frame = [
            Binding::Produced(over),
            Binding::Rejected,
            Binding::Produced(flag),
        ];
        let later = native
            .evaluate_with_points(bodies[2], &false_frame, &mut producers, &points)
            .unwrap();
        assert!(matches!(
            later,
            DiagnosticEvaluation::Completed {
                value: Value::Boolean(false),
                ..
            }
        ));
        drop(selection); // Original false dominates: never restore a suppressed native point.
        assert_eq!(points.selected_index(), None);
        assert!(
            owner.retain(100_000_000).is_err(),
            "a genuine later metadata charge fails under the same owner"
        );
        assert_eq!(
            points.selected_index(),
            None,
            "metadata cannot inherit a suppressed native Where"
        );
        assert_eq!(request.tripped(), None);
    });
}

fn native_budget_failure(
    result: &Result<
        DiagnosticEvaluation<fsl_semantics::model::object_environment::ReferenceOrigins>,
        super::native::Stop,
    >,
) -> bool {
    matches!(
        result,
        Err(super::native::Stop::Frame(DiagnosticFrameError::Budget(_)))
            | Err(super::native::Stop::Projection(
                super::admission::ProjectionStop::Owned(_)
            ))
            | Err(super::native::Stop::Source(
                super::source::SourceStop::Projection(super::admission::ProjectionStop::Owned(_))
            ))
            | Ok(DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::Budget(_) | DiagnosticStop::KernelAccounting { .. },
                ..
            })
    )
}

fn join_point_world() -> crate::simulation::sampled::world::World {
    use crate::simulation::sampled::world::{Model, World};
    World::with_profiles(
        &Model {
            package: "test/history-join-points",
            object: "Cell",
            population: "cells",
            key: "c",
            integers: Vec::new(),
            fields: Vec::new(),
            operations: Vec::new(),
            body: "function joined using e(complete: Boolean): Boolean pure { not complete }"
                .into(),
            initial: serde_json::json!({}),
        },
        &[("e", "filament.value.complete/v1")],
    )
}

#[trace("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_join_point_port_keeps_original_function_authority_and_native_boolean() {
    let world = join_point_world();
    let foreign = join_point_world();
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(100_000_000, LIMITS, &request);
    let mut producers = Producers::new(&owner);
    let function = world
        .package
        .checker_record()
        .function_identity("joined")
        .expect("actual checked function identity");
    producers
        .with_copy_inputs(|budget| budget.retain_node_input(&function))
        .unwrap_or_else(|_| panic!("same actual prepared function root"))
        .expect("original first owner preserved");
    let points = prepare_source_points(
        world.package.checked(),
        &[],
        &owner,
        &mut producers,
        SESSION,
    )
    .unwrap_or_else(|_| panic!("same original function point preparer"));
    for (argument, expected) in [(false, true), (true, false)] {
        let result = producers
            .with_copy_inputs(|budget| {
                world
                    .package
                    .evaluate_join_predicate_with_points_diagnostic(
                        &function,
                        vec![Value::Boolean(argument)],
                        (SESSION, IdentityLimits::default()),
                        &owner,
                        (&points, budget),
                    )
            })
            .unwrap_or_else(|_| panic!("same copy owner"))
            .expect("actual native join function");
        assert!(
            matches!(result, DiagnosticEvaluation::Completed { value: Value::Boolean(value), .. } if value == expected)
        );
        assert_eq!(
            points.selected_index(),
            None,
            "completed native Boolean leaves no stale point"
        );
    }
    let before = owner.usage();
    let result = producers
        .with_copy_inputs(|budget| {
            foreign
                .package
                .evaluate_join_predicate_with_points_diagnostic(
                    &function,
                    vec![Value::Boolean(false)],
                    (SESSION, IdentityLimits::default()),
                    &owner,
                    (&points, budget),
                )
        })
        .unwrap_or_else(|_| panic!("copy owner itself does not fail"));
    assert!(
        matches!(result, Err(DiagnosticFrameError::Fault(_))),
        "equal native identity does not authorize foreign graph points"
    );
    assert_eq!(owner.usage(), before);
    assert_eq!(points.selected_index(), None);
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_join_point_stop_preserves_actual_owner_boundary_and_detecting_row() {
    fn run(
        work: u64,
    ) -> (
        Result<
            DiagnosticEvaluation<fsl_semantics::model::object_environment::ReferenceOrigins>,
            super::native::Stop,
        >,
        fsl_foundation::budget::DiagnosticUsage,
        bool,
    ) {
        let world = join_point_world();
        let request = Cancel::new();
        let mut limits = LIMITS;
        limits.work_units = work;
        let owner = DiagnosticBudget::new(100_000_000, limits, &request);
        let mut producers = Producers::new(&owner);
        let function = world
            .package
            .checker_record()
            .function_identity("joined")
            .expect("actual function");
        producers
            .with_copy_inputs(|budget| budget.retain_node_input(&function))
            .unwrap_or_else(|_| panic!("measured prefix admits actual native function"))
            .expect("same original owner");
        let points = prepare_source_points(
            world.package.checked(),
            &[],
            &owner,
            &mut producers,
            SESSION,
        )
        .unwrap_or_else(|_| panic!("measured prefix admits actual points"));
        let result = producers
            .with_copy_inputs(|budget| {
                world
                    .package
                    .evaluate_join_predicate_with_points_diagnostic(
                        &function,
                        vec![Value::Boolean(false)],
                        (SESSION, IdentityLimits::default()),
                        &owner,
                        (&points, budget),
                    )
            })
            .map_err(super::native::Stop::Projection)
            .and_then(|result| result.map_err(super::native::Stop::Frame));
        let selected = points.selected_index().is_some();
        (result, owner.usage(), selected)
    }
    let (result, measured, selected) = run(1_000_000);
    assert!(matches!(
        result,
        Ok(DiagnosticEvaluation::Completed {
            value: Value::Boolean(true),
            ..
        })
    ));
    assert!(!selected);
    for work in [measured.work_units, measured.work_units + 1] {
        let (result, usage, selected) = run(work);
        assert!(matches!(
            result,
            Ok(DiagnosticEvaluation::Completed {
                value: Value::Boolean(true),
                ..
            })
        ));
        assert_eq!(usage, measured);
        assert!(!selected);
    }
    let (result, _, selected) = run(measured.work_units - 1);
    assert!(
        matches!(
            result,
            Ok(DiagnosticEvaluation::Stopped { .. })
                | Err(super::native::Stop::Projection(
                    super::admission::ProjectionStop::Owned(_)
                ))
        ),
        "actual late native work refusal preserves its original owned result"
    );
    assert!(
        selected,
        "the actual detecting native VM row survives its first stop"
    );
}

#[trace("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_family_result_moves_original_cause_and_prepared_point_past_late_cancellation() {
    use crate::simulation::sampled::world::{Model, World};
    let world = World::with_profiles(
        &Model {
            package: "test/history-family-move",
            object: "Cell",
            population: "cells",
            key: "c",
            integers: Vec::new(),
            fields: Vec::new(),
            operations: Vec::new(),
            body: r#"
function refers using vp(): Boolean pure { protocol Named }
protocol Named using p over (c: M::Cell) on origin {
  role R on M::Cell;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#
            .into(),
            initial: serde_json::json!({}),
        },
        &[
            ("vp", "filament.value.complete/v1"),
            ("p", "filament.protocol.finite-global/v1"),
        ],
    );
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(100_000_000, LIMITS, &request);
    let mut producers = Producers::new(&owner);
    let function = world
        .package
        .checker_record()
        .function_identity("refers")
        .expect("actual original function");
    producers
        .with_copy_inputs(|budget| budget.retain_node_input(&function))
        .unwrap_or_else(|_| panic!("actual source metadata retained"))
        .expect("same constructor owner");
    let points = prepare_source_points(
        world.package.checked(),
        &[],
        &owner,
        &mut producers,
        SESSION,
    )
    .unwrap_or_else(|_| panic!("actual original family source points"));
    let result = producers
        .with_copy_inputs(|budget| {
            world
                .package
                .evaluate_join_predicate_with_points_diagnostic(
                    &function,
                    Vec::new(),
                    (SESSION, IdentityLimits::default()),
                    &owner,
                    (&points, budget),
                )
        })
        .unwrap_or_else(|_| panic!("same actual construction owner"))
        .expect("actual native family result is a value-category result, not a frame fault");
    let selected = points.selected_index();
    assert!(selected.is_some());
    let before = owner.usage();
    owner.cancel(filament_exact::CancelCause::Deadline);
    assert!(owner
        .charge(
            filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                .work(filament_exact::Integer::one())
        )
        .is_err());
    let DiagnosticEvaluation::FamilyRefused {
        cause,
        location,
        locus: _,
    } = result
    else {
        panic!("the original family box must not become a materialized DiagnosticStop map");
    };
    assert_eq!(cause.catalog_code().code(), "unknown_required_feature");
    assert_eq!(cause.catalog_code().cause(), "unsupported-feature");
    assert!(location.is_some(), "same genuine native detecting position");
    assert_eq!(owner.usage(), before);
    assert_eq!(points.selected_index(), selected);
    // OUTSIDE native finalization/measurement: characterize the unchanged
    // original public SDK payload. The production finalizer never calls it.
    let fields = cause
        .catalog_fields()
        .expect("original family catalog payload");
    assert_eq!(
        fields.get("construct").map(String::as_str),
        Some("protocol")
    );
}

#[trace(
    "FR-226-AC-9",
    "FR-226-AC-13",
    "FR-226-AC-16",
    "FR-093-AC-59",
    "FSpec-FR-145-AC-15"
)]
#[test]
fn original_unavailable_sequence_incomplete_keeps_native_index_and_source_point() {
    const CHARACTERIZATION_WORK: u64 = 1 << 30;
    let missing_indices = [0, 1, 3];
    let measured =
        unavailable_sequence_request(CHARACTERIZATION_WORK, &missing_indices, false, None, false);
    assert_eq!(measured.len(), missing_indices.len());
    for (&missing, &work_units) in missing_indices.iter().zip(&measured) {
        assert_eq!(
            unavailable_sequence_request(work_units, &[missing], false, None, true),
            [work_units],
            "point preparation completes at its measured cumulative work"
        );
        unavailable_sequence_request(work_units - 1, &[missing], true, None, true);
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn unavailable_sequence_point_preparation_keeps_exact_work_refusal_prefix() {
    for work in [1_000_000, 1_318_433] {
        unavailable_sequence_request(work, &[0], true, Some((946_470, 371_964)), true);
    }
}

fn unavailable_sequence_request(
    work_units: u64,
    missing_indices: &[usize],
    expect_preparation_refusal: bool,
    expected_refusal: Option<(u64, u64)>,
    prepare_only: bool,
) -> Vec<u64> {
    use crate::simulation::sampled::world::{Model, World};
    use filament_exact::{CardinalityBound, CollectionKind, CollectionType, ValueType};
    let world = World::with_profiles(
        &Model {
            package: "test/history-native-incomplete",
            object: "Cell",
            population: "cells",
            key: "c",
            integers: Vec::new(),
            fields: Vec::new(),
            operations: Vec::new(),
            body: "function missing using e(s: Sequence<Boolean>[0, 4]): Boolean pure { size(removeOne(s, true)) > 0 }".into(),
            initial: serde_json::json!({}),
        },
        &[("e", "filament.value.complete/v1")],
    );
    let mut completed_work = Vec::new();
    for &missing in missing_indices {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(
            100_000_000,
            filament_exact::ScalarLimits {
                work_units,
                ..LIMITS
            },
            &request,
        );
        let mut producers = Producers::new(&owner);
        let mut members = vec![Value::Boolean(false); missing];
        members.push(Value::UnavailableSequenceOccurrence);
        // Native trusted source fixture: exact sequence order is preserved,
        // including its explicit unavailable occurrence. This is not a raw
        // package decoder, inferred P or alternate collection engine.
        let argument = filament_exact::from_admitted(
            CollectionType::new(
                CollectionKind::Sequence,
                ValueType::Boolean,
                Some(CardinalityBound::new(0, 4).expect("original declared bound")),
            ),
            members,
        );
        let produced = producers
            .promote(Site::Over, Some(argument), Default::default(), &[])
            .unwrap_or_else(|_| panic!("actual source datum retained by original owner"));
        let (Some(argument), _) = producers
            .frame_value(produced)
            .unwrap_or_else(|_| panic!("original native copy admission"))
            .expect("actual producer")
        else {
            panic!("native sequence argument retained")
        };
        let function = world
            .package
            .checker_record()
            .function_identity("missing")
            .expect("actual checked source function");
        producers
            .with_copy_inputs(|budget| budget.retain_node_input(&function))
            .unwrap_or_else(|_| panic!("native function retention"))
            .expect("same actual owner");
        let prepared = prepare_source_points(
            world.package.checked(),
            &[],
            &owner,
            &mut producers,
            SESSION,
        );
        if expect_preparation_refusal {
            let Err(super::native::Stop::Projection(super::admission::ProjectionStop::Owned(
                fsl_foundation::budget::BudgetStop::Accounting(original),
            ))) = prepared
            else {
                panic!("the original finite preparation refuses at its exact native work prefix");
            };
            assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
            assert_eq!(original.limit, work_units);
            assert_eq!(original.consumed, owner.usage().work_units);
            assert!(original.next_charge > filament_exact::Integer::zero());
            if let Some((consumed, next_charge)) = expected_refusal {
                assert_eq!(
                    original.consumed, consumed,
                    "original typed refusal: {original:?}"
                );
                assert_eq!(
                    original.next_charge,
                    filament_exact::Integer::from(next_charge),
                    "original typed refusal: {original:?}"
                );
            }
            assert_eq!(
                original.charge_point,
                filament_exact::ChargePoint::GraphEdge
            );
            continue;
        }
        let points = prepared.unwrap_or_else(|stop| match stop {
            super::native::Stop::Frame(original) => {
                panic!("original point frame refusal: {original:?}")
            }
            super::native::Stop::Projection(original) => {
                panic!("original point projection refusal: {original:?}")
            }
            super::native::Stop::Expansion(original) => {
                panic!("original point expansion refusal: {original:?}")
            }
            _ => panic!("unexpected original point preparation stop category"),
        });
        let preparation_work = owner.usage().work_units;
        if prepare_only {
            completed_work.push(preparation_work);
            continue;
        }
        let result = producers
            .with_copy_inputs(|budget| {
                world
                    .package
                    .evaluate_join_predicate_with_points_diagnostic(
                        &function,
                        vec![argument],
                        (SESSION, IdentityLimits::default()),
                        &owner,
                        (&points, budget),
                    )
            })
            .unwrap_or_else(|_| panic!("same native copy owner"))
            .expect("semantic incomplete is not a frame fault");
        let selected = points.selected_index();
        let before = owner.usage();
        owner.cancel(filament_exact::CancelCause::Deadline);
        let DiagnosticEvaluation::FamilyIncomplete {
            cause,
            location,
            locus,
        } = result
        else {
            panic!("native unavailable sequence must remain FamilyIncomplete, never kernel accounting/refusal")
        };
        assert_eq!(cause.occurrence_index(), Some(missing));
        assert_eq!(cause.catalog_code().code(), "unavailable_observation");
        assert_eq!(cause.catalog_code().cause(), "missing-required-valuation");
        // The owner is already cancelled. The standalone probe therefore
        // records the provider's fixed work admission and preserves that
        // typed refusal before its allocation-free `None` projection.
        let mut field_requests = Vec::new();
        let fields = filament_semantic_value::catalog::projection::incomplete_fields_with_funding(
            cause.as_ref(),
            &mut |request| {
                field_requests.push(request);
                Err::<(), ()>(())
            },
        );
        assert_eq!(
            fields,
            Err(filament_exact::ValueFundingError::Policy(())),
            "cancelled post-stop field projection preserves the owner refusal"
        );
        assert_eq!(
            field_requests,
            [filament_exact::ValueFundingRequest::Work { units: 1 }],
            "the concrete no-field cause requests only its fixed projection work"
        );
        assert!(location.is_some(), "actual enclosing source task location");
        assert!(locus.is_some(), "actual prepared native source occurrence");
        assert!(selected.is_some());
        assert_eq!(points.selected_index(), selected);
        assert_eq!(
            owner.usage(),
            before,
            "no post-stop native record projection or recharge"
        );
        completed_work.push(preparation_work);
    }
    completed_work
}
