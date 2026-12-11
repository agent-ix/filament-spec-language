// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual checked nonempty formed rows and original diagnostic join caller.
//! Fixture admission and the ordinary datum oracle are outside measurement.

use filament_eval::FamilyOutcome;
use filament_exact::{Cancel, CancelCause, Meter, Outcome, Value};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::quantity::UnitScope;
use fsl_foundation::budget::{admit_value_funding_request, DiagnosticBudget, DiagnosticUsage};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_semantics::model::object_environment::ReferenceOrigins;
use ix_trace_rs::trace;

use super::native::Stop;
use super::point_preparation::prepare_source_points;
use super::producer::Producers;
use super::source_tests::{LIMITS, SESSION};
use crate::simulation::model::ModelEvaluator;
use crate::simulation::sampled::world::{Model, World};

fn fixture() -> World {
    World::with_profiles(
        &Model {
            package: "test/native-formed-seed",
            object: "Cell",
            population: "cells",
            key: "c",
            integers: Vec::new(),
            fields: Vec::new(),
            operations: Vec::new(),
            body: r#"
dimension Length;
unit m : Length = rational(1, 1);
function seeded using e(): Boolean pure {
  2 m * 2 m = 2 m * 2 m
}
"#
            .to_owned(),
            initial: serde_json::json!({}),
        },
        &[("e", "filament.value.complete/v1")],
    )
}

fn run(
    world: &World,
    retained: u64,
    work: u64,
    cancelled: bool,
) -> (
    Result<DiagnosticEvaluation<ReferenceOrigins>, Stop>,
    DiagnosticUsage,
) {
    let mut limits = LIMITS;
    limits.work_units = work;
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(retained, limits, &request);
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let mut producers = Producers::new(&owner);
    let function = world
        .package
        .checker_record()
        .function_identity("seeded")
        .expect("checked function");
    let result = (|| {
        let points = prepare_source_points(
            world.package.checked(),
            &[],
            &owner,
            &mut producers,
            SESSION,
        )?;
        producers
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
            .map_err(Stop::Projection)?
            .map_err(Stop::Frame)
    })();
    let prefix = owner.usage();
    owner.cancel(CancelCause::Deadline);
    assert_eq!(
        owner.usage(),
        prefix,
        "late cancellation does not mutate the admitted prefix"
    );
    assert_eq!(
        request.tripped(),
        None,
        "diagnostics do not cancel the verdict owner"
    );
    (result, prefix)
}

fn completed(result: &Result<DiagnosticEvaluation<ReferenceOrigins>, Stop>) -> bool {
    matches!(
        result,
        Ok(DiagnosticEvaluation::Completed {
            value: Value::Boolean(true),
            ..
        })
    )
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_join_seeds_nonempty_checked_units_under_actual_request_bounds() {
    let world = fixture();
    let function = world
        .package
        .checker_record()
        .function_identity("seeded")
        .expect("checked function");
    let state = world
        .package
        .checked()
        .functions()
        .function_by_identity(&function)
        .expect("original function");
    assert!(
        !state.formed_units().units().is_empty(),
        "this is a genuine nonempty native seed"
    );
    let ordinary = crate::value::evaluate_join_predicate(
        &world.package,
        &function,
        Vec::new(),
        &mut Meter::new(LIMITS),
    )
    .expect("original ordinary datum oracle");
    assert!(matches!(
        ordinary.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ));
    let (actual, usage) = run(&world, 100_000_000, LIMITS.work_units, false);
    assert!(
        completed(&actual),
        "actual source join must complete after its native seed"
    );
    for grant in [
        0,
        usage.retained_bytes.saturating_sub(1),
        usage.retained_bytes,
        usage.retained_bytes + 1,
    ] {
        let (actual, prefix) = run(&world, grant, LIMITS.work_units, false);
        assert_eq!(
            completed(&actual),
            grant >= usage.retained_bytes,
            "whole native caller retained bound {grant}"
        );
        assert!(prefix.retained_bytes <= grant);
        if grant >= usage.retained_bytes {
            assert_eq!(prefix, usage);
        }
    }
    for grant in [
        0,
        usage.work_units.saturating_sub(1),
        usage.work_units,
        usage.work_units + 1,
    ] {
        let (actual, prefix) = run(&world, 100_000_000, grant, false);
        assert_eq!(
            completed(&actual),
            grant >= usage.work_units,
            "whole native caller work bound {grant}"
        );
        assert!(prefix.work_units <= grant);
        if grant >= usage.work_units {
            assert_eq!(prefix, usage);
        }
    }
    let (actual, prefix) = run(&world, 100_000_000, LIMITS.work_units, true);
    assert!(!completed(&actual));
    assert_eq!(prefix.retained_bytes, 0);
    assert_eq!(prefix.work_units, 0);
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_borrowed_seed_preserves_original_units_and_real_owner_prefix() {
    let world = fixture();
    let identity = world
        .package
        .checker_record()
        .function_identity("seeded")
        .expect("checked function identity");
    let function = world
        .package
        .checked()
        .functions()
        .function_by_identity(&identity)
        .expect("checked function");
    let formed = function.formed_units();
    assert!(!formed.units().is_empty());
    let attempt = |retained, work| {
        let mut limits = LIMITS;
        limits.work_units = work;
        let owner = DiagnosticBudget::new(retained, limits, &Cancel::new());
        let mut producers = Producers::new(&owner);
        let result = producers.with_copy_inputs(|budget| {
            UnitScope::new(world.package.checked().scope().types().units()).seed_with_funding(
                formed.units(),
                &mut |request| {
                    admit_value_funding_request(
                        request,
                        budget,
                        &mut || filament_exact::ReservationDenied,
                        &mut || {
                            panic!("native formed seed uses representable initialization counts")
                        },
                    )
                },
            )
        });
        match result {
            Ok(Ok(scope)) => {
                for row in formed.units() {
                    let id = row.id();
                    assert_eq!(
                        scope.get(id),
                        Some(row.unit()),
                        "same original native row identity and data"
                    );
                }
                (true, owner.usage())
            }
            Err(stop) => {
                assert!(matches!(stop, super::admission::ProjectionStop::Owned(_)));
                let prefix = owner.usage();
                owner.cancel(CancelCause::Deadline);
                assert_eq!(owner.usage(), prefix);
                (false, prefix)
            }
            Ok(Err(error)) => panic!("unexpected native physical seed error: {error:?}"),
        }
    };
    let (success, usage) = attempt(100_000_000, LIMITS.work_units);
    assert!(success);
    assert!(usage.work_units > 0);
    assert!(usage.retained_bytes > 0);
    for grant in [
        0,
        usage.retained_bytes - 1,
        usage.retained_bytes,
        usage.retained_bytes + 1,
    ] {
        let (success, prefix) = attempt(grant, LIMITS.work_units);
        assert_eq!(success, grant >= usage.retained_bytes);
        assert!(prefix.retained_bytes <= grant);
    }
    for grant in [
        0,
        usage.work_units - 1,
        usage.work_units,
        usage.work_units + 1,
    ] {
        let (success, prefix) = attempt(100_000_000, grant);
        assert_eq!(success, grant >= usage.work_units);
        assert!(prefix.work_units <= grant);
    }
}
