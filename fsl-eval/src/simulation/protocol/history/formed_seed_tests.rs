// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual checked nonempty formed rows and original diagnostic join caller.
//! Fixture admission and the ordinary datum oracle are outside measurement.

use filament_eval::FamilyOutcome;
use filament_exact::{Cancel, CancelCause, Outcome, PhysicalStop, Stop as KernelStop, Value};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::quantity::UnitScope;
use fsl_foundation::budget::{DiagnosticBudget, DiagnosticUsage};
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
    cancelled: bool,
) -> (
    Result<DiagnosticEvaluation<ReferenceOrigins>, Stop>,
    DiagnosticUsage,
) {
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(retained, LIMITS, &request);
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
        world
            .package
            .evaluate_join_predicate_with_points_diagnostic(
                &function,
                Vec::new(),
                (
                    &mut super::admission::diagnostic_context(&owner),
                    SESSION,
                    IdentityLimits::default(),
                ),
                &owner,
                &points,
            )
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
    let ordinary = crate::simulation::test_route::with_ctx(|ctx| {
        crate::value::evaluate_join_predicate(&world.package, &function, Vec::new(), ctx)
    })
    .expect("original ordinary datum oracle");
    assert!(matches!(
        ordinary.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ));
    let (actual, usage) = run(&world, 100_000_000, false);
    assert!(
        completed(&actual),
        "actual source join must complete after its native seed"
    );
    // The least retained grant the whole caller completes under.
    let (mut low, mut high) = (0, 100_000_000);
    while low < high {
        let middle = low + (high - low) / 2;
        if completed(&run(&world, middle, false).0) {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    assert!(low > 0);
    let (actual, prefix) = run(&world, low - 1, false);
    assert!(!completed(&actual), "one byte below the least grant refuses");
    assert!(prefix.retained_bytes < low);
    let (actual, prefix) = run(&world, low, false);
    assert!(completed(&actual), "the least grant admits");
    assert_eq!(prefix, usage);
    let (actual, prefix) = run(&world, 100_000_000, true);
    assert!(!completed(&actual));
    assert_eq!(prefix.retained_bytes, 0);
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_seed_preserves_original_units_at_the_exact_workspace_bound() {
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
    let attempt = |retained, cancelled| {
        let owner = DiagnosticBudget::new(retained, LIMITS, &Cancel::new());
        if cancelled {
            owner.cancel(CancelCause::Requested);
        }
        let seeded = UnitScope::new(world.package.checked().scope().types().units()).seed(
            formed.units(),
            owner.bounds(),
            owner.workspace(),
        );
        if let Ok(scope) = &seeded {
            for row in formed.units() {
                assert_eq!(
                    scope.get(row.id()),
                    Some(row.unit()),
                    "same original native row identity and data"
                );
            }
        }
        seeded.map(|_| ())
    };
    assert!(attempt(100_000_000, false).is_ok());
    // The least workspace grant the seed completes under.
    let (mut low, mut high) = (0, 100_000_000);
    while low < high {
        let middle = low + (high - low) / 2;
        if attempt(middle, false).is_ok() {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    assert!(low > 0, "a nonempty seed holds workspace bytes");
    assert!(matches!(
        attempt(low - 1, false),
        Err(KernelStop::Physical(PhysicalStop::WorkspaceLimit { bound, .. })) if bound == low - 1
    ));
    assert!(attempt(low, false).is_ok());
    assert_eq!(
        attempt(100_000_000, true),
        Err(KernelStop::Cancelled {
            cause: CancelCause::Requested
        })
    );
}
