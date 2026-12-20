// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private diagnostic calls keep the native value and the ordinary loss log.
//! Checked fixture preparation is outside this component's limits.

use super::*;
use crate::context::StorageSettings;
use crate::simulation::test_world::{Model, World as Fixture};
use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use ix_trace_rs::trace;

/// The shared fixture limits, never cancelled.
fn fixture_bounds() -> Bounds {
    Bounds::new(crate::test_support::value_limits(), Cancel::new())
}

/// A route context over `bounds` with generous storage.
fn fixture_context(bounds: &Bounds) -> EvalContext<'_> {
    EvalContext::route_root(
        bounds,
        StorageLimits {
            pending_bytes: 1 << 20,
            builder_bytes: 1 << 20,
        },
        StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    )
}

fn decimal_loss_fixture() -> Fixture {
    Fixture::with_profiles(
        &Model {
            package: "test/private-diagnostic-decimal-loss",
            object: "Cell",
            population: "cells",
            key: "c",
            integers: Vec::new(),
            fields: Vec::new(),
            operations: Vec::new(),
            body: r#"
protocol Frames using p over (c: M::Cell) on origin {
  capture rounded: Decimal[0, 100; 2, 2; nearest-even] =
    let ratio: Rational[2, 2; 3, 3] = rational(2, 3) in
      convert<Decimal[0, 100; 2, 2; nearest-even]>(ratio);
  role CellActor on M::Cell;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#
            .to_owned(),
            initial: serde_json::json!({}),
        },
        &[("p", "filament.protocol.finite-global/v1")],
    )
}

/// This is the original VM's data/log policy, not full funded scalar H coverage.
#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn private_diagnostic_decimal_keeps_native_value_and_ordinary_loss_log() {
    let fixture = decimal_loss_fixture();
    let package = &fixture.package;
    let body = &package
        .checked()
        .protocol("Frames")
        .unwrap()
        .obligations()
        .captures()[0]
        .initializer();
    let objects = ObjectEnvironment::default();
    let reads = std::collections::BTreeMap::new();
    let bounds = fixture_bounds();
    let mut ordinary_ctx = fixture_context(&bounds);
    let ordinary = super::super::evaluate_protocol_slot(
        package,
        body,
        vec![None],
        &objects,
        &mut ordinary_ctx,
    )
    .expect("the original decimal capture evaluates");
    assert!(matches!(
        ordinary.losses.as_slice(),
        [LocatedLoss {
            loss: ValueLoss::Decimal(_),
            ..
        }]
    ));
    let FamilyOutcome::Evaluated(Outcome::Completed(expected)) = &ordinary.outcome else {
        panic!("the genuine rounded capture completes");
    };
    let mut diagnostic_ctx = fixture_context(&bounds);
    let result = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        &objects,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        &mut diagnostic_ctx,
        package.checked().dispatch_tables(),
    )
    .run_protocol_frame_diagnostic(
        body.root(),
        (0..body.frame_slots(1)).map(|_| None).collect(),
        std::collections::BTreeMap::new(),
    )
    .expect("same original VM and private result boundary");
    let DiagnosticEvaluation::Completed { value, .. } = result else {
        panic!("the same private decimal result completes");
    };
    assert!(matches!(
        (&value, expected),
        (Value::Decimal(_), Value::Decimal(_))
    ));
    assert_eq!(
        filament_exact::compare_keys(&value, expected, &bounds, ordinary_ctx.builder())
            .expect("the finite fixture comparison admits"),
        Some(std::cmp::Ordering::Equal)
    );
    assert_eq!(
        ordinary.losses.len(),
        1,
        "ordinary output still owns its loss"
    );
}

/// The supplied copy closure invokes the real bounded native loss copy; it is not a copier adapter.
#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn a_disabled_private_loss_log_does_not_call_the_native_loss_copy() {
    let fixture = decimal_loss_fixture();
    let package = &fixture.package;
    let body = &package
        .checked()
        .protocol("Frames")
        .unwrap()
        .obligations()
        .captures()[0]
        .initializer();
    let objects = ObjectEnvironment::default();
    let reads = std::collections::BTreeMap::new();
    let bounds = fixture_bounds();
    let ordinary = super::super::evaluate_protocol_slot(
        package,
        body,
        vec![None],
        &objects,
        &mut fixture_context(&bounds),
    )
    .expect("actual kernel loss, not reconstructed loss data");
    let [LocatedLoss {
        loss: ValueLoss::Decimal(loss),
        ..
    }] = ordinary.losses.as_slice()
    else {
        panic!("the authentic decimal conversion retains one original loss");
    };
    let node = body.root();
    let copied = std::cell::Cell::new(0);
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 20);
    let mut ctx = fixture_context(&bounds);
    let mut machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        &objects,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        &mut ctx,
        package.checked().dispatch_tables(),
    );
    machine
        .record(node, || {
            copied.set(copied.get() + 1);
            ValueLoss::Decimal(
                loss.checked_copy(&bounds, &storage)
                    .expect("the fixture loss copies"),
            )
        })
        .unwrap_or_else(|_| panic!("the actual source site is located"));
    assert_eq!(copied.get(), 1);
    let logged = machine.losses.as_ref().expect("ordinary original log");
    assert_eq!(logged.len(), 1);
    assert_eq!(
        &logged[0].location,
        NodeSource::location(node).expect("actual source point")
    );
    machine.losses = None;
    machine
        .record(node, || {
            copied.set(copied.get() + 1);
            ValueLoss::Decimal(
                loss.checked_copy(&bounds, &storage)
                    .expect("the fixture loss copies"),
            )
        })
        .unwrap_or_else(|_| panic!("diagnostics still validate the actual source site"));
    assert_eq!(copied.get(), 1, "no discarded decimal loss copy is made");
    assert!(machine.losses.is_none());
}
