// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private diagnostic calls return no binder log; ordinary capture stays
//! independent. Checked fixture preparation is outside this component budget.

use super::*;
use crate::simulation::test_world::{Model, World as Fixture};
use filament_exact::{Cancel, CancelCause};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticStop};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use ix_trace_rs::trace;

#[trace("FR-226-AC-13", "FR-226-AC-16", "FR-520-AC-11")]
#[test]
fn private_diagnostic_return_keeps_data_first_stop_and_caller_capture_boundary() {
    let fixture = Fixture::with_profiles(
        &Model {
            package: "test/private-diagnostic-log",
            object: "Cell",
            population: "cells",
            key: "c",
            integers: Vec::new(),
            fields: Vec::new(),
            operations: Vec::new(),
            body: r#"
protocol Frames using p over (c: M::Cell) on origin {
  capture ready: Boolean = true;
  role CellActor on M::Cell;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#
            .to_owned(),
            initial: serde_json::json!({}),
        },
        &[("p", "filament.protocol.finite-global/v1")],
    );
    let package = &fixture.package;
    let protocol = package
        .checked()
        .protocol("Frames")
        .expect("real checked protocol");
    let body = &protocol.obligations().captures()[0].initializer();
    let keys = package
        .checked()
        .protocol_node_keys("Frames")
        .expect("native source keys");
    let binder = keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "c")
        .expect("actual root-frame identity");
    let limits = fixture
        .request_input(
            crate::simulation::model::ModelCheckInput::source(package),
            100,
        )
        .limits
        .meter;
    // This checked literal reads no argument and creates no copied input
    // Value/type/node payload. It isolates the private log/annotation choice.
    let expected = super::super::evaluate_protocol_slot(
        package,
        body,
        vec![None],
        &ObjectEnvironment::default(),
        &mut Meter::new(limits),
    )
    .expect("ordinary original loop oracle");
    assert!(matches!(
        expected.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ));
    for capture in [false, true] {
        for grant in [0, 1_000_000] {
            let owner = DiagnosticBudget::new(grant, limits, &Cancel::new());
            let objects = ObjectEnvironment::default();
            let reads = std::collections::BTreeMap::new();
            let frame_binders = std::collections::BTreeMap::from([(0, binder.node().clone())]);
            let result = owner.with_invocation_meter(|meter| {
                if capture {
                    meter.enable_charge_accounting();
                }
                let stopped = std::cell::RefCell::new(None);
                let mut allocation = super::super::diagnostic::Allocation {
                    owner: &owner,
                    stopped: &stopped,
                };
                let denied = || super::super::diagnostic::allocation_stop(&stopped);
                let work = |units| super::super::diagnostic::work(&owner, units);
                let storage = |bytes| super::super::diagnostic::storage(&owner, bytes);
                let machine = Machine::with_pre(
                    package.checked().scope(),
                    package.checked(),
                    Some(package.clock_declaration_table()),
                    &objects,
                    PreObservation { pre_objects: None, reads: Some(&reads) },
                    meter,
                    package.checked().dispatch_tables(),
                )
                .with_diagnostic_allocation(
                    &mut allocation,
                    &denied,
                    &work,
                    &storage,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                );
                let result = machine
                    .run_protocol_frame_diagnostic(
                        body.root(),
                        vec![None],
                        std::collections::BTreeMap::new(),
                        frame_binders,
                    )
                    .expect("same native diagnostic loop and direct original result");
                let interval = meter.take_charge_accounting();
                assert_eq!(
                    interval.is_some(),
                    capture,
                    "caller capture state is unchanged"
                );
                if let Some(interval) = interval {
                    for kind in filament_exact::LimitKind::ALL {
                        assert_eq!(
                            interval.amount(kind),
                            0,
                            "private call interval is drained as before"
                        );
                    }
                }
                result
            });
            owner.cancel(CancelCause::Requested);
            if grant == 0 {
                assert!(
                    matches!(
                        result,
                        DiagnosticEvaluation::Stopped {
                            cause: DiagnosticStop::Budget(BudgetStop::Limit(_)),
                            ..
                        }
                    ),
                    "the first actual storage denial survives later cancellation"
                );
                assert_eq!(owner.usage().retained_bytes, 0);
            } else {
                assert!(matches!(
                    result,
                    DiagnosticEvaluation::Completed {
                        value: Value::Boolean(true),
                        ..
                    }
                ));
            }
        }
    }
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
    let limits = fixture
        .request_input(
            crate::simulation::model::ModelCheckInput::source(package),
            100,
        )
        .limits
        .meter;
    let mut ordinary_meter = Meter::new(limits);
    let ordinary = super::super::evaluate_protocol_slot(
        package,
        body,
        vec![None],
        &objects,
        &mut ordinary_meter,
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
    let mut diagnostic_meter = Meter::new(limits);
    let result = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        &objects,
        PreObservation { pre_objects: None, reads: Some(&reads) },
        &mut diagnostic_meter,
        package.checked().dispatch_tables(),
    )
    .run_protocol_frame_diagnostic(
        body.root(),
        vec![None; body.frame_slots(1)],
        std::collections::BTreeMap::new(),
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
    {
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 1_000_000,
                output_bytes: 1_000_000,
            },
        );
        assert_eq!(
            filament_exact::compare_keys_with_funding(&value, expected, &mut |request| owner
                .admit_value_funding(request))
            .expect("the finite fixture comparison admits"),
            Some(std::cmp::Ordering::Equal)
        );
    }
    assert_eq!(
        diagnostic_meter.admitted_charges(),
        ordinary_meter.admitted_charges()
    );
    assert_eq!(
        ordinary.losses.len(),
        1,
        "ordinary output still owns its loss"
    );
}

/// The supplied copy closure invokes the real native loss Clone; it is not a copier adapter.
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
    let limits = fixture
        .request_input(
            crate::simulation::model::ModelCheckInput::source(package),
            100,
        )
        .limits
        .meter;
    let ordinary = super::super::evaluate_protocol_slot(
        package,
        body,
        vec![None],
        &objects,
        &mut Meter::new(limits),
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
    let mut meter = Meter::new(limits);
    let mut machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        &objects,
        PreObservation { pre_objects: None, reads: Some(&reads) },
        &mut meter,
        package.checked().dispatch_tables(),
    );
    machine
        .record(node, || {
            copied.set(copied.get() + 1);
            ValueLoss::Decimal(loss.clone())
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
            ValueLoss::Decimal(loss.clone())
        })
        .unwrap_or_else(|_| panic!("diagnostics still validate the actual source site"));
    assert_eq!(copied.get(), 1, "no discarded decimal loss copy is made");
    assert!(machine.losses.is_none());
}
