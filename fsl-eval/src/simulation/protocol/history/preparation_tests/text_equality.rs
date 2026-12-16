// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare a paid capture with its original projection and caller budget.

use super::super::{admission::ProjectionStop, source_tests, values::ValueConstructionStop};
use super::{assert_same_product, attempt, with_bare, Attempt, LIMITS};
use filament_eval::FamilyOutcome;
use filament_exact::{CancelCause, Integer, LimitKind, Meter, Outcome, Value};
use fsl_foundation::budget::BudgetStop;
use fsl_package::{BareWorld, ProtocolSlotDescriptor, ReaderProtocolProjection};
use ix_trace_rs::trace;

const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
function same using v(x: Text[0, 8; nfc]): Boolean pure { x = Text("é") }
function different using v(x: Text[0, 8; binary-utf8]): Boolean pure { x != Text("é") }
protocol Frames using p over (c: M::ConfigVersion) on origin {
  capture normalized: Boolean = same(Text("e\u0301"));
  capture distinct: Boolean = different(Text("é"));
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}"#;

fn boolean(world: &BareWorld, projection: &ReaderProtocolProjection) -> bool {
    let evaluation = crate::value::evaluate_bare_expression(
        world,
        projection,
        vec![None; projection.frame_slots()],
        &mut Meter::new(LIMITS),
    )
    .expect("evaluate the closed capture");
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) => value,
        other => panic!("expected completed Boolean, got {other:?}"),
    }
}

fn denial(paid: &Attempt) -> &BudgetStop {
    assert!(paid.product.is_none());
    let Err(ValueConstructionStop::Projection(ProjectionStop::Owned(stop))) = &paid.original else {
        panic!(
            "expected the original owner's denial, got {:?}",
            paid.original
        );
    };
    stop
}

#[trace("FR-226-AC-13", "FR-940-AC-86")]
#[test]
fn paid_text_equality_retains_the_first_denial_and_cancellation() {
    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("selected model");
    source_tests::with_source(SOURCE, &models, |source, _| {
        with_bare(source, &models, |bare, world, _| {
            for (capture, expected) in [(0, true), (1, false)] {
                let descriptor = ProtocolSlotDescriptor::new(
                    source
                        .checked()
                        .protocol_node_keys("Frames")
                        .unwrap()
                        .clause()
                        .unwrap()
                        .clone(),
                    "captures".to_owned(),
                    Some(capture),
                );
                let slot = bare.select_protocol_slot(&descriptor).expect("capture");
                let ordinary = bare
                    .project_protocol_slot(&slot)
                    .expect("ordinary projection");
                assert_eq!(boolean(world, &ordinary), expected);
                let run =
                    |bytes, work, cancel| attempt(bare, world, &descriptor, bytes, work, cancel);
                let full = run(100_000_000, 1_000_000_000, None);
                assert_same_product(&full, &slot, &ordinary);
                let bytes = full.usage.retained_bytes;
                let work = full.usage.work_units;
                assert!(bytes > 0 && work > 0);
                let exact = run(bytes, work, None);
                assert_same_product(&exact, &slot, &ordinary);
                assert_eq!(exact.usage, full.usage);
                assert_eq!(boolean(world, &exact.product.unwrap().1), expected);

                let short = run(bytes - 1, work, None);
                let BudgetStop::Limit(limit) = denial(&short) else {
                    panic!("byte denial")
                };
                assert_eq!(
                    limit.setting(),
                    fsl_foundation::setting::Setting::AnalysisRetainedBytes
                );
                assert_eq!(limit.configured_bound(), bytes - 1);
                assert_eq!(limit.actual(), u128::from(bytes));
                let short = run(bytes, work - 1, None);
                let BudgetStop::Accounting(limit) = denial(&short) else {
                    panic!("work denial")
                };
                assert_eq!(limit.limit_kind, LimitKind::WorkUnits);
                assert_eq!(limit.limit, work - 1);
                assert_eq!(limit.consumed, short.usage.work_units);
                assert_eq!(limit.next_charge, Integer::from(work - limit.consumed));
                for cause in [CancelCause::Requested, CancelCause::Deadline] {
                    let cancelled = run(bytes, work, Some(cause));
                    assert!(
                        matches!(denial(&cancelled), BudgetStop::Cancelled(actual) if *actual == cause)
                    );
                    assert_eq!(cancelled.usage.retained_bytes, 0);
                    assert_eq!(cancelled.usage.work_units, 0);
                }
            }
        });
    });
}
