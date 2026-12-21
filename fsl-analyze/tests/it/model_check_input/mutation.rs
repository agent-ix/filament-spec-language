// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 mutation registration for package-byte model-trace replay.

use super::*;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_analyze::analyze::{
    deadlock_model_item, AnalyzeLimits, DeadlineSupply, PackageDeadlockSubject, RunInput,
    TemporalItem,
};
use fsl_certificate_mutation::{check_document, Fixture, MutationCheckVerdict};
use fsl_replay::{CounterexampleKind, ModelCheckOutcome, ModelTraceObservation, ModelTraceValue};
use fsl_route::request::{DerivedLimits, ItemKind};
use ix_trace_rs::trace;
use serde_json::Value;

/// Trace: FR-1051-AC-11, FR-1051-AC-13.
#[trace("FR-1051-AC-11", "FR-1051-AC-13")]
#[test]
fn counterexample_replay_from_package_bytes_rejects_single_mutations() {
    let world = counter_with(CONTRACT);
    let subject = world.subject(&["c"]);
    let subject_context = crate::derived_request_support::subject_context(&subject);
    let written = crate::derived_request_support::written(
        &subject,
        &subject_context,
        &DerivedLimits::default(),
    );
    let item = &written.items()[1];
    assert_eq!(item.item_kind(), Some(ItemKind::DeadlockFreedom));
    let occurrence = item.occurrence();
    let form = TemporalItem {
        item_kind: ItemKind::DeadlockFreedom,
        ..TemporalItem::default()
    };
    let binding = world.binding(&["c"]);
    let source_root = crate::route::TestRoot::new();
    let mut source_context = source_root.exec();
    let source_item = deadlock_model_item(
        &RunInput::source(&world.package),
        &binding,
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &world.extra.provision,
        occurrence,
        &form,
        &source_context,
    )
    .expect("the derived target fits the source bounds")
    .expect("the derived target is formed");
    let outcome = fsl_analyze::model_check::check_model(source_item.request, &mut source_context)
        .expect("the source model check runs");
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the fixture has a deadlock counterexample: {outcome:?}");
    };
    let document = fsl_replay::temporal_wire(&counterexample, None, None)
        .expect("the model counterexample has a byte-route spelling");

    let handoff = world.handoff();
    let bare = handoff.bare();
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let context = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let mut budget = fsl_package::V2ReadLimits::fixture()
        .native_join_budget()
        .with_execution(context.bounds(), context.builder());
    let input = PackageModelInput::of(
        &bare,
        binding.packages,
        ModelNormalizationLimits::default(),
        &mut budget,
    )
    .expect("the package route reads every form");
    let package_item = || {
        PackageDeadlockSubject::new(
            &input,
            &handoff.bytes,
            handoff.supply(),
            world.binding(&["c"]),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            occurrence,
            &form,
            &context,
        )
        .expect("the package deadlock subject fits the fixture bounds")
        .model_item()
    };
    let mut parseable_document = document.clone();
    parseable_document["kind"] = "formula".into();
    set_trace_position(&mut parseable_document);
    let mut baseline_payload =
        fsl_replay::read_temporal_counterexample::<ModelTransition>(&parseable_document)
            .expect("the produced deadlock counterexample uses the byte-route schema");
    baseline_payload.kind = CounterexampleKind::Deadlock;
    let mut baseline_output_owner = fixture_output_admission();
    let baseline = crate::model_settle_support::replay_model_item(
        package_item(),
        &baseline_payload,
        &filament_exact::Cancel::new(),
        &mut baseline_output_owner,
    );
    assert!(
        matches!(
            baseline,
            Ok(ref replayed)
                if matches!(
                    replayed.settlement(),
                    ModelTraceObservation::Reproduced {
                        value: ModelTraceValue::Truth(false),
                        ..
                    }
                )
        ),
        "baseline package replay: {baseline:?}"
    );

    let survivors = check_document(
        Fixture {
            route: "R-50 model-trace replay byte route",
            name: "counter-deadlock",
            document,
            allowed_to_survive: Vec::new(),
        },
        |bytes| {
            let Ok(value) = serde_json::from_slice::<Value>(bytes) else {
                return MutationCheckVerdict::Rejected;
            };
            let mut parseable = value;
            parseable["kind"] = "formula".into();
            set_trace_position(&mut parseable);
            let Ok(mut payload) =
                fsl_replay::read_temporal_counterexample::<ModelTransition>(&parseable)
            else {
                return MutationCheckVerdict::Rejected;
            };
            payload.kind = CounterexampleKind::Deadlock;
            let mut output_owner = fixture_output_admission();
            match crate::model_settle_support::replay_model_item(
                package_item(),
                &payload,
                &filament_exact::Cancel::new(),
                &mut output_owner,
            ) {
                Ok(replayed)
                    if matches!(
                        replayed.settlement(),
                        ModelTraceObservation::Reproduced {
                            value: ModelTraceValue::Truth(false),
                            ..
                        }
                    ) =>
                {
                    MutationCheckVerdict::Accepted
                }
                _ => MutationCheckVerdict::Rejected,
            }
        },
    )
    .expect("all unlisted replay mutations fail to reproduce");
    assert!(survivors > 0, "the replay document has generated mutations");
}

fn set_trace_position(document: &mut Value) {
    let position = document["prefix"]
        .as_array()
        .expect("model trace prefix")
        .len();
    document["trace_position"] = Value::from(position);
}
