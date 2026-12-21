// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native physical failure evidence through the shared outcome writer.

use filament_checked::node::NodeKind;
use filament_exact::{FieldValue, Needed, PhysicalStop, Stop, Value};
use fsl_replay::{Operation, OutcomeDocument};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{admit_current_snapshot, ObservationLimits};
use ix_trace_rs::trace;

use crate::ring_world::ring_queue;

mod native_clock {
    use super::ring_queue::{node, CLOCKS};

    include!("../../../tests/support/native_clock_snapshots.rs");
}

#[global_allocator]
static TEST_ALLOCATOR: fsv_failing_allocator::FailingAllocator =
    fsv_failing_allocator::FailingAllocator;

#[trace("FR-286-AC-43")]
#[test]
fn key_buffer_growth_retains_the_native_request_and_distinguishes_capacity() {
    use fsl_foundation::native_allocation::try_grow_vec;

    let mut buffer = vec![7_u8];
    let too_large = try_grow_vec(&mut buffer, usize::MAX);
    assert_eq!(
        too_large,
        Err(PhysicalStop::Capacity {
            requested: Needed::Unrepresentable
        }),
    );
    fsv_failing_allocator::arm(0);
    let refused = try_grow_vec(&mut buffer, 16);
    let requested = fsv_failing_allocator::disarm().expect("the allocator refused a valid layout");
    assert_eq!(requested, 17);
    assert_eq!(
        refused,
        Err(PhysicalStop::Allocation {
            requested_bytes: requested
        })
    );
    assert_eq!(buffer, [7]);
    let document = OutcomeDocument::native_allocation(Operation::Replay, requested, None);
    let diagnostic = serde_json::to_value(&document.diagnostics()[0]).unwrap();
    assert_eq!(diagnostic["code"], "resource_exhausted");
    assert_eq!(diagnostic["cause"], "allocation-failed");
    assert_eq!(
        diagnostic["details"],
        serde_json::json!({"requested": "17"})
    );
    try_grow_vec(&mut buffer, 16).expect("the same layout is admitted on retry");
    assert!(buffer.capacity() >= 17);
    assert_eq!(buffer, [7]);
}

/// The ordinary policy permits the request; the original native allocator
/// actually refuses it, and the writer retains those physical bytes.
#[trace("FR-286-AC-43")]
#[test]
fn original_native_allocation_request_survives_the_outcome_writer() {
    let checked = ring_queue::check_clock_refinement_with_heap_integer(
        "dimension Time;
         unit s : Time = rational(1, 1);
         unit ms : Time = rational(1, 1000) * s;
         time C dense unit ms;
         function huge using m(c: Reference<C::Call>): Integer pure { deref(c).heap }",
    )
    .unwrap_or_else(|refusals| {
        panic!(
            "the original Integer source checks: {:?}",
            refusals
                .iter()
                .map(|refusal| (&refusal.refusal, &refusal.at))
                .collect::<Vec<_>>()
        )
    });
    let graph = &checked.graph;
    let function = graph
        .checked()
        .functions()
        .function_by_identity(
            &graph
                .function_identity("huge")
                .expect("the actual source function identity"),
        )
        .expect("the checked function");
    let mut node = function.body();
    while let NodeKind::Coerce(operand, _) = node.kind() {
        node = node.at(*operand);
    }
    let NodeKind::Attribute { field, .. } = node.kind() else {
        panic!("the original checked function reads its native Integer field");
    };
    let location = node.location();
    let snapshots = native_clock::snapshots_with_required_heap();
    let types = graph.scope().types();
    let (environment, _) = admit_current_snapshot(
        graph.model_inputs(),
        types,
        &checked.packages,
        ModelNormalizationLimits::default(),
        &snapshots,
        &native_clock::identity(),
        ObservationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the original heap Integer snapshot admits");
    let reference = environment
        .population_members(&PopulationKey::decode(ring_queue::node(
            ring_queue::CLOCKS,
            "calls",
        )))
        .and_then(|members| members.first())
        .expect("the original snapshot's declared Call object");
    let FieldValue::Present(Value::Integer(integer)) = environment
        .attribute(types, reference, field)
        .expect("the original checked attribute resolves in the admitted input")
    else {
        panic!("the admitted source field is an Integer");
    };
    assert_eq!(
        fsl_replay_base::test_support::FixtureNumberExt::fixture_to_string(integer),
        "340282366920938463463374607431768211457"
    );
    assert!(
        integer.copy_footprint().bytes > 0,
        "the input requires a native heap copy"
    );
    fsv_failing_allocator::arm(0);
    let result = integer.checked_copy(fixture_bounds(), fixture_storage());
    let failed = fsv_failing_allocator::disarm()
        .expect("the original native allocator actually refused a layout");
    let Err(Stop::Physical(PhysicalStop::Allocation {
        requested_bytes: requested,
    })) = result
    else {
        panic!("native copy reports its original physical failure");
    };
    assert_eq!(requested, failed);
    let document = OutcomeDocument::native_allocation(Operation::Replay, requested, None);
    assert_eq!(
        document.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );
    assert_eq!(document.diagnostics().len(), 1);
    let diagnostic = serde_json::to_value(&document.diagnostics()[0])
        .expect("typed allocation diagnostic projects");
    assert_eq!(diagnostic["code"], "resource_exhausted");
    assert_eq!(diagnostic["cause"], "allocation-failed");
    assert_eq!(diagnostic["details"]["requested"], requested.to_string());
    assert!(diagnostic["details"].get("location").is_none());
    assert!(diagnostic["details"].get("bound").is_none());
    assert!(diagnostic["details"].get("setting").is_none());
    let wire = serde_json::json!({
        "format": "filament-outcome/1",
        "operation": "replay",
        "last_stage": null,
        "category": "incomplete",
        "items": [],
        "diagnostics": [diagnostic],
        "artifacts": [],
        "result": null,
    });
    let schema: serde_json::Value = serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1)
        .expect("published outcome schema JSON");
    let validator = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .expect("published outcome schema compiles");
    assert!(validator.is_valid(&wire));
    let located = OutcomeDocument::native_allocation(Operation::Replay, requested, Some(location));
    let located =
        serde_json::to_value(&located.diagnostics()[0]).expect("typed located diagnostic projects");
    assert_eq!(
        located["details"]["location"]["declaration"]["kind"],
        "body"
    );
    assert_eq!(
        located["details"]["location"]["declaration"]["function"],
        "huge"
    );
    assert_eq!(
        located["details"]["location"]["path"],
        serde_json::json!(location.path())
    );
    assert_eq!(located["details"]["requested"], requested.to_string());
    let mut malformed = wire.clone();
    malformed["diagnostics"][0]["details"]["requested"] = "01".into();
    assert!(!validator.is_valid(&malformed));
    let mut malformed = wire.clone();
    malformed["diagnostics"][0]["details"]["location"] = serde_json::json!({
        "declaration": {"kind":"expression"}, "path":[], "guessed":true,
    });
    assert!(!validator.is_valid(&malformed));
    let mut malformed = wire;
    malformed["diagnostics"][0]["details"]
        .as_object_mut()
        .expect("details object")
        .remove("requested");
    malformed["diagnostics"][0]["details"]["location"] = serde_json::json!({
        "declaration": {"kind":"expression"}, "path":[],
    });
    assert!(!validator.is_valid(&malformed));
    assert_eq!(
        &integer
            .checked_copy(fixture_bounds(), fixture_storage())
            .expect("a disarmed retry succeeds"),
        integer
    );
}
