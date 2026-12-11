// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native physical failure evidence through the shared outcome writer.

use filament_checked::node::NodeKind;
use filament_exact::{FieldValue, IntegerCopyError, Reservation, Value};
use fsl_foundation::native_allocation::NoQuotaReservation;
use fsl_replay::{Operation, OutcomeDocument};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{admit_current_snapshot, ObservationLimits};
use ix_trace_rs::trace;

#[path = "../../../tests/support/native_clock.rs"]
mod native_clock;
#[path = "../../../tests/support/ring_queue.rs"]
mod ring_queue;

#[global_allocator]
static TEST_ALLOCATOR: fsv_failing_allocator::FailingAllocator =
    fsv_failing_allocator::FailingAllocator;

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
    )
    .expect("the original heap Integer snapshot admits");
    let reference = environment
        .population_members(&PopulationKey::decode(native_clock::node(
            native_clock::CLOCKS,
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
        integer.to_string(),
        "340282366920938463463374607431768211457"
    );
    assert!(
        integer.copy_footprint().bytes > 0,
        "the input requires a native heap copy"
    );
    let mut allocation = NoQuotaReservation;
    allocation
        .reserve(integer.copy_footprint().bytes)
        .expect("ordinary construction has no byte quota");
    fsv_failing_allocator::arm(0);
    let result = integer.try_clone();
    let failed = fsv_failing_allocator::disarm()
        .expect("the original native allocator actually refused a layout");
    let Err(IntegerCopyError::Allocation { requested }) = result else {
        panic!("native copy reports its original physical failure");
    };
    assert_eq!(requested, failed);
    let document = OutcomeDocument::native_allocation(Operation::Replay, requested, None);
    let bytes = document.to_bytes().expect("the disarmed writer serializes");
    let wire: serde_json::Value = serde_json::from_slice(&bytes).expect("outcome JSON");
    assert_eq!(wire["category"], "incomplete");
    assert_eq!(wire["diagnostics"][0]["code"], "resource_exhausted");
    assert_eq!(wire["diagnostics"][0]["cause"], "allocation-failed");
    assert_eq!(
        wire["diagnostics"][0]["details"]["requested"],
        requested.to_string()
    );
    assert!(wire["diagnostics"][0]["details"].get("location").is_none());
    assert!(wire["diagnostics"][0]["details"].get("bound").is_none());
    assert!(wire["diagnostics"][0]["details"].get("setting").is_none());
    let schema: serde_json::Value =
        serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1).expect("published schema JSON");
    let validator = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .expect("the schema compiles");
    assert!(validator.is_valid(&wire));
    let located = OutcomeDocument::native_allocation(Operation::Replay, requested, Some(location));
    let located: serde_json::Value =
        serde_json::from_slice(&located.to_bytes().expect("the located failure serializes"))
            .expect("located outcome JSON");
    assert!(validator.is_valid(&located));
    assert_eq!(
        located["diagnostics"][0]["details"]["location"]["declaration"]["kind"],
        "body"
    );
    assert_eq!(
        located["diagnostics"][0]["details"]["location"]["declaration"]["function"],
        "huge"
    );
    assert_eq!(
        located["diagnostics"][0]["details"]["location"]["path"],
        serde_json::json!(location.path())
    );
    assert_eq!(
        located["diagnostics"][0]["details"]["requested"],
        requested.to_string()
    );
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
        &integer.try_clone().expect("a disarmed retry succeeds"),
        integer
    );
}
