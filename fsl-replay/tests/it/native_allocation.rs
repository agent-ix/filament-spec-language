// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native physical failure evidence through the shared outcome writer.

use filament_checked::node::NodeKind;
use filament_exact::{IntegerCopyError, Reservation, Value};
use fsl_foundation::native_allocation::NoQuotaReservation;
use fsl_replay::{Operation, OutcomeDocument};
use ix_trace_rs::trace;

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
    let checked = ring_queue::check_clock_refinement(
        "function huge(): Integer pure { 340282366920938463463374607431768211457 }",
    )
    .unwrap_or_else(|_| panic!("the original Integer source checks"));
    let graph = &checked.graph;
    let function = graph
        .function_by_identity(
            graph
                .function_identity("huge")
                .expect("the actual source function identity"),
        )
        .expect("the checked function");
    let mut node = function.body.evaluator_node();
    while let NodeKind::Coerce(operand, _) = node.kind() {
        node = node.at(*operand);
    }
    let NodeKind::Literal(literal) = node.kind() else {
        panic!("the original native literal");
    };
    let Value::Integer(integer) = &literal.0 else {
        panic!("the source literal is an Integer");
    };
    let location = node.location();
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
