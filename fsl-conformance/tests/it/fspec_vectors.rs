// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec vectors read through FSL's public spine: the published `acme/orders`
//! domain package names its collection-typed field through a package map type
//! (FSpec FR-154-AC-50), a rendered type text in a `typeRef` refuses, and an
//! operation anchor carrying an `execution_point` binding validates against
//! the published checked-package V2 schema (FSpec FR-342-AC-12).
//!
use filament_exact::Stop;
use fsl_foundation::{Code, IntakeLimits};
use fsl_model_intake::ReadFailure;
use fsl_replay_base::test_support::FixtureContext;
use fsl_semantics::model::intake::{admit, read_records};
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn orders() -> Value {
    crate::published_fspec::json("proposals/checked-package-v2/domain-package-acme-orders.json")
        .expect("published orders document is valid JSON")
}

/// The admission or record-reader refusals of a domain package document,
/// empty when every node reads.
fn refusal_codes(document: &Value) -> Result<Vec<Code>, Stop> {
    let fixture = FixtureContext::new();
    let bytes = serde_json::to_vec(document).expect("JSON");
    let input = match fsl_model_intake::package_input(
        [bytes.as_slice()],
        fixture.bounds(),
        fixture.storage(),
    ) {
        Ok(input) => input,
        Err(ReadFailure::Refused(refusal)) => return Ok(vec![refusal.code]),
        Err(ReadFailure::Stopped(stop)) => return Err(stop),
    };
    let (_, parsed) = match admit("acme/orders", &input, IntakeLimits::default()) {
        Ok(admitted) => admitted,
        Err(refusal) => return Ok(vec![refusal.code]),
    };
    Ok(
        match read_records("acme/orders", &parsed, fixture.bounds(), fixture.storage())? {
            Ok(_) => Vec::new(),
            Err(refusals) => refusals.into_iter().map(|refusal| refusal.code).collect(),
        },
    )
}

/// FSpec FR-154-AC-50: the published orders document types `Order.clock` by
/// the package map type `ClockMap` and every node reads.
#[trace("FSpec-TC-1481", "FSpec-FR-154-AC-50")]
#[test]
fn the_published_orders_document_names_its_clock_map_and_reads() {
    let document = orders();
    assert_eq!(
        document["types"][8]["fields"][18]["typeRef"],
        json!("ix://acme/orders/ClockMap")
    );
    assert!(refusal_codes(&document)
        .expect("bounded read completes")
        .is_empty());
}

/// FSpec FR-154-AC-50: the same field typed by the rendered type text
/// `Map<Text, ix://filament/native/Clock>` refuses
/// `invalid_model_binding`/`malformed-declaration`.
#[trace("FSpec-TC-1481", "FSpec-FR-154-AC-50")]
#[test]
fn a_rendered_type_text_type_ref_refuses() {
    for rendered in [
        "Map<Text, ix://filament/native/Clock>",
        "Sequence<ix://filament/native/Integer>",
    ] {
        let mut document = orders();
        document["types"][8]["fields"][18]["typeRef"] = json!(rendered);
        let codes = refusal_codes(&document).expect("bounded read completes");
        assert!(
            codes.contains(&Code::InvalidModelBinding),
            "{rendered}: expected invalid_model_binding, got {codes:?}"
        );
    }
}

/// The published V2 schema, compiled.
fn v2_schema() -> jsonschema::JSONSchema {
    let schema = crate::published_fspec::json("proposals/checked-package-v2/schema.json")
        .expect("published V2 schema is valid JSON");
    jsonschema::JSONSchema::compile(&schema)
        .unwrap_or_else(|error| panic!("the published schema compiles: {error}"))
}

/// `positive-timed-clause-nodes.json` with `point` inserted as the fourth
/// binding of node 70, the operation anchor CL-03 patches.
fn anchor_with_point(point: Value) -> Value {
    let mut package = crate::published_fspec::json(
        "proposals/checked-package-v2/fixtures/positive-timed-clause-nodes.json",
    )
    .expect("published timed-clause nodes fixture is valid JSON");
    let members = package["semantic_graph"]["nodes"][70]["body"]["members"]
        .as_array_mut()
        .expect("the anchor body has members");
    members.insert(
        3,
        json!({"term": "binding", "name": "execution_point", "value": point}),
    );
    package
}

/// FSpec FR-342-AC-12: an operation anchor carrying `pre`, `post`,
/// `initialization` or `handler` as its `execution_point` validates against
/// the V2 schema; applicability is the reader's join.
#[trace("FSpec-TC-1480", "FSpec-FR-342-AC-12")]
#[test]
fn an_operation_anchor_with_an_execution_point_validates_against_the_v2_schema() {
    let schema = v2_schema();
    for point in [
        json!({"kind": "pre", "operation": "size"}),
        json!({"kind": "post", "operation": "size"}),
        json!({"kind": "initialization", "name": "start"}),
        json!({"kind": "handler", "name": "h"}),
    ] {
        let package = anchor_with_point(point.clone());
        assert!(schema.is_valid(&package), "{point}: schema-valid");
    }
}

/// FSpec FR-342-AC-12: an unknown point `kind` and a point with an extra
/// member fail the schema.
#[trace("FSpec-TC-1480", "FSpec-FR-342-AC-12")]
#[test]
fn a_malformed_execution_point_fails_the_v2_schema() {
    let schema = v2_schema();
    for point in [
        json!({"kind": "mid", "operation": "size"}),
        json!({"kind": "pre", "operation": "size", "extra": 1}),
    ] {
        let package = anchor_with_point(point.clone());
        assert!(!schema.is_valid(&package), "{point}: fails the schema");
    }
}
