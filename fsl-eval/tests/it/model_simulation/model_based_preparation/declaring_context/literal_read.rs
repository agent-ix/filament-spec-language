// SPDX-License-Identifier: AGPL-3.0-or-later
//! Previously supported literal helpers retain the complete body reader's loan.

use super::*;

fn literal_world(json: bool) -> World {
    let declarations = if json {
        "function Piece using v(x: Int[0,1]): JsonObject pure { if x = 0 then JsonObject(\"1.5\") else JsonObject(\"1e+30\") }\n\
         function Consume using v(t: JsonObject, x: Int[0,1]): Boolean pure { x = 0 }\n\
         function Target using v(x: Int[0,1]): Boolean pure { Consume(Piece(x), x) }\n"
    } else {
        "function Piece using v(x: Int[0,1]): Text[0,8; nfc] pure { if x = 0 then Text(\"é\") else Text(\"b\") }\n\
         function Consume using v(t: Text[0,8; nfc], x: Int[0,1]): Boolean pure { x = 0 }\n\
         function Target using v(x: Int[0,1]): Boolean pure { Consume(Piece(x), x) }\n"
    };
    build_world_document_with_header(
        counters_document(
            vec![operation("observe", &[], None, frame(&[], false, false))],
            false,
        ),
        &format!("{declarations}temporal Prepared using ep over (c: M::Counter) clock \"model-steps\" on origin {{ always[0,3] holds(c.value >= 0) }}"),
        "profile ep = \"filament.temporal.event-position.false-extension/v1\";\n",
        false,
        false,
    )
    .expect("the genuine typed literal helper checks")
}

/// Project the literal helper's complete body in its acquired world under
/// the caller's `bounds` and `storage`, after its signature has been read.
fn read_literal_body(
    input: &PackageModelInput<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), fsl_package_read::CallableReadFailure> {
    let (function, declaration) = callable(input);
    let world = input
        .value_world_for(
            input.package(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
    assert_eq!(
        input
            .value_parameters_for(
                input.package(),
                &function,
                &declaration,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES)
            )
            .unwrap()
            .unwrap()
            .len(),
        1,
    );
    let mut preparation = loan(bounds, storage, "literal-body-read-control");
    let projection = input
        .package()
        .project_value_function_in_world(&function, &declaration, &world, &mut preparation)?
        .expect("the helper's typed literals have a complete native body projection");
    assert_eq!(projection.selected_function().unwrap().parameters.len(), 1);
    let mut texts = std::collections::BTreeSet::new();
    let mut json_objects = std::collections::BTreeSet::new();
    for node in &projection.nodes {
        let filament_checked::node::NodeKind::Literal(literal) = &node.kind else {
            continue;
        };
        match &literal.0 {
            filament_exact::Value::Text(value) => {
                assert_eq!(
                    value.text_type().profile(),
                    filament_exact::TextProfile::Nfc
                );
                texts.insert(value.retained());
            }
            filament_exact::Value::JsonObject(value) => {
                json_objects.insert(value.canonical_text());
            }
            _ => {}
        }
    }
    if texts.is_empty() {
        assert_eq!(
            json_objects,
            std::collections::BTreeSet::from(["1.5", "1e+30"])
        );
    } else {
        assert_eq!(texts, std::collections::BTreeSet::from(["b", "é"]));
        assert!(json_objects.is_empty());
    }
    Ok(())
}

#[trace("FR-752-AC-26", "FR-753-AC-11")]
#[test]
fn text_and_json_helper_bodies_hold_their_bytes_on_the_callers_owner() {
    for json in [false, true] {
        let world = literal_world(json);
        with_input(&world, |input, _| {
            assert_holds_its_bytes(
                |storage| read_literal_body(&input, &route::bounds(), storage),
                "literal-body-read-control",
            );
        });
    }
}

#[trace("FR-752-AC-26", "FR-753-AC-11")]
#[test]
fn text_and_json_helper_bodies_stop_on_the_callers_cancellation_after_signature_success() {
    for json in [false, true] {
        let world = literal_world(json);
        with_input(&world, |input, _| {
            assert_stops_on_cancellation(
                |bounds| read_literal_body(&input, bounds, &route::builder(route::STORAGE_BYTES)),
                "literal-body-read-control",
            );
        });
    }
}
