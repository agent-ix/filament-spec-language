// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-093-AC-78 / TC-1231: Bytes operations emit and pass strict v2 admission.

use super::converted_equality::emitted;
use super::*;
use crate::read::read_checked_package_v2;
use fsl_foundation::diagnostic::Staged;
use ix_trace_rs::trace;

#[trace("FR-093-AC-78", "TC-1231", "FSpec-FR-322-AC-103", "FSpec-TC-280")]
#[test]
fn bytes_operations_emit_and_pass_strict_checked_package_v2_admission() {
    let (bounds, storage) = crate::emit::tests::execution();
    let emission = emitted(
        "function len using v(a: Bytes, b: Bytes): Integer pure { length(b) }\n\
         function cat using v(a: Bytes, b: Bytes): Bytes pure { concat(a, b) }",
    );
    let package: Value =
        serde_json::from_slice(emission.package().bytes()).expect("the package is JSON");
    let graph = WireGraph::of_package_value(&package, &bounds, &storage)
        .expect("the emitted operand graph");
    let bodies: Vec<Value> = package["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic graph nodes")
        .iter()
        .enumerate()
        .map(|(holder, row)| {
            graph
                .structural_value_in_row(
                    holder,
                    &row["body"],
                    &fsl_package_base::NativeLedger::new(&bounds, &storage)
                        .expect("an empty reservation is admitted"),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    bounds.cancel(),
                )
                .expect("a structural node body")
        })
        .collect();
    for identity in ["filament.op.bytes.length", "filament.op.bytes.concat"] {
        assert_eq!(
            bodies
                .iter()
                .filter(|body| body["operation"]["identity"] == identity)
                .count(),
            1,
            "the package emits {identity}"
        );
    }

    read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &read_evidence(&emission),
    )
    .map(Staged::into_value)
    .unwrap_or_else(|refusal| panic!("strict v2 reader refuses the emitted package: {refusal:?}"));
}

/// FR-093-AC-19, FR-940-AC-70, TC-1231 step 6: `Bytes` and `JsonObject`
/// literals emit as `value`/`literal` nodes of `value_kind` `bytes` and
/// `json_object` carrying the canonical text, and strict admission reads them
/// back.
#[trace("FR-093-AC-19", "FR-940-AC-70", "TC-1231")]
#[test]
fn bytes_and_json_object_literals_emit_canonical_payloads_and_read_back() {
    let (bounds, storage) = crate::emit::tests::execution();
    let emission = emitted(
        "function b using v(): Bytes pure { Bytes(\"00ff\") }\n\
         function j using v(): JsonObject pure { JsonObject(\"{\\\"a\\\":[true,null]}\") }\n\
         function n using v(): JsonObject pure { JsonObject(\"null\") }",
    );
    let package: Value =
        serde_json::from_slice(emission.package().bytes()).expect("the package is JSON");
    let graph = WireGraph::of_package_value(&package, &bounds, &storage)
        .expect("the emitted operand graph");
    let bodies: Vec<Value> = package["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic graph nodes")
        .iter()
        .enumerate()
        .map(|(holder, row)| {
            graph
                .structural_value_in_row(
                    holder,
                    &row["body"],
                    &fsl_package_base::NativeLedger::new(&bounds, &storage)
                        .expect("an empty reservation is admitted"),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    bounds.cancel(),
                )
                .expect("a structural node body")
        })
        .collect();
    let literal = |kind: &str, text: &str| {
        bodies
            .iter()
            .filter(|body| body["value_kind"] == kind && body["value"] == text)
            .count()
    };
    assert_eq!(literal("bytes", "00ff"), 1, "{bodies:?}");
    assert_eq!(
        literal("json_object", r#"{"a":[true,null]}"#),
        1,
        "{bodies:?}"
    );
    assert_eq!(literal("json_object", "null"), 1, "{bodies:?}");

    read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &read_evidence(&emission),
    )
    .map(Staged::into_value)
    .unwrap_or_else(|refusal| panic!("strict v2 reader refuses the literals: {refusal:?}"));
}
