// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-11 (TC-902), E18: `hyper::step_value::decode` reads the
//! canonical text of a step argument whose declared type is `Option`
//! layered over a scalar, one layer at a time, and its guard
//! `decodable_argument` follows the same layers.
//!
//! No public entry gives either walk more than one layer. A hyper clause
//! reads a step argument at the type its operation declares
//! (`StepRead::Argument`), and the operations come from a model document. A
//! model document cannot declare an `Option` of an `Option`: an `option`
//! type whose `inner` is an `option` type (directly or through an alias),
//! and `optional` presence on a parameter whose type is an `option` type,
//! are both refused at intake. So the deepest argument type a public entry
//! can supply is `Option<Scalar>`, one layer. The test below pins that
//! argument for operation parameters: the same operation declaring its
//! parameter as `Option<Integer>` is admitted, and each spelling of an
//! `Option<Option<Integer>>` parameter is refused at intake with the
//! `INVALID_OPTION_INNER` or `INVALID_OPTION_PRESENCE` rule of the IR.
//!
//! Where they are tested: the guard `decodable_argument` in fsl-semantics
//! (`stack_safe_decodable_argument_deep`, 100,000 layers on 512 KiB, a unit
//! test of the guard, not a public entry); `decode` only by
//! `decoding_matches_the_recursive_body` in `hyper/step_value.rs`, an oracle
//! comparison at depths below 40 on the default stack, not a deep test.
//! `Machine::reads_witnessed` (E15) has no test here. `decode` and
//! `reads_witnessed` are tracked by QSL-4047.

use super::*;
use fsl_foundation::diagnostic::Code;

/// The document of [`rpc_document`] with `send` taking one parameter `x`:
/// `param_type` names its type, `presence` its presence, and `types` are
/// extra type nodes the parameter's type is built from.
fn document_with_parameter(param_type: &str, presence: &str, types: Vec<Json>) -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&rpc_document(false)).expect("JSON");
    let identity = ident("Call/send/x");
    let mut parameter = wire_field("x", param_type);
    parameter["identity"] = json!(identity);
    parameter["origin"] = origin(&identity);
    parameter["presence"] = json!(presence);
    parameter["multiplicity"] = json!({"lower": 1, "upper": 1, "ordered": false, "unique": true});
    for operation in document["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
    {
        if operation["name"] == "send" {
            operation["params"] = json!([parameter]);
        }
    }
    let nodes = document["types"].as_array_mut().expect("types");
    nodes.extend(types);
    serde_json::to_vec(&document).expect("JSON")
}

/// An `option` type node named `suffix` over `inner`.
fn option_type(suffix: &str, inner: &str) -> Json {
    let mut node = wire_type(&ident(suffix), "option", json!({"inner": inner}));
    node["kind"] = json!("option");
    node
}

/// An alias type node named `suffix` for `target`.
fn alias_type(suffix: &str, target: &str) -> Json {
    let mut node = wire_type(&ident(suffix), "alias", json!({"target": target}));
    node["kind"] = json!("alias");
    node
}

/// FR-356-AC-11 (E18): the argument types a public entry reaches have one
/// `Option` layer.
#[trace("TC-902", "FR-356-AC-11")]
#[test]
fn stack_safe_step_value_has_no_public_route_past_one_layer() {
    let integer = "ix://filament/native/Integer";
    let one = option_type("One", integer);
    // Admitted: the parameter is `Option<Integer>`.
    let admitted = document_with_parameter(&ident("One"), "required", vec![one.clone()]);
    let packages = fsl_model_intake::package_input(
        [admitted.as_slice()],
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("the one-layer producer document reads");
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             model M = \"{PACKAGE}\";\n"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "step-value"),
        "step-value.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses the unit");
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("the one-layer parameter admits through the actual model selection");
    // The refusal is the `malformed-declaration` of `InvalidModelBinding`, and
    // its detail names the IR rule that refused, so a fixture the schema
    // refuses for another reason does not pass.
    let assert_refused_by = |spelling: &str, document: Vec<u8>, rule: &str| {
        let refusal = fsl_model_intake::package_input(
            [document.as_slice()],
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect_err("nested Option spellings refuse at the outer producer adapter");
        let fsl_semantics::model::intake::ReadFailure::Refused(refusal) = refusal else {
            panic!("{spelling}: a refusal, not a stop: {refusal:?}");
        };
        assert_eq!(refusal.code, Code::InvalidModelBinding, "{spelling}");
        assert_eq!(
            refusal.cause.as_str(),
            "malformed-declaration",
            "{spelling}"
        );
        assert!(
            refusal.detail.contains(rule),
            "{spelling} is refused by {rule}: {}",
            refusal.detail
        );
    };
    // Refused: the same, one layer deeper, spelled each way a document can.
    assert_refused_by(
        "an option of an option",
        document_with_parameter(
            &ident("Two"),
            "required",
            vec![one.clone(), option_type("Two", &ident("One"))],
        ),
        "INVALID_OPTION_INNER",
    );
    assert_refused_by(
        "an option of an alias of an option",
        document_with_parameter(
            &ident("Two"),
            "required",
            vec![
                one.clone(),
                alias_type("Alias", &ident("One")),
                option_type("Two", &ident("Alias")),
            ],
        ),
        "INVALID_OPTION_INNER",
    );
    assert_refused_by(
        "optional presence over an option",
        document_with_parameter(&ident("One"), "optional", vec![one.clone()]),
        "INVALID_OPTION_PRESENCE",
    );
}
