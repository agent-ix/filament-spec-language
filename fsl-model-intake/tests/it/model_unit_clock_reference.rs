// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-unit compilation routes into pure model readers.

use fsl_model_intake::{compile_model_unit, package_input};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use ix_trace_rs::trace;
use serde_json::Value;

/// A model unit writes the canonical reference definition instead of a
/// NativeClockReference pseudo-name or a direct clock field.
#[trace("TC-3084", "FR-1040-AC-8")]
#[test]
fn a_model_unit_emits_a_clock_reference_definition() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = "language \"ix:native\" edition \"1-draft\"; domain \"acme/rpc\"; object Call { x: Clock; r: Reference<Clock>; }";
    let parsed = fsl_forms::cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "clock-reference"),
        "model.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source parses");
    let compiled =
        compile_model_unit(&parsed, ModelNormalizationLimits::default()).expect("model compiles");
    let document: Value = serde_json::from_slice(compiled.bytes()).expect("JSON");
    let reference = document["types"]
        .as_array()
        .expect("types")
        .iter()
        .find(|ty| ty["identity"] == "ix://acme/rpc/Reference_Call_r")
        .expect("canonical reference definition");
    assert_eq!(reference["kind"], "reference");
    assert_eq!(reference["target"], "ix://filament/native/Clock");
    let call = document["types"]
        .as_array()
        .expect("types")
        .iter()
        .find(|ty| ty["identity"] == "ix://acme/rpc/Call")
        .expect("Call");
    let r = call["fields"]
        .as_array()
        .expect("fields")
        .iter()
        .find(|field| field["name"] == "r")
        .expect("r");
    assert_eq!(r["typeRef"], "ix://acme/rpc/Reference_Call_r");
    let packages = package_input([compiled.bytes()]).expect("package input");
    let selection = "language \"ix:native\" edition \"1-draft\"; model Rpc = \"acme/rpc\";";
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "rpc-selection"),
        "select.fsl",
        selection.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("selection parses");
    let unit = fsl_forms::build_unit(&parsed).expect("selection builds");
    admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("canonical output admits");
}
