// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-unit compilation and adapter routes.

const TEST_PACKAGE_NAME: &str = "fsl-model-intake-integration-tests";

fn neutral_package_input(
    source_identity: &str,
    source_bytes: &[u8],
) -> fsl_semantics::model::intake::ModelPackageInput {
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_forms::cst::parse(
        &context,
        fsl_foundation::SourceIdentity::new("agent-ix", "model-unit-test"),
        "model-unit.fsl",
        source_bytes,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("model-unit source parses");
    let compiled = bounded::compile_model_unit_with_causes(
        &parsed,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("model-unit source compiles");
    let value = serde_json::from_slice(compiled.bytes()).expect("compiled document is JSON");
    let mut input = fsl_semantics::model::intake::ModelPackageInput::new();
    input
        .insert(
            source_identity.to_owned(),
            fsl_semantics::model::intake::ModelPackageDocument::from_value(value),
            source_bytes.len() as u64,
        )
        .expect("one fixture package identity");
    input
}

#[path = "../../../fsl-semantics/tests/support/reward_evaluator.rs"]
mod reward_evaluator;

#[path = "../../../fsl-semantics/tests/support/kernel.rs"]
#[allow(dead_code, reason = "this binary uses part of the shared support")]
mod kernel;

#[path = "../../../fsl-semantics/tests/support/model_operations_fixtures.rs"]
#[allow(dead_code, reason = "this binary uses part of the shared support")]
mod model_operations;

mod abstraction_rust_syntax;
mod bounded;
mod collection_field_types;
mod intake_boundary;
mod model_unit_clock_reference;
mod model_unit_identity;
mod model_unit_inheritance;
mod model_unit_input;
mod semantic_ir_schema;
mod source_locus;
mod synthesis_plan_value;
