// SPDX-License-Identifier: AGPL-3.0-or-later
fn population_collection_package(
    library_name: &str,
) -> (
    fsl_package::CheckedPackage,
    fsl_semantics::model::intake::ModelPackageInput,
) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let (bounds, storage) = crate::test_support::context();
    let model_bytes =
        include_bytes!("../../../../../examples/config-version/model.semantic-ir.json");
    let models = fsl_model_intake::package_input([model_bytes.as_slice()], &bounds, &storage)
        .expect("model document reads");
    let source_text = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = \"example/config-version\";\n\
         function takes using v(a: Sequence<Integer>[0, 3], b: Sequence<Integer>[0, 3]): Integer pure { 1 }\n\
         function gives using v(): Sequence<Integer>[0, 3] pure { sequence[1] }\n\
         function population_source using v(p: Population<M::ConfigVersion>[3]): Integer pure { 1 }\n";
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "bare-call-types"),
        "bare-call-types.native",
        source_text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the source unit parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("the source unit builds");
    let selected_models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &models,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("the model selection admits");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        library_name.to_owned(),
        unit,
        selected_models,
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the declarations assemble");
    let source = fsl_package::CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .expect("the source-supported package checks"),
    );
    (source, models)
}
