// SPDX-License-Identifier: AGPL-3.0-or-later
/// QSL-4380 source-spelling ruling: a qualified name refused by the
/// source-facing route retains the source `::` spelling in its
/// diagnostic. This rendering rule has no matching FR acceptance
/// criterion, so this test intentionally carries no trace tag.
#[test]
fn qualified_function_refusal_keeps_source_spelling() {
    let checked = package();
    let bounds = crate::value::expression::native_allocation_tests::test_bounds();
    let ctx = crate::value::expression::native_allocation_tests::test_context(&bounds);
    let models =
        fsl_model_intake::package_input(std::iter::empty::<&[u8]>(), ctx.bounds(), ctx.builder())
            .expect("the package selects no models");
    let read = fsl_package::read_evaluation_package(
        &checked,
        fsl_semantics::library::LibraryName::new("bare-call-test").expect("library identity"),
        &models,
        fsl_package::V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("the checked package emits and its bytes are admitted");
    let bare = BarePackage::new(read.admitted());
    let function = QualifiedName::parse("module::missing", ctx.bounds(), ctx.builder())
        .expect("qualified function name");

    let refusal = match function_projection(&bare, &function, &ctx) {
        Err(refusal) => refusal,
        Ok(_) => panic!("the source route accepts only an unqualified declaration name"),
    };

    assert!(
        format!("{refusal:?}").contains("module::missing"),
        "source-facing refusal should retain the `::` spelling: {refusal:?}"
    );
}
