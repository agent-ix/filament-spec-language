// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1064-AC-2: S2 builds the `induction` declaration form from real
//! complete-V1 source through `fsl_cst::parse` and `build_unit` (TC-3304).

use fsl_forms::{build_unit, DeclarationForm, InductionMemberKind};
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;

#[trace("FR-1064-AC-2", "TC-3304")]
#[test]
fn an_induction_builds_its_name_property_and_members_in_source_order() {
    let declaration = "induction I of P { order O; base B; }";
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile Complete = \"filament.value.complete/v1\";\n{declaration}\n"
    );
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).unwrap_or_else(|failure| panic!("{failure:?}"));
    let [form] = unit.forms() else {
        panic!("one declaration");
    };
    let DeclarationForm::Induction(form) = form.form() else {
        panic!("an induction declaration: {form:?}");
    };
    let slice = |span: fsl_foundation::Span| &text[span.start..span.end];
    assert_eq!(form.name.name, "I");
    assert_eq!(form.property.name, "P");
    assert_eq!(slice(form.span), declaration);
    let kinds: Vec<_> = form
        .members
        .iter()
        .map(|member| (member.kind, member.target.name.as_str()))
        .collect();
    assert_eq!(
        kinds,
        [
            (InductionMemberKind::Order, "O"),
            (InductionMemberKind::Base, "B")
        ]
    );
    assert_eq!(slice(form.members[0].span), "order O;");
    assert_eq!(slice(form.members[0].target.span), "O");
}
