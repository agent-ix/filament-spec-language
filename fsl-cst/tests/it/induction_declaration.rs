// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1064-AC-1: `induction I of P { base B; step S; order O; }` parses to one
//! `InductionDeclaration` holding one `InductionMember` per member (TC-3304).
use fsl_cst::{CompleteCode, Limits, ParsedSource, Production};
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;

fn parse(declarations: &str) -> ParsedSource {
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile Complete = \"filament.value.complete/v1\";\n{declarations}"
    );
    let context = fsl_cst::ParserContext::new();
    fsl_cst::parse(
        &context,
        SourceIdentity {
            authority: "test".into(),
            identity: "test:induction-declaration".into(),
        },
        "induction.native",
        text.as_bytes(),
        Limits::default(),
    )
    .expect("S1 reads the unit")
}

fn count(parsed: &ParsedSource, production: Production) -> usize {
    parsed
        .cst()
        .nodes()
        .iter()
        .filter(|node| node.production() == production)
        .count()
}

fn slice(text: &str, span: fsl_foundation::Span) -> &str {
    &text[span.start..span.end]
}

#[trace("FR-1064-AC-1", "TC-3304")]
#[test]
fn an_induction_parses_as_one_declaration_with_its_members() {
    let parsed = parse("induction I of P { base B; step S; order O; }");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(count(&parsed, Production::InductionDeclaration), 1);
    assert_eq!(count(&parsed, Production::InductionMember), 3);
}

#[trace("FR-1064-AC-1", "TC-3304")]
#[test]
fn a_malformed_induction_is_refused_at_syntax() {
    for source in [
        ("induction I of P { base B step S; }", "step"),
        ("induction I of P { base ; }", ";"),
        ("induction I of P { unknown B; }", "unknown"),
        ("induction I of { base B; }", "{"),
        ("base B;", "base"),
    ] {
        let parsed = parse(source.0);
        assert!(!parsed.is_admissible(), "{}", source.0);
        let diagnostic = &parsed.diagnostics()[0];
        assert_eq!(diagnostic.code, CompleteCode::InvalidSyntax, "{}", source.0);
        assert_eq!(slice(source.0, diagnostic.byte_span().expect("located")), source.1);
    }
}
