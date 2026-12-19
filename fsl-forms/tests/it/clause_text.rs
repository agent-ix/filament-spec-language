// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-103: a domain-package operation's clause text is parsed by the same
//! production as a unit `pre`/`post` clause body.

use fsl_forms::{build_unit, parse_clause_text, ClauseTextRefusal, DeclarationForm, Expression};
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;

fn unit_clause_body(body: &str) -> Expression {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile p = \"filament.value.complete/v1\";\npre Clause using p on M::T::op {{ {body} }}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    let (_, forms) = build_unit(&parsed)
        .expect("S2 builds the unit")
        .into_parts();
    match forms.into_iter().next().map(|form| form.into_form()) {
        Some(DeclarationForm::StateClause(clause)) => clause.body,
        other => panic!("one state clause, got {other:?}"),
    }
}

/// The text parses to the expression a unit clause of that body has.
#[trace("FR-103-AC-8", "TC-993")]
#[test]
fn clause_text_parses_as_a_unit_clause_body() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    for text in ["not self.placed", "self.placed and not pre(self.placed)"] {
        let parsed = parse_clause_text(
            &qsl3309_parser_context,
            text,
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("parses");
        assert_eq!(parsed, unit_clause_body(text), "{text}");
    }
}

/// A text that does not parse refuses at S1 or S2, and a text that closes the
/// wrapping clause and declares another is not one expression.
#[trace("FR-103-AC-8", "TC-993")]
#[test]
fn clause_text_that_is_not_one_expression_refuses() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    assert!(matches!(
        parse_clause_text(
            &qsl3309_parser_context,
            "self.placed and",
            fsl_cst::SyntaxLimits::default()
        ),
        Err(ClauseTextRefusal::Source(_) | ClauseTextRefusal::Forms(_))
    ));
    assert!(matches!(
        parse_clause_text(
            &qsl3309_parser_context,
            "true } pre Other using p on M::T::op { false",
            fsl_cst::SyntaxLimits::default()
        ),
        Err(ClauseTextRefusal::NotOneExpression)
    ));
}
