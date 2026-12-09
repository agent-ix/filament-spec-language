// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-380 "The declaration": the `StateModel` family's S2 production for
//! `bound L on M::p [N]`, run on real complete-V1 source through
//! `fsl_cst::parse` and `build_unit` (TC-1054 row 1).

use fsl_forms::{build_unit, DeclarationForm, ExprNode, ParsedUnit, PopulationBoundForm};
use fsl_foundation::{SourceIdentity, Span};
use ix_trace_rs::trace;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    model Config = \"example/config-version\";\n";

fn parse(declarations: &str) -> (String, fsl_cst::ParsedSource) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}\n");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    (text, parsed)
}

fn build(declarations: &str) -> (String, ParsedUnit) {
    let (text, parsed) = parse(declarations);
    assert!(
        parsed.is_admissible(),
        "{declarations}: {:?}",
        parsed.diagnostics()
    );
    let unit = build_unit(&parsed).unwrap_or_else(|failure| panic!("{declarations}: {failure:?}"));
    (text, unit)
}

fn population_bound(form: &DeclarationForm) -> &PopulationBoundForm {
    match form {
        DeclarationForm::PopulationBound(bound) => bound,
        other => panic!("a population bound form, not {other:?}"),
    }
}

/// one form, its label, alias, population and digits each
/// spelled and spanned, nothing resolved.
#[trace("TC-1054", "FR-380-AC-1")]
#[test]
fn a_bound_builds_one_form_with_every_part_spelled_and_spanned() {
    let (text, unit) = build("bound HistoryBound on Config::config_history [8]");
    let [parsed] = unit.forms() else {
        panic!("one declaration builds one form");
    };
    let form = population_bound(parsed.form());
    let slice = |span: Span| &text[span.start..span.end];
    assert_eq!(form.label.name, "HistoryBound");
    assert_eq!(slice(form.label.span), "HistoryBound");
    let model = form.model.as_ref().expect("a model-qualified population");
    assert_eq!(model.name, "Config");
    assert_eq!(slice(model.span), "Config");
    assert_eq!(form.population.name, "config_history");
    assert_eq!(slice(form.population.span), "config_history");
    assert_eq!(form.maximum.name, "8");
    assert_eq!(slice(form.maximum.span), "8");
    assert_eq!(slice(form.bracketed), "[8]");
    assert_eq!(
        slice(form.span),
        "bound HistoryBound on Config::config_history [8]"
    );
    assert_eq!(slice(parsed.span()), slice(form.span));
    // `bound <label>` is no `verify` step's `bound <extent>`.
    assert_eq!(parsed.declared_extent(), None);
}

/// `0` is a valid maximum, and bounds keep their source order.
#[trace("TC-1054", "FR-380-AC-1")]
#[test]
fn a_zero_bound_builds_and_bounds_keep_source_order() {
    let (_, unit) = build(
        "bound Zero on Config::empty [0]\n\
         bound Eight on Config::config_history [8]",
    );
    let bounds: Vec<(&str, &str)> = unit
        .forms()
        .iter()
        .map(|form| {
            let bound = population_bound(form.form());
            (bound.label.name.as_str(), bound.maximum.name.as_str())
        })
        .collect();
    assert_eq!(bounds, [("Zero", "0"), ("Eight", "8")]);
}

/// a negative or non-numeric maximum refuses at S1, located at
/// the offending token.
#[trace("TC-1054", "FR-380-AC-1")]
#[test]
fn a_negative_or_non_numeric_maximum_refuses_at_s1() {
    for (declaration, offender) in [
        ("bound B on Config::p [-1]", "-1]"),
        ("bound B on Config::p [x]", "x]"),
    ] {
        let (text, parsed) = parse(declaration);
        assert!(!parsed.is_admissible(), "{declaration} must refuse");
        let at = text.find(offender).expect("the offending token");
        let first = parsed.diagnostics().first().expect("a diagnostic");
        assert_eq!(
            first.byte_span().expect("located").start,
            at,
            "{declaration}"
        );
    }
}

/// `bound` heads a declaration only; the word stays usable as a
/// member name in an expression.
#[trace("TC-1054", "FR-380-AC-1")]
#[test]
fn bound_stays_a_member_name_in_an_expression() {
    let (_, unit) = build(
        "function f using v(b: Config::Thing): Integer pure { b.bound }\n\
         bound B on Config::p [3]",
    );
    assert_eq!(unit.forms().len(), 2);
    assert!(matches!(
        unit.forms()[1].form(),
        DeclarationForm::PopulationBound(_)
    ));
}

#[trace("TC-456", "TC-1046", "FR-102-AC-3")]
#[trace("TC-2158", "FR-763-AC-4")]
#[test]
fn a_qualified_edge_name_builds_a_reaches_form() {
    let (text, unit) = build(
        "invariant I using v on Config::ConfigVersion at current \
         { reaches(self, self, Config::ConfigVersion::parent) }",
    );
    let DeclarationForm::StateClause(form) = unit.forms()[0].form() else {
        panic!("a state clause");
    };
    let ExprNode::Reaches {
        source,
        target,
        edge,
        edge_span,
    } = form.body.root_node()
    else {
        panic!("a reaches form");
    };
    assert_eq!(edge, "Config::ConfigVersion::parent");
    assert_eq!(&text[edge_span.start..edge_span.end], edge);
    assert!(matches!(
        form.body.root().at(*source).node(),
        ExprNode::SelfRef
    ));
    assert!(matches!(
        form.body.root().at(*target).node(),
        ExprNode::SelfRef
    ));
}
