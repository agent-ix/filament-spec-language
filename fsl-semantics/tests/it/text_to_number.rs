// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2241: text-to-number conversion type checking and checked lowering.

use filament_checked::model::semantic_graph::Operator;
use filament_exact::{TextProfile, TextType, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_forms::{build_unit, BuiltinType, Expression, TypeForm};
use fsl_foundation::{Code, SourceIdentity};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    ApplicationTerm, AssemblyRefusal, BodyTerm, LawRole, LeafTerm, MemberTerm, OperationMode,
    PackageDeclarations, SemanticCheckRefusal, SemanticNode,
};
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics::value::{DefinitionRole, Member};
use ix_trace_rs::trace;

const UNITS: &str =
    "dimension T;\nunit s : T = rational(1, 1);\nunit ms : T = rational(1, 1000) * s;\n";

fn unit_text(declarations: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         {declarations}\n"
    )
}

fn assemble(declarations: &str) -> Result<PackageDeclarations, AssemblyRefusal> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = unit_text(declarations);
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("test", "text-to-number"),
        "text-to-number.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
    )
}

fn check(declarations: &str) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    assemble(declarations)
        .unwrap_or_else(|refusal| panic!("assembly succeeds: {refusal:?}"))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
}

fn assert_refused(declarations: &str, code: Code, cause: &str) {
    let refusals = check(declarations).expect_err("the expression is refused");
    let [refusal] = refusals.as_slice() else {
        panic!("one typed refusal: {refusals:?}");
    };
    assert_eq!(refusal.cause.code(), code, "{refusal:?}");
    assert_eq!(refusal.cause.cause(), Some(cause), "{refusal:?}");
}

fn nodes(graph: &SourceCheckedGraph) -> Vec<&SemanticNode> {
    graph.semantic_graph().nodes().collect()
}

fn applications(graph: &SourceCheckedGraph) -> Vec<&ApplicationTerm> {
    nodes(graph)
        .into_iter()
        .filter_map(|node| match node.body() {
            BodyTerm::Application(application) => Some(application),
            _ => None,
        })
        .collect()
}

#[trace("TC-1196", "FR-093-AC-35", "FR-093-AC-66")]
#[test]
fn text_and_string_conversions_build_their_typed_operations() {
    let graph = check(&format!(
        "{UNITS}\
         function ti using v(t: Text[0, 8; nfc]): Int[0, 99] pure {{ convert<Int[0, 99]>(t) }}\n\
         function td using v(t: Text[0, 8; nfc]): Decimal[0, 1000; 0, 2; nearest-even] pure {{ convert<Decimal[0, 1000; 0, 2; nearest-even]>(t) }}\n\
         function tr using v(t: Text[0, 8; nfc]): Rational[-9, 9; 1, 9] pure {{ convert<Rational[-9, 9; 1, 9]>(t) }}\n\
         function tf32 using v(t: Text[0, 8; nfc]): Float32[toward-zero] pure {{ convert<Float32[toward-zero]>(t) }}\n\
         function tf64 using v(t: Text[0, 8; nfc]): Float64[exact] pure {{ convert<Float64[exact]>(t) }}\n\
         function tq using v(t: Text[0, 8; nfc]): Quantity<ms> pure {{ convert<Quantity<ms>>(t) }}\n\
         function si using v(s: String): Int[0, 99] pure {{ convert<Int[0, 99]>(s) }}\n\
         function sd using v(s: String): Decimal[0, 1000; 0, 2; nearest-even] pure {{ convert<Decimal[0, 1000; 0, 2; nearest-even]>(s) }}\n\
         function sr using v(s: String): Rational[-9, 9; 1, 9] pure {{ convert<Rational[-9, 9; 1, 9]>(s) }}\n\
         function sf32 using v(s: String): Float32[toward-zero] pure {{ convert<Float32[toward-zero]>(s) }}\n\
         function sf64 using v(s: String): Float64[exact] pure {{ convert<Float64[exact]>(s) }}\n\
         function sq using v(s: String): Quantity<ms> pure {{ convert<Quantity<ms>>(s) }}\n"
    ))
    .unwrap_or_else(|refusals| panic!("text number conversions check: {refusals:?}"));
    let expected = [
        ("integer", None, false),
        (
            "decimal",
            Some(filament_exact::RoundingMode::NearestEven),
            false,
        ),
        ("rational", None, false),
        (
            "float32",
            Some(filament_exact::RoundingMode::TowardZero),
            true,
        ),
        ("float64", Some(filament_exact::RoundingMode::Exact), true),
        ("quantity", Some(filament_exact::RoundingMode::Exact), false),
    ];
    let all = applications(&graph);
    for source in ["text", "string"] {
        for (suffix, rounding, ieee) in expected {
            let identity = format!("filament.op.{source}.to_{suffix}");
            let found: Vec<_> = all
                .iter()
                .filter(|application| application.operation.identity() == identity)
                .collect();
            assert_eq!(found.len(), 1, "{identity}");
            let application = found[0];
            assert_eq!(application.operator, Operator::Convert, "{identity}");
            assert_eq!(application.arguments.len(), 1, "{identity}");
            assert!(
                matches!(
                    application.arguments[0],
                    MemberTerm::Leaf(LeafTerm::Reference { .. })
                ),
                "{identity}: argument is a reference"
            );
            let member = application
                .operation
                .member()
                .expect("type_argument member");
            let Member::TypeArgument { declaration, .. } = member else {
                panic!("{identity}: type_argument member, got {member:?}");
            };
            assert_eq!(
                application.result_type.admitted(),
                Some(declaration),
                "{identity}: type_argument is the result type"
            );

            let roles: Vec<_> = application
                .operation
                .laws()
                .iter()
                .map(|law| law.role)
                .collect();
            let mut expected_roles = Vec::new();
            if source == "text" {
                expected_roles.push(LawRole::TextProfile);
            }
            if ieee {
                expected_roles.push(LawRole::IeeeProfile);
            }
            assert_eq!(roles, expected_roles, "{identity}");
            for law in application.operation.laws() {
                let expected_definition = match law.role {
                    LawRole::TextProfile => DefinitionRole::TextProfile.reference(),
                    LawRole::IeeeProfile => DefinitionRole::IeeeProfile.reference(),
                    _ => panic!("unexpected law on {identity}: {:?}", law.role),
                };
                assert_eq!(law.definition, expected_definition, "{identity}");
            }
            assert!(
                !matches!(
                    application.operation.mode(),
                    Some(OperationMode::TextProfile(_))
                ),
                "{identity}: profile belongs to the law, not the mode"
            );
            assert_eq!(
                application.operation.mode(),
                rounding.map(OperationMode::Rounding).as_ref(),
                "{identity}"
            );
        }
    }
    assert_eq!(
        all.iter()
            .filter(|application| application.operator == Operator::Convert)
            .count(),
        12,
        "only the twelve expected text/string conversions are built"
    );
    assert_eq!(
        graph.requirements().len(),
        0,
        "no conversion body obligation"
    );
    for application in all.iter().filter(|application| {
        application
            .operation
            .identity()
            .starts_with("filament.op.text.to_")
            || application
                .operation
                .identity()
                .starts_with("filament.op.string.to_")
    }) {
        assert_eq!(application.arguments.len(), 1);
        let MemberTerm::Leaf(LeafTerm::Reference { target }) = &application.arguments[0] else {
            unreachable!("checked above")
        };
        assert!(target.admitted().is_some(), "reference to source parameter");
    }
}

/// FR-046-AC-5: a carried Rational denominator above two and a variable-scale
/// carried Decimal sum pass through the same prefix proofs as their scalar
/// families.
#[trace("FR-046-AC-5")]
#[test]
fn carried_sum_rational_and_variable_scale_decimal_checks() {
    let graph = check(&format!(
        "{UNITS}\
         type RatCarrier = Quantity<ms, Rational[-1, 1; 3, 3]>;\n\
         type DecCarrier = Quantity<ms, Decimal[-2, 2; 1, 3; exact]>;\n\
         function rational_sum using v(xs: Sequence<RatCarrier>[1, 1]): RatCarrier pure {{ sum<RatCarrier>(q in xs: q) }}\n\
         function decimal_sum using v(xs: Sequence<DecCarrier>[1, 1]): DecCarrier pure {{ sum<DecCarrier>(q in xs: q) }}\n"
    ))
    .unwrap_or_else(|refusals| panic!("carried sums check: {refusals:?}"));
    let sums: Vec<_> = applications(&graph)
        .into_iter()
        .filter(|application| {
            application.operation.identity() == "filament.op.collection.sum.carried_quantity"
        })
        .collect();
    assert_eq!(
        sums.len(),
        2,
        "both sums lower through the carried operation"
    );
}

#[trace("FR-046-AC-5")]
#[test]
fn carried_sum_prefixes_outside_their_authored_carriers_refuse() {
    let refusals = check(&format!(
        "{UNITS}\
         type RatCarrier = Quantity<ms, Rational[1, 1; 3, 3]>;\n\
         type DecCarrier = Quantity<ms, Decimal[-2, 2; 1, 3; exact]>;\n\
         function rational_sum using v(xs: Sequence<RatCarrier>[2, 2]): RatCarrier pure {{ sum<RatCarrier>(q in xs: q) }}\n\
         function decimal_sum using v(xs: Sequence<DecCarrier>[2, 2]): DecCarrier pure {{ sum<DecCarrier>(q in xs: q) }}\n"
    ))
    .expect_err("the two-element prefixes leave their authored carrier domains");
    assert_eq!(refusals.len(), 2, "both carried sums require a proof");
    assert!(refusals.iter().all(|refusal| {
        refusal.cause.code() == Code::UndefinedExpression
            && refusal.cause.cause() == Some("unproved-range")
    }));
}

#[trace("TC-1196", "FR-093-AC-35")]
#[test]
fn exact_decimal_conversion_retains_text_law_and_exact_mode() {
    let graph = check(
        "function exact_decimal using v(t: Text[0, 64; unicode-scalars]): Decimal[0, 1000; 0, 2; exact] pure { convert<Decimal[0, 1000; 0, 2; exact]>(t) }",
    )
    .expect("the exact decimal conversion checks");
    let all = applications(&graph);
    let [application] = all.as_slice() else {
        panic!("one checked conversion application");
    };
    assert_eq!(
        application.operation.identity(),
        "filament.op.text.to_decimal"
    );
    assert_eq!(
        application.operation.mode(),
        Some(&OperationMode::Rounding(
            filament_exact::RoundingMode::Exact
        ))
    );
    assert_eq!(application.operation.laws().len(), 1);
    assert_eq!(application.operation.laws()[0].role, LawRole::TextProfile);
    assert_eq!(
        application.operation.laws()[0].definition,
        DefinitionRole::TextProfile.reference()
    );
    assert_eq!(graph.requirements().len(), 0, "no body obligation");
}

#[trace("TC-1196", "FR-093-AC-47")]
#[test]
fn text_conversion_inside_equality_references_the_convert_node() {
    let graph =
        check("function g using v(t: Text[0, 8; nfc]): Boolean pure { convert<Integer>(t) = 3 }")
            .expect("the converted equality checks");
    let all = nodes(&graph);
    let converted: Vec<_> = all
        .iter()
        .filter(|node| {
            matches!(node.body(), BodyTerm::Application(term)
                if term.operation.identity() == "filament.op.text.to_integer")
        })
        .collect();
    assert_eq!(converted.len(), 1, "one text-to-integer node");
    let equality: Vec<_> = all
        .iter()
        .filter_map(|node| match node.body() {
            BodyTerm::Application(term)
                if term.operation.identity() == "filament.op.integer.eq" =>
            {
                Some(term)
            }
            _ => None,
        })
        .collect();
    assert_eq!(equality.len(), 1, "one integer equality");
    assert_eq!(equality[0].operator, Operator::Binary);
    assert_eq!(equality[0].arguments.len(), 2);
    let MemberTerm::Leaf(LeafTerm::Reference {
        target: converted_ref,
    }) = &equality[0].arguments[0]
    else {
        panic!("first equality argument references the conversion");
    };
    assert_eq!(converted_ref.admitted(), Some(&converted[0].key()));
    assert!(!all.iter().any(|node| {
        matches!(node.body(), BodyTerm::Application(term)
            if term.operation.identity() == "filament.op.numeric.convert")
    }));
}

#[trace("TC-1196", "FR-093-AC-47", "FR-093-AC-66")]
#[test]
fn text_to_non_numeric_targets_is_refused_as_operator_ineligible() {
    assert_refused(
        "function f using v(t: Text[0, 8; nfc]): Boolean pure { convert<Boolean>(t) }",
        Code::IllTyped,
        "operator-ineligible",
    );
    assert_refused(
        "function f using v(t: Text[0, 8; nfc]): Text[0, 4; nfc] pure { convert<Text[0, 4; nfc]>(t) }",
        Code::IllTyped,
        "operator-ineligible",
    );
    assert_refused(
        "function f using v(s: String): Text[0, 8; nfc] pure { convert<Text[0, 8; nfc]>(s) }",
        Code::IllTyped,
        "operator-ineligible",
    );
    assert_refused(
        "function f using v(t: Text[0, 64; unicode-scalars]): String pure { convert<String>(t) }",
        Code::IllTyped,
        "operator-ineligible",
    );
    assert_refused(
        &format!(
            "{UNITS}function f using v(t: Text[0, 64; unicode-scalars]): Quantity<ms, Int[0, 99]> pure {{ convert<Quantity<ms, Int[0, 99]>>(t) }}"
        ),
        Code::IllTyped,
        "operator-ineligible",
    );
}

#[trace("TC-1196", "FR-093-AC-47", "FR-093-AC-66")]
#[test]
fn conversion_to_the_same_text_type_is_an_identity_without_a_node() {
    let graph = check(
        "function f using v(t: Text[0, 64; unicode-scalars]): Boolean pure { convert<Text[0, 64; unicode-scalars]>(t) = t }",
    )
    .expect("same-type conversion is identity");
    let all = applications(&graph);
    let [equality] = all.as_slice() else {
        panic!("only the parent equality application is lowered");
    };
    assert_eq!(equality.operation.identity(), "filament.op.text.eq");
    let [MemberTerm::Leaf(LeafTerm::Reference { target: first }), MemberTerm::Leaf(LeafTerm::Reference { target: second })] =
        equality.arguments.as_slice()
    else {
        panic!("both parent operands reference the original parameter");
    };
    assert_eq!(
        first, second,
        "the identity conversion leaves the operand reference intact"
    );
}

/// FR-093-AC-66: a bare Decimal or Rational target fails in S1 at the
/// closing angle bracket, before type checking or lowering can begin.
#[trace("TC-1196", "FR-093-AC-66")]
#[test]
fn bare_decimal_and_rational_conversion_targets_fail_at_s1() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    for (target, expression) in [
        ("Decimal", "convert<Decimal>(t)"),
        ("Rational", "convert<Rational>(t)"),
    ] {
        let source = unit_text(&format!(
            "function f using v(t: Text[0, 64; unicode-scalars]): Boolean pure {{ {expression} }}"
        ));
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            SourceIdentity::new("test", "bare-numeric-conversion"),
            "text-conversion.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("the source bytes admit");
        assert!(!parsed.is_admissible(), "bare {target} fails during S1");
        let [diagnostic] = parsed.diagnostics() else {
            panic!("one S1 refusal for {target}: {:?}", parsed.diagnostics());
        };
        assert_eq!(diagnostic.phase, fsl_foundation::Phase::Parse);
        assert_eq!(diagnostic.code, fsl_cst::CompleteCode::InvalidSyntax);
        assert_eq!(diagnostic.cause, fsl_cst::CompleteCause::UnexpectedToken);
        let span = diagnostic.byte_span().expect("the token has a source span");
        assert_eq!(&source[span.start..span.end], ">");
    }
}

/// FR-093-AC-66: a bound-less Decimal passed through the expression-check
/// API is refused before a text conversion node can be produced.
#[trace("TC-1196", "FR-093-AC-66")]
#[test]
fn a_boundless_decimal_target_is_refused_by_standalone_expression_check() {
    let graph = check("function anchor using v(): Boolean pure { true }")
        .expect("the anchor package checks");
    let text_type = ValueType::Text(
        TextType::new(0, 64, TextProfile::UnicodeScalars).expect("bounded text type"),
    );
    let expression = Expression::convert(
        TypeForm::builtin(
            BuiltinType::Decimal,
            fsl_foundation::Span { start: 0, end: 0 },
        ),
        Expression::name("t"),
    );
    let refusal = graph
        .check_expression(
            vec![("t".to_owned(), text_type)],
            &expression,
            None,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect_err("a bare Decimal target has no value bounds");
    assert_eq!(refusal.cause.code(), Code::IllTyped);
    assert_eq!(refusal.cause.cause(), Some("type-mismatch"));
}
