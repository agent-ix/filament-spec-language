// SPDX-License-Identifier: AGPL-3.0-or-later
//! State-only admission rejects arithmetic even when control flow cannot reach it.

use fsl_foundation::SourceIdentity;
use fsl_replay::spine::DependencyInput;
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

#[test]
#[trace("FR-495-AC-4", "FSpec-TC-192", "FSpec-FR-147-AC-11")]
fn state_core_refuses_each_division_as_one_function_declaration() {
    let packages = fsl_model_intake::package_input(
        std::iter::empty::<&[u8]>(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("no selected model is needed");
    for body in [
        "a div 3",
        "a rem 3",
        "a mod 3",
        "if true then 1 else (7 div 3)",
    ] {
        let declaration = format!("function f using v(a: Int[0, 9]): Integer pure {{ {body} }}");
        let source = format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.state.core/v1\";\n{declaration}\n");
        let refusal = crate::support::front_end::checked(
            SourceIdentity::new("state-core-tests", "original:state-only"),
            "state-only.native",
            source.as_bytes(),
            &packages,
            &DependencyInput::default(),
        )
        .expect_err("the state profile does not admit value functions");
        let diagnostics = refusal.outcome_diagnostics();
        assert_eq!(diagnostics.len(), 1, "{body}: {diagnostics:?}");
        assert_eq!(diagnostics[0].code(), "unsupported_construct");
        assert_eq!(diagnostics[0].cause(), Some("declaration-form"));
        let region = refusal
            .region()
            .expect("the refused declaration has its source locus");
        let start = usize::try_from(region.start()).unwrap();
        let end = usize::try_from(region.end()).unwrap();
        assert_eq!(&source[start..end], declaration, "{body}");
        assert!(diagnostics[0].message().contains("filament.state.core/v1"));
        let value_source = source.replace(
            "profile v = \"filament.state.core/v1\";",
            "profile v = \"filament.value.complete/v1\";\nprofile law = \"filament.value.integer-division.euclidean/v1\";",
        );
        let checked = crate::support::front_end::checked(
            SourceIdentity::new("state-core-tests", "original:value-counterpart"),
            "value-counterpart.native",
            value_source.as_bytes(),
            &packages,
            &DependencyInput::default(),
        )
        .expect("the value profile admits the same function body");
        use fsl_eval::value::CheckedPackageEvaluation;
        use fsl_foundation::QualifiedName;
        let evaluated = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            checked.package().call(
                &QualifiedName::unqualified("f", ctx.bounds(), ctx.builder()).unwrap(),
                vec![filament_exact::Value::Integer(fixture_integer_value(8))],
                &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
                ctx,
            )
        })
        .expect("the checked counterpart runs");
        let filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
            filament_exact::Value::Integer(value),
        )) = evaluated.outcome
        else {
            panic!("the value function must complete: {evaluated:?}");
        };
        let expected = if body.starts_with("if") { 1_i64 } else { 2_i64 };
        assert_eq!(value.fixture_to_string(), expected.to_string(), "{body}");
    }
}

/// FSpec TC-192 DIV-17/18: all three state-clause bodies keep operator loci,
/// including dead branches; the paired function test above keeps declaration loci.
#[test]
#[trace("FR-495-AC-4", "FSpec-TC-192", "FSpec-FR-147-AC-11")]
fn state_core_locates_live_and_dead_division_in_each_state_clause() {
    let packages = fsl_model_intake::package_input(
        std::iter::empty::<&[u8]>(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the object is declared in the unit");
    for (kind, target) in [
        ("invariant", "Cell at current"),
        ("pre", "Cell::bump"),
        ("post", "Cell::bump"),
    ] {
        let mut cases = Vec::new();
        for operator in ["div", "rem", "mod"] {
            let expression = format!("7 {operator} 3");
            cases.push((format!("{expression} = 0"), operator));
            cases.push((
                format!("(if true then 1 else ({expression})) = 0"),
                operator,
            ));
        }
        // The operator inside a chain and under a negated operand.
        cases.push(("1 + 7 div 3 * 2 = 0".to_owned(), "div"));
        cases.push(("-7 mod 3 = 0".to_owned(), "mod"));
        for (body, operator) in cases {
            let source = format!(
                    "language \"ix:native\" edition \"1-draft\";\n\
                     profile v = \"filament.state.core/v1\";\n\
                     object Cell {{ n: Int[0, 9]; population cells; operation bump(): Boolean modifies self.n; }}\n\
                     {kind} Rule using v on {target} {{ {body} }}\n"
                );
            let refusal = crate::support::front_end::checked(
                SourceIdentity::new("state-core-tests", "original:state-clause"),
                "state-clause.native",
                source.as_bytes(),
                &packages,
                &DependencyInput::default(),
            )
            .expect_err("state clauses do not admit integer division");
            let diagnostics = refusal.outcome_diagnostics();
            assert_eq!(diagnostics.len(), 1, "{kind}, {body}: {diagnostics:?}");
            assert_eq!(diagnostics[0].code(), "unsupported_construct");
            assert_eq!(diagnostics[0].cause(), Some("expression-form"));
            let region = refusal.region().expect("the operator has its source locus");
            let start = usize::try_from(region.start()).unwrap();
            let end = usize::try_from(region.end()).unwrap();
            assert_eq!(&source[start..end], operator, "{kind}, {body}");
            assert!(diagnostics[0].message().contains("filament.state.core/v1"));
        }
    }
}

/// The complete-value half of DIV-17 retains the division operator's own
/// source span, and product precedence determines the authored result.
#[test]
#[trace("FR-495-AC-4", "FR-091-AC-39", "FSpec-TC-192", "FSpec-FR-147-AC-11")]
fn complete_value_div17_preserves_results_and_operator_spans() {
    use filament_checked::NodeKind;
    use fsl_eval::value::CheckedPackageEvaluation;
    use fsl_foundation::QualifiedName;

    let packages = fsl_model_intake::package_input(
        std::iter::empty::<&[u8]>(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("no selected model is needed");
    for law in ["truncating", "floor", "euclidean"] {
        for (body, operator, expected) in [
            ("1 + 7 div 3 * 2", "div", 5_i64),
            ("7 rem 3", "rem", 1),
            ("-7 mod 3", "mod", 2),
        ] {
            let source = format!(
                "language \"ix:native\" edition \"1-draft\";\n\
                 profile v = \"filament.value.complete/v1\";\n\
                 profile law = \"filament.value.integer-division.{law}/v1\";\n\
                 function f using v(): Integer pure {{ {body} }}\n"
            );
            let parsed = fsl_cst::parse(
                &fsl_cst::ParserContext::new(),
                SourceIdentity::new("state-core-tests", "original:complete-division"),
                "complete-division.native",
                source.as_bytes(),
                fsl_cst::SyntaxLimits::default(),
            )
            .expect("the complete-value source parses");
            assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
            let forms = fsl_forms::build_unit(&parsed).expect("the source forms build");
            let [form] = forms.forms() else {
                panic!("one authored function");
            };
            let fsl_forms::DeclarationForm::Function(function_form) = form.form() else {
                panic!("the authored declaration is a function");
            };
            let spans = &function_form.spans().expect("retained source spans").body;
            let checked = crate::support::front_end::checked(
                SourceIdentity::new("state-core-tests", "original:complete-division"),
                "complete-division.native",
                source.as_bytes(),
                &packages,
                &DependencyInput::default(),
            )
            .expect("the complete-value source checks");
            let graph = checked.package().checker_record();
            let function = graph
                .checked()
                .functions()
                .function_state(0)
                .expect("the authored function");
            let mut pending = vec![function.body()];
            let mut operators = 0;
            while let Some(node) = pending.pop() {
                if matches!(node.kind(), NodeKind::IntegerDivision { .. }) {
                    let region = spans
                        .operator_span_at(node.location())
                        .expect("the authored operator");
                    let start = region.start;
                    let end = region.end;
                    assert_eq!(&source[start..end], operator, "{law}, {body}");
                    let expected_start = source.find(body).unwrap() + body.find(operator).unwrap();
                    assert_eq!(start, expected_start, "{law}, {body}");
                    assert_eq!(end, expected_start + operator.len(), "{law}, {body}");
                    operators += 1;
                }
                pending.extend(node.children());
            }
            assert_eq!(operators, 1, "{law}, {body}: one division operator");
            let evaluation = fsl_eval::simulation::test_route::with_ctx(|ctx| {
                checked.package().call(
                    &QualifiedName::unqualified("f", ctx.bounds(), ctx.builder()).unwrap(),
                    Vec::new(),
                    &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
                    ctx,
                )
            })
            .expect("the complete-value function runs");
            let filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                filament_exact::Value::Integer(value),
            )) = evaluation.outcome
            else {
                panic!("{law}, {body}: the integer result must complete: {evaluation:?}");
            };
            assert_eq!(
                value.fixture_to_string(),
                expected.to_string(),
                "{law}, {body}"
            );
        }
    }
}

/// The slash legs of DIV-18 distinguish the expected rational context from
/// state-only admission, and locate each refusal at the first slash.
#[test]
#[trace(
    "FR-495-AC-6",
    "FSpec-TC-192",
    "FSpec-FR-044-AC-3",
    "FSpec-FR-044-AC-9"
)]
fn clause_slash_refusals_locate_the_operator_under_each_profile() {
    let packages = fsl_model_intake::package_input(
        std::iter::empty::<&[u8]>(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the object is declared in the unit");
    for (kind, target) in [
        ("invariant", "Cell at current"),
        ("pre", "Cell::bump"),
        ("post", "Cell::bump"),
    ] {
        for profile in ["filament.state.core/v1", "filament.value.complete/v1"] {
            for body in [
                "7 / 3 = rational(7, 3)",
                "7 / 3 = 7 / 3",
                "if true then true else (7 / 3 = rational(7, 3))",
                "if true then true else (7 / 3 = 7 / 3)",
            ] {
                let source = format!(
                    "language \"ix:native\" edition \"1-draft\";\n\
                     profile v = {profile:?};\n\
                     object Cell {{ n: Int[0, 9]; population cells; operation bump(): Boolean modifies self.n; }}\n\
                     {kind} Rule using v on {target} {{ {body} }}\n"
                );
                let result = crate::support::front_end::checked(
                    SourceIdentity::new("state-core-tests", "original:clause-slash"),
                    "clause-slash.native",
                    source.as_bytes(),
                    &packages,
                    &DependencyInput::default(),
                );
                if profile == "filament.value.complete/v1" && body.contains("rational") {
                    let checked = result.expect("the complete profile admits a rational peer");
                    assert_eq!(checked.package().checked().state_clauses().len(), 1);
                } else {
                    let refusal = result.expect_err("integer slash without promotion refuses");
                    let diagnostics = refusal.outcome_diagnostics();
                    assert_eq!(diagnostics.len(), 1, "{profile}, {kind}, {body}");
                    assert_eq!(diagnostics[0].code(), "ill_typed");
                    assert_eq!(diagnostics[0].cause(), Some("type-mismatch"));
                    let region = refusal.region().expect("the slash has its source locus");
                    let expected = source.find("7 / 3").unwrap() + 2;
                    assert_eq!(usize::try_from(region.start()).unwrap(), expected);
                    assert_eq!(usize::try_from(region.end()).unwrap(), expected + 1);
                }
            }
        }
    }
}
