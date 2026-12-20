// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-174 (FR-068-AC-5): `CheckedPackage::call` and `CheckedPackage::evaluate`,
//! this crate's public runtime entry points, exercised together with the
//! checking pipeline that produces their `CheckedPackage`/`CheckedExpression`
//! inputs (`PackageDeclarations::check`, `CheckedGraph::check_expression`,
//! `CheckedPackage::link`) -- an integration test, allowed to reach both the
//! `forms`-owned fixture types (`FunctionDeclaration`, `Expression`,
//! `BinaryOperator`) and this crate's checking/evaluation pipeline in the
//! same file.
//!
//! `evaluated_call_slots_are_stable_across_declaration_order` checks that a
//! standalone expression calling into a declared function resolves to the
//! correct result regardless of the package's declaration order:
//! `evaluate`'s `Machine` resizes each callee's frame from that function's
//! own evaluation-slot count (`evaluate.rs`'s `frame.resize(callable.
//! slots.max(frame.len()), None)`), so a count that leaked from a different
//! function surfaces here as a wrong or undefined result. `two`'s body needs
//! a `let`-bound local beyond its two parameters, discriminating it from
//! `one`'s smaller slot count.

use filament_eval::FamilyOutcome;
use filament_eval::{CallFailure, Evaluation};
use filament_exact::{CancelCause, Integer, Outcome, Stop};
use filament_exact::{Value, ValueType};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_forms::{BinaryOperator, Expression, FunctionDeclaration};
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{CheckCause, PackageDeclarations, SemanticCheckRefusal};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::support::route;

/// FR-090: `CheckedPackage::call`/`evaluate` return `Evaluation { outcome:
/// FamilyOutcome, .. }` (FR-090-OQ-3, ruled option A); every fixture in this
/// file completes, so extracting `Evaluated`'s kernel outcome is all these
/// tests need.
fn evaluated(evaluation: Evaluation) -> filament_exact::Outcome<Value> {
    match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => outcome,
        other => panic!("expected FamilyOutcome::Evaluated(_), got {other:?}"),
    }
}

/// One parameter, no `let`: the minimal shape.
fn function_one() -> FunctionDeclaration {
    FunctionDeclaration::new(
        "one",
        vec![(
            "a".to_owned(),
            crate::support::type_form::type_form(&ValueType::Integer),
        )],
        crate::support::type_form::type_form(&ValueType::Integer),
        None,
        Expression::name("a".to_owned()),
    )
}

/// Two parameters and one `let`-bound local: deliberately a different
/// parameter count and slot shape from [`function_one`], matching the
/// fixture `value::expression::mod`'s own retained test still uses.
fn function_two() -> FunctionDeclaration {
    FunctionDeclaration::new(
        "two",
        vec![
            (
                "a".to_owned(),
                crate::support::type_form::type_form(&ValueType::Integer),
            ),
            (
                "b".to_owned(),
                crate::support::type_form::type_form(&ValueType::Integer),
            ),
        ],
        crate::support::type_form::type_form(&ValueType::Integer),
        None,
        Expression::let_in(
            "x".to_owned(),
            Expression::binary(
                BinaryOperator::Add,
                Expression::name("a".to_owned()),
                Expression::name("b".to_owned()),
            ),
            Expression::name("x".to_owned()),
        ),
    )
}

fn declarations(functions: Vec<FunctionDeclaration>) -> PackageDeclarations {
    {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = functions;
        declarations
    }
}

fn declarations_with_source(
    functions: Vec<FunctionDeclaration>,
    source: fsl_foundation::source::provenance::RawSourceRef,
) -> PackageDeclarations {
    {
        let mut declarations = PackageDeclarations::new(
            source,
            "same-package".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = functions;
        declarations
    }
}

/// FR-049-AC-1 / TC-136 H5: expression ownership is tied to the exact checked
/// graph, even when two graphs use the same package name.
#[trace("FR-049-AC-1", "TC-136")]
#[test]
fn evaluate_refuses_expression_from_another_checked_graph() {
    let source_a = fsl_foundation::source::provenance::RawSourceRef::new("test", "graph-a")
        .expect("source A is valid");
    let source_b = fsl_foundation::source::provenance::RawSourceRef::new("test", "graph-b")
        .expect("source B is valid");
    let graph_a = declarations_with_source(vec![function_one()], source_a)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("package A checks");
    let graph_b = declarations_with_source(vec![function_one()], source_b)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("package B checks");
    let expression_a = graph_a
        .check_expression(
            Vec::new(),
            &Expression::integer(7_i64),
            Some(&ValueType::Integer),
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect("expression A checks against package A");
    let expression_b = graph_b
        .check_expression(
            Vec::new(),
            &Expression::integer(11_i64),
            Some(&ValueType::Integer),
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect("expression B checks against package B");
    let package_a = link(graph_a);
    let package_b = link(graph_b);
    let objects = ObjectEnvironment::default();

    let bounds = route::bounds();

    let mut ctx_a = route::root(&bounds);
    let Outcome::Completed(Value::Integer(value)) = evaluated(
        package_a
            .evaluate(&expression_a, Vec::new(), &objects, &mut ctx_a)
            .expect("an expression evaluates through its own package"),
    ) else {
        panic!("an expression evaluates through its own package");
    };
    assert_eq!(value, Integer::from(7_i64));

    let bounds = route::bounds();

    let mut ctx = route::root(&bounds);
    let failure = package_b
        .evaluate(&expression_a, Vec::new(), &objects, &mut ctx)
        .expect_err("a foreign checked expression must be refused before evaluation");
    let CallFailure::Admission(failure) = failure else {
        panic!("foreign expression must be a typed admission refusal: {failure:?}");
    };
    let filament_eval::CallAdmissionFailure::Refused(record) = *failure else {
        panic!("foreign expression admission must be a refusal: {failure:?}");
    };
    assert_eq!(record.record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.record.catalog.cause(), "foreign-checked-expression");
    assert_eq!(
        ctx.stop_record(None).steps,
        0,
        "the refusal takes no evaluation dispatch"
    );

    let bounds = route::bounds();

    let mut ctx_b = route::root(&bounds);
    let Outcome::Completed(Value::Integer(value)) = evaluated(
        package_b
            .evaluate(&expression_b, Vec::new(), &objects, &mut ctx_b)
            .expect("package B's own expression evaluates"),
    ) else {
        panic!("package B's own expression evaluates");
    };
    assert_eq!(value, Integer::from(11_i64));
}

/// ADR-013 T-1 (FR-087): the S4 link step, over an empty
/// dependency closure -- every fixture here declares no import, so E4
/// never has a real dependency to populate (see [`CheckedPackage`]'s own
/// `dependencies` field doc).
fn link(graph: SourceCheckedGraph) -> CheckedPackage {
    CheckedPackage::link(graph)
}

/// TC-174 steps 1-4: `CheckedPackage::call` resolves each function by
/// name, not position -- the same fixture, called through the public
/// runtime entry point in both declaration orders, must produce the
/// same result each time.
#[trace("TC-174", "FR-068-AC-5")]
#[test]
fn call_resolves_by_name_regardless_of_declaration_order() {
    let objects = ObjectEnvironment::default();
    for functions in [
        vec![function_one(), function_two()],
        vec![function_two(), function_one()],
    ] {
        let package = link(
            declarations(functions)
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_eval::value::S6aRewardEvaluator,
                )
                .unwrap(),
        );
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let one = package
            .call(
                &QualifiedName::unqualified(
                    "one",
                    &crate::support::kernel::bounds(),
                    &crate::support::kernel::storage(),
                )
                .unwrap(),
                vec![Value::Integer(Integer::from(5_i64))],
                &objects,
                &mut ctx,
            )
            .unwrap();
        assert_eq!(
            format!("{:?}", evaluated(one)),
            format!(
                "{:?}",
                Outcome::Completed(Value::Integer(Integer::from(5_i64)))
            )
        );
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let two = package
            .call(
                &QualifiedName::unqualified(
                    "two",
                    &crate::support::kernel::bounds(),
                    &crate::support::kernel::storage(),
                )
                .unwrap(),
                vec![
                    Value::Integer(Integer::from(3_i64)),
                    Value::Integer(Integer::from(4_i64)),
                ],
                &objects,
                &mut ctx,
            )
            .unwrap();
        assert_eq!(
            format!("{:?}", evaluated(two)),
            format!(
                "{:?}",
                Outcome::Completed(Value::Integer(Integer::from(7_i64)))
            )
        );
    }
}

/// TC-174 steps 1-4: a standalone expression that calls into a declared
/// function, checked and evaluated through the public
/// `CheckedGraph::check_expression`/`CheckedPackage::evaluate` pair,
/// resolves to the correct result regardless of the package's declaration
/// order. `two`'s body needs a `let`-bound local beyond its two parameters,
/// so a declaration-order bug that hands it `one`'s (smaller) slot count
/// produces a wrong or undefined result here, not a passing one.
#[trace("TC-174", "FR-068-AC-5")]
#[test]
fn evaluated_call_slots_are_stable_across_declaration_order() {
    let objects = ObjectEnvironment::default();
    for functions in [
        vec![function_one(), function_two()],
        vec![function_two(), function_one()],
    ] {
        let graph = declarations(functions)
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap();
        let call_one = graph
            .check_expression(
                Vec::new(),
                &Expression::call("one".to_owned(), vec![Expression::integer(5_i64)]),
                Some(&ValueType::Integer),
                CheckMode::Linked,
                CheckingLimits::default(),
            )
            .unwrap();
        let call_two = graph
            .check_expression(
                Vec::new(),
                &Expression::call(
                    "two".to_owned(),
                    vec![Expression::integer(3_i64), Expression::integer(4_i64)],
                ),
                Some(&ValueType::Integer),
                CheckMode::Linked,
                CheckingLimits::default(),
            )
            .unwrap();
        let package = link(graph);

        let bounds = route::bounds();

        let mut ctx = route::root(&bounds);
        let one = package
            .evaluate(&call_one, Vec::new(), &objects, &mut ctx)
            .unwrap();
        assert_eq!(
            format!("{:?}", evaluated(one)),
            format!(
                "{:?}",
                Outcome::Completed(Value::Integer(Integer::from(5_i64)))
            )
        );

        let bounds = route::bounds();

        let mut ctx = route::root(&bounds);
        let two = package
            .evaluate(&call_two, Vec::new(), &objects, &mut ctx)
            .unwrap();
        assert_eq!(
            format!("{:?}", evaluated(two)),
            format!(
                "{:?}",
                Outcome::Completed(Value::Integer(Integer::from(7_i64)))
            )
        );
    }
}

/// TC-174 step 1's refusal fixture: a duplicate function name is
/// refused `CheckCause::AmbiguousName`, unaffected by the split.
#[trace("TC-174", "FR-068-AC-5")]
#[test]
fn duplicate_function_name_is_refused_ambiguous_name() {
    let result = declarations(vec![function_one(), function_one()]).check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    );
    let refusals = result.expect_err("a duplicate name must be refused, not admitted");
    assert!(refusals
        .iter()
        .any(|refusal: &SemanticCheckRefusal| matches!(
            refusal.cause.as_ref(),
            CheckCause::AmbiguousName { name, .. } if name == "one"
        )));
}

/// TC-174 step 1's `InputRefusal` fixture: calling an undeclared name
/// refuses `UnknownFunction`, unaffected by the split.
#[trace("TC-174", "FR-068-AC-5")]
#[test]
fn call_to_an_unknown_function_is_refused() {
    let package = link(
        declarations(vec![function_one()])
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    let objects = ObjectEnvironment::default();
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let result = package.call(
        &QualifiedName::unqualified(
            "missing",
            &crate::support::kernel::bounds(),
            &crate::support::kernel::storage(),
        )
        .unwrap(),
        vec![Value::Integer(Integer::from(1_i64))],
        &objects,
        &mut ctx,
    );
    assert!(matches!(
        result,
        Err(CallFailure::Input(InputRefusal::UnknownFunction(name))) if name == "missing"
    ));
}

/// `CheckedPackage::call` runs the top-level call on the caller's context:
/// two calls of `one(a) = a` on one context both complete and each advances
/// that context's one dispatch counter. A call on a context it created and
/// dropped would leave the caller's counter where it was.
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-5")]
#[test]
fn call_runs_the_top_level_function_call_on_the_callers_context() {
    let objects = ObjectEnvironment::default();
    let package = link(
        declarations(vec![function_one()])
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let mut steps = ctx.stop_record(None).steps;
    for _ in 1..=2_u64 {
        let one = package
            .call(
                &QualifiedName::unqualified(
                    "one",
                    &crate::support::kernel::bounds(),
                    &crate::support::kernel::storage(),
                )
                .unwrap(),
                vec![Value::Integer(Integer::from(5_i64))],
                &objects,
                &mut ctx,
            )
            .unwrap();
        assert_eq!(
            format!("{:?}", evaluated(one)),
            format!(
                "{:?}",
                Outcome::Completed(Value::Integer(Integer::from(5_i64)))
            )
        );
        let after = ctx.stop_record(None).steps;
        assert!(after > steps, "the call dispatches on the caller's context");
        steps = after;
    }
}

/// The caller's cancellation handle reaches the top-level call. The first
/// call of `one(5)` completes; after the handle is cancelled, the second call
/// on the same context stops with the cause before any node runs, located at
/// the function's root.
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-5")]
#[test]
fn a_second_call_after_cancellation_stops_at_its_function_root() {
    let objects = ObjectEnvironment::default();
    let package = link(
        declarations(vec![function_one()])
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let call = |ctx: &mut fsl_eval::context::EvalContext<'_>| {
        package
            .call(
                &QualifiedName::unqualified(
                    "one",
                    &crate::support::kernel::bounds(),
                    &crate::support::kernel::storage(),
                )
                .unwrap(),
                vec![Value::Integer(Integer::from(5_i64))],
                &objects,
                ctx,
            )
            .unwrap()
    };
    let first = call(&mut ctx);
    assert_eq!(first.location, None);
    assert_eq!(
        format!("{:?}", evaluated(first)),
        format!(
            "{:?}",
            Outcome::Completed(Value::Integer(Integer::from(5_i64)))
        )
    );
    bounds.cancel().cancel(CancelCause::Requested);
    let second = call(&mut ctx);
    assert_eq!(
        second.location,
        Some(Location::root(Origin::Body {
            function: "one".to_owned(),
            index: 0,
        }))
    );
    let outcome = evaluated(second);
    assert!(
        matches!(
            outcome,
            Outcome::Stopped(Stop::Cancelled {
                cause: CancelCause::Requested
            })
        ),
        "expected the cancellation stop, got {outcome:?}"
    );
}

/// The refusal `call` returns for `function` on `package`, asserting that it
/// took no evaluation dispatch.
fn refused_call(package: &CheckedPackage, function: &QualifiedName) -> CallFailure {
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let refusal = package
        .call(
            function,
            vec![Value::Integer(Integer::from(1_i64))],
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .expect_err("a handle naming nothing callable is refused");
    assert_eq!(
        ctx.stop_record(None).steps,
        0,
        "a refused handle takes no dispatch"
    );
    refusal
}

/// TC-136 H1: a `QualifiedName` the package does not declare is refused
/// `UnknownFunction` naming it as spelled, with no charge. A qualified name
/// whose last segment is a declared function is no fallback: the lookup does
/// not compare display names or drop the qualifier.
#[trace("TC-136")]
#[test]
fn h1_an_undeclared_name_is_refused_by_the_spelling_given() {
    let package = link(
        declarations(vec![function_one()])
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    for segments in [vec!["missing"], vec!["pkg", "one"], vec!["one", "missing"]] {
        let function = QualifiedName::new(
            segments
                .iter()
                .map(|segment| crate::support::kernel::identifier(*segment).expect("an identifier"))
                .collect(),
        )
        .unwrap();
        assert_eq!(
            refused_call(&package, &function),
            CallFailure::Input(InputRefusal::UnknownFunction(
                function.render_double_colon()
            )),
            "{segments:?}"
        );
    }
}

/// TC-136 H2: the name of a declaration the package holds that is not
/// callable by name gets the same `UnknownFunction` refusal as an undeclared
/// name, naming it, with no charge. The control `one` is callable.
#[trace("TC-136")]
#[test]
fn h2_a_declaration_not_callable_by_name_is_refused_like_an_undeclared_one() {
    let package = link(
        {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![
                function_one(),
                FunctionDeclaration::clause(
                    "internal_guard",
                    vec![],
                    crate::support::type_form::type_form(&ValueType::Boolean),
                    None,
                    Expression::boolean(true),
                    fsl_forms::DeclaredClauseKind::Body,
                ),
            ];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap(),
    );
    assert!(
        package.checker_record().declares_function("internal_guard"),
        "the package holds the declaration, so H2 is not H1"
    );
    let held = QualifiedName::unqualified(
        "internal_guard",
        &crate::support::kernel::bounds(),
        &crate::support::kernel::storage(),
    )
    .unwrap();
    let undeclared = QualifiedName::unqualified(
        "undeclared",
        &crate::support::kernel::bounds(),
        &crate::support::kernel::storage(),
    )
    .unwrap();
    assert_eq!(
        refused_call(&package, &held),
        CallFailure::Input(InputRefusal::UnknownFunction("internal_guard".to_owned()))
    );
    assert_eq!(
        refused_call(&package, &undeclared),
        CallFailure::Input(InputRefusal::UnknownFunction("undeclared".to_owned()))
    );
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    assert!(package
        .call(
            &QualifiedName::unqualified(
                "one",
                &crate::support::kernel::bounds(),
                &crate::support::kernel::storage()
            )
            .unwrap(),
            vec![Value::Integer(Integer::from(1_i64))],
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .is_ok());
}
