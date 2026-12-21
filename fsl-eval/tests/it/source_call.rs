// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-091-AC-13 (TC-399): a function compiled from complete-V1 source text
//! through S1, S2 and the assembler is checked, linked and called by name.

use crate::support::kernel::same_outcome;
use crate::support::route;
use filament_eval::FamilyOutcome;
use filament_eval::{CallFailure, Evaluation, ExecutionBackendChoice, SessionLimits};
use filament_exact::{
    Cancel, CancelCause, DivisionProfile, Integer, Outcome, SemanticStop, Stop, Undefined, Value,
    ValueType,
};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::execution::{ExecuteLimits, ExecuteRequest, ExecuteSelection, SuppliedBackends};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    admit_integer_division, BodyTerm, CheckCause, LawRole, PackageDeclarations,
};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::value::DefinitionRole;
use ix_trace_rs::trace;

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    type Digit = Int[0, 9];\n\
    function inc using v(x: Digit): Int[0, 10] pure { x + 1 }\n\
    function two using v(): Int[0, 10] pure { inc(1) }\n";

#[trace("FR-091-AC-12", "FR-091-AC-13", "TC-399")]
#[test]
fn a_function_compiled_from_source_is_called_by_name() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        UNIT.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the assembler builds the package declarations");
    let digit = ValueType::Int(
        filament_exact::IntegerInterval::construct(
            0_i64.into(),
            9_i64.into(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
    );
    assert_eq!(declarations.aliases, [("Digit".to_owned(), digit)]);
    let names: Vec<&str> = declarations
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(names, ["inc", "two"]);
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    );
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation = package
        .call(
            &QualifiedName::unqualified(
                "two",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("two is an identifier"),
            Vec::new(),
            &ObjectEnvironment::default(),
            &mut meter,
        )
        .expect("the call runs");
    let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
        panic!("a kernel outcome, not {:?}", evaluation.outcome);
    };
    assert!(
        same_outcome(
            &outcome,
            &Outcome::Completed(Value::Integer(Integer::from(2_i64)))
        ),
        "{outcome:?}"
    );
}

/// Partial TC-1121 no-std guard: these AC-4 calls cannot return Unsupported.
#[test]
fn fr403_value_call_vectors_never_return_unsupported() {
    let package = package_with_truncating_division(
        "type Digit = Int[0, 9];\n\
         function bottom(): Integer pure { 3 }\n\
         function c2(): Integer pure { bottom() }\n\
         function c1(): Integer pure { c2() }\n\
         function countFixture(x: Digit): Integer pure { c1() }\n\
         function plusOne(x: Digit): Integer pure { x + 1 }\n\
         function d using v(x: Digit): Integer pure { 10 div x }\n\
         function f(x: Digit): Boolean pure { true }",
    );
    let integer = |n: i64| Value::Integer(Integer::from(n));
    let execute = |name, arguments, cancel: &Cancel| {
        let mut run = SuppliedRun::new(
            SuppliedLimits::default(),
            route::bounds(),
            route::builder(route::STORAGE_BYTES),
        )
        .expect("supplied run initializes");
        no_std_call(&package, name, arguments, &mut run, cancel)
    };

    let cancel = Cancel::new();
    let _count = assert_no_unsupported(execute("count", vec![integer(3)], &cancel), "count(3)");
    let _division = assert_no_unsupported(execute("d", vec![integer(0)], &cancel), "d(0)");
    let _domain = assert_no_unsupported(execute("f", vec![integer(10)], &cancel), "f(10)");
    let _arity = assert_no_unsupported(
        execute("f", vec![integer(3), integer(4)], &cancel),
        "f(3, 4)",
    );

    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    let _cancelled = assert_no_unsupported(
        execute("f", vec![integer(3)], &cancelled),
        "f(3) with a cancelled meter handle",
    );

    let supplied_cancel = Cancel::new();
    supplied_cancel.cancel(CancelCause::Requested);
    let mut supplied = SuppliedRun::new(
        SuppliedLimits::default(),
        filament_exact::Bounds::new(route::LIMITS, supplied_cancel),
        route::builder(route::STORAGE_BYTES),
    )
    .expect("supplied run initializes");
    let _supplied_cancelled = assert_no_unsupported(
        no_std_call(&package, "f", vec![integer(3)], &mut supplied, &cancel),
        "f(3) with a cancelled supplied-value run",
    );

    let _plus_one_out = assert_no_unsupported(
        execute("plusOne", vec![integer(10)], &cancel),
        "x + 1 with x = 10",
    );
    let _plus_one_in = assert_no_unsupported(
        execute("plusOne", vec![integer(3)], &cancel),
        "x + 1 with x = 3",
    );
    let _protocol_reference = assert_no_unsupported(
        super::protocol_reference::no_std_protocol_reference_call(),
        "refers() with protocol Fill",
    );
    let _all_instances = assert_no_unsupported(
        super::model_reference_queries::no_std_all_instances_over_recorded_population(),
        "allInstances over recorded three-member population",
    );
    let _unrecorded_population = assert_no_unsupported(
        super::model_reference_queries::no_std_unrecorded_population_is_wrong_value_kind(),
        "unrecorded Population argument",
    );
    let _absent_state = assert_no_unsupported(
        super::state_model_family::no_std_absent_state_model_lookup(),
        "lookup with absent key and absent undefined",
    );
    let _recursive = assert_no_unsupported(
        super::deep_values::no_std_recursive_count_on_small_stack(),
        "100000-deep recursive count on a 512 KiB stack",
    );
    for run in 0..10 {
        let evaluation = assert_no_unsupported(
            super::reference_adapter::lifecycle::no_std_kernel_loss_vector(),
            &format!("kernel-loss vector run {run}"),
        )
        .unwrap_or_else(|failure| panic!("kernel-loss vector run {run} failed: {failure:?}"))
        .unwrap_or_else(|| panic!("kernel-loss vector run {run} did not evaluate"));
        assert!(
            !evaluation.losses.is_empty(),
            "kernel-loss vector run {run} lost its loss record"
        );
    }
}

fn assert_no_unsupported<T>(
    result: Result<T, CallFailure>,
    case: &str,
) -> Result<Option<T>, CallFailure> {
    match result {
        Err(CallFailure::Unsupported(entry)) => {
            panic!("{case} returned CallFailure::Unsupported({entry:?})")
        }
        Ok(value) => Ok(Some(value)),
        Err(failure) => Err(failure),
    }
}

/// The unit's package, checked and linked, over source `declarations`.
fn package_of(declarations: &str) -> CheckedPackage {
    package_of_with_mode(declarations, CheckMode::Linked)
}

/// A kernel package with the profile needed by the FR-403 division vector.
fn package_with_truncating_division(declarations: &str) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         {declarations}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the division unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the division unit");
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the assembler builds the division package");
    for function in &mut declarations.functions {
        if function.name == "countFixture" {
            // `count` is a reserved source token, so the checked-package fixture
            // gives the declaration its literal AC name after source assembly.
            function.name = "count".to_owned();
        }
    }
    declarations.integer_division = Some(admitted_integer_division(DivisionProfile::Truncating));
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Kernel,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the division package checks"),
    )
}

fn package_of_with_mode(declarations: &str, mode: CheckMode) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         {declarations}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the assembler builds the package declarations");
    CheckedPackage::link(
        declarations
            .check(
                mode,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    )
}

fn no_std_call(
    package: &CheckedPackage,
    function: &str,
    arguments: Vec<Value>,
    run: &mut SuppliedRun,
    cancel: &Cancel,
) -> Result<Evaluation, CallFailure> {
    let request = ExecuteRequest {
        selection: ExecuteSelection::Function {
            name: QualifiedName::unqualified(
                function,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("function name"),
            arguments,
            environment: ObjectEnvironment::default(),
        },
        backend: ExecutionBackendChoice::Interpreter,
    };
    let meter_bounds = filament_exact::Bounds::new(route::LIMITS, cancel.clone());
    let mut meter = route::root(&meter_bounds);
    let limits = ExecuteLimits {
        prepare: fsl_eval::execution::PrepareLimits::default(),
        session: SessionLimits::default(),
    };
    fsl_eval::execution::execute(
        package,
        &request,
        &SuppliedBackends::default(),
        &limits,
        &mut meter,
        run,
        cancel,
    )
    .map(|executed| executed.evaluation)
}

/// TC-2830: a source function run preserves the same typed
/// sum cause that the clause-run mapping reports as an undefined evaluation.
#[trace("TC-2830", "FR-100-AC-10", "FR-109-AC-14")]
#[test]
fn sum_out_of_domain_same_cause_call_and_clause() {
    let package = package_of_with_mode(
        "type Pos = Int[1, 9];\n\
         type Total = Int[0, 9];\n\
         function amounts using v(): Sequence<Pos>[2, 2] pure { sequence[9, 9] }\n\
         function total using v(): Total pure { sum<Total>(n in amounts(): n) }",
        CheckMode::Kernel,
    );
    let evaluation = package
        .call(
            &QualifiedName::unqualified(
                "total",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("total is an identifier"),
            Vec::new(),
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
        )
        .expect("the function runs under Kernel checking");
    assert!(
        matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                Undefined::SumOutOfDomain
            ))))
        ),
        "the typed cause matches the clause-run cause: {:?}",
        evaluation.outcome
    );
}

/// Whether calling `name` with no arguments completes with `true`.
fn completes_true(package: &CheckedPackage, name: &str) -> bool {
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation = package
        .call(
            &QualifiedName::unqualified(
                name,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("an identifier"),
            Vec::new(),
            &ObjectEnvironment::default(),
            &mut meter,
        )
        .expect("the call runs");
    let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
        panic!("a kernel outcome, not {:?}", evaluation.outcome);
    };
    same_outcome(&outcome, &Outcome::Completed(Value::Boolean(true)))
}

fn operator_declarations(body: &str, parameters: &str, result: &str) -> PackageDeclarations {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function op using v({parameters}): {result} pure {{ {body} }}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "division"),
        "division.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the operator");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 maps the operator");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the assembler retains the selection")
}

/// Evaluator fixtures use Kernel mode so a possibly-zero divisor reaches the
/// runtime. Linked-mode refusal is exercised in `division_law_run`.
fn integer_operator(operator: &str, profile: Option<DivisionProfile>) -> CheckedPackage {
    integer_operator_with_mode(
        operator,
        profile,
        "a: Integer, b: Integer",
        CheckMode::Kernel,
    )
}

fn integer_operator_with_mode(
    operator: &str,
    profile: Option<DivisionProfile>,
    parameters: &str,
    mode: CheckMode,
) -> CheckedPackage {
    let mut declarations = operator_declarations(&format!("a {operator} b"), parameters, "Integer");
    if let Some(profile) = profile {
        declarations.integer_division = Some(admitted_integer_division(profile));
    }
    CheckedPackage::link(
        declarations
            .check(
                mode,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the operator checks"),
    )
}

fn admitted_integer_division(
    profile: DivisionProfile,
) -> filament_checked::integer_division::AdmittedIntegerDivision {
    let role = match profile {
        DivisionProfile::Truncating => DefinitionRole::IntegerDivisionTruncating,
        DivisionProfile::Floor => DefinitionRole::IntegerDivisionFloor,
        DivisionProfile::Euclidean => DefinitionRole::IntegerDivisionEuclidean,
    };
    admit_integer_division(&[role.reference()], None).unwrap()
}

fn call_integer(package: &CheckedPackage, a: i128, b: i128) -> Outcome<Value> {
    let evaluation = package
        .call(
            &QualifiedName::unqualified(
                "op",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap(),
            vec![
                Value::Integer(Integer::from(a)),
                Value::Integer(Integer::from(b)),
            ],
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
        )
        .expect("the call runs");
    match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => outcome,
        other => panic!("expected a kernel outcome, got {other:?}"),
    }
}

#[trace(
    "FR-091-AC-39",
    "FSpec-FR-147-AC-1",
    "FSpec-FR-147-AC-4",
    "FSpec-FR-147-AC-5",
    "FSpec-FR-147-AC-11",
    "TC-394"
)]
#[test]
fn integer_division_operators_follow_each_selected_signed_law() {
    let vectors: [(DivisionProfile, [(i128, i128); 4]); 3] = [
        (
            DivisionProfile::Truncating,
            [(2, 1), (-2, -1), (-2, 1), (2, -1)],
        ),
        (DivisionProfile::Floor, [(2, 1), (-3, 2), (-3, -2), (2, -1)]),
        (
            DivisionProfile::Euclidean,
            [(2, 1), (-3, 2), (-2, 1), (3, 2)],
        ),
    ];
    let pairs = [(7, 3), (-7, 3), (7, -3), (-7, -3)];
    for (profile, expected) in vectors {
        let div = integer_operator("div", Some(profile));
        let rem = integer_operator("rem", Some(profile));
        let modulo = integer_operator("mod", Some(profile));
        for ((a, b), (q, r)) in pairs.into_iter().zip(expected) {
            assert!(same_outcome(
                &call_integer(&div, a, b),
                &Outcome::Completed(Value::Integer(Integer::from(q)))
            ));
            assert!(same_outcome(
                &call_integer(&rem, a, b),
                &Outcome::Completed(Value::Integer(Integer::from(r)))
            ));
            let euclidean = a.rem_euclid(b.abs());
            assert!(same_outcome(
                &call_integer(&modulo, a, b),
                &Outcome::Completed(Value::Integer(Integer::from(euclidean)))
            ));
        }
    }
    let modulo_without_division = integer_operator("mod", None);
    assert!(same_outcome(
        &call_integer(&modulo_without_division, -7, 3),
        &Outcome::Completed(Value::Integer(Integer::from(2_i64)))
    ));
}

#[trace("FR-091-AC-39", "FSpec-FR-147-AC-2", "FSpec-FR-147-AC-5", "TC-394")]
#[test]
fn integer_division_zero_and_signed_minimum_remain_exact() {
    for profile in DivisionProfile::ALL {
        for operator in ["div", "rem", "mod"] {
            let package = integer_operator(operator, Some(profile));
            assert!(same_outcome(
                &call_integer(&package, 7, 0),
                &Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                    Undefined::DivisionByZero
                )))
            ));
        }
        let div = integer_operator("div", Some(profile));
        let expected = crate::kernel::parse_integer("170141183460469231731687303715884105728");
        assert!(same_outcome(
            &call_integer(&div, i128::MIN, -1),
            &Outcome::Completed(Value::Integer(expected))
        ));
        for operator in ["rem", "mod"] {
            let package = integer_operator(operator, Some(profile));
            assert!(same_outcome(
                &call_integer(&package, i128::MIN, -1),
                &Outcome::Completed(Value::Integer(Integer::from(0_i64)))
            ));
        }
    }
}

fn one_check_refusal(
    declarations: PackageDeclarations,
) -> fsl_semantics::check::SemanticCheckRefusal {
    let mut refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("check refuses");
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    refusals.remove(0)
}

#[trace("FR-091-AC-39", "TC-394")]
#[test]
fn complete_value_requires_one_admitted_division_law_but_mod_needs_none() {
    for operator in ["div", "rem"] {
        let refusal = one_check_refusal(operator_declarations(
            &format!("a {operator} b"),
            "a: Integer, b: Integer",
            "Integer",
        ));
        assert_eq!(refusal.cause.code().as_str(), "missing_declaration");
        assert!(matches!(
            refusal.cause.as_ref(),
            CheckCause::MissingSelection {
                role: LawRole::IntegerDivision
            }
        ));
        // The authored operator is the function body's root expression.
        assert!(refusal.location.path().is_empty(), "{refusal:?}");
    }
    integer_operator_with_mode("mod", None, "a: Integer, b: Int[1, 9]", CheckMode::Linked);
}

/// Trace: FR-091-AC-39, TC-394
#[test]
fn integer_operators_refuse_noninteger_operands_and_state_only_dead_branches() {
    for operator in ["div", "rem", "mod"] {
        let mut noninteger = operator_declarations(
            &format!("a {operator} b"),
            "a: Boolean, b: Boolean",
            "Integer",
        );
        noninteger.integer_division = Some(admitted_integer_division(DivisionProfile::Floor));
        let refusal = one_check_refusal(noninteger);
        assert_eq!(refusal.cause.code().as_str(), "ill_typed");
        assert!(matches!(refusal.cause.as_ref(), CheckCause::IllTyped(_)));
        assert!(refusal.location.path().is_empty());

        let mut state_only = operator_declarations(
            &format!("if true then 1 else a {operator} b"),
            "a: Integer, b: Integer",
            "Integer",
        );
        state_only.function_selections.clear();
        state_only.integer_division = Some(admitted_integer_division(DivisionProfile::Floor));
        let refusal = one_check_refusal(state_only);
        assert_eq!(refusal.cause.code().as_str(), "unsupported_construct");
        assert!(matches!(
            refusal.cause.as_ref(),
            CheckCause::ProfileProhibitedOperator(_)
        ));
        assert_eq!(refusal.location.path(), vec![2]);
    }
}

/// Trace: FR-091-AC-39, TC-394
#[test]
fn integer_slash_needs_complete_value_and_a_rational_result_type() {
    let mut state_only = operator_declarations("7 / 3", "", "Rational[0,7;1,3]");
    state_only.function_selections.clear();
    let refusal = one_check_refusal(state_only);
    assert_eq!(refusal.cause.code().as_str(), "unsupported_construct");
    assert!(matches!(
        refusal.cause.as_ref(),
        CheckCause::ProfileProhibitedOperator(fsl_forms::BinaryOperator::Divide)
    ));
    assert!(refusal.location.path().is_empty());
    operator_declarations("7 / 3", "", "Rational[0,7;1,3]")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("complete value with an expected rational admits integer slash");
}

/// FR-495-AC-9 (TC-1284, FSpec TC-192 DIV-18): complete-V1 promotes the
/// integer operands to an exact rational for slash, while an equality gives
/// no expected rational type and refuses at its first slash.
#[trace("FR-495-AC-9", "TC-1284", "FSpec-TC-192")]
#[test]
fn complete_value_slash_promotes_integers_only_with_a_rational_context() {
    let declarations = operator_declarations("7 / 3", "", "Rational[0, 7; 1, 3]");
    let checked = declarations
        .check(
            CheckMode::Kernel,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the expected bounded rational type admits integer slash");
    let package = CheckedPackage::link(checked);
    let evaluation = package
        .call(
            &QualifiedName::unqualified(
                "op",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("op is an identifier"),
            Vec::new(),
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
        )
        .expect("the slash function evaluates");
    assert!(matches!(
        &evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Rational(value)))
            if value == &filament_exact::Rational::from_parts(
                &Integer::from(7_i64),
                &Integer::from(3_i64),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            ).unwrap()
    ));

    let refusals = operator_declarations("7 / 3 = 7 / 3", "", "Boolean")
        .check(
            CheckMode::Kernel,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("without an expected rational type, slash is ill-typed");
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_eq!(refusals[0].cause.code().as_str(), "ill_typed");
    assert_eq!(refusals[0].cause.cause(), Some("type-mismatch"));
    assert_eq!(refusals[0].location.path(), vec![0]);
}

/// FR-495-AC-6 (TC-192 DIV-18): state and complete profiles keep the Rational
/// context of integer slash clauses explicit.
#[trace("FR-495-AC-6", "FSpec-TC-192")]
#[test]
fn state_only_and_complete_clause_slash_keep_the_rational_context_explicit() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let clauses = [
        ("invariant", "invariant I using v on O at current"),
        ("pre", "pre P using v on O::f"),
        ("post", "post Q using v on O::f"),
    ];
    let rational_peer = "7 / 3 = rational(7, 3)";
    let no_rational_peer = "7 / 3 = 7 / 3";
    for (profile, body, should_check) in [
        ("filament.state.core/v1", rational_peer, false),
        ("filament.state.core/v1", no_rational_peer, false),
        ("filament.value.complete/v1", rational_peer, true),
        ("filament.value.complete/v1", no_rational_peer, false),
    ] {
        for (kind, clause) in clauses {
            let text = format!(
                "language \"ix:native\" edition \"1-draft\";\n\
                 profile v = {profile:?};\n\
                 object O {{ operation f(): Boolean; }}\n\
                 {clause} {{ {body} }}\n"
            );
            let parsed = fsl_cst::parse(
                &qsl3309_parser_context,
                fsl_foundation::SourceIdentity::new("a", "state-division"),
                "state-division.native",
                text.as_bytes(),
                fsl_cst::SyntaxLimits::default(),
            )
            .expect("S1 reads state clauses");
            assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
            let unit = fsl_forms::build_unit(&parsed).expect("S2 maps state clauses");
            let declarations = PackageDeclarations::assemble(
                parsed.source().reference().clone(),
                "fixture".to_owned(),
                unit,
                Vec::new(),
                Vec::new(),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("the assembler retains state clauses");
            let result = declarations.check(
                CheckMode::Kernel,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            );
            if should_check {
                let graph = result
                    .unwrap_or_else(|refusals| panic!("{profile}, {kind}, {body}: {refusals:?}"));
                assert_eq!(graph.checked().state_clauses().len(), 1, "{kind}");
                let children = graph.checked().state_clauses()[0].body().root().children();
                assert_eq!(children.len(), 2, "{kind}: equality operands");
                let expected_domain = filament_exact::RationalDomain::construct(
                    filament_exact::IntegerInterval::construct(
                        7_i64.into(),
                        7_i64.into(),
                        &route::bounds(),
                        &route::builder(route::STORAGE_BYTES),
                    )
                    .expect("exact numerator"),
                    filament_exact::IntegerInterval::construct(
                        3_i64.into(),
                        3_i64.into(),
                        &route::bounds(),
                        &route::builder(route::STORAGE_BYTES),
                    )
                    .expect("exact denominator"),
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("exact 7/3 domain");
                assert_eq!(
                    children[0].value_type(),
                    &ValueType::Rational(expected_domain),
                    "{kind}: slash carries exact 7/3"
                );
            } else {
                let refusals = match result {
                    Err(refusals) => refusals,
                    Ok(_) => panic!("{profile}, {kind}, {body} checks"),
                };
                let [refusal] = refusals.as_slice() else {
                    panic!("{profile}, {kind}, {body}: one slash refusal, {refusals:?}");
                };
                assert_eq!(refusal.cause.code().as_str(), "ill_typed", "{kind}");
                assert_eq!(refusal.cause.cause(), Some("type-mismatch"), "{kind}");
                assert_eq!(refusal.location.path(), vec![0], "{kind}: {refusal:?}");
            }
        }
    }
}

/// FR-495-AC-26 (TC-2873): modulo expressions with distinct proved ranges
/// preserve their mathematical values when evaluated.
#[trace("FR-495-AC-26", "TC-2873")]
#[test]
fn integer_modulo_equalities_with_different_ranges_evaluate_literally() {
    for (body, expected) in [("n mod 3 = n mod 2", false), ("n mod 3 != n mod 2", true)] {
        let checked = operator_declarations(body, "n: Int[0, 100]", "Boolean")
            .check(
                CheckMode::Kernel,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("{body}: {refusals:?}"));
        let package = CheckedPackage::link(checked);
        let evaluation = package
            .call(
                &QualifiedName::unqualified(
                    "op",
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("op is an identifier"),
                vec![Value::Integer(Integer::from(4_i64))],
                &ObjectEnvironment::default(),
                &mut route::root(&route::bounds()),
            )
            .expect("the modulo comparison evaluates");
        assert!(
            matches!(
                evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value)))
                    if value == expected
            ),
            "{body}: {:?}",
            evaluation.outcome
        );
    }
}

fn application<'a>(
    graph: &'a SourceCheckedGraph,
    identity: &str,
) -> (&'a fsl_semantics::check::Operation, filament_exact::NodeKey) {
    let nodes: Vec<_> = graph
        .semantic_graph()
        .nodes()
        .filter_map(|node| match node.body() {
            BodyTerm::Application(application) if application.operation.identity() == identity => {
                Some((&application.operation, node.key()))
            }
            _ => None,
        })
        .collect();
    assert_eq!(nodes.len(), 1, "one {identity} application");
    nodes[0].clone()
}

/// Trace: FR-091-AC-39, TC-394
#[test]
fn lowered_division_nodes_keep_the_selected_law_in_their_identity() {
    for profile in DivisionProfile::ALL {
        let mut declarations =
            operator_declarations("a div b", "a: Integer, b: Int[1, 9]", "Integer");
        declarations.integer_division = Some(admitted_integer_division(profile));
        let graph = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("div checks");
        let (operation, _) = application(&graph, "filament.op.integer.div");
        let laws = operation.laws();
        assert_eq!(laws.len(), 1);
        assert_eq!(laws[0].role, LawRole::IntegerDivision);
        assert_eq!(laws[0].definition.identity, profile.definition_identity());
    }

    let mut rem = operator_declarations("a rem b", "a: Integer, b: Int[1, 9]", "Integer");
    rem.integer_division = Some(admitted_integer_division(DivisionProfile::Floor));
    let rem = rem
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("rem checks");
    let (operation, _) = application(&rem, "filament.op.integer.rem");
    assert_eq!(
        operation.laws()[0].definition.identity,
        DivisionProfile::Floor.definition_identity()
    );

    let modulo = operator_declarations("a mod b", "a: Integer, b: Int[1, 9]", "Integer")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("mod checks without division law");
    let (operation, _) = application(&modulo, "filament.op.integer.mod");
    assert!(operation.laws().is_empty());
}

#[trace("FR-091-AC-28", "TC-481")]
#[test]
fn a_source_enum_is_called_through_the_checked_package() {
    let package = package_of(
        "ordered enum Status { READY, DONE }\n\
         function isReady using v(s: Status): Boolean pure { s = Status::READY }\n\
         function ok using v(): Boolean pure { isReady(Status::READY) }\n\
         function later using v(): Boolean pure { Status::READY < Status::DONE }",
    );
    assert!(completes_true(&package, "ok"));
    assert!(completes_true(&package, "later"));
}

#[trace("FR-091-AC-30", "TC-481")]
#[test]
fn a_source_predicate_is_called_through_the_checked_package() {
    let package = package_of(
        "predicate Positive using v(x: Int[0, 9]): Boolean { x > 0 }\n\
         function three using v(): Boolean pure { Positive(3) }",
    );
    assert!(completes_true(&package, "three"));
}

/// The `mod` half: `-7 mod 2` through the reference
/// evaluator returns the value that `filament_exact::modulo` returns when
/// called directly. The
/// operation is defined once, in `filament-eval`, and `fsl_semantics::value`
/// no longer holds it.
#[test]
fn modulo_through_the_evaluator_matches_the_filament_eval_operation() {
    let package = integer_operator("mod", None);
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation = package
        .call(
            &QualifiedName::unqualified(
                "op",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap(),
            vec![
                Value::Integer(Integer::from(-7_i64)),
                Value::Integer(Integer::from(2_i64)),
            ],
            &ObjectEnvironment::default(),
            &mut meter,
        )
        .expect("the call runs");

    let expected = filament_exact::modulo(
        &Integer::from(-7_i64),
        &Integer::from(2_i64),
        &filament_exact::IntegerDomain::Mathematical,
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    );
    let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
        panic!("expected a kernel outcome, got {:?}", evaluation.outcome);
    };
    let Outcome::Completed(remainder) = expected else {
        panic!("-7 mod 2 completes, got {expected:?}");
    };
    assert!(
        same_outcome(&outcome, &Outcome::Completed(Value::Integer(remainder))),
        "{outcome:?}"
    );
}
