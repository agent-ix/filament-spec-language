// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-091-OQ-4, FR-148: a `Float64[mode]` type carries its rounding
//! mode and the evaluator rounds `+` by it.

#[macro_use]
#[path = "support/cause_assertions.rs"]
mod cause_assertions;

use filament_eval::FamilyOutcome;
use filament_exact::{
    IeeeFlag, IeeeValue, IllTypedCause, Meter, Outcome, Refusal, ScalarLimits, Value,
};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{CheckCause, PackageDeclarations};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::value::{admit_ieee_profile, DefinitionRole};
use ix_trace_rs::trace;

const UNLIMITED: ScalarLimits = ScalarLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
    work_units: u64::MAX,
    result_units: u64::MAX,
    projection_bytes: u64::MAX,
};

/// binary64 `1.0`, `1.5 * 2^-53` (three quarters of an ulp of `1.0`) and
/// `2^-53` (exactly half an ulp: a tie).
const ONE: u64 = 0x3ff0_0000_0000_0000;
const THREE_QUARTER_ULP: u64 = 0x3ca8_0000_0000_0000;
const HALF_ULP: u64 = 0x3ca0_0000_0000_0000;
const NEG_ONE: u64 = 0xbff0_0000_0000_0000;
const NEG_THREE_QUARTER_ULP: u64 = 0xbca8_0000_0000_0000;

/// Compiles `function add using v(f: T, g: T): T pure { f + g }` for the
/// float type spelling `float`, and returns the outcome of `left + right`.
fn add(float: &str, left: u64, right: u64) -> Outcome<Value> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function add using v(f: {float}, g: {float}): {float} pure {{ f + g }}\n"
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
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
    )
    .expect("the assembler admits the floating type");
    declarations.ieee_profile = Some(ieee_profile());
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    );
    let mut meter = Meter::new(UNLIMITED);
    let evaluation = package
        .call(
            &QualifiedName::unqualified("add").expect("add is an identifier"),
            vec![
                Value::Float(IeeeValue::binary64(left)),
                Value::Float(IeeeValue::binary64(right)),
            ],
            &ObjectEnvironment::default(),
            &mut meter,
        )
        .expect("the call runs");
    let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
        panic!("a kernel outcome, not {:?}", evaluation.outcome);
    };
    outcome
}

/// Evaluates the source IEEE square-root intrinsic at the selected width and
/// rounding mode.
fn sqrt(float: &str, operand: u64) -> Outcome<Value> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function root using v(a: {float}): {float} pure {{ filament::value::ieee::sqrt(a) }}\n"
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
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
    )
    .expect("the assembler admits the floating type");
    declarations.ieee_profile = Some(ieee_profile());
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    );
    let mut meter = Meter::new(UNLIMITED);
    let evaluation = package
        .call(
            &QualifiedName::unqualified("root").expect("root is an identifier"),
            vec![Value::Float(IeeeValue::binary64(operand))],
            &ObjectEnvironment::default(),
            &mut meter,
        )
        .expect("the call runs");
    let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
        panic!("a kernel outcome, not {:?}", evaluation.outcome);
    };
    outcome
}

/// Evaluates same-width IEEE equality through source lowering.
fn equal(left: u64, right: u64, operator: &str) -> Outcome<Value> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function compare using v(a: Float64[nearest-even], b: Float64[nearest-even]): Boolean pure {{ a {operator} b }}\n"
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
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
    )
    .expect("the assembler admits the floating type");
    declarations.ieee_profile = Some(ieee_profile());
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    );
    let mut meter = Meter::new(UNLIMITED);
    let evaluation = package
        .call(
            &QualifiedName::unqualified("compare").expect("compare is an identifier"),
            vec![
                Value::Float(IeeeValue::binary64(left)),
                Value::Float(IeeeValue::binary64(right)),
            ],
            &ObjectEnvironment::default(),
            &mut meter,
        )
        .expect("the call runs");
    let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
        panic!("a kernel outcome, not {:?}", evaluation.outcome);
    };
    outcome
}

fn bits(outcome: Outcome<Value>) -> u64 {
    match outcome {
        Outcome::Completed(Value::Float(float)) => float.bits(),
        other => panic!("a completed float, not {other:?}"),
    }
}

#[trace("FR-091-AC-19", "FSpec-FR-148-AC-8", "TC-405")]
#[test]
fn the_evaluator_applies_the_rounding_mode_the_float_type_carries() {
    let sum = |mode: &str, left, right| bits(add(&format!("Float64[{mode}]"), left, right));
    // 0.75 ulp above one: nearest and toward-positive round up.
    for (mode, expected) in [
        ("nearest-even", ONE + 1),
        ("nearest-away", ONE + 1),
        ("toward-positive", ONE + 1),
        ("toward-zero", ONE),
        ("toward-negative", ONE),
    ] {
        assert_eq!(sum(mode, ONE, THREE_QUARTER_ULP), expected, "{mode} 0.75");
    }
    // A tie: even keeps one, away goes up.
    assert_eq!(sum("nearest-even", ONE, HALF_ULP), ONE);
    assert_eq!(sum("nearest-away", ONE, HALF_ULP), ONE + 1);
    // Negative: toward-negative grows the magnitude, toward-positive and
    // toward-zero shrink it.
    for (mode, expected) in [
        ("toward-zero", NEG_ONE),
        ("toward-positive", NEG_ONE),
        ("toward-negative", NEG_ONE + 1),
    ] {
        assert_eq!(
            sum(mode, NEG_ONE, NEG_THREE_QUARTER_ULP),
            expected,
            "{mode} negative"
        );
    }
    // A bare `Float64` is strict `exact`: an inexact sum is refused.
    match add("Float64", ONE, THREE_QUARTER_ULP) {
        Outcome::Refused(Refusal::IeeeNotExact { would_be, .. }) => {
            assert!(would_be.contains(IeeeFlag::Inexact));
        }
        other => panic!("strict exact refuses an inexact sum, not {other:?}"),
    }
}

#[trace("TC-1091", "FR-397-AC-15", "FR-397-AC-20")]
#[test]
fn ieee_sqrt_rounds_and_refuses_inexact_results_in_exact_mode() {
    assert_eq!(
        bits(sqrt("Float64[nearest-even]", 0x4000_0000_0000_0000)),
        0x3ff6_a09e_667f_3bcd,
    );
    assert_eq!(
        bits(sqrt("Float64", 0x4010_0000_0000_0000)),
        0x4000_0000_0000_0000,
    );
    assert!(matches!(
        sqrt("Float64", 0x4000_0000_0000_0000),
        Outcome::Refused(Refusal::IeeeNotExact { .. })
    ));
}

/// FR-397-AC-20: IEEE equality is numeric, so signed zero is equal and NaN
/// is unequal even to the same NaN payload.
#[trace("FR-397-AC-20", "FSpec-FR-322-AC-112")]
#[test]
fn ieee_equality_uses_numeric_equal_and_not_bit_identity() {
    assert!(matches!(
        equal(0x0000_0000_0000_0000, 0x8000_0000_0000_0000, "="),
        Outcome::Completed(Value::Boolean(true))
    ));
    assert!(matches!(
        equal(0x7ff8_0000_0000_0001, 0x7ff8_0000_0000_0001, "!="),
        Outcome::Completed(Value::Boolean(true))
    ));
    assert!(matches!(
        equal(0x3ff0_0000_0000_0000, 0x4000_0000_0000_0000, "="),
        Outcome::Completed(Value::Boolean(false))
    ));
}

/// FSpec FR-322:564 pins the rounding mode by operand type: operands of the
/// same width under different modes are a type mismatch.
#[trace("FR-091-AC-19", "TC-405")]
#[test]
fn operands_of_different_rounding_modes_are_a_type_mismatch() {
    assert_cause_eq!(
        mixed_mode_refusal("Float64[toward-zero]", "f + g"),
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    );
}

/// FSpec FR-149-AC-13: `<`, `<=`, `>` and `>=` over two floats of one width
/// but unlike rounding modes are `ill_typed`/`type-mismatch` at checking, so
/// no evaluation, and no charge, ever happens.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-13")]
#[test]
fn an_ordering_over_unlike_rounding_modes_is_a_type_mismatch() {
    for (spelling, operator) in [
        ("<", fsl_forms::BinaryOperator::Less),
        ("<=", fsl_forms::BinaryOperator::LessOrEqual),
        (">", fsl_forms::BinaryOperator::Greater),
        (">=", fsl_forms::BinaryOperator::GreaterOrEqual),
    ] {
        assert_cause_eq!(
            mixed_mode_refusal("Boolean", &format!("f {spelling} g")),
            CheckCause::OperandTypeMismatch {
                operator,
                left_type: Box::new(filament_exact::ValueType::Float(
                    filament_exact::FloatType::new(
                        filament_exact::IeeeWidth::Binary64,
                        filament_exact::RoundingMode::TowardZero,
                    )
                )),
                right_type: Box::new(filament_exact::ValueType::Float(
                    filament_exact::FloatType::new(
                        filament_exact::IeeeWidth::Binary64,
                        filament_exact::RoundingMode::NearestEven,
                    )
                )),
            },
            "{spelling}"
        );
    }
}

/// Checks `function h using v(f: Float64[toward-zero], g:
/// Float64[nearest-even]): <result> pure { <body> }` and asserts it refuses
/// `ill_typed`/`type-mismatch`, returning its precise typed cause.
fn mixed_mode_refusal(result: &str, body: &str) -> CheckCause {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function h using v(f: Float64[toward-zero], g: Float64[nearest-even]): \
         {result} pure {{ {body} }}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
    )
    .expect("the assembler admits both types");
    declarations.ieee_profile = Some(ieee_profile());
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("mixed-mode operands refuse");
    assert_eq!(refusals.len(), 1, "{body}: {refusals:?}");
    let cause = *refusals.into_iter().next().expect("one refusal").cause;
    assert_eq!(cause.code().as_str(), "ill_typed", "{body}");
    assert_eq!(cause.cause(), Some("type-mismatch"), "{body}");
    cause
}

fn ieee_profile() -> fsl_semantics::value::AdmittedIeeeProfile {
    admit_ieee_profile(&[DefinitionRole::IeeeProfile.reference()], &[]).unwrap()
}
