// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-397-AC-27 and FR-397-AC-28 (TC-1091 steps 22 and 23): the IEEE width
//! conversion, exact-to-IEEE conversion, IEEE-to-exact conversion, IEEE
//! negation and the standalone numeric-equality node evaluate through the
//! owned `filament_exact` operation, and stop with the named bound when a
//! configured value bound or the caller's cancellation is reached.

use std::num::NonZeroU64;

use filament_eval::{FamilyOutcome, StopAtStep};
use filament_exact::{
    compare_ieee, Bounds, CancelCause, IeeeComparison, IeeeFlag, IeeeFlags, IeeeValue, Integer,
    LimitKind, Outcome, Refusal, SemanticStop, Stop, Undefined, Value, ValueLimits,
};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::loss::ValueLoss;
use fsl_eval::context::EvalContext;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::value::{admit_ieee_profile, DefinitionRole};
use ix_trace_rs::trace;

use crate::native_scalars::shown;
use crate::support::kernel::{self, bounds, built, storage};
use crate::support::route;

struct Run {
    outcome: Outcome<Value>,
    flags: Vec<IeeeFlag>,
    located: bool,
}

/// Bounds whose integer-bit limit is `integer_bits`, every other limit as
/// the roomy fixture's.
fn integer_bits(integer_bits: u64) -> Bounds {
    route::bounds_of(ValueLimits {
        integer_bits,
        ..route::LIMITS
    })
}

/// Checks `function f using v(<params>): <result> pure { <body> }` and
/// evaluates it at `arguments` under `call_bounds`.
fn run(params: &str, result: &str, body: &str, arguments: Vec<Value>, call_bounds: &Bounds) -> Run {
    run_in(
        params,
        result,
        body,
        arguments,
        &mut route::root(call_bounds),
    )
}

/// `run` under the roomy fixture bounds, cancelled by the caller before its
/// first dispatch: the call is admitted and its first node stops.
fn cancelled(params: &str, result: &str, body: &str, arguments: Vec<Value>) -> Run {
    let call_bounds = route::bounds();
    let mut ctx = route::root(&call_bounds).stopping_at(StopAtStep {
        step: NonZeroU64::MIN,
        cause: CancelCause::Requested,
    });
    run_in(params, result, body, arguments, &mut ctx)
}

/// `run` under `ctx`.
fn run_in(
    params: &str,
    result: &str,
    body: &str,
    arguments: Vec<Value>,
    ctx: &mut EvalContext<'_>,
) -> Run {
    let package = checked(params, result, body);
    let evaluation = package
        .call(
            &QualifiedName::unqualified("f", &bounds(), &storage()).expect("f is an identifier"),
            arguments,
            &ObjectEnvironment::default(),
            ctx,
        )
        .expect("the call runs");
    let located = evaluation.location.is_some();
    let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
        panic!("a kernel outcome, not {:?}", evaluation.outcome);
    };
    let flags = evaluation
        .losses
        .into_iter()
        .filter_map(|each| match each.loss {
            ValueLoss::IeeeFlags(flags) => Some(flags),
            _ => None,
        })
        .flat_map(IeeeFlags::iter)
        .collect();
    Run {
        outcome,
        flags,
        located,
    }
}

/// `run` under the roomy fixture bounds.
fn roomy(params: &str, result: &str, body: &str, arguments: Vec<Value>) -> Run {
    run(params, result, body, arguments, &route::bounds())
}

/// The checked package of `function f using v(<params>): <result> pure
/// { <body> }`.
fn checked(params: &str, result: &str, body: &str) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function f using v({params}): {result} pure {{ {body} }}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}\n{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let mut declarations = kernel::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
    )
    .expect("the assembler admits the unit");
    declarations.ieee_profile =
        Some(admit_ieee_profile(&[DefinitionRole::IeeeProfile.reference()], &[]).unwrap());
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|refusal| panic!("{body}: {refusal:?}")),
    )
}

fn f32v(bits: u32) -> Value {
    Value::Float(IeeeValue::binary32(bits))
}

fn f64v(bits: u64) -> Value {
    Value::Float(IeeeValue::binary64(bits))
}

/// `Value` has no equality; outcomes compare by their rendering.
fn same(actual: &Outcome<Value>, expected: Outcome<Value>) {
    assert_eq!(shown::outcome(actual), shown::outcome(&expected));
}

/// The run stopped at the integer-bit bound `bound`, located, with no value.
fn assert_integer_bits_stop(run: &Run, bound: u64) {
    assert!(
        matches!(
            run.outcome,
            Outcome::Stopped(Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound: stopped,
                ..
            }) if stopped == bound
        ),
        "{:?}",
        run.outcome
    );
    assert!(
        run.located,
        "the bound stop carries its expression location"
    );
}

/// The run stopped with the caller's requested cancellation.
fn assert_cancelled(run: &Run) {
    assert!(
        matches!(
            run.outcome,
            Outcome::Stopped(Stop::Cancelled {
                cause: CancelCause::Requested
            })
        ),
        "{:?}",
        run.outcome
    );
}

/// A refusal's code and cause, as the kernel names them.
fn refusal_of(outcome: &Outcome<Value>) -> (&'static str, &'static str) {
    match outcome {
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(refusal))) => (
            refusal.code().expect("a coded refusal"),
            refusal.cause().expect("a refusal cause"),
        ),
        other => panic!("a refusal, not {other:?}"),
    }
}

/// The flags of a run, in vocabulary order, compared as a set.
fn assert_flags(run: &Run, expected: &[IeeeFlag]) {
    let mut seen = run.flags.clone();
    seen.sort();
    let mut expected = expected.to_vec();
    expected.sort();
    assert_eq!(seen, expected);
}

/// The decimal literal of `2^exponent`.
fn power_of_two_literal(exponent: u32) -> String {
    let mut digits = vec![1_u8];
    for _ in 0..exponent {
        let mut carry = 0;
        for digit in &mut digits {
            let doubled = *digit * 2 + carry;
            *digit = doubled % 10;
            carry = doubled / 10;
        }
        if carry > 0 {
            digits.push(carry);
        }
    }
    digits
        .iter()
        .rev()
        .map(|digit| char::from(b'0' + digit))
        .collect()
}

const F32: &str = "Float32[nearest-even]";
const F64: &str = "Float64[nearest-even]";

/// F32: IEEE negation flips only the sign bit, under every rounding mode,
/// including signed zero and signaling NaN encodings; applying it twice
/// restores every source bit pattern.
#[trace("FSpec-TC-193", "FR-397-AC-27")]
#[test]
fn f32_ieee_negation_preserves_all_non_sign_bits_under_every_rounding_mode() {
    let cases = [
        (0x0000_0000, 0x8000_0000),
        (0x8000_0000, 0x0000_0000),
        (0x0000_0001, 0x8000_0001),
        (0x3f80_0000, 0xbf80_0000),
        (0x7f80_0000, 0xff80_0000),
        (0x7fc0_0012, 0xffc0_0012),
        (0x7f80_0001, 0xff80_0001),
    ];
    for mode in ["nearest-even", "toward-zero", "exact"] {
        let float = format!("Float32[{mode}]");
        for (source, expected) in cases {
            let negated = roomy(&format!("a: {float}"), &float, "-a", vec![f32v(source)]);
            same(&negated.outcome, Outcome::Completed(f32v(expected)));
            assert!(negated.flags.is_empty(), "{mode}, {source:#010x}");

            let twice = roomy(&format!("a: {float}"), &float, "-(-a)", vec![f32v(source)]);
            same(&twice.outcome, Outcome::Completed(f32v(source)));
            assert!(twice.flags.is_empty(), "{mode}, {source:#010x}");
        }
    }
}

/// FSpec FR-148-AC-11 / FSL FR-397-AC-21: contextual source literals retain
/// their requested rounding profile when negated.
#[trace("FSpec-FR-148-AC-11", "FR-397-AC-21", "FSpec-TC-193")]
#[test]
fn source_float_negation_is_total_for_each_rounding_profile() {
    for mode in ["nearest-even", "toward-zero", "exact"] {
        for (width, source, expected) in [
            (32, 0x3f80_0000, 0xbf80_0000),
            (32, 0x0000_0000, 0x8000_0000),
            (32, 0x8000_0000, 0x0000_0000),
            (32, 0x7f80_0000, 0xff80_0000),
            (32, 0x7f80_0001, 0xff80_0001),
            (32, 0xffc0_0005, 0x7fc0_0005),
            (64, 0x7ff0_0000_0000_0001, 0xfff0_0000_0000_0001),
        ] {
            let ty = format!("Float{width}[{mode}]");
            let literal = if width == 32 {
                format!(
                    "float32(bits: {:#010x})",
                    u32::try_from(source).expect("binary32 source")
                )
            } else {
                format!("float64(bits: {source:#018x})")
            };
            let expression = format!("-{literal}");
            let outcome = roomy("", &ty, &expression, Vec::new());
            let expected = if width == 32 {
                f32v(u32::try_from(expected).expect("binary32 expectation"))
            } else {
                f64v(expected)
            };
            same(&outcome.outcome, Outcome::Completed(expected));
            assert!(outcome.flags.is_empty(), "{mode}, {source:#x}");

            let expression = format!("-({expression})");
            let twice = roomy("", &ty, &expression, Vec::new());
            let original = if width == 32 {
                f32v(u32::try_from(source).expect("binary32 source"))
            } else {
                f64v(source)
            };
            same(&twice.outcome, Outcome::Completed(original));
            assert!(twice.flags.is_empty(), "{mode}, {source:#x}");
        }
    }
}

/// F33: negation completes with the negated value, and when the caller
/// cancels before its first dispatch stops with the caller's cancellation and no value.
#[trace("FSpec-TC-193", "FR-397-AC-27")]
#[test]
fn f33_ieee_negation_stops_when_the_caller_cancels() {
    let complete = roomy(&format!("a: {F32}"), F32, "-a", vec![f32v(0x3f80_0000)]);
    same(&complete.outcome, Outcome::Completed(f32v(0xbf80_0000)));
    assert!(complete.flags.is_empty());

    let cancelled = cancelled(&format!("a: {F32}"), F32, "-a", vec![f32v(0x3f80_0000)]);
    assert_cancelled(&cancelled);
    assert!(cancelled.flags.is_empty());
}

/// AC-21: binary64 negation preserves the source mode and flips only the sign
/// bit, including for infinities, NaN payloads and signed zero.
#[trace("FSpec-TC-193", "FR-397-AC-21", "FR-397-AC-27")]
#[test]
fn f64_ieee_negation_preserves_the_source_mode_and_payload() {
    let cases = [
        (0x0000_0000_0000_0000, 0x8000_0000_0000_0000),
        (0x8000_0000_0000_0000, 0x0000_0000_0000_0000),
        (0x0000_0000_0000_0001, 0x8000_0000_0000_0001),
        (0x3ff0_0000_0000_0000, 0xbff0_0000_0000_0000),
        (0x7ff0_0000_0000_0000, 0xfff0_0000_0000_0000),
        (0x7ff8_0000_0000_0012, 0xfff8_0000_0000_0012),
        (0x7ff0_0000_0000_0001, 0xfff0_0000_0000_0001),
    ];
    for mode in ["nearest-even", "toward-zero", "exact"] {
        let float = format!("Float64[{mode}]");
        for (source, expected) in cases {
            let negated = roomy(&format!("a: {float}"), &float, "-a", vec![f64v(source)]);
            same(&negated.outcome, Outcome::Completed(f64v(expected)));
            assert!(negated.flags.is_empty(), "{mode}, {source:#018x}");

            let twice = roomy(&format!("a: {float}"), &float, "-(-a)", vec![f64v(source)]);
            same(&twice.outcome, Outcome::Completed(f64v(source)));
            assert!(twice.flags.is_empty(), "{mode}, {source:#018x}");
        }
    }
}

/// F24 and F25: a width conversion rounds once through
/// `convert_ieee_width`, keeps a NaN's sign and payload, refuses a payload
/// the target cannot hold, and stops at the integer-bit bound its exact
/// intermediate needs.
#[trace("TC-1091", "FR-397-AC-27")]
#[test]
fn f24_f25_width_conversion_evaluates_through_the_owned_operation() {
    let widen = |bits, call_bounds: &Bounds| {
        run(
            &format!("a: {F32}"),
            F64,
            &format!("convert<{F64}>(a)"),
            vec![f32v(bits)],
            call_bounds,
        )
    };
    let wide = widen(0x3f80_0000, &route::bounds());
    same(
        &wide.outcome,
        Outcome::Completed(f64v(0x3ff0_0000_0000_0000)),
    );
    assert!(wide.flags.is_empty());
    assert_integer_bits_stop(&widen(0x3f80_0000, &integer_bits(32)), 32);
    // The widening of the quiet NaN keeps its payload and raises nothing.
    let nan = widen(0x7fc0_0001, &route::bounds());
    same(
        &nan.outcome,
        Outcome::Completed(f64v(0x7ff8_0000_0000_0001)),
    );
    assert!(nan.flags.is_empty());

    let narrow = |bits| {
        roomy(
            &format!("a: {F64}"),
            F32,
            &format!("convert<{F32}>(a)"),
            vec![f64v(bits)],
        )
    };
    let signaling = narrow(0x7ff0_0000_0000_0001);
    same(&signaling.outcome, Outcome::Completed(f32v(0x7fc0_0001)));
    assert_eq!(signaling.flags, [IeeeFlag::Invalid]);
    let negative = narrow(0xfff8_0000_0000_0003);
    same(&negative.outcome, Outcome::Completed(f32v(0xffc0_0003)));
    assert!(negative.flags.is_empty());
    // Payload 2^22 does not fit binary32; the signaling source raises no
    // `invalid`.
    for bits in [0x7ff8_0000_0040_0000, 0x7ff0_0000_0040_0000] {
        let refused = narrow(bits);
        assert_eq!(
            refusal_of(&refused.outcome),
            (
                "ieee_nan_payload_not_representable",
                "payload-exceeds-target"
            ),
            "{bits:#x}"
        );
        assert!(refused.flags.is_empty(), "{bits:#x}");
    }
    // F31: a finite narrowing, then strict `exact`.
    let tenth = narrow(0x3fb9_9999_9999_999a);
    same(&tenth.outcome, Outcome::Completed(f32v(0x3dcc_cccd)));
    assert_eq!(tenth.flags, [IeeeFlag::Inexact]);
    let refused = roomy(
        &format!("a: {F64}"),
        "Float32[exact]",
        "convert<Float32[exact]>(a)",
        vec![f64v(0x3fb9_9999_9999_999a)],
    );
    assert_eq!(
        refusal_of(&refused.outcome),
        ("ieee_not_exact", "rounding-required")
    );
    let Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(Refusal::IeeeNotExact {
        would_be,
        ..
    }))) = refused.outcome
    else {
        panic!("ieee_not_exact, not {:?}", refused.outcome);
    };
    assert_eq!(would_be.iter().collect::<Vec<_>>(), [IeeeFlag::Inexact]);
    // F31: the binary32 maximum is exact; one rounding step above it with
    // the odd-significand tie overflows to infinity.
    let maximum = narrow(0x47ef_ffff_e000_0000);
    same(&maximum.outcome, Outcome::Completed(f32v(0x7f7f_ffff)));
    assert_flags(&maximum, &[]);
    let overflow = narrow(0x47ef_ffff_f000_0000);
    same(&overflow.outcome, Outcome::Completed(f32v(0x7f80_0000)));
    assert_flags(&overflow, &[IeeeFlag::Overflow, IeeeFlag::Inexact]);
    let toward_zero = roomy(
        &format!("a: {F64}"),
        "Float32[toward-zero]",
        "convert<Float32[toward-zero]>(a)",
        vec![f64v(0x47ef_ffff_f000_0000)],
    );
    same(&toward_zero.outcome, Outcome::Completed(f32v(0x7f7f_ffff)));
    assert_flags(&toward_zero, &[IeeeFlag::Inexact]);
    let tiny = narrow(0x0000_0000_0000_0001);
    same(&tiny.outcome, Outcome::Completed(f32v(0x0000_0000)));
    assert_flags(&tiny, &[IeeeFlag::Underflow, IeeeFlag::Inexact]);
    let infinity = narrow(0xfff0_0000_0000_0000);
    same(&infinity.outcome, Outcome::Completed(f32v(0xff80_0000)));
    assert!(infinity.flags.is_empty());
}

/// F28 and the F24 rational: an exact operand rounds once under the target's
/// mode, and a conversion whose exact intermediate needs more integer bits
/// than the bound stops at that bound.
#[trace("TC-1091", "FR-397-AC-27")]
#[test]
fn f28_exact_to_ieee_conversion_sizes_a_decimal_by_its_retained_representation() {
    let decimal = || Value::Decimal(kernel::decimal(Integer::from(100_i64), 2));
    let done = roomy(
        "d: Decimal[0, 100; 0, 2; nearest-even]",
        F32,
        &format!("convert<{F32}>(d)"),
        vec![decimal()],
    );
    same(&done.outcome, Outcome::Completed(f32v(0x3f80_0000)));
    assert!(done.flags.is_empty());

    let third = |call_bounds: &Bounds| {
        run(
            "r: Rational[0, 1; 1, 3]",
            F32,
            &format!("convert<{F32}>(r)"),
            vec![Value::Rational(built(kernel::rational(
                Integer::from(1_i64),
                Integer::from(3_i64),
            )))],
            call_bounds,
        )
    };
    let rounded = third(&route::bounds());
    same(&rounded.outcome, Outcome::Completed(f32v(0x3eaa_aaab)));
    assert_eq!(rounded.flags, [IeeeFlag::Inexact]);
    assert_integer_bits_stop(&third(&integer_bits(2)), 2);
}

/// F24: the IEEE-to-exact conversion of `1/2` and of a NaN.
#[trace("TC-1091", "FR-397-AC-27")]
#[test]
fn f24_ieee_to_exact_conversion_of_a_half_and_of_a_nan() {
    let to_half = |bits| {
        roomy(
            &format!("a: {F32}"),
            "Rational[0, 1; 1, 2]",
            "convert<Rational[0, 1; 1, 2]>(a)",
            vec![f32v(bits)],
        )
    };
    let done = to_half(0x3f00_0000);
    same(&done.outcome, Outcome::Completed(rational(1, 1)));
    let nan = to_half(0x7fc0_0000);
    same(
        &nan.outcome,
        Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            Undefined::IeeeNotFinite,
        ))),
    );
}

/// `numerator / 2^power` as a rational value.
fn rational(numerator: i64, power: u32) -> Value {
    Value::Rational(built(kernel::rational(
        Integer::from(numerator),
        built(Integer::from(2_i64).pow(&Integer::from(u64::from(power)), &bounds(), &storage())),
    )))
}

/// F27: the IEEE-to-exact conversion at its limits: the smallest binary64
/// subnormal, a negative zero, an infinity, and a value outside the target
/// domain.
#[trace("TC-1091", "FR-397-AC-27")]
#[test]
fn f27_ieee_to_exact_conversion_evaluates_and_refuses_through_the_owned_operation() {
    // 2^-1074 into `Rational[0,1;1,2^1074]`.
    let domain = format!("Rational[0, 1; 1, {}]", power_of_two_literal(1074));
    let tiny = |call_bounds: &Bounds| {
        run(
            &format!("a: {F64}"),
            &domain,
            &format!("convert<{domain}>(a)"),
            vec![f64v(1)],
            call_bounds,
        )
    };
    let exact = tiny(&route::bounds());
    same(&exact.outcome, Outcome::Completed(rational(1, 1074)));
    assert_integer_bits_stop(&tiny(&integer_bits(1074)), 1074);

    // Negative zero into `Rational[0,0;1,1]` is the exact 0.
    same(
        &roomy(
            &format!("a: {F32}"),
            "Rational[0, 0; 1, 1]",
            "convert<Rational[0, 0; 1, 1]>(a)",
            vec![f32v(0x8000_0000)],
        )
        .outcome,
        Outcome::Completed(rational(0, 0)),
    );

    // An infinity is undefined.
    same(
        &roomy(
            &format!("a: {F32}"),
            "Rational[0, 1; 1, 2]",
            "convert<Rational[0, 1; 1, 2]>(a)",
            vec![f32v(0x7f80_0000)],
        )
        .outcome,
        Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            Undefined::IeeeNotFinite,
        ))),
    );

    // `1/2` is outside `Rational[0,1;1,1]`.
    assert_eq!(
        refusal_of(
            &roomy(
                &format!("a: {F32}"),
                "Rational[0, 1; 1, 1]",
                "convert<Rational[0, 1; 1, 1]>(a)",
                vec![f32v(0x3f00_0000)],
            )
            .outcome
        ),
        ("ieee_rational_out_of_domain", "outside-domain")
    );
}

/// FR-397-AC-18: a conversion to the same width under another mode keeps the
/// operand's exact bits (a signaling NaN stays signaling) and raises no flag,
/// under every target mode including `exact`.
#[trace("TC-1091", "FR-397-AC-18")]
#[test]
fn same_width_conversion_keeps_the_exact_bits() {
    for target in ["Float64[toward-zero]", "Float64[exact]"] {
        for bits in [
            0x3ff0_0000_0000_0001_u64,
            0x8000_0000_0000_0000,
            0xfff0_0000_0000_0000,
            0x7ff0_0000_0000_0001,
            0xfff8_0000_0000_0005,
        ] {
            let converted = roomy(
                &format!("a: {F64}"),
                target,
                &format!("convert<{target}>(a)"),
                vec![f64v(bits)],
            );
            same(&converted.outcome, Outcome::Completed(f64v(bits)));
            assert!(converted.flags.is_empty(), "{target} {bits:#x}");
            let Outcome::Completed(Value::Float(result)) = converted.outcome else {
                unreachable!()
            };
            assert_eq!(result.is_signaling_nan(), bits == 0x7ff0_0000_0000_0001);
        }
    }
    let narrow = roomy(
        "a: Float32[toward-zero]",
        "Float32[exact]",
        "convert<Float32[exact]>(a)",
        vec![f32v(0x7f80_0001)],
    );
    same(&narrow.outcome, Outcome::Completed(f32v(0x7f80_0001)));
    assert!(narrow.flags.is_empty());
}

/// FR-397-AC-17: the values of a conversion into a float.
#[trace("TC-1091", "FR-397-AC-17")]
#[test]
fn ac17_conversion_into_a_float_gives_the_published_bits() {
    let bits = |name: &'static str, ty: &'static str, target: &str, argument: Value| {
        roomy(
            &format!("{name}: {ty}"),
            target,
            &format!("convert<{target}>({name})"),
            vec![argument],
        )
        .outcome
    };
    let integer = |text: &str| Value::Integer(kernel::parse_integer(text));
    let tenth = built(kernel::rational(
        Integer::from(1_i64),
        Integer::from(10_i64),
    ));
    same(
        &bits(
            "n",
            "Int[0, 20]",
            "Float64[nearest-even]",
            Value::Integer(Integer::from(3_i64)),
        ),
        Outcome::Completed(f64v(0x4008_0000_0000_0000)),
    );
    same(
        &bits(
            "r",
            "Rational[-10, 10; 1, 10]",
            "Float64[nearest-even]",
            Value::Rational(tenth),
        ),
        Outcome::Completed(f64v(0x3fb9_9999_9999_999a)),
    );
    same(
        &bits(
            "d",
            "Decimal[0, 100; 0, 3; nearest-even]",
            "Float64[nearest-even]",
            Value::Decimal(kernel::decimal(Integer::from(1_i64), 1)),
        ),
        Outcome::Completed(f64v(0x3fb9_9999_9999_999a)),
    );
    for (target, expected) in [
        ("Float64[nearest-even]", 0x4340_0000_0000_0000_u64),
        ("Float64[toward-positive]", 0x4340_0000_0000_0001),
    ] {
        same(
            &bits("n", "Integer", target, integer("9007199254740993")),
            Outcome::Completed(f64v(expected)),
        );
    }
    assert_eq!(
        refusal_of(&bits(
            "n",
            "Integer",
            "Float64[exact]",
            integer("9007199254740993")
        )),
        ("ieee_not_exact", "rounding-required")
    );
    let one_third = || {
        Value::Rational(built(kernel::rational(
            Integer::from(1_i64),
            Integer::from(3_i64),
        )))
    };
    for (target, expected) in [
        ("Float32[nearest-even]", 0x3eaa_aaab_u32),
        ("Float32[toward-zero]", 0x3eaa_aaaa),
    ] {
        same(
            &bits("r", "Rational[-10, 10; 1, 10]", target, one_third()),
            Outcome::Completed(f32v(expected)),
        );
    }
    for (source, target, expected) in [
        (
            0x3ff0_0000_0000_0001_u64,
            "Float32[nearest-even]",
            Outcome::Completed(f32v(0x3f80_0000)),
        ),
        (
            0x7ff8_0000_0000_0001,
            "Float32[nearest-even]",
            Outcome::Completed(f32v(0x7fc0_0001)),
        ),
    ] {
        same(&bits("a", F64, target, f64v(source)), expected);
    }
    assert_eq!(
        refusal_of(&bits(
            "a",
            F64,
            "Float32[nearest-even]",
            f64v(0x7ff8_0000_4000_0000)
        )),
        (
            "ieee_nan_payload_not_representable",
            "payload-exceeds-target"
        )
    );
    assert_eq!(
        refusal_of(&bits(
            "a",
            F64,
            "Float32[exact]",
            f64v(0x3ff0_0000_0000_0001)
        )),
        ("ieee_not_exact", "rounding-required")
    );
    for (source, expected) in [
        (0x3f80_0000_u32, 0x3ff0_0000_0000_0000_u64),
        (0x8000_0000, 0x8000_0000_0000_0000),
        (0x7f80_0000, 0x7ff0_0000_0000_0000),
        (0x7fc0_0001, 0x7ff8_0000_0000_0001),
    ] {
        same(
            &bits("a", F32, "Float64[exact]", f32v(source)),
            Outcome::Completed(f64v(expected)),
        );
    }
}

/// FR-397-AC-28 (F17): a standalone numeric equality returns what the owned
/// `compare_ieee` returns over the same operands: `qn = one` and
/// `numericEqual(qn, one)` are false, `qn != one` is true and `one = one` is
/// true, at both widths; a caller cancellation before the first dispatch
/// stops the comparison.
#[trace("TC-1091", "FR-397-AC-28")]
#[test]
fn f17_standalone_numeric_equality_evaluates_as_compare_ieee() {
    for (ty, qn_bits, one_bits) in [
        (F32, 0x7fc0_0001_u64, 0x3f80_0000_u64),
        (F64, 0x7ff8_0000_0000_0001, 0x3ff0_0000_0000_0000),
    ] {
        let float = |bits: u64| {
            if ty == F32 {
                IeeeValue::binary32(u32::try_from(bits).expect("binary32 bits"))
            } else {
                IeeeValue::binary64(bits)
            }
        };
        let (qn, one) = (float(qn_bits), float(one_bits));
        let params = format!("qn: {ty}, one: {ty}");
        let args = || vec![Value::Float(qn), Value::Float(one)];
        for (body, left, right) in [
            ("qn = one", qn, one),
            ("filament::value::ieee::numericEqual(qn, one)", qn, one),
            ("one = one", one, one),
        ] {
            let expected = compare_ieee(
                IeeeComparison::NumericEqual,
                left,
                right,
                &bounds(),
                &storage(),
            )
            .expect("same-width operands");
            let Outcome::Completed(expected) = expected else {
                panic!("{body}: the owned comparison completes, not {expected:?}");
            };
            let actual = roomy(&params, "Boolean", body, args());
            same(
                &actual.outcome,
                Outcome::Completed(Value::Boolean(expected)),
            );
        }
        same(
            &roomy(&params, "Boolean", "qn = one", args()).outcome,
            Outcome::Completed(Value::Boolean(false)),
        );
        same(
            &roomy(&params, "Boolean", "qn != one", args()).outcome,
            Outcome::Completed(Value::Boolean(true)),
        );
        same(
            &roomy(&params, "Boolean", "one = one", args()).outcome,
            Outcome::Completed(Value::Boolean(true)),
        );
        assert_cancelled(&cancelled(&params, "Boolean", "qn = one", args()));
    }
}

/// FR-397-AC-28 and FR-397 "Evaluate once" (QSL-1724, IR-1282 AC3): the
/// numeric-equality part of a float ordering's composition takes its decision
/// from the owned `filament_exact` comparison. Covers NaN, signed zeros,
/// equal and unequal operands, and both widths.
#[trace("TC-1091", "FR-397-AC-26", "FR-397-AC-28")]
#[test]
fn ordering_part_numeric_equality_uses_the_owned_comparison() {
    for (width, ty) in [(32_u8, F32), (64, F64)] {
        let value = |bits32: u32, bits64: u64| {
            if width == 32 {
                f32v(bits32)
            } else {
                f64v(bits64)
            }
        };
        let zero = || value(0, 0);
        let neg_zero = || value(0x8000_0000, 0x8000_0000_0000_0000);
        let one = || value(0x3f80_0000, 0x3ff0_0000_0000_0000);
        let two = || value(0x4000_0000, 0x4000_0000_0000_0000);
        let nan = || value(0x7fc0_0001, 0x7ff8_0000_0000_0001);
        let params = format!("a: {ty}, b: {ty}");
        let rows = [
            ("a <= b", zero(), neg_zero(), true),
            ("a <= b", neg_zero(), zero(), true),
            ("a >= b", zero(), neg_zero(), true),
            ("a < b", zero(), neg_zero(), false),
            ("a <= b", one(), one(), true),
            ("a >= b", one(), one(), true),
            ("a < b", one(), one(), false),
            ("a <= b", one(), two(), true),
            ("a >= b", one(), two(), false),
            ("a <= b", nan(), one(), false),
            ("a >= b", nan(), nan(), false),
            ("a <= b", nan(), nan(), false),
        ];
        for (body, left, right, expected) in rows {
            let actual = roomy(&params, "Boolean", body, vec![left, right]);
            same(
                &actual.outcome,
                Outcome::Completed(Value::Boolean(expected)),
            );
        }
    }
}

/// FR-397-AC-26: a float ordering never meets operands of two widths. The call
/// boundary refuses an argument whose width is not its parameter's, so the
/// owned comparison's ill-typed refusal cannot reach the ordering-part
/// numeric-equality decision.
#[trace("TC-1091", "FR-397-AC-26")]
#[test]
fn ordering_over_a_cross_width_argument_is_refused_at_the_call() {
    let package = checked(&format!("a: {F64}, b: {F64}"), "Boolean", "a <= b");
    let refusal = package
        .call(
            &QualifiedName::unqualified("f", &bounds(), &storage()).expect("f is an identifier"),
            vec![f64v(0), f32v(0)],
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
        )
        .expect_err("a binary32 argument for a binary64 parameter is refused");
    assert_eq!(
        format!("{refusal:?}"),
        "Input(WrongValueKind { parameter: 1 })"
    );
}
