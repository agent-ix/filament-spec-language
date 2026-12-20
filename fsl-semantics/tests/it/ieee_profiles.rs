// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-193 IEEE exceptional and rounding profiles over the real `value` boundary.
//!
//! Vectors F01–F31 exercise the closed IEEE profile's rounding directions,
//! exceptional cases and limits. The generated class matrix uses an
//! independent oracle: exact `BigInt` rationals and a binary search over the
//! ordered bit patterns of each width, with rounding, overflow and
//! tininess-after-rounding decided by rational comparisons. No host
//! floating-point value appears on either side.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use filament_exact::RationalDomain;
use filament_exact::{
    compare_ieee, convert_ieee_width, evaluate_ieee, exact_to_ieee, ieee_intrinsic_identities,
    ieee_to_exact, Decimal, ExactScalar, IeeeComparison, IeeeExact, IeeeExactLoss, IeeeFlag,
    IeeeFlags, IeeeOperand, IeeeOperation, IeeeResult, IeeeValue, IeeeWidth, IllTyped,
    IllTypedCause, Rational, RoundingMode, IEEE_DEFINITION,
};
use filament_exact::{
    Bounds, Cancel, CancelCause, Integer, IntegerInterval, LimitKind, Needed, Outcome, Refusal,
    SemanticStop, Stop, StorageBudget, StorageClass, Undefined, ValueLimits,
};
use filament_semantic_value::definition::{PackageCause, PackageRefusalCode};
use fsl_semantics::check::test_support::TestExec;
use fsl_semantics::value::{
    admit_ieee_profile, admit_selection, always_roles, DefinitionReference, DefinitionRole,
};
use ix_trace_rs::trace;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

const UNLIMITED: ValueLimits = ValueLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
};

/// Bounds and storage for operations under a named value limit.
struct Limited {
    bounds: Bounds,
    storage: StorageBudget,
}

impl Limited {
    fn new(limits: ValueLimits) -> Self {
        Self {
            bounds: Bounds::new(limits, Cancel::new()),
            storage: StorageBudget::new(StorageClass::Builder, 1 << 30),
        }
    }

    fn cancelled() -> Self {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        Self {
            bounds: Bounds::new(UNLIMITED, cancel),
            storage: StorageBudget::new(StorageClass::Builder, 1 << 30),
        }
    }
}

const DIRECTIONS: [RoundingMode; 5] = [
    RoundingMode::NearestEven,
    RoundingMode::NearestAway,
    RoundingMode::TowardZero,
    RoundingMode::TowardPositive,
    RoundingMode::TowardNegative,
];

fn big(value: &BigInt) -> Integer {
    crate::kernel::parse_integer(&value.to_string())
}

/// `Rational[lo, hi; dmin, dmax]`.
fn rational_type(lo: &BigInt, hi: &BigInt, dmin: &BigInt, dmax: &BigInt) -> RationalDomain {
    RationalDomain::construct(
        crate::kernel::interval(big(lo), big(hi)).unwrap(),
        crate::kernel::interval(big(dmin), big(dmax)).unwrap(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .unwrap()
}

/// A `Rational[..]` type holding every finite binary32 and binary64 value.
fn every_finite_ieee() -> RationalDomain {
    let numerator = BigInt::one() << 1024_u32;
    rational_type(
        &-numerator.clone(),
        &numerator,
        &BigInt::one(),
        &(BigInt::one() << 1074_u32),
    )
}

fn to_rational(value: IeeeValue, domain: &RationalDomain, env: &Limited) -> Outcome<IeeeExact> {
    ieee_to_exact(value, domain, &env.bounds, &env.storage)
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    crate::kernel::rational(Integer::from(numerator), Integer::from(denominator)).unwrap()
}

/// The [`DefinitionReference`] for the IEEE profile role: the catalog
/// entry's `{authority, identity}`.
fn ieee_reference() -> DefinitionReference {
    DefinitionRole::IeeeProfile.reference()
}

fn f32v(bits: u32) -> IeeeValue {
    IeeeValue::binary32(bits)
}

fn f64v(bits: u64) -> IeeeValue {
    IeeeValue::binary64(bits)
}

fn flags(list: &[IeeeFlag]) -> IeeeFlags {
    list.iter().copied().collect()
}

fn eval_with(operation: IeeeOperation, mode: RoundingMode, env: &Limited) -> Outcome<IeeeResult> {
    evaluate_ieee(operation, mode, &env.bounds, &env.storage).expect("same-width operands")
}

fn eval(operation: IeeeOperation, mode: RoundingMode) -> Outcome<IeeeResult> {
    let exec = TestExec::roomy();
    evaluate_ieee(operation, mode, exec.bounds(), exec.storage()).expect("same-width operands")
}

fn done(outcome: Outcome<IeeeResult>) -> IeeeResult {
    match outcome {
        Outcome::Completed(result) => result,
        other => panic!("expected completed bits, got {other:?}"),
    }
}

fn bits_flags(outcome: Outcome<IeeeResult>) -> (u64, IeeeFlags) {
    let result = done(outcome);
    (result.value().bits(), result.flags())
}

fn compare(comparison: IeeeComparison, left: IeeeValue, right: IeeeValue) -> bool {
    let exec = TestExec::roomy();
    match compare_ieee(comparison, left, right, exec.bounds(), exec.storage()) {
        Ok(Outcome::Completed(value)) => value,
        other => panic!("{comparison:?}: {other:?}"),
    }
}

/// Whether `outcome` stopped because the shared cancellation handle was set.
fn stopped_cancelled<T>(outcome: &Outcome<T>) -> bool {
    matches!(
        outcome,
        Outcome::Stopped(Stop::Cancelled {
            cause: CancelCause::Requested
        })
    )
}

/// Whether `outcome` stopped on an undefined IEEE-to-exact conversion.
fn stopped_not_finite<T>(outcome: &Outcome<T>) -> bool {
    matches!(
        outcome,
        Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            Undefined::IeeeNotFinite
        )))
    )
}

/// The refusal an outcome stopped with, if any.
fn refusal_of<T>(outcome: Outcome<T>) -> Option<Refusal> {
    match outcome {
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(refusal))) => Some(refusal),
        _ => None,
    }
}

/// A strict-exact refusal outcome.
fn not_exact<T>(target: IeeeWidth, would_be: IeeeFlags) -> Outcome<T> {
    Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
        Refusal::IeeeNotExact { target, would_be },
    )))
}

// ---- comparison vectors ------------------------------------------------------------

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-1", "FSpec-FR-148-AC-5")]
#[test]
fn f01_f02_f02b_zeros_and_nans_separate_equality_order_and_identity() {
    use IeeeComparison::{BitIdentical, NumericEqual, TotalOrder};
    let (positive, negative) = (f32v(0x0000_0000), f32v(0x8000_0000));
    assert!(compare(NumericEqual, positive, negative));
    assert!(!compare(BitIdentical, positive, negative));
    assert!(compare(TotalOrder, negative, positive));
    assert!(!compare(TotalOrder, positive, negative));

    let (nan1, nan2) = (f32v(0x7fc0_0001), f32v(0x7fc0_0002));
    for nan in [nan1, nan2] {
        assert!(!compare(NumericEqual, nan, nan));
        assert!(compare(BitIdentical, nan, nan));
    }
    assert!(compare(TotalOrder, nan1, nan2));
    assert!(!compare(TotalOrder, nan2, nan1));

    let (negative2, negative1) = (f32v(0xffc0_0002), f32v(0xffc0_0001));
    assert!(compare(TotalOrder, negative2, negative1));
    assert!(!compare(TotalOrder, negative1, negative2));
    let (signaling, quiet) = (f32v(0x7f80_0001), f32v(0x7fc0_0001));
    assert!(compare(TotalOrder, signaling, quiet));
    assert!(!compare(TotalOrder, quiet, signaling));
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-1", "FSpec-FR-148-AC-5")]
#[test]
fn f05_infinities_and_finite_extrema_follow_value_order() {
    use IeeeComparison::{BitIdentical, NumericEqual, TotalOrder};
    // -inf, -max, -min subnormal, -0, +0, +min subnormal, +max, +inf.
    let ordered = [
        0xff80_0000,
        0xff7f_ffff,
        0x8000_0001,
        0x8000_0000,
        0x0000_0000,
        0x0000_0001,
        0x7f7f_ffff,
        0x7f80_0000,
    ]
    .map(f32v);
    for (i, left) in ordered.iter().enumerate() {
        for (j, right) in ordered.iter().enumerate() {
            let zeros = matches!((i, j), (3, 4) | (4, 3));
            assert_eq!(compare(TotalOrder, *left, *right), i <= j, "{i} {j}");
            assert_eq!(compare(NumericEqual, *left, *right), i == j || zeros);
            assert_eq!(compare(BitIdentical, *left, *right), i == j);
        }
    }
    // Bit identity follows width plus bits: the same bit value in binary64 is a
    // different, ill-typed operand.
    assert!(compare(
        BitIdentical,
        f64v(0x7ff0_0000_0000_0000),
        f64v(0x7ff0_0000_0000_0000)
    ));
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-1")]
#[test]
fn f06_cross_width_comparison_is_ill_typed_until_an_explicit_conversion() {
    let (narrow, wide) = (f32v(0x3f80_0000), f64v(0x3ff0_0000_0000_0000));
    let ill_typed = IllTyped {
        cause: IllTypedCause::DistinctIeeeWidths,
    };
    let exec = TestExec::roomy();
    for comparison in IeeeComparison::ALL {
        assert_eq!(
            compare_ieee(comparison, narrow, wide, exec.bounds(), exec.storage()),
            Err(ill_typed)
        );
    }
    assert_eq!(
        evaluate_ieee(
            IeeeOperation::Add(narrow, wide),
            RoundingMode::NearestEven,
            exec.bounds(),
            exec.storage()
        ),
        Err(ill_typed)
    );

    let converted = done(convert_ieee_width(
        narrow,
        IeeeWidth::Binary64,
        RoundingMode::Exact,
        exec.bounds(),
        exec.storage(),
    ));
    assert_eq!(converted.value(), wide);
    assert!(converted.flags().is_empty());
    assert!(compare(
        IeeeComparison::NumericEqual,
        converted.value(),
        wide
    ));
    assert!(compare(
        IeeeComparison::BitIdentical,
        converted.value(),
        wide
    ));
}

// ---- NaN propagation ------------------------------------------------------------

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-6")]
#[test]
fn f03_f04_f04b_leftmost_nan_is_retained_and_signaling_raises_invalid() {
    let even = RoundingMode::NearestEven;
    assert_eq!(
        bits_flags(eval(
            IeeeOperation::Add(f32v(0xffc0_0021), f32v(0x7fc0_0012)),
            even
        )),
        (0xffc0_0021, IeeeFlags::EMPTY)
    );
    assert_eq!(
        bits_flags(eval(
            IeeeOperation::Add(f32v(0x7f80_0021), f32v(0x7fc0_0012)),
            even
        )),
        (0x7fc0_0021, flags(&[IeeeFlag::Invalid]))
    );
    assert_eq!(
        bits_flags(eval(
            IeeeOperation::Add(f32v(0x7fc0_0012), f32v(0xff80_0021)),
            even
        )),
        (0x7fc0_0012, flags(&[IeeeFlag::Invalid]))
    );
    assert_eq!(
        bits_flags(eval(
            IeeeOperation::FusedMultiplyAdd(
                f32v(0x3f80_0000),
                f32v(0x7fc0_0012),
                f32v(0xff80_0021)
            ),
            even
        )),
        (0x7fc0_0012, flags(&[IeeeFlag::Invalid]))
    );
    // Strict `exact` retains the NaN result rather than refusing it.
    assert_eq!(
        bits_flags(eval(
            IeeeOperation::Add(f32v(0x7f80_0021), f32v(0x7fc0_0012)),
            RoundingMode::Exact
        )),
        (0x7fc0_0021, flags(&[IeeeFlag::Invalid]))
    );
}

// ---- rounding ---------------------------------------------------------------------

fn rounding_table(
    operation: IeeeOperation,
    down: u64,
    up: u64,
    up_modes: &[RoundingMode],
) -> Vec<(RoundingMode, u64)> {
    DIRECTIONS
        .into_iter()
        .map(|mode| {
            let result = done(eval(operation, mode));
            let expected = if up_modes.contains(&mode) { up } else { down };
            assert_eq!(result.value().bits(), expected, "{mode:?}");
            assert_eq!(result.flags(), flags(&[IeeeFlag::Inexact]), "{mode:?}");
            assert_eq!(result.provenance().rounding(), mode);
            assert_eq!(result.provenance().width(), operation_width(operation));
            assert_eq!(result.provenance().definition(), IEEE_DEFINITION);
            (mode, result.value().bits())
        })
        .collect()
}

fn operation_width(operation: IeeeOperation) -> IeeeWidth {
    match operation {
        IeeeOperation::Add(a, _)
        | IeeeOperation::Subtract(a, _)
        | IeeeOperation::Multiply(a, _)
        | IeeeOperation::Divide(a, _)
        | IeeeOperation::SquareRoot(a)
        | IeeeOperation::Negate(a)
        | IeeeOperation::FusedMultiplyAdd(a, _, _) => a.width(),
    }
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-2")]
#[test]
fn f07_f08_f10_each_direction_rounds_once_and_changes_provenance() {
    use RoundingMode::{NearestAway, TowardNegative, TowardPositive};
    let f07 = rounding_table(
        IeeeOperation::Add(f32v(0x3f80_0000), f32v(0x3380_0000)),
        0x3f80_0000,
        0x3f80_0001,
        &[NearestAway, TowardPositive],
    );
    rounding_table(
        IeeeOperation::Add(f32v(0xbf80_0000), f32v(0xb380_0000)),
        0xbf80_0000,
        0xbf80_0001,
        &[NearestAway, TowardNegative],
    );
    rounding_table(
        IeeeOperation::Add(f64v(0x3ff0_0000_0000_0000), f64v(0x3ca0_0000_0000_0000)),
        0x3ff0_0000_0000_0000,
        0x3ff0_0000_0000_0001,
        &[NearestAway, TowardPositive],
    );
    // A changed rounding mode changes both the bits and the run provenance.
    let distinct_bits: BTreeSet<_> = f07.iter().map(|(_, bits)| *bits).collect();
    assert_eq!(distinct_bits.len(), 2);
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-6")]
#[test]
fn f09_f14_strict_exact_refuses_with_would_be_flags_and_no_bits() {
    assert_eq!(
        eval(
            IeeeOperation::Add(f32v(0x3f80_0000), f32v(0x3380_0000)),
            RoundingMode::Exact
        ),
        not_exact(IeeeWidth::Binary32, flags(&[IeeeFlag::Inexact]))
    );
    let exact = done(eval(
        IeeeOperation::Add(f32v(0x3f80_0000), f32v(0x3400_0000)),
        RoundingMode::Exact,
    ));
    assert_eq!(
        (exact.value().bits(), exact.flags()),
        (0x3f80_0001, IeeeFlags::EMPTY)
    );
    assert_eq!(exact.provenance().rounding(), RoundingMode::Exact);

    let overflow = IeeeOperation::Add(f32v(0x7f7f_ffff), f32v(0x7f7f_ffff));
    let overflow_flags = flags(&[IeeeFlag::Overflow, IeeeFlag::Inexact]);
    assert_eq!(
        bits_flags(eval(overflow, RoundingMode::NearestEven)),
        (0x7f80_0000, overflow_flags)
    );
    assert_eq!(
        eval(overflow, RoundingMode::Exact),
        not_exact(IeeeWidth::Binary32, overflow_flags)
    );
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-4")]
#[test]
fn f11_fused_multiply_add_rounds_once_unlike_multiply_then_add() {
    let (a, b, c) = (f32v(0x3f80_0001), f32v(0x3f7f_fffe), f32v(0xbf80_0000));
    let even = RoundingMode::NearestEven;
    let fused = done(eval(IeeeOperation::FusedMultiplyAdd(a, b, c), even));
    assert_eq!(
        (fused.value().bits(), fused.flags()),
        (0xa880_0000, IeeeFlags::EMPTY)
    );
    let product = done(eval(IeeeOperation::Multiply(a, b), even));
    assert_eq!(product.flags(), flags(&[IeeeFlag::Inexact]));
    assert_eq!(
        bits_flags(eval(IeeeOperation::Add(product.value(), c), even)),
        (0x0000_0000, IeeeFlags::EMPTY)
    );
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-6")]
#[test]
fn f12_f13_invalid_and_divide_by_zero_under_every_policy_are_operation_local() {
    let invalid = flags(&[IeeeFlag::Invalid]);
    let divide = flags(&[IeeeFlag::DivideByZero]);
    for mode in RoundingMode::ALL {
        for operation in [
            IeeeOperation::Multiply(f32v(0x0000_0000), f32v(0x7f80_0000)),
            IeeeOperation::SquareRoot(f32v(0xbf80_0000)),
        ] {
            assert_eq!(
                bits_flags(eval(operation, mode)),
                (0x7fc0_0000, invalid),
                "{mode:?}"
            );
        }
        for (dividend, divisor, expected) in [
            (0x3f80_0000, 0x0000_0000, 0x7f80_0000),
            (0x3f80_0000, 0x8000_0000, 0xff80_0000),
            (0xbf80_0000, 0x0000_0000, 0xff80_0000),
            (0xbf80_0000, 0x8000_0000, 0x7f80_0000),
        ] {
            let env = limits(u64::MAX);
            assert_eq!(
                bits_flags(eval_with(
                    IeeeOperation::Divide(f32v(dividend), f32v(divisor)),
                    mode,
                    &env
                )),
                (expected, divide),
                "{mode:?}"
            );
            // The next operation on the same limits starts from a fresh flag set.
            let next = done(eval_with(
                IeeeOperation::Add(f32v(0x3f80_0000), f32v(0x3400_0000)),
                RoundingMode::Exact,
                &env,
            ));
            assert_eq!(
                (next.value().bits(), next.flags()),
                (0x3f80_0001, IeeeFlags::EMPTY)
            );
        }
    }
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-6")]
#[test]
fn f15_f16_exact_subnormals_raise_nothing_and_tiny_inexact_underflows() {
    let even = RoundingMode::NearestEven;
    assert_eq!(
        bits_flags(eval(
            IeeeOperation::Multiply(f32v(0x0080_0000), f32v(0x3f00_0000)),
            even
        )),
        (0x0040_0000, IeeeFlags::EMPTY)
    );
    assert_eq!(
        bits_flags(eval(
            IeeeOperation::Multiply(f32v(0x0080_0000), f32v(0x3f00_0000)),
            RoundingMode::Exact
        )),
        (0x0040_0000, IeeeFlags::EMPTY)
    );
    assert_eq!(
        bits_flags(eval(
            IeeeOperation::Multiply(f32v(0x0000_0001), f32v(0x3f00_0000)),
            even
        )),
        (
            0x0000_0000,
            flags(&[IeeeFlag::Underflow, IeeeFlag::Inexact])
        )
    );
}

// ---- classified paths, early stops and limit tuples ---------------------------------

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-7")]
#[test]
fn f17_f18_classified_paths_complete_and_stop_on_cancellation() {
    let nan_equal = |env: &Limited| {
        compare_ieee(
            IeeeComparison::NumericEqual,
            f32v(0x7fc0_0001),
            f32v(0x3f80_0000),
            &env.bounds,
            &env.storage,
        )
        .unwrap()
    };
    let env = limits(32);
    assert_eq!(nan_equal(&env), Outcome::Completed(false));
    assert!(stopped_cancelled(&nan_equal(&Limited::cancelled())));

    let invalid = IeeeOperation::Multiply(f32v(0x0000_0000), f32v(0x7f80_0000));
    assert_eq!(
        bits_flags(eval_with(invalid, RoundingMode::NearestEven, &env)),
        (0x7fc0_0000, flags(&[IeeeFlag::Invalid]))
    );
    assert!(stopped_cancelled(&eval_with(
        invalid,
        RoundingMode::NearestEven,
        &Limited::cancelled()
    )));
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-7")]
#[test]
fn f19_irrational_square_root_rounds_under_the_fixed_width_bound() {
    let root = IeeeOperation::SquareRoot(f32v(0x4000_0000));
    assert_eq!(
        bits_flags(eval_with(root, RoundingMode::NearestEven, &limits(32))),
        (0x3fb5_04f3, flags(&[IeeeFlag::Inexact]))
    );
    assert!(stopped_cancelled(&eval_with(
        root,
        RoundingMode::NearestEven,
        &Limited::cancelled()
    )));
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-7")]
#[test]
fn f10_binary64_limit_tuple_succeeds_and_one_bit_less_stops() {
    let f10 = IeeeOperation::Add(f64v(0x3ff0_0000_0000_0000), f64v(0x3ca0_0000_0000_0000));
    assert_eq!(
        bits_flags(eval_with(f10, RoundingMode::NearestEven, &limits(64))),
        (0x3ff0_0000_0000_0000, flags(&[IeeeFlag::Inexact]))
    );
    let tight = eval_with(f10, RoundingMode::NearestEven, &limits(63));
    assert!(stopped_on_bits(&tight, 63, 64), "{tight:?}");
    // An independent run keeps its own bits and flags.
    assert_eq!(
        bits_flags(eval(f10, RoundingMode::TowardPositive)),
        (0x3ff0_0000_0000_0001, flags(&[IeeeFlag::Inexact]))
    );
}

// ---- admission --------------------------------------------------------------------

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-10")]
#[test]
fn semantic_admission_refuses_missing_repeated_mismatched_or_reserved_bindings() {
    let mut roles: Vec<&str> = always_roles().iter().map(|role| role.as_str()).collect();
    roles.push("ieee_profile");
    assert!(admit_selection(&["ieee_operation"], &roles).is_ok());

    let reference = ieee_reference();
    assert_eq!(reference.identity, IEEE_DEFINITION);
    let admitted = admit_ieee_profile(std::slice::from_ref(&reference), &["acme::fma"]).unwrap();
    assert_eq!(admitted.definition(), &reference);

    let mut foreign = reference.clone();
    foreign.authority = "other".to_owned();
    let mut version = reference.clone();
    version.identity = "filament.value.ieee754-2019-default/v2".to_owned();
    let cases = [
        (admit_ieee_profile(&[], &[]), PackageCause::MissingMember),
        (
            admit_ieee_profile(&[reference.clone(), reference.clone()], &[]),
            PackageCause::ConflictingDefinition,
        ),
        (
            admit_ieee_profile(&[foreign], &[]),
            PackageCause::IncompatibleDefinition,
        ),
        (
            admit_ieee_profile(&[version], &[]),
            PackageCause::IncompatibleDefinition,
        ),
    ];
    for (outcome, cause) in cases {
        let refusal = outcome.unwrap_err();
        assert_eq!(refusal.code, PackageRefusalCode::InvalidPackage);
        assert_eq!(refusal.cause, cause);
    }
    let reserved: Vec<_> = ieee_intrinsic_identities().collect();
    assert_eq!(
        reserved,
        [
            "filament::value::ieee::sqrt",
            "filament::value::ieee::fma",
            "filament::value::ieee::numericEqual",
            "filament::value::ieee::totalOrder",
            "filament::value::ieee::bitIdentical",
        ]
    );
    for identity in reserved {
        let refusal =
            admit_ieee_profile(std::slice::from_ref(&reference), &[identity]).unwrap_err();
        assert_eq!(
            (refusal.code, refusal.cause),
            (
                PackageRefusalCode::InvalidPackage,
                PackageCause::ConflictingDefinition
            ),
            "{identity}"
        );
    }
}

// ---- explicit conversions ----------------------------------------------------------------

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-6")]
#[test]
fn explicit_width_and_exact_conversions_report_loss_or_refuse() {
    let convert = |value, target, mode| {
        let exec = TestExec::roomy();
        convert_ieee_width(value, target, mode, exec.bounds(), exec.storage())
    };
    let even = RoundingMode::NearestEven;
    assert_eq!(
        bits_flags(convert(
            f64v(0x3ff0_0000_0000_0001),
            IeeeWidth::Binary32,
            even
        )),
        (0x3f80_0000, flags(&[IeeeFlag::Inexact]))
    );
    assert_eq!(
        convert(
            f64v(0x3ff0_0000_0000_0001),
            IeeeWidth::Binary32,
            RoundingMode::Exact
        ),
        not_exact(IeeeWidth::Binary32, flags(&[IeeeFlag::Inexact]))
    );
    let overflow = flags(&[IeeeFlag::Overflow, IeeeFlag::Inexact]);
    assert_eq!(
        bits_flags(convert(
            f64v(0x7fef_ffff_ffff_ffff),
            IeeeWidth::Binary32,
            even
        )),
        (0x7f80_0000, overflow)
    );
    assert_eq!(
        bits_flags(convert(
            f64v(0x7fef_ffff_ffff_ffff),
            IeeeWidth::Binary32,
            RoundingMode::TowardZero
        )),
        (0x7f7f_ffff, overflow)
    );
    assert_eq!(
        bits_flags(convert(
            f64v(0x0000_0000_0000_0001),
            IeeeWidth::Binary32,
            even
        )),
        (
            0x0000_0000,
            flags(&[IeeeFlag::Underflow, IeeeFlag::Inexact])
        )
    );
    assert_eq!(
        bits_flags(convert(
            f32v(0x8000_0000),
            IeeeWidth::Binary64,
            RoundingMode::Exact
        )),
        (0x8000_0000_0000_0000, IeeeFlags::EMPTY)
    );
    assert_eq!(
        bits_flags(convert(f32v(0x7f80_0001), IeeeWidth::Binary64, even)),
        (0x7ff8_0000_0000_0001, flags(&[IeeeFlag::Invalid]))
    );
    assert_eq!(
        bits_flags(convert(
            f64v(0xfff8_0000_0000_0005),
            IeeeWidth::Binary32,
            even
        )),
        (0xffc0_0005, IeeeFlags::EMPTY)
    );
    assert!(matches!(
        refusal_of(convert(
            f64v(0x7ff8_0100_0000_0000),
            IeeeWidth::Binary32,
            even
        )),
        Some(Refusal::IeeeNanPayloadNotRepresentable { .. })
    ));

    let every = every_finite_ieee();
    let roomy = limits(u64::MAX);
    let to_exact = |value| to_rational(value, &every, &roomy);
    let half = to_exact(f32v(0xbf00_0000)).completed().unwrap();
    assert_eq!(
        half.value(),
        &crate::kernel::rational(Integer::from(-1_i64), Integer::from(2_i64)).unwrap()
    );
    assert_eq!(half.loss(), None);
    let zero = to_exact(f64v(0x8000_0000_0000_0000)).completed().unwrap();
    assert_eq!(zero.value(), &crate::kernel::whole(Integer::from(0_i64)));
    assert_eq!(zero.loss(), Some(IeeeExactLoss::NegativeZeroSign));
    for undefined in [
        f32v(0x7f80_0000),
        f32v(0x7fc0_0000),
        f64v(0xfff0_0000_0000_0001),
    ] {
        assert!(stopped_not_finite(&to_exact(undefined)));
    }

    let from_exact = |numerator: BigInt, denominator: BigInt, width, mode| {
        let value = crate::kernel::rational(
            crate::kernel::parse_integer(&numerator.to_string()),
            crate::kernel::parse_integer(&denominator.to_string()),
        )
        .unwrap();
        let exec = TestExec::roomy();
        exact_to_ieee(&value, width, mode, exec.bounds(), exec.storage())
    };
    let int = BigInt::from;
    assert_eq!(
        bits_flags(from_exact(int(1), int(3), IeeeWidth::Binary32, even)),
        (0x3eaa_aaab, flags(&[IeeeFlag::Inexact]))
    );
    assert_eq!(
        from_exact(int(1), int(3), IeeeWidth::Binary32, RoundingMode::Exact),
        not_exact(IeeeWidth::Binary32, flags(&[IeeeFlag::Inexact]))
    );
    assert_eq!(
        bits_flags(from_exact(
            int(-1),
            int(2),
            IeeeWidth::Binary32,
            RoundingMode::Exact
        )),
        (0xbf00_0000, IeeeFlags::EMPTY)
    );
    assert_eq!(
        bits_flags(from_exact(
            int(0),
            int(1),
            IeeeWidth::Binary64,
            RoundingMode::Exact
        )),
        (0, IeeeFlags::EMPTY)
    );
    assert_eq!(
        bits_flags(from_exact(
            BigInt::one() << 2000_u32,
            int(1),
            IeeeWidth::Binary64,
            even
        )),
        (0x7ff0_0000_0000_0000, overflow)
    );
    assert_eq!(
        bits_flags(from_exact(
            int(1),
            BigInt::one() << 2000_u32,
            IeeeWidth::Binary64,
            RoundingMode::TowardPositive
        )),
        (
            0x0000_0000_0000_0001,
            flags(&[IeeeFlag::Underflow, IeeeFlag::Inexact])
        )
    );

    // Every finite class round-trips exactly, and a cancelled run stops each
    // conversion before it produces a value.
    let roomy = limits(u64::MAX);
    let cancelled = Limited::cancelled();
    for width in IeeeWidth::ALL {
        let spec = Spec::of(width);
        for bits in spec.classes() {
            let value = spec.value(bits);
            let exact = match to_rational(value, &every, &roomy) {
                Outcome::Completed(exact) => exact,
                outcome if stopped_not_finite(&outcome) => {
                    assert!(matches!(
                        spec.decode(bits),
                        OClass::Nan { .. } | OClass::Inf(_)
                    ));
                    continue;
                }
                other => panic!("{bits:#x}: {other:?}"),
            };
            let back = done(exact_to_ieee(
                exact.value(),
                width,
                RoundingMode::Exact,
                &roomy.bounds,
                &roomy.storage,
            ));
            let expected = if exact.loss() == Some(IeeeExactLoss::NegativeZeroSign) {
                0
            } else {
                bits
            };
            assert_eq!(
                (back.value().bits(), back.flags()),
                (expected, IeeeFlags::EMPTY)
            );
            assert!(stopped_cancelled(&exact_to_ieee(
                exact.value(),
                width,
                even,
                &cancelled.bounds,
                &cancelled.storage
            )));
            assert!(stopped_cancelled(&convert_ieee_width(
                value,
                IeeeWidth::Binary64,
                even,
                &cancelled.bounds,
                &cancelled.storage
            )));
            assert!(stopped_cancelled(&to_rational(value, &every, &cancelled)));
        }
    }
}

// ---- generated class matrix -----------------------------------------------------------

/// A nonnegative-denominator exact rational.
type Q = (BigInt, BigInt);

fn q_int(value: i64) -> Q {
    (BigInt::from(value), BigInt::one())
}

fn q_cmp(left: &Q, right: &Q) -> Ordering {
    (&left.0 * &right.1).cmp(&(&right.0 * &left.1))
}

fn q_add(left: &Q, right: &Q) -> Q {
    (&left.0 * &right.1 + &right.0 * &left.1, &left.1 * &right.1)
}

fn q_mul(left: &Q, right: &Q) -> Q {
    (&left.0 * &right.0, &left.1 * &right.1)
}

fn q_div(left: &Q, right: &Q) -> Q {
    let (numerator, denominator) = (&left.0 * &right.1, &left.1 * &right.0);
    if denominator.is_negative() {
        (-numerator, -denominator)
    } else {
        (numerator, denominator)
    }
}

fn q_pow2(exponent: i64) -> Q {
    let shift = exponent.unsigned_abs();
    if exponent >= 0 {
        (BigInt::one() << shift, BigInt::one())
    } else {
        (BigInt::one(), BigInt::one() << shift)
    }
}

fn q_mid(left: &Q, right: &Q) -> Q {
    let sum = q_add(left, right);
    (sum.0, sum.1 * 2)
}

#[derive(Clone, Copy)]
struct Spec {
    width: IeeeWidth,
    exponent_bits: u32,
    fraction_bits: u32,
}

#[derive(Clone, Debug)]
enum OClass {
    Nan {
        signaling: bool,
    },
    Inf(bool),
    Zero(bool),
    /// Sign and magnitude.
    Fin(bool, Q),
}

impl Spec {
    fn of(width: IeeeWidth) -> Self {
        match width {
            IeeeWidth::Binary32 => Self {
                width,
                exponent_bits: 8,
                fraction_bits: 23,
            },
            IeeeWidth::Binary64 => Self {
                width,
                exponent_bits: 11,
                fraction_bits: 52,
            },
        }
    }

    fn value(self, bits: u64) -> IeeeValue {
        match self.width {
            IeeeWidth::Binary32 => IeeeValue::binary32(u32::try_from(bits).unwrap()),
            IeeeWidth::Binary64 => IeeeValue::binary64(bits),
        }
    }

    fn bias(self) -> i64 {
        (1 << (self.exponent_bits - 1)) - 1
    }

    fn emin(self) -> i64 {
        1 - self.bias()
    }

    fn sign(self) -> u64 {
        1 << (self.exponent_bits + self.fraction_bits)
    }

    fn exponent_mask(self) -> u64 {
        ((1 << self.exponent_bits) - 1) << self.fraction_bits
    }

    fn fraction_mask(self) -> u64 {
        (1 << self.fraction_bits) - 1
    }

    fn quiet(self) -> u64 {
        1 << (self.fraction_bits - 1)
    }

    fn infinity(self, negative: bool) -> u64 {
        self.exponent_mask() | if negative { self.sign() } else { 0 }
    }

    fn max_finite(self) -> u64 {
        self.exponent_mask() - (1 << self.fraction_bits) + self.fraction_mask()
    }

    fn signed(self, negative: bool, bits: u64) -> u64 {
        bits | if negative { self.sign() } else { 0 }
    }

    /// Magnitude of the nonnegative finite pattern `bits`.
    fn magnitude(self, bits: u64) -> Q {
        let field = (bits & self.exponent_mask()) >> self.fraction_bits;
        let fraction = BigInt::from(bits & self.fraction_mask());
        let fraction_bits = i64::from(self.fraction_bits);
        if field == 0 {
            q_mul(
                &(fraction, BigInt::one()),
                &q_pow2(self.emin() - fraction_bits),
            )
        } else {
            let significand = fraction + (BigInt::one() << self.fraction_bits);
            let exponent = i64::try_from(field).unwrap() - self.bias() - fraction_bits;
            q_mul(&(significand, BigInt::one()), &q_pow2(exponent))
        }
    }

    fn decode(self, bits: u64) -> OClass {
        let negative = bits & self.sign() != 0;
        let magnitude_bits = bits & !self.sign();
        if magnitude_bits & self.exponent_mask() == self.exponent_mask() {
            if magnitude_bits & self.fraction_mask() == 0 {
                OClass::Inf(negative)
            } else {
                OClass::Nan {
                    signaling: magnitude_bits & self.quiet() == 0,
                }
            }
        } else if magnitude_bits == 0 {
            OClass::Zero(negative)
        } else {
            OClass::Fin(negative, self.magnitude(magnitude_bits))
        }
    }

    /// Signs, zeros, subnormal and normal extrema, an odd significand, the
    /// infinities and signaling/quiet NaNs of both signs.
    fn classes(self) -> Vec<u64> {
        let one = (self.bias() as u64) << self.fraction_bits;
        let three = one + (1 << self.fraction_bits) + self.quiet();
        let exponent = self.exponent_mask();
        [
            0,
            1,
            self.fraction_mask(),
            1 << self.fraction_bits,
            self.max_finite(),
            one,
            three,
            exponent,
        ]
        .into_iter()
        .flat_map(|bits| [bits, bits | self.sign()])
        .chain([
            exponent | 1,
            self.sign() | exponent | 2,
            exponent | self.quiet() | 3,
            self.sign() | exponent | self.quiet(),
        ])
        .collect()
    }

    /// Round a nonzero real, given only through `cmp(q) = |x| ⋚ q`, by
    /// searching the ordered positive patterns.
    fn round(
        self,
        negative: bool,
        cmp: &dyn Fn(&Q) -> Ordering,
        mode: RoundingMode,
    ) -> (u64, IeeeFlags) {
        let max = self.max_finite();
        let beyond = q_pow2(self.bias() + 1);
        let value = |bits: u64| {
            if bits > max {
                beyond.clone()
            } else {
                self.magnitude(bits)
            }
        };
        let (mut low, mut high) = (0_u64, max + 1);
        if cmp(&beyond) != Ordering::Less {
            low = max;
        } else {
            while high - low > 1 {
                let middle = low + (high - low) / 2;
                if cmp(&value(middle)) == Ordering::Less {
                    high = middle;
                } else {
                    low = middle;
                }
            }
        }
        if low > 0 && cmp(&value(low)) == Ordering::Equal {
            return (self.signed(negative, low), IeeeFlags::EMPTY);
        }
        let direction = if mode == RoundingMode::Exact {
            RoundingMode::NearestEven
        } else {
            mode
        };
        let away = match direction {
            RoundingMode::NearestEven => match cmp(&q_mid(&value(low), &value(low + 1))) {
                Ordering::Greater => true,
                Ordering::Equal => low & 1 == 1,
                Ordering::Less => false,
            },
            RoundingMode::NearestAway => {
                cmp(&q_mid(&value(low), &value(low + 1))) != Ordering::Less
            }
            RoundingMode::TowardZero => false,
            RoundingMode::TowardPositive => !negative,
            RoundingMode::TowardNegative | RoundingMode::Exact => negative,
        };
        let mut raised = vec![IeeeFlag::Inexact];
        let chose_beyond = away && low == max;
        if chose_beyond || cmp(&beyond) != Ordering::Less {
            raised.push(IeeeFlag::Overflow);
            let bits = if chose_beyond {
                self.infinity(negative)
            } else {
                self.signed(negative, max)
            };
            return (bits, flags(&raised));
        }
        let least_normal = q_pow2(self.emin());
        let below = q_add(
            &least_normal,
            &(
                -q_pow2(self.emin() - i64::from(self.fraction_bits) - 1).0,
                q_pow2(self.emin() - i64::from(self.fraction_bits) - 1).1,
            ),
        );
        let reaches_normal = cmp(&below) == Ordering::Greater
            && match direction {
                RoundingMode::NearestEven | RoundingMode::NearestAway => {
                    cmp(&q_mid(&below, &least_normal)) != Ordering::Less
                }
                RoundingMode::TowardZero => false,
                RoundingMode::TowardPositive => !negative,
                RoundingMode::TowardNegative | RoundingMode::Exact => negative,
            };
        if cmp(&least_normal) == Ordering::Less && !reaches_normal {
            raised.push(IeeeFlag::Underflow);
        }
        let bits = if away { low + 1 } else { low };
        (self.signed(negative, bits), flags(&raised))
    }
}

#[derive(Clone, Copy, Debug)]
enum OOp {
    Add,
    Subtract,
    Multiply,
    Divide,
    SquareRoot,
    Fma,
}

#[derive(Debug, PartialEq)]
enum Expected {
    Done { bits: u64, flags: IeeeFlags },
    NotExact(IeeeFlags),
}

enum Real {
    Zero(bool),
    Rational(Q),
    Root(Q),
}

fn signed_q(class: &OClass) -> Q {
    match class {
        OClass::Fin(true, magnitude) => (-magnitude.0.clone(), magnitude.1.clone()),
        OClass::Fin(false, magnitude) => magnitude.clone(),
        OClass::Zero(_) | OClass::Inf(_) | OClass::Nan { .. } => q_int(0),
    }
}

fn is_negative(class: &OClass) -> bool {
    matches!(
        class,
        OClass::Inf(true) | OClass::Zero(true) | OClass::Fin(true, _)
    )
}

fn zero_sum(left: bool, right: bool, mode: RoundingMode) -> bool {
    if left == right {
        left
    } else {
        mode == RoundingMode::TowardNegative
    }
}

fn oracle(spec: Spec, operation: OOp, operands: &[u64], mode: RoundingMode) -> Expected {
    let special = |bits, raised: &[IeeeFlag]| Expected::Done {
        bits,
        flags: flags(raised),
    };
    let invalid = special(spec.exponent_mask() | spec.quiet(), &[IeeeFlag::Invalid]);
    let classes: Vec<OClass> = operands.iter().map(|bits| spec.decode(*bits)).collect();
    if let Some(index) = classes
        .iter()
        .position(|class| matches!(class, OClass::Nan { .. }))
    {
        let signaling = classes
            .iter()
            .any(|class| matches!(class, OClass::Nan { signaling: true }));
        let raised: &[IeeeFlag] = if signaling { &[IeeeFlag::Invalid] } else { &[] };
        return special(operands[index] | spec.quiet(), raised);
    }
    let negate = |class: &OClass| match class {
        OClass::Inf(negative) => OClass::Inf(!negative),
        OClass::Zero(negative) => OClass::Zero(!negative),
        OClass::Fin(negative, magnitude) => OClass::Fin(!negative, magnitude.clone()),
        OClass::Nan { signaling } => OClass::Nan {
            signaling: *signaling,
        },
    };
    let sum_real = |left: &OClass, right: &OClass| -> Real {
        if let (OClass::Zero(x), OClass::Zero(y)) = (left, right) {
            return Real::Zero(zero_sum(*x, *y, mode));
        }
        let total = q_add(&signed_q(left), &signed_q(right));
        if total.0.is_zero() {
            Real::Zero(mode == RoundingMode::TowardNegative)
        } else {
            Real::Rational(total)
        }
    };
    let real = match (operation, classes.as_slice()) {
        (OOp::Add | OOp::Subtract, [a, b]) => {
            let b = if matches!(operation, OOp::Subtract) {
                negate(b)
            } else {
                b.clone()
            };
            match (a, &b) {
                (OClass::Inf(x), OClass::Inf(y)) if x != y => return invalid,
                (OClass::Inf(x), _) | (_, OClass::Inf(x)) => {
                    return special(spec.infinity(*x), &[])
                }
                _ => sum_real(a, &b),
            }
        }
        (OOp::Multiply, [a, b]) => {
            let negative = is_negative(a) != is_negative(b);
            match (a, b) {
                (OClass::Inf(_), OClass::Zero(_)) | (OClass::Zero(_), OClass::Inf(_)) => {
                    return invalid
                }
                (OClass::Inf(_), _) | (_, OClass::Inf(_)) => {
                    return special(spec.infinity(negative), &[])
                }
                (OClass::Zero(_), _) | (_, OClass::Zero(_)) => Real::Zero(negative),
                _ => Real::Rational(q_mul(&signed_q(a), &signed_q(b))),
            }
        }
        (OOp::Divide, [a, b]) => {
            let negative = is_negative(a) != is_negative(b);
            match (a, b) {
                (OClass::Inf(_), OClass::Inf(_)) | (OClass::Zero(_), OClass::Zero(_)) => {
                    return invalid
                }
                (OClass::Inf(_), _) => return special(spec.infinity(negative), &[]),
                (_, OClass::Inf(_)) => {
                    return special(spec.signed(negative, 0), &[]);
                }
                (_, OClass::Zero(_)) => {
                    return special(spec.infinity(negative), &[IeeeFlag::DivideByZero])
                }
                (OClass::Zero(_), _) => Real::Zero(negative),
                _ => Real::Rational(q_div(&signed_q(a), &signed_q(b))),
            }
        }
        (OOp::SquareRoot, [a]) => match a {
            OClass::Inf(false) => return special(spec.infinity(false), &[]),
            OClass::Inf(true) | OClass::Fin(true, _) => return invalid,
            OClass::Zero(negative) => Real::Zero(*negative),
            OClass::Fin(false, magnitude) => Real::Root(magnitude.clone()),
            OClass::Nan { .. } => unreachable!(),
        },
        (OOp::Fma, [a, b, c]) => {
            let product_negative = is_negative(a) != is_negative(b);
            match (a, b, c) {
                (OClass::Inf(_), OClass::Zero(_), _) | (OClass::Zero(_), OClass::Inf(_), _) => {
                    return invalid
                }
                (OClass::Inf(_), _, OClass::Inf(z)) | (_, OClass::Inf(_), OClass::Inf(z))
                    if *z != product_negative =>
                {
                    return invalid
                }
                (OClass::Inf(_), _, _) | (_, OClass::Inf(_), _) => {
                    return special(spec.infinity(product_negative), &[])
                }
                (_, _, OClass::Inf(z)) => return special(spec.infinity(*z), &[]),
                _ => {
                    let product = if matches!(a, OClass::Zero(_)) || matches!(b, OClass::Zero(_)) {
                        OClass::Zero(product_negative)
                    } else {
                        let value = q_mul(&signed_q(a), &signed_q(b));
                        let magnitude = (value.0.abs(), value.1);
                        OClass::Fin(product_negative, magnitude)
                    };
                    sum_real(&product, c)
                }
            }
        }
        _ => unreachable!("operand count matches the operation"),
    };
    let (bits, raised) = match real {
        Real::Zero(negative) => (spec.signed(negative, 0), IeeeFlags::EMPTY),
        Real::Rational(value) => {
            let negative = value.0.is_negative();
            let magnitude = (value.0.abs(), value.1.abs());
            spec.round(negative, &|q: &Q| q_cmp(&magnitude, q), mode)
        }
        Real::Root(radicand) => spec.round(false, &|q: &Q| q_cmp(&radicand, &q_mul(q, q)), mode),
    };
    if mode == RoundingMode::Exact && !raised.is_empty() {
        Expected::NotExact(raised)
    } else {
        Expected::Done {
            bits,
            flags: raised,
        }
    }
}

fn to_operation(spec: Spec, operation: OOp, operands: &[u64]) -> IeeeOperation {
    let value = |index: usize| spec.value(operands[index]);
    match operation {
        OOp::Add => IeeeOperation::Add(value(0), value(1)),
        OOp::Subtract => IeeeOperation::Subtract(value(0), value(1)),
        OOp::Multiply => IeeeOperation::Multiply(value(0), value(1)),
        OOp::Divide => IeeeOperation::Divide(value(0), value(1)),
        OOp::SquareRoot => IeeeOperation::SquareRoot(value(0)),
        OOp::Fma => IeeeOperation::FusedMultiplyAdd(value(0), value(1), value(2)),
    }
}

fn check_vector(spec: Spec, operation: OOp, operands: &[u64], mode: RoundingMode, cancel: bool) {
    let expected = oracle(spec, operation, operands, mode);
    let request = to_operation(spec, operation, operands);
    let outcome = eval(request, mode);
    let context = format!("{:?} {operation:?} {operands:#x?} {mode:?}", spec.width);
    match (&expected, outcome) {
        (Expected::Done { bits, flags }, Outcome::Completed(result)) => {
            assert_eq!(
                (result.value().bits(), result.flags()),
                (*bits, *flags),
                "{context}"
            );
            assert_eq!(result.value().width(), spec.width, "{context}");
            assert_eq!(result.provenance().rounding(), mode, "{context}");
        }
        (Expected::NotExact(would_be), outcome) => match refusal_of(outcome) {
            Some(Refusal::IeeeNotExact { would_be: got, .. }) => {
                assert_eq!(*would_be, got, "{context}");
            }
            other => panic!("{context}: expected not-exact refusal, got {other:?}"),
        },
        (expected, outcome) => panic!("{context}: expected {expected:?}, got {outcome:?}"),
    }
    if cancel {
        assert!(
            stopped_cancelled(&eval_with(request, mode, &Limited::cancelled())),
            "{context}"
        );
    }
}

#[trace(
    "FSpec-TC-193",
    "FSpec-FR-148-AC-1",
    "FSpec-FR-148-AC-2",
    "FSpec-FR-148-AC-4",
    "FSpec-FR-148-AC-6",
    "FSpec-FR-148-AC-7"
)]
#[test]
fn generated_class_matrix_matches_the_exact_real_oracle_with_every_denial() {
    for width in IeeeWidth::ALL {
        let spec = Spec::of(width);
        let classes = spec.classes();
        for mode in RoundingMode::ALL {
            for a in &classes {
                check_vector(spec, OOp::SquareRoot, &[*a], mode, true);
                for b in &classes {
                    for operation in [OOp::Add, OOp::Subtract, OOp::Multiply, OOp::Divide] {
                        check_vector(spec, operation, &[*a, *b], mode, true);
                    }
                    for c in &classes {
                        check_vector(
                            spec,
                            OOp::Fma,
                            &[*a, *b, *c],
                            mode,
                            mode == RoundingMode::NearestEven,
                        );
                    }
                }
            }
        }
    }
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-6")]
#[test]
fn generated_signed_zero_and_directed_overflow_rules_hold_for_every_direction() {
    for width in IeeeWidth::ALL {
        let spec = Spec::of(width);
        let one = (spec.bias() as u64) << spec.fraction_bits;
        for mode in RoundingMode::ALL {
            // x + (-x) is +0 except toward-negative; -0 + -0 is -0.
            let cancel = done(eval(
                IeeeOperation::Add(spec.value(one), spec.value(one | spec.sign())),
                mode,
            ));
            let negative_zero = mode == RoundingMode::TowardNegative;
            assert_eq!(
                cancel.value().bits(),
                spec.signed(negative_zero, 0),
                "{mode:?}"
            );
            let zeros = done(eval(
                IeeeOperation::Add(spec.value(spec.sign()), spec.value(spec.sign())),
                mode,
            ));
            assert_eq!(zeros.value().bits(), spec.sign());
            let root = done(eval(
                IeeeOperation::SquareRoot(spec.value(spec.sign())),
                mode,
            ));
            assert_eq!(root.value().bits(), spec.sign());
        }
        for (mode, positive, negative) in [
            (
                RoundingMode::NearestEven,
                spec.infinity(false),
                spec.infinity(true),
            ),
            (
                RoundingMode::NearestAway,
                spec.infinity(false),
                spec.infinity(true),
            ),
            (
                RoundingMode::TowardZero,
                spec.max_finite(),
                spec.signed(true, spec.max_finite()),
            ),
            (
                RoundingMode::TowardPositive,
                spec.infinity(false),
                spec.signed(true, spec.max_finite()),
            ),
            (
                RoundingMode::TowardNegative,
                spec.max_finite(),
                spec.infinity(true),
            ),
        ] {
            let max = spec.max_finite();
            for (sign, expected) in [(0, positive), (spec.sign(), negative)] {
                assert_eq!(
                    bits_flags(eval(
                        IeeeOperation::Add(spec.value(max | sign), spec.value(max | sign)),
                        mode
                    )),
                    (expected, flags(&[IeeeFlag::Overflow, IeeeFlag::Inexact])),
                    "{width:?} {mode:?}"
                );
            }
        }
    }
}

// ---- limit, signed-zero and conversion vectors ---------------------------------

/// An unlimited tuple except for the integer-part bit limit.
fn limits(integer_bits: u64) -> Limited {
    Limited::new(ValueLimits {
        integer_bits,
        ..UNLIMITED
    })
}

/// Whether `outcome` stopped on the integer-bits limit `bound`, needing more.
fn stopped_on_bits<T>(outcome: &Outcome<T>, bound: u64, needed_bits: u64) -> bool {
    matches!(
        outcome,
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: max,
            needed: Needed::Exact(n) | Needed::AtLeast(n),
        }) if *max == bound && *n >= needed_bits
    )
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-7")]
#[test]
fn a_largest_scale_decimal_source_is_sized_without_materializing_its_power() {
    // bits(10^4294967295) = floor(4294967295 × log2(10)) + 1.
    let source = crate::kernel::decimal(Integer::from(1_i64), u32::MAX);
    let env = limits(64);
    let outcome = exact_to_ieee(
        &source,
        IeeeWidth::Binary64,
        RoundingMode::NearestEven,
        &env.bounds,
        &env.storage,
    );
    assert!(stopped_on_bits(&outcome, 64, 14_267_572_524), "{outcome:?}");
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-8")]
#[test]
fn f20_cross_width_comparisons_refuse_ill_typed_before_any_limit_check() {
    let env = limits(0);
    for comparison in IeeeComparison::ALL {
        assert_eq!(
            compare_ieee(
                comparison,
                f32v(0x3f80_0000),
                f64v(0x3ff0_0000_0000_0000),
                &env.bounds,
                &env.storage
            ),
            Err(IllTyped {
                cause: IllTypedCause::DistinctIeeeWidths
            })
        );
    }

    let one = Integer::from(1_i64);
    let wide = f64v(0x3ff0_0000_0000_0000);
    for (attempt, cause) in [
        (
            evaluate_ieee(
                IeeeOperation::Add(f32v(0x3f80_0000), wide),
                RoundingMode::NearestEven,
                &env.bounds,
                &env.storage,
            )
            .map(|_| ()),
            IllTypedCause::DistinctIeeeWidths,
        ),
        (
            evaluate_ieee(
                IeeeOperation::Add(
                    IeeeOperand::Ieee(f32v(0x3f80_0000)),
                    IeeeOperand::Exact(ExactScalar::from(&one)),
                ),
                RoundingMode::NearestEven,
                &env.bounds,
                &env.storage,
            )
            .map(|_| ()),
            IllTypedCause::IeeeWithExactOperand,
        ),
        (
            compare_ieee(
                IeeeComparison::NumericEqual,
                f32v(0x3f80_0000),
                ExactScalar::from(&one),
                &env.bounds,
                &env.storage,
            )
            .map(|_| ()),
            IllTypedCause::IeeeWithExactOperand,
        ),
    ] {
        assert_eq!(attempt, Err(IllTyped { cause }));
    }
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-8")]
#[test]
fn f21_zero_operands_keep_their_signs() {
    let even = RoundingMode::NearestEven;
    for (operation, expected) in [
        (
            IeeeOperation::Add(f32v(0x0000_0000), f32v(0x0000_0000)),
            0x0000_0000,
        ),
        (
            IeeeOperation::Multiply(f32v(0x8000_0000), f32v(0x3f80_0000)),
            0x8000_0000,
        ),
    ] {
        assert_eq!(
            bits_flags(eval_with(operation, even, &limits(32))),
            (expected, IeeeFlags::EMPTY)
        );
    }
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-8")]
#[test]
fn f22_strict_exact_refuses_an_inexact_sum() {
    let f09 = IeeeOperation::Add(f32v(0x3f80_0000), f32v(0x3380_0000));
    assert_eq!(
        eval_with(f09, RoundingMode::Exact, &limits(32)),
        not_exact(IeeeWidth::Binary32, flags(&[IeeeFlag::Inexact]))
    );
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-8")]
#[test]
fn f23_strict_exact_would_be_flags_follow_nearest_even() {
    let f23 = IeeeOperation::Add(f32v(0x7f7f_ffff), f32v(0x7300_0000));
    assert_eq!(
        bits_flags(eval(f23, RoundingMode::NearestEven)),
        (0x7f80_0000, flags(&[IeeeFlag::Overflow, IeeeFlag::Inexact]))
    );
    assert_eq!(
        bits_flags(eval(f23, RoundingMode::TowardZero)),
        (0x7f7f_ffff, flags(&[IeeeFlag::Inexact]))
    );
    assert_eq!(
        eval(f23, RoundingMode::Exact),
        not_exact(
            IeeeWidth::Binary32,
            flags(&[IeeeFlag::Overflow, IeeeFlag::Inexact])
        )
    );
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-9")]
#[test]
fn f24_conversions_stop_on_the_integer_bit_limit_of_their_stated_widths() {
    let even = RoundingMode::NearestEven;
    let env = limits(64);
    assert_eq!(
        bits_flags(convert_ieee_width(
            f32v(0x3f80_0000),
            IeeeWidth::Binary64,
            even,
            &env.bounds,
            &env.storage
        )),
        (0x3ff0_0000_0000_0000, IeeeFlags::EMPTY)
    );
    let env = limits(32);
    let widened = convert_ieee_width(
        f32v(0x3f80_0000),
        IeeeWidth::Binary64,
        even,
        &env.bounds,
        &env.storage,
    );
    assert!(stopped_on_bits(&widened, 32, 64), "{widened:?}");
    let narrowed = convert_ieee_width(
        f64v(0x3ff0_0000_0000_0000),
        IeeeWidth::Binary32,
        even,
        &env.bounds,
        &env.storage,
    );
    assert!(stopped_on_bits(&narrowed, 32, 64), "{narrowed:?}");

    let third = crate::kernel::rational(Integer::from(1_i64), Integer::from(3_i64)).unwrap();
    assert_eq!(
        bits_flags(exact_to_ieee(
            &third,
            IeeeWidth::Binary32,
            even,
            &env.bounds,
            &env.storage
        )),
        (0x3eaa_aaab, flags(&[IeeeFlag::Inexact]))
    );
    let tight = limits(2);
    let third_stopped = exact_to_ieee(
        &third,
        IeeeWidth::Binary32,
        even,
        &tight.bounds,
        &tight.storage,
    );
    assert!(stopped_on_bits(&third_stopped, 2, 32), "{third_stopped:?}");

    let int = BigInt::from;
    let unit_halves = rational_type(&int(0), &int(1), &int(1), &int(2));
    let half = to_rational(f32v(0x3f00_0000), &unit_halves, &env)
        .completed()
        .unwrap();
    assert_eq!(half.value(), &ratio(1, 2));
    assert_eq!(half.value().max_part_bits(), 2);
    let not_finite = to_rational(f32v(0x7fc0_0000), &unit_halves, &env);
    assert!(stopped_not_finite(&not_finite), "{not_finite:?}");
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-9")]
#[test]
fn f25_nan_width_conversion_keeps_sign_and_payload_or_refuses() {
    let even = RoundingMode::NearestEven;
    for (source, target, limit_bits, expected, raised) in [
        (
            f64v(0x7ff0_0000_0000_0001),
            IeeeWidth::Binary32,
            64,
            0x7fc0_0001,
            flags(&[IeeeFlag::Invalid]),
        ),
        (
            f64v(0xfff8_0000_0000_0003),
            IeeeWidth::Binary32,
            64,
            0xffc0_0003,
            IeeeFlags::EMPTY,
        ),
        (
            f32v(0x7fc0_0001),
            IeeeWidth::Binary64,
            32,
            0x7ff8_0000_0000_0001,
            IeeeFlags::EMPTY,
        ),
    ] {
        let env = limits(limit_bits);
        let result = done(convert_ieee_width(
            source,
            target,
            even,
            &env.bounds,
            &env.storage,
        ));
        assert_eq!((result.value().bits(), result.flags()), (expected, raised));
        assert_eq!(result.value().width(), target);
    }

    let wide_payload = f64v(0x7ff8_0000_0040_0000);
    let env = limits(64);
    assert!(matches!(
        refusal_of(convert_ieee_width(
            wide_payload,
            IeeeWidth::Binary32,
            even,
            &env.bounds,
            &env.storage
        )),
        Some(Refusal::IeeeNanPayloadNotRepresentable { .. })
    ));
    assert_eq!(
        Refusal::IeeeNanPayloadNotRepresentable {
            target: IeeeWidth::Binary32,
            source: IeeeWidth::Binary64,
        }
        .code(),
        Some("ieee_nan_payload_not_representable")
    );

    // A signaling source is refused before the NaN is consumed, so no
    // `invalid` flag exists to report.
    assert!(matches!(
        refusal_of(convert_ieee_width(
            f64v(0x7ff0_0000_0040_0000),
            IeeeWidth::Binary32,
            even,
            &env.bounds,
            &env.storage
        )),
        Some(Refusal::IeeeNanPayloadNotRepresentable { .. })
    ));
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-8", "FSpec-FR-148-AC-9")]
#[test]
fn f26_zero_signs_survive_width_conversion_sums_and_differences() {
    let even = RoundingMode::NearestEven;
    let env = limits(64);
    assert_eq!(
        bits_flags(convert_ieee_width(
            f32v(0x8000_0000),
            IeeeWidth::Binary64,
            even,
            &env.bounds,
            &env.storage
        )),
        (0x8000_0000_0000_0000, IeeeFlags::EMPTY)
    );

    let (negative_zero, positive_zero) = (f32v(0x8000_0000), f32v(0x0000_0000));
    let (one, minus_one) = (f32v(0x3f80_0000), f32v(0xbf80_0000));
    for mode in DIRECTIONS.into_iter().chain([RoundingMode::Exact]) {
        let cancelled = if mode == RoundingMode::TowardNegative {
            0x8000_0000
        } else {
            0x0000_0000
        };
        for (operation, expected) in [
            (
                IeeeOperation::Add(negative_zero, negative_zero),
                0x8000_0000,
            ),
            (IeeeOperation::Add(one, minus_one), cancelled),
            (
                IeeeOperation::Subtract(negative_zero, positive_zero),
                0x8000_0000,
            ),
            (
                IeeeOperation::Subtract(positive_zero, positive_zero),
                cancelled,
            ),
            (IeeeOperation::Subtract(one, one), cancelled),
        ] {
            assert_eq!(
                bits_flags(eval(operation, mode)),
                (expected, IeeeFlags::EMPTY),
                "{operation:?} {mode:?}"
            );
        }
    }
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-8")]
#[test]
fn fused_multiply_add_exact_zero_takes_the_sum_sign_rule() {
    // FR-148: `fma(x, y, z)` applies the sum rule to `x × y`, signed by the
    // exclusive or of the signs of `x` and `y`, and `z`.
    let (negative_zero, positive_zero) = (f32v(0x8000_0000), f32v(0x0000_0000));
    let (one, minus_one) = (f32v(0x3f80_0000), f32v(0xbf80_0000));
    for mode in DIRECTIONS.into_iter().chain([RoundingMode::Exact]) {
        let opposite = if mode == RoundingMode::TowardNegative {
            0x8000_0000
        } else {
            0x0000_0000
        };
        for (operands, expected) in [
            ((negative_zero, one, negative_zero), 0x8000_0000),
            ((negative_zero, minus_one, positive_zero), 0x0000_0000),
            ((positive_zero, minus_one, negative_zero), 0x8000_0000),
            ((negative_zero, one, positive_zero), opposite),
            ((positive_zero, one, negative_zero), opposite),
            ((one, one, minus_one), opposite),
            ((minus_one, one, one), opposite),
        ] {
            let (x, y, z) = operands;
            assert_eq!(
                bits_flags(eval(IeeeOperation::FusedMultiplyAdd(x, y, z), mode)),
                (expected, IeeeFlags::EMPTY),
                "{operands:?} {mode:?}"
            );
        }
    }
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-9")]
#[test]
fn f27_ieee_to_rational_sizes_maxparts_and_admits_membership_before_retention() {
    let int = BigInt::from;
    let smallest = BigInt::one() << 1074_u32;
    let tiny_type = rational_type(&int(0), &int(1), &int(1), &smallest);
    let tiny = to_rational(f64v(0x0000_0000_0000_0001), &tiny_type, &limits(1075))
        .completed()
        .unwrap();
    assert_eq!(
        tiny.value(),
        &crate::kernel::rational(Integer::from(1_i64), big(&smallest)).unwrap()
    );
    let tiny_stopped = to_rational(f64v(0x0000_0000_0000_0001), &tiny_type, &limits(1074));
    assert!(
        stopped_on_bits(&tiny_stopped, 1074, 1075),
        "{tiny_stopped:?}"
    );

    let zero_type = rational_type(&int(0), &int(0), &int(1), &int(1));
    let zero = to_rational(f32v(0x8000_0000), &zero_type, &limits(32))
        .completed()
        .unwrap();
    assert_eq!(zero.value(), &ratio(0, 1));
    assert_eq!(zero.loss(), Some(IeeeExactLoss::NegativeZeroSign));

    let unit_halves = rational_type(&int(0), &int(1), &int(1), &int(2));
    let infinite = to_rational(f32v(0x7f80_0000), &unit_halves, &limits(32));
    assert!(stopped_not_finite(&infinite), "{infinite:?}");

    let integers = rational_type(&int(0), &int(1), &int(1), &int(1));
    let Some(refusal) = refusal_of(to_rational(f32v(0x3f00_0000), &integers, &limits(32))) else {
        panic!("a half is outside Rational[0, 1; 1, 1]");
    };
    assert!(
        matches!(&refusal, Refusal::IeeeRationalOutOfDomain { target } if **target == integers)
    );
    assert_eq!(refusal.code(), Some("ieee_rational_out_of_domain"));
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-9")]
#[test]
fn f28_decimal_source_is_sized_by_its_retained_representation() {
    let decimal = crate::kernel::decimal(Integer::from(100_i64), 2);
    let even = RoundingMode::NearestEven;
    let env = limits(32);
    assert_eq!(
        bits_flags(exact_to_ieee(
            &decimal,
            IeeeWidth::Binary32,
            even,
            &env.bounds,
            &env.storage
        )),
        (0x3f80_0000, IeeeFlags::EMPTY)
    );
    let tight = limits(6);
    let stopped = exact_to_ieee(
        &decimal,
        IeeeWidth::Binary32,
        even,
        &tight.bounds,
        &tight.storage,
    );
    assert!(stopped_on_bits(&stopped, 6, 7), "{stopped:?}");
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-8")]
#[test]
fn f29_strict_exact_near_extremes_reports_only_inexact() {
    let inexact = flags(&[IeeeFlag::Inexact]);
    for (operation, expected) in [
        (
            IeeeOperation::Add(f32v(0x7f7f_ffff), f32v(0x7280_0000)),
            0x7f7f_ffff,
        ),
        (
            IeeeOperation::Multiply(f32v(0x007f_ffff), f32v(0x3f80_0001)),
            0x0080_0000,
        ),
    ] {
        assert_eq!(
            bits_flags(eval(operation, RoundingMode::NearestEven)),
            (expected, inexact),
            "{operation:?}"
        );
        assert_eq!(
            eval(operation, RoundingMode::Exact),
            not_exact(IeeeWidth::Binary32, inexact),
            "{operation:?}"
        );
    }
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-8")]
#[test]
fn f30_square_root_of_negative_zero_is_negative_zero() {
    let root = IeeeOperation::SquareRoot(f32v(0x8000_0000));
    assert_eq!(
        bits_flags(eval_with(root, RoundingMode::NearestEven, &limits(32))),
        (0x8000_0000, IeeeFlags::EMPTY)
    );
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-9")]
#[test]
fn f31_narrowing_conversion_rounds_overflows_and_underflows_once() {
    let narrow = |bits, mode| {
        let env = limits(64);
        convert_ieee_width(
            f64v(bits),
            IeeeWidth::Binary32,
            mode,
            &env.bounds,
            &env.storage,
        )
    };
    let even = RoundingMode::NearestEven;

    assert_eq!(
        bits_flags(narrow(0xfff0_0000_0000_0000, even)),
        (0xff80_0000, IeeeFlags::EMPTY)
    );

    let inexact = flags(&[IeeeFlag::Inexact]);
    let tenth = 0x3fb9_9999_9999_999a;
    assert_eq!(bits_flags(narrow(tenth, even)), (0x3dcc_cccd, inexact));
    assert_eq!(
        narrow(tenth, RoundingMode::Exact),
        not_exact(IeeeWidth::Binary32, inexact)
    );

    assert_eq!(
        bits_flags(narrow(0x47ef_ffff_e000_0000, even)),
        (0x7f7f_ffff, IeeeFlags::EMPTY)
    );
    let halfway = 0x47ef_ffff_f000_0000;
    assert_eq!(
        bits_flags(narrow(halfway, even)),
        (0x7f80_0000, flags(&[IeeeFlag::Overflow, IeeeFlag::Inexact]))
    );
    assert_eq!(
        bits_flags(narrow(halfway, RoundingMode::TowardZero)),
        (0x7f7f_ffff, inexact)
    );

    let smallest = 0x0000_0000_0000_0001;
    assert_eq!(
        bits_flags(narrow(smallest, even)),
        (
            0x0000_0000,
            flags(&[IeeeFlag::Underflow, IeeeFlag::Inexact])
        )
    );
}
