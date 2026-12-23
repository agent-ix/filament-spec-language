// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-185 exact decimal semantics over the real `value` boundary.
//!
//! Vectors D01–D23 are transcribed from the TC-185 procedure pinned by
//! `tests/complete_value_lock.rs`. The generated oracle uses independent `i128`
//! rational arithmetic; no floating-point value appears in either side.

use filament_exact::{
    evaluate_decimal, order_numbers, Decimal, DecimalOperation, DecimalResult, DecimalType,
    IllTyped, IllTypedCause, OrderedOperands, OrderingOperator, RoundingMode,
};
use fsl_replay_base::test_support::prelude::*;
use filament_exact::{
    Bounds, Cancel, Integer, LimitKind, Needed, Outcome, Refusal, SemanticStop, Stop,
    StorageBudget, StorageClass, Undefined, ValueLimits,
};
use ix_trace_rs::trace;
use num_bigint::BigInt;
use num_traits::Pow;

fn fixture_bounds() -> &'static Bounds {
    fsl_replay_base::test_support::fixture_bounds()
}

fn fixture_storage() -> &'static StorageBudget {
    fsl_replay_base::test_support::fixture_storage()
}

fn dec(coefficient: i64, scale: u32) -> Decimal {
    Decimal::from_coefficient(
        fixture_integer_value(i128::from(coefficient)),
        scale,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded decimal fixture")
}

fn int(value: &Integer) -> i128 {
    value.fixture_to_string().parse().unwrap()
}

fn pair(decimal: &Decimal) -> ((i128, u32), (i128, u32)) {
    let (repr, norm) = (decimal.representation(), decimal.normalized());
    (
        (int(repr.coefficient()), repr.scale()),
        (int(norm.coefficient()), norm.scale()),
    )
}

fn run(operation: DecimalOperation<'_>, target: &DecimalType) -> Outcome<DecimalResult> {
    evaluate_with(run_limits(), operation, target)
}

fn run_limits() -> ValueLimits {
    ValueLimits {
        integer_bits: 1 << 16,
        decimal_digits: 1 << 16,
        scale_expansion: 1 << 16,
        text_input_bytes: 1 << 16,
        text_scalars: 1 << 16,
        normalized_scalars: 1 << 16,
        unit_edges: 1 << 16,
        value_occurrences: 1 << 16,
    }
}

fn evaluate_with(
    limits: ValueLimits,
    operation: DecimalOperation<'_>,
    target: &DecimalType,
) -> Outcome<DecimalResult> {
    let bounds = Bounds::new(limits, Cancel::new());
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 28);
    evaluate_decimal(operation, target, &bounds, &storage)
}

fn completed(outcome: Outcome<DecimalResult>) -> DecimalResult {
    match outcome {
        Outcome::Completed(result) => result,
        other => panic!("expected a completed decimal, got {other:?}"),
    }
}

/// `Decimal[lower,upper;0,scale;mode]`.
fn target(lower: i64, upper: i64, scale: u64, mode: RoundingMode) -> DecimalType {
    DecimalType::from_bounds(
        fixture_integer_value(i128::from(lower)),
        fixture_integer_value(i128::from(upper)),
        0,
        scale,
        mode,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded type fixture")
    .unwrap()
}

/// Ordering aligns the two retained scales, which `scale_expansion` bounds by
/// the shift; the fixture raises it to the largest scale a decimal carries.
fn ordering_bounds() -> Bounds {
    Bounds::new(
        ValueLimits {
            scale_expansion: u64::from(u32::MAX),
            ..fixture_limits()
        },
        Cancel::new(),
    )
}

fn ordered(left: &Decimal, right: &Decimal, operator: OrderingOperator) -> bool {
    match order_numbers(
        operator,
        OrderedOperands::Decimals(left, right),
        &ordering_bounds(),
        fixture_storage(),
    ) {
        Outcome::Completed(result) => result,
        other => panic!("bounded decimal ordering fixture: {other:?}"),
    }
}

fn ordering(left: &Decimal, right: &Decimal) -> std::cmp::Ordering {
    if ordered(left, right, OrderingOperator::Less) {
        std::cmp::Ordering::Less
    } else if ordered(left, right, OrderingOperator::Greater) {
        std::cmp::Ordering::Greater
    } else {
        std::cmp::Ordering::Equal
    }
}

fn numerically_equal(left: &Decimal, right: &Decimal) -> bool {
    ordered(left, right, OrderingOperator::LessOrEqual)
        && ordered(right, left, OrderingOperator::LessOrEqual)
}

fn in_domain(decimal_type: &DecimalType, value: &Decimal) -> bool {
    in_domain_with(fixture_limits(), decimal_type, value)
}

fn in_domain_with(
    limits: ValueLimits,
    decimal_type: &DecimalType,
    value: &Decimal,
) -> bool {
    matches!(
        evaluate_with(limits, DecimalOperation::Round(value), decimal_type),
        Outcome::Completed(_)
    )
}

fn fixture_limits() -> ValueLimits {
    ValueLimits {
        integer_bits: 1 << 20,
        decimal_digits: 1 << 20,
        scale_expansion: 1 << 20,
        text_input_bytes: 1 << 20,
        text_scalars: 1 << 20,
        normalized_scalars: 1 << 20,
        unit_edges: 1 << 20,
        value_occurrences: 1 << 20,
    }
}

/// `Decimal[-1000,1000;0,scale;mode]`.
fn wide(scale: u64, mode: RoundingMode) -> DecimalType {
    target(-1000, 1000, scale, mode)
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-1")]
#[test]
fn d01_equal_values_retain_distinct_representations() {
    let (a, b) = (dec(10, 1), dec(100, 2));
    assert!(numerically_equal(&a, &b));
    assert!(ordered(&a, &b, OrderingOperator::LessOrEqual));
    assert!(ordered(&a, &b, OrderingOperator::GreaterOrEqual));
    assert_eq!(pair(&a), ((10, 1), (1, 0)));
    assert_eq!(pair(&b), ((100, 2), (1, 0)));
    assert!(!numerically_equal(&a, &dec(11, 1)));
    for source in [&a, &b] {
        let result = completed(run(
            DecimalOperation::Round(source),
            &wide(2, RoundingMode::Exact),
        ));
        assert_eq!(pair(result.value()), ((100, 2), (1, 0)));
        assert!(result.loss().is_none());
    }
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-2")]
#[test]
fn d02_d04_exact_arithmetic_has_no_loss_in_every_mode() {
    for mode in RoundingMode::ALL {
        let sum = completed(run(
            DecimalOperation::Add(&dec(125, 2), &dec(75, 2)),
            &wide(2, mode),
        ));
        assert_eq!(pair(sum.value()), ((200, 2), (2, 0)));
        assert!(sum.loss().is_none());

        let quotient = completed(run(
            DecimalOperation::Divide(&dec(1, 0), &dec(8, 0)),
            &wide(3, mode),
        ));
        assert_eq!(pair(quotient.value()), ((125, 3), (125, 3)));
        assert!(quotient.loss().is_none());
    }
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-3", "FSpec-FR-140-AC-4")]
#[test]
fn d03_every_mode_rounds_both_signed_halves_with_a_typed_loss() {
    let table = [
        (RoundingMode::TowardZero, 2, -2),
        (RoundingMode::TowardPositive, 3, -2),
        (RoundingMode::TowardNegative, 2, -3),
        (RoundingMode::NearestEven, 2, -2),
        (RoundingMode::NearestAway, 3, -3),
    ];
    let target = |mode| wide(0, mode);
    for coefficient in [25, -25] {
        assert!(matches!(
            run(
                DecimalOperation::Round(&dec(coefficient, 1)),
                &target(RoundingMode::Exact)
            ),
            Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                Refusal::InexactDecimal { .. }
            )))
        ));
    }
    for (mode, positive, negative) in table {
        for (coefficient, expected, exact_numerator) in [(25, positive, 5), (-25, negative, -5)] {
            let result = completed(run(
                DecimalOperation::Round(&dec(coefficient, 1)),
                &target(mode),
            ));
            assert_eq!(
                pair(result.value()).0,
                (expected, 0),
                "{mode:?} {coefficient}"
            );
            let loss = result.loss().expect("rounded result carries loss");
            assert_eq!(int(loss.exact_numerator()), exact_numerator);
            assert_eq!(
                int(&loss.exact_denominator(fixture_bounds(), fixture_storage()).unwrap()),
                2
            );
            assert_eq!(int(loss.rounded_coefficient()), expected);
            assert_eq!(loss.rounded_scale(), 0);
            assert_eq!(loss.mode(), mode);
        }
    }
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-3")]
#[test]
fn d05_recurring_quotient_refuses_exact_and_records_nearest_even_loss() {
    let (one, three) = (dec(1, 0), dec(3, 0));
    assert!(matches!(
        run(
            DecimalOperation::Divide(&one, &three),
            &wide(2, RoundingMode::Exact)
        ),
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::InexactDecimal { .. }
        )))
    ));
    let result = completed(run(
        DecimalOperation::Divide(&one, &three),
        &wide(2, RoundingMode::NearestEven),
    ));
    assert_eq!(pair(result.value()).0, (33, 2));
    let loss = result.loss().unwrap();
    assert_eq!(
        (
            int(loss.exact_numerator()),
            int(&loss.exact_denominator(fixture_bounds(), fixture_storage()).unwrap()),
            int(loss.rounded_coefficient()),
            loss.rounded_scale(),
            loss.mode()
        ),
        (1, 3, 33, 2, RoundingMode::NearestEven)
    );
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-5")]
#[test]
fn d06_d08_zero_divisors_are_undefined_and_domains_refuse() {
    for zero in [dec(0, 0), dec(0, 3)] {
        for mode in RoundingMode::ALL {
            assert_eq!(
                run(DecimalOperation::Divide(&dec(1, 0), &zero), &wide(2, mode)),
                Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                    Undefined::DivisionByZero
                )))
            );
        }
    }
    assert!(matches!(
        run(
            DecimalOperation::Round(&dec(25, 1)),
            &target(-2, 2, 0, RoundingMode::NearestAway)
        ),
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::DecimalOutOfDomain { .. }
        )))
    ));
    let admit = |coefficient| {
        run(
            DecimalOperation::Round(&dec(coefficient, 0)),
            &target(-2, 2, 0, RoundingMode::Exact),
        )
    };
    for endpoint in [-2, 2] {
        assert_eq!(
            pair(completed(admit(endpoint)).value()).1,
            (i128::from(endpoint), 0)
        );
    }
    for outside in [-3, 3] {
        assert!(matches!(
            admit(outside),
            Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                Refusal::DecimalOutOfDomain { .. }
            )))
        ));
    }
}

const D09: ValueLimits = ValueLimits {
    integer_bits: 6,
    decimal_digits: 2,
    scale_expansion: 2,
    text_input_bytes: 0,
    text_scalars: 0,
    normalized_scalars: 0,
    unit_edges: 0,
    value_occurrences: 2,
};

fn d05(bounds: &Bounds, storage: &StorageBudget) -> Outcome<DecimalResult> {
    evaluate_decimal(
        DecimalOperation::Divide(&dec(1, 0), &dec(3, 0)),
        &wide(2, RoundingMode::NearestEven),
        bounds,
        storage,
    )
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-6", "NFR-009-M-1")]
#[test]
fn d09_exact_bound_succeeds_and_each_named_denial_is_incomplete() {
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 28);
    let bounds = Bounds::new(D09, Cancel::new());
    let result = completed(d05(&bounds, &storage));
    assert_eq!(pair(result.value()).0, (33, 2));
    // The retained result `(33, 2)` needs `bits(33) = 6` bits and two
    // digits; the expanded dividend `100` is workspace, not a measured value.
    // The result has lift 0, so its size is exactly 6 bits and the intended
    // stop is `Exact(6)`; filament-exact `admit_retention` reports
    // `bits + 3 * lift` as `AtLeast` even at lift 0 (tracked in IR-1765), and
    // this assertion keeps what the product does.
    let narrow_bits = ValueLimits {
        integer_bits: 5,
        ..D09
    };
    let narrow_bits_bounds = Bounds::new(narrow_bits, Cancel::new());
    assert_eq!(
        d05(&narrow_bits_bounds, &storage),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: 5,
            needed: Needed::AtLeast(6),
        })
    );
    let narrow_digits = ValueLimits {
        decimal_digits: 1,
        ..D09
    };
    let narrow_digits_bounds = Bounds::new(narrow_digits, Cancel::new());
    assert_eq!(
        d05(&narrow_digits_bounds, &storage),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::DecimalDigits,
            bound: 1,
            needed: Needed::Exact(2),
        })
    );
    let narrow_shift = ValueLimits {
        scale_expansion: 1,
        ..D09
    };
    let narrow_shift_bounds = Bounds::new(narrow_shift, Cancel::new());
    assert_eq!(
        d05(&narrow_shift_bounds, &storage),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::ScaleExpansion,
            bound: 1,
            needed: Needed::Exact(2),
        })
    );

    let no_workspace = StorageBudget::new(StorageClass::Workspace, 0);
    assert!(matches!(
        d05(&bounds, &no_workspace),
        Outcome::Stopped(Stop::Physical(_))
    ));
}

/// Trace: FSpec-TC-185
fn declared(lower: i64, upper: i64, min: u64, max: u64) -> Result<DecimalType, IllTyped> {
    DecimalType::from_bounds(
        fixture_integer_value(i128::from(lower)),
        fixture_integer_value(i128::from(upper)),
        min,
        max,
        RoundingMode::Exact,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded decimal type fixture")
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-5")]
#[test]
fn d10_malformed_decimal_types_are_ill_typed() {
    let malformed = Err(IllTyped {
        cause: IllTypedCause::MalformedDecimalType,
    });
    assert_eq!(declared(3, 2, 0, 0), malformed);
    assert_eq!(declared(0, 9, 2, 1), malformed);
    assert_eq!(declared(0, 9, 0, 4_294_967_296), malformed);
    assert!(declared(2, 2, 1, 1).is_ok());
    assert!(declared(0, 9, 0, 4_294_967_295).is_ok());
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-5")]
#[test]
fn d11_membership_lifts_to_the_minimum_scale() {
    let wide_type = declared(0, 10_000, 2, 2).unwrap();
    for member in [dec(1, 0), dec(11, 1), dec(1000, 3), dec(9999, 2)] {
        assert!(in_domain(&wide_type, &member), "{member:?}");
    }
    let narrow = declared(0, 9999, 2, 2).unwrap();
    assert!(!in_domain(&narrow, &dec(100, 0)));
    assert!(in_domain(&narrow, &dec(9999, 2)));
    assert!(!in_domain(&declared(-9, 9, 0, 2).unwrap(), &dec(1, 3)));
    // Equal values always have equal membership.
    for (a, b) in [
        (dec(1, 0), dec(1000, 3)),
        (dec(100, 0), dec(10_000, 2)),
        (dec(1, 3), dec(10, 4)),
    ] {
        for decimal_type in [&wide_type, &narrow] {
            assert_eq!(in_domain(decimal_type, &a), in_domain(decimal_type, &b));
        }
    }
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-3", "FSpec-FR-140-AC-5")]
#[test]
fn d12_a_rounded_coefficient_outside_the_domain_is_never_re_rounded() {
    let (one, three) = (dec(1, 0), dec(3, 0));
    let result = completed(run(
        DecimalOperation::Divide(&one, &three),
        &wide(2, RoundingMode::NearestEven),
    ));
    assert_eq!(pair(result.value()).0, (33, 2));
    let loss = result.loss().unwrap();
    assert_eq!(
        (
            int(loss.exact_numerator()),
            int(&loss.exact_denominator(fixture_bounds(), fixture_storage()).unwrap()),
        ),
        (1, 3)
    );
    assert!(matches!(
        run(
            DecimalOperation::Divide(&one, &three),
            &target(-10, 10, 2, RoundingMode::NearestEven)
        ),
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::DecimalOutOfDomain { .. }
        )))
    ));
}

const D13: ValueLimits = ValueLimits {
    integer_bits: 8,
    decimal_digits: 3,
    scale_expansion: 2,
    text_input_bytes: 0,
    text_scalars: 0,
    normalized_scalars: 0,
    unit_edges: 0,
    value_occurrences: 2,
};

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-2", "FSpec-FR-140-AC-6")]
#[test]
fn d13_discarded_zero_digits_are_not_a_rounding_step() {
    // TC-185 D13 (filament-specification) still states the earlier bound 9
    // needing 10; value-accounting V1 measures the retained operand
    // `bits(150) = 8` and V2 leaves the product workspace. The TC-185
    // correction is a separate spec PR.
    let (a, b) = (dec(150, 2), dec(2, 0));
    for mode in [RoundingMode::TowardZero, RoundingMode::Exact] {
        let decimal_type = target(-9, 9, 0, mode);
        let run = |limits| {
            let bounds = Bounds::new(limits, Cancel::new());
            let storage = StorageBudget::new(StorageClass::Workspace, 1 << 28);
            evaluate_decimal(
                DecimalOperation::Multiply(&a, &b),
                &decimal_type,
                &bounds,
                &storage,
            )
        };
        let result = completed(run(D13));
        assert_eq!(pair(result.value()).0, (3, 0), "{mode:?}");
        assert!(result.loss().is_none());
        assert_eq!(
            // `bits(150) = 8` on the retained `(150,2)`; the product `300` is workspace.
            run(ValueLimits {
                integer_bits: 7,
                ..D13
            }),
            Outcome::Stopped(Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound: 7,
                needed: Needed::Exact(8),
            })
        );
    }
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-3", "FSpec-FR-140-AC-6")]
#[test]
fn d14_strict_exact_refuses_before_rounding() {
    let bounds = Bounds::new(D09, Cancel::new());
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 28);
    let outcome = evaluate_decimal(
        DecimalOperation::Divide(&dec(1, 0), &dec(3, 0)),
        &wide(2, RoundingMode::Exact),
        &bounds,
        &storage,
    );
    assert!(matches!(
        outcome,
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::InexactDecimal { .. }
        )))
    ));
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-5", "FSpec-FR-140-AC-6")]
#[test]
fn d15_zero_divisor_is_undefined_after_the_operands_are_checked() {
    let bounds = Bounds::new(D09, Cancel::new());
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 28);
    let outcome = evaluate_decimal(
        DecimalOperation::Divide(&dec(1, 0), &dec(0, 3)),
        &wide(2, RoundingMode::NearestEven),
        &bounds,
        &storage,
    );
    assert_eq!(
        outcome,
        Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            Undefined::DivisionByZero
        )))
    );
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-5", "FSpec-FR-140-AC-6")]
#[test]
fn d16_membership_refusal_follows_rounding_and_precedes_retention() {
    let limits = ValueLimits {
        integer_bits: 5,
        decimal_digits: 2,
        scale_expansion: 1,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        value_occurrences: 1,
    };
    let outcome = evaluate_with(
        limits,
        DecimalOperation::Round(&dec(25, 1)),
        &target(-2, 2, 0, RoundingMode::NearestAway),
    );
    assert!(matches!(
        outcome,
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::DecimalOutOfDomain { .. }
        )))
    ));
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-2", "FSpec-FR-140-AC-6")]
#[test]
fn d17_scale_expansion_uses_the_retained_representation() {
    let limits = ValueLimits {
        integer_bits: 7,
        decimal_digits: 3,
        scale_expansion: 1,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        value_occurrences: 2,
    };
    let result = completed(evaluate_with(
        limits,
        DecimalOperation::Divide(&dec(100, 2), &dec(1, 0)),
        &wide(2, RoundingMode::Exact),
    ));
    assert_eq!(pair(result.value()), ((100, 2), (1, 0)));
    assert!(result.loss().is_none());
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-3", "FSpec-FR-140-AC-6")]
#[test]
fn d18_division_expands_the_divisor_side() {
    let limits = ValueLimits {
        integer_bits: 11,
        decimal_digits: 4,
        scale_expansion: 2,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        value_occurrences: 2,
    };
    let run = |limits| {
        evaluate_with(
            limits,
            DecimalOperation::Divide(&dec(1234, 3), &dec(2, 0)),
            &wide(1, RoundingMode::NearestEven),
        )
    };
    let result = completed(run(limits));
    assert_eq!(pair(result.value()).0, (6, 1));
    let loss = result.loss().unwrap();
    assert_eq!(
        (
            int(loss.exact_numerator()),
            int(&loss.exact_denominator(fixture_bounds(), fixture_storage()).unwrap()),
            int(loss.rounded_coefficient()),
            loss.rounded_scale(),
            loss.mode()
        ),
        (617, 1000, 6, 1, RoundingMode::NearestEven)
    );
    assert_eq!(
        run(ValueLimits {
            scale_expansion: 1,
            ..limits
        }),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::ScaleExpansion,
            bound: 1,
            needed: Needed::Exact(2),
        })
    );
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-5")]
#[test]
fn d19_membership_at_the_largest_scale_never_materializes_the_lift() {
    let decimal_type = declared(0, 10, 4_294_967_295, 4_294_967_295).unwrap();
    // The zero coefficient is admitted without materializing a 2^32-sized
    // lift, while a nonzero coefficient exceeds the bounded integer width.
    let bounded = ValueLimits {
        integer_bits: u64::from(u32::MAX),
        decimal_digits: u64::from(u32::MAX),
        scale_expansion: u64::from(u32::MAX),
        ..fixture_limits()
    };
    // Known product defect, tracked in IR-1765: filament-exact
    // `retain_funded` builds `10^(2^32 - 1)` for the zero coefficient, so
    // this stays red. A small workspace makes it fail in milliseconds
    // instead of after the 256 MiB workspace is exhausted.
    let small = |decimal: &Decimal| {
        let bounds = Bounds::new(bounded, Cancel::new());
        let storage = StorageBudget::new(StorageClass::Workspace, 1 << 16);
        matches!(
            evaluate_decimal(
                DecimalOperation::Round(decimal),
                &decimal_type,
                &bounds,
                &storage
            ),
            Outcome::Completed(_)
        )
    };
    assert!(small(&dec(0, 0)));
    assert!(!small(&dec(1, 0)));
}

/// Value limits of D20/D21 with the text and unit counters at zero.
fn ordering_limits(integer_bits: u64, decimal_digits: u64, scale_expansion: u64) -> ValueLimits {
    ValueLimits {
        integer_bits,
        decimal_digits,
        scale_expansion,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        value_occurrences: 2,
    }
}

/// Order `left < right` under the supplied value limits.
fn order_less(left: &Decimal, right: &Decimal, limits: ValueLimits) -> Outcome<bool> {
    let bounds = Bounds::new(limits, Cancel::new());
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 28);
    order_numbers(
        OrderingOperator::Less,
        OrderedOperands::Decimals(left, right),
        &bounds,
        &storage,
    )
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-1", "FSpec-FR-140-AC-6")]
#[test]
fn d20_decimal_ordering_measures_the_retained_representation_and_the_scale_shift() {
    // The retained coefficients are measured as spelled (`bits(15) = 4`), and
    // the alignment itself is bounded by the scale shift (one here), so the
    // aligned `20` is never measured against `integer_bits`.
    let (left, right) = (dec(15, 1), dec(2, 0));
    // TC-185 D20 (filament-specification) still states the earlier measure,
    // where the aligned right coefficient is charged; value-accounting V1/V2
    // make it workspace. The TC-185 correction is a separate spec PR.
    assert_eq!(
        order_less(&left, &right, ordering_limits(4, 2, 1)),
        Outcome::Completed(true)
    );
    assert_eq!(
        order_less(&left, &right, ordering_limits(3, 2, 1)),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: 3,
            needed: Needed::Exact(4),
        })
    );
    assert_eq!(
        order_less(&left, &right, ordering_limits(4, 2, 0)),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::ScaleExpansion,
            bound: 0,
            needed: Needed::Exact(1),
        })
    );
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-1", "FSpec-FR-140-AC-6")]
#[test]
fn d21_decimal_ordering_measures_the_retained_representation() {
    let (left, right) = (dec(100, 2), dec(2, 0));
    // `(100, 2)` is measured as retained: `bits(100) = 7`, three digits and a
    // scale shift of two, not as its normalized `(1, 0)`. TC-185 D21
    // (filament-specification) still carries the earlier 9/8 numbers; its
    // correction is a separate spec PR.
    assert_eq!(
        order_less(&left, &right, ordering_limits(7, 3, 2)),
        Outcome::Completed(true)
    );
    assert_eq!(
        order_less(&left, &right, ordering_limits(6, 3, 2)),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: 6,
            needed: Needed::Exact(7),
        })
    );
    assert_eq!(
        order_less(&left, &right, ordering_limits(7, 2, 2)),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::DecimalDigits,
            bound: 2,
            needed: Needed::Exact(3),
        })
    );
    assert_eq!(
        order_less(&left, &right, ordering_limits(7, 3, 1)),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::ScaleExpansion,
            bound: 1,
            needed: Needed::Exact(2),
        })
    );
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-1")]
#[test]
fn comparison_decides_extreme_scales_by_sign_and_aligned_magnitude() {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let cases = [
        (dec(1, u32::MAX), dec(0, 0), Greater),
        (dec(-1, u32::MAX), dec(0, 0), Less),
        (dec(0, u32::MAX), dec(0, 0), Equal),
        (dec(1, u32::MAX), dec(1, u32::MAX - 1), Less),
        (dec(10, u32::MAX), dec(1, u32::MAX - 1), Equal),
        (dec(11, u32::MAX), dec(1, u32::MAX - 1), Greater),
        (dec(-5, u32::MAX), dec(-1, u32::MAX - 1), Greater),
        (dec(1, u32::MAX), dec(-1, 0), Greater),
        (dec(999, 3), dec(1, 0), Less),
        (dec(1001, 3), dec(1, 0), Greater),
        (dec(-1001, 3), dec(-1, 0), Less),
        (dec(10, 1), dec(1, 0), Equal),
        (dec(12_345, 4), dec(12_346, 4), Less),
    ];
    for (left, right, expected) in cases {
        assert_eq!(ordering(&left, &right), expected, "{left:?} vs {right:?}");
        assert_eq!(
            ordering(&right, &left),
            expected.reverse(),
            "{right:?} vs {left:?}"
        );
    }
    // Alignment is bounded by its shift before any comparison: under a
    // `scale_expansion` of 16,777,216 (the fixture bound; the published
    // default is 4096) the extreme scale stops with the exact shift.
    assert_eq!(
        order_less(
            &dec(1, u32::MAX),
            &dec(0, 0),
            ordering_limits(1 << 20, 1 << 20, 16_777_216)
        ),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::ScaleExpansion,
            bound: 16_777_216,
            needed: Needed::Exact(4_294_967_295),
        })
    );
}

const TIGHT: ValueLimits = ValueLimits {
    integer_bits: 4,
    decimal_digits: 2,
    scale_expansion: u64::MAX,
    text_input_bytes: 0,
    text_scalars: 0,
    normalized_scalars: 0,
    unit_edges: 0,
    value_occurrences: 2,
};

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-6")]
#[test]
fn working_scales_above_the_target_never_materialize_the_excess_power() {
    // The shift to the target is bounded by `scale_expansion` first: a bound
    // of 1<<16 (this helper's bound; the published default is 4096) stops
    // with the exact shift before any power is formed.
    assert_eq!(
        run(
            DecimalOperation::Round(&dec(1, u32::MAX)),
            &target(0, 10, 0, RoundingMode::Exact)
        ),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::ScaleExpansion,
            bound: 1 << 16,
            needed: Needed::Exact(4_294_967_295),
        })
    );
    // With the shift admitted, the excess power is still never materialized.
    assert!(matches!(
        evaluate_with(
            TIGHT,
            DecimalOperation::Round(&dec(1, u32::MAX)),
            &target(0, 10, 0, RoundingMode::Exact)
        ),
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::InexactDecimal { .. }
        )))
    ));

    // Working scale 2 × u32::MAX: -6 × 10^-8589934590.
    let (left, right) = (dec(3, u32::MAX), dec(-2, u32::MAX));
    let product = DecimalOperation::Multiply(&left, &right);
    assert!(matches!(
        evaluate_with(TIGHT, product, &target(0, 10, 0, RoundingMode::Exact)),
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::InexactDecimal { .. }
        )))
    ));
    assert!(matches!(
        evaluate_with(
            TIGHT,
            product,
            &target(0, 10, 0, RoundingMode::TowardNegative),
        ),
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::DecimalOutOfDomain { .. }
        )))
    ));
    let tight_bounds = Bounds::new(TIGHT, Cancel::new());
    let no_workspace = StorageBudget::new(StorageClass::Workspace, 0);
    assert!(matches!(
        evaluate_decimal(
            product,
            &target(0, 10, 0, RoundingMode::NearestEven),
            &tight_bounds,
            &no_workspace,
        ),
        Outcome::Stopped(Stop::Physical(_))
    ));

    // The loss record keeps the working-scale power factored; only the
    // explicit denominator accessor would materialize it.
    let result = completed(evaluate_with(
        ValueLimits {
            integer_bits: 1 << 16,
            decimal_digits: 1 << 16,
            ..TIGHT
        },
        product,
        &target(0, 10, 0, RoundingMode::NearestEven),
    ));
    assert_eq!(pair(result.value()), ((0, 0), (0, 0)));
    let loss = result
        .loss()
        .expect("a nonzero discarded digit records a loss");
    assert_eq!(int(loss.exact_numerator()), -3);
    assert_eq!(int(loss.rounded_coefficient()), 0);
    assert_eq!(loss.mode(), RoundingMode::NearestEven);
}

/// Value limits of D22/D23 with the text and unit counters at zero.
fn retain_limits(integer_bits: u64, decimal_digits: u64, scale_expansion: u64) -> ValueLimits {
    ValueLimits {
        integer_bits,
        decimal_digits,
        scale_expansion,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        value_occurrences: 2,
    }
}

/// `(1,0) × (1,0)` into `Decimal[0,1;0,scale;exact]` under value limits.
fn unit_product(scale: u64, limits: ValueLimits) -> Outcome<DecimalResult> {
    let one = dec(1, 0);
    evaluate_with(
        limits,
        DecimalOperation::Multiply(&one, &one),
        &target(0, 1, scale, RoundingMode::Exact),
    )
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-6")]
#[test]
fn d22_result_retention_stops_at_the_target_scale_value_bound() {
    // TC-185 D22 (filament-specification) still states bound 3323 and that
    // neither stop materializes 10^1000; the result is measured at its own
    // 3322 bits (a separate spec PR corrects the row). Known product
    // deviation, tracked in IR-1765: the 3321 stop below is raised in
    // filament-exact `check_result` after `retain_funded` has already built
    // 10^1000, which TC-185 D22 forbids.
    let result = completed(unit_product(1000, retain_limits(3322, 1001, 1000)));
    let representation = result.value().representation();
    assert_eq!(representation.scale(), 1000);
    assert_eq!(
        big(&BigInt::from(10).pow(1000_u32)),
        *representation.coefficient()
    );
    assert!(result.loss().is_none());
    assert_eq!(
        unit_product(1000, retain_limits(3321, 1001, 1000)),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: 3321,
            needed: Needed::Exact(3322),
        })
    );
    assert_eq!(
        unit_product(1000, retain_limits(3322, 1001, 999)),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::ScaleExpansion,
            bound: 999,
            needed: Needed::Exact(1000),
        })
    );
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-6")]
#[test]
fn d23_the_largest_target_scale_is_sized_without_materializing_its_power() {
    let outcome = unit_product(
        4_294_967_295,
        ValueLimits {
            integer_bits: u64::MAX,
            ..retain_limits(u64::MAX, 64, 4_294_967_295)
        },
    );
    assert_eq!(
        outcome,
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::DecimalDigits,
            bound: 64,
            needed: Needed::Exact(4_294_967_296),
        })
    );
}

fn big(value: &BigInt) -> Integer {
    fixture_integer(&value.to_string())
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-3")]
#[test]
fn loss_records_strip_large_powers_of_five_exactly() {
    // `Round(v × 10^-s)` toward zero into `Decimal[-v,v;0,0]` records the
    // reduced `v / 10^s`.
    let loss_of = |coefficient: &BigInt, scale: u32| {
        let decimal_type = DecimalType::from_bounds(
            big(&-coefficient),
            big(coefficient),
            0,
            0,
            RoundingMode::TowardZero,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("bounded decimal type fixture")
        .unwrap();
        let source = Decimal::from_coefficient(
            big(coefficient),
            scale,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("bounded decimal fixture");
        let result = completed(run(DecimalOperation::Round(&source), &decimal_type));
        let loss = result
            .loss()
            .expect("a nonzero discarded digit records a loss");
        (
            loss.exact_numerator().fixture_copy(),
            loss.exact_denominator(fixture_bounds(), fixture_storage())
                .expect("bounded exact denominator"),
        )
    };
    let pow = |base: u32, exponent: u32| BigInt::from(base).pow(exponent);
    let large = pow(5, 4096) * 7;
    // 5^4096 × 7 / 10^5000 = 7 / (2^5000 × 5^904).
    assert_eq!(
        loss_of(&large, 5000),
        (fixture_integer_value(7), big(&(pow(2, 5000) * pow(5, 904))))
    );
    // The scale caps stripping: 5^4096 × 7 / 10^100 = 5^3996 × 7 / 2^100.
    assert_eq!(
        loss_of(&large, 100),
        (big(&(pow(5, 3996) * 7)), big(&pow(2, 100)))
    );
    for (coefficient, numerator, denominator) in [(1, 1_i64, 1000_i64), (5, 1, 200), (75, 3, 40)] {
        assert_eq!(
            loss_of(&BigInt::from(coefficient), 3),
            (
                fixture_integer_value(i128::from(numerator)),
                fixture_integer_value(i128::from(denominator)),
            )
        );
    }
}

// ---- generated vectors -----------------------------------------------------

fn gcd(a: i128, b: i128) -> i128 {
    if b == 0 {
        a.abs()
    } else {
        gcd(b, a % b)
    }
}

fn reduce(numerator: i128, denominator: i128) -> (i128, i128) {
    let sign = if denominator < 0 { -1 } else { 1 };
    let divisor = gcd(numerator, denominator).max(1);
    (sign * numerator / divisor, sign * denominator / divisor)
}

fn floor_div(a: i128, b: i128) -> i128 {
    let quotient = a / b;
    if (a % b != 0) && ((a < 0) != (b < 0)) {
        quotient - 1
    } else {
        quotient
    }
}

/// Independent FR-140 oracle: exact rational, one rounding, domain admission.
enum Expected {
    Undefined,
    Inexact,
    OutOfDomain,
    Value {
        value: (i128, i128),
        loss: Option<(i128, i128, i128)>,
    },
}

fn oracle(value: Option<(i128, i128)>, scale: u32, mode: RoundingMode, bound: i128) -> Expected {
    let Some((numerator, denominator)) = value else {
        return Expected::Undefined;
    };
    let unit = 10_i128.pow(scale);
    let (n, d) = reduce(numerator * unit, denominator);
    let rounded = if d == 1 {
        n
    } else {
        let floor = floor_div(n, d);
        let twice = 2 * (n - floor * d);
        match mode {
            RoundingMode::Exact => return Expected::Inexact,
            RoundingMode::TowardNegative => floor,
            RoundingMode::TowardPositive => floor + 1,
            RoundingMode::TowardZero => {
                if n < 0 {
                    floor + 1
                } else {
                    floor
                }
            }
            RoundingMode::NearestEven | RoundingMode::NearestAway => match twice.cmp(&d) {
                std::cmp::Ordering::Less => floor,
                std::cmp::Ordering::Greater => floor + 1,
                std::cmp::Ordering::Equal if mode == RoundingMode::NearestEven => {
                    if floor % 2 == 0 {
                        floor
                    } else {
                        floor + 1
                    }
                }
                std::cmp::Ordering::Equal => {
                    if n < 0 {
                        floor
                    } else {
                        floor + 1
                    }
                }
            },
        }
    };
    let (mut coefficient, mut normalized_scale) = (rounded, scale);
    while normalized_scale > 0 && coefficient % 10 == 0 {
        coefficient /= 10;
        normalized_scale -= 1;
    }
    if coefficient.abs() > bound {
        return Expected::OutOfDomain;
    }
    Expected::Value {
        value: reduce(rounded, unit),
        loss: (d != 1).then(|| {
            let exact = reduce(numerator, denominator);
            (exact.0, exact.1, rounded)
        }),
    }
}

fn rational(decimal: &Decimal) -> (i128, i128) {
    let repr = decimal.representation();
    reduce(int(repr.coefficient()), 10_i128.pow(repr.scale()))
}

#[trace(
    "FSpec-TC-185",
    "FSpec-FR-140-AC-2",
    "FSpec-FR-140-AC-3",
    "FSpec-FR-140-AC-4",
    "FSpec-FR-140-AC-5",
    "FSpec-FR-140-AC-6"
)]
#[test]
fn generated_operations_match_the_exact_rational_oracle_and_every_denial() {
    const COEFFICIENTS: [i64; 10] = [-25, -10, -7, -5, -1, 0, 1, 3, 8, 10];
    const BOUND: i64 = 40;
    let mut checked = [0_usize; 4];
    for (ca, sa) in COEFFICIENTS
        .iter()
        .flat_map(|c| (0..3).map(move |s| (*c, s)))
    {
        for (cb, sb) in COEFFICIENTS
            .iter()
            .flat_map(|c| (0..3).map(move |s| (*c, s)))
        {
            let (a, b) = (dec(ca, sa), dec(cb, sb));
            let (ra, rb) = (rational(&a), rational(&b));
            let operations = [
                (
                    DecimalOperation::Add(&a, &b),
                    Some(reduce(ra.0 * rb.1 + rb.0 * ra.1, ra.1 * rb.1)),
                ),
                (
                    DecimalOperation::Subtract(&a, &b),
                    Some(reduce(ra.0 * rb.1 - rb.0 * ra.1, ra.1 * rb.1)),
                ),
                (
                    DecimalOperation::Multiply(&a, &b),
                    Some(reduce(ra.0 * rb.0, ra.1 * rb.1)),
                ),
                (
                    DecimalOperation::Divide(&a, &b),
                    (rb.0 != 0).then(|| reduce(ra.0 * rb.1, ra.1 * rb.0)),
                ),
                (DecimalOperation::Negate(&a), Some((-ra.0, ra.1))),
                (DecimalOperation::Round(&a), Some(ra)),
            ];
            for (operation, exact) in operations {
                for scale in 0..3 {
                    for mode in RoundingMode::ALL {
                        let decimal_type = target(-BOUND, BOUND, u64::from(scale), mode);
                        let outcome = run(operation, &decimal_type);
                        let case = format!("{operation:?} scale {scale} {mode:?}");
                        match (oracle(exact, scale, mode, i128::from(BOUND)), &outcome) {
                            (
                                Expected::Undefined,
                                Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                                    Undefined::DivisionByZero,
                                ))),
                            ) => checked[0] += 1,
                            (
                                Expected::Inexact,
                                Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                                    Refusal::InexactDecimal { .. },
                                ))),
                            ) => checked[1] += 1,
                            (
                                Expected::OutOfDomain,
                                Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                                    Refusal::DecimalOutOfDomain { .. },
                                ))),
                            ) => checked[2] += 1,
                            (Expected::Value { value, loss }, Outcome::Completed(result)) => {
                                checked[3] += 1;
                                assert_eq!(rational(result.value()), value, "{case}");
                                assert_eq!(
                                    result.value().representation().scale(),
                                    scale,
                                    "{case}"
                                );
                                let actual = result.loss().map(|loss| {
                                    assert_eq!(loss.mode(), mode, "{case}");
                                    assert_eq!(loss.rounded_scale(), scale, "{case}");
                                    (
                                        int(loss.exact_numerator()),
                                        int(&loss.exact_denominator(
                                            fixture_bounds(),
                                            fixture_storage(),
                                        ).unwrap()),
                                        int(loss.rounded_coefficient()),
                                    )
                                });
                                assert_eq!(actual, loss, "{case}");
                            }
                            (_, other) => panic!("{case}: oracle disagrees with {other:?}"),
                        }
                    }
                }
            }
        }
    }
    // Every oracle class, including ties and recurring quotients, was exercised.
    assert!(checked.iter().all(|count| *count > 100), "{checked:?}");
}
