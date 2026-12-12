// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned text numeric grammar and target conversion (FSpec FR-478).

use std::cmp::Ordering;
use std::str::FromStr;

use filament_exact::{
    Charge, ChargePoint, Decimal, DecimalType, FloatType, IeeeFlag, IeeeFlags, IeeeValue,
    IeeeWidth, Integer, LimitKind, Meter, Quantity, Rational, Refusal, RoundingMode, TextProfile,
    Undefined, Value, ValueType,
};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::loss::ValueLoss;
use filament_semantic_value::quantity::UnitScope;
use filament_semantic_value::stop::Stop;
use ix_trace_rs::implements;
use num_bigint::BigUint;
use num_integer::Integer as _;
use num_traits::{ToPrimitive, Zero};

/// Convert the retained text, charging only FR-478's declared boundaries.
#[implements("FSpec-FR-478-AC-1", "FSpec-FR-478-AC-5", "FSpec-FR-478-AC-11")]
pub(super) fn convert(
    types: &TypeEnvironment,
    units: &UnitScope<'_>,
    target: &ValueType,
    source: &Value,
    meter: &mut Meter,
) -> Result<(Value, Option<ValueLoss>), Stop> {
    let (input, retained, profile) = match source {
        Value::String(value) => (value.as_str(), value.as_str(), None),
        Value::Text(value) => (
            value.payload().as_str(),
            value.retained(),
            Some(value.text_type().profile()),
        ),
        _ => return Err(malformed()),
    };
    charge_text(input, retained, profile, meter)?;
    let value = match target {
        ValueType::Integer => Value::Integer(integer(retained).ok_or_else(malformed)?),
        ValueType::Int(domain) => {
            let value = integer(retained).ok_or_else(malformed)?;
            if !domain.contains(&value) {
                return Err(Stop::Refused(Refusal::IntegerOutOfDomain {
                    target: Box::new(domain.clone()),
                }));
            }
            Value::Integer(value)
        }
        ValueType::Rational(domain) => {
            let value = rational(retained).ok_or_else(malformed)?;
            if !domain.contains(&value) {
                return Err(Stop::Refused(Refusal::RationalOutOfDomain {
                    target: Box::new(domain.clone()),
                }));
            }
            Value::Rational(value)
        }
        ValueType::Decimal(domain) => return decimal(retained, domain, meter),
        ValueType::Float(domain) => return float(retained, domain, meter),
        ValueType::Quantity(unit) => {
            let name = unit
                .declared_key()
                .and_then(|key| types.units().nominal_node(key))
                .and_then(|node| node.declaration.qualified_declaration.last())
                .map(String::as_str)
                .ok_or_else(malformed)?;
            let (magnitude, suffix) = match retained.split_once(' ') {
                Some((magnitude, suffix)) if !suffix.is_empty() && !suffix.contains(' ') => {
                    (magnitude, Some(suffix))
                }
                Some(_) => return Err(malformed()),
                None => (retained, None),
            };
            if suffix.is_some_and(|suffix| suffix != name) || units.get(unit.clone()).is_none() {
                return Err(malformed());
            }
            Value::Quantity(Quantity::new(
                rational(magnitude).ok_or_else(malformed)?,
                unit.clone(),
            ))
        }
        _ => return Err(malformed()),
    };
    Ok((value, None))
}

#[implements("FSpec-FR-478-AC-5", "FSpec-FR-478-AC-11")]
fn charge_text(
    input: &str,
    retained: &str,
    profile: Option<TextProfile>,
    meter: &mut Meter,
) -> Result<(), Stop> {
    let count = |length| u64::try_from(length).unwrap_or(u64::MAX);
    meter.charge(
        Charge::new(ChargePoint::TextInputBytes)
            .size(LimitKind::TextInputBytes, count(input.len())),
    )?;
    meter.charge(
        Charge::new(ChargePoint::TextDecodeScalars)
            .size(LimitKind::TextScalars, count(input.chars().count())),
    )?;
    if profile.is_some_and(|profile| profile.normalization().is_some()) {
        meter.charge(Charge::new(ChargePoint::TextNormalizeInput))?;
        for scalars in 1..=count(retained.chars().count()) {
            meter.charge(
                Charge::new(ChargePoint::TextNormalizeOutput)
                    .size(LimitKind::NormalizedScalars, scalars),
            )?;
        }
    }
    Ok(())
}

fn malformed() -> Stop {
    Stop::Undefined(Undefined::MalformedNumber)
}

fn natural(text: &str) -> bool {
    !text.is_empty()
        && text.bytes().all(|byte| byte.is_ascii_digit())
        && (text == "0" || !text.starts_with('0'))
}

fn signed(text: &str) -> Option<(bool, &str)> {
    let negative = text.starts_with('-');
    let magnitude = text.strip_prefix('-').unwrap_or(text);
    (!magnitude.is_empty()).then_some((negative, magnitude))
}

#[implements("FSpec-FR-478-AC-1", "FSpec-FR-478-AC-2")]
fn integer(text: &str) -> Option<Integer> {
    let (negative, digits) = signed(text)?;
    if !natural(digits) || (negative && digits == "0") {
        return None;
    }
    let value = Integer::from_str(digits).ok()?;
    Some(if negative { value.neg() } else { value })
}

#[implements("FSpec-FR-478-AC-2")]
fn decimal_parts(text: &str, signed_zero: bool) -> Option<(Integer, u32, bool)> {
    let (negative, magnitude) = signed(text)?;
    let (whole, fraction) = magnitude.split_once('.').unwrap_or((magnitude, ""));
    if !natural(whole)
        || (magnitude.contains('.') && fraction.is_empty())
        || !fraction.bytes().all(|byte| byte.is_ascii_digit())
    {
        return None;
    }
    let mut digits = String::with_capacity(whole.len().checked_add(fraction.len())?);
    digits.push_str(whole);
    digits.push_str(fraction);
    let canonical = digits.trim_start_matches('0');
    let mut coefficient =
        Integer::from_str(if canonical.is_empty() { "0" } else { canonical }).ok()?;
    if negative {
        if coefficient.is_zero() && !signed_zero {
            return None;
        }
        coefficient = coefficient.neg();
    }
    Some((coefficient, u32::try_from(fraction.len()).ok()?, negative))
}

#[implements("FSpec-FR-478-AC-7")]
fn rational(text: &str) -> Option<Rational> {
    if let Some((numerator, denominator)) = text.split_once('/') {
        if !natural(denominator) || denominator == "0" {
            return None;
        }
        return Rational::new(integer(numerator)?, Integer::from_str(denominator).ok()?).ok();
    }
    let (coefficient, scale, _) = decimal_parts(text, false)?;
    Rational::new(coefficient, Integer::power_of_ten(u64::from(scale))).ok()
}

#[implements("FSpec-FR-478-AC-6")]
fn decimal(
    text: &str,
    target: &DecimalType,
    meter: &mut Meter,
) -> Result<(Value, Option<ValueLoss>), Stop> {
    let (coefficient, scale, _) = decimal_parts(text, false).ok_or_else(malformed)?;
    let parsed = Decimal::new(coefficient, scale);
    if scale <= target.max_scale() {
        if !target.contains(&parsed) {
            return Err(Stop::Refused(Refusal::DecimalOutOfDomain {
                target: Box::new(target.clone()),
            }));
        }
        return Ok((Value::Decimal(parsed), None));
    }
    let coefficient = parsed.representation().coefficient();
    let discarded = coefficient
        .to_string()
        .bytes()
        .rev()
        .take(usize::try_from(scale - target.max_scale()).unwrap_or(usize::MAX))
        .any(|digit| digit != b'0');
    if discarded && target.rounding() != RoundingMode::Exact {
        meter.charge(
            Charge::new(ChargePoint::DecimalRounding)
                .size(LimitKind::IntegerBits, coefficient.magnitude_bits())
                .size(LimitKind::DecimalDigits, coefficient.decimal_digits()),
        )?;
    }
    let exact = parsed.representation().to_rational();
    let result = target
        .placement(&exact)
        .map_err(Stop::Refused)?
        .materialize()
        .map_err(Stop::Refused)?
        .admit()
        .map_err(Stop::Refused)?
        .retain();
    Ok((
        Value::Decimal(result.value().clone()),
        result.loss().cloned().map(ValueLoss::Decimal),
    ))
}

enum FloatInput {
    Infinity(bool),
    Nan,
    Finite(Rational, bool),
}

#[implements("FSpec-FR-478-AC-8", "FSpec-FR-478-AC-9")]
fn float_input(text: &str) -> Option<FloatInput> {
    match text {
        "inf" => return Some(FloatInput::Infinity(false)),
        "-inf" => return Some(FloatInput::Infinity(true)),
        "nan" => return Some(FloatInput::Nan),
        _ => {}
    }
    let (mantissa, exponent) = text
        .split_once('e')
        .map_or((text, None), |(a, b)| (a, Some(b)));
    let exponent = match exponent {
        Some(text) => {
            let (negative, digits) = signed(text)?;
            if !natural(digits) || (negative && digits == "0") {
                return None;
            }
            Some((negative, digits.parse::<u64>().ok()))
        }
        None => None,
    };
    let (coefficient, scale, negative) = decimal_parts(mantissa, true)?;
    if coefficient.is_zero() {
        return Some(FloatInput::Finite(
            Rational::from_integer(coefficient),
            negative,
        ));
    }
    let signed_exponent = match exponent {
        Some((true, Some(value))) => -i128::from(value),
        Some((false, Some(value))) => i128::from(value),
        Some((true, None)) => i128::MIN / 2,
        Some((false, None)) => i128::MAX / 2,
        None => 0,
    };
    let adjusted =
        i128::from(coefficient.decimal_digits()) - 1 - i128::from(scale) + signed_exponent;
    let value = if exponent.is_some() && adjusted > 400 {
        let value = Rational::from_integer(Integer::power_of_ten(400));
        if negative {
            value.neg()
        } else {
            value
        }
    } else if exponent.is_some() && adjusted < -500 {
        let value = Rational::new(Integer::one(), Integer::power_of_ten(500)).ok()?;
        if negative {
            value.neg()
        } else {
            value
        }
    } else {
        let shift = signed_exponent - i128::from(scale);
        if shift >= 0 {
            Rational::from_integer(
                coefficient.mul(&Integer::power_of_ten(u64::try_from(shift).ok()?)),
            )
        } else {
            Rational::new(
                coefficient,
                Integer::power_of_ten(u64::try_from(-shift).ok()?),
            )
            .ok()?
        }
    };
    Some(FloatInput::Finite(value, false))
}

#[implements("FSpec-FR-478-AC-8", "FSpec-FR-478-AC-9")]
fn float(
    text: &str,
    target: &FloatType,
    meter: &mut Meter,
) -> Result<(Value, Option<ValueLoss>), Stop> {
    let width = target.width();
    let (fraction, _, _, sign) = format(width);
    match float_input(text).ok_or_else(malformed)? {
        FloatInput::Infinity(negative) => Ok((
            Value::Float(bits(
                width,
                infinity_bits(width) | if negative { sign } else { 0 },
            )),
            None,
        )),
        FloatInput::Nan => Ok((
            Value::Float(bits(
                width,
                infinity_bits(width) | (1_u64 << (fraction - 1)),
            )),
            None,
        )),
        FloatInput::Finite(value, negative_zero) => {
            meter.charge(
                Charge::new(ChargePoint::IeeeRound)
                    .size(LimitKind::IntegerBits, u64::from(width.bits())),
            )?;
            let (encoded, flags) = if negative_zero {
                (bits(width, sign), IeeeFlags::EMPTY)
            } else {
                round_binary(&value, width, target.rounding())?
            };
            if target.rounding() == RoundingMode::Exact && !flags.is_empty() {
                return Err(Stop::Refused(Refusal::IeeeNotExact {
                    target: width,
                    would_be: flags,
                }));
            }
            Ok((
                Value::Float(encoded),
                (!flags.is_empty()).then_some(ValueLoss::IeeeFlags(flags)),
            ))
        }
    }
}

fn format(width: IeeeWidth) -> (u32, i32, i32, u64) {
    match width {
        IeeeWidth::Binary32 => (23, -126, 127, 1_u64 << 31),
        IeeeWidth::Binary64 => (52, -1022, 1023, 1_u64 << 63),
    }
}

fn infinity_bits(width: IeeeWidth) -> u64 {
    match width {
        IeeeWidth::Binary32 => 0x7f80_0000,
        IeeeWidth::Binary64 => 0x7ff0_0000_0000_0000,
    }
}

fn bits(width: IeeeWidth, value: u64) -> IeeeValue {
    match width {
        IeeeWidth::Binary32 => {
            IeeeValue::binary32(u32::try_from(value).expect("binary32 encoding"))
        }
        IeeeWidth::Binary64 => IeeeValue::binary64(value),
    }
}

/// Round positive `numerator/denominator` on the `2^quantum` grid.
fn binary_coefficient(
    numerator: &BigUint,
    denominator: &BigUint,
    quantum: i32,
    negative: bool,
    mode: RoundingMode,
) -> Result<(u64, bool), Stop> {
    let (scaled_numerator, scaled_denominator) = if quantum < 0 {
        (numerator << quantum.unsigned_abs(), denominator.clone())
    } else {
        (numerator.clone(), denominator << quantum.unsigned_abs())
    };
    let (whole, remainder) = scaled_numerator.div_rem(&scaled_denominator);
    let discarded = !remainder.is_zero();
    let half = (&remainder << 1_u32).cmp(&scaled_denominator);
    let increment = match mode {
        RoundingMode::Exact | RoundingMode::NearestEven => {
            half == Ordering::Greater || (half == Ordering::Equal && whole.is_odd())
        }
        RoundingMode::NearestAway => half != Ordering::Less,
        RoundingMode::TowardPositive => discarded && !negative,
        RoundingMode::TowardNegative => discarded && negative,
        RoundingMode::TowardZero => false,
    };
    let whole = whole.to_u64().ok_or_else(malformed)?;
    Ok((
        whole
            .checked_add(u64::from(increment))
            .ok_or_else(malformed)?,
        discarded,
    ))
}

#[implements("FSpec-FR-478-AC-8", "FSpec-FR-478-AC-9")]
fn round_binary(
    value: &Rational,
    width: IeeeWidth,
    mode: RoundingMode,
) -> Result<(IeeeValue, IeeeFlags), Stop> {
    let (fraction, minimum, maximum, sign_mask) = format(width);
    let negative = value.numerator().is_negative();
    let sign = if negative { sign_mask } else { 0 };
    let numerator = value.numerator().as_big().magnitude();
    let denominator = value.denominator().as_big().magnitude();
    if numerator.is_zero() {
        return Ok((bits(width, sign), IeeeFlags::EMPTY));
    }
    let estimated = i128::from(numerator.bits()) - i128::from(denominator.bits());
    let quantum_min = minimum - i32::try_from(fraction).expect("IEEE precision");
    let overflow = || {
        let infinity = match mode {
            RoundingMode::Exact | RoundingMode::NearestEven | RoundingMode::NearestAway => true,
            RoundingMode::TowardPositive => !negative,
            RoundingMode::TowardNegative => negative,
            RoundingMode::TowardZero => false,
        };
        (
            bits(width, sign | (infinity_bits(width) - u64::from(!infinity))),
            [IeeeFlag::Overflow, IeeeFlag::Inexact]
                .into_iter()
                .collect(),
        )
    };
    if estimated > i128::from(maximum + 2) {
        return Ok(overflow());
    }
    if estimated < i128::from(quantum_min - 2) {
        let upward = (mode == RoundingMode::TowardPositive && !negative)
            || (mode == RoundingMode::TowardNegative && negative);
        return Ok((
            bits(width, sign | u64::from(upward)),
            [IeeeFlag::Underflow, IeeeFlag::Inexact]
                .into_iter()
                .collect(),
        ));
    }
    let mut exponent = i32::try_from(estimated).map_err(|_| malformed())?;
    let below = if exponent >= 0 {
        numerator < &(denominator << exponent.unsigned_abs())
    } else {
        &(numerator << exponent.unsigned_abs()) < denominator
    };
    exponent -= i32::from(below);
    if exponent > maximum {
        return Ok(overflow());
    }
    let quantum = (exponent - i32::try_from(fraction).expect("IEEE precision")).max(quantum_min);
    let (mut coefficient, inexact) =
        binary_coefficient(numerator, denominator, quantum, negative, mode)?;
    let mut flags = Vec::new();
    if inexact {
        flags.push(IeeeFlag::Inexact);
        if exponent < minimum {
            let unbounded_quantum = exponent - i32::try_from(fraction).expect("IEEE precision");
            let (unbounded, _) =
                binary_coefficient(numerator, denominator, unbounded_quantum, negative, mode)?;
            if exponent < minimum - 1 || unbounded < (1_u64 << (fraction + 1)) {
                flags.push(IeeeFlag::Underflow);
            }
        }
    }
    let encoded = if coefficient < (1_u64 << fraction) {
        coefficient
    } else {
        exponent = exponent.max(minimum);
        if coefficient == (1_u64 << (fraction + 1)) {
            coefficient >>= 1;
            exponent += 1;
        }
        if exponent > maximum {
            return Ok(overflow());
        }
        (u64::try_from(exponent - minimum + 1).map_err(|_| malformed())? << fraction)
            | (coefficient - (1_u64 << fraction))
    };
    Ok((bits(width, sign | encoded), flags.into_iter().collect()))
}

#[cfg(test)]
mod tests {
    use filament_exact::{Cancel, CancelCause, ScalarLimits};
    use ix_trace_rs::trace;

    use super::*;

    fn limits(work_units: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 4096,
            decimal_digits: 1000,
            scale_expansion: 1000,
            text_input_bytes: 1000,
            text_scalars: 1000,
            normalized_scalars: 1000,
            unit_edges: 100,
            value_occurrences: 1000,
            work_units,
            result_units: 1000,
            projection_bytes: 1000,
        }
    }

    fn run(
        text: &str,
        target: &ValueType,
        meter: &mut Meter,
    ) -> Result<(Value, Option<ValueLoss>), Stop> {
        let types = TypeEnvironment::new([], []).expect("empty type environment");
        convert(
            &types,
            &UnitScope::new(types.units()),
            target,
            &Value::String(text.to_owned()),
            meter,
        )
    }

    #[trace("FSpec-FR-478-AC-1", "FSpec-FR-478-AC-2", "FSpec-FR-478-AC-7")]
    #[test]
    fn grammar_keeps_exact_large_integers_and_reduces_rationals() {
        let large = "170141183460469231731687303715884105728";
        assert_eq!(
            integer(large),
            Some(Integer::from_str(large).expect("integer"))
        );
        for text in [
            "", "+5", "05", "-0", " 5", "5 ", "1,000", "1e3", "1.0", "2/1", "٣", "５",
        ] {
            assert_eq!(integer(text), None, "{text}");
        }
        for text in [".5", "5.", "-0.00", "1.2.3", "1,5", "1e3", "3/4"] {
            assert!(decimal_parts(text, false).is_none(), "{text}");
        }
        assert_eq!(
            rational("2/4"),
            Rational::new(Integer::one(), Integer::from(2_i64)).ok()
        );
        assert_eq!(rational("0.5"), rational("2/4"));
    }

    #[trace("FSpec-FR-478-AC-8", "FSpec-FR-478-AC-9")]
    #[test]
    fn ieee_vectors_cover_width_direction_signed_zero_and_extremes() {
        use IeeeFlag::{Inexact, Overflow, Underflow};
        use IeeeWidth::{Binary32, Binary64};
        use RoundingMode::{NearestEven, TowardPositive, TowardZero};
        let cases: &[(&str, IeeeWidth, RoundingMode, u64, &[IeeeFlag])] = &[
            (
                "0.1",
                Binary64,
                NearestEven,
                0x3fb9_9999_9999_999a,
                &[Inexact],
            ),
            ("0.25", Binary64, NearestEven, 0x3fd0_0000_0000_0000, &[]),
            ("2.5e-1", Binary64, NearestEven, 0x3fd0_0000_0000_0000, &[]),
            ("-0", Binary64, NearestEven, 0x8000_0000_0000_0000, &[]),
            (
                "1e309",
                Binary64,
                NearestEven,
                0x7ff0_0000_0000_0000,
                &[Overflow, Inexact],
            ),
            ("1e-400", Binary64, NearestEven, 0, &[Underflow, Inexact]),
            ("inf", Binary64, NearestEven, 0x7ff0_0000_0000_0000, &[]),
            ("-inf", Binary64, NearestEven, 0xfff0_0000_0000_0000, &[]),
            ("nan", Binary64, NearestEven, 0x7ff8_0000_0000_0000, &[]),
            (
                "0.1",
                Binary64,
                TowardZero,
                0x3fb9_9999_9999_9999,
                &[Inexact],
            ),
            (
                "1e309",
                Binary64,
                TowardZero,
                0x7fef_ffff_ffff_ffff,
                &[Overflow, Inexact],
            ),
            ("1e-400", Binary64, TowardPositive, 1, &[Underflow, Inexact]),
            ("0.1", Binary32, NearestEven, 0x3dcc_cccd, &[Inexact]),
            ("0.1", Binary32, TowardZero, 0x3dcc_cccc, &[Inexact]),
        ];
        for &(text, width, mode, expected, flags) in cases {
            let target = ValueType::Float(FloatType::new(width, mode));
            let (Value::Float(value), loss) = run(text, &target, &mut Meter::new(limits(3)))
                .expect("the declared text conversion charges fit")
            else {
                panic!("expected IEEE value");
            };
            assert_eq!(value.bits(), expected, "{text}/{width:?}/{mode:?}");
            let expected_flags: IeeeFlags = flags.iter().copied().collect();
            assert_eq!(
                loss,
                (!expected_flags.is_empty()).then_some(ValueLoss::IeeeFlags(expected_flags))
            );
        }
        for text in [
            "1E3", "1e+3", "1e03", "1e-0", ".5", "5.", "1e", "Infinity", "NaN", "-nan", "+inf",
            "0x1p3",
        ] {
            assert!(float_input(text).is_none(), "{text}");
        }
    }

    #[trace("FSpec-FR-478-AC-8", "FSpec-FR-478-AC-9")]
    #[test]
    fn ieee_ties_and_tininess_use_the_unbounded_rounded_exponent() {
        let halfway = rational("1.000000059604644775390625").expect("exact halfway");
        for (mode, expected) in [
            (RoundingMode::NearestEven, 0x3f80_0000),
            (RoundingMode::NearestAway, 0x3f80_0001),
            (RoundingMode::TowardZero, 0x3f80_0000),
            (RoundingMode::TowardPositive, 0x3f80_0001),
            (RoundingMode::TowardNegative, 0x3f80_0000),
        ] {
            let (value, flags) =
                round_binary(&halfway, IeeeWidth::Binary32, mode).expect("rounding");
            assert_eq!(value.bits(), expected);
            assert_eq!(flags, [IeeeFlag::Inexact].into_iter().collect());
        }
        let almost_normal = Rational::new(
            Integer::from((1_u64 << 26) - 3),
            Integer::from_big(num_bigint::BigInt::from(1) << 152_u32),
        )
        .expect("positive denominator");
        let (value, flags) = round_binary(
            &almost_normal,
            IeeeWidth::Binary32,
            RoundingMode::NearestEven,
        )
        .expect("subnormal rounding");
        assert_eq!(value.bits(), 0x0080_0000);
        assert_eq!(
            flags,
            [IeeeFlag::Underflow, IeeeFlag::Inexact]
                .into_iter()
                .collect()
        );
    }

    #[trace("FSpec-FR-478-AC-6")]
    #[test]
    fn decimal_rounding_keeps_native_loss_and_the_single_outer_charge() {
        let target = |mode| {
            ValueType::Decimal(
                DecimalType::new(Integer::zero(), Integer::from(1000_i64), 0, 2, mode)
                    .expect("decimal target"),
            )
        };
        let mut meter = Meter::new(limits(3));
        let (Value::Decimal(value), Some(ValueLoss::Decimal(loss))) =
            run("1.555", &target(RoundingMode::NearestEven), &mut meter).expect("rounded")
        else {
            panic!("decimal and native loss");
        };
        assert_eq!(
            value.representation().coefficient(),
            &Integer::from(156_i64)
        );
        assert_eq!(value.representation().scale(), 2);
        assert_eq!(loss.exact(), rational("1.555").expect("exact decimal"));
        assert_eq!(loss.rounded_coefficient(), &Integer::from(156_i64));
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 3);
        assert_eq!(meter.consumed(LimitKind::ResultUnits), 0);
        let mut meter = Meter::new(limits(2));
        assert!(matches!(
            run("1.555", &target(RoundingMode::Exact), &mut meter),
            Err(Stop::Refused(_))
        ));
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 2);
        assert!(run(
            "1.500",
            &target(RoundingMode::Exact),
            &mut Meter::new(limits(2))
        )
        .is_ok());
    }

    #[trace("FR-898-AC-6", "FSpec-FR-478-AC-5", "FSpec-FR-478-AC-9")]
    #[test]
    fn text_calls_keep_cumulative_spend_and_original_cancellation() {
        let target = ValueType::Float(FloatType::new(
            IeeeWidth::Binary64,
            RoundingMode::NearestEven,
        ));
        let mut meter = Meter::new(limits(5));
        assert!(run("0.1", &target, &mut meter).is_ok());
        let Err(Stop::Incomplete(stop)) = run("0.1", &target, &mut meter) else {
            panic!("the second conversion cannot pay ieee.round");
        };
        assert_eq!(stop.charge_point, ChargePoint::IeeeRound);
        assert_eq!(stop.limit_kind, LimitKind::WorkUnits);
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 5);
        let cancel = Cancel::new();
        let mut meter = Meter::new(limits(3)).with_cancel(cancel.clone());
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            run("0.1", &target, &mut meter),
            Err(Stop::Incomplete(_))
        ));
        assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 0);
    }
}
