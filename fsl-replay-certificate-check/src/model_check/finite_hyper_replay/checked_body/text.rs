// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned text numeric grammar and target conversion (FSpec FR-478),
//! on the kernel's bounded parse, arithmetic and IEEE rounding.

use super::stop::membership_stop;
use crate::certificate::exact_ops::Route;
use filament_exact::{
    evaluate_decimal, evaluate_integer_arithmetic, evaluate_rational_arithmetic, exact_to_ieee,
    Decimal, DecimalOperation, DecimalType, FloatType, IeeeFlag, IeeeFlags, IeeeValue, IeeeWidth,
    Integer, IntegerArithmetic, LimitKind, Needed, Quantity, Rational, RationalArithmetic, Refusal,
    RoundingMode, SemanticStop, Stop, Undefined, Value, ValueType,
};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::loss::ValueLoss;
use filament_semantic_value::quantity::{UnitScope, UnitTable};
use fsl_eval::value::stop::{into_stop, refused, undefined};
use ix_trace_rs::implements;

/// The conversion's result: the value and the loss its rounding recorded.
type Converted = (Value, Option<ValueLoss>);

/// The conversion of text that is not a number of the requested form.
fn malformed_number() -> Stop {
    undefined(Undefined::MalformedNumber)
}

/// Convert one admitted `Text` or `String` value to its checked numeric target.
#[implements("FSpec-FR-478-AC-1", "FSpec-FR-478-AC-5", "FSpec-FR-478-AC-11")]
pub(super) fn convert(
    types: &TypeEnvironment,
    units: &UnitScope<'_>,
    target: &ValueType,
    source: &Value,
    exec: &(impl Route + ?Sized),
) -> Result<Converted, Stop> {
    let (text, input, profile) = match source {
        Value::Text(text) => (
            text.retained(),
            text.payload().as_str(),
            Some(text.text_type().profile()),
        ),
        Value::String(text) => (text.as_str(), text.as_str(), None),
        _ => return Err(malformed_number()),
    };
    admit_input(input, text, profile, exec)?;
    let (bounds, storage) = (exec.bounds(), exec.storage());
    let ceiling = bounds.limits().integer_bits;

    match target {
        ValueType::Integer => Ok(parse_integer(text, exec)?
            .map(|value| (Value::Integer(value), None))
            .ok_or_else(malformed_number)?),
        ValueType::Int(domain) => {
            let value = parse_integer(text, exec)?.ok_or_else(malformed_number)?;
            if domain
                .try_contains_bounded(&value, ceiling, bounds.cancel())
                .map_err(membership_stop)?
            {
                Ok((Value::Integer(value), None))
            } else {
                Err(refused(Refusal::IntegerOutOfDomain {
                    target: filament_exact::StorageBox::admitted(
                        domain.checked_copy(bounds, storage)?,
                        bounds,
                        storage,
                    )?,
                }))
            }
        }
        ValueType::Decimal(domain) => convert_decimal(text, domain, exec),
        ValueType::Rational(domain) => {
            let value = parse_rational(text, exec)?.ok_or_else(malformed_number)?;
            if domain
                .try_contains_bounded(&value, ceiling, bounds.cancel())
                .map_err(membership_stop)?
            {
                Ok((Value::Rational(value), None))
            } else {
                Err(refused(Refusal::RationalOutOfDomain {
                    target: filament_exact::StorageBox::admitted(
                        domain.checked_copy(bounds, storage)?,
                        bounds,
                        storage,
                    )?,
                }))
            }
        }
        ValueType::Float(target) => convert_float(text, target, exec),
        ValueType::Quantity(unit) => {
            let unit_name = declared_unit_name(types.units(), unit).ok_or_else(malformed_number)?;
            let (magnitude, written_unit) =
                parse_quantity(text, exec)?.ok_or_else(malformed_number)?;
            if written_unit.is_some_and(|written| written != unit_name) {
                return Err(malformed_number());
            }
            if units.get(unit.clone()).is_none() {
                return Err(malformed_number());
            }
            Ok((
                Value::Quantity(Quantity::new(magnitude, unit.clone())),
                None,
            ))
        }
        _ => Err(malformed_number()),
    }
}

/// Admit the source text and its normalized spelling against the text limits
/// before any of it is parsed.
fn admit_input(
    input: &str,
    retained: &str,
    profile: Option<filament_exact::TextProfile>,
    exec: &(impl Route + ?Sized),
) -> Result<(), Stop> {
    let bounds = exec.bounds();
    bounds.poll()?;
    let limits = bounds.limits();
    let count = |length: usize| u64::try_from(length).unwrap_or(u64::MAX);
    let mut sizes = vec![
        (
            LimitKind::TextInputBytes,
            limits.text_input_bytes,
            count(input.len()),
        ),
        (
            LimitKind::TextScalars,
            limits.text_scalars,
            count(input.chars().count()),
        ),
    ];
    if profile.is_some_and(|profile| profile.normalization().is_some()) {
        sizes.push((
            LimitKind::NormalizedScalars,
            limits.normalized_scalars,
            count(retained.chars().count()),
        ));
    }
    for (limit, bound, needed) in sizes {
        if needed > bound {
            return Err(Stop::ValueLimit {
                limit,
                bound,
                needed: Needed::Exact(needed),
            });
        }
    }
    Ok(())
}

fn convert_decimal(
    text: &str,
    target: &DecimalType,
    exec: &(impl Route + ?Sized),
) -> Result<Converted, Stop> {
    let decimal = parse_decimal(text, exec)?.ok_or_else(malformed_number)?;
    let (bounds, storage) = (exec.bounds(), exec.storage());
    let result = into_stop(evaluate_decimal(
        DecimalOperation::Round(&decimal),
        target,
        bounds,
        storage,
    ))?;
    if decimal.representation().scale() <= target.max_scale() {
        return Ok((Value::Decimal(decimal), None));
    }
    let loss = result.loss().map(|loss| loss.checked_copy(bounds, storage));
    let loss = loss.transpose()?.map(ValueLoss::Decimal);
    Ok((
        Value::Decimal(result.value().checked_copy(bounds, storage)?),
        loss,
    ))
}

fn convert_float(
    text: &str,
    target: &FloatType,
    exec: &(impl Route + ?Sized),
) -> Result<Converted, Stop> {
    match parse_float(text, exec)?.ok_or_else(malformed_number)? {
        ParsedFloat::Infinity(negative) => {
            Ok((Value::Float(infinity(target.width(), negative)), None))
        }
        ParsedFloat::Nan => Ok((Value::Float(canonical_nan(target.width())), None)),
        ParsedFloat::Finite(value, negative_zero) => {
            round_float(&value, negative_zero, target, exec)
        }
        ParsedFloat::Extreme { overflow, negative } => {
            let (bounds, storage) = (exec.bounds(), exec.storage());
            let magnitude = if overflow {
                rational(
                    &Integer::power_of_ten(400, bounds, storage)?,
                    &Integer::one(),
                    exec,
                )?
            } else {
                rational(
                    &Integer::one(),
                    &Integer::power_of_ten(500, bounds, storage)?,
                    exec,
                )?
            };
            let value = if negative {
                into_stop(evaluate_rational_arithmetic(
                    RationalArithmetic::Negate(&magnitude),
                    None,
                    bounds,
                    storage,
                ))?
            } else {
                magnitude
            };
            round_float(&value, false, target, exec)
        }
    }
}

fn round_float(
    value: &Rational,
    negative_zero: bool,
    target: &FloatType,
    exec: &(impl Route + ?Sized),
) -> Result<Converted, Stop> {
    if negative_zero {
        return Ok((Value::Float(negative_zero_value(target.width())), None));
    }
    let result = into_stop(exact_to_ieee(
        value,
        target.width(),
        target.rounding(),
        exec.bounds(),
        exec.storage(),
    ))?;
    let loss = (result.flags() != IeeeFlags::EMPTY).then_some(ValueLoss::IeeeFlags(result.flags()));
    Ok((Value::Float(result.value()), loss))
}

fn declared_unit_name<'a>(table: &'a UnitTable, unit: &filament_exact::UnitId) -> Option<&'a str> {
    let key = unit.declared_key()?;
    table
        .nominal_node(key)?
        .declaration
        .qualified_declaration
        .last()
        .map(String::as_str)
}

/// The rational `numerator / denominator`, reduced.
fn rational(
    numerator: &Integer,
    denominator: &Integer,
    exec: &(impl Route + ?Sized),
) -> Result<Rational, Stop> {
    Rational::from_parts(numerator, denominator, exec.bounds(), exec.storage())
}

/// The product of two integers under the context's limits.
fn multiply(
    left: &Integer,
    right: &Integer,
    exec: &(impl Route + ?Sized),
) -> Result<Integer, Stop> {
    into_stop(evaluate_integer_arithmetic(
        IntegerArithmetic::Multiply(left, right),
        None,
        exec.bounds(),
        exec.storage(),
    ))
}

/// The canonical integer spelled by `text`, or none for another spelling.
#[ix_trace_rs::string_edge]
fn parse_integer(text: &str, exec: &(impl Route + ?Sized)) -> Result<Option<Integer>, Stop> {
    let Some((negative, digits)) = unsigned_body(text) else {
        return Ok(None);
    };
    if !natural(digits) || (negative && digits == "0") {
        return Ok(None);
    }
    Integer::parse_canonical(text, exec.bounds(), exec.storage()).map(Some)
}

fn parse_decimal(text: &str, exec: &(impl Route + ?Sized)) -> Result<Option<Decimal>, Stop> {
    let Some(parts) = parse_decimal_parts(text, false, exec)? else {
        return Ok(None);
    };
    Decimal::from_coefficient(
        parts.coefficient,
        parts.scale,
        exec.bounds(),
        exec.storage(),
    )
    .map(Some)
}

/// A decimal spelling split into its coefficient and scale.
struct DecimalParts {
    coefficient: Integer,
    scale: u32,
    negative: bool,
    /// The decimal digits of the coefficient's magnitude.
    digits: u64,
}

fn parse_decimal_parts(
    text: &str,
    allow_negative_zero: bool,
    exec: &(impl Route + ?Sized),
) -> Result<Option<DecimalParts>, Stop> {
    let Some((negative, unsigned)) = unsigned_body(text) else {
        return Ok(None);
    };
    let (whole, fraction) = match unsigned.split_once('.') {
        Some((whole, fraction)) if !fraction.is_empty() => (whole, Some(fraction)),
        Some(_) => return Ok(None),
        None => (unsigned, None),
    };
    if !natural(whole) || fraction.is_some_and(|fraction| !fraction.bytes().all(ascii_digit)) {
        return Ok(None);
    }
    let digits = fraction.map_or(whole.to_owned(), |fraction| format!("{whole}{fraction}"));
    let digits = digits.trim_start_matches('0');
    let digits = if digits.is_empty() { "0" } else { digits };
    let zero = digits == "0";
    if negative && zero && !allow_negative_zero {
        return Ok(None);
    }
    let spelling = if negative && !zero {
        format!("-{digits}")
    } else {
        digits.to_owned()
    };
    let coefficient = Integer::parse_canonical(&spelling, exec.bounds(), exec.storage())?;
    let Ok(scale) = u32::try_from(fraction.map_or(0, str::len)) else {
        return Ok(None);
    };
    Ok(Some(DecimalParts {
        coefficient,
        scale,
        negative,
        digits: u64::try_from(digits.len()).unwrap_or(u64::MAX),
    }))
}

fn parse_rational(text: &str, exec: &(impl Route + ?Sized)) -> Result<Option<Rational>, Stop> {
    if let Some((numerator, denominator)) = text.split_once('/') {
        if denominator.contains('/') || !positive(denominator) {
            return Ok(None);
        }
        let Some(numerator) = parse_integer(numerator, exec)? else {
            return Ok(None);
        };
        let denominator = Integer::parse_canonical(denominator, exec.bounds(), exec.storage())?;
        return rational(&numerator, &denominator, exec).map(Some);
    }
    let Some(decimal) = parse_decimal(text, exec)? else {
        return Ok(None);
    };
    decimal
        .representation()
        .to_rational(exec.bounds(), exec.storage())
        .map(Some)
}

fn parse_quantity<'t>(
    text: &'t str,
    exec: &(impl Route + ?Sized),
) -> Result<Option<(Rational, Option<&'t str>)>, Stop> {
    let (magnitude, unit) = match text.split_once(' ') {
        Some((magnitude, unit)) if !unit.is_empty() && !unit.contains(' ') => {
            (magnitude, Some(unit))
        }
        Some(_) => return Ok(None),
        None => (text, None),
    };
    Ok(parse_rational(magnitude, exec)?.map(|magnitude| (magnitude, unit)))
}

enum ParsedFloat {
    Infinity(bool),
    Nan,
    Finite(Rational, bool),
    Extreme { overflow: bool, negative: bool },
}

#[ix_trace_rs::string_edge]
fn parse_float(text: &str, exec: &(impl Route + ?Sized)) -> Result<Option<ParsedFloat>, Stop> {
    if text == "inf" {
        return Ok(Some(ParsedFloat::Infinity(false)));
    }
    if text == "-inf" {
        return Ok(Some(ParsedFloat::Infinity(true)));
    }
    if text == "nan" {
        return Ok(Some(ParsedFloat::Nan));
    }
    let (mantissa, exponent, extreme_exponent) = match text.split_once('e') {
        Some((mantissa, exponent)) if !exponent.contains('e') => {
            let Some((exponent_negative, digits)) = unsigned_body(exponent) else {
                return Ok(None);
            };
            if !natural(digits) || (exponent_negative && digits == "0") {
                return Ok(None);
            }
            match digits.parse::<u64>().ok() {
                Some(exponent) => (mantissa, Some((exponent_negative, exponent)), None),
                None => (mantissa, None, Some(exponent_negative)),
            }
        }
        Some(_) => return Ok(None),
        None => (text, None, None),
    };
    let Some(parts) = parse_decimal_parts(mantissa, true, exec)? else {
        return Ok(None);
    };
    let DecimalParts {
        coefficient,
        scale,
        negative,
        digits,
    } = parts;
    if coefficient.is_zero() {
        let zero = rational(&Integer::zero(), &Integer::one(), exec)?;
        return Ok(Some(ParsedFloat::Finite(zero, negative)));
    }
    if let Some(exponent_negative) = extreme_exponent {
        return Ok(Some(ParsedFloat::Extreme {
            overflow: !exponent_negative,
            negative,
        }));
    }
    let (bounds, storage) = (exec.bounds(), exec.storage());
    let value = if let Some((exponent_negative, exponent)) = exponent {
        let adjusted = adjusted_exponent(digits, scale, exponent_negative, exponent);
        if adjusted > 400 {
            return Ok(Some(ParsedFloat::Extreme {
                overflow: true,
                negative: coefficient.is_negative(),
            }));
        }
        if adjusted < -500 {
            return Ok(Some(ParsedFloat::Extreme {
                overflow: false,
                negative: coefficient.is_negative(),
            }));
        }
        let signed_exponent = if exponent_negative {
            -i128::from(exponent)
        } else {
            i128::from(exponent)
        };
        let shift = signed_exponent - i128::from(scale);
        if shift >= 0 {
            let Ok(shift) = u64::try_from(shift) else {
                return Ok(None);
            };
            let scaled = multiply(
                &coefficient,
                &Integer::power_of_ten(shift, bounds, storage)?,
                exec,
            )?;
            rational(&scaled, &Integer::one(), exec)?
        } else {
            let Ok(shift) = u64::try_from(shift.unsigned_abs()) else {
                return Ok(None);
            };
            rational(
                &coefficient,
                &Integer::power_of_ten(shift, bounds, storage)?,
                exec,
            )?
        }
    } else {
        filament_exact::DecimalRepresentation::new(coefficient, scale)
            .to_rational(bounds, storage)?
    };
    Ok(Some(ParsedFloat::Finite(value, false)))
}

fn adjusted_exponent(
    coefficient_digits: u64,
    scale: u32,
    exponent_negative: bool,
    exponent: u64,
) -> i128 {
    let exponent = i128::from(exponent);
    let signed_exponent = if exponent_negative {
        -exponent
    } else {
        exponent
    };
    i128::from(coefficient_digits) - 1 - i128::from(scale) + signed_exponent
}

fn unsigned_body(text: &str) -> Option<(bool, &str)> {
    let (negative, digits) = text
        .strip_prefix('-')
        .map_or((false, text), |digits| (true, digits));
    (!digits.starts_with('+') && !digits.is_empty()).then_some((negative, digits))
}

#[ix_trace_rs::string_edge]
fn natural(text: &str) -> bool {
    text == "0"
        || (text
            .as_bytes()
            .first()
            .is_some_and(|digit| (b'1'..=b'9').contains(digit))
            && text.bytes().all(ascii_digit))
}

fn positive(text: &str) -> bool {
    text.as_bytes()
        .first()
        .is_some_and(|digit| (b'1'..=b'9').contains(digit))
        && text.bytes().all(ascii_digit)
}

fn ascii_digit(byte: u8) -> bool {
    byte.is_ascii_digit()
}

fn infinity(width: IeeeWidth, negative: bool) -> IeeeValue {
    match width {
        IeeeWidth::Binary32 => {
            IeeeValue::binary32(if negative { 0xff80_0000 } else { 0x7f80_0000 })
        }
        IeeeWidth::Binary64 => IeeeValue::binary64(if negative {
            0xfff0_0000_0000_0000
        } else {
            0x7ff0_0000_0000_0000
        }),
    }
}

fn canonical_nan(width: IeeeWidth) -> IeeeValue {
    match width {
        IeeeWidth::Binary32 => IeeeValue::binary32(0x7fc0_0000),
        IeeeWidth::Binary64 => IeeeValue::binary64(0x7ff8_0000_0000_0000),
    }
}

fn negative_zero_value(width: IeeeWidth) -> IeeeValue {
    match width {
        IeeeWidth::Binary32 => IeeeValue::binary32(0x8000_0000),
        IeeeWidth::Binary64 => IeeeValue::binary64(0x8000_0000_0000_0000),
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::{Cancel, CancelCause, ValueLimits};
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    use super::*;
    use crate::exec_fixture::LIMITS;

    fn run(
        text: &str,
        target: &ValueType,
        exec: &(impl Route + ?Sized),
    ) -> Result<(Value, Option<ValueLoss>), Stop> {
        let types = TypeEnvironment::default();
        let source = Value::string(text, exec.bounds(), exec.storage())?;
        convert(
            &types,
            &UnitScope::new(types.units()),
            target,
            &source,
            exec,
        )
    }

    fn integer(text: &str) -> Option<Integer> {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let canonical = match text.as_bytes() {
            [] => false,
            [b'0'] => true,
            [first, rest @ ..] => {
                (b'1'..=b'9').contains(first) && rest.iter().all(u8::is_ascii_digit)
            }
        };
        canonical
            .then(|| Integer::parse_canonical(text, exec.bounds(), exec.storage().budget()))
            .and_then(Result::ok)
    }

    fn rational(text: &str, exec: &(impl Route + ?Sized)) -> Result<Option<Rational>, Stop> {
        parse_rational(text, exec)
    }

    #[trace("FSpec-FR-478-AC-1", "FSpec-FR-478-AC-2", "FSpec-FR-478-AC-7")]
    #[test]
    fn grammar_keeps_exact_large_integers_and_reduces_rationals() {
        let large = "170141183460469231731687303715884105728";
        assert_eq!(integer(large), Some(fixture_integer(large)));
        for text in [
            "", "+5", "05", "-0", " 5", "5 ", "1,000", "1e3", "1.0", "2/1", "٣", "５",
        ] {
            assert_eq!(integer(text), None, "{text}");
        }
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        for text in [".5", "5.", "-0.00", "1.2.3", "1,5", "1e3", "3/4"] {
            assert!(
                parse_decimal_parts(text, false, &exec).unwrap().is_none(),
                "{text}"
            );
        }
        assert_eq!(
            rational("2/4", &exec).unwrap(),
            Some(fixture_rational(1, 2))
        );
        assert_eq!(
            rational("0.5", &exec).unwrap(),
            rational("2/4", &exec).unwrap()
        );
    }

    #[trace("FSpec-FR-478-AC-8", "FSpec-FR-478-AC-9")]
    #[test]
    fn ieee_vectors_cover_width_direction_signed_zero_and_extremes() {
        use filament_exact::IeeeFlag::{Inexact, Overflow, Underflow};
        use filament_exact::RoundingMode::{NearestEven, TowardPositive, TowardZero};
        use IeeeWidth::{Binary32, Binary64};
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
            let fixture = FixtureContext::new();
            let (Value::Float(value), loss) =
                run(text, &target, &fixture.exec()).expect("the declared text conversion fits")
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
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        for text in [
            "1E3", "1e+3", "1e03", "1e-0", ".5", "5.", "1e", "Infinity", "NaN", "-nan", "+inf",
            "0x1p3",
        ] {
            assert!(parse_float(text, &exec).unwrap().is_none(), "{text}");
        }
    }

    #[trace("FSpec-FR-478-AC-8", "FSpec-FR-478-AC-9")]
    #[test]
    fn ieee_ties_and_tininess_use_the_unbounded_rounded_exponent() {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let halfway = rational("1.000000059604644775390625", &exec)
            .unwrap()
            .expect("exact halfway");
        for (mode, expected) in [
            (RoundingMode::NearestEven, 0x3f80_0000),
            (RoundingMode::NearestAway, 0x3f80_0001),
            (RoundingMode::TowardZero, 0x3f80_0000),
            (RoundingMode::TowardPositive, 0x3f80_0001),
            (RoundingMode::TowardNegative, 0x3f80_0000),
        ] {
            let target = FloatType::new(IeeeWidth::Binary32, mode);
            let (Value::Float(value), Some(ValueLoss::IeeeFlags(flags))) =
                round_float(&halfway, false, &target, &exec).expect("rounding")
            else {
                panic!("inexact IEEE result");
            };
            assert_eq!(value.bits(), expected);
            assert_eq!(flags, [IeeeFlag::Inexact].into_iter().collect());
        }
        let numerator = fixture_integer_value(((1_u64 << 26) - 3) as i128);
        let denominator = fixture_integer("5708990770823839524233143877797980545530986496");
        let almost_normal = Rational::from_parts(
            &numerator,
            &denominator,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("positive denominator");
        let target = FloatType::new(IeeeWidth::Binary32, RoundingMode::NearestEven);
        let (Value::Float(value), Some(ValueLoss::IeeeFlags(flags))) =
            round_float(&almost_normal, false, &target, &exec).expect("subnormal rounding")
        else {
            panic!("inexact IEEE result");
        };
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
    fn decimal_rounding_keeps_native_loss() {
        let fixture = FixtureContext::new();
        let target = |mode| {
            ValueType::Decimal(
                DecimalType::from_bounds(
                    Integer::zero(),
                    fixture_integer_value(1000),
                    0,
                    2,
                    mode,
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("decimal bounds")
                .expect("decimal target"),
            )
        };
        let exec = fixture.exec();
        let (Value::Decimal(value), Some(ValueLoss::Decimal(loss))) =
            run("1.555", &target(RoundingMode::NearestEven), &exec).expect("rounded")
        else {
            panic!("decimal and native loss");
        };
        assert_eq!(
            value.representation().coefficient(),
            &fixture_integer_value(156)
        );
        assert_eq!(value.representation().scale(), 2);
        assert_eq!(
            loss.exact(exec.bounds(), exec.storage().budget())
                .expect("exact loss"),
            rational("1.555", &exec).unwrap().expect("exact decimal")
        );
        assert_eq!(loss.rounded_coefficient(), &fixture_integer_value(156));
        assert!(matches!(
            run("1.555", &target(RoundingMode::Exact), &exec),
            Err(Stop::Semantic(SemanticStop::Refused(_)))
        ));
        assert!(run("1.500", &target(RoundingMode::Exact), &exec).is_ok());
    }

    #[trace("FR-898-AC-6", "FSpec-FR-478-AC-5", "FSpec-FR-478-AC-9")]
    #[test]
    fn a_value_limit_or_a_cancel_stops_the_conversion_without_a_verdict() {
        let target = ValueType::Float(FloatType::new(
            IeeeWidth::Binary64,
            RoundingMode::NearestEven,
        ));
        let stopped = |result: Result<(Value, Option<ValueLoss>), Stop>| matches!(&result, Err(stop) if !matches!(stop, Stop::Semantic(SemanticStop::Refused(_)) | Stop::Semantic(SemanticStop::Undefined(_))));
        let cancel = Cancel::new();
        let fixture = FixtureContext::new().with_cancel(cancel.clone());
        let exec = fixture.exec();
        assert!(run("0.1", &target, &exec).is_ok());
        let narrow = FixtureContext::new().with_limits(ValueLimits {
            text_input_bytes: 2,
            ..LIMITS
        });
        assert!(stopped(run("0.1", &target, &narrow.exec())));
        cancel.cancel(CancelCause::Requested);
        assert!(stopped(run("0.1", &target, &exec)));
        assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
    }
}
