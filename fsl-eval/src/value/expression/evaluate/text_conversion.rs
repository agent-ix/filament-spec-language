// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-478's checked text-to-number conversion kernel.

use crate::context::EvalContext;
use crate::value::stop::{into_stop, refused, undefined};
use filament_exact::{
    evaluate_decimal, evaluate_integer_arithmetic, evaluate_rational_arithmetic, exact_to_ieee,
    Decimal, DecimalOperation, DecimalType, FloatType, IeeeFlags, IeeeValue, IeeeWidth, Integer,
    IntegerArithmetic, LimitKind, Needed, NumericMembershipFailure, Quantity, Rational,
    RationalArithmetic, Refusal, Stop, Undefined, Value, ValueType,
};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::loss::ValueLoss;
use filament_semantic_value::quantity::{UnitScope, UnitTable};

/// The conversion's result: the value and the loss its rounding recorded.
type Converted = (Value, Option<ValueLoss>);

/// The conversion of text that is not a number of the requested form.
fn malformed_number() -> Stop {
    undefined(Undefined::MalformedNumber)
}

/// The stop a bounded membership test reports instead of an answer.
fn membership_stop(failure: NumericMembershipFailure) -> Stop {
    match failure {
        NumericMembershipFailure::UnsupportedSize {
            measured_bits,
            limit_bits,
            ..
        } => Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: limit_bits,
            needed: Needed::Exact(measured_bits),
        },
        NumericMembershipFailure::Cancelled(cause) => Stop::Cancelled { cause },
    }
}

/// Convert one admitted `Text` or `String` value to its checked numeric target.
pub(super) fn convert(
    types: &TypeEnvironment,
    units: &UnitScope<'_>,
    target: &ValueType,
    source: &Value,
    ctx: &EvalContext<'_>,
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
    admit_input(input, text, profile, ctx)?;
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let ceiling = bounds.limits().integer_bits;

    match target {
        ValueType::Integer => Ok(parse_integer(text, ctx)?
            .map(|value| (Value::Integer(value), None))
            .ok_or_else(malformed_number)?),
        ValueType::Int(domain) => {
            let value = parse_integer(text, ctx)?.ok_or_else(malformed_number)?;
            if domain
                .try_contains_bounded(&value, ceiling, bounds.cancel())
                .map_err(membership_stop)?
            {
                Ok((Value::Integer(value), None))
            } else {
                Err(refused(Refusal::IntegerOutOfDomain {
                    target: Box::new(domain.checked_copy(bounds, storage)?),
                }))
            }
        }
        ValueType::Decimal(domain) => convert_decimal(text, domain, ctx),
        ValueType::Rational(domain) => {
            let value = parse_rational(text, ctx)?.ok_or_else(malformed_number)?;
            if domain
                .try_contains_bounded(&value, ceiling, bounds.cancel())
                .map_err(membership_stop)?
            {
                Ok((Value::Rational(value), None))
            } else {
                Err(refused(Refusal::RationalOutOfDomain {
                    target: Box::new(domain.checked_copy(bounds, storage)?),
                }))
            }
        }
        ValueType::Float(target) => convert_float(text, target, ctx),
        ValueType::Quantity(unit) => {
            let unit_name = declared_unit_name(types.units(), unit).ok_or_else(malformed_number)?;
            let (magnitude, written_unit) =
                parse_quantity(text, ctx)?.ok_or_else(malformed_number)?;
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
    ctx: &EvalContext<'_>,
) -> Result<(), Stop> {
    let bounds = ctx.bounds();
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
    ctx: &EvalContext<'_>,
) -> Result<Converted, Stop> {
    let decimal = parse_decimal(text, ctx)?.ok_or_else(malformed_number)?;
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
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

fn convert_float(text: &str, target: &FloatType, ctx: &EvalContext<'_>) -> Result<Converted, Stop> {
    match parse_float(text, ctx)?.ok_or_else(malformed_number)? {
        ParsedFloat::Infinity(negative) => {
            Ok((Value::Float(infinity(target.width(), negative)), None))
        }
        ParsedFloat::Nan => Ok((Value::Float(canonical_nan(target.width())), None)),
        ParsedFloat::Finite(value, negative_zero) => {
            round_float(&value, negative_zero, target, ctx)
        }
        ParsedFloat::Extreme { overflow, negative } => {
            let (bounds, storage) = (ctx.bounds(), ctx.builder());
            let magnitude = if overflow {
                rational(
                    &Integer::power_of_ten(400, bounds, storage)?,
                    &Integer::one(),
                    ctx,
                )?
            } else {
                rational(
                    &Integer::one(),
                    &Integer::power_of_ten(500, bounds, storage)?,
                    ctx,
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
            round_float(&value, false, target, ctx)
        }
    }
}

fn round_float(
    value: &Rational,
    negative_zero: bool,
    target: &FloatType,
    ctx: &EvalContext<'_>,
) -> Result<Converted, Stop> {
    if negative_zero {
        return Ok((Value::Float(negative_zero_value(target.width())), None));
    }
    let result = into_stop(exact_to_ieee(
        value,
        target.width(),
        target.rounding(),
        ctx.bounds(),
        ctx.builder(),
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
    ctx: &EvalContext<'_>,
) -> Result<Rational, Stop> {
    Rational::from_parts(numerator, denominator, ctx.bounds(), ctx.builder())
}

/// The product of two integers under the context's limits.
fn multiply(left: &Integer, right: &Integer, ctx: &EvalContext<'_>) -> Result<Integer, Stop> {
    into_stop(evaluate_integer_arithmetic(
        IntegerArithmetic::Multiply(left, right),
        None,
        ctx.bounds(),
        ctx.builder(),
    ))
}

/// The canonical integer spelled by `text`, or none for another spelling.
#[ix_trace_rs::string_edge]
fn parse_integer(text: &str, ctx: &EvalContext<'_>) -> Result<Option<Integer>, Stop> {
    let Some((negative, digits)) = unsigned_body(text) else {
        return Ok(None);
    };
    if !natural(digits) || (negative && digits == "0") {
        return Ok(None);
    }
    Integer::parse_canonical(text, ctx.bounds(), ctx.builder()).map(Some)
}

fn parse_decimal(text: &str, ctx: &EvalContext<'_>) -> Result<Option<Decimal>, Stop> {
    let Some(parts) = parse_decimal_parts(text, false, ctx)? else {
        return Ok(None);
    };
    Decimal::from_coefficient(parts.coefficient, parts.scale, ctx.bounds(), ctx.builder()).map(Some)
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
    ctx: &EvalContext<'_>,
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
    let coefficient = Integer::parse_canonical(&spelling, ctx.bounds(), ctx.builder())?;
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

fn parse_rational(text: &str, ctx: &EvalContext<'_>) -> Result<Option<Rational>, Stop> {
    if let Some((numerator, denominator)) = text.split_once('/') {
        if denominator.contains('/') || !positive(denominator) {
            return Ok(None);
        }
        let Some(numerator) = parse_integer(numerator, ctx)? else {
            return Ok(None);
        };
        let denominator = Integer::parse_canonical(denominator, ctx.bounds(), ctx.builder())?;
        return rational(&numerator, &denominator, ctx).map(Some);
    }
    let Some(decimal) = parse_decimal(text, ctx)? else {
        return Ok(None);
    };
    decimal.to_rational(ctx.bounds(), ctx.builder()).map(Some)
}

fn parse_quantity<'t>(
    text: &'t str,
    ctx: &EvalContext<'_>,
) -> Result<Option<(Rational, Option<&'t str>)>, Stop> {
    let (magnitude, unit) = match text.split_once(' ') {
        Some((magnitude, unit)) if !unit.is_empty() && !unit.contains(' ') => {
            (magnitude, Some(unit))
        }
        Some(_) => return Ok(None),
        None => (text, None),
    };
    Ok(parse_rational(magnitude, ctx)?.map(|magnitude| (magnitude, unit)))
}

enum ParsedFloat {
    Infinity(bool),
    Nan,
    Finite(Rational, bool),
    Extreme { overflow: bool, negative: bool },
}

#[ix_trace_rs::string_edge]
fn parse_float(text: &str, ctx: &EvalContext<'_>) -> Result<Option<ParsedFloat>, Stop> {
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
    let Some(parts) = parse_decimal_parts(mantissa, true, ctx)? else {
        return Ok(None);
    };
    let DecimalParts {
        coefficient,
        scale,
        negative,
        digits,
    } = parts;
    if coefficient.is_zero() {
        let zero = rational(&Integer::zero(), &Integer::one(), ctx)?;
        return Ok(Some(ParsedFloat::Finite(zero, negative)));
    }
    if let Some(exponent_negative) = extreme_exponent {
        return Ok(Some(ParsedFloat::Extreme {
            overflow: !exponent_negative,
            negative,
        }));
    }
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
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
                ctx,
            )?;
            rational(&scaled, &Integer::one(), ctx)?
        } else {
            let Ok(shift) = u64::try_from(shift.unsigned_abs()) else {
                return Ok(None);
            };
            rational(
                &coefficient,
                &Integer::power_of_ten(shift, bounds, storage)?,
                ctx,
            )?
        }
    } else {
        Decimal::from_coefficient(coefficient, scale, bounds, storage)?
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
    use super::adjusted_exponent;

    #[test]
    fn exponent_cancellation_precedes_extreme_classification() {
        assert_eq!(adjusted_exponent(1, 100_000_001, false, 100_000_001), 0);
    }
}
