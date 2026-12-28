// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-478's checked text-to-number conversion kernel.

use crate::value_stop::{into_stop, membership_stop, refused, undefined};
use filament_exact::{
    evaluate_decimal, evaluate_integer_arithmetic, evaluate_rational_arithmetic, exact_to_ieee,
    Bounds, CheckedInvariantCause, Decimal, DecimalOperation, DecimalType, FloatType, IeeeFlags,
    IeeeValue, IeeeWidth, Integer, IntegerArithmetic, LimitKind, Needed, PhysicalStop, Quantity,
    Rational, RationalArithmetic, Refusal, Stop, StorageBudget, Undefined, Value, ValueType,
};
use filament_semantic_value::loss::ValueLoss;
use filament_semantic_value::quantity::{UnitScope, UnitTable};
use ix_trace_rs::implements;

/// The conversion's result: the value and the loss its rounding recorded.
type Converted = (Value, Option<ValueLoss>);

struct Scope<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

/// The conversion of text that is not a number of the requested form.
#[implements("FSpec-FR-478-AC-13")]
fn malformed_number(scalar_index: u64) -> Stop {
    undefined(Undefined::MalformedNumber { scalar_index })
}

fn checked_kind_mismatch() -> Stop {
    refused(Refusal::CheckedInvariant {
        cause: CheckedInvariantCause::ValueKindMismatch,
    })
}

/// Convert one admitted `Text` or `String` value to its checked numeric target.
///
/// A quantity target uses the original package unit table and active unit scope.
///
/// # Errors
/// The existing typed parse, target admission, rounding or resource stop.
pub fn convert(
    units: Option<(&UnitTable, &UnitScope<'_>)>,
    target: &ValueType,
    source: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(Value, Option<ValueLoss>), Stop> {
    let ctx = &Scope { bounds, storage };
    let (text, input, profile) = match source {
        Value::Text(text) => (
            text.retained(),
            text.payload().as_str(),
            Some(text.text_type().profile()),
        ),
        Value::String(text) => (text.as_str(), text.as_str(), None),
        _ => return Err(checked_kind_mismatch()),
    };
    admit_input(input, text, profile, ctx)?;
    let ceiling = bounds.limits().integer_bits;

    match target {
        ValueType::Integer => Ok((Value::Integer(parse_integer(text, ctx)?), None)),
        ValueType::Int(domain) => {
            let value = parse_integer(text, ctx)?;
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
        ValueType::Decimal(domain) => convert_decimal(text, domain, ctx),
        ValueType::Rational(domain) => {
            let value = parse_rational(text, None, ctx)?;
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
        ValueType::Float(target) => convert_float(text, target, ctx),
        ValueType::Quantity(unit) => {
            let (table, scope) = units.ok_or_else(checked_kind_mismatch)?;
            let unit_name = declared_unit_name(table, unit).ok_or_else(checked_kind_mismatch)?;
            let magnitude = parse_rational(text, Some(unit_name), ctx)?;
            if scope.get(unit.clone()).is_none() {
                return Err(checked_kind_mismatch());
            }
            Ok((
                Value::Quantity(Quantity::new(magnitude, unit.clone())),
                None,
            ))
        }
        _ => Err(checked_kind_mismatch()),
    }
}

/// Admit the source text and its normalized spelling against the text limits
/// before any of it is parsed.
fn admit_input(
    input: &str,
    retained: &str,
    profile: Option<filament_exact::TextProfile>,
    ctx: &Scope<'_>,
) -> Result<(), Stop> {
    let bounds = ctx.bounds;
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

fn convert_decimal(text: &str, target: &DecimalType, ctx: &Scope<'_>) -> Result<Converted, Stop> {
    let mut scanner = Scanner::new(text);
    let negative = scanner.take('-');
    let spelling = scanner.decimal(negative)?;
    scanner.end()?;
    if negative && spelling.zero {
        return Err(scanner.error());
    }
    let decimal = spelling.checked_decimal(ctx)?;
    let (bounds, storage) = (ctx.bounds, ctx.storage);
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

fn convert_float(text: &str, target: &FloatType, ctx: &Scope<'_>) -> Result<Converted, Stop> {
    match parse_float(text, ctx)? {
        ParsedFloat::Infinity(negative) => {
            Ok((Value::Float(infinity(target.width(), negative)), None))
        }
        ParsedFloat::Nan => Ok((Value::Float(canonical_nan(target.width())), None)),
        ParsedFloat::Finite(value, negative_zero) => {
            round_float(&value, negative_zero, target, ctx)
        }
        ParsedFloat::Extreme { overflow, negative } => {
            let (bounds, storage) = (ctx.bounds, ctx.storage);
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
    ctx: &Scope<'_>,
) -> Result<Converted, Stop> {
    if negative_zero {
        return Ok((Value::Float(negative_zero_value(target.width())), None));
    }
    let result = into_stop(exact_to_ieee(
        value,
        target.width(),
        target.rounding(),
        ctx.bounds,
        ctx.storage,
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
fn rational(numerator: &Integer, denominator: &Integer, ctx: &Scope<'_>) -> Result<Rational, Stop> {
    Rational::from_parts(numerator, denominator, ctx.bounds, ctx.storage)
}

/// The product of two integers under the context's limits.
fn multiply(left: &Integer, right: &Integer, ctx: &Scope<'_>) -> Result<Integer, Stop> {
    into_stop(evaluate_integer_arithmetic(
        IntegerArithmetic::Multiply(left, right),
        None,
        ctx.bounds,
        ctx.storage,
    ))
}

/// The unread suffix and scalar position in the original retained spelling.
struct Scanner<'a> {
    rest: &'a str,
    scalar_index: u64,
}

impl<'a> Scanner<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            rest: text,
            scalar_index: 0,
        }
    }

    fn error(&self) -> Stop {
        malformed_number(self.scalar_index)
    }

    fn peek(&self) -> Option<char> {
        self.rest.chars().next()
    }

    #[ix_trace_rs::string_edge]
    fn take(&mut self, expected: char) -> bool {
        let Some(rest) = self.rest.strip_prefix(expected) else {
            return false;
        };
        self.rest = rest;
        self.scalar_index += 1;
        true
    }

    fn spelling(&mut self, expected: &str) -> Result<(), Stop> {
        for scalar in expected.chars() {
            if !self.take(scalar) {
                return Err(self.error());
            }
        }
        Ok(())
    }

    fn end(&self) -> Result<(), Stop> {
        if self.rest.is_empty() {
            Ok(())
        } else {
            Err(self.error())
        }
    }

    fn consumed(&self, previous: &'a str) -> &'a str {
        &previous[..previous.len() - self.rest.len()]
    }

    fn digits(&mut self) -> (&'a str, bool) {
        let previous = self.rest;
        let mut nonzero = false;
        while let Some(digit @ '0'..='9') = self.peek() {
            self.take(digit);
            nonzero |= digit != '0';
        }
        (self.consumed(previous), nonzero)
    }

    /// Scan a canonical natural, or a strictly positive natural if required.
    fn natural(&mut self, positive: bool) -> Result<&'a str, Stop> {
        let previous = self.rest;
        match self.peek() {
            Some('0') if !positive => {
                self.take('0');
                Ok(self.consumed(previous))
            }
            Some('1'..='9') => Ok(self.digits().0),
            _ => Err(self.error()),
        }
    }

    fn decimal(&mut self, negative: bool) -> Result<DecimalText<'a>, Stop> {
        let whole = self.natural(false)?;
        let (fraction, fraction_nonzero) = if self.take('.') {
            let (fraction, nonzero) = self.digits();
            if fraction.is_empty() {
                return Err(self.error());
            }
            (fraction, nonzero)
        } else {
            ("", false)
        };
        Ok(DecimalText {
            whole,
            fraction,
            negative,
            zero: whole == "0" && !fraction_nonzero,
        })
    }
}

/// The canonical integer spelled by the already admitted operand.
#[ix_trace_rs::string_edge]
fn parse_integer(text: &str, ctx: &Scope<'_>) -> Result<Integer, Stop> {
    let mut scanner = Scanner::new(text);
    let negative = scanner.take('-');
    scanner.natural(negative)?;
    scanner.end()?;
    Integer::parse_canonical(text, ctx.bounds, ctx.storage)
}

/// The original spans of a valid decimal significand.
struct DecimalText<'a> {
    whole: &'a str,
    fraction: &'a str,
    negative: bool,
    zero: bool,
}

impl DecimalText<'_> {
    /// Construct the coefficient once, after the entire spelling is valid.
    fn checked_parts(&self, ctx: &Scope<'_>) -> Result<(Integer, u32, u64), Stop> {
        let joined = if self.fraction.is_empty() {
            self.whole.to_owned()
        } else {
            format!("{}{}", self.whole, self.fraction)
        };
        let digits = joined.trim_start_matches('0');
        let digits = if self.zero { "0" } else { digits };
        let spelling = if self.negative && !self.zero {
            format!("-{digits}")
        } else {
            digits.to_owned()
        };
        let coefficient = Integer::parse_canonical(&spelling, ctx.bounds, ctx.storage)?;
        let scale = u32::try_from(self.fraction.len()).map_err(|_| {
            Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Exact(filament_exact::length_amount(self.fraction.len())),
            })
        })?;
        Ok((
            coefficient,
            scale,
            filament_exact::length_amount(digits.len()),
        ))
    }

    fn checked_decimal(&self, ctx: &Scope<'_>) -> Result<Decimal, Stop> {
        let (coefficient, scale, _) = self.checked_parts(ctx)?;
        Decimal::from_coefficient(coefficient, scale, ctx.bounds, ctx.storage)
    }
}

fn parse_rational(text: &str, unit_name: Option<&str>, ctx: &Scope<'_>) -> Result<Rational, Stop> {
    let mut scanner = Scanner::new(text);
    let negative = scanner.take('-');
    let spelling = scanner.decimal(negative)?;
    if negative && spelling.zero {
        return Err(scanner.error());
    }
    let numerator = scanner.consumed(text);
    let denominator = if spelling.fraction.is_empty() && scanner.take('/') {
        Some(scanner.natural(true)?)
    } else {
        None
    };
    if let Some(unit_name) = unit_name {
        if scanner.take(' ') {
            scanner.spelling(unit_name)?;
        }
    }
    scanner.end()?;
    if let Some(denominator) = denominator {
        let numerator = Integer::parse_canonical(numerator, ctx.bounds, ctx.storage)?;
        let denominator = Integer::parse_canonical(denominator, ctx.bounds, ctx.storage)?;
        rational(&numerator, &denominator, ctx)
    } else {
        spelling
            .checked_decimal(ctx)?
            .representation()
            .to_rational(ctx.bounds, ctx.storage)
    }
}

enum ParsedFloat {
    Infinity(bool),
    Nan,
    Finite(Rational, bool),
    Extreme { overflow: bool, negative: bool },
}

#[ix_trace_rs::string_edge]
fn parse_float(text: &str, ctx: &Scope<'_>) -> Result<ParsedFloat, Stop> {
    let mut scanner = Scanner::new(text);
    let negative = scanner.take('-');
    if scanner.peek() == Some('i') {
        scanner.spelling("inf")?;
        scanner.end()?;
        return Ok(ParsedFloat::Infinity(negative));
    }
    if !negative && scanner.peek() == Some('n') {
        scanner.spelling("nan")?;
        scanner.end()?;
        return Ok(ParsedFloat::Nan);
    }

    let spelling = scanner.decimal(negative)?;
    let exponent = if scanner.take('e') {
        let negative = scanner.take('-');
        Some((negative, scanner.natural(negative)?.parse::<u64>().ok()))
    } else {
        None
    };
    scanner.end()?;
    let (coefficient, scale, digits) = spelling.checked_parts(ctx)?;
    if spelling.zero {
        let zero = rational(&Integer::zero(), &Integer::one(), ctx)?;
        return Ok(ParsedFloat::Finite(zero, negative));
    }

    let (bounds, storage) = (ctx.bounds, ctx.storage);
    let Some((exponent_negative, exponent)) = exponent else {
        let value = filament_exact::DecimalRepresentation::new(coefficient, scale)
            .to_rational(bounds, storage)?;
        return Ok(ParsedFloat::Finite(value, false));
    };
    let Some(exponent) = exponent else {
        return Ok(ParsedFloat::Extreme {
            overflow: !exponent_negative,
            negative,
        });
    };
    let adjusted = adjusted_exponent(digits, scale, exponent_negative, exponent);
    if adjusted > 400 || adjusted < -500 {
        return Ok(ParsedFloat::Extreme {
            overflow: adjusted > 400,
            negative,
        });
    }
    let signed_exponent = if exponent_negative {
        -i128::from(exponent)
    } else {
        i128::from(exponent)
    };
    let shift = signed_exponent - i128::from(scale);
    let places = u64::try_from(shift.unsigned_abs()).map_err(|_| Stop::ValueLimit {
        limit: LimitKind::ScaleExpansion,
        bound: bounds.limits().scale_expansion,
        needed: Needed::Unrepresentable,
    })?;
    let power = Integer::power_of_ten(places, bounds, storage)?;
    let value = if shift >= 0 {
        let scaled = multiply(&coefficient, &power, ctx)?;
        rational(&scaled, &Integer::one(), ctx)?
    } else {
        rational(&coefficient, &power, ctx)?
    };
    Ok(ParsedFloat::Finite(value, false))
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
    use super::*;
    use filament_exact::{
        admit_text, Cancel, RoundingMode, SemanticStop, StorageClass, TextPayload, TextProfile,
        TextType, ValueLimits,
    };
    use ix_trace_rs::trace;

    #[test]
    fn exponent_cancellation_precedes_extreme_classification() {
        assert_eq!(adjusted_exponent(1, 100_000_001, false, 100_000_001), 0);
    }

    #[test]
    #[trace("FSpec-FR-478-AC-13")]
    fn malformed_conversion_carries_the_index_in_the_scanned_spelling() {
        let bounds = Bounds::new(
            ValueLimits {
                integer_bits: 64,
                decimal_digits: 32,
                scale_expansion: 32,
                text_input_bytes: 32,
                text_scalars: 8,
                normalized_scalars: 8,
                unit_edges: 0,
                value_occurrences: 8,
            },
            Cancel::new(),
        );
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 16);
        let text_type = TextType::new(0, 8, TextProfile::Nfkc).unwrap();
        let target = ValueType::Float(FloatType::new(
            IeeeWidth::Binary64,
            RoundingMode::NearestEven,
        ));
        for (input, normalized, scalar_index) in
            [("５e", true, 2), ("５e", false, 0), ("⑩e!", true, 3)]
        {
            let value = if normalized {
                let payload = TextPayload::construct(input, None, &bounds, &storage).unwrap();
                Value::Text(
                    admit_text(&payload, &text_type, &bounds, &storage)
                        .completed()
                        .unwrap(),
                )
            } else {
                Value::string(input, &bounds, &storage).unwrap()
            };
            assert!(matches!(
                convert(None, &target, &value, &bounds, &storage),
                Err(Stop::Semantic(SemanticStop::Undefined(Undefined::MalformedNumber {
                    scalar_index: actual,
                }))) if actual == scalar_index
            ));
        }
    }
}
