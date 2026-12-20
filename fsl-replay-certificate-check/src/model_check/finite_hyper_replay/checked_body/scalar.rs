// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned scalar operation dispatch over the route's execution context.

use ix_trace_rs::implements;

use super::bare_cursor::Cursor;
use super::bare_cursor::World;
use super::hyper::Stack;
use super::stop::membership_stop;
use filament_checked::node::{Arithmetic, IntegerDivisionOperator, NodeKind};
use filament_eval::Exec;
use filament_exact::modulo as integer_modulo;
use filament_exact::StorageBox;
use filament_exact::{
    compare_ieee, evaluate_decimal, evaluate_ieee, evaluate_integer_arithmetic,
    evaluate_rational_arithmetic, ArithmeticOperator, Decimal, DecimalOperation, DecimalType,
    DivisionMember, IeeeComparison, IeeeFlags, IeeeOperation, Integer, IntegerArithmetic,
    IntegerDomain, IntegerInterval, Quantity, Rational, RationalArithmetic, Refusal, Undefined,
    Value, ValueType,
};
use filament_semantic_value::loss::{LocatedLoss, ValueLoss};
use filament_semantic_value::quantity::{evaluate_quantity_unit, QuantityOperation, UnitScope};
use filament_semantic_value::semantic_node::IDENTITY_LIMITS;
use fsl_eval::value::stop::{into_stop as outcome_into_stop, refused, undefined};
use fsl_semantics::value::divide as integer_divide;

use super::stop::{fault as invariant, Halt};

pub(super) struct Scalar<'a, 'run> {
    pub(super) scope: World<'a>,
    pub(super) units: &'run mut UnitScope<'a>,
    pub(super) stack: Stack<'a, 'run>,
    pub(super) losses: &'run mut Vec<LocatedLoss>,
    pub(super) exec: &'run Exec<'run>,
}

fn unresolved_unit() -> Halt {
    invariant("quantity-unit-unresolved-past-admission")
}

impl<'a> Scalar<'a, '_> {
    /// Classify scalar operations without assigning any outcome to other
    /// operation families. The complete body driver dispatches those families.
    #[implements("FR-049-AC-3", "FR-049-AC-6")]
    pub(super) fn apply<C: Cursor<'a>>(
        &mut self,
        node: C,
        division_domain: Option<IntegerInterval>,
    ) -> Result<Option<Value>, Halt> {
        let value = match node.kind() {
            NodeKind::Coerce(_, target) => {
                let value = self.pop_integer()?;
                let (bounds, storage) = (self.exec.bounds(), self.exec.builder());
                if !target
                    .try_contains_bounded(&value, bounds.limits().integer_bits, bounds.cancel())
                    .map_err(membership_stop)?
                {
                    return Err(refused(Refusal::IntegerOutOfDomain {
                        target: StorageBox::admitted(
                            target.checked_copy(bounds, storage)?,
                            bounds,
                            storage,
                        )?,
                    })
                    .into());
                }
                Value::Integer(value)
            }
            NodeKind::Arithmetic(operator, _, _) => {
                let right = self.pop_integer()?;
                let left = self.pop_integer()?;
                let operation = match operator {
                    Arithmetic::Add => IntegerArithmetic::Add(&left, &right),
                    Arithmetic::Subtract => IntegerArithmetic::Subtract(&left, &right),
                    Arithmetic::Multiply => IntegerArithmetic::Multiply(&left, &right),
                };
                Value::Integer(outcome_into_stop(evaluate_integer_arithmetic(
                    operation,
                    None,
                    self.exec.bounds(),
                    self.exec.builder(),
                ))?)
            }
            NodeKind::IntegerDivision {
                operator,
                selection,
                ..
            } => {
                let right = self.pop_integer()?;
                let left = self.pop_integer()?;
                let outcome = match operator {
                    IntegerDivisionOperator::Div | IntegerDivisionOperator::Rem => {
                        let selection = selection
                            .as_ref()
                            .ok_or_else(|| invariant("integer-division-selection-missing"))?;
                        let member = match operator {
                            IntegerDivisionOperator::Div => DivisionMember::Quotient,
                            IntegerDivisionOperator::Rem => DivisionMember::Remainder,
                            IntegerDivisionOperator::Mod => {
                                return Err(invariant("integer-division-member-mismatch"));
                            }
                        };
                        integer_divide(
                            selection,
                            member,
                            &left,
                            &right,
                            &division_domain
                                .as_ref()
                                .map(|domain| {
                                    domain.checked_copy(self.exec.bounds(), self.exec.builder())
                                })
                                .transpose()?
                                .map_or(IntegerDomain::Mathematical, IntegerDomain::Bounded),
                            self.exec.bounds(),
                            self.exec.builder(),
                        )
                    }
                    IntegerDivisionOperator::Mod => integer_modulo(
                        &left,
                        &right,
                        &division_domain
                            .as_ref()
                            .map(|domain| {
                                domain.checked_copy(self.exec.bounds(), self.exec.builder())
                            })
                            .transpose()?
                            .map_or(IntegerDomain::Mathematical, IntegerDomain::Bounded),
                        self.exec.bounds(),
                        self.exec.builder(),
                    ),
                };
                Value::Integer(outcome_into_stop(outcome)?)
            }
            NodeKind::Negate(_) => match node.value_type() {
                ValueType::Integer | ValueType::Int(_) => {
                    let operand = self.pop_integer()?;
                    Value::Integer(outcome_into_stop(evaluate_integer_arithmetic(
                        IntegerArithmetic::Negate(&operand),
                        None,
                        self.exec.bounds(),
                        self.exec.builder(),
                    ))?)
                }
                ValueType::Float(float) => {
                    let Value::Float(operand) = self.pop()? else {
                        return Err(invariant("ieee-float-value-expected"));
                    };
                    if !self.scope.has_ieee_profile() {
                        return Err(invariant("ieee-profile-unresolved"));
                    }
                    let result = outcome_into_stop(
                        evaluate_ieee(
                            IeeeOperation::Negate(operand),
                            float.rounding(),
                            self.exec.bounds(),
                            self.exec.builder(),
                        )
                        .map_err(|_| invariant("ieee-operation-rejected"))?,
                    )?;
                    if result.flags() != IeeeFlags::EMPTY {
                        self.record(node, ValueLoss::IeeeFlags(result.flags()))?;
                    }
                    Value::Float(result.value())
                }
                ValueType::Boolean
                | ValueType::Rational(_)
                | ValueType::Decimal(_)
                | ValueType::Quantity(_)
                | ValueType::CarriedQuantity(_)
                | ValueType::Text(_)
                | ValueType::String
                | ValueType::Bytes
                | ValueType::JsonObject
                | ValueType::Uuid
                | ValueType::Timestamp
                | ValueType::Enum(_)
                | ValueType::Option(_)
                | ValueType::Composite(_)
                | ValueType::Collection(_)
                | ValueType::Map(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::ClockReference
                | ValueType::Reference(_)
                | ValueType::Population(_) => return Err(invariant("numeric-value-expected")),
            },
            NodeKind::Divide { domain, .. } => {
                let right = self.pop_integer()?;
                let left = self.pop_integer()?;
                let (bounds, storage) = (self.exec.bounds(), self.exec.builder());
                let right = Rational::from_parts(&right, &Integer::one(), bounds, storage)?;
                let left = Rational::from_parts(&left, &Integer::one(), bounds, storage)?;
                Value::Rational(outcome_into_stop(evaluate_rational_arithmetic(
                    RationalArithmetic::Divide(&left, &right),
                    Some(domain),
                    self.exec.bounds(),
                    self.exec.builder(),
                ))?)
            }
            NodeKind::Rational {
                operator, domain, ..
            } => {
                let right = self.pop_rational()?;
                let left = self.pop_rational()?;
                let operation = match operator {
                    ArithmeticOperator::Add => RationalArithmetic::Add(&left, &right),
                    ArithmeticOperator::Subtract => RationalArithmetic::Subtract(&left, &right),
                    ArithmeticOperator::Multiply => RationalArithmetic::Multiply(&left, &right),
                    ArithmeticOperator::Divide => RationalArithmetic::Divide(&left, &right),
                };
                Value::Rational(outcome_into_stop(evaluate_rational_arithmetic(
                    operation,
                    Some(domain),
                    self.exec.bounds(),
                    self.exec.builder(),
                ))?)
            }
            NodeKind::RationalNegate(_, domain) => {
                let operand = self.pop_rational()?;
                Value::Rational(outcome_into_stop(evaluate_rational_arithmetic(
                    RationalArithmetic::Negate(&operand),
                    Some(domain),
                    self.exec.bounds(),
                    self.exec.builder(),
                ))?)
            }
            NodeKind::Decimal {
                operator, target, ..
            } => {
                let right = self.pop_decimal()?;
                let left = self.pop_decimal()?;
                let operation = match operator {
                    ArithmeticOperator::Add => DecimalOperation::Add(&left, &right),
                    ArithmeticOperator::Subtract => DecimalOperation::Subtract(&left, &right),
                    ArithmeticOperator::Multiply => DecimalOperation::Multiply(&left, &right),
                    ArithmeticOperator::Divide => DecimalOperation::Divide(&left, &right),
                };
                self.decimal(node, operation, target)?
            }
            NodeKind::DecimalNegate(_, target) => {
                let operand = self.pop_decimal()?;
                self.decimal(node, DecimalOperation::Negate(&operand), target)?
            }
            // Not the FR-063 seam: the inner match below is over `Value`
            // (checking already fixed which two variants a `ConvertDecimal`
            // operand can be), not `NodeKind`, so its fallback is a genuine
            // invariant check, not an escape hatch over the seam's own enum.
            #[allow(clippy::wildcard_enum_match_arm)]
            NodeKind::ConvertDecimal(_, target) => match self.pop()? {
                Value::Decimal(source) => {
                    self.decimal(node, DecimalOperation::Round(&source), target)?
                }
                Value::Rational(source) => {
                    let (bounds, storage) = (self.exec.bounds(), self.exec.builder());
                    let numerator = source.numerator().checked_copy(bounds, storage)?;
                    let denominator = source.denominator().checked_copy(bounds, storage)?;
                    let numerator = Decimal::from_coefficient(numerator, 0, bounds, storage)?;
                    let denominator = Decimal::from_coefficient(denominator, 0, bounds, storage)?;
                    self.decimal(
                        node,
                        DecimalOperation::Divide(&numerator, &denominator),
                        target,
                    )?
                }
                _ => return Err(invariant("decimal-conversion-operand-invalid")),
            },
            NodeKind::Ieee(operator, rounding, _, _) => {
                let (Value::Float(right), Value::Float(left)) = (self.pop()?, self.pop()?) else {
                    return Err(invariant("ieee-float-value-expected"));
                };
                let operation = match operator {
                    ArithmeticOperator::Add => IeeeOperation::Add(left, right),
                    ArithmeticOperator::Subtract => IeeeOperation::Subtract(left, right),
                    ArithmeticOperator::Multiply => IeeeOperation::Multiply(left, right),
                    ArithmeticOperator::Divide => IeeeOperation::Divide(left, right),
                };
                if !self.scope.has_ieee_profile() {
                    return Err(invariant("ieee-profile-unresolved"));
                }
                let result = outcome_into_stop(
                    evaluate_ieee(
                        operation,
                        *rounding,
                        self.exec.bounds(),
                        self.exec.builder(),
                    )
                    .map_err(|_| invariant("ieee-operation-rejected"))?,
                )?;
                if result.flags() != IeeeFlags::EMPTY {
                    self.record(node, ValueLoss::IeeeFlags(result.flags()))?;
                }
                Value::Float(result.value())
            }
            NodeKind::IeeeSquareRoot(rounding, _) => {
                let Value::Float(operand) = self.pop()? else {
                    return Err(invariant("ieee-float-value-expected"));
                };
                if !self.scope.has_ieee_profile() {
                    return Err(invariant("ieee-profile-unresolved"));
                }
                let result = outcome_into_stop(
                    evaluate_ieee(
                        IeeeOperation::SquareRoot(operand),
                        *rounding,
                        self.exec.bounds(),
                        self.exec.builder(),
                    )
                    .map_err(|_| invariant("ieee-operation-rejected"))?,
                )?;
                if result.flags() != IeeeFlags::EMPTY {
                    self.record(node, ValueLoss::IeeeFlags(result.flags()))?;
                }
                Value::Float(result.value())
            }
            NodeKind::IeeeFloat32Fma(rounding, ..) | NodeKind::IeeeFloat64Fma(rounding, ..) => {
                let (Value::Float(addend), Value::Float(right), Value::Float(left)) =
                    (self.pop()?, self.pop()?, self.pop()?)
                else {
                    return Err(invariant("ieee-float-value-expected"));
                };
                if !self.scope.has_ieee_profile() {
                    return Err(invariant("ieee-profile-unresolved"));
                }
                let result = outcome_into_stop(
                    evaluate_ieee(
                        IeeeOperation::FusedMultiplyAdd(left, right, addend),
                        *rounding,
                        self.exec.bounds(),
                        self.exec.builder(),
                    )
                    .map_err(|_| invariant("ieee-operation-rejected"))?,
                )?;
                if result.flags() != IeeeFlags::EMPTY {
                    self.record(node, ValueLoss::IeeeFlags(result.flags()))?;
                }
                Value::Float(result.value())
            }
            NodeKind::IeeeTotalOrder(..) | NodeKind::IeeeBitIdentical(..) => {
                let comparison = if matches!(node.kind(), NodeKind::IeeeTotalOrder(..)) {
                    IeeeComparison::TotalOrder
                } else {
                    IeeeComparison::BitIdentical
                };
                let (Value::Float(right), Value::Float(left)) = (self.pop()?, self.pop()?) else {
                    return Err(invariant("ieee-float-value-expected"));
                };
                if !self.scope.has_ieee_profile() {
                    return Err(invariant("ieee-profile-unresolved"));
                }
                Value::Boolean(outcome_into_stop(
                    compare_ieee(
                        comparison,
                        left,
                        right,
                        self.exec.bounds(),
                        self.exec.builder(),
                    )
                    .map_err(|_| invariant("ieee-operation-rejected"))?,
                )?)
            }
            NodeKind::Quantity(operator, _, _) => {
                let (Value::Quantity(right), Value::Quantity(left)) = (self.pop()?, self.pop()?)
                else {
                    return Err(invariant("quantity-value-expected"));
                };
                let (Some(l), Some(r)) = (self.units.resolve(&left), self.units.resolve(&right))
                else {
                    return Err(unresolved_unit());
                };
                let operation = match operator {
                    ArithmeticOperator::Add => QuantityOperation::Add(l, r),
                    ArithmeticOperator::Subtract => QuantityOperation::Subtract(l, r),
                    ArithmeticOperator::Multiply => QuantityOperation::Multiply(l, r),
                    ArithmeticOperator::Divide => QuantityOperation::Divide(l, r),
                };
                let (quantity, unit) = outcome_into_stop(
                    evaluate_quantity_unit(
                        operation,
                        IDENTITY_LIMITS,
                        self.exec.bounds(),
                        self.exec.builder(),
                    )
                    .map_err(|_| invariant("quantity-operation-rejected"))?,
                )?;
                // A later operation reads this result's unit by its id; the
                // scope keeps one entry per distinct unit.
                self.units
                    .form(unit, self.exec.bounds(), self.exec.builder())
                    .map_err(Halt::Stop)?;
                Value::Quantity(quantity)
            }
            NodeKind::QuantityScale { .. } | NodeKind::QuantityScaleDiv { .. } => {
                let division = matches!(node.kind(), NodeKind::QuantityScaleDiv { .. });
                let factor = match self.pop()? {
                    Value::Integer(value) => Rational::from_parts(
                        &value,
                        &Integer::one(),
                        self.exec.bounds(),
                        self.exec.builder(),
                    )?,
                    Value::Rational(value) => value,
                    Value::Decimal(value) => value
                        .representation()
                        .to_rational(self.exec.bounds(), self.exec.builder())?,
                    Value::Boolean(_)
                    | Value::Float(_)
                    | Value::Quantity(_)
                    | Value::Text(_)
                    | Value::String(_)
                    | Value::Bytes(_)
                    | Value::JsonObject(_)
                    | Value::Uuid(_)
                    | Value::Timestamp(_)
                    | Value::Enum(_)
                    | Value::Population(_)
                    | Value::UnavailableSequenceOccurrence
                    | Value::Option(_)
                    | Value::Composite(_)
                    | Value::Union(_)
                    | Value::Collection(_)
                    | Value::ClockReference(_)
                    | Value::Map(_)
                    | Value::Reference(_) => {
                        return Err(invariant("quantity-scale-factor-expected"));
                    }
                };
                let Value::Quantity(quantity) = self.pop()? else {
                    return Err(invariant("quantity-scale-operand-expected"));
                };
                if self.units.resolve(&quantity).is_none() {
                    return Err(unresolved_unit());
                }
                if division && factor.numerator() == &filament_exact::Integer::zero() {
                    return Err(undefined(Undefined::DivisionByZero).into());
                }
                let operation = if division {
                    RationalArithmetic::Divide(quantity.magnitude(), &factor)
                } else {
                    RationalArithmetic::Multiply(quantity.magnitude(), &factor)
                };
                let magnitude = outcome_into_stop(evaluate_rational_arithmetic(
                    operation,
                    None,
                    self.exec.bounds(),
                    self.exec.builder(),
                ))?;
                Value::Quantity(Quantity::new(magnitude, quantity.unit().clone()))
            }
            NodeKind::QuantityNegate(_) => {
                let Value::Quantity(operand) = self.pop()? else {
                    return Err(invariant("quantity-negate-operand-expected"));
                };
                let Some(unit_operand) = self.units.resolve(&operand) else {
                    return Err(unresolved_unit());
                };
                let (quantity, unit) = outcome_into_stop(
                    evaluate_quantity_unit(
                        QuantityOperation::Negate(unit_operand),
                        IDENTITY_LIMITS,
                        self.exec.bounds(),
                        self.exec.builder(),
                    )
                    .map_err(|_| invariant("quantity-operation-rejected"))?,
                )?;
                self.units
                    .form(unit, self.exec.bounds(), self.exec.builder())
                    .map_err(Halt::Stop)?;
                Value::Quantity(quantity)
            }
            NodeKind::QuantityPower(_, _) => {
                let (Value::Integer(exponent), Value::Quantity(base)) = (self.pop()?, self.pop()?)
                else {
                    return Err(invariant("quantity-power-operands-expected"));
                };
                let Some(unit_base) = self.units.resolve(&base) else {
                    return Err(unresolved_unit());
                };
                let (quantity, unit) = outcome_into_stop(
                    evaluate_quantity_unit(
                        QuantityOperation::Power(unit_base, &exponent),
                        IDENTITY_LIMITS,
                        self.exec.bounds(),
                        self.exec.builder(),
                    )
                    .map_err(|_| invariant("quantity-operation-rejected"))?,
                )?;
                self.units
                    .form(unit, self.exec.bounds(), self.exec.builder())
                    .map_err(Halt::Stop)?;
                Value::Quantity(quantity)
            }

            _ => return Ok(None),
        };
        Ok(Some(value))
    }

    fn pop(&mut self) -> Result<Value, Halt> {
        self.stack.pop()
    }

    fn pop_integer(&mut self) -> Result<Integer, Halt> {
        match self.pop()? {
            Value::Integer(value) => Ok(value),
            _ => Err(invariant("integer-value-expected")),
        }
    }

    fn pop_rational(&mut self) -> Result<Rational, Halt> {
        match self.pop()? {
            Value::Rational(value) => Ok(value),
            _ => Err(invariant("rational-value-expected")),
        }
    }

    fn pop_decimal(&mut self) -> Result<Decimal, Halt> {
        match self.pop()? {
            Value::Decimal(value) => Ok(value),
            _ => Err(invariant("decimal-value-expected")),
        }
    }

    fn record<C: Cursor<'a>>(&mut self, node: C, loss: ValueLoss) -> Result<(), Halt> {
        if let Some(location) = node.location() {
            self.losses.push(LocatedLoss {
                location: location.clone(),
                loss,
            });
        }
        Ok(())
    }

    fn decimal<C: Cursor<'a>>(
        &mut self,
        node: C,
        operation: DecimalOperation<'_>,
        target: &DecimalType,
    ) -> Result<Value, Halt> {
        let result = outcome_into_stop(evaluate_decimal(
            operation,
            target,
            self.exec.bounds(),
            self.exec.builder(),
        ))?;
        let (bounds, storage) = (self.exec.bounds(), self.exec.builder());
        if let Some(loss) = result.loss() {
            self.record(
                node,
                ValueLoss::Decimal(loss.checked_copy(bounds, storage)?),
            )?;
        }
        Ok(Value::Decimal(
            result.value().checked_copy(bounds, storage)?,
        ))
    }
}
