// SPDX-License-Identifier: AGPL-3.0-or-later
//! Decimal applications through the original rounded result and loss owner.

use filament_exact::{
    evaluate_decimal, order_numbers, Bounds, Decimal, DecimalOperation, Integer, OrderedOperands,
    OrderingOperator, Outcome, RoundingMode, Stop, StorageBudget, Value, ValueType,
};
use ix_trace_rs::implements;

use super::{CatalogLaw, OperationId, ScalarEvaluation, ScalarObservation};

#[derive(Clone, Copy)]
pub(crate) enum DecimalBinary {
    Add,
    Subtract,
    Multiply,
    Divide,
}

#[derive(Clone, Copy)]
pub(crate) enum DecimalApplication {
    Negate,
    Binary(DecimalBinary, RoundingMode),
    Round(RoundingMode),
    Order(OrderingOperator),
}

impl DecimalApplication {
    #[implements("FSpec-FR-840-AC-1")]
    pub(super) fn from_checked(law: &CatalogLaw<'_>) -> Option<Self> {
        let binary = match law.operation() {
            OperationId::DecimalNegate => return Some(Self::Negate),
            OperationId::DecimalAdd => DecimalBinary::Add,
            OperationId::DecimalSub => DecimalBinary::Subtract,
            OperationId::DecimalMul => DecimalBinary::Multiply,
            OperationId::DecimalDiv => DecimalBinary::Divide,
            OperationId::DecimalLt => return Some(Self::Order(OrderingOperator::Less)),
            OperationId::DecimalLe => return Some(Self::Order(OrderingOperator::LessOrEqual)),
            OperationId::DecimalGt => return Some(Self::Order(OrderingOperator::Greater)),
            OperationId::DecimalGe => return Some(Self::Order(OrderingOperator::GreaterOrEqual)),
            OperationId::NumericConvertRounding => return law.rounding_mode().map(Self::Round),
            _ => return None,
        };
        Some(Self::Binary(binary, law.rounding_mode()?))
    }

    pub(super) fn admits<'a>(
        self,
        mut operands: impl ExactSizeIterator<Item = &'a ValueType>,
        target: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        if matches!(self, Self::Order(_)) {
            return Ok(matches!(target, ValueType::Boolean)
                && operands.len() == 2
                && operands.all(|operand| matches!(operand, ValueType::Decimal(_))));
        }
        let ValueType::Decimal(decimal) = target else {
            return Ok(false);
        };
        Ok(match self {
            Self::Negate => {
                operands.len() == 1 && matches!(operands.next(), Some(ValueType::Decimal(_)))
            }
            Self::Binary(_, mode) if operands.len() == 2 && decimal.rounding() == mode => {
                let left = operands.next().expect("binary has two operands");
                let right = operands.next().expect("binary has two operands");
                left.try_eq_bounded(target, bounds, storage)?
                    && right.try_eq_bounded(target, bounds, storage)?
            }
            Self::Round(mode) if operands.len() == 1 && decimal.rounding() == mode => {
                match operands.next() {
                    Some(ValueType::Decimal(source)) => source.max_scale() > decimal.max_scale(),
                    Some(ValueType::Rational(source)) => {
                        source.denominator().upper() > &Integer::one()
                    }
                    _ => false,
                }
            }
            _ => false,
        })
    }

    #[implements("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
    pub(super) fn evaluate(
        self,
        operands: &[&Value],
        target: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ScalarEvaluation>, Stop> {
        if let Self::Order(operator) = self {
            let ([Value::Decimal(left), Value::Decimal(right)], ValueType::Boolean) =
                (operands, target)
            else {
                return Ok(None);
            };
            return match order_numbers(
                operator,
                OrderedOperands::Decimals(left, right),
                bounds,
                storage,
            ) {
                Outcome::Completed(holds) => {
                    Ok(Some(ScalarEvaluation::Value(Value::Boolean(holds), None)))
                }
                Outcome::Stopped(stop) => Err(stop),
            };
        }
        let ValueType::Decimal(target) = target else {
            return Ok(None);
        };
        let (numerator, denominator);
        let operation = match (self, operands) {
            (Self::Negate, [Value::Decimal(operand)]) => DecimalOperation::Negate(operand),
            (Self::Binary(binary, mode), [Value::Decimal(left), Value::Decimal(right)])
                if mode == target.rounding() =>
            {
                match binary {
                    DecimalBinary::Add => DecimalOperation::Add(left, right),
                    DecimalBinary::Subtract => DecimalOperation::Subtract(left, right),
                    DecimalBinary::Multiply => DecimalOperation::Multiply(left, right),
                    DecimalBinary::Divide => DecimalOperation::Divide(left, right),
                }
            }
            (Self::Round(mode), [Value::Decimal(source)]) if mode == target.rounding() => {
                DecimalOperation::Round(source)
            }
            (Self::Round(mode), [Value::Rational(source)]) if mode == target.rounding() => {
                // The native ConvertDecimal path uses Decimal division on the exact parts.
                let n = source.numerator().checked_copy(bounds, storage)?;
                let d = source.denominator().checked_copy(bounds, storage)?;
                numerator = Decimal::from_coefficient(n, 0, bounds, storage)?;
                denominator = Decimal::from_coefficient(d, 0, bounds, storage)?;
                DecimalOperation::Divide(&numerator, &denominator)
            }
            _ => return Ok(None),
        };
        match evaluate_decimal(operation, target, bounds, storage) {
            Outcome::Completed(result) => {
                let (value, loss) = result.into_parts();
                Ok(Some(ScalarEvaluation::Value(
                    Value::Decimal(value),
                    loss.map(ScalarObservation::DecimalLoss),
                )))
            }
            Outcome::Stopped(stop) => Err(stop),
        }
    }
}
