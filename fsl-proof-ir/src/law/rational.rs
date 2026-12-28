// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rational applications over the original checked operands and result domain.

use filament_exact::{
    evaluate_rational_arithmetic, order_numbers, Bounds, Integer, OrderedOperands,
    OrderingOperator, Outcome, Rational, RationalArithmetic, Stop, StorageBudget, Value, ValueType,
};
use ix_trace_rs::implements;

use super::OperationId;

#[derive(Clone, Copy)]
pub(crate) enum RationalApplication {
    Negate,
    Add,
    Subtract,
    Multiply,
    Divide,
    Order(OrderingOperator),
}

impl RationalApplication {
    #[implements("FSpec-FR-840-AC-1")]
    pub(super) fn from_operation(operation: OperationId) -> Option<Self> {
        Some(match operation {
            OperationId::RationalNegate => Self::Negate,
            OperationId::RationalAdd => Self::Add,
            OperationId::RationalSub => Self::Subtract,
            OperationId::RationalMul => Self::Multiply,
            OperationId::RationalDiv => Self::Divide,
            OperationId::RationalLt => Self::Order(OrderingOperator::Less),
            OperationId::RationalLe => Self::Order(OrderingOperator::LessOrEqual),
            OperationId::RationalGt => Self::Order(OrderingOperator::Greater),
            OperationId::RationalGe => Self::Order(OrderingOperator::GreaterOrEqual),
            _ => return None,
        })
    }

    pub(super) fn admits<'a>(
        self,
        mut operands: impl ExactSizeIterator<Item = &'a ValueType>,
        target: &ValueType,
    ) -> bool {
        let result_matches = match self {
            Self::Order(_) => matches!(target, ValueType::Boolean),
            _ => matches!(target, ValueType::Rational(_)),
        };
        if !result_matches {
            return false;
        }
        if matches!(self, Self::Negate) {
            return operands.len() == 1 && matches!(operands.next(), Some(ValueType::Rational(_)));
        }
        if operands.len() != 2 {
            return false;
        }
        match (operands.next(), operands.next()) {
            (Some(ValueType::Rational(_)), Some(ValueType::Rational(_))) => true,
            (
                Some(ValueType::Integer | ValueType::Int(_)),
                Some(ValueType::Integer | ValueType::Int(_)),
            ) => matches!(self, Self::Divide),
            _ => false,
        }
    }

    #[implements("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
    pub(super) fn evaluate(
        self,
        operands: &[&Value],
        target: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Value>, Stop> {
        if let Self::Order(operator) = self {
            let ([Value::Rational(left), Value::Rational(right)], ValueType::Boolean) =
                (operands, target)
            else {
                return Ok(None);
            };
            return match order_numbers(
                operator,
                OrderedOperands::Rationals(left, right),
                bounds,
                storage,
            ) {
                Outcome::Completed(holds) => Ok(Some(Value::Boolean(holds))),
                Outcome::Stopped(stop) => Err(stop),
            };
        }
        let ValueType::Rational(domain) = target else {
            return Ok(None);
        };
        let (promoted_left, promoted_right);
        let operation = match (self, operands) {
            (Self::Negate, [Value::Rational(operand)]) => RationalArithmetic::Negate(operand),
            (Self::Add, [Value::Rational(left), Value::Rational(right)]) => {
                RationalArithmetic::Add(left, right)
            }
            (Self::Subtract, [Value::Rational(left), Value::Rational(right)]) => {
                RationalArithmetic::Subtract(left, right)
            }
            (Self::Multiply, [Value::Rational(left), Value::Rational(right)]) => {
                RationalArithmetic::Multiply(left, right)
            }
            (Self::Divide, [Value::Rational(left), Value::Rational(right)]) => {
                RationalArithmetic::Divide(left, right)
            }
            (Self::Divide, [Value::Integer(left), Value::Integer(right)]) => {
                // The native adapter promotes the popped right operand first.
                let one = Integer::one();
                promoted_right = Rational::from_parts(right, &one, bounds, storage)?;
                promoted_left = Rational::from_parts(left, &one, bounds, storage)?;
                RationalArithmetic::Divide(&promoted_left, &promoted_right)
            }
            _ => return Ok(None),
        };
        match evaluate_rational_arithmetic(operation, Some(domain), bounds, storage) {
            Outcome::Completed(value) => Ok(Some(Value::Rational(value))),
            Outcome::Stopped(stop) => Err(stop),
        }
    }
}
