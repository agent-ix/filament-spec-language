// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rational operation selection after evaluation of the child expressions.
use super::{
    evaluate_rational_arithmetic, invariant, outcome_into_stop, ArithmeticOperator, Halt, Integer,
    Machine, Meter, NodeSource, Rational, RationalArithmetic, Stop, Value,
};

pub(super) trait Operands {
    type Error: From<Stop>;

    fn integer(&mut self) -> Result<Integer, Self::Error>;
    fn rational(&mut self) -> Result<Rational, Self::Error>;
    fn meter(&mut self) -> &mut Meter;
}

impl<'a, N: NodeSource<'a>> Operands for Machine<'a, '_, N> {
    type Error = Halt;

    fn integer(&mut self) -> Result<Integer, Halt> {
        self.pop_integer()
    }

    fn rational(&mut self) -> Result<Rational, Halt> {
        match self.pop()? {
            Value::Rational(value) => Ok(value),
            _ => Err(invariant("rational-value-expected")),
        }
    }

    fn meter(&mut self) -> &mut Meter {
        self.meter
    }
}

pub(super) enum Operation {
    PromoteDivide,
    Binary(ArithmeticOperator),
    Negate,
}

pub(super) fn apply<S: Operands>(
    kind: Operation,
    domain: &filament_exact::RationalDomain,
    operands: &mut S,
) -> Result<Rational, S::Error> {
    let (left, right);
    let operation = match kind {
        Operation::PromoteDivide => {
            right = Rational::from_integer(operands.integer()?);
            left = Rational::from_integer(operands.integer()?);
            RationalArithmetic::Divide(&left, &right)
        }
        Operation::Binary(operator) => {
            right = operands.rational()?;
            left = operands.rational()?;
            match operator {
                ArithmeticOperator::Add => RationalArithmetic::Add(&left, &right),
                ArithmeticOperator::Subtract => RationalArithmetic::Subtract(&left, &right),
                ArithmeticOperator::Multiply => RationalArithmetic::Multiply(&left, &right),
                ArithmeticOperator::Divide => RationalArithmetic::Divide(&left, &right),
            }
        }
        Operation::Negate => {
            left = operands.rational()?;
            RationalArithmetic::Negate(&left)
        }
    };
    outcome_into_stop(evaluate_rational_arithmetic(
        operation,
        Some(domain),
        operands.meter(),
    ))
    .map_err(Into::into)
}
