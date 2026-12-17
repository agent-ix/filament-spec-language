// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rational operation selection after evaluation of the child expressions.
use super::{
    evaluate_rational_arithmetic, invariant, outcome_into_stop, ArithmeticOperator, Halt, Integer,
    Machine, Meter, NodeKind, NodeSource, Rational, RationalArithmetic, Value,
};

pub(super) trait Operands {
    fn integer(&mut self) -> Result<Integer, Halt>;
    fn rational(&mut self) -> Result<Rational, Halt>;
    fn meter(&mut self) -> &mut Meter;
}

impl<'a, N: NodeSource<'a>> Operands for Machine<'a, '_, N> {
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

pub(super) fn apply<C, L>(
    kind: &NodeKind<C, L>,
    operands: &mut impl Operands,
) -> Result<Rational, Halt> {
    let (left, right);
    let (operation, domain) = match kind {
        NodeKind::Divide { domain, .. } => {
            right = Rational::from_integer(operands.integer()?);
            left = Rational::from_integer(operands.integer()?);
            (RationalArithmetic::Divide(&left, &right), domain)
        }
        NodeKind::Rational {
            operator, domain, ..
        } => {
            right = operands.rational()?;
            left = operands.rational()?;
            let operation = match operator {
                ArithmeticOperator::Add => RationalArithmetic::Add(&left, &right),
                ArithmeticOperator::Subtract => RationalArithmetic::Subtract(&left, &right),
                ArithmeticOperator::Multiply => RationalArithmetic::Multiply(&left, &right),
                ArithmeticOperator::Divide => RationalArithmetic::Divide(&left, &right),
            };
            (operation, domain)
        }
        NodeKind::RationalNegate(_, domain) => {
            left = operands.rational()?;
            (RationalArithmetic::Negate(&left), domain)
        }
        _ => return Err(invariant("rational-operation-expected")),
    };
    outcome_into_stop(evaluate_rational_arithmetic(
        operation,
        Some(domain),
        operands.meter(),
    ))
    .map_err(Into::into)
}
