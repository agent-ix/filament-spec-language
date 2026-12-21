// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rational operation selection after evaluation of the child expressions.
use super::{
    evaluate_rational_arithmetic, ArithmeticOperator, Halt, Integer, Machine, NodeSource, Rational,
    RationalArithmetic, Stop,
};
use crate::value::stop::into_stop;
use filament_exact::{Bounds, StorageBudget};

pub(super) trait Operands {
    type Error: From<Stop>;

    fn integer(&mut self) -> Result<Integer, Self::Error>;
    fn rational(&mut self) -> Result<Rational, Self::Error>;
    /// The value limits and the storage kernel operations reserve from.
    fn limits(&self) -> (&Bounds, &StorageBudget);
}

impl<'a, N: NodeSource<'a>> Operands for Machine<'a, '_, '_, N> {
    type Error = Halt;

    fn integer(&mut self) -> Result<Integer, Halt> {
        self.pop_integer()
    }

    fn rational(&mut self) -> Result<Rational, Halt> {
        self.pop_rational()
    }

    fn limits(&self) -> (&Bounds, &StorageBudget) {
        (self.ctx.bounds(), self.ctx.builder())
    }
}

pub(super) enum Operation {
    PromoteDivide,
    Binary(ArithmeticOperator),
    Negate,
}

/// The rational `integer / 1`.
fn promote(
    integer: &Integer,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<Rational, Stop> {
    Rational::from_parts(integer, &Integer::one(), bounds, storage)
}

pub(super) fn apply<S: Operands>(
    kind: Operation,
    domain: &filament_exact::RationalDomain,
    operands: &mut S,
) -> Result<Rational, S::Error> {
    let (left, right);
    let operation = match kind {
        Operation::PromoteDivide => {
            right = promote(&operands.integer()?, operands.limits())?;
            left = promote(&operands.integer()?, operands.limits())?;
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
    let (bounds, storage) = operands.limits();
    into_stop(evaluate_rational_arithmetic(
        operation,
        Some(domain),
        bounds,
        storage,
    ))
    .map_err(Into::into)
}
