// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deep-input helpers of the hybrid replay tests (FR-356-AC-5, TC-902): a
//! walk of a deeply nested term must finish on a small thread stack.

use super::counterexample::TermLocus;
use super::expand::Exp;
use filament_exact::Rational;
use fsl_semantics::check::{ArithmeticOp, LogicOp};

/// A nesting depth at which a recursive walk overflows the stack below.
pub(crate) const DEPTH: usize = 100_000;

/// The stack TC-902 runs the walks on.
pub(crate) const SMALL_STACK: usize = 512 * 1024;

/// A stack far below [`SMALL_STACK`], for walks whose depth the test cannot
/// raise to 100,000 because its cost grows faster than its depth: a
/// recursive version overflows it at the depth the test does reach.
pub(crate) const TIGHT_STACK: usize = 48 * 1024;

/// Run `test` on a thread with `stack` bytes of stack.
pub(crate) fn on_stack(stack: usize, test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(stack)
        .spawn(test)
        .expect("the thread starts")
        .join()
        .expect("the walk does not overflow the stack");
}

/// Run `test` on a thread with a [`SMALL_STACK`]; a stack overflow aborts the
/// test process, and a panic fails the test.
pub(crate) fn on_small_stack(test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(test)
        .expect("the thread starts")
        .join()
        .expect("the walk does not overflow the stack");
}

pub(crate) fn number(value: i64) -> Exp {
    Exp::Number(Rational::from_integer(value.into()))
}

/// `-(-(... 1))`, `depth` negations deep.
pub(crate) fn negate_chain(depth: usize) -> Exp {
    let mut exp = number(1);
    for _ in 0..depth {
        exp = Exp::Negate(Box::new(exp));
    }
    exp
}

/// `((1 + 1) + 1) + ...`, `depth` additions deep on the left.
pub(crate) fn sum_chain(depth: usize) -> Exp {
    let mut exp = number(1);
    for _ in 0..depth {
        exp = Exp::Arithmetic(
            ArithmeticOp::Add,
            Box::new(exp),
            Box::new(number(1)),
            TermLocus::default(),
        );
    }
    exp
}

/// `((true and true) and true) ...`, `depth` conjunctions deep on the left.
pub(crate) fn and_chain(depth: usize) -> Exp {
    let mut exp = Exp::Boolean(true);
    for _ in 0..depth {
        exp = Exp::Logic(LogicOp::And, Box::new(exp), Box::new(Exp::Boolean(true)));
    }
    exp
}

/// `not not ... atom 0`, `depth` negations deep.
pub(super) fn not_chain(depth: usize) -> super::exact::Formula {
    use super::exact::Formula;
    let mut formula = Formula::Atom(0);
    for _ in 0..depth {
        formula = Formula::Not(Box::new(formula));
    }
    formula
}

/// `once[0,1] once[0,1] ... atom 0` (`past`) or `eventually[0,1] ...`, `depth`
/// operators deep.
pub(super) fn unary_chain(depth: usize, past: bool) -> super::exact::Formula {
    use super::exact::Formula;
    use super::signal::Window;
    let one = Rational::from_integer(1_i64.into());
    let mut formula = Formula::Atom(0);
    for _ in 0..depth {
        formula = Formula::Unary {
            window: Window {
                lower: Rational::from_integer(0_i64.into()),
                lower_open: false,
                upper: Some(one.clone()),
                upper_open: false,
            },
            past,
            universal: false,
            operand: Box::new(formula),
        };
    }
    formula
}
