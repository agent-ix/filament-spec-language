// SPDX-License-Identifier: AGPL-3.0-or-later
//! The operation after child evaluation, up to the Exact call and back.
use super::super::{
    rational::{apply, Operands, Operation},
    refused, undefined, SemanticStop, Stop,
};
use super::{bounds, context, storage};
use filament_exact::{
    kani_decimal::coefficient, ArithmeticOperator, Bounds, Integer, IntegerInterval, Outcome,
    Rational, RationalArithmetic, RationalDomain, Refusal, StorageBox, StorageBudget, Undefined,
};
use ix_trace_rs::trace;
use std::{cell::Cell, mem::ManuallyDrop};

type Pair = (i128, i128);

struct Stack {
    left: Pair,
    right: Pair,
    remaining: u8,
    integers: bool,
    bounds: &'static Bounds,
    storage: StorageBudget,
}

impl Stack {
    fn pop(&mut self) -> Pair {
        self.remaining -= 1;
        if self.remaining == 0 {
            self.left
        } else {
            self.right
        }
    }
}

impl Operands for Stack {
    type Error = Stop;

    fn integer(&mut self) -> Result<Integer, Stop> {
        assert!(self.integers);
        Ok(self.pop().0.into())
    }
    fn rational(&mut self) -> Result<Rational, Stop> {
        assert!(!self.integers);
        let (n, d) = self.pop();
        Ok(Rational::kani_positive_pair(n, d))
    }
    fn limits(&self) -> (&Bounds, &StorageBudget) {
        (self.bounds, &self.storage)
    }
}

#[derive(Clone, Copy)]
struct Call {
    op: Option<ArithmeticOperator>,
    left: Pair,
    right: Pair,
    bounds: *const Bounds,
    domain: *const RationalDomain,
    answer: Pair,
    reply: u8,
}

thread_local! {
    static EXPECTED: Cell<Option<Call>> = const { Cell::new(None) };
}

fn pair(r: &Rational) -> Pair {
    (
        coefficient(r.numerator()).unwrap(),
        coefficient(r.denominator()).unwrap(),
    )
}

fn observe(
    op: RationalArithmetic<'_>,
    domain: Option<&RationalDomain>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Outcome<Rational> {
    let call = EXPECTED.take().unwrap();
    assert!(std::ptr::eq(call.bounds, bounds));
    let target = domain.unwrap();
    assert!(std::ptr::eq(call.domain, target));
    use ArithmeticOperator as A;
    use RationalArithmetic as R;
    let (actual, l, r) = match op {
        R::Add(l, r) => (Some(A::Add), l, Some(r)),
        R::Subtract(l, r) => (Some(A::Subtract), l, Some(r)),
        R::Multiply(l, r) => (Some(A::Multiply), l, Some(r)),
        R::Divide(l, r) => (Some(A::Divide), l, Some(r)),
        R::Negate(l) => (None, l, None),
    };
    assert!(call.op == actual && pair(l) == call.left);
    if let Some(r) = r {
        assert!(pair(r) == call.right);
    }
    match call.reply {
        0 => Outcome::Completed(Rational::kani_positive_pair(call.answer.0, call.answer.1)),
        1 => Outcome::Stopped(refused(Refusal::RationalOutOfDomain {
            target: StorageBox::admitted(
                target
                    .checked_copy(bounds, storage)
                    .expect("the proof's storage is unlimited"),
                bounds,
                storage,
            )
            .expect("the proof's storage is unlimited"),
        })),
        _ => Outcome::Stopped(undefined(Undefined::DivisionByZero)),
    }
}

fn input(integer: bool) -> Pair {
    let n: i64 = kani::any();
    let d: i64 = if integer { 1 } else { kani::any() };
    kani::assume(d > 0);
    (n.into(), d.into())
}

fn check(op: Option<ArithmeticOperator>, integers: bool) -> bool {
    let [a, b, c, d]: [i128; 4] = kani::any();
    kani::assume(a <= b && c > 0 && c <= d);
    let proof_bounds = bounds();
    let proof_storage = storage();
    let domain = RationalDomain::construct(
        IntegerInterval::construct(a.into(), b.into(), proof_bounds, &proof_storage).unwrap(),
        IntegerInterval::construct(c.into(), d.into(), proof_bounds, &proof_storage).unwrap(),
        proof_bounds,
        &proof_storage,
    )
    .unwrap();
    let domain = ManuallyDrop::new(domain);
    let kind = match op {
        None => Operation::Negate,
        Some(_) if integers => Operation::PromoteDivide,
        Some(operator) => Operation::Binary(operator),
    };
    let mut stack = ManuallyDrop::new(Stack {
        left: input(integers),
        right: input(integers),
        integers,
        remaining: if op.is_some() { 2 } else { 1 },
        bounds: proof_bounds,
        storage: proof_storage,
    });
    let answer: Pair = kani::any();
    kani::assume(answer.1 > 0);
    // Overapproximate the Exact reply even for operators which cannot
    // divide by zero. Only count covers for reachable response kinds.
    let reply: u8 = kani::any();
    kani::assume(reply <= 2);
    EXPECTED.set(Some(Call {
        op,
        left: stack.left,
        right: stack.right,
        bounds: proof_bounds,
        domain: &*domain,
        answer,
        reply,
    }));
    let result = ManuallyDrop::new(apply(kind, &domain, &mut *stack));
    assert!(EXPECTED.get().is_none() && stack.remaining == 0);
    let agrees = match &*result {
        Ok(v) => reply == 0 && pair(v) == answer,
        Err(Stop::Semantic(SemanticStop::Refused(Refusal::RationalOutOfDomain { target: t }))) => {
            reply == 1
                && coefficient(t.numerator().lower()) == Some(a)
                && coefficient(t.numerator().upper()) == Some(b)
                && coefficient(t.denominator().lower()) == Some(c)
                && coefficient(t.denominator().upper()) == Some(d)
        }
        Err(Stop::Semantic(SemanticStop::Undefined(Undefined::DivisionByZero))) => reply == 2,
        _ => false,
    };
    assert!(agrees);
    let divides = op == Some(ArithmeticOperator::Divide);
    let zero = divides & (stack.right.0 == 0);
    kani::cover!(!zero & (reply == 0));
    kani::cover!(!zero & (reply == 1));
    zero & (reply == 2)
}

macro_rules! link {
    ($name:ident,$op:expr,$integers:expr $(,$zero:ident)?) => {
        #[trace("FSpec-FR-044-AC-10")]
        #[kani::proof]
        // Only domain construction compares integers. The inline_compare
        // proof in Exact covers every ordered pair of i128 endpoints.
        #[kani::stub(filament_exact::Integer::compare_funded, filament_exact::Integer::inline_order)]
        #[kani::stub(filament_exact::evaluate_rational_arithmetic, observe)]
        fn $name() {
            let _zero_propagated = check($op, $integers);
            $(let $zero = _zero_propagated; kani::cover!($zero);)?
        }
    };
}
link!(add, Some(ArithmeticOperator::Add), false);
link!(subtract, Some(ArithmeticOperator::Subtract), false);
link!(multiply, Some(ArithmeticOperator::Multiply), false);
link!(divide, Some(ArithmeticOperator::Divide), false, zero);
link!(promote_divide, Some(ArithmeticOperator::Divide), true, zero);
link!(negate, None, false);

use super::super::{ordered_numbers, OrderedKind};
use filament_exact::{OrderedOperands, OrderingOperator, Value};

#[derive(Clone, Copy)]
struct Order {
    left: *const Rational,
    right: *const Rational,
    bounds: *const Bounds,
    op: OrderingOperator,
    answer: bool,
}

thread_local! {
    static ORDER: Cell<Option<Order>> = const { Cell::new(None) };
}

fn observe_order(
    op: OrderingOperator,
    operands: OrderedOperands<'_>,
    bounds: &Bounds,
    _: &StorageBudget,
) -> Outcome<bool> {
    let call = ORDER.take().unwrap();
    let OrderedOperands::Rationals(left, right) = operands else {
        panic!("wrong numeric family")
    };
    assert!(std::ptr::eq(call.left, left) && std::ptr::eq(call.right, right));
    assert!(std::ptr::eq(call.bounds, bounds) && call.op == op);
    Outcome::Completed(call.answer)
}

#[kani::proof]
#[kani::stub(filament_exact::order_numbers, observe_order)]
fn ordering() {
    let value = || {
        let (n, d) = input(false);
        ManuallyDrop::new(Value::Rational(Rational::kani_positive_pair(n, d)))
    };
    let left = value();
    let right = value();
    let (Value::Rational(l), Value::Rational(r)) = (&*left, &*right) else {
        unreachable!()
    };
    let ctx = ManuallyDrop::new(context());
    let op = match kani::any::<u8>() {
        0 => OrderingOperator::Less,
        1 => OrderingOperator::LessOrEqual,
        2 => OrderingOperator::Greater,
        _ => OrderingOperator::GreaterOrEqual,
    };
    let answer: bool = kani::any();
    ORDER.set(Some(Order {
        left: l,
        right: r,
        bounds: ctx.bounds(),
        op,
        answer,
    }));
    let result = ManuallyDrop::new(ordered_numbers(
        &ctx,
        op,
        OrderedKind::Rationals,
        &left,
        &right,
    ));
    assert!(ORDER.get().is_none());
    assert!(matches!(&*result, Ok(v) if *v == answer));
    kani::cover!(answer);
    kani::cover!(!answer);
}
