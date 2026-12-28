// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 "Refinement queries", normal form: the rewriting a refinement
//! query's assertions pass through before they are printed. It removes the
//! shapes its rules name and no others: an arithmetic atom keeps the
//! orientation it is built in.
//!
//! [`Term::normal`] works bottom up and preserves the meaning of the term:
//!
//! - a Boolean connective over a constant folds, `(not (not t))` is `t`,
//!   and `(=> l r)` is `(or (not l) r)`;
//! - a conjunction or disjunction splices its nested conjunctions or
//!   disjunctions in place, drops its neutral constant and every operand
//!   equal to an earlier one, and is its absorbing constant when it holds
//!   one; with one operand left it is that operand, with none its neutral
//!   constant;
//! - an equality with a Boolean constant is the other side or its
//!   negation, an equality or comparison of two literals or of a term with
//!   itself folds, and a comparison or equality of a sum ending in a literal
//!   with a literal moves that summand to the literal side;
//! - an `ite` with a constant condition, equal branches or a Boolean
//!   constant branch is its branch or the connective it stands for;
//! - a sum splices its nested sums and gathers its literals into one last
//!   summand, dropped when it is 0; linear sums use the coefficient map
//!   below, whose only subtraction form is the exact +1/-1 atom pair; a
//!   difference, negation or product of literals folds, `(- 0 t)` is
//!   `(- t)`, `(* 1 t)` is `t`, `(* 0 t)` is 0 and `(- (- t))` is `t`;
//! - `mod` of two literals is SMT-LIB's Euclidean remainder, in `[0, |n|)`.

use filament_exact::{
    divide, evaluate_integer_arithmetic, Bounds, DivisionMember, DivisionProfile, Integer,
    IntegerArithmetic, IntegerDomain, Stop, StorageBudget,
};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};

use crate::smt::script::{Comparison, Term};
use crate::value::stop::into_stop;

impl Term {
    /// This term in FR-315's refinement-query normal form.
    ///
    /// The rewriting runs bottom up on the fold's heap stack, so a term of
    /// any depth normalizes on a small fixed native stack. Literal arithmetic
    /// runs under the caller's `bounds` and `storage`.
    ///
    /// # Errors
    /// The kernel stop of a literal fold.
    pub fn normal(self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        fold(&mut Normalizing { bounds, storage }, self)
    }

    fn constant_value(&self) -> Option<bool> {
        match self {
            Self::Bool(value) | Self::Cond(value) => Some(*value),
            _ => None,
        }
    }
}

/// What a term rewrites to once its sub-terms are normal.
enum Rewrite {
    Not,
    And,
    Or,
    Implies,
    Equal,
    Compare(Comparison),
    Add,
    Subtract,
    Negate,
    Scale(Integer),
    Modulo(Integer),
    If,
}

/// [`Term::normal`] as a fold: a term's sub-terms are moved out on entry and
/// normalized first, and its rewrite combines them on exit. Literal
/// arithmetic runs under the caller's bounds and storage owner.
#[derive(Clone, Copy)]
struct Normalizing<'r> {
    bounds: &'r Bounds,
    storage: &'r StorageBudget,
}

impl Normalizing<'_> {
    fn integer(self, operation: IntegerArithmetic<'_>) -> Result<Integer, Stop> {
        into_stop(evaluate_integer_arithmetic(
            operation,
            None,
            self.bounds,
            self.storage,
        ))
    }

    fn add(self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        self.integer(IntegerArithmetic::Add(left, right))
    }

    fn sub(self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        self.integer(IntegerArithmetic::Subtract(left, right))
    }

    fn mul(self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        self.integer(IntegerArithmetic::Multiply(left, right))
    }

    fn neg(self, value: &Integer) -> Result<Integer, Stop> {
        self.integer(IntegerArithmetic::Negate(value))
    }

    fn copy(self, value: &Integer) -> Result<Integer, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }
}

impl Fold for Normalizing<'_> {
    type Node = Term;
    type Frame = Rewrite;
    type Out = Term;
    type Err = Stop;

    fn enter(
        &mut self,
        mut term: Term,
        kids: &mut Kids<'_, '_, Term>,
    ) -> Result<Entered<Rewrite, Term>, Stop> {
        let rewrite = match &mut term {
            Term::Cond(value) => return Ok(Entered::Done(Term::Bool(*value))),
            Term::Bool(_) | Term::Int(_) | Term::Const(_) | Term::Raw(_) => {
                return Ok(Entered::Done(term))
            }
            // Exact tuple terms do not take part in the QF_LIA normal form.
            Term::Real(_) | Term::Product(..) | Term::Quotient(..) | Term::ToReal(_) => {
                return Ok(Entered::Done(term));
            }
            Term::Not(_) => Rewrite::Not,
            Term::And(_) => Rewrite::And,
            Term::Or(_) => Rewrite::Or,
            Term::Implies(..) => Rewrite::Implies,
            Term::Equal(..) => Rewrite::Equal,
            Term::Compare(op, ..) => Rewrite::Compare(*op),
            Term::Add(_) => Rewrite::Add,
            Term::Subtract(..) => Rewrite::Subtract,
            Term::Negate(_) => Rewrite::Negate,
            Term::Scale(factor, _) => Rewrite::Scale(std::mem::replace(factor, Integer::zero())),
            Term::Modulo(_, divisor) => {
                Rewrite::Modulo(std::mem::replace(divisor, Integer::zero()))
            }
            Term::If(..) => Rewrite::If,
        };
        term.take_operands(kids);
        Ok(Entered::Open(rewrite))
    }

    fn exit(&mut self, rewrite: Rewrite, kids: &mut [Term]) -> Result<Term, Stop> {
        let n = *self;
        // The rewrite of a variant takes exactly the sub-terms entry named.
        let next = &mut kids.iter_mut().map(Term::take);
        let mut operand = || next.next().unwrap_or(Term::Bool(false));
        Ok(match rewrite {
            Rewrite::Not => negation(operand()),
            Rewrite::And => junction(true, next),
            Rewrite::Or => junction(false, next),
            Rewrite::Implies => {
                let left = negation(operand());
                junction(false, [left, operand()])
            }
            Rewrite::Equal => {
                let left = operand();
                equality(n, left, operand())?
            }
            Rewrite::Compare(op) => {
                let left = operand();
                comparison(n, op, left, operand())?
            }
            Rewrite::Add => linear_form(n, sum(n, next)?)?,
            Rewrite::Subtract => {
                let left = operand();
                linear_form(n, difference(n, left, operand())?)?
            }
            Rewrite::Negate => linear_form(n, opposite(n, operand())?)?,
            Rewrite::Scale(factor) => linear_form(n, product(n, factor, operand())?)?,
            Rewrite::Modulo(divisor) => remainder(n, operand(), divisor)?,
            Rewrite::If => {
                let condition = operand();
                let then = operand();
                choice(condition, then, operand())
            }
        })
    }
}

/// `(not t)` of a normal `t`.
fn negation(mut term: Term) -> Term {
    match &mut term {
        Term::Bool(value) | Term::Cond(value) => Term::Bool(!*value),
        Term::Not(inner) => inner.take(),
        _ => Term::Not(Box::new(term)),
    }
}

/// The conjunction (`conjunction`) or disjunction of normal `terms`.
fn junction(conjunction: bool, terms: impl IntoIterator<Item = Term>) -> Term {
    let mut kept: Vec<Term> = Vec::new();
    let mut pending: Vec<Term> = terms.into_iter().collect();
    pending.reverse();
    while let Some(mut term) = pending.pop() {
        match &mut term {
            Term::And(inner) if conjunction => {
                pending.extend(std::mem::take(inner).into_iter().rev())
            }
            Term::Or(inner) if !conjunction => {
                pending.extend(std::mem::take(inner).into_iter().rev())
            }
            Term::Bool(_) | Term::Cond(_) => {
                if term.constant_value() != Some(conjunction) {
                    return Term::Bool(!conjunction);
                }
            }
            _ => {
                if !kept.contains(&term) {
                    kept.push(term);
                }
            }
        }
    }
    match kept.len() {
        0 => Term::Bool(conjunction),
        1 => kept.remove(0),
        _ if conjunction => Term::And(kept),
        _ => Term::Or(kept),
    }
}

/// `(= l r)` of normal `l` and `r`.
fn equality(n: Normalizing<'_>, left: Term, right: Term) -> Result<Term, Stop> {
    if left == right {
        return Ok(Term::Bool(true));
    }
    match (left.constant_value(), right.constant_value()) {
        (Some(l), Some(r)) => return Ok(Term::Bool(l == r)),
        (Some(value), None) => return Ok(if value { right } else { negation(right) }),
        (None, Some(value)) => return Ok(if value { left } else { negation(left) }),
        (None, None) => {}
    }
    if let (Term::Int(l), Term::Int(r)) = (&left, &right) {
        return Ok(Term::Bool(l == r));
    }
    let (left, right) = shifted(n, left, right)?;
    Ok(Term::Equal(Box::new(left), Box::new(right)))
}

/// `(op l r)` of normal `l` and `r`.
fn comparison(n: Normalizing<'_>, op: Comparison, left: Term, right: Term) -> Result<Term, Stop> {
    if let (Term::Int(l), Term::Int(r)) = (&left, &right) {
        return Ok(Term::Bool(match op {
            Comparison::Less => l < r,
            Comparison::LessOrEqual => l <= r,
            Comparison::Greater => l > r,
            Comparison::GreaterOrEqual => l >= r,
        }));
    }
    if left == right {
        return Ok(Term::Bool(matches!(
            op,
            Comparison::LessOrEqual | Comparison::GreaterOrEqual
        )));
    }
    let (left, right) = shifted(n, left, right)?;
    Ok(Term::Compare(op, Box::new(left), Box::new(right)))
}

/// A relation's sides with a sum's last literal summand moved to a literal
/// on the other side: `(+ t c) ~ d` is `t ~ d-c`, `d ~ (+ t c)` is
/// `d-c ~ t`.
fn shifted(n: Normalizing<'_>, mut left: Term, mut right: Term) -> Result<(Term, Term), Stop> {
    Ok(match (&mut left, &mut right) {
        (Term::Add(terms), Term::Int(bound)) => {
            let (rest, moved) = split_literal(n, std::mem::take(terms))?;
            (rest, Term::Int(n.sub(bound, &moved)?))
        }
        (Term::Int(bound), Term::Add(terms)) => {
            let (rest, moved) = split_literal(n, std::mem::take(terms))?;
            (Term::Int(n.sub(bound, &moved)?), rest)
        }
        _ => (left, right),
    })
}

/// A normal sum's non-literal part and its literal summand (0 when it has
/// none).
fn split_literal(n: Normalizing<'_>, mut terms: Vec<Term>) -> Result<(Term, Integer), Stop> {
    let moved = match terms.last_mut() {
        Some(Term::Int(value)) => {
            let moved = std::mem::replace(value, Integer::zero());
            terms.pop();
            moved
        }
        _ => Integer::zero(),
    };
    Ok((sum(n, terms)?, moved))
}

/// The sum of normal `terms`.
fn sum(n: Normalizing<'_>, terms: impl IntoIterator<Item = Term>) -> Result<Term, Stop> {
    let mut kept = Vec::new();
    let mut literal = Integer::zero();
    let mut pending: Vec<Term> = terms.into_iter().collect();
    pending.reverse();
    while let Some(mut term) = pending.pop() {
        match &mut term {
            Term::Add(inner) => pending.extend(std::mem::take(inner).into_iter().rev()),
            Term::Int(value) => literal = n.add(&literal, value)?,
            _ => kept.push(term),
        }
    }
    if !literal.is_zero() {
        kept.push(Term::Int(literal));
    }
    Ok(match kept.len() {
        0 => Term::Int(Integer::zero()),
        1 => kept.remove(0),
        2 => {
            let mut second = kept.remove(1);
            let first = kept.remove(0);
            match &mut second {
                Term::Negate(subtrahend) => difference(n, first, subtrahend.take())?,
                _ => Term::Add(vec![first, second]),
            }
        }
        _ => Term::Add(kept),
    })
}

/// `(- t)` of a normal `t`.
fn opposite(n: Normalizing<'_>, mut term: Term) -> Result<Term, Stop> {
    Ok(match &mut term {
        Term::Int(value) => Term::Int(n.neg(value)?),
        Term::Negate(twice) => twice.take(),
        _ => Term::Negate(Box::new(term)),
    })
}

/// `(mod t divisor)` of a normal `t`: SMT-LIB's Euclidean remainder, in
/// `[0, |divisor|)`, when `t` is a literal and `divisor` is not 0.
fn remainder(n: Normalizing<'_>, term: Term, divisor: Integer) -> Result<Term, Stop> {
    Ok(match &term {
        Term::Int(value) if !divisor.is_zero() => Term::Int(into_stop(divide(
            DivisionProfile::Euclidean,
            DivisionMember::Remainder,
            value,
            &divisor,
            &IntegerDomain::Mathematical,
            n.bounds,
            n.storage,
        ))?),
        _ => Term::Modulo(Box::new(term), divisor),
    })
}

/// `(- l r)` of normal `l` and `r`.
fn difference(n: Normalizing<'_>, left: Term, right: Term) -> Result<Term, Stop> {
    Ok(match (&left, &right) {
        (Term::Int(l), Term::Int(r)) => Term::Int(n.sub(l, r)?),
        (_, Term::Int(r)) if r.is_zero() => left,
        (Term::Int(l), _) if l.is_zero() => opposite(n, right)?,
        _ if left == right => Term::Int(Integer::zero()),
        _ => Term::Subtract(Box::new(left), Box::new(right)),
    })
}

/// `(* factor t)` of a normal `t`: a nested product multiplies into
/// `factor`, one layer per turn of the loop.
fn product(n: Normalizing<'_>, mut factor: Integer, mut term: Term) -> Result<Term, Stop> {
    loop {
        if factor.is_zero() {
            return Ok(Term::Int(Integer::zero()));
        }
        if factor == Integer::one() {
            return Ok(term);
        }
        match &mut term {
            Term::Int(value) => return Ok(Term::Int(n.mul(&factor, value)?)),
            Term::Scale(inner, base) => {
                factor = n.mul(&factor, inner)?;
                term = base.take();
            }
            _ => return Ok(Term::Scale(factor, Box::new(term))),
        }
    }
}

/// Collect an integer-linear expression into coefficients of its atoms.
/// Unsupported arithmetic shapes remain opaque atoms, and no product of two
/// non-constant terms is formed.
fn linear_form(n: Normalizing<'_>, term: Term) -> Result<Term, Stop> {
    // Each pending entry is a sub-term and the coefficient it is read at;
    // operands are pushed last first, so they are taken left to right.
    let mut atoms: Vec<(Term, Integer)> = Vec::new();
    let mut constant = Integer::zero();
    let mut pending = vec![(term, Integer::one())];
    while let Some((mut term, factor)) = pending.pop() {
        if factor.is_zero() {
            continue;
        }
        match &mut term {
            Term::Int(value) => constant = n.add(&constant, &n.mul(&factor, value)?)?,
            Term::Add(terms) => {
                for term in std::mem::take(terms).into_iter().rev() {
                    pending.push((term, n.copy(&factor)?));
                }
            }
            Term::Subtract(left, right) => {
                pending.push((right.take(), n.neg(&factor)?));
                pending.push((left.take(), factor));
            }
            Term::Negate(inner) => pending.push((inner.take(), n.neg(&factor)?)),
            Term::Scale(scale, inner) => pending.push((inner.take(), n.mul(&factor, scale)?)),
            _ => {
                if let Some((_, coefficient)) = atoms.iter_mut().find(|(seen, _)| *seen == term) {
                    *coefficient = n.add(coefficient, &factor)?;
                } else {
                    atoms.push((term, factor));
                }
            }
        }
    }
    // Each atom is printed once, then the atoms are ordered by their bytes.
    let mut printed = Vec::with_capacity(atoms.len());
    for (atom, coefficient) in atoms {
        printed.push((atom.text(n.bounds, n.storage)?, atom, coefficient));
    }
    printed.sort_by(|(left, ..), (right, ..)| left.as_bytes().cmp(right.as_bytes()));
    let mut terms = Vec::new();
    for (_, atom, coefficient) in printed {
        if coefficient.is_zero() {
            continue;
        }
        terms.push(if coefficient == Integer::one() {
            atom
        } else if coefficient == Integer::from(-1_i64) {
            Term::Negate(Box::new(atom))
        } else {
            Term::Scale(coefficient, Box::new(atom))
        });
    }
    if !constant.is_zero() {
        terms.push(Term::Int(constant));
    }
    Ok(match terms.len() {
        0 => Term::Int(Integer::zero()),
        1 => terms.remove(0),
        2 => {
            let mut second = terms.remove(1);
            let mut first = terms.remove(0);
            match (&mut first, &mut second) {
                (Term::Negate(negative), positive) | (positive, Term::Negate(negative))
                    if is_unit_coefficient(positive) =>
                {
                    let negative = negative.take();
                    difference(n, positive.take(), negative)?
                }
                _ => Term::Add(vec![first, second]),
            }
        }
        _ => Term::Add(terms),
    })
}

/// Whether `term` is an atom printed with coefficient +1 by the linear form.
fn is_unit_coefficient(term: &Term) -> bool {
    !matches!(
        term,
        Term::Int(_) | Term::Negate(_) | Term::Scale(_, _) | Term::Add(_) | Term::Subtract(_, _)
    )
}

/// `(ite c t e)` of normal `c`, `t` and `e`.
fn choice(condition: Term, then: Term, otherwise: Term) -> Term {
    if let Some(value) = condition.constant_value() {
        return if value { then } else { otherwise };
    }
    if then == otherwise {
        return then;
    }
    match (then.constant_value(), otherwise.constant_value()) {
        (Some(true), _) => junction(false, [condition, otherwise]),
        (Some(false), _) => junction(true, [negation(condition), otherwise]),
        (_, Some(true)) => junction(false, [negation(condition), then]),
        (_, Some(false)) => junction(true, [condition, then]),
        (None, None) => Term::If(Box::new(condition), Box::new(then), Box::new(otherwise)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn normal(term: Term) -> String {
        let (bounds, storage) = crate::test_support::context();
        term.normal(&bounds, &storage)
            .and_then(|term| term.text(&bounds, &storage))
            .expect("the fixture normalizes")
    }

    fn c(name: &str) -> Term {
        Term::constant(name)
    }

    /// Linear integer expressions collect exact coefficients without
    /// multiplying non-constant terms.
    #[trace("TC-900", "FR-315-AC-56", "FR-315-AC-57")]
    #[test]
    fn linear_integer_normal_form_collects_terms() {
        let x = c("x");
        let left = || {
            Term::Scale(
                Integer::one(),
                Box::new(Term::Subtract(
                    Box::new(Term::Add(vec![Term::int(1), c("x")])),
                    Box::new(c("y")),
                )),
            )
        };
        let right = Term::Subtract(
            Box::new(c("x")),
            Box::new(Term::Add(vec![Term::int(-1), c("y")])),
        );
        assert_eq!(normal(left()), normal(right));
        assert_eq!(normal(left()), "(+ x (- y) 1)");
        assert_eq!(normal(Term::Add(vec![c("y"), c("x")])), "(+ x y)");
        assert_eq!(normal(Term::Add(vec![c("x"), c("y")])), "(+ x y)");
        assert_eq!(normal(c("x").plus(c("y").negated())), "(- x y)");
        assert_eq!(
            normal(Term::Add(vec![c("x").negated(), c("y").negated()])),
            "(+ (- x) (- y))"
        );
        assert_eq!(
            normal(Term::Add(vec![
                Term::Scale(Integer::from(2_i64), Box::new(c("x"))),
                c("y").negated(),
            ])),
            "(+ (* 2 x) (- y))"
        );
        assert_eq!(
            normal(Term::Add(vec![
                c("x"),
                c("x"),
                Term::Scale(Integer::from(2_i64), Box::new(c("x")))
            ])),
            "(* 4 x)"
        );
        assert_eq!(
            normal(Term::Scale(
                Integer::from(2_i64),
                Box::new(Term::Scale(Integer::from(3_i64), Box::new(x)))
            )),
            "(* 6 x)"
        );
    }

    /// Double negation, negated constants and implication are rewritten.
    #[trace("TC-900", "FR-315-AC-56")]
    #[test]
    fn negations_and_implications_are_normal() {
        let not = |t: Term| Term::Not(Box::new(t));
        assert_eq!(normal(not(not(c("a")))), "a");
        assert_eq!(normal(not(Term::literal(true))), "false");
        assert_eq!(normal(not(not(not(c("a"))))), "(not a)");
        assert_eq!(
            normal(Term::Implies(Box::new(c("a")), Box::new(c("b")))),
            "(or (not a) b)"
        );
        assert_eq!(
            normal(Term::Or(vec![not(Term::literal(true)), not(c("r")),])),
            "(not r)"
        );
    }

    /// Conjunctions and disjunctions are flat, without constants or
    /// repeated operands.
    #[trace("TC-900", "FR-315-AC-56")]
    #[test]
    fn junctions_are_flat_and_free_of_constants() {
        let nested = Term::And(vec![
            Term::And(vec![c("a"), Term::And(vec![c("b"), c("a")])]),
            Term::literal(true),
            Term::Or(vec![c("x"), Term::Or(vec![c("y"), c("x")])]),
        ]);
        assert_eq!(normal(nested), "(and a b (or x y))");
        assert_eq!(
            normal(Term::And(vec![c("a"), Term::literal(false)])),
            "false"
        );
        assert_eq!(normal(Term::Or(vec![c("a"), Term::literal(true)])), "true");
        assert_eq!(normal(Term::And(vec![c("a"), c("a")])), "a");
    }

    /// Equalities with Boolean constants and comparisons of literals fold;
    /// a literal summand moves across a relation with a literal.
    #[trace("TC-900", "FR-315-AC-56")]
    #[test]
    fn relations_fold_constants() {
        assert_eq!(normal(c("b").equal(Term::literal(false))), "(not b)");
        assert_eq!(normal(c("b").equal(Term::literal(true))), "b");
        assert_eq!(normal(Term::int(1).equal(Term::int(1))), "true");
        assert_eq!(
            normal(Term::int(0).compare(Comparison::LessOrEqual, c("x").plus(Term::int(1)))),
            "(<= (- 1) x)"
        );
        assert_eq!(
            normal(
                c("x")
                    .plus(Term::int(1))
                    .compare(Comparison::LessOrEqual, Term::int(2))
            ),
            "(<= x 1)"
        );
        assert_eq!(
            normal(c("y").equal(c("x").plus(Term::int(1)))),
            "(= y (+ x 1))"
        );
        assert_eq!(normal(c("x").compare(Comparison::Less, c("x"))), "false");
        assert_eq!(
            normal(c("x").plus(Term::int(1)).equal(Term::int(3))),
            "(= x 2)"
        );
        assert_eq!(
            normal(Term::int(3).equal(c("x").plus(Term::int(1)))),
            "(= 2 x)"
        );
        assert_eq!(
            normal(
                c("x")
                    .plus(Term::int(2))
                    .compare(Comparison::Less, Term::int(5))
            ),
            "(< x 3)"
        );
        assert_eq!(normal(Term::literal(false).equal(c("b"))), "(not b)");
        assert_eq!(normal(Term::literal(true).equal(c("b"))), "b");
    }

    /// Arithmetic over literals folds.
    #[trace("TC-900", "FR-315-AC-56")]
    #[test]
    fn arithmetic_over_literals_folds() {
        let sum = Term::Add(vec![
            Term::int(1),
            c("x"),
            Term::Add(vec![Term::int(2), c("y")]),
        ]);
        assert_eq!(normal(sum), "(+ x y 3)");
        assert_eq!(normal(Term::int(3).minus(Term::int(5))), "(- 2)");
        assert_eq!(normal(c("x").negated().negated()), "x");
        assert_eq!(normal(c("x").minus(Term::int(0))), "x");
        assert_eq!(normal(c("x").minus(c("x"))), "0");
        assert_eq!(
            normal(Term::Scale(
                Integer::from(2_i64),
                Box::new(Term::Scale(Integer::from(3_i64), Box::new(c("x"))))
            )),
            "(* 6 x)"
        );
        assert_eq!(normal(Term::Scale(Integer::zero(), Box::new(c("x")))), "0");
        assert_eq!(normal(Term::int(0).minus(c("x"))), "(- x)");
        assert_eq!(normal(Term::int(0).minus(c("x").negated())), "x");
        assert_eq!(normal(c("x").plus(c("y").negated())), "(- x y)");
        assert_eq!(
            normal(Term::Add(vec![c("x"), c("y").negated(), Term::int(1)])),
            "(+ x (- y) 1)"
        );
        assert_eq!(normal(Term::Scale(Integer::one(), Box::new(c("x")))), "x");
        assert_eq!(
            normal(Term::Scale(Integer::from(2_i64), Box::new(Term::int(3)))),
            "6"
        );
    }

    /// `mod` of two literals is the Euclidean remainder, in `[0, |n|)`, for
    /// every sign of dividend and divisor; `mod` of a non-literal stays.
    #[trace("TC-900", "FR-315-AC-56")]
    #[test]
    fn remainders_of_literals_are_euclidean() {
        let modulo = |m: i64, n: i64| normal(Term::int(m).modulo(Integer::from(n)));
        assert_eq!(modulo(7, 3), "1");
        assert_eq!(modulo(-7, 3), "2");
        assert_eq!(modulo(7, -3), "1");
        assert_eq!(modulo(-7, -3), "2");
        assert_eq!(modulo(-6, 3), "0");
        assert_eq!(modulo(-1, -5), "4");
        assert_eq!(normal(c("x").modulo(Integer::from(3_i64))), "(mod x 3)");
        assert_eq!(
            normal(
                Term::int(2)
                    .plus(Term::int(3))
                    .modulo(Integer::from(-4_i64))
            ),
            "1"
        );
    }

    /// `ite` with a constant condition, equal branches or a constant branch
    /// is rewritten.
    #[trace("TC-900", "FR-315-AC-56")]
    #[test]
    fn choices_fold() {
        let ite = |a: Term, b: Term, e: Term| Term::If(Box::new(a), Box::new(b), Box::new(e));
        assert_eq!(normal(ite(Term::literal(true), c("a"), c("b"))), "a");
        assert_eq!(normal(ite(Term::literal(false), c("a"), c("b"))), "b");
        assert_eq!(normal(ite(c("p"), c("a"), c("a"))), "a");
        assert_eq!(
            normal(ite(c("p"), Term::literal(true), Term::literal(false))),
            "p"
        );
        assert_eq!(
            normal(ite(c("p"), Term::literal(false), c("e"))),
            "(and (not p) e)"
        );
        assert_eq!(normal(ite(c("p"), Term::literal(true), c("e"))), "(or p e)");
        assert_eq!(
            normal(ite(c("p"), c("t"), Term::literal(true))),
            "(or (not p) t)"
        );
        assert_eq!(
            normal(ite(c("p"), c("t"), Term::literal(false))),
            "(and p t)"
        );
        assert_eq!(normal(ite(c("p"), c("x"), c("y"))), "(ite p x y)");
    }
}

#[cfg(test)]
mod walk_tests {
    use filament_exact::Integer;
    use ix_trace_rs::trace;

    use super::{
        choice, comparison, difference, equality, is_unit_coefficient, junction, negation,
        opposite, remainder, sum, Normalizing,
    };
    use crate::smt::script::{Comparison, Term};

    /// The recursive [`Term::normal`] body replaced, kept as its oracle. The
    /// rewrite helpers it calls hold no walk, except `linear_form` and
    /// `product`, whose recursive bodies are kept here too.
    fn normal_recursive(n: Normalizing<'_>, mut term: Term) -> Term {
        match &mut term {
            Term::Cond(value) => Term::Bool(*value),
            Term::Bool(_)
            | Term::Int(_)
            | Term::Const(_)
            | Term::Raw(_)
            | Term::Real(_)
            | Term::Product(..)
            | Term::Quotient(..)
            | Term::ToReal(_) => term,
            Term::Not(inner) => negation(normal_recursive(n, inner.take())),
            Term::And(terms) => junction(
                true,
                std::mem::take(terms)
                    .into_iter()
                    .map(|term| normal_recursive(n, term)),
            ),
            Term::Or(terms) => junction(
                false,
                std::mem::take(terms)
                    .into_iter()
                    .map(|term| normal_recursive(n, term)),
            ),
            Term::Implies(left, right) => {
                let left = negation(normal_recursive(n, left.take()));
                junction(false, [left, normal_recursive(n, right.take())])
            }
            Term::Equal(left, right) => {
                let left = normal_recursive(n, left.take());
                equality(n, left, normal_recursive(n, right.take())).expect("equates")
            }
            Term::Compare(op, left, right) => {
                let left = normal_recursive(n, left.take());
                comparison(n, *op, left, normal_recursive(n, right.take())).expect("compares")
            }
            Term::Add(terms) => linear_form_recursive(
                n,
                sum(
                    n,
                    std::mem::take(terms)
                        .into_iter()
                        .map(|term| normal_recursive(n, term)),
                )
                .expect("adds"),
            ),
            Term::Subtract(left, right) => {
                let left = normal_recursive(n, left.take());
                linear_form_recursive(
                    n,
                    difference(n, left, normal_recursive(n, right.take())).expect("subtracts"),
                )
            }
            Term::Negate(inner) => linear_form_recursive(
                n,
                opposite(n, normal_recursive(n, inner.take())).expect("negates"),
            ),
            Term::Scale(factor, inner) => {
                let factor = n.copy(factor).expect("copies");
                linear_form_recursive(
                    n,
                    product_recursive(n, factor, normal_recursive(n, inner.take())),
                )
            }
            Term::Modulo(inner, divisor) => {
                let divisor = n.copy(divisor).expect("copies");
                remainder(n, normal_recursive(n, inner.take()), divisor).expect("folds")
            }
            Term::If(condition, then, otherwise) => {
                let condition = normal_recursive(n, condition.take());
                let then = normal_recursive(n, then.take());
                choice(condition, then, normal_recursive(n, otherwise.take()))
            }
        }
    }

    /// The recursive `product` body replaced.
    fn product_recursive(n: Normalizing<'_>, factor: Integer, mut term: Term) -> Term {
        if factor.is_zero() {
            return Term::Int(Integer::zero());
        }
        if factor == Integer::one() {
            return term;
        }
        match &mut term {
            Term::Int(value) => Term::Int(n.mul(&factor, value).expect("folds")),
            Term::Scale(inner, base) => {
                product_recursive(n, n.mul(&factor, inner).expect("folds"), base.take())
            }
            _ => Term::Scale(factor, Box::new(term)),
        }
    }

    /// The recursive `linear_form` body replaced, its `collect` recursion
    /// kept.
    fn linear_form_recursive(n: Normalizing<'_>, term: Term) -> Term {
        fn collect(
            n: Normalizing<'_>,
            mut term: Term,
            factor: Integer,
            atoms: &mut Vec<(Term, Integer)>,
            constant: &mut Integer,
        ) {
            if factor.is_zero() {
                return;
            }
            match &mut term {
                Term::Int(value) => {
                    *constant = n
                        .add(constant, &n.mul(&factor, value).expect("folds"))
                        .expect("folds")
                }
                Term::Add(terms) => {
                    for term in std::mem::take(terms) {
                        collect(n, term, n.copy(&factor).expect("copies"), atoms, constant);
                    }
                }
                Term::Subtract(left, right) => {
                    collect(
                        n,
                        left.take(),
                        n.copy(&factor).expect("copies"),
                        atoms,
                        constant,
                    );
                    collect(
                        n,
                        right.take(),
                        n.neg(&factor).expect("folds"),
                        atoms,
                        constant,
                    );
                }
                Term::Negate(inner) => collect(
                    n,
                    inner.take(),
                    n.neg(&factor).expect("folds"),
                    atoms,
                    constant,
                ),
                Term::Scale(scale, inner) => {
                    let factor = n.mul(&factor, scale).expect("folds");
                    collect(n, inner.take(), factor, atoms, constant);
                }
                _ => {
                    if let Some((_, coefficient)) = atoms.iter_mut().find(|(seen, _)| *seen == term)
                    {
                        *coefficient = n.add(coefficient, &factor).expect("folds");
                    } else {
                        atoms.push((term, factor));
                    }
                }
            }
        }

        let mut atoms = Vec::new();
        let mut constant = Integer::zero();
        collect(n, term, Integer::one(), &mut atoms, &mut constant);
        let spell = |term: &Term| term.text(n.bounds, n.storage).expect("spells");
        atoms.sort_by(|(left, _), (right, _)| spell(left).as_bytes().cmp(spell(right).as_bytes()));
        let mut terms = Vec::new();
        for (atom, coefficient) in atoms {
            if coefficient.is_zero() {
                continue;
            }
            terms.push(if coefficient == Integer::one() {
                atom
            } else if coefficient == Integer::from(-1_i64) {
                Term::Negate(Box::new(atom))
            } else {
                Term::Scale(coefficient, Box::new(atom))
            });
        }
        if !constant.is_zero() {
            terms.push(Term::Int(constant));
        }
        match terms.len() {
            0 => Term::Int(Integer::zero()),
            1 => terms.remove(0),
            2 => {
                let mut second = terms.remove(1);
                let mut first = terms.remove(0);
                if let Term::Negate(negative) = &mut first {
                    if is_unit_coefficient(&second) {
                        let negative = negative.take();
                        return difference(n, second, negative).expect("folds");
                    }
                }
                if let Term::Negate(negative) = &mut second {
                    if is_unit_coefficient(&first) {
                        let negative = negative.take();
                        return difference(n, first, negative).expect("folds");
                    }
                }
                Term::Add(vec![first, second])
            }
            _ => Term::Add(terms),
        }
    }

    /// The recursive `Term::print` body replaced, kept as its oracle.
    fn print_recursive(term: &Term, out: &mut String) {
        fn number(value: &Integer, suffix: &str, out: &mut String) {
            let (bounds, storage) = crate::test_support::context();
            let text = value.to_decimal_text(&bounds, &storage).expect("spells");
            let text = text.as_str();
            match text.strip_prefix('-') {
                Some(magnitude) => {
                    out.push_str("(- ");
                    out.push_str(magnitude);
                    out.push_str(suffix);
                    out.push(')');
                }
                None => {
                    out.push_str(text);
                    out.push_str(suffix);
                }
            }
        }
        fn apply<'t>(head: &str, operands: impl IntoIterator<Item = &'t Term>, out: &mut String) {
            out.push('(');
            out.push_str(head);
            for operand in operands {
                out.push(' ');
                print_recursive(operand, out);
            }
            out.push(')');
        }
        match term {
            Term::Bool(value) | Term::Cond(value) => {
                out.push_str(if *value { "true" } else { "false" });
            }
            Term::Int(value) => number(value, "", out),
            Term::Real(value) => number(value, ".0", out),
            Term::Const(symbol) => out.push_str(symbol),
            Term::Raw(text) => out.push_str(text),
            Term::Not(inner) => apply("not", [inner.as_ref()], out),
            Term::And(terms) => apply("and", terms, out),
            Term::Or(terms) => apply("or", terms, out),
            Term::Implies(left, right) => apply("=>", [left.as_ref(), right.as_ref()], out),
            Term::Equal(left, right) => apply("=", [left.as_ref(), right.as_ref()], out),
            Term::Compare(op, left, right) => {
                let spelling = match op {
                    Comparison::Less => "<",
                    Comparison::LessOrEqual => "<=",
                    Comparison::Greater => ">",
                    Comparison::GreaterOrEqual => ">=",
                };
                apply(spelling, [left.as_ref(), right.as_ref()], out);
            }
            Term::Add(terms) => apply("+", terms, out),
            Term::Subtract(left, right) => apply("-", [left.as_ref(), right.as_ref()], out),
            Term::Product(left, right) => apply("*", [left.as_ref(), right.as_ref()], out),
            Term::Quotient(left, right) => apply("/", [left.as_ref(), right.as_ref()], out),
            Term::ToReal(inner) => apply("to_real", [inner.as_ref()], out),
            Term::Negate(inner) => apply("-", [inner.as_ref()], out),
            Term::Scale(factor, inner) => {
                out.push_str("(* ");
                number(factor, "", out);
                out.push(' ');
                print_recursive(inner, out);
                out.push(')');
            }
            Term::Modulo(inner, divisor) => {
                out.push_str("(mod ");
                print_recursive(inner, out);
                out.push(' ');
                number(divisor, "", out);
                out.push(')');
            }
            Term::If(condition, then, otherwise) => apply(
                "ite",
                [condition.as_ref(), then.as_ref(), otherwise.as_ref()],
                out,
            ),
        }
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
        }

        fn integer(&mut self) -> Integer {
            Integer::from(i64::try_from(self.below(7)).expect("small") - 3)
        }
    }

    /// A random term of at most `depth` levels over three constants, small
    /// literals and every operator.
    fn random(rng: &mut Rng, depth: usize) -> Term {
        let choice = if depth == 0 {
            rng.below(4)
        } else {
            rng.below(17)
        };
        let boxed = |rng: &mut Rng| Box::new(random(rng, depth - 1));
        let many = |rng: &mut Rng| (0..rng.below(4)).map(|_| random(rng, depth - 1)).collect();
        match choice {
            0 => Term::Bool(rng.below(2) == 0),
            1 => Term::Cond(rng.below(2) == 0),
            2 => Term::Int(rng.integer()),
            3 => Term::constant(["a", "b", "c"][rng.below(3)]),
            4 => Term::Not(boxed(rng)),
            5 => Term::And(many(rng)),
            6 => Term::Or(many(rng)),
            7 => Term::Implies(boxed(rng), boxed(rng)),
            8 => Term::Equal(boxed(rng), boxed(rng)),
            9 => {
                let op = [
                    Comparison::Less,
                    Comparison::LessOrEqual,
                    Comparison::Greater,
                    Comparison::GreaterOrEqual,
                ][rng.below(4)];
                Term::Compare(op, boxed(rng), boxed(rng))
            }
            10 | 11 => Term::Add(many(rng)),
            12 => Term::Subtract(boxed(rng), boxed(rng)),
            13 => Term::Negate(boxed(rng)),
            14 => Term::Scale(rng.integer(), boxed(rng)),
            15 => Term::Modulo(boxed(rng), rng.integer()),
            _ => Term::If(boxed(rng), boxed(rng), boxed(rng)),
        }
    }

    /// Normalizing and printing on the heap stack equal the recursive
    /// bodies on random terms of every operator: the same normal form, and
    /// the same text for the term and for its normal form.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn normal_and_print_match_the_recursive_bodies() {
        let (bounds, storage) = crate::test_support::context();
        let n = Normalizing {
            bounds: &bounds,
            storage: &storage,
        };
        let spell = |term: &Term| term.text(&bounds, &storage).expect("spells");
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        let mut changed = 0;
        for _ in 0..4000 {
            let depth = 1 + rng.below(5);
            let term = random(&mut rng, depth);
            let mut expected_text = String::new();
            print_recursive(&term, &mut expected_text);
            assert_eq!(spell(&term), expected_text);
            let normal = term
                .checked_copy(&bounds, &storage)
                .and_then(|term| term.normal(&bounds, &storage))
                .expect("normalizes");
            let expected = normal_recursive(n, term);
            let mut normal_text = String::new();
            print_recursive(&expected, &mut normal_text);
            assert_eq!(spell(&normal), normal_text);
            assert!(normal == expected, "{normal:?} against {expected:?}");
            changed += usize::from(normal_text != expected_text);
        }
        assert!(changed > 1000, "the generator rewrites terms: {changed}");
    }
}
