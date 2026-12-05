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

use ix_trace_rs::implements;

use filament_exact::{Integer, NonZeroInteger};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};

use super::admission::fault;
use super::script::{Comparison, Term};
use fsl_eval::smt::SmtEncodingRefusal;

impl Term {
    /// This term in FR-315's refinement-query normal form.
    ///
    /// The rewriting runs bottom up on the fold's heap stack, so a term of
    /// any depth normalizes on a small fixed native stack.
    ///
    /// # Errors
    ///
    /// Faults when a rewrite finds fewer operands than its entry named.
    #[implements("FR-315-AC-56", "FR-315-AC-57")]
    pub(super) fn normal(self) -> Result<Self, SmtEncodingRefusal> {
        fold(&mut Normalizing, self)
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
/// normalized first, and its rewrite combines them on exit.
struct Normalizing;

impl Fold for Normalizing {
    type Node = Term;
    type Frame = Rewrite;
    type Out = Term;
    type Err = SmtEncodingRefusal;

    fn enter(
        &mut self,
        mut term: Term,
        kids: &mut Kids<'_, '_, Term>,
    ) -> Result<Entered<Rewrite, Term>, SmtEncodingRefusal> {
        let rewrite = match &mut term {
            Term::Cond(value) => return Ok(Entered::Done(Term::Bool(*value))),
            Term::Bool(_) | Term::Int(_) | Term::Const(_) => return Ok(Entered::Done(term)),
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

    fn exit(&mut self, rewrite: Rewrite, kids: &mut [Term]) -> Result<Term, SmtEncodingRefusal> {
        // The rewrite of a variant takes exactly the sub-terms entry named.
        let next = &mut kids.iter_mut().map(Term::take);
        let mut operand = || {
            next.next()
                .ok_or_else(|| fault("a rewrite finds each operand its entry named"))
        };
        Ok(match rewrite {
            Rewrite::Not => negation(operand()?),
            Rewrite::And => junction(true, next),
            Rewrite::Or => junction(false, next),
            Rewrite::Implies => {
                let left = negation(operand()?);
                junction(false, [left, operand()?])
            }
            Rewrite::Equal => {
                let left = operand()?;
                equality(left, operand()?)
            }
            Rewrite::Compare(op) => {
                let left = operand()?;
                comparison(op, left, operand()?)
            }
            Rewrite::Add => linear_form(sum(next)),
            Rewrite::Subtract => {
                let left = operand()?;
                linear_form(difference(left, operand()?))
            }
            Rewrite::Negate => linear_form(opposite(operand()?)),
            Rewrite::Scale(factor) => linear_form(product(factor, operand()?)),
            Rewrite::Modulo(divisor) => remainder(operand()?, divisor),
            Rewrite::If => {
                let condition = operand()?;
                let then = operand()?;
                choice(condition, then, operand()?)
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
fn equality(left: Term, right: Term) -> Term {
    if left == right {
        return Term::Bool(true);
    }
    match (left.constant_value(), right.constant_value()) {
        (Some(l), Some(r)) => return Term::Bool(l == r),
        (Some(value), None) => return if value { right } else { negation(right) },
        (None, Some(value)) => return if value { left } else { negation(left) },
        (None, None) => {}
    }
    if let (Term::Int(l), Term::Int(r)) = (&left, &right) {
        return Term::Bool(l == r);
    }
    let (left, right) = shifted(left, right);
    Term::Equal(Box::new(left), Box::new(right))
}

/// `(op l r)` of normal `l` and `r`.
fn comparison(op: Comparison, left: Term, right: Term) -> Term {
    if let (Term::Int(l), Term::Int(r)) = (&left, &right) {
        return Term::Bool(match op {
            Comparison::Less => l < r,
            Comparison::LessOrEqual => l <= r,
            Comparison::Greater => l > r,
            Comparison::GreaterOrEqual => l >= r,
        });
    }
    if left == right {
        return Term::Bool(matches!(
            op,
            Comparison::LessOrEqual | Comparison::GreaterOrEqual
        ));
    }
    let (left, right) = shifted(left, right);
    Term::Compare(op, Box::new(left), Box::new(right))
}

/// A relation's sides with a sum's last literal summand moved to a literal
/// on the other side: `(+ t c) ~ d` is `t ~ d-c`, `d ~ (+ t c)` is
/// `d-c ~ t`.
fn shifted(mut left: Term, mut right: Term) -> (Term, Term) {
    match (&mut left, &mut right) {
        (Term::Add(terms), Term::Int(bound)) => {
            let (rest, moved) = split_literal(std::mem::take(terms));
            (rest, Term::Int(bound.sub(&moved)))
        }
        (Term::Int(bound), Term::Add(terms)) => {
            let (rest, moved) = split_literal(std::mem::take(terms));
            (Term::Int(bound.sub(&moved)), rest)
        }
        _ => (left, right),
    }
}

/// A normal sum's non-literal part and its literal summand (0 when it has
/// none).
fn split_literal(mut terms: Vec<Term>) -> (Term, Integer) {
    let moved = match terms.last() {
        Some(Term::Int(value)) => {
            let value = value.clone();
            terms.pop();
            value
        }
        _ => Integer::zero(),
    };
    (sum(terms), moved)
}

/// The sum of normal `terms`.
fn sum(terms: impl IntoIterator<Item = Term>) -> Term {
    let mut kept = Vec::new();
    let mut literal = Integer::zero();
    let mut pending: Vec<Term> = terms.into_iter().collect();
    pending.reverse();
    while let Some(mut term) = pending.pop() {
        match &mut term {
            Term::Add(inner) => pending.extend(std::mem::take(inner).into_iter().rev()),
            Term::Int(value) => literal = literal.add(value),
            _ => kept.push(term),
        }
    }
    if !literal.is_zero() {
        kept.push(Term::Int(literal));
    }
    match kept.len() {
        0 => Term::Int(Integer::zero()),
        1 => kept.remove(0),
        2 => {
            let mut second = kept.remove(1);
            let first = kept.remove(0);
            match &mut second {
                Term::Negate(subtrahend) => difference(first, subtrahend.take()),
                _ => Term::Add(vec![first, second]),
            }
        }
        _ => Term::Add(kept),
    }
}

/// `(- t)` of a normal `t`.
fn opposite(mut term: Term) -> Term {
    match &mut term {
        Term::Int(value) => Term::Int(value.neg()),
        Term::Negate(twice) => twice.take(),
        _ => Term::Negate(Box::new(term)),
    }
}

/// `(mod t divisor)` of a normal `t`: SMT-LIB's Euclidean remainder, in
/// `[0, |divisor|)`, when `t` is a literal and `divisor` is not 0.
fn remainder(term: Term, divisor: Integer) -> Term {
    let magnitude = divisor.abs();
    match (&term, NonZeroInteger::try_from(&magnitude)) {
        (Term::Int(value), Ok(modulus)) => Term::Int(value.div_mod_floor(modulus).1),
        _ => Term::Modulo(Box::new(term), divisor),
    }
}

/// `(- l r)` of normal `l` and `r`.
fn difference(left: Term, right: Term) -> Term {
    match (&left, &right) {
        (Term::Int(l), Term::Int(r)) => Term::Int(l.sub(r)),
        (_, Term::Int(r)) if r.is_zero() => left,
        (Term::Int(l), _) if l.is_zero() => opposite(right),
        _ if left == right => Term::Int(Integer::zero()),
        _ => Term::Subtract(Box::new(left), Box::new(right)),
    }
}

/// `(* factor t)` of a normal `t`: a nested product multiplies into
/// `factor`, one layer per turn of the loop.
fn product(mut factor: Integer, mut term: Term) -> Term {
    loop {
        if factor.is_zero() {
            return Term::Int(Integer::zero());
        }
        if factor == Integer::one() {
            return term;
        }
        match &mut term {
            Term::Int(value) => return Term::Int(factor.mul(value)),
            Term::Scale(inner, base) => {
                factor = factor.mul(inner);
                term = base.take();
            }
            _ => return Term::Scale(factor, Box::new(term)),
        }
    }
}

/// Collect an integer-linear expression into coefficients of its atoms.
/// Unsupported arithmetic shapes remain opaque atoms, and no product of two
/// non-constant terms is formed.
fn linear_form(term: Term) -> Term {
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
            Term::Int(value) => constant = constant.add(&factor.mul(value)),
            Term::Add(terms) => pending.extend(
                std::mem::take(terms)
                    .into_iter()
                    .rev()
                    .map(|term| (term, factor.clone())),
            ),
            Term::Subtract(left, right) => {
                pending.push((right.take(), factor.neg()));
                pending.push((left.take(), factor));
            }
            Term::Negate(inner) => pending.push((inner.take(), factor.neg())),
            Term::Scale(scale, inner) => pending.push((inner.take(), factor.mul(scale))),
            _ => {
                if let Some((_, coefficient)) = atoms.iter_mut().find(|(seen, _)| *seen == term) {
                    *coefficient = coefficient.add(&factor);
                } else {
                    atoms.push((term, factor));
                }
            }
        }
    }
    atoms.sort_by(|(left, _), (right, _)| left.text().as_bytes().cmp(right.text().as_bytes()));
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
            match (&mut first, &mut second) {
                (Term::Negate(negative), positive) | (positive, Term::Negate(negative))
                    if is_unit_coefficient(positive) =>
                {
                    let negative = negative.take();
                    difference(positive.take(), negative)
                }
                _ => Term::Add(vec![first, second]),
            }
        }
        _ => Term::Add(terms),
    }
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
