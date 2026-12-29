// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 "Canonical printing": the exact integer terms the encoding builds and
//! the one printer that writes them.
//!
//! A [`Term`] is built through the constructors below. The Boolean constants
//! stand for "no condition": a total expression's definedness is `true` and
//! a construct that cannot fail has the failure `false`, so the constructors
//! drop them. They fold no
//! other term: a literal read in place of a constant stays in the term it
//! stands in (FR-315 "Canonical printing").
//! [`Script::render`] prints with single spaces, no comments, integer
//! literals in decimal with negatives as `(- n)`, and each command on its own
//! line ending in a line feed.

use ix_trace_rs::implements;
use std::fmt;
use std::marker::PhantomData;
use std::ops::Not;
use std::rc::Rc;

use filament_exact::{Integer, Stop};
use filament_walk::drop_children;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};

use crate::certificate::exact_ops::Route;
use fsl_eval::smt::{Refusal, SmtEncodingRefusal};

/// An SMT sort the encoding declares.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Sort {
    /// `Bool`.
    Bool,
    /// `Int`.
    Int,
}

impl Sort {
    const fn spelling(self) -> &'static str {
        match self {
            Self::Bool => "Bool",
            Self::Int => "Int",
        }
    }
}

/// An ordering comparison.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Comparison {
    /// `<`.
    Less,
    /// `<=`.
    LessOrEqual,
    /// `>`.
    Greater,
    /// `>=`.
    GreaterOrEqual,
}

impl Comparison {
    const fn spelling(self) -> &'static str {
        match self {
            Self::Less => "<",
            Self::LessOrEqual => "<=",
            Self::Greater => ">",
            Self::GreaterOrEqual => ">=",
        }
    }
}

/// A linear or nonlinear exact integer term.
///
/// A term nests as deep as the expression it encodes, so its `Drop`,
/// `Clone`, `PartialEq` and `Debug` and its printing walk it on a heap stack
/// (ADR-030 D-1.2), never recursively.
#[derive(Eq)]
pub(super) enum Term {
    /// A Boolean literal, printed as written and never folded.
    Bool(bool),
    /// "No condition" (`true`) or "no failure" (`false`): the definedness of
    /// a total expression and the failure of a construct that cannot fail.
    /// The constructors fold it away; an empty conjunction or disjunction
    /// prints as it does.
    Cond(bool),
    /// An integer literal, shared between the copies of a term.
    Int(Rc<Integer>),
    /// A declared constant, by its printed symbol.
    Const(String),
    /// `(not t)`.
    Not(Box<Term>),
    /// `(and t ...)`, with at least two operands.
    And(Vec<Term>),
    /// `(or t ...)`, with at least two operands.
    Or(Vec<Term>),
    /// `(=> l r)`.
    Implies(Box<Term>, Box<Term>),
    /// `(= l r)`.
    Equal(Box<Term>, Box<Term>),
    /// `(<= l r)` and its siblings.
    Compare(Comparison, Box<Term>, Box<Term>),
    /// `(+ t ...)`, with at least two operands.
    Add(Vec<Term>),
    /// `(- l r)`.
    Subtract(Box<Term>, Box<Term>),
    /// `(- t)`.
    Negate(Box<Term>),
    /// `(* n t)` for a literal `n`.
    Scale(Rc<Integer>, Box<Term>),
    /// `(* l r)` for two non-literal terms.
    Product(Box<Term>, Box<Term>),
    /// `(div t n)` for a nonzero literal `n`.
    Quotient(Box<Term>, Rc<Integer>),
    /// `(div left right)` for an exact symbolic quotient.
    Division(Box<Term>, Box<Term>),
    /// `(mod left right)` for an exact symbolic remainder.
    Remainder(Box<Term>, Box<Term>),
    /// `(mod t n)` for a literal `n` other than zero.
    Modulo(Box<Term>, Rc<Integer>),
    /// `(ite c t e)`.
    If(Box<Term>, Box<Term>, Box<Term>),
}

impl Term {
    /// The condition constant `value`: "no condition" or "no failure".
    pub(super) const fn truth(value: bool) -> Self {
        Self::Cond(value)
    }

    /// The Boolean literal `value`, which the printer keeps.
    pub(super) const fn literal(value: bool) -> Self {
        Self::Bool(value)
    }

    /// The integer literal `value`.
    pub(super) fn int(value: i64) -> Self {
        Self::Int(Rc::new(Integer::from(value)))
    }

    /// The declared constant `symbol`.
    pub(super) fn constant(symbol: impl Into<String>) -> Self {
        Self::Const(symbol.into())
    }

    /// Whether this term is the Boolean constant `value`.
    pub(super) fn is_truth(&self, value: bool) -> bool {
        *self == Self::Cond(value)
    }

    /// The integer literal this term is, if it is one.
    pub(super) fn as_literal(&self) -> Option<&Rc<Integer>> {
        match self {
            Self::Int(value) => Some(value),
            _ => None,
        }
    }

    /// The conjunction of `terms`: `false` when one is `false`, `true` when
    /// none remains and `true` dropped.
    pub(super) fn all(terms: impl IntoIterator<Item = Self>) -> Self {
        let mut kept = Vec::new();
        for term in terms {
            match term {
                Self::Cond(true) => {}
                Self::Cond(false) => return Self::Cond(false),
                other => kept.push(other),
            }
        }
        match kept.len() {
            0 => Self::Cond(true),
            1 => kept.remove(0),
            _ => Self::And(kept),
        }
    }

    /// The disjunction of `terms`: `true` when one is `true`, `false` when
    /// none remains and `false` dropped.
    pub(super) fn any(terms: impl IntoIterator<Item = Self>) -> Self {
        let mut kept = Vec::new();
        for term in terms {
            match term {
                Self::Cond(false) => {}
                Self::Cond(true) => return Self::Cond(true),
                other => kept.push(other),
            }
        }
        match kept.len() {
            0 => Self::Cond(false),
            1 => kept.remove(0),
            _ => Self::Or(kept),
        }
    }

    /// `self => other`.
    #[must_use]
    pub(super) fn implies(self, other: Self) -> Self {
        match (&self, &other) {
            (Self::Cond(false), _) | (_, Self::Cond(true)) => Self::Cond(true),
            (Self::Cond(true), _) => other,
            (_, Self::Cond(false)) => self.not(),
            _ => Self::Implies(Box::new(self), Box::new(other)),
        }
    }

    /// `self = other`.
    #[must_use]
    pub(super) fn equal(self, other: Self) -> Self {
        Self::Equal(Box::new(self), Box::new(other))
    }

    /// `self op other`.
    #[must_use]
    pub(super) fn compare(self, op: Comparison, other: Self) -> Self {
        Self::Compare(op, Box::new(self), Box::new(other))
    }

    /// `self + other`.
    #[must_use]
    pub(super) fn plus(self, other: Self) -> Self {
        Self::Add(vec![self, other])
    }

    /// `self - other`.
    #[must_use]
    pub(super) fn minus(self, other: Self) -> Self {
        Self::Subtract(Box::new(self), Box::new(other))
    }

    /// `-self`.
    #[must_use]
    pub(super) fn negated(self) -> Self {
        Self::Negate(Box::new(self))
    }

    /// `self * other` when one operand is a literal; `None` otherwise, since
    /// the product of two non-literals is not linear.
    pub(super) fn times(self, other: Self) -> Option<Self> {
        if let Self::Int(factor) = &self {
            let factor = Rc::clone(factor);
            return Some(Self::Scale(factor, Box::new(other)));
        }
        if let Self::Int(factor) = &other {
            let factor = Rc::clone(factor);
            return Some(Self::Scale(factor, Box::new(self)));
        }
        None
    }

    /// `self * other`, using `Scale` when a factor is literal.
    #[must_use]
    pub(super) fn product(self, other: Self) -> Self {
        if let Self::Int(factor) = &self {
            return Self::Scale(Rc::clone(factor), Box::new(other));
        }
        if let Self::Int(factor) = &other {
            return Self::Scale(Rc::clone(factor), Box::new(self));
        }
        Self::Product(Box::new(self), Box::new(other))
    }

    /// Integer quotient by a nonzero literal divisor.
    #[must_use]
    pub(super) fn quotient(self, divisor: Rc<Integer>) -> Self {
        Self::Quotient(Box::new(self), divisor)
    }

    /// Exact integer quotient by a symbolic divisor.
    #[must_use]
    pub(super) fn divide(self, divisor: Self) -> Self {
        Self::Division(Box::new(self), Box::new(divisor))
    }

    /// `self mod divisor` for a literal `divisor` other than zero.
    #[must_use]
    pub(super) fn modulo(self, divisor: Rc<Integer>) -> Self {
        Self::Modulo(Box::new(self), divisor)
    }

    /// `if self then then else otherwise`, folding a constant condition.
    #[must_use]
    pub(super) fn select(self, then: Self, otherwise: Self) -> Self {
        match self {
            Self::Cond(true) => then,
            Self::Cond(false) => otherwise,
            condition => Self::If(Box::new(condition), Box::new(then), Box::new(otherwise)),
        }
    }

    /// `lower <= self <= upper`.
    #[must_use]
    pub(super) fn within(self, lower: &Rc<Integer>, upper: &Rc<Integer>) -> Self {
        Self::all([
            Self::Int(Rc::clone(lower)).compare(Comparison::LessOrEqual, self.clone()),
            self.compare(Comparison::LessOrEqual, Self::Int(Rc::clone(upper))),
        ])
    }

    /// The term's canonical printing, its literals spelled under `route`.
    pub(super) fn text(&self, route: &dyn Route) -> Result<String, Stop> {
        let mut out = String::new();
        self.print(&mut out, route)?;
        Ok(out)
    }

    /// Print the term from an explicit stack of pending pieces, in the order
    /// the canonical printing writes them.
    fn print(&self, out: &mut String, route: &dyn Route) -> Result<(), Stop> {
        let mut pending = vec![Piece::Term(self)];
        while let Some(piece) = pending.pop() {
            let term = match piece {
                Piece::Text(text) => {
                    out.push_str(text);
                    continue;
                }
                Piece::Integer(value) => {
                    print_integer(value, out, route)?;
                    continue;
                }
                Piece::Term(term) => term,
            };
            match term {
                Self::Bool(value) | Self::Cond(value) => {
                    out.push_str(if *value { "true" } else { "false" });
                }
                Self::Int(value) => print_integer(value, out, route)?,
                Self::Const(symbol) => out.push_str(symbol),
                Self::Scale(factor, inner) => {
                    out.push_str("(* ");
                    print_integer(factor, out, route)?;
                    out.push(' ');
                    pending.extend([Piece::Text(")"), Piece::Term(inner)]);
                }
                Self::Quotient(inner, divisor) => {
                    out.push_str("(div ");
                    pending.extend([
                        Piece::Text(")"),
                        Piece::Integer(divisor),
                        Piece::Text(" "),
                        Piece::Term(inner),
                    ]);
                }
                Self::Modulo(inner, divisor) => {
                    out.push_str("(mod ");
                    pending.extend([
                        Piece::Text(")"),
                        Piece::Integer(divisor),
                        Piece::Text(" "),
                        Piece::Term(inner),
                    ]);
                }
                application => {
                    // `(head t ...)`: each operand follows one space.
                    out.push('(');
                    out.push_str(application.head());
                    pending.push(Piece::Text(")"));
                    let first = pending.len();
                    for operand in application.operands() {
                        pending.extend([Piece::Text(" "), Piece::Term(operand)]);
                    }
                    pending[first..].reverse();
                }
            }
        }
        Ok(())
    }

    /// The printed operator of an application term.
    fn head(&self) -> &'static str {
        match self {
            Self::Not(_) => "not",
            Self::And(_) => "and",
            Self::Or(_) => "or",
            Self::Implies(..) => "=>",
            Self::Equal(..) => "=",
            Self::Compare(op, ..) => op.spelling(),
            Self::Add(_) => "+",
            Self::Subtract(..) | Self::Negate(_) => "-",
            Self::Scale(..) => "*",
            Self::Product(..) => "*",
            Self::Quotient(..) => "div",
            Self::Division(..) => "div",
            Self::Remainder(..) => "mod",
            Self::Modulo(..) => "mod",
            Self::If(..) => "ite",
            Self::Bool(_) | Self::Cond(_) | Self::Int(_) | Self::Const(_) => "",
        }
    }

    /// The variant's name, as `Debug` writes it.
    fn name(&self) -> &'static str {
        match self {
            Self::Bool(_) => "Bool",
            Self::Cond(_) => "Cond",
            Self::Int(_) => "Int",
            Self::Const(_) => "Const",
            Self::Not(_) => "Not",
            Self::And(_) => "And",
            Self::Or(_) => "Or",
            Self::Implies(..) => "Implies",
            Self::Equal(..) => "Equal",
            Self::Compare(..) => "Compare",
            Self::Add(_) => "Add",
            Self::Subtract(..) => "Subtract",
            Self::Negate(_) => "Negate",
            Self::Scale(..) => "Scale",
            Self::Product(..) => "Product",
            Self::Quotient(..) => "Quotient",
            Self::Division(..) => "Division",
            Self::Remainder(..) => "Remainder",
            Self::Modulo(..) => "Modulo",
            Self::If(..) => "If",
        }
    }

    /// The term's direct sub-terms, in order.
    pub(crate) fn operands(&self) -> impl Iterator<Item = &Self> {
        let (boxed, listed): ([Option<&Self>; 3], &[Self]) = match self {
            Self::Bool(_) | Self::Cond(_) | Self::Int(_) | Self::Const(_) => ([None; 3], &[]),
            Self::Not(inner)
            | Self::Negate(inner)
            | Self::Scale(_, inner)
            | Self::Modulo(inner, _)
            | Self::Quotient(inner, _) => ([Some(inner.as_ref()), None, None], &[]),
            Self::Implies(left, right)
            | Self::Equal(left, right)
            | Self::Compare(_, left, right)
            | Self::Subtract(left, right)
            | Self::Product(left, right)
            | Self::Division(left, right)
            | Self::Remainder(left, right) => {
                ([Some(left.as_ref()), Some(right.as_ref()), None], &[])
            }
            Self::If(condition, then, otherwise) => (
                [
                    Some(condition.as_ref()),
                    Some(then.as_ref()),
                    Some(otherwise.as_ref()),
                ],
                &[],
            ),
            Self::And(terms) | Self::Or(terms) | Self::Add(terms) => ([None; 3], terms),
        };
        boxed.into_iter().flatten().chain(listed)
    }

    pub(super) fn has_nonlinear_product(&self) -> bool {
        let mut pending = vec![self];
        while let Some(term) = pending.pop() {
            if matches!(term, Self::Product(..))
                || matches!(term, Self::Division(_, divisor) | Self::Remainder(_, divisor) if !matches!(divisor.as_ref(), Self::Int(_)))
            {
                return true;
            }
            pending.extend(term.operands());
        }
        false
    }

    /// Move this term out, leaving the leaf `false` in its place.
    pub(crate) fn take(&mut self) -> Self {
        std::mem::replace(self, Self::Cond(false))
    }

    /// Move the term's direct sub-terms onto `out`, in order, leaving leaves
    /// in their places.
    pub(crate) fn take_operands(&mut self, out: &mut impl Extend<Self>) {
        match self {
            Self::Bool(_) | Self::Cond(_) | Self::Int(_) | Self::Const(_) => {}
            Self::Not(inner)
            | Self::Negate(inner)
            | Self::Scale(_, inner)
            | Self::Modulo(inner, _)
            | Self::Quotient(inner, _) => {
                out.extend([inner.take()]);
            }
            Self::Implies(left, right)
            | Self::Equal(left, right)
            | Self::Compare(_, left, right)
            | Self::Subtract(left, right)
            | Self::Product(left, right)
            | Self::Division(left, right)
            | Self::Remainder(left, right) => out.extend([left.take(), right.take()]),
            Self::If(condition, then, otherwise) => {
                out.extend([condition.take(), then.take(), otherwise.take()]);
            }
            Self::And(terms) | Self::Or(terms) | Self::Add(terms) => out.extend(terms.drain(..)),
        }
    }

    /// Whether the two terms agree on everything but their sub-terms: the
    /// variant, its literal data and the number of its sub-terms.
    fn same_head(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bool(left), Self::Bool(right)) | (Self::Cond(left), Self::Cond(right)) => {
                left == right
            }
            (Self::Int(left), Self::Int(right)) => left == right,
            (Self::Const(left), Self::Const(right)) => left == right,
            (Self::Compare(left, ..), Self::Compare(right, ..)) => left == right,
            (Self::Scale(left, _), Self::Scale(right, _))
            | (Self::Modulo(_, left), Self::Modulo(_, right)) => left == right,
            (Self::Quotient(_, left), Self::Quotient(_, right)) => left == right,
            (Self::And(left), Self::And(right))
            | (Self::Or(left), Self::Or(right))
            | (Self::Add(left), Self::Add(right)) => left.len() == right.len(),
            (Self::Not(_), Self::Not(_))
            | (Self::Implies(..), Self::Implies(..))
            | (Self::Equal(..), Self::Equal(..))
            | (Self::Subtract(..), Self::Subtract(..))
            | (Self::Product(..), Self::Product(..))
            | (Self::Division(..), Self::Division(..))
            | (Self::Remainder(..), Self::Remainder(..))
            | (Self::Negate(_), Self::Negate(_))
            | (Self::If(..), Self::If(..)) => true,
            _ => false,
        }
    }

    /// A term with the variant and literal data of `shape` over the
    /// sub-terms `operands`, moved out in order.
    fn rebuilt(shape: &Self, operands: &mut [Self]) -> Self {
        let next = &mut operands.iter_mut().map(Self::take);
        match shape {
            Self::Bool(value) => Self::Bool(*value),
            Self::Cond(value) => Self::Cond(*value),
            Self::Int(value) => Self::Int(Rc::clone(value)),
            Self::Const(symbol) => Self::Const(symbol.clone()),
            Self::Not(_) => Self::Not(Self::boxed(next)),
            Self::Negate(_) => Self::Negate(Self::boxed(next)),
            Self::Scale(factor, _) => Self::Scale(Rc::clone(factor), Self::boxed(next)),
            Self::Modulo(_, divisor) => Self::Modulo(Self::boxed(next), Rc::clone(divisor)),
            Self::Quotient(_, divisor) => Self::Quotient(Self::boxed(next), Rc::clone(divisor)),
            Self::Implies(..) => Self::Implies(Self::boxed(next), Self::boxed(next)),
            Self::Equal(..) => Self::Equal(Self::boxed(next), Self::boxed(next)),
            Self::Compare(op, ..) => Self::Compare(*op, Self::boxed(next), Self::boxed(next)),
            Self::Subtract(..) => Self::Subtract(Self::boxed(next), Self::boxed(next)),
            Self::Product(..) => Self::Product(Self::boxed(next), Self::boxed(next)),
            Self::Division(..) => Self::Division(Self::boxed(next), Self::boxed(next)),
            Self::Remainder(..) => Self::Remainder(Self::boxed(next), Self::boxed(next)),
            Self::If(..) => Self::If(Self::boxed(next), Self::boxed(next), Self::boxed(next)),
            Self::And(_) => Self::And(next.collect()),
            Self::Or(_) => Self::Or(next.collect()),
            Self::Add(_) => Self::Add(next.collect()),
        }
    }

    /// The next of `next`, boxed; a missing sub-term (a shape with more
    /// slots than operands given, never built) is the leaf `false`.
    fn boxed(next: &mut impl Iterator<Item = Self>) -> Box<Self> {
        Box::new(next.next().unwrap_or(Self::Cond(false)))
    }

    /// Whether the term holds no sub-term slot (a literal or a constant).
    const fn is_leaf(&self) -> bool {
        matches!(
            self,
            Self::Bool(_) | Self::Cond(_) | Self::Int(_) | Self::Const(_)
        )
    }
}

/// A piece of output still to be written by an iterative printer.
enum Piece<'t> {
    Term(&'t Term),
    Text(&'static str),
    Integer(&'t Integer),
}

impl Drop for Term {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |term, out| term.take_operands(out));
    }
}

/// The copy of a term, built bottom up on the fold's heap stack.
struct Copying<'t>(PhantomData<&'t Term>);

impl<'t> Fold for Copying<'t> {
    type Node = &'t Term;
    type Frame = &'t Term;
    type Out = Term;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        term: &'t Term,
        kids: &mut Kids<'_, '_, &'t Term>,
    ) -> Result<Entered<&'t Term, Term>, Self::Err> {
        if term.is_leaf() {
            return Ok(Entered::Done(Term::rebuilt(term, &mut [])));
        }
        kids.extend(term.operands());
        Ok(Entered::Open(term))
    }

    fn exit(&mut self, term: &'t Term, kids: &mut [Term]) -> Result<Term, Self::Err> {
        Ok(Term::rebuilt(term, kids))
    }
}

impl Clone for Term {
    fn clone(&self) -> Self {
        let Ok(copy) = fold(&mut Copying(PhantomData), self);
        copy
    }
}

impl PartialEq for Term {
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            if !left.same_head(right) {
                return false;
            }
            let first = pending.len();
            pending.extend(left.operands().zip(right.operands()));
            pending[first..].reverse();
        }
        true
    }
}

/// The derived `Debug` form (`Not(Add([Const("x"), Int(1)]))`), written from
/// an explicit stack.
impl fmt::Debug for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, self, |term| {
            let name = term.name();
            match term {
                Term::Bool(value) | Term::Cond(value) => {
                    DebugNode::tuple(name, [DebugField::Value(value)])
                }
                Term::Int(value) => DebugNode::tuple(name, [DebugField::Value(value)]),
                Term::Const(symbol) => DebugNode::tuple(name, [DebugField::Value(symbol)]),
                Term::Not(inner) | Term::Negate(inner) => {
                    DebugNode::tuple(name, [DebugField::Node(&**inner)])
                }
                Term::And(terms) | Term::Or(terms) | Term::Add(terms) => {
                    DebugNode::tuple(name, [DebugField::Nodes(terms.iter().collect())])
                }
                Term::Implies(left, right)
                | Term::Equal(left, right)
                | Term::Subtract(left, right) => DebugNode::tuple(
                    name,
                    [DebugField::Node(&**left), DebugField::Node(&**right)],
                ),
                Term::Compare(op, left, right) => DebugNode::tuple(
                    name,
                    [
                        DebugField::Value(op),
                        DebugField::Node(&**left),
                        DebugField::Node(&**right),
                    ],
                ),
                Term::Scale(factor, inner) => DebugNode::tuple(
                    name,
                    [DebugField::Value(factor), DebugField::Node(&**inner)],
                ),
                Term::Product(left, right) => DebugNode::tuple(
                    name,
                    [DebugField::Node(&**left), DebugField::Node(&**right)],
                ),
                Term::Quotient(inner, divisor) => DebugNode::tuple(
                    name,
                    [DebugField::Node(&**inner), DebugField::Value(divisor)],
                ),
                Term::Division(left, right) | Term::Remainder(left, right) => DebugNode::tuple(
                    name,
                    [DebugField::Node(&**left), DebugField::Node(&**right)],
                ),
                Term::Modulo(inner, divisor) => DebugNode::tuple(
                    name,
                    [DebugField::Node(&**inner), DebugField::Value(divisor)],
                ),
                Term::If(condition, then, otherwise) => DebugNode::tuple(
                    name,
                    [
                        DebugField::Node(&**condition),
                        DebugField::Node(&**then),
                        DebugField::Node(&**otherwise),
                    ],
                ),
            }
        })
    }
}

/// `not self`, folding a condition constant.
impl std::ops::Not for Term {
    type Output = Self;

    fn not(self) -> Self {
        match self {
            Self::Cond(value) => Self::Cond(!value),
            Self::Bool(value) => Self::Bool(!value),
            other => Self::Not(Box::new(other)),
        }
    }
}

/// Print `value` in decimal, a negative as `(- n)`, spelled under `route`.
fn print_integer(value: &Integer, out: &mut String, route: &dyn Route) -> Result<(), Stop> {
    let text = value.to_decimal_text(route.bounds(), route.storage())?;
    match text.as_str().strip_prefix('-') {
        Some(magnitude) => {
            out.push_str("(- ");
            out.push_str(magnitude);
            out.push(')');
        }
        None => out.push_str(text.as_str()),
    }
    Ok(())
}

/// A printable SMT-LIB symbol for `name`: itself when it is a simple symbol,
/// quoted with `|` otherwise.
///
/// # Errors
///
/// [`Refusal::ConstantName`] when `name` holds a character a
/// quoted symbol cannot hold.
///
/// `#[string_edge]`: classifies the characters of a name from the package, to
/// print it, and gates no semantics on the text.
#[ix_trace_rs::string_edge]
pub(super) fn symbol(name: &str) -> Result<String, SmtEncodingRefusal> {
    let simple = |character: char| {
        character.is_ascii_alphanumeric() || "~!@$%^&*_-+=<>.?/".contains(character)
    };
    if !name.is_empty()
        && name.chars().all(simple)
        && !name.starts_with(|first: char| first.is_ascii_digit())
    {
        return Ok(name.to_owned());
    }
    if name.is_empty() || name.contains(['|', '\\']) {
        return Err(Refusal::ConstantName {
            name: name.to_owned(),
        }
        .into());
    }
    Ok(format!("|{name}|"))
}

/// The most bytes of a canonical script (FR-315 "Size limits").
pub(super) const MAX_SCRIPT_BYTES: usize = 1 << 28;

/// A `QF_LIA`/`QF_NIA` script: declarations and assertions of one query, kept
/// in their printed form so that its size is known as it grows.
#[derive(Clone, Debug)]
pub(super) struct Script {
    text: String,
    declared: usize,
    max_bytes: u64,
    exceeded: bool,
    nonlinear: bool,
}

impl Default for Script {
    fn default() -> Self {
        Self::new()
    }
}

impl Script {
    /// A script with its `(set-logic QF_LIA)` command, upgraded if needed.
    pub(super) fn new() -> Self {
        Self::with_max_bytes(MAX_SCRIPT_BYTES as u64)
    }

    /// A script with the caller's byte limit and its `(set-logic QF_LIA)` command.
    pub(super) fn with_max_bytes(max_bytes: u64) -> Self {
        let text = String::from("(set-logic QF_LIA)\n");
        Self {
            exceeded: u64::try_from(text.len()).unwrap_or(u64::MAX) > max_bytes,
            text,
            declared: 0,
            max_bytes,
            nonlinear: false,
        }
    }

    fn push(&mut self, command: &str) {
        let next = self.text.len().saturating_add(command.len());
        if u64::try_from(next).unwrap_or(u64::MAX) > self.max_bytes {
            self.exceeded = true;
        } else {
            self.text.push_str(command);
        }
    }

    /// Declare the constant `symbol` of `sort`, after the ones declared so
    /// far. Declarations precede every assertion.
    pub(super) fn declare(&mut self, symbol: &str, sort: Sort) {
        self.declared += 1;
        self.push(&format!("(declare-const {symbol} {})\n", sort.spelling()));
    }

    /// Assert `term` after the assertions so far, its literals spelled under
    /// `route`.
    pub(super) fn assert(&mut self, term: &Term, route: &dyn Route) -> Result<(), Stop> {
        self.assert_text(&term.text(route)?, term.has_nonlinear_product());
        Ok(())
    }

    fn enable_nonlinear(&mut self) {
        if !self.nonlinear {
            let linear = "(set-logic QF_LIA)\n";
            let nonlinear = "(set-logic QF_NIA)\n";
            self.text.replace_range(..linear.len(), nonlinear);
            self.nonlinear = true;
            self.exceeded |= u64::try_from(self.text.len()).unwrap_or(u64::MAX) > self.max_bytes;
        }
    }

    /// Assert the already printed term `printed`.
    pub(super) fn assert_text(&mut self, printed: &str, nonlinear: bool) {
        if nonlinear {
            self.enable_nonlinear();
        }
        if self.exceeded {
            return;
        }
        self.push(&format!("(assert {printed})\n"));
    }

    /// Whether a command would have passed [`MAX_SCRIPT_BYTES`].
    pub(super) const fn exceeded(&self) -> bool {
        self.exceeded
    }

    /// Whether the canonical closing command would exceed the byte limit.
    #[implements("FR-315-AC-44")]
    pub(super) fn closing_command_exceeded(&self) -> bool {
        self.exceeded
            || u64::try_from(self.text.len().saturating_add("(check-sat)\n".len()))
                .unwrap_or(u64::MAX)
                > self.max_bytes
    }

    /// The canonical printing: `(set-logic QF_LIA)` or `QF_NIA`, declarations in the
    /// order given, one `assert` per assertion, then `(check-sat)`.
    pub(super) fn render(mut self) -> Vec<u8> {
        self.text.push_str("(check-sat)\n");
        self.text.into_bytes()
    }
}
