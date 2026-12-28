// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 "Canonical printing": the `QF_LIA` terms the encoding builds and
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

use std::borrow::Borrow;
use std::fmt;
use std::marker::PhantomData;
use std::mem::size_of;
use std::ops::Deref;
use std::ops::DerefMut;
use std::sync::Arc;

use filament_exact::{
    length_amount, Bounds, Integer, Needed, PhysicalStop, Stop, StorageBox, StorageBudget,
    StorageLease,
};
use filament_walk::drop_children;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};
use ix_trace_rs::implements;

use crate::smt::{Refusal, SmtEncodingRefusal};

/// An SMT sort the encoding declares.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Sort {
    /// `Bool`.
    Bool,
    /// `Int`.
    Int,
    /// `Real`, for an exact numeric model field.
    Real,
}

impl Sort {
    const fn spelling(self) -> &'static str {
        match self {
            Self::Bool => "Bool",
            Self::Int => "Int",
            Self::Real => "Real",
        }
    }
}

/// An ordering comparison.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Comparison {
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

/// A term of the canonical SMT encoding.
///
/// A term nests as deep as the expression it encodes, so its `Drop`,
/// `Clone`, `PartialEq` and `Debug` and its printing walk it on a heap stack
/// (ADR-030 D-1.2), never recursively.
#[derive(Clone)]
pub enum Term {
    /// A Boolean literal, printed as written and never folded.
    Bool(bool),
    /// "No condition" (`true`) or "no failure" (`false`): the definedness of
    /// a total expression and the failure of a construct that cannot fail.
    /// The constructors fold it away; an empty conjunction or disjunction
    /// prints as it does.
    Cond(bool),
    /// An integer literal.
    Int(StorageBox<StoredInteger>),
    /// A real literal with an integral value, for the exact tuple encoding.
    Real(StorageBox<StoredInteger>),
    /// An explicit promotion of an Int term to an exact Real.
    ToReal(SharedTerm),
    /// A declared constant, by its printed symbol.
    Const(StorageBox<StoredText>),
    /// A complete, internally generated SMT-LIB term.
    Raw(StorageBox<StoredText>),
    /// `(not t)`.
    Not(SharedTerm),
    /// `(and t ...)`, with at least two operands.
    And(SharedTerms),
    /// `(or t ...)`, with at least two operands.
    Or(SharedTerms),
    /// `(=> l r)`.
    Implies(SharedTerm, SharedTerm),
    /// `(= l r)`.
    Equal(SharedTerm, SharedTerm),
    /// `(<= l r)` and its siblings.
    Compare(Comparison, SharedTerm, SharedTerm),
    /// `(+ t ...)`, with at least two operands.
    Add(SharedTerms),
    /// `(- l r)`.
    Subtract(SharedTerm, SharedTerm),
    /// `(- t)`.
    Negate(SharedTerm),
    /// `(* n t)` for a literal `n`.
    Scale(StorageBox<StoredInteger>, SharedTerm),
    /// A product of real terms in the exact tuple encoding.
    Product(SharedTerm, SharedTerm),
    /// An exact quotient of real terms in the exact tuple encoding.
    Quotient(SharedTerm, SharedTerm),
    /// `(mod t n)` for a literal `n` other than zero.
    Modulo(SharedTerm, StorageBox<StoredInteger>),
    /// `(ite c t e)`.
    If(SharedTerm, SharedTerm, SharedTerm),
}

/// A child node whose storage reservation follows its final shared owner.
#[derive(Clone)]
pub struct SharedTerm(Option<Arc<ChargedTerm>>);

struct ChargedTerm {
    term: Option<Term>,
    _allocation: StorageLease,
}

impl SharedTerm {
    pub(crate) fn admitted(
        term: Term,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        bounds.poll()?;
        let bytes = shared_allocation::<ChargedTerm>();
        let lease = storage.reserve(length_amount(bytes))?;
        Ok(Self(Some(Arc::new(ChargedTerm {
            term: Some(term),
            _allocation: lease,
        }))))
    }

    fn take(&mut self) -> Option<Arc<ChargedTerm>> {
        self.0.take()
    }

    pub(crate) fn take_term(&mut self) -> Term {
        match self.take() {
            Some(term) => match Arc::try_unwrap(term) {
                Ok(mut term) => term.term.take().expect("owned term is present"),
                Err(term) => term.term.as_ref().expect("shared term is present").clone(),
            },
            None => Term::truth(false),
        }
    }

    #[cfg(test)]
    pub(crate) fn get_mut(&mut self) -> Option<&mut Term> {
        Arc::get_mut(self.0.as_mut()?)?.term.as_mut()
    }
}

impl Deref for SharedTerm {
    type Target = Term;

    fn deref(&self) -> &Self::Target {
        self.0
            .as_deref()
            .and_then(|term| term.term.as_ref())
            .expect("live child term is present")
    }
}

/// An integer payload held under the term's storage budget.
pub struct StoredInteger {
    value: Integer,
    _payload: StorageLease,
}

impl fmt::Debug for StoredInteger {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.value.fmt(f)
    }
}

impl PartialEq for StoredInteger {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl Eq for StoredInteger {}

impl PartialOrd for StoredInteger {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for StoredInteger {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.value.cmp(&other.value)
    }
}

impl Deref for StoredInteger {
    type Target = Integer;

    fn deref(&self) -> &Self::Target {
        &self.value
    }
}

/// A constant symbol held under the term's storage budget.
pub struct StoredText {
    value: String,
    _payload: StorageLease,
}

impl fmt::Debug for StoredText {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.value.fmt(f)
    }
}

impl Deref for StoredText {
    type Target = str;

    fn deref(&self) -> &Self::Target {
        &self.value
    }
}

/// Canonically printed term text held under the storage budget that admitted
/// its bytes.
#[derive(Debug)]
pub struct ChargedText {
    value: String,
    _payload: StorageLease,
}

impl ChargedText {
    pub(crate) fn from_parts(value: String, payload: StorageLease) -> Self {
        Self {
            value,
            _payload: payload,
        }
    }

    /// The printed bytes as a string slice.
    pub fn as_str(&self) -> &str {
        &self.value
    }
}

/// A growing text buffer whose capacity is reserved before allocation.
pub(crate) struct ChargedTextBuilder {
    value: String,
    payload: StorageLease,
}

impl ChargedTextBuilder {
    pub(crate) fn new(storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            value: String::new(),
            payload: storage.reserve(0)?,
        })
    }

    pub(crate) fn push_str(&mut self, text: &str, bounds: &Bounds) -> Result<(), Stop> {
        bounds.poll()?;
        grow_text(&mut self.value, &mut self.payload, text.len())?;
        self.value.push_str(text);
        Ok(())
    }

    pub(crate) fn finish(self) -> ChargedText {
        ChargedText::from_parts(self.value, self.payload)
    }
}

impl Borrow<str> for ChargedText {
    fn borrow(&self) -> &str {
        &self.value
    }
}

impl AsRef<str> for ChargedText {
    fn as_ref(&self) -> &str {
        &self.value
    }
}

impl Deref for ChargedText {
    type Target = str;

    fn deref(&self) -> &Self::Target {
        &self.value
    }
}

impl fmt::Display for ChargedText {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.value)
    }
}

impl PartialEq for ChargedText {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl Eq for ChargedText {}

impl PartialEq<str> for ChargedText {
    fn eq(&self, other: &str) -> bool {
        self.value == other
    }
}

impl PartialEq<&str> for ChargedText {
    fn eq(&self, other: &&str) -> bool {
        self.value == *other
    }
}

impl PartialEq<String> for ChargedText {
    fn eq(&self, other: &String) -> bool {
        self.value == other.as_str()
    }
}

struct TermList {
    children: Vec<SharedTerm>,
    _payload: StorageLease,
}

impl Deref for TermList {
    type Target = [SharedTerm];

    fn deref(&self) -> &Self::Target {
        &self.children
    }
}

/// A shared list of term operands held under the term's storage budget.
#[derive(Clone)]
pub struct SharedTerms(Option<Arc<ChargedTermList>>);

struct ChargedTermList {
    value: Option<TermList>,
    _allocation: StorageLease,
}

fn shared_allocation<T>() -> usize {
    size_of::<T>().saturating_add(2 * size_of::<usize>())
}

fn push_term(terms: &mut Vec<Term>, held: &mut StorageLease, term: Term) -> Result<(), Stop> {
    if terms.len() == terms.capacity() {
        let capacity = terms.capacity().max(4).saturating_mul(2);
        let bytes = capacity.saturating_mul(size_of::<Term>());
        held.resize(length_amount(bytes))?;
        terms
            .try_reserve_exact(capacity.saturating_sub(terms.len()))
            .map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: bytes,
                })
            })?;
        held.resize(length_amount(
            terms.capacity().saturating_mul(size_of::<Term>()),
        ))?;
    }
    terms.push(term);
    Ok(())
}

impl SharedTerms {
    fn take(&mut self) -> Option<Arc<ChargedTermList>> {
        self.0.take()
    }

    #[cfg(test)]
    pub(crate) fn get_mut(&mut self) -> Option<&mut [SharedTerm]> {
        let terms = Arc::get_mut(self.0.as_mut()?)?;
        Some(&mut terms.value.as_mut()?.children)
    }
}

impl Deref for SharedTerms {
    type Target = [SharedTerm];

    fn deref(&self) -> &Self::Target {
        &self
            .0
            .as_deref()
            .and_then(|terms| terms.value.as_ref())
            .expect("live term list is present")
            .children
    }
}

/// Owned term copies whose vector allocation remains charged while the
/// collection or its consuming iterator is alive.
pub(crate) struct ChargedTerms {
    terms: Vec<Term>,
    _payload: StorageLease,
}

impl fmt::Debug for ChargedTerms {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(&self.terms).finish()
    }
}

impl ChargedTerms {
    pub(crate) fn new(storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            terms: Vec::new(),
            _payload: storage.reserve(0)?,
        })
    }

    pub(crate) fn push(&mut self, term: Term) -> Result<(), Stop> {
        push_term(&mut self.terms, &mut self._payload, term)
    }

    pub(crate) fn extend(&mut self, terms: impl IntoIterator<Item = Term>) -> Result<(), Stop> {
        for term in terms {
            self.push(term)?;
        }
        Ok(())
    }
}

impl Deref for ChargedTerms {
    type Target = [Term];

    fn deref(&self) -> &Self::Target {
        &self.terms
    }
}

impl DerefMut for ChargedTerms {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.terms
    }
}

pub(crate) struct ChargedTermsIntoIter {
    terms: std::vec::IntoIter<Term>,
    _payload: StorageLease,
}

impl Iterator for ChargedTermsIntoIter {
    type Item = Term;

    fn next(&mut self) -> Option<Self::Item> {
        self.terms.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.terms.size_hint()
    }
}

impl ExactSizeIterator for ChargedTermsIntoIter {}

impl IntoIterator for ChargedTerms {
    type Item = Term;
    type IntoIter = ChargedTermsIntoIter;

    fn into_iter(self) -> Self::IntoIter {
        ChargedTermsIntoIter {
            terms: self.terms.into_iter(),
            _payload: self._payload,
        }
    }
}

impl<'a> IntoIterator for &'a ChargedTerms {
    type Item = &'a Term;
    type IntoIter = std::slice::Iter<'a, Term>;

    fn into_iter(self) -> Self::IntoIter {
        self.terms.iter()
    }
}

impl Term {
    /// The condition constant `value`: "no condition" or "no failure".
    pub const fn truth(value: bool) -> Self {
        Self::Cond(value)
    }

    /// The Boolean literal `value`, which the printer keeps.
    pub const fn literal(value: bool) -> Self {
        Self::Bool(value)
    }

    /// An integer literal admitted under `bounds` and `storage`.
    pub fn integer(value: Integer, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Self::stored_integer(value, bounds, storage).map(Self::Int)
    }

    /// The integer literal `value`, admitted under `bounds` and `storage`.
    pub fn int(value: i64, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Self::integer(Integer::from(value), bounds, storage)
    }

    /// An exact real literal with an integral value.
    pub fn real(value: Integer, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Self::stored_integer(value, bounds, storage).map(Self::Real)
    }

    fn stored_integer(
        value: Integer,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<StorageBox<StoredInteger>, Stop> {
        bounds.poll()?;
        let bytes = size_of::<Integer>().saturating_add(
            usize::try_from(value.magnitude_bits().saturating_add(7) / 8).unwrap_or(usize::MAX),
        );
        let payload = storage.reserve(length_amount(bytes))?;
        StorageBox::admitted(
            StoredInteger {
                value,
                _payload: payload,
            },
            bounds,
            storage,
        )
    }

    /// A scale by an exact integer, sharing its factor and term child.
    pub fn scaled(
        factor: Integer,
        term: Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self::Scale(
            Self::stored_integer(factor, bounds, storage)?,
            SharedTerm::admitted(term, bounds, storage)?,
        ))
    }

    /// A conjunction with shared term children.
    pub fn and(
        terms: impl IntoIterator<Item = Self>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Self::stored_terms(terms, bounds, storage).map(Self::And)
    }

    /// A disjunction with shared term children.
    pub fn or(
        terms: impl IntoIterator<Item = Self>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Self::stored_terms(terms, bounds, storage).map(Self::Or)
    }

    /// A sum with shared term children.
    pub fn add(
        terms: impl IntoIterator<Item = Self>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let mut terms = terms.into_iter();
        let Some(first) = terms.next() else {
            return Self::integer(Integer::zero(), bounds, storage);
        };
        let Some(second) = terms.next() else {
            return Ok(first);
        };
        Self::stored_terms(
            std::iter::once(first)
                .chain(std::iter::once(second))
                .chain(terms),
            bounds,
            storage,
        )
        .map(Self::Add)
    }

    fn stored_terms(
        terms: impl IntoIterator<Item = Self>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SharedTerms, Stop> {
        let mut children = Vec::new();
        let mut payload = storage.reserve(0)?;
        for term in terms {
            bounds.poll()?;
            if children.len() == children.capacity() {
                let capacity = children.capacity().max(4).saturating_mul(2);
                let bytes = capacity.saturating_mul(size_of::<SharedTerm>());
                payload.resize(length_amount(bytes))?;
                children
                    .try_reserve_exact(capacity.saturating_sub(children.len()))
                    .map_err(|_| {
                        Stop::Physical(PhysicalStop::Allocation {
                            requested_bytes: bytes,
                        })
                    })?;
                payload.resize(length_amount(
                    children.capacity().saturating_mul(size_of::<SharedTerm>()),
                ))?;
            }
            children.push(SharedTerm::admitted(term, bounds, storage)?);
        }
        bounds.poll()?;
        let lease = storage.reserve(length_amount(shared_allocation::<ChargedTermList>()))?;
        Ok(SharedTerms(Some(Arc::new(ChargedTermList {
            value: Some(TermList {
                children,
                _payload: payload,
            }),
            _allocation: lease,
        }))))
    }

    /// A negation with a shared child.
    pub fn not(term: Self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        match term {
            Self::Cond(value) => return Ok(Self::Cond(!value)),
            Self::Bool(value) => return Ok(Self::Bool(!value)),
            term => SharedTerm::admitted(term, bounds, storage).map(Self::Not),
        }
    }

    /// An exact quotient with shared operands.
    pub fn quotient(
        numerator: Self,
        denominator: Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self::Quotient(
            SharedTerm::admitted(numerator, bounds, storage)?,
            SharedTerm::admitted(denominator, bounds, storage)?,
        ))
    }

    /// A product with shared operands.
    pub fn product(
        left: Self,
        right: Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self::Product(
            SharedTerm::admitted(left, bounds, storage)?,
            SharedTerm::admitted(right, bounds, storage)?,
        ))
    }

    /// An integer to real promotion with a shared child.
    pub fn to_real(term: Self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        SharedTerm::admitted(term, bounds, storage).map(Self::ToReal)
    }

    /// The declared constant `symbol`, admitted under `bounds` and `storage`.
    pub fn constant(
        symbol: impl AsRef<str>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        bounds.poll()?;
        let symbol = symbol.as_ref();
        let mut value = String::new();
        let mut payload = storage.reserve(0)?;
        grow_text(&mut value, &mut payload, symbol.len())?;
        value.push_str(symbol);
        StorageBox::admitted(
            StoredText {
                value,
                _payload: payload,
            },
            bounds,
            storage,
        )
        .map(Self::Const)
    }

    pub(crate) fn raw(
        text: impl AsRef<str>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        bounds.poll()?;
        let text = text.as_ref();
        let mut value = String::new();
        let mut payload = storage.reserve(0)?;
        grow_text(&mut value, &mut payload, text.len())?;
        value.push_str(text);
        StorageBox::admitted(
            StoredText {
                value,
                _payload: payload,
            },
            bounds,
            storage,
        )
        .map(Self::Raw)
    }

    pub(crate) fn raw_charged(
        text: ChargedText,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        bounds.poll()?;
        StorageBox::admitted(
            StoredText {
                value: text.value,
                _payload: text._payload,
            },
            bounds,
            storage,
        )
        .map(Self::Raw)
    }

    /// Whether this term is the Boolean constant `value`.
    pub fn is_truth(&self, value: bool) -> bool {
        *self == Self::Cond(value)
    }

    /// The integer literal this term is, if it is one.
    pub fn as_literal(&self) -> Option<&Integer> {
        match self {
            Self::Int(value) => Some(&value.value),
            _ => None,
        }
    }

    /// The conjunction of `terms`: `false` when one is `false`, `true` when
    /// none remains and `true` dropped.
    pub fn all(
        terms: impl IntoIterator<Item = Self>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let mut kept = Vec::new();
        let mut held = storage.reserve(0)?;
        for term in terms {
            bounds.poll()?;
            match term {
                Self::Cond(true) => {}
                Self::Cond(false) => return Ok(Self::Cond(false)),
                other => push_term(&mut kept, &mut held, other)?,
            }
        }
        match kept.len() {
            0 => Ok(Self::Cond(true)),
            1 => Ok(kept.pop().expect("length checked")),
            _ => Self::and(kept, bounds, storage),
        }
    }

    /// The disjunction of `terms`: `true` when one is `true`, `false` when
    /// none remains and `false` dropped.
    pub fn any(
        terms: impl IntoIterator<Item = Self>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let mut kept = Vec::new();
        let mut held = storage.reserve(0)?;
        for term in terms {
            bounds.poll()?;
            match term {
                Self::Cond(false) => {}
                Self::Cond(true) => return Ok(Self::Cond(true)),
                other => push_term(&mut kept, &mut held, other)?,
            }
        }
        match kept.len() {
            0 => Ok(Self::Cond(false)),
            1 => Ok(kept.pop().expect("length checked")),
            _ => Self::or(kept, bounds, storage),
        }
    }

    /// `self => other`.
    #[must_use]
    pub fn implies(
        self,
        other: Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        match (&self, &other) {
            (Self::Cond(false), _) | (_, Self::Cond(true)) => Ok(Self::Cond(true)),
            (Self::Cond(true), _) => Ok(other),
            (_, Self::Cond(false)) => Self::not(self, bounds, storage),
            _ => Ok(Self::Implies(
                SharedTerm::admitted(self, bounds, storage)?,
                SharedTerm::admitted(other, bounds, storage)?,
            )),
        }
    }

    /// `self = other`.
    #[must_use]
    pub fn equal(
        self,
        other: Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self::Equal(
            SharedTerm::admitted(self, bounds, storage)?,
            SharedTerm::admitted(other, bounds, storage)?,
        ))
    }

    /// `self op other`.
    #[must_use]
    pub fn compare(
        self,
        op: Comparison,
        other: Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self::Compare(
            op,
            SharedTerm::admitted(self, bounds, storage)?,
            SharedTerm::admitted(other, bounds, storage)?,
        ))
    }

    /// `self + other`.
    #[must_use]
    pub fn plus(self, other: Self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Self::add([self, other], bounds, storage)
    }

    /// `self - other`.
    #[must_use]
    pub fn minus(
        self,
        other: Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self::Subtract(
            SharedTerm::admitted(self, bounds, storage)?,
            SharedTerm::admitted(other, bounds, storage)?,
        ))
    }

    /// `-self`.
    #[must_use]
    pub fn negated(self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        SharedTerm::admitted(self, bounds, storage).map(Self::Negate)
    }

    /// `self * other` when one operand is a literal; `None` otherwise, since
    /// the product of two non-literals is not linear.
    pub fn times(
        mut self,
        mut other: Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        if let Self::Int(factor) = &mut self {
            let factor = factor.value.checked_copy(bounds, storage)?;
            return Self::scaled(factor, other, bounds, storage).map(Some);
        }
        if let Self::Int(factor) = &mut other {
            let factor = factor.value.checked_copy(bounds, storage)?;
            return Self::scaled(factor, self, bounds, storage).map(Some);
        }
        Ok(None)
    }

    /// `self mod divisor` for a literal `divisor` other than zero.
    #[must_use]
    pub fn modulo(
        self,
        divisor: Integer,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self::Modulo(
            SharedTerm::admitted(self, bounds, storage)?,
            Self::stored_integer(divisor, bounds, storage)?,
        ))
    }

    /// `if self then then else otherwise`, folding a constant condition.
    #[must_use]
    pub fn select(
        self,
        then: Self,
        otherwise: Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        match self {
            Self::Cond(true) => Ok(then),
            Self::Cond(false) => Ok(otherwise),
            condition => Ok(Self::If(
                SharedTerm::admitted(condition, bounds, storage)?,
                SharedTerm::admitted(then, bounds, storage)?,
                SharedTerm::admitted(otherwise, bounds, storage)?,
            )),
        }
    }

    /// `lower <= self <= upper`, the bounds and both uses of the term copied
    /// under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub fn within(
        &self,
        lower: &Integer,
        upper: &Integer,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let lower = Self::integer(lower.checked_copy(bounds, storage)?, bounds, storage)?;
        let upper = Self::integer(upper.checked_copy(bounds, storage)?, bounds, storage)?;
        Self::all(
            [
                lower.compare(
                    Comparison::LessOrEqual,
                    self.checked_copy(bounds, storage)?,
                    bounds,
                    storage,
                )?,
                self.checked_copy(bounds, storage)?.compare(
                    Comparison::LessOrEqual,
                    upper,
                    bounds,
                    storage,
                )?,
            ],
            bounds,
            storage,
        )
    }

    /// The term's canonical printing, its integers spelled under `bounds`
    /// and `storage`.
    ///
    /// # Errors
    /// The stop of an integer spelling.
    pub fn text(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<ChargedText, Stop> {
        let (text, held) = self
            .bounded_text(u64::MAX, bounds, storage)?
            .expect("the unlimited text bound does not refuse");
        Ok(ChargedText::from_parts(text, held))
    }

    pub(super) fn bounded_text(
        &self,
        max_bytes: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<(String, StorageLease)>, Stop> {
        let mut text = String::new();
        let mut held = storage.reserve(0)?;
        let mut exceeded = false;
        self.print(bounds, storage, Some(storage.reserve(0)?), |piece| {
            let length = text.len().saturating_add(piece.len());
            if length_amount(length) > max_bytes {
                exceeded = true;
                return Ok(false);
            }
            grow_text(&mut text, &mut held, piece.len())?;
            text.push_str(piece);
            Ok(true)
        })?;
        Ok((!exceeded).then_some((text, held)))
    }

    /// Print the term from an explicit stack of pending pieces, in the order
    /// the canonical printing writes them.
    fn print(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
        lease: Option<StorageLease>,
        mut emit: impl FnMut(&str) -> Result<bool, Stop>,
    ) -> Result<(), Stop> {
        let mut pending = PrintStack {
            pieces: Vec::new(),
            lease,
        };
        pending.extend([Piece::Term(self)])?;
        while let Some(piece) = pending.pieces.pop() {
            if pending.lease.is_some() {
                bounds.poll()?;
            }
            macro_rules! write_piece {
                ($piece:expr) => {
                    if !emit($piece)? {
                        return Ok(());
                    }
                };
            }
            let term = match piece {
                Piece::Text(text) => {
                    write_piece!(text);
                    continue;
                }
                Piece::Integer(value) => {
                    if !print_number(value, "", bounds, storage, &mut emit)? {
                        return Ok(());
                    }
                    continue;
                }
                Piece::Operands(terms) => {
                    if let Some((term, remaining)) = terms.split_first() {
                        write_piece!(" ");
                        pending.extend([Piece::Operands(remaining), Piece::Term(term)])?;
                    }
                    continue;
                }
                Piece::Term(term) => term,
            };
            match term {
                Self::Bool(value) | Self::Cond(value) => {
                    write_piece!(if *value { "true" } else { "false" });
                }
                Self::Int(value) | Self::Real(value) => {
                    let suffix = if matches!(term, Self::Real(_)) {
                        ".0"
                    } else {
                        ""
                    };
                    if !print_number(&value.value, suffix, bounds, storage, &mut emit)? {
                        return Ok(());
                    }
                }
                Self::Const(symbol) => {
                    write_piece!(symbol.value.as_str());
                }
                Self::Raw(text) => {
                    write_piece!(text);
                }
                Self::Scale(factor, inner) => {
                    write_piece!("(* ");
                    if !print_number(&factor.value, "", bounds, storage, &mut emit)? {
                        return Ok(());
                    }
                    write_piece!(" ");
                    pending.extend([Piece::Text(")"), Piece::Term(inner)])?;
                }
                Self::Modulo(inner, divisor) => {
                    write_piece!("(mod ");
                    pending.extend([
                        Piece::Text(")"),
                        Piece::Integer(&divisor.value),
                        Piece::Text(" "),
                        Piece::Term(inner),
                    ])?;
                }
                list @ (Self::And(terms) | Self::Or(terms) | Self::Add(terms)) => {
                    write_piece!("(");
                    write_piece!(list.head());
                    pending.extend([Piece::Text(")"), Piece::Operands(terms)])?;
                }
                application => {
                    // `(head t ...)`: each operand follows one space.
                    write_piece!("(");
                    write_piece!(application.head());
                    pending.extend([Piece::Text(")")])?;
                    let first = pending.pieces.len();
                    for operand in application.operands() {
                        pending.extend([Piece::Text(" "), Piece::Term(operand)])?;
                    }
                    pending.pieces[first..].reverse();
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
            Self::Quotient(..) => "/",
            Self::ToReal(_) => "to_real",
            Self::Modulo(..) => "mod",
            Self::If(..) => "ite",
            Self::Bool(_)
            | Self::Cond(_)
            | Self::Int(_)
            | Self::Real(_)
            | Self::Const(_)
            | Self::Raw(_) => "",
        }
    }

    /// The variant's name, as `Debug` writes it.
    fn name(&self) -> &'static str {
        match self {
            Self::Bool(_) => "Bool",
            Self::Cond(_) => "Cond",
            Self::Int(_) => "Int",
            Self::Real(_) => "Real",
            Self::Const(_) => "Const",
            Self::Raw(_) => "Raw",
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
            Self::ToReal(_) => "ToReal",
            Self::Modulo(..) => "Modulo",
            Self::If(..) => "If",
        }
    }

    /// The term's direct sub-terms, in order.
    pub(crate) fn operands(&self) -> impl Iterator<Item = &Self> {
        let (shared, listed): ([Option<&Self>; 3], &[SharedTerm]) = match self {
            Self::Bool(_) | Self::Cond(_) | Self::Int(_) | Self::Real(_) | Self::Const(_) => {
                ([None; 3], &[])
            }
            Self::Raw(_) => ([None; 3], &[]),
            Self::Not(inner)
            | Self::Negate(inner)
            | Self::ToReal(inner)
            | Self::Scale(_, inner)
            | Self::Modulo(inner, _) => ([Some(&**inner), None, None], &[]),
            Self::Implies(left, right)
            | Self::Equal(left, right)
            | Self::Compare(_, left, right)
            | Self::Subtract(left, right)
            | Self::Product(left, right)
            | Self::Quotient(left, right) => ([Some(&**left), Some(&**right), None], &[]),
            Self::If(condition, then, otherwise) => {
                ([Some(&**condition), Some(&**then), Some(&**otherwise)], &[])
            }
            Self::And(terms) | Self::Or(terms) | Self::Add(terms) => ([None; 3], terms),
        };
        shared
            .into_iter()
            .flatten()
            .chain(listed.iter().map(|term| &**term))
    }

    /// Move this term out, leaving the leaf `false` in its place.
    pub(crate) fn take(&mut self) -> Self {
        std::mem::replace(self, Self::Cond(false))
    }

    /// Move the term's direct sub-terms onto `out`, in order, leaving leaves
    /// in their places.
    pub(crate) fn take_operands(&mut self, out: &mut impl Extend<Self>) {
        match self {
            Self::Bool(_)
            | Self::Cond(_)
            | Self::Int(_)
            | Self::Real(_)
            | Self::Const(_)
            | Self::Raw(_) => {}
            Self::Not(inner)
            | Self::Negate(inner)
            | Self::ToReal(inner)
            | Self::Scale(_, inner)
            | Self::Modulo(inner, _) => {
                out.extend([inner.take_term()]);
            }
            Self::Implies(left, right)
            | Self::Equal(left, right)
            | Self::Compare(_, left, right)
            | Self::Subtract(left, right)
            | Self::Product(left, right)
            | Self::Quotient(left, right) => out.extend([left.take_term(), right.take_term()]),
            Self::If(condition, then, otherwise) => {
                out.extend([
                    condition.take_term(),
                    then.take_term(),
                    otherwise.take_term(),
                ]);
            }
            Self::And(terms) | Self::Or(terms) | Self::Add(terms) => {
                out.extend(terms.iter().map(|term| {
                    term.0
                        .as_deref()
                        .and_then(|term| term.term.as_ref())
                        .map_or_else(|| Self::Cond(false), Clone::clone)
                }))
            }
        }
    }

    /// Detach uniquely owned children so the iterative `Drop` walk can
    /// release deep trees without recursively dropping the final Arc chain.
    fn release_operands(&mut self, out: &mut impl Extend<Self>) {
        fn detach(child: &mut SharedTerm, out: &mut impl Extend<Term>) {
            if let Some(owned) = child.take() {
                if let Ok(mut owned) = Arc::try_unwrap(owned) {
                    if let Some(term) = owned.term.take() {
                        out.extend([term]);
                    }
                }
            }
        }

        match self {
            Self::Bool(_)
            | Self::Cond(_)
            | Self::Int(_)
            | Self::Real(_)
            | Self::Const(_)
            | Self::Raw(_) => {}
            Self::Not(inner)
            | Self::Negate(inner)
            | Self::ToReal(inner)
            | Self::Scale(_, inner)
            | Self::Modulo(inner, _) => detach(inner, out),
            Self::Implies(left, right)
            | Self::Equal(left, right)
            | Self::Compare(_, left, right)
            | Self::Subtract(left, right)
            | Self::Product(left, right)
            | Self::Quotient(left, right) => {
                detach(left, out);
                detach(right, out);
            }
            Self::If(condition, then, otherwise) => {
                detach(condition, out);
                detach(then, out);
                detach(otherwise, out);
            }
            Self::And(terms) | Self::Or(terms) | Self::Add(terms) => {
                if let Some(owned) = terms.take() {
                    if let Ok(mut owned) = Arc::try_unwrap(owned) {
                        if let Some(terms) = owned.value.take() {
                            for mut child in terms.children {
                                detach(&mut child, out);
                            }
                        }
                    }
                }
            }
        }
    }

    /// Whether the two terms agree on everything but their sub-terms: the
    /// variant, its literal data and the number of its sub-terms.
    fn same_head(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bool(left), Self::Bool(right)) | (Self::Cond(left), Self::Cond(right)) => {
                left == right
            }
            (Self::Int(left), Self::Int(right)) | (Self::Real(left), Self::Real(right)) => {
                left.value == right.value
            }
            (Self::Const(left), Self::Const(right)) => left.value == right.value,
            (Self::Raw(left), Self::Raw(right)) => left.value == right.value,
            (Self::Compare(left, ..), Self::Compare(right, ..)) => left == right,
            (Self::Scale(left, _), Self::Scale(right, _))
            | (Self::Modulo(_, left), Self::Modulo(_, right)) => left.value == right.value,
            (Self::And(left), Self::And(right))
            | (Self::Or(left), Self::Or(right))
            | (Self::Add(left), Self::Add(right)) => left.len() == right.len(),
            (Self::Not(_), Self::Not(_))
            | (Self::Implies(..), Self::Implies(..))
            | (Self::Equal(..), Self::Equal(..))
            | (Self::Subtract(..), Self::Subtract(..))
            | (Self::Product(..), Self::Product(..))
            | (Self::Quotient(..), Self::Quotient(..))
            | (Self::ToReal(_), Self::ToReal(_))
            | (Self::Negate(_), Self::Negate(_))
            | (Self::If(..), Self::If(..)) => true,
            _ => false,
        }
    }

    /// A term with the variant and literal data of `shape` over the
    /// sub-terms `operands`, moved out in order.
    fn rebuilt(
        shape: &Self,
        operands: &mut [Self],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let next = &mut operands.iter_mut().map(Self::take);
        Ok(match shape {
            Self::Bool(value) => Self::Bool(*value),
            Self::Cond(value) => Self::Cond(*value),
            Self::Int(value) => {
                Self::integer(value.value.checked_copy(bounds, storage)?, bounds, storage)?
            }
            Self::Real(value) => {
                Self::real(value.value.checked_copy(bounds, storage)?, bounds, storage)?
            }
            Self::Const(symbol) => Self::constant(symbol.value.clone(), bounds, storage)?,
            Self::Raw(text) => Self::raw(text.value.as_str(), bounds, storage)?,
            Self::Not(_) => Self::not(next.next().unwrap_or(Self::Cond(false)), bounds, storage)?,
            Self::Negate(_) => Self::Negate(Self::boxed(next, bounds, storage)?),
            Self::ToReal(_) => Self::ToReal(Self::boxed(next, bounds, storage)?),
            Self::Scale(factor, _) => Self::scaled(
                factor.value.checked_copy(bounds, storage)?,
                next.next().unwrap_or(Self::Cond(false)),
                bounds,
                storage,
            )?,
            Self::Modulo(_, divisor) => next.next().unwrap_or(Self::Cond(false)).modulo(
                divisor.value.checked_copy(bounds, storage)?,
                bounds,
                storage,
            )?,
            Self::Implies(..) => next.next().unwrap_or(Self::Cond(false)).implies(
                next.next().unwrap_or(Self::Cond(false)),
                bounds,
                storage,
            )?,
            Self::Equal(..) => next.next().unwrap_or(Self::Cond(false)).equal(
                next.next().unwrap_or(Self::Cond(false)),
                bounds,
                storage,
            )?,
            Self::Compare(op, ..) => next.next().unwrap_or(Self::Cond(false)).compare(
                *op,
                next.next().unwrap_or(Self::Cond(false)),
                bounds,
                storage,
            )?,
            Self::Subtract(..) => next.next().unwrap_or(Self::Cond(false)).minus(
                next.next().unwrap_or(Self::Cond(false)),
                bounds,
                storage,
            )?,
            Self::Product(..) => Self::Product(
                Self::boxed(next, bounds, storage)?,
                Self::boxed(next, bounds, storage)?,
            ),
            Self::Quotient(..) => Self::Quotient(
                Self::boxed(next, bounds, storage)?,
                Self::boxed(next, bounds, storage)?,
            ),
            Self::If(..) => Self::If(
                Self::boxed(next, bounds, storage)?,
                Self::boxed(next, bounds, storage)?,
                Self::boxed(next, bounds, storage)?,
            ),
            Self::And(_) => Self::and(next, bounds, storage)?,
            Self::Or(_) => Self::or(next, bounds, storage)?,
            Self::Add(_) => Self::add(next, bounds, storage)?,
        })
    }

    /// The next of `next`, boxed; a missing sub-term (a shape with more
    /// slots than operands given, never built) is the leaf `false`.
    fn boxed(
        next: &mut impl Iterator<Item = Self>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SharedTerm, Stop> {
        SharedTerm::admitted(next.next().unwrap_or(Self::Cond(false)), bounds, storage)
    }

    /// Whether the term holds no sub-term slot (a literal or a constant).
    const fn is_leaf(&self) -> bool {
        matches!(
            self,
            Self::Bool(_)
                | Self::Cond(_)
                | Self::Int(_)
                | Self::Real(_)
                | Self::Const(_)
                | Self::Raw(_)
        )
    }
}

/// A piece of output still to be written by an iterative printer.
enum Piece<'t> {
    Term(&'t Term),
    Operands(&'t [SharedTerm]),
    Text(&'static str),
    Integer(&'t Integer),
}

struct PrintStack<'t> {
    pieces: Vec<Piece<'t>>,
    lease: Option<StorageLease>,
}

impl<'t> PrintStack<'t> {
    fn extend<const N: usize>(&mut self, pieces: [Piece<'t>; N]) -> Result<(), Stop> {
        if let Some(lease) = &mut self.lease {
            let needed = self.pieces.len().saturating_add(N);
            if needed > self.pieces.capacity() {
                let capacity = needed.max(self.pieces.capacity().saturating_mul(2));
                let bytes = capacity.saturating_mul(size_of::<Piece<'t>>());
                lease.resize(length_amount(bytes))?;
                self.pieces
                    .try_reserve_exact(capacity - self.pieces.len())
                    .map_err(|_| {
                        Stop::Physical(PhysicalStop::Allocation {
                            requested_bytes: bytes,
                        })
                    })?;
                lease.resize(length_amount(
                    self.pieces
                        .capacity()
                        .saturating_mul(size_of::<Piece<'t>>()),
                ))?;
            }
        }
        self.pieces.extend(pieces);
        Ok(())
    }
}

impl Drop for Term {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |term, out| term.release_operands(out));
    }
}

/// The copy of a term, built bottom up on the fold's heap stack, its
/// integers copied under the bounds and storage it holds.
struct Copying<'t, 'b> {
    bounds: &'b Bounds,
    storage: &'b StorageBudget,
    term: PhantomData<&'t Term>,
}

impl<'t> Fold for Copying<'t, '_> {
    type Node = &'t Term;
    type Frame = &'t Term;
    type Out = Term;
    type Err = Stop;

    fn enter(
        &mut self,
        term: &'t Term,
        kids: &mut Kids<'_, '_, &'t Term>,
    ) -> Result<Entered<&'t Term, Term>, Self::Err> {
        if term.is_leaf() {
            return Ok(Entered::Done(Term::rebuilt(
                term,
                &mut [],
                self.bounds,
                self.storage,
            )?));
        }
        kids.extend(term.operands());
        Ok(Entered::Open(term))
    }

    fn exit(&mut self, term: &'t Term, kids: &mut [Term]) -> Result<Term, Self::Err> {
        Term::rebuilt(term, kids, self.bounds, self.storage)
    }
}

impl Term {
    /// A copy of this term, walked on a heap stack, its integers copied under
    /// `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of an integer copy.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        fold(
            &mut Copying {
                bounds,
                storage,
                term: PhantomData,
            },
            self,
        )
    }

    /// Copies of `terms` in order, each under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn copies<'t>(
        terms: impl IntoIterator<Item = &'t Self>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ChargedTerms, Stop> {
        let mut copied = ChargedTerms::new(storage)?;
        for term in terms {
            copied.push(term.checked_copy(bounds, storage)?)?;
        }
        Ok(copied)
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

impl Eq for Term {}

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
                Term::Int(value) | Term::Real(value) => {
                    DebugNode::tuple(name, [DebugField::Value(&value.value)])
                }
                Term::Const(symbol) => DebugNode::tuple(name, [DebugField::Value(&symbol.value)]),
                Term::Raw(text) => DebugNode::tuple(name, [DebugField::Value(&text.value)]),
                Term::Not(inner) | Term::Negate(inner) | Term::ToReal(inner) => {
                    DebugNode::tuple(name, [DebugField::Node(&**inner)])
                }
                Term::And(terms) | Term::Or(terms) | Term::Add(terms) => DebugNode::tuple(
                    name,
                    [DebugField::Nodes(
                        terms.iter().map(|term| &**term).collect(),
                    )],
                ),
                Term::Implies(left, right)
                | Term::Equal(left, right)
                | Term::Subtract(left, right)
                | Term::Product(left, right)
                | Term::Quotient(left, right) => DebugNode::tuple(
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

fn print_number(
    value: &Integer,
    suffix: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
    emit: &mut impl FnMut(&str) -> Result<bool, Stop>,
) -> Result<bool, Stop> {
    let text = value.to_decimal_text(bounds, storage)?;
    match text.as_str().strip_prefix('-') {
        Some(magnitude) => Ok(emit("(- ")? && emit(magnitude)? && emit(suffix)? && emit(")")?),
        None => Ok(emit(text.as_str())? && emit(suffix)?),
    }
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
pub fn symbol(name: &str) -> Result<String, SmtEncodingRefusal> {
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
pub const MAX_SCRIPT_BYTES: usize = 1 << 28;

/// Grow `text` to hold `additional` more bytes, the new capacity reserved on
/// `held` before the buffer grows.
///
/// # Errors
/// The stop of the reservation, or the allocator's denial.
pub(crate) fn grow_text(
    text: &mut String,
    held: &mut StorageLease,
    additional: usize,
) -> Result<(), Stop> {
    let needed =
        text.len()
            .checked_add(additional)
            .ok_or(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }))?;
    if needed <= text.capacity() {
        return Ok(());
    }
    let target = needed.max(text.capacity().saturating_mul(2));
    let others = held.bytes().saturating_sub(length_amount(text.capacity()));
    held.resize(others.saturating_add(length_amount(target)))?;
    text.try_reserve_exact(target - text.len()).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: target,
        })
    })
}

/// A `QF_LIA` script: the declarations and the assertions of one query, kept
/// in their printed form so that its size is known as it grows, every byte
/// of it reserved from the caller's storage before the text grows.
#[derive(Debug)]
pub struct Script {
    text: String,
    held: StorageLease,
    declared: usize,
    max_bytes: u64,
    exceeded: bool,
    stream_terms: bool,
}

impl Script {
    /// A script with its `(set-logic QF_LIA)` command, held in `storage`.
    ///
    /// # Errors
    /// The stop of the reservation.
    pub fn new(storage: &StorageBudget) -> Result<Self, Stop> {
        Self::with_max_bytes(MAX_SCRIPT_BYTES as u64, storage)
    }

    pub(crate) fn new_lia(storage: &StorageBudget) -> Result<Self, Stop> {
        Self::with_lia(MAX_SCRIPT_BYTES as u64, storage)
    }

    /// A script with the caller's byte limit and its `(set-logic QF_LIA)`
    /// command, held in `storage`.
    ///
    /// # Errors
    /// The stop of the reservation.
    pub fn with_max_bytes(max_bytes: u64, storage: &StorageBudget) -> Result<Self, Stop> {
        Self::with_prelude("(set-logic QF_LIA)\n", max_bytes, storage)
    }

    /// A script using linear integer arithmetic with quantifiers.
    #[implements("FR-315-AC-69", "FR-315-AC-70")]
    pub(crate) fn with_lia(max_bytes: u64, storage: &StorageBudget) -> Result<Self, Stop> {
        Self::with_prelude("(set-logic LIA)\n", max_bytes, storage)
    }

    /// An exact-model script with quantified parameter failure witnesses.
    #[implements("FR-315-AC-70")]
    pub(crate) fn exact_model_quantified(
        max_bytes: u64,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let mut script = Self::with_prelude("(set-logic ALL)\n", max_bytes, storage)?;
        script.stream_terms = true;
        Ok(script)
    }

    pub(super) fn exact_tuple(max_bytes: u64, storage: &StorageBudget) -> Result<Self, Stop> {
        Self::with_prelude("(set-logic QF_NRA)\n", max_bytes, storage)
    }

    pub(super) fn exact_model(max_bytes: u64, storage: &StorageBudget) -> Result<Self, Stop> {
        let mut script = Self::with_prelude("(set-logic QF_NIRA)\n", max_bytes, storage)?;
        script.stream_terms = true;
        Ok(script)
    }

    fn with_prelude(prelude: &str, max_bytes: u64, storage: &StorageBudget) -> Result<Self, Stop> {
        let mut script = Self {
            text: String::new(),
            held: storage.reserve(0)?,
            declared: 0,
            max_bytes,
            exceeded: false,
            stream_terms: false,
        };
        script.push(&[prelude])?;
        Ok(script)
    }

    pub(super) fn copy_prelude(&self, storage: &StorageBudget) -> Result<Self, Stop> {
        let mut script = Self::with_prelude(&self.text, self.max_bytes, storage)?;
        script.declared = self.declared;
        script.exceeded = self.exceeded;
        script.stream_terms = self.stream_terms;
        Ok(script)
    }

    pub(super) fn define_tuple_real(
        &mut self,
        name: &str,
        term: &Term,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), Stop> {
        self.begin_tuple_binding(name, "Real")?;
        self.print_tuple_term(term, bounds, storage)?;
        self.end_tuple_binding()
    }

    pub(super) fn begin_tuple_binding(&mut self, name: &str, sort: &str) -> Result<(), Stop> {
        self.push(&["(define-fun ", name, " () ", sort, " "])
    }

    pub(super) fn end_tuple_binding(&mut self) -> Result<(), Stop> {
        self.push(&[")\n"])?;
        self.declared += 1;
        Ok(())
    }

    pub(super) fn assert_tuple(
        &mut self,
        term: &Term,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), Stop> {
        self.push(&["(assert "])?;
        self.print_tuple_term(term, bounds, storage)?;
        self.push(&[")\n"])
    }

    pub(super) fn print_tuple_term(
        &mut self,
        term: &Term,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), Stop> {
        if self.exceeded {
            return Ok(());
        }
        term.print(bounds, storage, Some(storage.reserve(0)?), |piece| {
            self.push(&[piece])?;
            Ok(!self.exceeded)
        })
    }

    /// Append `pieces` as one command, or mark the script exceeded when the
    /// command would pass the byte limit.
    pub(super) fn push(&mut self, pieces: &[&str]) -> Result<(), Stop> {
        let length = pieces
            .iter()
            .fold(0_usize, |total, piece| total.saturating_add(piece.len()));
        if self.room(length)? {
            for piece in pieces {
                self.text.push_str(piece);
            }
        }
        Ok(())
    }

    /// Whether a command of `length` bytes fits the byte limit, with room
    /// for it reserved and allocated when it does; the script is marked
    /// exceeded when it does not.
    fn room(&mut self, length: usize) -> Result<bool, Stop> {
        if self.exceeded {
            return Ok(false);
        }
        let next = self.text.len().saturating_add(length);
        if u64::try_from(next).unwrap_or(u64::MAX) > self.max_bytes {
            self.exceeded = true;
            return Ok(false);
        }
        grow_text(&mut self.text, &mut self.held, length)?;
        Ok(true)
    }

    /// Declare the constant `symbol` of `sort`, after the ones declared so
    /// far. Declarations precede every assertion.
    ///
    /// # Errors
    /// The stop of the reservation.
    pub fn declare(&mut self, symbol: &str, sort: Sort) -> Result<(), Stop> {
        self.declared += 1;
        self.push(&["(declare-const ", symbol, " ", sort.spelling(), ")\n"])
    }

    /// Assert `term` after the assertions so far, its integers spelled under
    /// `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of an integer spelling or of the reservation.
    pub fn assert(
        &mut self,
        term: &Term,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), Stop> {
        if self.exceeded {
            return Ok(());
        }
        if self.stream_terms {
            return self.assert_tuple(term, bounds, storage);
        }
        self.assert_text(&term.text(bounds, storage)?)
    }

    /// Assert the already printed term `printed`.
    ///
    /// # Errors
    /// The stop of the reservation.
    pub fn assert_text(&mut self, printed: &str) -> Result<(), Stop> {
        self.push(&["(assert ", printed, ")\n"])
    }

    /// Assert the printed disjunction or conjunction `head` of `parts`
    /// (FR-315 "Canonical printing"): one part prints as itself and none as
    /// `empty`.
    ///
    /// # Errors
    /// The stop of the reservation.
    pub(crate) fn assert_joined(
        &mut self,
        head: &str,
        parts: &[ChargedText],
        empty: &str,
    ) -> Result<(), Stop> {
        match parts {
            [] => self.assert_text(empty),
            [only] => self.assert_text(only),
            _ => {
                let length = parts.iter().fold(
                    "(assert ())\n".len().saturating_add(head.len()),
                    |total, part| total.saturating_add(part.len()).saturating_add(1),
                );
                if self.room(length)? {
                    self.text.push_str("(assert (");
                    self.text.push_str(head);
                    for part in parts {
                        self.text.push(' ');
                        self.text.push_str(part);
                    }
                    self.text.push_str("))\n");
                }
                Ok(())
            }
        }
    }

    /// The number of constants declared so far.
    pub const fn declared(&self) -> usize {
        self.declared
    }

    /// Whether a command would have passed [`MAX_SCRIPT_BYTES`].
    pub const fn exceeded(&self) -> bool {
        self.exceeded
    }

    /// Whether the canonical closing command would exceed the byte limit.
    pub fn closing_command_exceeded(&self) -> bool {
        self.exceeded
            || u64::try_from(self.text.len().saturating_add(CLOSING.len())).unwrap_or(u64::MAX)
                > self.max_bytes
    }

    /// The canonical printing: `(set-logic QF_LIA)`, the declarations in the
    /// order given, one `assert` per assertion, then `(check-sat)`.
    ///
    /// # Errors
    /// The stop of the reservation for the closing command.
    pub fn render(mut self) -> Result<Vec<u8>, Stop> {
        grow_text(&mut self.text, &mut self.held, CLOSING.len())?;
        self.text.push_str(CLOSING);
        Ok(self.text.into_bytes())
    }
}

/// The command that closes every script.
const CLOSING: &str = "(check-sat)\n";

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    mod stack_tests;

    pub(super) use crate::test_support::roomy;

    fn text(term: &Term) -> ChargedText {
        let (bounds, storage) = crate::test_support::context();
        term.text(&bounds, &storage).expect("the fixture spells")
    }

    /// A copy of `term` under the fixture's roomy context.
    pub(super) fn copy(term: &Term) -> Term {
        let (bounds, storage) = crate::test_support::context();
        term.checked_copy(&bounds, &storage)
            .expect("the fixture copies")
    }

    /// FR-315 "canonical printing": negative integers print as `(- n)`.
    #[trace("TC-900", "FR-315-AC-1")]
    #[test]
    fn negative_literals_print_as_a_negation() {
        let (bounds, storage) = crate::test_support::context();
        assert_eq!(
            text(&Term::int(-3, &bounds, &storage).expect("integer fits")),
            "(- 3)"
        );
        assert_eq!(
            text(&Term::int(3, &bounds, &storage).expect("integer fits")),
            "3"
        );
    }

    /// Conjunction drops `true` and short-circuits on `false`, and nested
    /// conjunctions stay nested.
    #[trace("TC-900", "FR-315-AC-1")]
    #[test]
    fn conjunctions_fold_constants_and_stay_nested() {
        let (bounds, storage) = crate::test_support::context();
        let a = Term::constant("a", &bounds, &storage).expect("symbol fits");
        let b = Term::constant("b", &bounds, &storage).expect("symbol fits");
        assert_eq!(
            Term::all([Term::truth(true), copy(&a)], &bounds, &storage).expect("and fits"),
            a
        );
        assert!(Term::all([copy(&a), Term::truth(false)], &bounds, &storage)
            .expect("and fits")
            .is_truth(false));
        let nested = Term::all(
            [
                Term::all([copy(&a), copy(&b)], &bounds, &storage).expect("nested and fits"),
                copy(&a),
            ],
            &bounds,
            &storage,
        )
        .expect("and fits");
        assert_eq!(text(&nested), "(and (and a b) a)");
        assert_eq!(
            text(&Term::any([a, b], &bounds, &storage).expect("or fits")),
            "(or a b)"
        );
    }

    /// `Debug` writes the form a derived `Debug` writes, from a loop.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn debug_writes_the_derived_form() {
        let (bounds, storage) = crate::test_support::context();
        let symbol = |name| Term::constant(name, &bounds, &storage).expect("symbol fits");
        let integer = |value| Term::int(value, &bounds, &storage).expect("integer fits");
        let term = Term::not(symbol("a"), &bounds, &storage)
            .expect("not fits")
            .select(
                Term::add([integer(1), Term::Cond(true)], &bounds, &storage).expect("add fits"),
                Term::scaled(Integer::from(2_i64), Term::Bool(false), &bounds, &storage)
                    .expect("scale fits")
                    .compare(
                        Comparison::Less,
                        Term::and([], &bounds, &storage)
                            .expect("and fits")
                            .modulo(Integer::from(3_i64), &bounds, &storage)
                            .expect("modulo fits"),
                        &bounds,
                        &storage,
                    )
                    .expect("compare fits"),
                &bounds,
                &storage,
            )
            .expect("if fits");
        let integer = |value: i64| format!("{:?}", Integer::from(value));
        assert_eq!(
            format!("{term:?}"),
            format!(
                "If(Not(Const(\"a\")), Add([Int({}), Cond(true)]), Compare(Less, Scale({}, \
                 Bool(false)), Modulo(And([]), {})))",
                integer(1),
                integer(2),
                integer(3)
            )
        );
        let mirror = derived(&term);
        assert_eq!(format!("{term:?}"), format!("{mirror:?}"));
        assert_eq!(format!("{term:#?}"), format!("{mirror:#?}"));
        assert_eq!(format!("{term:x?}"), format!("{mirror:x?}"));
    }

    /// An integer as the oracle holds it: written with the integer's own
    /// `Debug` under the caller's flags, equal when its `Debug` form is.
    #[derive(Clone, Copy)]
    pub(super) struct Shown<'t>(&'t Integer);

    impl std::fmt::Debug for Shown<'_> {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            std::fmt::Debug::fmt(self.0, f)
        }
    }

    impl PartialEq for Shown<'_> {
        fn eq(&self, other: &Self) -> bool {
            format!("{:?}", self.0) == format!("{:?}", other.0)
        }
    }

    impl Eq for Shown<'_> {}

    fn shown(value: &Integer) -> Shown<'_> {
        Shown(value)
    }

    /// The derived `Debug` of a term, kept as the hand form's oracle.
    #[allow(
        dead_code,
        reason = "the fields are read through the derived trait oracles"
    )]
    #[derive(Clone, Debug, Eq, PartialEq)]
    enum Derived<'t> {
        Bool(bool),
        Cond(bool),
        Int(Shown<'t>),
        Real(Shown<'t>),
        Const(&'t str),
        Raw(&'t str),
        Not(Box<Derived<'t>>),
        And(Vec<Derived<'t>>),
        Or(Vec<Derived<'t>>),
        Implies(Box<Derived<'t>>, Box<Derived<'t>>),
        Equal(Box<Derived<'t>>, Box<Derived<'t>>),
        Compare(Comparison, Box<Derived<'t>>, Box<Derived<'t>>),
        Add(Vec<Derived<'t>>),
        Subtract(Box<Derived<'t>>, Box<Derived<'t>>),
        Negate(Box<Derived<'t>>),
        Scale(Shown<'t>, Box<Derived<'t>>),
        Product(Box<Derived<'t>>, Box<Derived<'t>>),
        Quotient(Box<Derived<'t>>, Box<Derived<'t>>),
        ToReal(Box<Derived<'t>>),
        Modulo(Box<Derived<'t>>, Shown<'t>),
        If(Box<Derived<'t>>, Box<Derived<'t>>, Box<Derived<'t>>),
    }

    fn derived<'t>(term: &'t Term) -> Derived<'t> {
        let boxed = |term: &'t Term| Box::new(derived(term));
        let all = |terms: &'t [SharedTerm]| terms.iter().map(|term| derived(term)).collect();
        match term {
            Term::Bool(value) => Derived::Bool(*value),
            Term::Cond(value) => Derived::Cond(*value),
            Term::Int(value) => Derived::Int(shown(&value.value)),
            Term::Real(value) => Derived::Real(shown(&value.value)),
            Term::Const(symbol) => Derived::Const(symbol.value.as_str()),
            Term::Raw(text) => Derived::Raw(text.value.as_str()),
            Term::Not(inner) => Derived::Not(boxed(inner)),
            Term::And(terms) => Derived::And(all(terms)),
            Term::Or(terms) => Derived::Or(all(terms)),
            Term::Implies(left, right) => Derived::Implies(boxed(left), boxed(right)),
            Term::Equal(left, right) => Derived::Equal(boxed(left), boxed(right)),
            Term::Compare(op, left, right) => Derived::Compare(*op, boxed(left), boxed(right)),
            Term::Add(terms) => Derived::Add(all(terms)),
            Term::Subtract(left, right) => Derived::Subtract(boxed(left), boxed(right)),
            Term::Negate(inner) => Derived::Negate(boxed(inner)),
            Term::Scale(factor, inner) => Derived::Scale(shown(&factor.value), boxed(inner)),
            Term::Product(left, right) => Derived::Product(boxed(left), boxed(right)),
            Term::Quotient(left, right) => Derived::Quotient(boxed(left), boxed(right)),
            Term::ToReal(inner) => Derived::ToReal(boxed(inner)),
            Term::Modulo(inner, divisor) => Derived::Modulo(boxed(inner), shown(&divisor.value)),
            Term::If(condition, then, otherwise) => {
                Derived::If(boxed(condition), boxed(then), boxed(otherwise))
            }
        }
    }

    /// A quoted symbol is used only when the name needs it, and a name a
    /// quoted symbol cannot hold is refused.
    #[trace("TC-900", "FR-315-AC-3")]
    #[test]
    fn symbols_quote_only_when_needed() {
        assert_eq!(symbol("s0.c.value").as_deref(), Ok("s0.c.value"));
        assert_eq!(symbol("s0.a b.value").as_deref(), Ok("|s0.a b.value|"));
        assert!(symbol("a|b").is_err());
    }

    /// The script prints the logic first and `(check-sat)` last, each
    /// command on its own line.
    #[trace("TC-900", "FR-315-AC-1")]
    #[test]
    fn a_script_prints_in_canonical_order() {
        let (bounds, storage) = crate::test_support::context();
        let mut script = Script::new(&storage).expect("room for the logic");
        script
            .declare("x", Sort::Int)
            .expect("room for a declaration");
        script
            .assert(
                &Term::constant("x", &bounds, &storage)
                    .expect("symbol fits")
                    .equal(
                        Term::int(0, &bounds, &storage).expect("integer fits"),
                        &bounds,
                        &storage,
                    )
                    .expect("equality fits"),
                &bounds,
                &storage,
            )
            .expect("room for an assertion");
        assert_eq!(
            String::from_utf8(script.render().expect("room to close")).expect("UTF-8"),
            "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= x 0))\n(check-sat)\n"
        );
    }
}
