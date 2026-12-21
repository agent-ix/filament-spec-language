// SPDX-License-Identifier: AGPL-3.0-or-later
//! Iterative `Eq`, `Ord`, `Hash`, `Debug` and `Drop` for [`Term`], and an
//! iterative `Drop` for [`Sexpr`] (ADR-030 D-1.2, FR-356-AC-5).
//!
//! A term nests as deeply as the proof text it was read from, so the derived
//! traits, which recurse once per level, overflow the native stack on a deep
//! input. Each walk here keeps its pending work on a heap stack instead.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use filament_walk::drop_children;
use ix_trace_rs::implements;

use super::{Sexpr, Term};

/// The position of a variant in declaration order, which the derived `Ord`
/// compares first.
fn rank(term: &Term) -> u8 {
    match term {
        Term::Symbol(_) => 0,
        Term::Number { .. } => 1,
        Term::App(..) => 2,
        Term::Binder { .. } => 3,
        Term::Other(_) => 4,
    }
}

impl PartialEq for Term {
    #[implements("FR-356-AC-5")]
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((left, right)) = stack.pop() {
            if std::ptr::eq(left, right) {
                continue;
            }
            match (left, right) {
                (Term::Symbol(x), Term::Symbol(y)) | (Term::Other(x), Term::Other(y)) => {
                    if x != y {
                        return false;
                    }
                }
                (
                    Term::Number { value, real },
                    Term::Number {
                        value: other_value,
                        real: other_real,
                    },
                ) => {
                    if value != other_value || real != other_real {
                        return false;
                    }
                }
                (Term::App(f, xs), Term::App(g, ys)) => {
                    if f != g || xs.len() != ys.len() {
                        return false;
                    }
                    stack.extend(xs.iter().zip(ys).map(|(x, y)| (&**x, &**y)));
                }
                (
                    Term::Binder {
                        quantifier,
                        vars,
                        body,
                    },
                    Term::Binder {
                        quantifier: other_quantifier,
                        vars: other_vars,
                        body: other_body,
                    },
                ) => {
                    if quantifier != other_quantifier || vars != other_vars {
                        return false;
                    }
                    stack.push((&**body, &**other_body));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for Term {}

/// One comparison still to make, in the order the derived `Ord` makes it.
enum Job<'t> {
    Pair(&'t Term, &'t Term),
    Lengths(usize, usize),
}

impl Ord for Term {
    #[implements("FR-356-AC-5")]
    fn cmp(&self, other: &Self) -> Ordering {
        let mut stack = vec![Job::Pair(self, other)];
        while let Some(job) = stack.pop() {
            let ordering = match job {
                Job::Lengths(left, right) => left.cmp(&right),
                Job::Pair(left, right) => {
                    if std::ptr::eq(left, right) {
                        continue;
                    }
                    match (left, right) {
                        (Term::Symbol(x), Term::Symbol(y)) | (Term::Other(x), Term::Other(y)) => {
                            x.cmp(y)
                        }
                        (
                            Term::Number { value, real },
                            Term::Number {
                                value: other_value,
                                real: other_real,
                            },
                        ) => value
                            // A key order over the reduced parts, which
                            // agrees with equality; never a numeric order.
                            .numerator()
                            .cmp(other_value.numerator())
                            .then_with(|| value.denominator().cmp(other_value.denominator()))
                            .then(real.cmp(other_real)),
                        (Term::App(f, xs), Term::App(g, ys)) => {
                            stack.push(Job::Lengths(xs.len(), ys.len()));
                            stack.extend(xs.iter().zip(ys).rev().map(|(x, y)| Job::Pair(x, y)));
                            f.cmp(g)
                        }
                        (
                            Term::Binder {
                                quantifier,
                                vars,
                                body,
                            },
                            Term::Binder {
                                quantifier: other_quantifier,
                                vars: other_vars,
                                body: other_body,
                            },
                        ) => {
                            stack.push(Job::Pair(body, other_body));
                            quantifier
                                .cmp(other_quantifier)
                                .then_with(|| vars.cmp(other_vars))
                        }
                        _ => rank(left).cmp(&rank(right)),
                    }
                }
            };
            if ordering != Ordering::Equal {
                return ordering;
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for Term {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for Term {
    #[implements("FR-356-AC-5")]
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut stack = vec![self];
        while let Some(term) = stack.pop() {
            rank(term).hash(state);
            match term {
                Term::Symbol(name) | Term::Other(name) => name.hash(state),
                Term::Number { value, real } => {
                    value.hash(state);
                    real.hash(state);
                }
                Term::App(head, args) => {
                    head.hash(state);
                    args.len().hash(state);
                    stack.extend(args.iter().rev().map(|arg| &**arg));
                }
                Term::Binder {
                    quantifier,
                    vars,
                    body,
                } => {
                    quantifier.hash(state);
                    vars.hash(state);
                    stack.push(body);
                }
            }
        }
    }
}

/// A piece of the text `Debug` writes: a term still to print, or text.
enum Piece<'t> {
    Term(&'t Term),
    Text(&'static str),
}

impl fmt::Debug for Term {
    #[implements("FR-356-AC-5")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut stack = vec![Piece::Term(self)];
        while let Some(piece) = stack.pop() {
            let term = match piece {
                Piece::Text(text) => {
                    f.write_str(text)?;
                    continue;
                }
                Piece::Term(term) => term,
            };
            match term {
                Term::Symbol(name) => write!(f, "Symbol({name:?})")?,
                Term::Other(text) => write!(f, "Other({text:?})")?,
                Term::Number { value, real } => {
                    write!(f, "Number {{ value: {value:?}, real: {real:?} }}")?;
                }
                Term::App(head, args) => {
                    write!(f, "App({head:?}, [")?;
                    stack.push(Piece::Text("])"));
                    for (index, arg) in args.iter().enumerate().rev() {
                        stack.push(Piece::Term(arg));
                        if index > 0 {
                            stack.push(Piece::Text(", "));
                        }
                    }
                }
                Term::Binder {
                    quantifier,
                    vars,
                    body,
                } => {
                    write!(
                        f,
                        "Binder {{ quantifier: {quantifier:?}, vars: {vars:?}, body: "
                    )?;
                    stack.push(Piece::Text(" }"));
                    stack.push(Piece::Term(body));
                }
            }
        }
        Ok(())
    }
}

/// Move the nested terms of `term` that have children of their own into
/// `out`, leaving `term` with only leaves below it. A child another owner
/// still shares is only released, not walked.
fn take_children(term: &mut Term, out: &mut Vec<Term>) {
    let mut take = |child: &mut Rc<Term>| {
        if matches!(**child, Term::App(..) | Term::Binder { .. }) {
            let placeholder = Rc::new(Term::Other(Rc::from("")));
            if let Ok(owned) = Rc::try_unwrap(std::mem::replace(child, placeholder)) {
                out.push(owned);
            }
        }
    };
    match term {
        Term::App(_, args) => args.iter_mut().for_each(&mut take),
        Term::Binder { body, .. } => take(body),
        Term::Symbol(_) | Term::Number { .. } | Term::Other(_) => {}
    }
}

impl Drop for Term {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, take_children);
    }
}

impl Drop for Sexpr {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |sexpr, out| {
            if let Sexpr::List(items) = sexpr {
                out.append(items);
            }
        });
    }
}
