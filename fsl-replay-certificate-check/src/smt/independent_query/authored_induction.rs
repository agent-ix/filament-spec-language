// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reconstruct the two FR-1064 proof obligations from the admitted V2 selection.

#[cfg(feature = "test-support")]
mod exact;
#[cfg(feature = "test-support")]
mod exact_domain;
mod read;

use super::script::{Comparison, Script, Sort, Term, MAX_SCRIPT_BYTES};
use crate::certificate::exact_ops::{self, Route};
use filament_contract_model::CheckedPackageV2;
use filament_exact::{length_amount, Integer, IntegerArithmetic, Stop, StorageLease};
use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;
use std::rc::Rc;

pub(crate) enum AuthoredQueryFailure {
    Selection,
    Unencodable,
    Stopped(Stop),
}

impl From<Stop> for AuthoredQueryFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

type Result<T> = std::result::Result<T, AuthoredQueryFailure>;

// The authored-induction fragment's finite expression projection ceiling.
const MAX_EXPRESSION_WORK: u64 = 1 << 16;

pub(crate) struct AuthoredQueries {
    pub(crate) parts: [Vec<u8>; 2],
    _held: StorageLease,
}

#[cfg(feature = "test-support")]
pub(crate) use exact::encode as encode_exact_authored_queries;

#[implements("FR-1051-AC-20", "FR-1064-AC-12")]
pub(crate) fn encode_authored_queries(
    package: &CheckedPackageV2,
    occurrence: &OccurrenceKey,
    route: &dyn Route,
) -> Result<AuthoredQueries> {
    let mut meter = Meter {
        remaining: MAX_EXPRESSION_WORK,
        held: route.storage().reserve(0)?,
        route,
    };
    let selection = read::Selection::of(package, occurrence, &mut meter)?;
    let x = Term::constant("p0");
    let y = Term::constant("p1");
    let mut edge = selection
        .step
        .predicate(&[&x, &y], &selection, &mut meter)?;
    let shift = predecessor_offset(&edge, &x, &y, route)?;
    let previous = Term::constant("p0").minus(Term::Int(shift));
    let covered = selection
        .step
        .predicate(&[&previous, &x], &selection, &mut meter)?;
    let base = selection.base.predicate(&[&x], &selection, &mut meter)?;
    let property = selection
        .property
        .predicate(&[&x], &selection, &mut meter)?;
    let rank = selection.rank.integer(&[&x], &selection, &mut meter)?;
    let failing_base = Term::all([meter.copy(&base)?, !meter.copy(&property)?]);
    let missing_predecessor = Term::all([!base, !covered]);
    let base_rank = meter.copy(&rank)?;
    let negative_rank = meter.rank_branches(base_rank, Term::int(0), true)?;
    let base = Term::any(
        [failing_base, missing_predecessor]
            .into_iter()
            .chain(negative_rank),
    );

    let next_property = selection
        .property
        .predicate(&[&y], &selection, &mut meter)?;
    let next_rank = selection.rank.integer(&[&y], &selection, &mut meter)?;
    let guards = match &mut edge {
        Term::And(guards) => std::mem::take(guards),
        guard => vec![guard.take()],
    };
    let mut preservation = Vec::new();
    for guard in &guards {
        preservation.push(meter.copy(guard)?);
    }
    preservation.extend([property, !next_property]);
    let failing_preservation = Term::all(preservation);
    let bad_descent = Term::any(meter.rank_branches(rank, next_rank, false)?);
    let step = Term::any([
        failing_preservation,
        Term::all(guards.into_iter().chain([bad_descent])),
    ]);

    let mut parts = [Vec::new(), Vec::new()];
    let mut remaining = length_amount(MAX_SCRIPT_BYTES);
    for ((arity, predicate), part) in [(1, base), (2, step)].into_iter().zip(&mut parts) {
        meter.fund_print(&predicate)?;
        let mut script = Script::with_max_bytes(remaining);
        for name in ["p0", "p1"].into_iter().take(arity) {
            script.declare(name, Sort::Int);
        }
        script.assert(&predicate, route)?;
        if script.closing_command_exceeded() {
            return Err(AuthoredQueryFailure::Unencodable);
        }
        *part = script.render();
        remaining -= length_amount(part.len());
    }
    Ok(AuthoredQueries {
        parts,
        _held: meter.held,
    })
}

/// Only a conjunct of the original edge may determine the substitution.
fn predecessor_offset(term: &Term, x: &Term, y: &Term, route: &dyn Route) -> Result<Rc<Integer>> {
    let mut conjuncts = vec![term];
    while let Some(term) = conjuncts.pop() {
        route.bounds().poll()?;
        match term {
            Term::And(terms) => conjuncts.extend(terms.iter().rev()),
            Term::Equal(left, right) => {
                let affine = match (left.as_ref(), right.as_ref()) {
                    (next, affine) if next == y => affine,
                    (affine, next) if next == y => affine,
                    _ => continue,
                };
                if let Term::Add(terms) = affine {
                    match terms.as_slice() {
                        [symbol, Term::Int(shift)] | [Term::Int(shift), symbol] if symbol == x => {
                            return Ok(Rc::clone(shift));
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    Err(AuthoredQueryFailure::Unencodable)
}

struct Meter<'r> {
    route: &'r dyn Route,
    remaining: u64,
    held: StorageLease,
}

impl Meter<'_> {
    fn reserve(&mut self, bytes: u64) -> Result<()> {
        self.held.resize(self.held.bytes().saturating_add(bytes))?;
        Ok(())
    }

    fn visit(&mut self) -> Result<()> {
        self.route.bounds().poll()?;
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(AuthoredQueryFailure::Unencodable)?;
        self.reserve(256)
    }

    fn copy(&mut self, term: &Term) -> Result<Term> {
        let mut pending = vec![term];
        while let Some(node) = pending.pop() {
            self.visit()?;
            pending.extend(node.operands());
        }
        Ok(term.clone())
    }

    fn fund_print(&mut self, term: &Term) -> Result<()> {
        let mut pending = vec![term];
        // Fund both the term string and its copy in the canonical script.
        self.reserve(256)?;
        while let Some(node) = pending.pop() {
            self.route.bounds().poll()?;
            let digits = match node {
                Term::Int(value) | Term::Scale(value, _) => {
                    let text = value.to_decimal_text(self.route.bounds(), self.route.storage())?;
                    length_amount(text.as_str().len())
                }
                _ => 0,
            };
            self.reserve(64u64.saturating_add(4u64.saturating_mul(digits)))?;
            pending.extend(node.operands());
        }
        Ok(())
    }
}

/// The checker reads affine offsets directly from its own terms. The original
/// syntax of a term outside this fragment determines its canonical printing.
fn affine<'t>(mut term: &'t Term, route: &dyn Route) -> Result<Option<(Option<&'t str>, Integer)>> {
    let mut shifts = Vec::new();
    let variable = loop {
        route.bounds().poll()?;
        let (next, shift, subtract) = match term {
            Term::Const(name) => break Some(name.as_str()),
            Term::Int(value) => {
                shifts.push((value, false));
                break None;
            }
            Term::Add(parts) => match parts.as_slice() {
                [next, Term::Int(shift)] | [Term::Int(shift), next] => (next, shift, false),
                _ => return Ok(None),
            },
            Term::Subtract(next, shift) => match shift.as_ref() {
                Term::Int(value) => (next.as_ref(), value, true),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        shifts.push((shift, subtract));
        term = next;
    };
    let mut offset = Integer::zero();
    for (shift, subtract) in shifts.into_iter().rev() {
        offset = exact_ops::integer(
            if subtract {
                IntegerArithmetic::Subtract(&offset, shift)
            } else {
                IntegerArithmetic::Add(&offset, shift)
            },
            route,
        )?;
    }
    Ok(Some((variable, offset)))
}

fn integer_term(value: Integer) -> Term {
    Term::Int(Rc::new(value))
}

fn compare(left: Term, right: Term, strict: bool, route: &dyn Route) -> Result<Term> {
    let le = Comparison::LessOrEqual;
    if let (Some((lvar, lvalue)), Some((rvar, rvalue))) =
        (affine(&left, route)?, affine(&right, route)?)
    {
        let rvalue = if strict {
            exact_ops::integer(IntegerArithmetic::Subtract(&rvalue, &Integer::one()), route)?
        } else {
            rvalue
        };
        let subtract =
            |a: &Integer, b: &Integer| exact_ops::integer(IntegerArithmetic::Subtract(a, b), route);
        match (lvar, rvar) {
            (Some(left), None) => {
                return Ok(
                    Term::constant(left).compare(le, integer_term(subtract(&rvalue, &lvalue)?))
                )
            }
            (None, Some(right)) => {
                return Ok(
                    integer_term(subtract(&lvalue, &rvalue)?).compare(le, Term::constant(right))
                )
            }
            _ if lvar == rvar => return Ok(integer_term(lvalue).compare(le, integer_term(rvalue))),
            _ => {}
        }
    }
    let left = if strict {
        left.plus(Term::int(1))
    } else {
        left
    };
    Ok(left.compare(le, right))
}

impl Meter<'_> {
    /// Expand the checked conditional rank, retaining both branches and each
    /// guard in canonical left-to-right order.
    fn rank_branches(&mut self, left: Term, right: Term, strict: bool) -> Result<Vec<Term>> {
        let mut pending = vec![(left, right, Vec::<Term>::new())];
        let mut result = Vec::new();
        while let Some((mut left, mut right, mut guards)) = pending.pop() {
            self.visit()?;
            match (&mut left, &mut right) {
                (Term::If(condition, yes, no), _) => {
                    let (else_guards, then_guards) = self.guards(guards, condition.take())?;
                    pending.push((no.take(), self.copy(&right)?, else_guards));
                    pending.push((yes.take(), right, then_guards));
                }
                (_, Term::If(condition, yes, no)) => {
                    let (else_guards, then_guards) = self.guards(guards, condition.take())?;
                    pending.push((self.copy(&left)?, no.take(), else_guards));
                    pending.push((left, yes.take(), then_guards));
                }
                _ => {
                    let (left, right) = if strict { (left, right) } else { (right, left) };
                    guards.push(compare(left, right, strict, self.route)?);
                    result.push(Term::all(guards));
                }
            }
        }
        Ok(result)
    }

    fn guards(&mut self, mut guards: Vec<Term>, condition: Term) -> Result<(Vec<Term>, Vec<Term>)> {
        let mut otherwise = Vec::new();
        for guard in &guards {
            otherwise.push(self.copy(guard)?);
        }
        otherwise.push(!self.copy(&condition)?);
        guards.push(condition);
        Ok((otherwise, guards))
    }
}
