// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rules of `inductive-enclosure` (FSpec FR-652 "Rules of
//! `inductive-enclosure`"): `box-shape`, `a`, `b`, `c`, `d`.

use fsl_semantics::check::{CheckedHybridClaim, CheckedHybridModel, LogicOp};
use ix_trace_rs::implements;

use super::super::exact::Formula;
use super::super::interval::{Interval, Tri};
use super::claim::{CapStatus, ClaimEval};
use super::machine::{copy_box, within, Bx, Def, Machine, ModelX};
use super::wire::{WireBox, ROOT};
use super::{names, reject, shaped, At, Fail, Rule};

fn box_pointer(model: &CheckedHybridModel, mode: usize) -> String {
    format!("{ROOT}/boxes/{}", model.modes[mode].name.as_str())
}

/// An obligation's state formula over `readings`, by Kleene's rules; `None`
/// when the formula holds a temporal operator.
#[implements("FR-356-AC-5")]
fn kleene(formula: &Formula, atoms: &[Tri]) -> Option<Tri> {
    let mut done: Vec<Tri> = Vec::new();
    for node in formula.post_order() {
        let value = match node {
            Formula::Atom(i) => atoms[*i],
            Formula::Not(_) => done.pop()?.not(),
            Formula::Logic(op, ..) => {
                let (b, a) = (done.pop()?, done.pop()?);
                match op {
                    LogicOp::And => a.and(b),
                    LogicOp::Or => a.or(b),
                    LogicOp::Implies => a.not().or(b),
                }
            }
            Formula::Unary { .. } | Formula::Binary { .. } => return None,
        };
        done.push(value);
    }
    done.pop()
}

#[implements("FR-356-AC-5")]
fn is_state(formula: &Formula) -> bool {
    formula.post_order().into_iter().all(|node| {
        matches!(
            node,
            Formula::Atom(_) | Formula::Not(_) | Formula::Logic(..)
        )
    })
}

/// The state formulas of the obligations of `formula` (`always φ`,
/// `always I φ`, or an `and` of them) when rule `d` admits the claim form.
#[implements("FR-356-AC-5")]
fn obligations<'f>(formula: &'f Formula, out: &mut Vec<&'f Formula>) -> bool {
    let mut pending = vec![formula];
    while let Some(node) = pending.pop() {
        match node {
            Formula::Logic(LogicOp::And, a, b) => pending.extend([&**b, &**a]),
            Formula::Unary {
                past: false,
                universal: true,
                operand,
                ..
            } => {
                if !is_state(operand) {
                    return false;
                }
                out.push(operand);
            }
            _ => return false,
        }
    }
    true
}

pub(super) fn check(
    machine: &mut Machine<'_, '_>,
    mx: &ModelX,
    model: &CheckedHybridModel,
    claim: &CheckedHybridClaim,
    boxes: &[WireBox],
) -> Result<(), Fail> {
    let variable_names = names(model);
    let n = mx.n;
    // 1: box-shape
    let mut enclosures: Vec<Bx> = Vec::with_capacity(boxes.len());
    for (mode, wire) in boxes.iter().enumerate() {
        machine.visit_box().at(&box_pointer(model, mode))?;
        match shaped(wire, &variable_names, machine.meter())? {
            Some(bx) => enclosures.push(bx),
            None => return reject(Rule::BoxShape, box_pointer(model, mode)),
        }
    }
    // 2: a
    for (mode, condition) in &mx.initial {
        let pointer = box_pointer(model, *mode);
        let invariant = &mx.modes[*mode].invariant;
        let Some(hull) = machine.hull(&[condition, invariant], n).at(&pointer)? else {
            continue;
        };
        let defined = machine.defined(condition, &hull).at(&pointer)?.is_yes()
            && machine.defined(invariant, &hull).at(&pointer)?.is_yes();
        if !defined || !within(&hull, &enclosures[*mode], machine.meter())? {
            return reject(Rule::A, pointer);
        }
    }
    // 3: b
    for (mode, x) in mx.modes.iter().enumerate() {
        let pointer = box_pointer(model, mode);
        let e = &enclosures[mode];
        for exp in x.rates.iter().chain(std::iter::once(&x.invariant)) {
            if !machine.defined(exp, e).at(&pointer)?.is_yes() {
                return reject(Rule::B, pointer);
            }
        }
        for rate in &x.rates {
            if !machine.strictly_decided(rate, e, false).at(&pointer)? {
                return reject(Rule::B, pointer);
            }
        }
        for i in 0..n {
            for upper in [false, true] {
                if machine.boundary_face(x, i, upper, e).at(&pointer)? {
                    continue;
                }
                let meter = machine.meter();
                let bound = if upper { &e[i].upper } else { &e[i].lower };
                let mut face = copy_box(e, meter)?;
                face[i] = match bound {
                    Some(bound) => Interval::point(meter.copy(bound)?, meter)?,
                    None => Interval::whole(),
                };
                let rate = machine.num(&x.rates[i], &face).at(&pointer)?;
                let inward = if upper {
                    rate.upper
                        .as_ref()
                        .is_some_and(|r| r.is_zero() || r.numerator().is_negative())
                } else {
                    rate.lower
                        .as_ref()
                        .is_some_and(|r| !r.numerator().is_negative())
                };
                if !inward {
                    return reject(Rule::B, pointer);
                }
            }
        }
    }
    // 4: c
    for (mode, x) in mx.modes.iter().enumerate() {
        let source = box_pointer(model, mode);
        for transition in &x.transitions {
            if !machine
                .defined(&transition.guard, &enclosures[mode])
                .at(&source)?
                .is_yes()
            {
                return reject(Rule::C, source);
            }
            let target = &mx.modes[transition.target];
            let Some((g, post)) = machine
                .fire(transition, &enclosures[mode], &target.invariant)
                .at(&source)?
            else {
                continue;
            };
            for (_, _, reset) in &transition.resets {
                if !machine.defined(reset, &g).at(&source)?.is_yes() {
                    return reject(Rule::C, source);
                }
            }
            if !within(&post, &enclosures[transition.target], machine.meter())? {
                return reject(Rule::C, box_pointer(model, transition.target));
            }
        }
    }
    // 5: d
    let eval = ClaimEval::build(machine, claim, n).at(ROOT)?;
    let mut states = Vec::new();
    if !obligations(&eval.formula, &mut states) {
        return reject(Rule::D, ROOT);
    }
    if eval.atoms.iter().any(|atom| {
        atom.any_node(|node| matches!(node, super::super::expand::Exp::Variable(i) if *i >= n))
    }) {
        return reject(Rule::D, ROOT);
    }
    for (mode, e) in enclosures.iter().enumerate() {
        let pointer = box_pointer(model, mode);
        let (ctx, status) = eval.context(machine, e, e).at(&pointer)?;
        if !matches!(status, CapStatus::Ok) {
            return reject(Rule::D, pointer);
        }
        let ext = ClaimEval::ext(e, &ctx.tail, machine.meter())?;
        if let Some(guard) = &eval.guard {
            if !machine.defined(guard, &ext).at(&pointer)?.is_yes() {
                return reject(Rule::D, pointer);
            }
        }
        let readings = eval.atoms_over(machine, e, &ctx).at(&pointer)?;
        if readings.iter().any(|(_, def)| !matches!(def, Def::Yes)) {
            return reject(Rule::D, pointer);
        }
        let values: Vec<Tri> = readings.iter().map(|(tri, _)| *tri).collect();
        for state in &states {
            if kleene(state, &values) != Some(Tri::True) {
                return reject(Rule::D, pointer);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::super::deep::{not_chain, on_small_stack, DEPTH};
    use super::*;

    /// TC-902: a 100,000-deep state formula is classified and read on a
    /// 512 KiB stack, and a 100,000-term `and` of obligations is collected.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn deep_state_formulas_are_read_on_a_small_stack() {
        on_small_stack(|| {
            let formula = not_chain(DEPTH);
            assert!(is_state(&formula));
            // An even number of negations leaves the atom's value.
            assert_eq!(kleene(&formula, &[Tri::True]), Some(Tri::True));
            let always = |operand: Formula| Formula::Unary {
                window: super::super::super::signal::Window {
                    lower: crate::hybrid_replay::q(0),
                    lower_open: false,
                    upper: None,
                    upper_open: false,
                },
                past: false,
                universal: true,
                operand: Box::new(operand),
            };
            let mut conjunction = always(Formula::Atom(0));
            for _ in 0..DEPTH {
                conjunction = Formula::Logic(
                    LogicOp::And,
                    Box::new(conjunction),
                    Box::new(always(Formula::Atom(0))),
                );
            }
            let mut out = Vec::new();
            assert!(obligations(&conjunction, &mut out));
            assert_eq!(out.len(), DEPTH + 1);
        });
    }
}
