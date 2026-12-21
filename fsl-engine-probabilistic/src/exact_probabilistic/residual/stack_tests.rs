// SPDX-License-Identifier: AGPL-3.0-or-later
//! The walks over [`Source`], [`Nnf`] and [`Residual`] against the recursive
//! bodies they replaced, and on inputs 100,000 levels deep on a 512 KiB stack.

#[cfg(test)]
use filament_walk::drop_children;
use ix_trace_rs::trace;
#[cfg(test)]
use serde_json::{json, Value};
#[cfg(test)]
use std::cell::RefCell;
#[cfg(feature = "test-support")]
use super::read_key;

#[cfg(test)]
use super::{
    advance, chain_sum, decimal, has_clock_atom, has_operator, nnf, normalize, read as read_at,
    read_member, read_obligation, retag, shape, start, tail_truth, time_lock_value, EncodedBytes,
    KeyRefusal, Kind, Nnf, Obligation, Operands, Operator, Place, Residual,
};
use super::{
    encode, encode_bytes, jcs, monitor_key, pending_chain, Formula, Source, Window,
};

const DEPTH: usize = 100_000;
const SMALL_STACK: usize = 512 * 1024;

// --- The recursive bodies replaced, kept as oracles -----------------------

#[cfg(test)]
fn nnf_recursive(source: &Source, negated: bool, operators: &mut Vec<Option<Operator>>) -> Nnf {
    let pair = |left: &Source,
                right: &Source,
                left_negated: bool,
                right_negated: bool,
                operators: &mut Vec<Option<Operator>>| {
        let left = Box::new(nnf_recursive(left, left_negated, operators));
        let right = Box::new(nnf_recursive(right, right_negated, operators));
        (left, right)
    };
    match source {
        Source::Constant(value) => Nnf::Constant(*value != negated),
        Source::Atom { atom, clocked } => Nnf::Atom {
            atom: *atom,
            clocked: *clocked,
            negated,
        },
        Source::Not(operand) => nnf_recursive(operand, !negated, operators),
        Source::And(left, right) => {
            let (left, right) = pair(left, right, negated, negated, operators);
            if negated {
                Nnf::Or(left, right)
            } else {
                Nnf::And(left, right)
            }
        }
        Source::Or(left, right) => {
            let (left, right) = pair(left, right, negated, negated, operators);
            if negated {
                Nnf::And(left, right)
            } else {
                Nnf::Or(left, right)
            }
        }
        Source::Implies(left, right) => {
            let (left, right) = pair(left, right, !negated, negated, operators);
            if negated {
                Nnf::And(left, right)
            } else {
                Nnf::Or(left, right)
            }
        }
        Source::Eventually(window, body) | Source::Always(window, body) => {
            let occurrence = operators.len();
            operators.push(None);
            let body = nnf_recursive(body, negated, operators);
            let eventually = matches!(source, Source::Eventually(..));
            let kind = if eventually != negated {
                Kind::Eventually
            } else {
                Kind::Always
            };
            operators[occurrence] = Some(Operator {
                kind,
                window: *window,
                left: None,
                body,
            });
            Nnf::Operator(occurrence)
        }
        Source::Until(window, left, right) => {
            let occurrence = operators.len();
            operators.push(None);
            let left = nnf_recursive(left, negated, operators);
            let body = nnf_recursive(right, negated, operators);
            operators[occurrence] = Some(Operator {
                kind: if negated { Kind::Release } else { Kind::Until },
                window: *window,
                left: Some(left),
                body,
            });
            Nnf::Operator(occurrence)
        }
    }
}

#[cfg(test)]
fn has_operator_recursive(node: &Nnf) -> bool {
    match node {
        Nnf::Constant(_) | Nnf::Atom { .. } => false,
        Nnf::And(left, right) | Nnf::Or(left, right) => {
            has_operator_recursive(left) || has_operator_recursive(right)
        }
        Nnf::Operator(_) => true,
    }
}

#[cfg(test)]
fn has_clock_atom_recursive(node: &Nnf, formula: &Formula) -> bool {
    match node {
        Nnf::Constant(_) => false,
        Nnf::Atom { clocked, .. } => *clocked,
        Nnf::And(left, right) | Nnf::Or(left, right) => {
            has_clock_atom_recursive(left, formula) || has_clock_atom_recursive(right, formula)
        }
        Nnf::Operator(occurrence) => {
            let operator = &formula.operators[*occurrence];
            has_clock_atom_recursive(&operator.body, formula)
                || operator
                    .left
                    .as_ref()
                    .is_some_and(|left| has_clock_atom_recursive(left, formula))
        }
    }
}

#[cfg(test)]
fn chain_sum_recursive(node: &Nnf, formula: &Formula) -> u64 {
    match node {
        Nnf::Constant(_) | Nnf::Atom { .. } => 0,
        Nnf::And(left, right) | Nnf::Or(left, right) => {
            chain_sum_recursive(left, formula).max(chain_sum_recursive(right, formula))
        }
        Nnf::Operator(occurrence) => {
            let operator = &formula.operators[*occurrence];
            let below = operator
                .left
                .as_ref()
                .map_or(0, |left| chain_sum_recursive(left, formula))
                .max(chain_sum_recursive(&operator.body, formula));
            operator.window.upper.saturating_add(below)
        }
    }
}

#[cfg(test)]
fn tail_truth_recursive(
    formula: &Formula,
    node: &Nnf,
    letter: &dyn Fn(usize) -> bool,
) -> Option<bool> {
    match node {
        Nnf::Constant(value) => Some(*value),
        Nnf::Atom {
            atom,
            clocked,
            negated,
        } => (!clocked).then(|| letter(*atom) != *negated),
        Nnf::And(left, right) => {
            let (left, right) = (
                tail_truth_recursive(formula, left, letter),
                tail_truth_recursive(formula, right, letter),
            );
            if left == Some(false) || right == Some(false) {
                Some(false)
            } else if left == Some(true) && right == Some(true) {
                Some(true)
            } else {
                None
            }
        }
        Nnf::Or(left, right) => {
            let (left, right) = (
                tail_truth_recursive(formula, left, letter),
                tail_truth_recursive(formula, right, letter),
            );
            if left == Some(true) || right == Some(true) {
                Some(true)
            } else if left == Some(false) && right == Some(false) {
                Some(false)
            } else {
                None
            }
        }
        Nnf::Operator(occurrence) => {
            let operator = &formula.operators[*occurrence];
            let body = tail_truth_recursive(formula, &operator.body, letter);
            match operator.kind {
                Kind::Eventually | Kind::Until => (body == Some(false)).then_some(false),
                Kind::Always | Kind::Release => (body == Some(true)).then_some(true),
            }
        }
    }
}

/// The derived `Debug` of [`Source`] as it was, on a mirror type.
#[derive(Debug)]
#[allow(dead_code, reason = "the fields are read by the derived Debug")]
#[cfg(test)]
enum SourceMirror {
    Constant(bool),
    Atom { atom: usize, clocked: bool },
    Not(Box<SourceMirror>),
    And(Box<SourceMirror>, Box<SourceMirror>),
    Or(Box<SourceMirror>, Box<SourceMirror>),
    Implies(Box<SourceMirror>, Box<SourceMirror>),
    Eventually(Window, Box<SourceMirror>),
    Always(Window, Box<SourceMirror>),
    Until(Window, Box<SourceMirror>, Box<SourceMirror>),
}

#[cfg(test)]
fn source_mirror(source: &Source) -> SourceMirror {
    let m = |s: &Source| Box::new(source_mirror(s));
    match source {
        Source::Constant(value) => SourceMirror::Constant(*value),
        Source::Atom { atom, clocked } => SourceMirror::Atom {
            atom: *atom,
            clocked: *clocked,
        },
        Source::Not(a) => SourceMirror::Not(m(a)),
        Source::And(a, b) => SourceMirror::And(m(a), m(b)),
        Source::Or(a, b) => SourceMirror::Or(m(a), m(b)),
        Source::Implies(a, b) => SourceMirror::Implies(m(a), m(b)),
        Source::Eventually(w, a) => SourceMirror::Eventually(*w, m(a)),
        Source::Always(w, a) => SourceMirror::Always(*w, m(a)),
        Source::Until(w, a, b) => SourceMirror::Until(*w, m(a), m(b)),
    }
}

/// The derived `Debug` of [`Nnf`] as it was, on a mirror type.
#[derive(Debug)]
#[allow(dead_code, reason = "the fields are read by the derived Debug")]
#[cfg(test)]
enum NnfMirror {
    Constant(bool),
    Atom {
        atom: usize,
        clocked: bool,
        negated: bool,
    },
    And(Box<NnfMirror>, Box<NnfMirror>),
    Or(Box<NnfMirror>, Box<NnfMirror>),
    Operator(usize),
}

#[cfg(test)]
fn nnf_mirror(node: &Nnf) -> NnfMirror {
    let m = |n: &Nnf| Box::new(nnf_mirror(n));
    match node {
        Nnf::Constant(value) => NnfMirror::Constant(*value),
        Nnf::Atom {
            atom,
            clocked,
            negated,
        } => NnfMirror::Atom {
            atom: *atom,
            clocked: *clocked,
            negated: *negated,
        },
        Nnf::And(a, b) => NnfMirror::And(m(a), m(b)),
        Nnf::Or(a, b) => NnfMirror::Or(m(a), m(b)),
        Nnf::Operator(occurrence) => NnfMirror::Operator(*occurrence),
    }
}

// --- Generated inputs -----------------------------------------------------

/// A deterministic generator (xorshift), so a failure repeats.
#[cfg(test)]
struct Rng(u64);

#[cfg(test)]
impl Rng {
    fn next(&mut self, below: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % below
    }
}

#[cfg(test)]
fn generated(rng: &mut Rng, depth: u32) -> Source {
    let sub = |rng: &mut Rng| Box::new(generated(rng, depth - 1));
    let window = |rng: &mut Rng| {
        let lower = rng.next(3);
        Window::closed(lower, lower + rng.next(4))
    };
    if depth == 0 || rng.next(6) == 0 {
        return if rng.next(4) == 0 {
            Source::Constant(rng.next(2) == 0)
        } else {
            Source::Atom {
                atom: usize::try_from(rng.next(3)).expect("small"),
                clocked: rng.next(5) == 0,
            }
        };
    }
    match rng.next(7) {
        0 => Source::Not(sub(rng)),
        1 => Source::And(sub(rng), sub(rng)),
        2 => Source::Or(sub(rng), sub(rng)),
        3 => Source::Implies(sub(rng), sub(rng)),
        4 => Source::Eventually(window(rng), sub(rng)),
        5 => Source::Always(window(rng), sub(rng)),
        _ => Source::Until(window(rng), sub(rng), sub(rng)),
    }
}

/// Every FR-356 walk here agrees with its recursive body on generated sources.
#[trace("FR-356-AC-11")]
#[test]
fn the_walks_match_the_recursive_bodies_on_generated_sources() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for _ in 0..400 {
        let depth = u32::try_from(rng.next(9)).expect("small");
        let source = generated(&mut rng, depth);

        // Clone and Debug against the derived forms.
        let copy = source.clone();
        let derived = source_mirror(&source);
        assert_eq!(format!("{copy:?}"), format!("{derived:?}"));
        assert_eq!(format!("{copy:#?}"), format!("{derived:#?}"));

        // Normal form: the same tree, the same operator table, the same order.
        let mut old_operators = Vec::new();
        let old_root = nnf_recursive(&source, false, &mut old_operators);
        let mut new_operators = Vec::new();
        let new_root = nnf(&source, false, &mut new_operators);
        assert_eq!(
            format!("{:?}", nnf_mirror(&new_root)),
            format!("{old_root:?}")
        );
        assert_eq!(format!("{new_operators:?}"), format!("{old_operators:?}"));
        assert_eq!(
            format!("{new_root:#?}"),
            format!("{:#?}", nnf_mirror(&old_root))
        );
        let mut negated_new_operators = Vec::new();
        let negated_new = nnf(&source, true, &mut negated_new_operators);
        let mut negated_old_operators = Vec::new();
        let negated_old = nnf_recursive(&source, true, &mut negated_old_operators);
        assert_eq!(format!("{negated_new:?}"), format!("{negated_old:?}"));
        assert_eq!(
            format!("{negated_new_operators:?}"),
            format!("{negated_old_operators:?}")
        );
        let cloned = new_root.clone();
        assert_eq!(format!("{cloned:?}"), format!("{old_root:?}"));

        // The negated reads use the operator table of the negated source.
        let formula = Formula::of(&source);
        let negated = Formula::of(&Source::Not(Box::new(source.clone())));
        assert_eq!(format!("{:?}", negated.root), format!("{negated_old:?}"));
        for (formula, node) in [(&formula, &formula.root), (&negated, &negated.root)] {
            assert_eq!(has_operator(node), has_operator_recursive(node));
            assert_eq!(
                has_clock_atom(node, formula),
                has_clock_atom_recursive(node, formula)
            );
            assert_eq!(chain_sum(node, formula), chain_sum_recursive(node, formula));
            for letters in 0..8_u32 {
                let letter = |atom: usize| letters >> atom & 1 == 1;
                assert_eq!(
                    tail_truth(formula, node, &letter),
                    tail_truth_recursive(formula, node, &letter)
                );
            }
        }
        assert_eq!(
            formula.horizon(),
            chain_sum_recursive(&formula.root, &formula)
        );
    }
}

// --- A deep source --------------------------------------------------------

/// A source `DEPTH` levels deep that cycles through every operator, with a
/// constant at each branch and `clocked` at the bottom atom; its horizon is
/// two for each interval level.
#[cfg(test)]
fn deep_source(clocked: bool) -> Source {
    let window = || Window::closed(0, 2);
    let leaf = || Box::new(Source::Constant(true));
    let mut source = Source::Atom { atom: 0, clocked };
    for level in 0..DEPTH {
        let inner = Box::new(source);
        source = match level % 7 {
            0 => Source::Not(inner),
            1 => Source::And(inner, leaf()),
            2 => Source::Or(leaf(), inner),
            3 => Source::Implies(inner, leaf()),
            4 => Source::Eventually(window(), inner),
            5 => Source::Always(window(), inner),
            _ => Source::Until(window(), leaf(), inner),
        };
    }
    source
}

/// A 100,000-deep source is copied, written, put in normal form, read and
/// dropped on a 512 KiB stack, and the reads return what the levels give.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_source_runs_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let intervals = (0..DEPTH).filter(|level| level % 7 >= 4).count();
            let source = deep_source(true);
            let copy = source.clone();
            let text = format!("{copy:?}");
            assert!(text.starts_with("Eventually(Window {"));
            drop(copy);
            let formula = Formula::of(&source);
            assert_eq!(formula.operators.len(), intervals);
            assert!(!formula.in_fragment(), "the bottom atom reads a clock");
            assert_eq!(
                formula.horizon(),
                u64::try_from(2 * intervals).expect("fits")
            );
            let kept = formula.clone();
            assert_eq!(kept.operators.len(), intervals);
            assert!(format!("{:?}", kept.root).starts_with("Operator(0)"));
            drop(source);
            let unclocked = Formula::of(&deep_source(false));
            assert!(unclocked.in_fragment());
            assert!(has_operator(&unclocked.root));
            let truth = tail_truth(&unclocked, &unclocked.root, &|_| true);
            let expected =
                on_big_stack(|| tail_truth_recursive(&unclocked, &unclocked.root, &|_| true));
            assert_eq!(truth, expected);
            drop((formula, kept, unclocked));
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
}

/// Run `body` on a thread whose stack holds the recursive oracle at the
/// depth of the deep inputs.
#[cfg(test)]
fn on_big_stack<T: Send>(body: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(scope, body)
            .expect("the thread starts")
            .join()
            .expect("the recursive oracle fits its stack")
    })
}

/// A source of `DEPTH` And and Or levels, with a `not` on every tenth, and no
/// interval operator, so its normal form is itself `DEPTH` levels deep. The
/// constants leave the atom's value as the formula's: `p and true`,
/// `false or p`.
#[cfg(test)]
fn plain_source() -> Source {
    let mut source = Source::Atom {
        atom: 0,
        clocked: false,
    };
    for level in 0..DEPTH {
        if level % 10 == 0 {
            source = Source::Not(Box::new(source));
        }
        let inner = Box::new(source);
        source = if level % 2 == 0 {
            Source::And(inner, Box::new(Source::Constant(true)))
        } else {
            Source::Or(Box::new(Source::Constant(false)), inner)
        };
    }
    source
}

/// A 100,000-deep And/Or/Not source with no interval operator, whose normal
/// form is 100,000 deep, is copied, written, put in normal form, read and
/// dropped on a 512 KiB stack.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_plain_source_runs_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let source = plain_source();
            let copy = source.clone();
            let text = format!("{source:?}");
            assert_eq!(format!("{copy:?}"), text);
            assert!(text.starts_with("Or(Constant(false), "));
            drop(copy);
            let formula = Formula::of(&source);
            drop(source);
            assert!(formula.operators.is_empty());
            assert!(!has_operator(&formula.root));
            assert!(!has_clock_atom(&formula.root, &formula));
            assert!(formula.in_fragment());
            assert_eq!(formula.horizon(), 0);
            let kept = formula.clone();
            let form = format!("{:?}", formula.root);
            assert_eq!(format!("{:?}", kept.root), form);
            assert!(form.starts_with("Or(Constant(false), "));
            // The atom is true and only the `not`s change it: one per tenth level.
            let nots = (0..DEPTH).filter(|level| level % 10 == 0).count();
            let expected = Some(nots % 2 == 0);
            assert_eq!(tail_truth(&formula, &formula.root, &|_| true), expected);
            // The recursive oracle, on a stack that holds it, writes the same.
            let mirror = on_big_stack(|| format!("{:?}", nnf_mirror(&formula.root)));
            assert_eq!(form, mirror);
            drop((formula, kept));
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
}

// --- The residual: the recursive bodies replaced, kept as oracles ---------

#[cfg(test)]
fn start_recursive<T: Clone>(
    formula: &Formula,
    node: &Nnf,
    letter: &dyn Fn(usize) -> bool,
    fresh: &T,
) -> Residual<T> {
    match node {
        Nnf::Constant(value) => Residual::constant(*value),
        Nnf::Atom { atom, negated, .. } => Residual::constant(letter(*atom) != *negated),
        Nnf::And(left, right) => Residual::And(Operands(vec![
            start_recursive(formula, left, letter, fresh),
            start_recursive(formula, right, letter, fresh),
        ])),
        Nnf::Or(left, right) => Residual::Or(Operands(vec![
            start_recursive(formula, left, letter, fresh),
            start_recursive(formula, right, letter, fresh),
        ])),
        Nnf::Operator(occurrence) => {
            let operator = &formula.operators[*occurrence];
            let obligation = Obligation {
                kind: operator.kind,
                occurrence: u64::try_from(*occurrence).unwrap_or(u64::MAX),
                place: Place::ZERO,
                tag: fresh.clone(),
            };
            read_obligation_recursive(formula, obligation, letter, fresh)
        }
    }
}

#[cfg(test)]
fn read_obligation_recursive<T: Clone>(
    formula: &Formula,
    obligation: Obligation<T>,
    letter: &dyn Fn(usize) -> bool,
    fresh: &T,
) -> Residual<T> {
    let Some(operator) = formula.operator(obligation.occurrence) else {
        return Residual::Pending(obligation);
    };
    let inside = operator.window.contains(obligation.place);
    let body = || start_recursive(formula, &operator.body, letter, fresh);
    let left = || {
        operator.left.as_ref().map_or(Residual::Accept, |left| {
            start_recursive(formula, left, letter, fresh)
        })
    };
    let met = |otherwise: bool| {
        if inside {
            body()
        } else {
            Residual::constant(otherwise)
        }
    };
    let pending = Residual::Pending(obligation);
    match operator.kind {
        Kind::Eventually => Residual::Or(Operands(vec![met(false), pending])),
        Kind::Always => Residual::And(Operands(vec![met(true), pending])),
        Kind::Until => Residual::Or(Operands(vec![
            met(false),
            Residual::And(Operands(vec![left(), pending])),
        ])),
        Kind::Release => Residual::And(Operands(vec![
            met(true),
            Residual::Or(Operands(vec![left(), pending])),
        ])),
    }
}

#[cfg(test)]
fn obligations_recursive<'r, T>(residual: &'r Residual<T>, found: &mut Vec<&'r Obligation<T>>) {
    match residual {
        Residual::Accept | Residual::Reject => {}
        Residual::Pending(obligation) => found.push(obligation),
        Residual::And(operands) | Residual::Or(operands) => {
            for operand in &operands.0 {
                obligations_recursive(operand, found);
            }
        }
    }
}

#[cfg(test)]
fn map_obligations_recursive<T: Clone>(
    residual: &Residual<T>,
    change: &mut dyn FnMut(Obligation<T>) -> Residual<T>,
) -> Residual<T> {
    match residual {
        Residual::Pending(obligation) => change(obligation.clone()),
        Residual::And(operands) => Residual::And(Operands(
            operands
                .0
                .iter()
                .map(|operand| map_obligations_recursive(operand, change))
                .collect(),
        )),
        Residual::Or(operands) => Residual::Or(Operands(
            operands
                .0
                .iter()
                .map(|operand| map_obligations_recursive(operand, change))
                .collect(),
        )),
        Residual::Accept => Residual::Accept,
        Residual::Reject => Residual::Reject,
    }
}

/// [`retag`] with a change that cannot fail.
#[cfg(test)]
fn retag_infallible<T, U>(
    residual: Residual<T>,
    change: &mut dyn FnMut(&Obligation<T>) -> U,
) -> Residual<U> {
    let Ok(retagged) = retag(residual, &mut |obligation| {
        Ok::<U, std::convert::Infallible>(change(obligation))
    });
    retagged
}

#[cfg(test)]
fn retag_recursive<T, U>(
    residual: &Residual<T>,
    change: &mut dyn FnMut(&Obligation<T>) -> U,
) -> Residual<U> {
    match residual {
        Residual::Accept => Residual::Accept,
        Residual::Reject => Residual::Reject,
        Residual::Pending(obligation) => Residual::Pending(Obligation {
            kind: obligation.kind,
            occurrence: obligation.occurrence,
            place: obligation.place,
            tag: change(obligation),
        }),
        Residual::And(operands) => Residual::And(Operands(
            operands
                .0
                .iter()
                .map(|operand| retag_recursive(operand, change))
                .collect(),
        )),
        Residual::Or(operands) => Residual::Or(Operands(
            operands
                .0
                .iter()
                .map(|operand| retag_recursive(operand, change))
                .collect(),
        )),
    }
}

#[cfg(test)]
fn time_lock_recursive<T>(residual: &Residual<T>) -> bool {
    match residual {
        Residual::Accept => true,
        Residual::Reject => false,
        Residual::Pending(obligation) => !obligation.kind.is_existential(),
        Residual::And(operands) => operands.0.iter().all(time_lock_recursive),
        Residual::Or(operands) => operands.0.iter().any(time_lock_recursive),
    }
}

#[cfg(test)]
fn encode_recursive<T>(residual: &Residual<T>) -> Value {
    match residual {
        Residual::Accept => json!(["accept"]),
        Residual::Reject => json!(["reject"]),
        Residual::Pending(obligation) => json!([
            obligation.kind.spelling(),
            obligation.occurrence.to_string(),
            obligation.place.integer.to_string(),
            obligation.place.class.to_string()
        ]),
        Residual::And(operands) | Residual::Or(operands) => {
            let head = if matches!(residual, Residual::And(_)) {
                "and"
            } else {
                "or"
            };
            let mut members = vec![json!(head)];
            members.extend(operands.0.iter().map(encode_recursive));
            Value::Array(members)
        }
    }
}

#[cfg(test)]
fn encode_bytes_recursive<T>(residual: &Residual<T>) -> Vec<u8> {
    jcs(&encode_recursive(residual))
}

#[cfg(test)]
fn shape_recursive<T>(residual: Residual<T>) -> Residual<T> {
    let conjunction = matches!(residual, Residual::And(_));
    let operands = match residual {
        Residual::And(operands) | Residual::Or(operands) => operands.into_vec(),
        leaf => return leaf,
    };
    let (unit, absorbing) = (conjunction, !conjunction);
    let mut flat = Vec::new();
    for operand in operands {
        match shape_recursive(operand) {
            Residual::And(inner) if conjunction => flat.extend(inner.into_vec()),
            Residual::Or(inner) if !conjunction => flat.extend(inner.into_vec()),
            other => match other.decided() {
                Some(value) if value == absorbing => return Residual::constant(absorbing),
                Some(value) if value == unit => {}
                _ => flat.push(other),
            },
        }
    }
    let mut keyed: Vec<(Vec<u8>, Residual<T>)> = flat
        .into_iter()
        .map(|operand| (encode_bytes_recursive(&operand), operand))
        .collect();
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.dedup_by(|later, earlier| later.0 == earlier.0);
    let mut operands: Vec<Residual<T>> = keyed.into_iter().map(|(_, operand)| operand).collect();
    match operands.len() {
        0 => Residual::constant(unit),
        1 => operands.pop().expect("one operand"),
        _ if conjunction => Residual::And(Operands(operands)),
        _ => Residual::Or(Operands(operands)),
    }
}

#[cfg(test)]
fn read_member_recursive(formula: &Formula, value: &Value) -> Result<Residual<()>, KeyRefusal> {
    let members = value.as_array().ok_or(KeyRefusal::Shape)?;
    let head = members
        .first()
        .and_then(Value::as_str)
        .ok_or(KeyRefusal::Shape)?;
    match head {
        "accept" | "reject" => {
            if members.len() != 1 {
                return Err(KeyRefusal::Arity);
            }
            Ok(Residual::constant(head == "accept"))
        }
        "and" | "or" => {
            if members.len() < 3 {
                return Err(KeyRefusal::Arity);
            }
            let mut operands = Vec::with_capacity(members.len() - 1);
            let mut previous: Option<Vec<u8>> = None;
            for member in &members[1..] {
                let operand = read_member_recursive(formula, member)?;
                match operand {
                    Residual::Accept | Residual::Reject => return Err(KeyRefusal::ConstantOperand),
                    Residual::And(_) if head == "and" => return Err(KeyRefusal::NestedConnective),
                    Residual::Or(_) if head == "or" => return Err(KeyRefusal::NestedConnective),
                    _ => {}
                }
                let bytes = jcs(member);
                if previous.as_ref().is_some_and(|previous| *previous >= bytes) {
                    return Err(KeyRefusal::Order);
                }
                previous = Some(bytes);
                operands.push(operand);
            }
            Ok(if head == "and" {
                Residual::And(Operands(operands))
            } else {
                Residual::Or(Operands(operands))
            })
        }
        kind => {
            if members.len() != 4 {
                return Err(KeyRefusal::Arity);
            }
            let kind = Kind::of(kind).ok_or(KeyRefusal::Kind)?;
            let occurrence: u64 = decimal(&members[1])?;
            let integer: u64 = decimal(&members[2])?;
            let class: u32 = decimal(&members[3])?;
            let operator = formula.operator(occurrence).ok_or(KeyRefusal::Occurrence)?;
            if operator.kind != kind {
                return Err(KeyRefusal::Kind);
            }
            let place = Place { integer, class };
            if operator.window.passed(place) {
                return Err(KeyRefusal::Expired);
            }
            Ok(Residual::Pending(Obligation {
                kind,
                occurrence,
                place,
                tag: (),
            }))
        }
    }
}

/// The derived `Debug` of [`Residual`] as it was, on a mirror type.
#[derive(Debug)]
#[allow(dead_code, reason = "the fields are read by the derived Debug")]
#[cfg(test)]
enum ResidualMirror<T> {
    Accept,
    Reject,
    Pending(Obligation<T>),
    And(Vec<ResidualMirror<T>>),
    Or(Vec<ResidualMirror<T>>),
}

#[cfg(test)]
fn residual_mirror<T: Clone>(residual: &Residual<T>) -> ResidualMirror<T> {
    match residual {
        Residual::Accept => ResidualMirror::Accept,
        Residual::Reject => ResidualMirror::Reject,
        Residual::Pending(obligation) => ResidualMirror::Pending(obligation.clone()),
        Residual::And(operands) => {
            ResidualMirror::And(operands.0.iter().map(residual_mirror).collect())
        }
        Residual::Or(operands) => {
            ResidualMirror::Or(operands.0.iter().map(residual_mirror).collect())
        }
    }
}

/// A residual of generated shape over `formula`'s operators: constants,
/// obligations of the right kind and connectives of up to four operands.
#[cfg(test)]
fn generated_residual(rng: &mut Rng, depth: u32, formula: &Formula) -> Residual<()> {
    if depth == 0 || rng.next(4) == 0 || formula.operators.is_empty() {
        let occurrences = u64::try_from(formula.operators.len()).expect("small");
        return match rng.next(3) {
            0 => Residual::Accept,
            1 => Residual::Reject,
            _ if occurrences == 0 => Residual::Accept,
            _ => {
                let occurrence = rng.next(occurrences);
                let at = usize::try_from(occurrence).expect("small");
                Residual::Pending(Obligation {
                    kind: formula.operators[at].kind,
                    occurrence,
                    place: Place {
                        integer: rng.next(3),
                        class: u32::try_from(rng.next(3)).expect("small"),
                    },
                    tag: (),
                })
            }
        };
    }
    let operands = Operands(
        (0..rng.next(5))
            .map(|_| generated_residual(rng, depth - 1, formula))
            .collect(),
    );
    if rng.next(2) == 0 {
        Residual::And(operands)
    } else {
        Residual::Or(operands)
    }
}

/// A generated change to a member, as a corrupt key would carry.
#[cfg(test)]
fn mutate(value: &mut Value, rng: &mut Rng) {
    match value {
        Value::Array(members) if members.len() > 1 => {
            let count = u64::try_from(members.len()).expect("small");
            let mut pick = || usize::try_from(rng.next(count)).expect("small");
            let (a, b) = (pick(), pick());
            match rng.next(5) {
                0 => members.swap(a, b),
                1 => members.push(members[a].clone()),
                2 => {
                    members.pop();
                }
                3 => members[a] = json!(["accept"]),
                _ => mutate(&mut members[a], rng),
            }
        }
        Value::String(text) => *text = format!("{text}{}", rng.next(10)),
        other => *other = json!(1),
    }
}

/// Every residual walk agrees with its recursive body on generated sources
/// and residuals.
#[trace("FR-356-AC-11")]
#[test]
fn the_residual_walks_match_the_recursive_bodies_on_generated_inputs() {
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    for _ in 0..300 {
        let depth = u32::try_from(rng.next(8)).expect("small");
        let source = generated(&mut rng, depth);
        let formula = Formula::of(&source);
        let letters = rng.next(8);

        // Start and read, on both sides of a window, asking the same atoms in
        // the same order.
        let (asked_new, asked_old) = (RefCell::new(Vec::new()), RefCell::new(Vec::new()));
        let started = start(
            &formula,
            &formula.root,
            &recording(&asked_new, letters),
            &7_u64,
        );
        let old = start_recursive(
            &formula,
            &formula.root,
            &recording(&asked_old, letters),
            &7_u64,
        );
        assert_eq!(asked_new, asked_old);
        assert_eq!(format!("{started:?}"), format!("{old:?}"));
        assert_eq!(
            format!("{started:?}"),
            format!("{:?}", residual_mirror(&old))
        );
        assert_eq!(
            format!("{started:#?}"),
            format!("{:#?}", residual_mirror(&old))
        );
        let unknown = u64::try_from(formula.operators.len()).expect("small") + 3;
        for occurrence in 0..unknown {
            let kind = formula
                .operator(occurrence)
                .map_or(Kind::Eventually, |operator| operator.kind);
            let obligation = Obligation {
                kind,
                occurrence,
                place: Place {
                    integer: rng.next(5),
                    class: u32::try_from(rng.next(3)).expect("small"),
                },
                tag: 5_u64,
            };
            asked_new.borrow_mut().clear();
            asked_old.borrow_mut().clear();
            let new = read_obligation(
                &formula,
                obligation.clone(),
                &recording(&asked_new, letters),
                &7,
            );
            let old = read_obligation_recursive(
                &formula,
                obligation,
                &recording(&asked_old, letters),
                &7,
            );
            assert_eq!(format!("{new:?}"), format!("{old:?}"));
            assert_eq!(asked_new, asked_old);
        }

        // The consumers of a residual that came from the source.
        let mut residuals = vec![retag_infallible(started.clone(), &mut |_| ())];
        residuals.push(generated_residual(&mut rng, 5, &formula));
        residuals.push(generated_residual(&mut rng, 6, &formula));
        for residual in residuals {
            let copy = residual.clone();
            assert_eq!(
                format!("{copy:?}"),
                format!("{:?}", residual_mirror(&residual))
            );
            assert_eq!(
                format!("{copy:#?}"),
                format!("{:#?}", residual_mirror(&residual))
            );
            let (mut new, mut old) = (Vec::new(), Vec::new());
            residual.obligations(&mut new);
            obligations_recursive(&residual, &mut old);
            assert_eq!(format!("{new:?}"), format!("{old:?}"));
            assert_eq!(time_lock_value(&residual), time_lock_recursive(&residual));
            assert_eq!(encode(&residual), encode_recursive(&residual));
            assert_eq!(encode_bytes(&residual), encode_bytes_recursive(&residual));
            assert_eq!(
                monitor_key(&residual),
                json!(["window", encode_recursive(&residual)])
            );
            let change = |o: Obligation<()>| {
                if o.occurrence.is_multiple_of(2) {
                    Residual::constant(o.place.integer == 0)
                } else {
                    Residual::And(Operands(vec![
                        Residual::Pending(o.clone()),
                        Residual::Or(Operands(vec![Residual::Pending(o), Residual::Reject])),
                    ]))
                }
            };
            // Each call, with the obligation it was given, in order.
            let (seen_new, seen_old) = (RefCell::new(Vec::new()), RefCell::new(Vec::new()));
            let new = residual.clone().map_obligations(&mut |o| {
                seen_new.borrow_mut().push((o.occurrence, o.place));
                change(o)
            });
            let old = map_obligations_recursive(&residual, &mut |o| {
                seen_old.borrow_mut().push((o.occurrence, o.place));
                change(o)
            });
            assert_eq!(format!("{new:?}"), format!("{old:?}"));
            assert_eq!(seen_new, seen_old);
            let (seen_new, seen_old) = (RefCell::new(Vec::new()), RefCell::new(Vec::new()));
            let new = retag_infallible(residual.clone(), &mut |o| {
                seen_new.borrow_mut().push((o.occurrence, o.place));
                o.occurrence + o.place.integer
            });
            let old = retag_recursive(&residual, &mut |o| {
                seen_old.borrow_mut().push((o.occurrence, o.place));
                o.occurrence + o.place.integer
            });
            assert_eq!(format!("{new:?}"), format!("{old:?}"));
            assert_eq!(seen_new, seen_old);
            let new = shape(residual.clone());
            let old = shape_recursive(residual.clone());
            assert_eq!(format!("{new:?}"), format!("{old:?}"));
            assert_eq!(
                normalize(&mut [], residual.clone()).decided(),
                old.decided()
            );

            // The member the shaped residual encodes reads back, and so does
            // every corruption of it the way the recursive reader reads it.
            let member = encode_recursive(&new);
            let (read, expected) = (
                read_member(&formula, &member),
                read_member_recursive(&formula, &member),
            );
            assert_eq!(format!("{read:?}"), format!("{expected:?}"));
            for _ in 0..6 {
                let mut broken = member.clone();
                mutate(&mut broken, &mut rng);
                let (read, expected) = (
                    read_member(&formula, &broken),
                    read_member_recursive(&formula, &broken),
                );
                assert_eq!(format!("{read:?}"), format!("{expected:?}"), "{broken}");
            }
        }
    }
}

// --- A deep residual ------------------------------------------------------

/// Take a value apart from a heap stack, since `serde_json`'s own drop
/// recurses.
#[cfg(test)]
fn dismantle(mut value: Value) {
    drop_children(&mut value, |node, out| {
        if let Value::Array(members) = node {
            out.append(members);
        }
    });
}

/// A 100,000-deep source is put in normal form, started into a residual of
/// that depth, and the residual is read, copied, written, encoded, mapped,
/// retagged and dropped on a 512 KiB stack, and every walk agrees with its
/// recursive body run on a stack that holds it.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_residual_runs_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let intervals = (0..DEPTH).filter(|level| level % 7 >= 4).count();
            let source = deep_source(false);
            let formula = Formula::of(&source);
            drop(source);
            let residual: Residual<u64> = start(&formula, &formula.root, &|_| true, &9);
            let mut found = Vec::new();
            residual.obligations(&mut found);
            assert_eq!(found.len(), intervals);
            assert!(found
                .iter()
                .all(|obligation| obligation.tag == 9 && obligation.place == Place::ZERO));
            let first = found[0].clone();

            let copy = residual.clone();
            let text = format!("{copy:?}");
            assert_eq!(format!("{residual:?}"), text);
            assert!(text.starts_with("Or([") || text.starts_with("And(["));
            drop(copy);

            let held = time_lock_value(&residual);
            let bytes = encode_bytes(&residual);
            let member = encode(&residual);
            let retagged =
                retag_infallible(residual.clone(), &mut |obligation| obligation.occurrence);
            let mut tagged = Vec::new();
            retagged.obligations(&mut tagged);
            assert_eq!(tagged.len(), intervals);
            assert_eq!(tagged[0].tag, tagged[0].occurrence);
            drop(tagged);
            drop(retagged);
            let mapped = residual
                .clone()
                .map_obligations(&mut |obligation| Residual::Pending(obligation));
            assert_eq!(format!("{mapped:?}"), text);
            drop(mapped);
            let again = first.clone();
            let read = read_obligation(&formula, first, &|_| true, &9);

            on_big_stack(|| {
                assert_eq!(time_lock_recursive(&residual), held);
                assert_eq!(encode_bytes_recursive(&residual), bytes);
                assert_eq!(encode_recursive(&residual), member);
                assert_eq!(format!("{:?}", residual_mirror(&residual)), text);
                assert_eq!(
                    format!("{read:?}"),
                    format!(
                        "{:?}",
                        read_obligation_recursive(&formula, again, &|_| true, &9)
                    )
                );
                dismantle(member);
            });

            // Normal form at depth (an `or` with an accepted operand may decide
            // the whole residual, so the dedicated two-obligation chain test
            // is where the sort runs at every level). The result is a normal
            // form (a second pass changes nothing) and keeps no obligation the
            // residual lacked.
            let normal = normalize(&mut [], residual.clone());
            let mut kept = Vec::new();
            normal.obligations(&mut kept);
            assert!(kept.len() <= intervals);
            drop(kept);
            let again = normalize(&mut [], normal.clone());
            assert_eq!(encode_bytes(&again), encode_bytes(&normal));
            drop((normal, again));

            // A delay past every window turns each obligation into its
            // constant, so the residual decides, as a recursive evaluation of
            // the same replacement says.
            let advanced = advance(&formula, &mut [], residual.clone(), &mut |_| Place {
                integer: 3,
                class: 0,
            });
            let decided = advanced.decided().expect("every obligation expired");

            // A read at a position past every window starts no body and keeps
            // each obligation pending; `read_obligation` is the same on both
            // sides.
            let outside = residual.clone().map_obligations(&mut |mut obligation| {
                obligation.place = Place {
                    integer: 3,
                    class: 0,
                };
                Residual::Pending(obligation)
            });
            let moved = read_at(&formula, &mut [], outside.clone(), &|_| true, &9);
            let moved_bytes = encode_bytes(&moved);
            drop(moved);
            let read_each = outside.clone().map_obligations(&mut |obligation| {
                read_obligation(&formula, obligation, &|_| true, &9)
            });
            let read_each = normalize(&mut [], read_each);
            assert_eq!(encode_bytes(&read_each), moved_bytes);
            on_big_stack(|| {
                let expired = map_obligations_recursive(&residual, &mut |obligation| {
                    let operator = formula
                        .operator(obligation.occurrence)
                        .expect("an operator of the formula");
                    Residual::constant(!operator.kind.is_existential())
                });
                assert_eq!(evaluate_recursive(&expired), decided);
                let read_all = map_obligations_recursive(&outside, &mut |obligation| {
                    read_obligation_recursive(&formula, obligation, &|_| true, &9)
                });
                assert_eq!(
                    encode_bytes(&normalize(&mut [], read_all)),
                    encode_bytes(&read_each)
                );
            });
            drop((advanced, outside, read_each));
            drop((formula, residual, read));
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
}

/// A 100,000-deep And/Or/Not source with no interval operator starts into a
/// residual 100,000 deep, which is copied, written, encoded, put in normal
/// form and dropped on a 512 KiB stack; the normal form is the constant the
/// source's value gives.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_plain_residual_normalizes_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let source = plain_source();
            let formula = Formula::of(&source);
            drop(source);
            let residual: Residual<()> = start(&formula, &formula.root, &|_| true, &());
            let copy = residual.clone();
            let text = format!("{copy:?}");
            assert_eq!(format!("{residual:?}"), text);
            assert!(text.starts_with("Or(["));
            assert_eq!(encode_bytes(&copy), encode_bytes(&residual));
            let held = time_lock_value(&residual);
            let bytes = encode_bytes(&residual);
            on_big_stack(|| {
                assert_eq!(time_lock_recursive(&residual), held);
                assert_eq!(encode_bytes_recursive(&residual), bytes);
                assert_eq!(format!("{:?}", residual_mirror(&residual)), text);
            });
            drop(copy);
            // The atom is true and only the `not`s change it: one per tenth level.
            let nots = (0..DEPTH).filter(|level| level % 10 == 0).count();
            let normal = normalize(&mut [], residual);
            assert_eq!(normal.decided(), Some(nots % 2 == 0));
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
}

/// A key member 100,000 levels deep (`and` and `or` alternating, an `always`
/// obligation before each inner connective) reads on a 512 KiB stack to the
/// residual it encodes. The order of the operands is checked by comparing
/// their bytes as they are written, which stops at the first byte that
/// differs, so the cost is linear in the depth.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_key_member_reads_on_a_small_stack() {
    const LEVELS: usize = DEPTH;
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let source = Source::Always(
                Window::closed(0, 2),
                Box::new(Source::Atom {
                    atom: 0,
                    clocked: false,
                }),
            );
            let formula = Formula::of(&source);
            let obligation = json!(["always", "0", "0", "0"]);
            let mut member = json!(["and", obligation, ["always", "0", "0", "1"]]);
            for level in 0..LEVELS {
                let head = if level % 2 == 0 { "or" } else { "and" };
                member = Value::Array(vec![json!(head), obligation.clone(), member]);
            }
            let read = read_member(&formula, &member).expect("a normal-form member");
            let mut found = Vec::new();
            read.obligations(&mut found);
            assert_eq!(found.len(), LEVELS + 2);
            drop(found);
            // The comparison recurses, so it runs on a stack that holds it.
            on_big_stack(move || {
                assert_eq!(encode(&read), member);
                dismantle(member);
            });
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
}

/// A letter over the bits of `letters` that notes each atom it is asked.
#[cfg(test)]
fn recording(asked: &RefCell<Vec<usize>>, letters: u64) -> impl Fn(usize) -> bool + '_ {
    move |atom| {
        asked.borrow_mut().push(atom);
        letters >> atom & 1 == 1
    }
}

/// The value of a residual with no obligation left.
#[cfg(test)]
fn evaluate_recursive<T>(residual: &Residual<T>) -> bool {
    match residual {
        Residual::Accept => true,
        Residual::Reject => false,
        Residual::Pending(_) => panic!("an obligation is left"),
        Residual::And(operands) => operands.0.iter().all(evaluate_recursive),
        Residual::Or(operands) => operands.0.iter().any(evaluate_recursive),
    }
}

/// A residual 100,000 deep with two or more obligations at every level is put
/// in normal form on a 512 KiB stack: the sort moves each level's obligation
/// before the level below, the duplicates go, and the result is the sorted
/// chain. A 2,000-deep chain agrees with the recursive body.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_residual_with_two_obligations_per_level_normalizes_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let shaped = shape(pending_chain(DEPTH, false));
            let sorted = pending_chain(DEPTH, true);
            assert_eq!(encode_bytes(&shaped), encode_bytes(&sorted));
            assert_eq!(
                encode_bytes(&normalize(&mut [], pending_chain(DEPTH, false))),
                encode_bytes(&sorted)
            );
            assert_eq!(encode_bytes(&shape(sorted.clone())), encode_bytes(&sorted));
            let mut found = Vec::new();
            shaped.obligations(&mut found);
            assert_eq!(found.len(), DEPTH + 1);
            drop(found);
            drop((shaped, sorted));
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
    let (new, old) = (
        shape(pending_chain(2_000, false)),
        on_big_stack(|| shape_recursive(pending_chain(2_000, false))),
    );
    assert_eq!(encode_bytes(&new), encode_bytes(&old));
    assert_eq!(
        encode_bytes(&new),
        encode_bytes(&pending_chain(2_000, true))
    );
}

/// Comparing and equating residuals through [`EncodedBytes`] gives what
/// comparing and equating their full `encode_bytes` outputs gives, for
/// hand-picked pairs (equal, differing early, differing late, a shared
/// prefix that ends one operand, nested shared prefixes) and generated ones.
#[trace("FR-356-AC-11")]
#[test]
fn streamed_byte_order_equals_the_order_of_the_encoded_bytes() {
    let pending = |kind: Kind, occurrence: u64, integer: u64, class: u32| {
        Residual::Pending(Obligation {
            kind,
            occurrence,
            place: Place { integer, class },
            tag: (),
        })
    };
    let and = |operands: Vec<Residual<()>>| Residual::And(Operands(operands));
    let or = |operands: Vec<Residual<()>>| Residual::Or(Operands(operands));
    let mut pool = vec![
        Residual::Accept,
        Residual::Reject,
        pending(Kind::Always, 0, 0, 0),
        pending(Kind::Always, 0, 0, 1),
        pending(Kind::Always, 0, 1, 0),
        pending(Kind::Always, 1, 0, 0),
        pending(Kind::Always, 10, 0, 0),
        pending(Kind::Eventually, 0, 0, 0),
        pending(Kind::Until, 0, 0, 0),
        and(vec![]),
        or(vec![]),
        and(vec![pending(Kind::Always, 0, 0, 0)]),
        and(vec![
            pending(Kind::Always, 0, 0, 0),
            pending(Kind::Until, 0, 0, 0),
        ]),
        and(vec![
            pending(Kind::Always, 0, 0, 0),
            pending(Kind::Until, 0, 0, 1),
        ]),
        or(vec![
            pending(Kind::Always, 0, 0, 0),
            pending(Kind::Until, 0, 0, 0),
        ]),
        and(vec![
            pending(Kind::Always, 0, 0, 0),
            or(vec![
                pending(Kind::Eventually, 0, 0, 0),
                pending(Kind::Until, 3, 0, 0),
            ]),
        ]),
        and(vec![
            pending(Kind::Always, 0, 0, 0),
            or(vec![
                pending(Kind::Eventually, 0, 0, 0),
                pending(Kind::Until, 3, 0, 1),
            ]),
        ]),
        pending_chain(50, true),
        pending_chain(50, false),
        pending_chain(51, true),
    ];
    let mut rng = Rng(0x51ed_270b_a5d2_c9a1);
    let source = generated(&mut rng, 6);
    let formula = Formula::of(&Source::Until(
        Window::closed(0, 3),
        Box::new(source.clone()),
        Box::new(source),
    ));
    for _ in 0..40 {
        pool.push(generated_residual(&mut rng, 4, &formula));
    }
    for left in &pool {
        let left_bytes = encode_bytes(left);
        assert_eq!(EncodedBytes::of(left).collect::<Vec<_>>(), left_bytes);
        for right in &pool {
            let right_bytes = encode_bytes(right);
            assert_eq!(
                EncodedBytes::of(left).cmp(EncodedBytes::of(right)),
                left_bytes.cmp(&right_bytes),
                "{left_bytes:?} against {right_bytes:?}"
            );
            assert_eq!(
                EncodedBytes::of(left).eq(EncodedBytes::of(right)),
                left_bytes == right_bytes
            );
        }
    }
}

/// A 100,000-deep residual's monitor member is built, read back, keyed and
/// dropped on a 512 KiB stack through the paths the digital key takes: the
/// read-back of `check_window_key`, `digital_probability_product_key` and
/// `RegionKey::encode`. The key bytes carry the same member the bytes of
/// `encode_bytes` write, and `jcs(encode)` is `encode_bytes` on the deep
/// residual and on generated shallow ones.
#[trace("FR-356-AC-11", "TC-902")]
#[cfg(feature = "test-support")]
fn a_deep_monitor_key_is_keyed_and_dropped_on_a_small_stack<
    'model,
    S: crate::exact_probabilistic::private_scenarios::Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (digital_encode, region_encode) = scenario.encoders();
    for levels in [0, 1, 2, 5, 40, 333] {
        for sorted in [false, true] {
            let residual = pending_chain(levels, sorted);
            assert_eq!(jcs(&encode(&residual)), encode_bytes(&residual));
            let monitor = monitor_key(&residual);
            let mut wrapped = b"[\"window\",".to_vec();
            wrapped.extend(encode_bytes(&residual));
            wrapped.push(b']');
            assert_eq!(jcs(&monitor), wrapped);
        }
    }

    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(move || {
            let source = Source::Always(
                Window::closed(0, 2),
                Box::new(Source::Eventually(
                    Window::closed(0, 2),
                    Box::new(Source::Atom {
                        atom: 0,
                        clocked: false,
                    }),
                )),
            );
            let formula = Formula::of(&source);
            drop(source);
            let residual = pending_chain(DEPTH, true);
            let mut wrapped = b"[\"window\",".to_vec();
            wrapped.extend(encode_bytes(&residual));
            wrapped.push(b']');

            let member = encode(&residual);
            assert_eq!(
                filament_canonical::to_vec(&member, filament_canonical::Limits::new(u64::MAX))
                    .unwrap(),
                encode_bytes(&residual)
            );
            let read = read_key(&formula, &member, &[]);
            filament_canonical::drop_value(member);
            let read = read.expect("the chain is in normal form");
            drop(read);

            let monitor = monitor_key(&residual);
            let product = digital_encode(monitor).expect("the digital key encodes");
            assert!(product
                .as_bytes()
                .windows(wrapped.len())
                .any(|part| part == wrapped.as_slice()));

            let region = region_encode(monitor_key(&residual)).expect("the region key encodes");
            assert!(region
                .as_bytes()
                .windows(wrapped.len())
                .any(|part| part == wrapped.as_slice()));
            drop(residual);
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
}

#[cfg(feature = "test-support")]
pub(super) fn run_scenario<
    'model,
    S: crate::exact_probabilistic::private_scenarios::Scenario<'model>,
>(
    name: &str,
    scenario: &mut S,
) -> bool {
    if name != "a_deep_monitor_key_is_keyed_and_dropped_on_a_small_stack" {
        return false;
    }
    a_deep_monitor_key_is_keyed_and_dropped_on_a_small_stack(scenario);
    true
}

/// The analyzer's own key encoders (`product_key`) take a 100,000-deep
/// residual's monitor member on a 512 KiB stack, as the checker's do: the
/// member moves into the key array and is released from a heap stack.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn the_analyzer_key_encoders_take_a_deep_monitor_on_a_small_stack() {
    use fsl_replay_base::probability_certificate::region_key::types::RegionKey;
    use fsl_replay_base::probability_certificate::vocabulary::{
        DigitalProductKeyInput, DigitalTail,
    };

    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(|| {
            let residual = pending_chain(DEPTH, true);
            let mut wrapped = b"[\"window\",".to_vec();
            wrapped.extend(encode_bytes(&residual));
            wrapped.push(b']');

            let digital = super::super::product_key::digital(DigitalProductKeyInput {
                binding: None,
                discrete: json!([]),
                unit: json!(["unit", "second"]),
                scale: 1,
                clocks: Vec::new(),
                deadline: None,
                tail: DigitalTail::Running,
                monitor: Some(monitor_key(&residual).into()),
                accumulator: None,
                pending: None,
                elapsed: None,
                window: None,
            })
            .expect("the digital key encodes");
            assert!(digital
                .as_bytes()
                .windows(wrapped.len())
                .any(|part| part == wrapped.as_slice()));

            let region = super::super::product_key::region(RegionKey {
                binding: None,
                discrete: json!([]),
                unit: json!(["unit", "second"]),
                scale: 1,
                clocks: Vec::new(),
                claim_clocks: Vec::new(),
                tail: DigitalTail::Running,
                monitor: Some(monitor_key(&residual).into()),
                accumulator: None,
                pending: None,
                corner: None,
            })
            .expect("the region key encodes");
            assert!(region
                .as_bytes()
                .windows(wrapped.len())
                .any(|part| part == wrapped.as_slice()));
            drop(residual);
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
}

/// The idle tail's state key is the JCS bytes of `[tag, model, member]`, as
/// the `Value` form wrote them, and a 100,000-deep state is keyed on a
/// 512 KiB stack.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn the_tail_state_key_is_the_jcs_of_its_array_and_a_deep_one_keys_on_a_small_stack() {
    use super::{ClockPlace, Tag, TailState};

    let state = |tag, levels, sorted| TailState {
        tag,
        model: vec![
            ClockPlace::Integer(3),
            ClockPlace::Open {
                integer: 1,
                class: 2,
            },
            ClockPlace::Saturated,
        ],
        residual: pending_chain(levels, sorted),
    };
    for tag in [Tag::Ready, Tag::Delayed] {
        for levels in [0, 1, 7, 100] {
            let held = state(tag, levels, true);
            let name = if tag == Tag::Ready {
                "idle-ready"
            } else {
                "idle-delayed"
            };
            let old = jcs(&json!([
                name,
                [["3", "0"], ["1", "2"], ["saturated"]],
                encode(&held.residual)
            ]));
            assert_eq!(held.key(), old);
        }
    }
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(move || {
            let deep = state(Tag::Ready, DEPTH, true);
            assert!(deep.key().len() > DEPTH);
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
}
