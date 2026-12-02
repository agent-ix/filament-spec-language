// SPDX-License-Identifier: AGPL-3.0-or-later
//! The walks over [`Source`] and [`Nnf`] against the recursive bodies they
//! replaced, and on a source 100,000 levels deep on a 512 KiB stack.

use ix_trace_rs::trace;

use super::{
    chain_sum, has_clock_atom, has_operator, nnf, tail_truth, Formula, Kind, Nnf, Operator, Source,
    Window,
};

const DEPTH: usize = 100_000;
const SMALL_STACK: usize = 512 * 1024;

// --- The recursive bodies replaced, kept as oracles -----------------------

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

fn has_operator_recursive(node: &Nnf) -> bool {
    match node {
        Nnf::Constant(_) | Nnf::Atom { .. } => false,
        Nnf::And(left, right) | Nnf::Or(left, right) => {
            has_operator_recursive(left) || has_operator_recursive(right)
        }
        Nnf::Operator(_) => true,
    }
}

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
struct Rng(u64);

impl Rng {
    fn next(&mut self, below: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % below
    }
}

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
                has_clock_atom(node, &formula),
                has_clock_atom_recursive(node, &formula)
            );
            assert_eq!(
                chain_sum(node, &formula),
                chain_sum_recursive(node, &formula)
            );
            for letters in 0..8_u32 {
                let letter = |atom: usize| letters >> atom & 1 == 1;
                assert_eq!(
                    tail_truth(&formula, node, &letter),
                    tail_truth_recursive(&formula, node, &letter)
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
            let expected = on_big_stack(|| tail_truth_recursive(&unclocked, &unclocked.root, &|_| true));
            assert_eq!(truth, expected);
            drop((formula, kept, unclocked));
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
}

/// Run `body` on a thread whose stack holds the recursive oracle at the
/// depth of the deep inputs.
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
