// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hybrid equality against the prior derived term/formula shapes.
use super::*;
use crate::check::test_exact::{
    copy_hybrid_formula, copy_hybrid_interval, copy_hybrid_term, exact, rational_of,
};
use ix_trace_rs::trace;

/// What the derived `Debug` of [`HybridTerm`] and [`HybridFormula`] was: a
/// derived mirror the hand-written text is compared with.
#[derive(Debug, PartialEq)]
#[allow(dead_code)]
enum MirrorTerm {
    Variable(VariableIndex),
    ActivationVariable(VariableIndex),
    Capture(CaptureIndex),
    Constant(Rational),
    Boolean(bool),
    Negate(Box<MirrorTerm>),
    Arithmetic(ArithmeticOp, Box<MirrorTerm>, Box<MirrorTerm>),
    Compare(CompareOp, Box<MirrorTerm>, Box<MirrorTerm>),
    Not(Box<MirrorTerm>),
    Logic(crate::check::LogicOp, Box<MirrorTerm>, Box<MirrorTerm>),
    Conditional(Box<MirrorTerm>, Box<MirrorTerm>, Box<MirrorTerm>),
    Call(CheckedFunctionRef, Vec<MirrorTerm>),
}

#[derive(Debug, PartialEq)]
#[allow(dead_code)]
enum MirrorFormula {
    Holds(MirrorTerm),
    Not(Box<MirrorFormula>),
    Logic(
        crate::check::LogicOp,
        Box<MirrorFormula>,
        Box<MirrorFormula>,
    ),
    Always(Option<HybridInterval>, Box<MirrorFormula>),
    Eventually(Option<HybridInterval>, Box<MirrorFormula>),
    Until(
        Option<HybridInterval>,
        Box<MirrorFormula>,
        Box<MirrorFormula>,
    ),
    Release(
        Option<HybridInterval>,
        Box<MirrorFormula>,
        Box<MirrorFormula>,
    ),
    Historically(Option<HybridInterval>, Box<MirrorFormula>),
    Once(Option<HybridInterval>, Box<MirrorFormula>),
    Since(
        Option<HybridInterval>,
        Box<MirrorFormula>,
        Box<MirrorFormula>,
    ),
    Triggered(
        Option<HybridInterval>,
        Box<MirrorFormula>,
        Box<MirrorFormula>,
    ),
}

fn mirror_term(term: &HybridTerm) -> MirrorTerm {
    let boxed = |inner: &HybridTerm| Box::new(mirror_term(inner));
    match term {
        HybridTerm::Variable(index) => MirrorTerm::Variable(*index),
        HybridTerm::ActivationVariable(index) => MirrorTerm::ActivationVariable(*index),
        HybridTerm::Capture(index) => MirrorTerm::Capture(*index),
        HybridTerm::Constant(value) => MirrorTerm::Constant(
            exact()
                .copy_rational(value)
                .expect("within the fixture limits"),
        ),
        HybridTerm::Boolean(value) => MirrorTerm::Boolean(*value),
        HybridTerm::Negate(a) => MirrorTerm::Negate(boxed(a)),
        HybridTerm::Arithmetic(op, a, b) => MirrorTerm::Arithmetic(*op, boxed(a), boxed(b)),
        HybridTerm::Compare(op, a, b) => MirrorTerm::Compare(*op, boxed(a), boxed(b)),
        HybridTerm::Not(a) => MirrorTerm::Not(boxed(a)),
        HybridTerm::Logic(op, a, b) => MirrorTerm::Logic(*op, boxed(a), boxed(b)),
        HybridTerm::Conditional(a, b, c) => MirrorTerm::Conditional(boxed(a), boxed(b), boxed(c)),
        HybridTerm::Call(function, arguments) => {
            MirrorTerm::Call(*function, arguments.iter().map(mirror_term).collect())
        }
    }
}

fn mirror_formula(formula: &HybridFormula) -> MirrorFormula {
    let boxed = |inner: &HybridFormula| Box::new(mirror_formula(inner));
    match formula {
        HybridFormula::Holds(term) => MirrorFormula::Holds(mirror_term(term)),
        HybridFormula::Not(a) => MirrorFormula::Not(boxed(a)),
        HybridFormula::Logic(op, a, b) => MirrorFormula::Logic(*op, boxed(a), boxed(b)),
        HybridFormula::Always(i, a) => MirrorFormula::Always(copy_hybrid_interval(i), boxed(a)),
        HybridFormula::Eventually(i, a) => {
            MirrorFormula::Eventually(copy_hybrid_interval(i), boxed(a))
        }
        HybridFormula::Until(i, a, b) => {
            MirrorFormula::Until(copy_hybrid_interval(i), boxed(a), boxed(b))
        }
        HybridFormula::Release(i, a, b) => {
            MirrorFormula::Release(copy_hybrid_interval(i), boxed(a), boxed(b))
        }
        HybridFormula::Historically(i, a) => {
            MirrorFormula::Historically(copy_hybrid_interval(i), boxed(a))
        }
        HybridFormula::Once(i, a) => MirrorFormula::Once(copy_hybrid_interval(i), boxed(a)),
        HybridFormula::Since(i, a, b) => {
            MirrorFormula::Since(copy_hybrid_interval(i), boxed(a), boxed(b))
        }
        HybridFormula::Triggered(i, a, b) => {
            MirrorFormula::Triggered(copy_hybrid_interval(i), boxed(a), boxed(b))
        }
    }
}

/// One term of every variant, and the term nested under another.
fn every_term() -> Vec<HybridTerm> {
    let leaf = || Box::new(HybridTerm::Constant(rational(7, 3)));
    let base = vec![
        variable(2),
        HybridTerm::ActivationVariable(VariableIndex::new(1)),
        HybridTerm::Capture(CaptureIndex::new(0)),
        constant(5),
        HybridTerm::Boolean(true),
        HybridTerm::Negate(leaf()),
        HybridTerm::Arithmetic(ArithmeticOp::Div, leaf(), Box::new(variable(1))),
        HybridTerm::Compare(CompareOp::Ge, Box::new(variable(0)), leaf()),
        HybridTerm::Not(Box::new(HybridTerm::Boolean(false))),
        HybridTerm::Logic(
            crate::check::LogicOp::Implies,
            Box::new(HybridTerm::Boolean(true)),
            Box::new(HybridTerm::Boolean(false)),
        ),
        HybridTerm::Conditional(
            Box::new(HybridTerm::Boolean(true)),
            leaf(),
            Box::new(variable(3)),
        ),
        HybridTerm::Call(CheckedFunctionRef::new(4), vec![variable(0), constant(1)]),
        HybridTerm::Call(CheckedFunctionRef::new(5), Vec::new()),
    ];
    let mut all: Vec<HybridTerm> = base.iter().map(copy_hybrid_term).collect();
    all.extend(
        base.into_iter()
            .map(|inner| HybridTerm::Negate(Box::new(inner))),
    );
    all
}

fn every_formula() -> Vec<HybridFormula> {
    let atom = || Box::new(holds_below_30());
    let interval = || Some(closed(0, 10));
    let mut all: Vec<HybridFormula> = every_term().into_iter().map(HybridFormula::Holds).collect();
    all.extend([
        HybridFormula::Not(atom()),
        HybridFormula::Logic(crate::check::LogicOp::Or, atom(), atom()),
        HybridFormula::Always(interval(), atom()),
        HybridFormula::Eventually(None, atom()),
        HybridFormula::Until(interval(), atom(), atom()),
        HybridFormula::Release(None, atom(), atom()),
        HybridFormula::Historically(interval(), atom()),
        HybridFormula::Once(None, atom()),
        HybridFormula::Since(interval(), atom(), atom()),
        HybridFormula::Triggered(None, atom(), atom()),
    ]);
    let nested: Vec<_> = all
        .iter()
        .map(|inner| HybridFormula::Always(interval(), Box::new(copy_hybrid_formula(inner))))
        .collect();
    all.extend(nested);
    all
}

fn rational(numerator: i64, denominator: i64) -> Rational {
    rational_of(numerator, denominator)
}
fn constant(value: i64) -> HybridTerm {
    HybridTerm::Constant(rational(value, 1))
}
fn variable(index: usize) -> HybridTerm {
    HybridTerm::Variable(VariableIndex::new(index))
}
fn closed(lower: i64, upper: i64) -> HybridInterval {
    HybridInterval {
        source: None,
        lower: rational(lower, 1),
        lower_open: false,
        upper: Some(rational(upper, 1)),
        upper_open: false,
    }
}
fn holds_below_30() -> HybridFormula {
    HybridFormula::Holds(HybridTerm::Compare(
        CompareOp::Lt,
        Box::new(variable(0)),
        Box::new(constant(30)),
    ))
}

#[test]
#[trace("FR-356-AC-14")]
fn hybrid_equality_matches_prior_derived_fields_variants_and_child_order() {
    let mut terms = every_term();
    for op in [
        ArithmeticOp::Add,
        ArithmeticOp::Sub,
        ArithmeticOp::Mul,
        ArithmeticOp::Div,
    ] {
        terms.push(HybridTerm::Arithmetic(
            op,
            Box::new(constant(1)),
            Box::new(constant(2)),
        ));
    }
    for op in [
        CompareOp::Eq,
        CompareOp::Ne,
        CompareOp::Lt,
        CompareOp::Le,
        CompareOp::Gt,
        CompareOp::Ge,
    ] {
        terms.push(HybridTerm::Compare(
            op,
            Box::new(constant(1)),
            Box::new(constant(2)),
        ));
    }
    for op in [LogicOp::And, LogicOp::Or, LogicOp::Implies] {
        terms.push(HybridTerm::Logic(
            op,
            Box::new(HybridTerm::Boolean(true)),
            Box::new(HybridTerm::Boolean(false)),
        ));
    }
    for left in &terms {
        for right in &terms {
            assert_eq!(left == right, mirror_term(left) == mirror_term(right));
        }
    }
    let mut formulas = every_formula();
    for interval in [
        None,
        Some(closed(0, 10)),
        Some(closed(1, 10)),
        Some(HybridInterval {
            source: None,
            lower_open: true,
            ..closed(0, 10)
        }),
        Some(HybridInterval {
            source: None,
            upper: None,
            ..closed(0, 10)
        }),
        Some(HybridInterval {
            source: None,
            upper_open: true,
            ..closed(0, 10)
        }),
    ] {
        formulas.push(HybridFormula::Until(
            interval,
            Box::new(holds_below_30()),
            Box::new(HybridFormula::Holds(HybridTerm::Boolean(false))),
        ));
    }
    for left in &formulas {
        for right in &formulas {
            assert_eq!(left == right, mirror_formula(left) == mirror_formula(right));
        }
    }
}

fn deep_term() -> HybridTerm {
    let mut value = HybridTerm::Boolean(true);
    for level in 0..100_000 {
        let leaf = || Box::new(constant(level as i64));
        value = match level % 8 {
            0 => HybridTerm::Negate(Box::new(value)),
            1 => HybridTerm::Not(Box::new(value)),
            2 => HybridTerm::Arithmetic(ArithmeticOp::Add, Box::new(value), leaf()),
            3 => HybridTerm::Compare(CompareOp::Eq, leaf(), Box::new(value)),
            4 => HybridTerm::Logic(LogicOp::Or, Box::new(value), leaf()),
            5 => {
                let mut children = vec![constant(0), constant(1)];
                children.insert(level % 3, value);
                let mut children = children.into_iter();
                HybridTerm::Conditional(
                    Box::new(children.next().unwrap()),
                    Box::new(children.next().unwrap()),
                    Box::new(children.next().unwrap()),
                )
            }
            6 => {
                let mut arguments = vec![constant(0), constant(1)];
                arguments.insert(level % 3, value);
                HybridTerm::Call(CheckedFunctionRef::new(4), arguments)
            }
            _ => HybridTerm::Arithmetic(ArithmeticOp::Sub, leaf(), Box::new(value)),
        };
    }
    value
}

fn deepest_term(term: &mut HybridTerm) -> &mut HybridTerm {
    let mut at = term;
    for level in (0..100_000).rev() {
        at = match at {
            HybridTerm::Negate(child) | HybridTerm::Not(child) => child,
            HybridTerm::Arithmetic(_, left, right) => {
                if level % 8 == 2 {
                    left
                } else {
                    right
                }
            }
            HybridTerm::Compare(_, _, right) => right,
            HybridTerm::Logic(_, left, _) => left,
            HybridTerm::Conditional(a, b, c) => match level % 3 {
                0 => a,
                1 => b,
                _ => c,
            },
            HybridTerm::Call(_, arguments) => &mut arguments[level % 3],
            _ => panic!("one actual term owner per level"),
        };
    }
    at
}

fn deep_formula(term: HybridTerm) -> HybridFormula {
    let mut value = HybridFormula::Holds(term);
    for level in 0..100_000 {
        let interval = (level % 2 == 0).then(|| closed(0, 10));
        let leaf = || Box::new(HybridFormula::Holds(constant(level as i64)));
        value = match level % 10 {
            0 => HybridFormula::Not(Box::new(value)),
            1 => HybridFormula::Logic(LogicOp::And, leaf(), Box::new(value)),
            2 => HybridFormula::Always(interval, Box::new(value)),
            3 => HybridFormula::Eventually(interval, Box::new(value)),
            4 => HybridFormula::Until(interval, Box::new(value), leaf()),
            5 => HybridFormula::Release(interval, leaf(), Box::new(value)),
            6 => HybridFormula::Historically(interval, Box::new(value)),
            7 => HybridFormula::Once(interval, Box::new(value)),
            8 => HybridFormula::Since(interval, Box::new(value), leaf()),
            _ => HybridFormula::Triggered(interval, leaf(), Box::new(value)),
        };
    }
    value
}

fn deepest_formula_term(formula: &mut HybridFormula) -> &mut HybridTerm {
    let mut at = formula;
    for level in (0..100_000).rev() {
        at = match at {
            HybridFormula::Not(child)
            | HybridFormula::Always(_, child)
            | HybridFormula::Eventually(_, child)
            | HybridFormula::Historically(_, child)
            | HybridFormula::Once(_, child) => child,
            HybridFormula::Logic(_, _, right)
            | HybridFormula::Release(_, _, right)
            | HybridFormula::Triggered(_, _, right) => right,
            HybridFormula::Until(_, left, _) | HybridFormula::Since(_, left, _) => left,
            _ => panic!("one actual formula owner per level: {level}"),
        };
    }
    let HybridFormula::Holds(term) = at else {
        panic!("formula-to-term crossing")
    };
    deepest_term(term)
}

/// Public enum operation inputs; this does not claim a new S3/parser depth contract.
#[test]
#[trace("FR-356-AC-14")]
fn hybrid_equality_crosses_deep_formula_and_term_owners_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let mut original = deep_formula(deep_term());
            let mut copy = copy_hybrid_formula(&original);
            assert!(original == copy);
            *deepest_formula_term(&mut copy) = HybridTerm::Boolean(false);
            assert!(original != copy);
            assert!(matches!(
                deepest_formula_term(&mut original),
                HybridTerm::Boolean(true)
            ));
            let mut term = deep_term();
            let mut term_copy = copy_hybrid_term(&term);
            assert!(term == term_copy);
            *deepest_term(&mut term_copy) = HybridTerm::Variable(VariableIndex::new(9));
            assert!(term != term_copy);
            assert!(matches!(deepest_term(&mut term), HybridTerm::Boolean(true)));
            // Existing iterative Drop releases every formula/term owner normally.
        })
        .unwrap()
        .join()
        .unwrap();
}
