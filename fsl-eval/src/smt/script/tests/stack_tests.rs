// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct qualification of the existing iterative Term traits, using the
//! bounded derived oracle and actual mixed owning shapes at depth 100,000.

use super::{copy, derived, Comparison, Integer, Term};
use ix_trace_rs::trace;
use std::sync::Arc;

fn leaves() -> Vec<Term> {
    vec![
        Term::Bool(false),
        Term::Bool(true),
        Term::Cond(false),
        Term::Cond(true),
        Term::integer(Integer::from(-255_i64)),
        Term::integer(Integer::from(256_i64)),
        Term::Const(String::new()),
        Term::Const("quoted\"\\\n-symbol".to_owned()),
    ]
}

fn every_shape() -> Vec<Term> {
    let mut terms = leaves();
    terms.extend([
        Term::Not(Box::new(Term::Bool(true))),
        Term::Negate(Box::new(Term::integer(Integer::from(-31_i64)))),
        Term::scaled(Integer::from(-255_i64), Term::Const("scaled".to_owned())),
        Term::scaled(Integer::from(-254_i64), Term::Const("scaled".to_owned())),
        Term::constant("dividend").modulo(Integer::from(16_i64)),
        Term::constant("dividend").modulo(Integer::from(17_i64)),
        Term::Implies(Box::new(Term::Bool(true)), Box::new(Term::Bool(false))),
        Term::Equal(
            Box::new(Term::Const("left".to_owned())),
            Box::new(Term::Const("right".to_owned())),
        ),
        Term::Subtract(
            Box::new(Term::integer(Integer::from(19_i64))),
            Box::new(Term::integer(Integer::from(-7_i64))),
        ),
        Term::Subtract(
            Box::new(Term::integer(Integer::from(-7_i64))),
            Box::new(Term::integer(Integer::from(19_i64))),
        ),
        Term::If(
            Box::new(Term::Cond(false)),
            Box::new(Term::Const("then".to_owned())),
            Box::new(Term::Const("else".to_owned())),
        ),
    ]);
    for comparison in [
        Comparison::Less,
        Comparison::LessOrEqual,
        Comparison::Greater,
        Comparison::GreaterOrEqual,
    ] {
        terms.push(Term::Compare(
            comparison,
            Box::new(Term::int(17)),
            Box::new(Term::int(31)),
        ));
    }
    for count in [0, 1, 3] {
        terms.push(Term::And(leaves().into_iter().take(count).collect()));
        terms.push(Term::Or(leaves().into_iter().take(count).collect()));
        terms.push(Term::Add(leaves().into_iter().take(count).collect()));
    }
    terms
}

fn generated(seed: &mut u64, depth: usize) -> Term {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
    let shape = *seed % if depth == 0 { 4 } else { 16 };
    let value = i64::try_from(*seed % 4096).expect("small integer");
    match shape {
        0 => Term::Bool(*seed & 16 != 0),
        1 => Term::Cond(*seed & 16 != 0),
        2 => Term::integer(Integer::from(value - 2048)),
        3 => Term::Const(format!("symbol-{value}")),
        4 => Term::Not(Box::new(generated(seed, depth - 1))),
        5 => Term::And(vec![generated(seed, depth - 1), generated(seed, depth - 1)]),
        6 => Term::Or(vec![generated(seed, depth - 1), generated(seed, depth - 1)]),
        7 => Term::Implies(
            Box::new(generated(seed, depth - 1)),
            Box::new(generated(seed, depth - 1)),
        ),
        8 => Term::Equal(
            Box::new(generated(seed, depth - 1)),
            Box::new(generated(seed, depth - 1)),
        ),
        9 => Term::Compare(
            Comparison::GreaterOrEqual,
            Box::new(generated(seed, depth - 1)),
            Box::new(generated(seed, depth - 1)),
        ),
        10 => Term::Add(vec![generated(seed, depth - 1), generated(seed, depth - 1)]),
        11 => Term::Subtract(
            Box::new(generated(seed, depth - 1)),
            Box::new(generated(seed, depth - 1)),
        ),
        12 => Term::Negate(Box::new(generated(seed, depth - 1))),
        13 => Term::scaled(Integer::from(value), generated(seed, depth - 1)),
        14 => generated(seed, depth - 1).modulo(Integer::from(value + 1)),
        _ => Term::If(
            Box::new(generated(seed, depth - 1)),
            Box::new(generated(seed, depth - 1)),
            Box::new(generated(seed, depth - 1)),
        ),
    }
}

#[test]
#[trace("FR-356-AC-11", "FR-356-AC-14", "TC-902")]
fn term_traits_match_derived_semantics_on_every_shape_and_generated_inputs() {
    let mut terms = every_shape();
    let mut seed = 0x9e3779b97f4a7c15;
    terms.extend((0..80).map(|_| generated(&mut seed, 5)));
    for term in &terms {
        let expected = derived(term);
        let copied = copy(term);
        assert_eq!(derived(&copied), expected.clone());
        assert_eq!(term, &copied);
        assert_eq!(format!("{term:?}"), format!("{expected:?}"));
        assert_eq!(format!("{term:#?}"), format!("{expected:#?}"));
        assert_eq!(format!("{term:x?}"), format!("{expected:x?}"));
        assert_eq!(format!("{term:X?}"), format!("{expected:X?}"));
        assert_eq!(format!("{term:#x?}"), format!("{expected:#x?}"));
        assert_eq!(format!("{term:#X?}"), format!("{expected:#X?}"));
        for other in &terms {
            assert_eq!(term == other, expected == derived(other));
        }
    }
}

#[test]
#[trace("FR-356-AC-11", "FR-356-AC-14", "TC-902")]
fn term_clone_shares_exact_literals_and_checked_copy_reowns_them() {
    let terms = [
        Term::integer(Integer::from(17_i64)),
        Term::real(Integer::from(19_i64)),
        Term::scaled(Integer::from(23_i64), Term::constant("x")),
        Term::constant("x").modulo(Integer::from(29_i64)),
    ];

    for term in terms {
        let cloned = term.clone();
        let copied = copy(&term);
        match (&term, &cloned, &copied) {
            (Term::Int(source), Term::Int(shared), Term::Int(owned))
            | (Term::Real(source), Term::Real(shared), Term::Real(owned)) => {
                assert!(Arc::ptr_eq(source, shared));
                assert!(!Arc::ptr_eq(source, owned));
            }
            (Term::Scale(source, _), Term::Scale(shared, _), Term::Scale(owned, _)) => {
                assert!(Arc::ptr_eq(source, shared));
                assert!(!Arc::ptr_eq(source, owned));
            }
            (Term::Modulo(_, source), Term::Modulo(_, shared), Term::Modulo(_, owned)) => {
                assert!(Arc::ptr_eq(source, shared));
                assert!(!Arc::ptr_eq(source, owned));
            }
            _ => panic!("each term keeps its literal shape"),
        }
    }
}

/// Every unary child, both children of each binary form, every If child,
/// and the first/middle/last slot of every vector form carry the deep spine.
fn mixed(depth: usize) -> Term {
    let mut term = Term::Const("deep-target".to_owned());
    for level in 0..depth {
        let leaf = || Term::Bool(false);
        let boxed = Box::new(term);
        term = match level % 24 {
            0 => Term::Not(boxed),
            1 => Term::Negate(boxed),
            2 => Term::scaled(Integer::from(-17_i64), *boxed),
            3 => (*boxed).modulo(Integer::from(31_i64)),
            4 => Term::Implies(boxed, Box::new(leaf())),
            5 => Term::Implies(Box::new(leaf()), boxed),
            6 => Term::Equal(boxed, Box::new(leaf())),
            7 => Term::Equal(Box::new(leaf()), boxed),
            8 => Term::Compare(Comparison::LessOrEqual, boxed, Box::new(leaf())),
            9 => Term::Compare(Comparison::Greater, Box::new(leaf()), boxed),
            10 => Term::Subtract(boxed, Box::new(leaf())),
            11 => Term::Subtract(Box::new(leaf()), boxed),
            12 => Term::If(boxed, Box::new(leaf()), Box::new(leaf())),
            13 => Term::If(Box::new(leaf()), boxed, Box::new(leaf())),
            14 => Term::If(Box::new(leaf()), Box::new(leaf()), boxed),
            index => {
                let mut items = vec![leaf(), leaf(), leaf()];
                items[(index - 15) % 3] = *boxed;
                match index {
                    15..=17 => Term::And(items),
                    18..=20 => Term::Or(items),
                    _ => Term::Add(items),
                }
            }
        };
    }
    term
}

fn target(term: &mut Term, depth: usize) -> &mut String {
    let mut at = term;
    for level in (0..depth).rev() {
        at = match at {
            Term::Not(inner)
            | Term::Negate(inner)
            | Term::Scale(_, inner)
            | Term::Modulo(inner, _) => inner,
            Term::Implies(left, right)
            | Term::Equal(left, right)
            | Term::Compare(_, left, right)
            | Term::Subtract(left, right) => {
                if level % 2 == 0 {
                    left
                } else {
                    right
                }
            }
            Term::If(condition, then, otherwise) => match level % 24 {
                12 => condition,
                13 => then,
                _ => otherwise,
            },
            Term::And(items) | Term::Or(items) | Term::Add(items) => {
                &mut items[(level % 24 - 15) % 3]
            }
            _ => panic!("the fixture spine ended before its declared depth"),
        };
    }
    let Term::Const(name) = at else {
        panic!("the fixture spine terminates in its symbol")
    };
    name
}

#[test]
#[trace("FR-356-AC-11", "FR-356-AC-14", "TC-902")]
fn term_deep_mixed_owners_clone_compare_format_and_drop_on_a_small_stack() {
    const DEPTH: usize = 100_000;
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let term = mixed(DEPTH);
            let mut copy = copy(&term);
            assert_eq!(term, copy);
            let text = format!("{term:?}");
            assert_eq!(text.matches("Const(\"deep-target\")").count(), 1);
            assert_eq!(text.matches("Not(").count(), (DEPTH - 1) / 24 + 1);
            assert_eq!(format!("{copy:?}"), text);
            target(&mut copy, DEPTH).push_str("-changed");
            assert_ne!(
                term, copy,
                "the differing deepest leaf must affect equality"
            );
            assert_eq!(
                format!("{term:?}"),
                text,
                "the cloned owner must be independent"
            );
            let changed = format!("{copy:?}");
            assert!(changed.contains("Const(\"deep-target-changed\")"));
            assert!(!changed.contains("Const(\"deep-target\")"));
            // Both complete Box/Vec owners drop normally when this closure ends.
        })
        .expect("thread starts")
        .join()
        .expect("Term operations and normal drop fit a 512 KiB stack");
}
