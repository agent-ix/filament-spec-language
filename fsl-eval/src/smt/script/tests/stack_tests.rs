// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct qualification of the existing iterative Term traits, using the
//! bounded derived oracle and actual mixed owning shapes at depth 100,000.

use super::{copy, derived, Comparison, Integer, Term};
use filament_exact::{Bounds, StorageBudget};
use ix_trace_rs::trace;

fn int(value: i64, bounds: &Bounds, storage: &StorageBudget) -> Term {
    Term::integer(Integer::from(value), bounds, storage).expect("the fixture integer fits")
}

fn real(value: i64, bounds: &Bounds, storage: &StorageBudget) -> Term {
    Term::real(Integer::from(value), bounds, storage).expect("the fixture real fits")
}

fn constant(value: impl AsRef<str>, bounds: &Bounds, storage: &StorageBudget) -> Term {
    Term::constant(value, bounds, storage).expect("the fixture symbol fits")
}

fn leaves(bounds: &Bounds, storage: &StorageBudget) -> Vec<Term> {
    vec![
        Term::Bool(false),
        Term::Bool(true),
        Term::Cond(false),
        Term::Cond(true),
        int(-255, bounds, storage),
        int(256, bounds, storage),
        constant(String::new(), bounds, storage),
        constant("quoted\"\\\n-symbol", bounds, storage),
    ]
}

fn every_shape(bounds: &Bounds, storage: &StorageBudget) -> Vec<Term> {
    let mut terms = leaves(bounds, storage);
    terms.extend([
        Term::not(Term::Bool(true), bounds, storage).expect("not fits"),
        int(-31, bounds, storage)
            .negated(bounds, storage)
            .expect("negate fits"),
        Term::scaled(
            Integer::from(-255_i64),
            constant("scaled", bounds, storage),
            bounds,
            storage,
        )
        .expect("scale fits"),
        Term::scaled(
            Integer::from(-254_i64),
            constant("scaled", bounds, storage),
            bounds,
            storage,
        )
        .expect("scale fits"),
        constant("dividend", bounds, storage)
            .modulo(Integer::from(16_i64), bounds, storage)
            .expect("modulo fits"),
        constant("dividend", bounds, storage)
            .modulo(Integer::from(17_i64), bounds, storage)
            .expect("modulo fits"),
        Term::implies(Term::Bool(true), Term::Bool(false), bounds, storage).expect("implies fits"),
        constant("left", bounds, storage)
            .equal(constant("right", bounds, storage), bounds, storage)
            .expect("equality fits"),
        int(19, bounds, storage)
            .minus(int(-7, bounds, storage), bounds, storage)
            .expect("subtract fits"),
        int(-7, bounds, storage)
            .minus(int(19, bounds, storage), bounds, storage)
            .expect("subtract fits"),
        Term::Cond(false)
            .select(
                constant("then", bounds, storage),
                constant("else", bounds, storage),
                bounds,
                storage,
            )
            .expect("if fits"),
    ]);
    for comparison in [
        Comparison::Less,
        Comparison::LessOrEqual,
        Comparison::Greater,
        Comparison::GreaterOrEqual,
    ] {
        terms.push(
            int(17, bounds, storage)
                .compare(comparison, int(31, bounds, storage), bounds, storage)
                .expect("comparison fits"),
        );
    }
    for count in [0, 1, 3] {
        terms.push(
            Term::and(
                leaves(bounds, storage).into_iter().take(count),
                bounds,
                storage,
            )
            .expect("and fits"),
        );
        terms.push(
            Term::or(
                leaves(bounds, storage).into_iter().take(count),
                bounds,
                storage,
            )
            .expect("or fits"),
        );
        terms.push(
            Term::add(
                leaves(bounds, storage).into_iter().take(count),
                bounds,
                storage,
            )
            .expect("add fits"),
        );
    }
    terms
}

fn generated(seed: &mut u64, depth: usize, bounds: &Bounds, storage: &StorageBudget) -> Term {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
    let shape = *seed % if depth == 0 { 4 } else { 16 };
    let value = i64::try_from(*seed % 4096).expect("small integer");
    match shape {
        0 => Term::Bool(*seed & 16 != 0),
        1 => Term::Cond(*seed & 16 != 0),
        2 => int(value - 2048, bounds, storage),
        3 => constant(format!("symbol-{value}"), bounds, storage),
        4 => Term::not(generated(seed, depth - 1, bounds, storage), bounds, storage)
            .expect("not fits"),
        5 => Term::and(
            [
                generated(seed, depth - 1, bounds, storage),
                generated(seed, depth - 1, bounds, storage),
            ],
            bounds,
            storage,
        )
        .expect("and fits"),
        6 => Term::or(
            [
                generated(seed, depth - 1, bounds, storage),
                generated(seed, depth - 1, bounds, storage),
            ],
            bounds,
            storage,
        )
        .expect("or fits"),
        7 => Term::implies(
            generated(seed, depth - 1, bounds, storage),
            generated(seed, depth - 1, bounds, storage),
            bounds,
            storage,
        )
        .expect("implies fits"),
        8 => generated(seed, depth - 1, bounds, storage)
            .equal(generated(seed, depth - 1, bounds, storage), bounds, storage)
            .expect("equal fits"),
        9 => generated(seed, depth - 1, bounds, storage)
            .compare(
                Comparison::GreaterOrEqual,
                generated(seed, depth - 1, bounds, storage),
                bounds,
                storage,
            )
            .expect("compare fits"),
        10 => Term::add(
            [
                generated(seed, depth - 1, bounds, storage),
                generated(seed, depth - 1, bounds, storage),
            ],
            bounds,
            storage,
        )
        .expect("add fits"),
        11 => generated(seed, depth - 1, bounds, storage)
            .minus(generated(seed, depth - 1, bounds, storage), bounds, storage)
            .expect("subtract fits"),
        12 => generated(seed, depth - 1, bounds, storage)
            .negated(bounds, storage)
            .expect("negate fits"),
        13 => Term::scaled(
            Integer::from(value),
            generated(seed, depth - 1, bounds, storage),
            bounds,
            storage,
        )
        .expect("scale fits"),
        14 => generated(seed, depth - 1, bounds, storage)
            .modulo(Integer::from(value + 1), bounds, storage)
            .expect("modulo fits"),
        _ => generated(seed, depth - 1, bounds, storage)
            .select(
                generated(seed, depth - 1, bounds, storage),
                generated(seed, depth - 1, bounds, storage),
                bounds,
                storage,
            )
            .expect("if fits"),
    }
}

#[test]
#[trace("FR-356-AC-11", "FR-356-AC-14", "TC-902")]
fn term_traits_match_derived_semantics_on_every_shape_and_generated_inputs() {
    let (bounds, storage) = crate::test_support::context();
    let mut terms = every_shape(&bounds, &storage);
    let mut seed = 0x9e3779b97f4a7c15;
    terms.extend((0..80).map(|_| generated(&mut seed, 5, &bounds, &storage)));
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
fn term_clone_and_checked_copy_preserve_literal_values() {
    let (bounds, storage) = crate::test_support::context();
    let terms = [
        int(17, &bounds, &storage),
        real(19, &bounds, &storage),
        Term::scaled(
            Integer::from(23_i64),
            constant("x", &bounds, &storage),
            &bounds,
            &storage,
        )
        .expect("scale fits"),
        constant("x", &bounds, &storage)
            .modulo(Integer::from(29_i64), &bounds, &storage)
            .expect("modulo fits"),
    ];

    for term in terms {
        let cloned = term.clone();
        let copied = copy(&term);
        match (&term, &cloned, &copied) {
            (Term::Int(source), Term::Int(shared), Term::Int(owned))
            | (Term::Real(source), Term::Real(shared), Term::Real(owned)) => {
                assert_eq!(source, shared);
                assert_eq!(source, owned);
            }
            (Term::Scale(source, _), Term::Scale(shared, _), Term::Scale(owned, _)) => {
                assert_eq!(source, shared);
                assert_eq!(source, owned);
            }
            (Term::Modulo(_, source), Term::Modulo(_, shared), Term::Modulo(_, owned)) => {
                assert_eq!(source, shared);
                assert_eq!(source, owned);
            }
            _ => panic!("each term keeps its literal shape"),
        }
    }
}

/// Every unary child, both children of each binary form, every If child,
/// and the first/middle/last slot of every vector form carry the deep spine.
fn mixed(depth: usize, bounds: &Bounds, storage: &StorageBudget) -> Term {
    let mut term = constant("deep-target", bounds, storage);
    for level in 0..depth {
        let leaf = || Term::Bool(false);
        term = match level % 24 {
            0 => Term::not(term, bounds, storage).expect("not fits"),
            1 => term.negated(bounds, storage).expect("negate fits"),
            2 => Term::scaled(Integer::from(-17_i64), term, bounds, storage).expect("scale fits"),
            3 => term
                .modulo(Integer::from(31_i64), bounds, storage)
                .expect("modulo fits"),
            4 => term.implies(leaf(), bounds, storage).expect("implies fits"),
            5 => leaf().implies(term, bounds, storage).expect("implies fits"),
            6 => term.equal(leaf(), bounds, storage).expect("equal fits"),
            7 => leaf().equal(term, bounds, storage).expect("equal fits"),
            8 => term
                .compare(Comparison::LessOrEqual, leaf(), bounds, storage)
                .expect("compare fits"),
            9 => leaf()
                .compare(Comparison::Greater, term, bounds, storage)
                .expect("compare fits"),
            10 => term.minus(leaf(), bounds, storage).expect("subtract fits"),
            11 => leaf().minus(term, bounds, storage).expect("subtract fits"),
            12 => term
                .select(leaf(), leaf(), bounds, storage)
                .expect("if fits"),
            13 => leaf()
                .select(term, leaf(), bounds, storage)
                .expect("if fits"),
            14 => leaf()
                .select(leaf(), term, bounds, storage)
                .expect("if fits"),
            index => {
                let mut items = vec![leaf(), leaf(), leaf()];
                items[(index - 15) % 3] = term;
                match index {
                    15..=17 => Term::and(items, bounds, storage).expect("and fits"),
                    18..=20 => Term::or(items, bounds, storage).expect("or fits"),
                    _ => Term::add(items, bounds, storage).expect("add fits"),
                }
            }
        };
    }
    term
}

fn change_deepest(mut term: Term, depth: usize, bounds: &Bounds, storage: &StorageBudget) -> Term {
    if depth == 0 {
        return constant("deep-target-changed", bounds, storage);
    }
    let level = depth - 1;
    let changed = |child| change_deepest(child, depth - 1, bounds, storage);
    match &mut term {
        Term::Not(child) => {
            Term::not(changed(child.take_term()), bounds, storage).expect("not fits")
        }
        Term::Negate(child) => changed(child.take_term())
            .negated(bounds, storage)
            .expect("negate fits"),
        Term::Scale(_factor, child) => Term::scaled(
            Integer::from(-17_i64),
            changed(child.take_term()),
            bounds,
            storage,
        )
        .expect("scale fits"),
        Term::Modulo(child, _divisor) => changed(child.take_term())
            .modulo(Integer::from(31_i64), bounds, storage)
            .expect("modulo fits"),
        Term::Implies(left, right) => {
            let (left, right) = if level % 24 == 4 {
                (changed(left.take_term()), right.take_term())
            } else {
                (left.take_term(), changed(right.take_term()))
            };
            Term::implies(left, right, bounds, storage).expect("implies fits")
        }
        Term::Equal(left, right) => {
            let (left, right) = if level % 24 == 6 {
                (changed(left.take_term()), right.take_term())
            } else {
                (left.take_term(), changed(right.take_term()))
            };
            left.equal(right, bounds, storage).expect("equal fits")
        }
        Term::Compare(op, left, right) => {
            let (left, right) = if level % 24 == 8 {
                (changed(left.take_term()), right.take_term())
            } else {
                (left.take_term(), changed(right.take_term()))
            };
            left.compare(*op, right, bounds, storage)
                .expect("compare fits")
        }
        Term::Subtract(left, right) => {
            let (left, right) = if level % 24 == 10 {
                (changed(left.take_term()), right.take_term())
            } else {
                (left.take_term(), changed(right.take_term()))
            };
            left.minus(right, bounds, storage).expect("subtract fits")
        }
        Term::If(condition, then, otherwise) => match level % 24 {
            12 => changed(condition.take_term())
                .select(then.take_term(), otherwise.take_term(), bounds, storage)
                .expect("if fits"),
            13 => condition
                .take_term()
                .select(
                    changed(then.take_term()),
                    otherwise.take_term(),
                    bounds,
                    storage,
                )
                .expect("if fits"),
            _ => condition
                .take_term()
                .select(
                    then.take_term(),
                    changed(otherwise.take_term()),
                    bounds,
                    storage,
                )
                .expect("if fits"),
        },
        Term::And(items) => {
            let mut children = items
                .iter()
                .map(|child| (**child).clone())
                .collect::<Vec<_>>();
            let selected = (level % 24 - 15) % 3;
            children[selected] = changed(children[selected].clone());
            Term::and(children, bounds, storage).expect("and fits")
        }
        Term::Or(items) => {
            let mut children = items
                .iter()
                .map(|child| (**child).clone())
                .collect::<Vec<_>>();
            let selected = (level % 24 - 15) % 3;
            children[selected] = changed(children[selected].clone());
            Term::or(children, bounds, storage).expect("or fits")
        }
        Term::Add(items) => {
            let mut children = items
                .iter()
                .map(|child| (**child).clone())
                .collect::<Vec<_>>();
            let selected = (level % 24 - 15) % 3;
            children[selected] = changed(children[selected].clone());
            Term::add(children, bounds, storage).expect("add fits")
        }
        other => panic!("fixture spine ended at unexpected term {other:?}"),
    }
}

#[test]
#[trace("FR-356-AC-11", "FR-356-AC-14", "TC-902")]
fn term_deep_mixed_owners_clone_compare_format_and_drop_on_a_small_stack() {
    const DEPTH: usize = 100_000;
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let (bounds, storage) = super::roomy();
            let term = mixed(DEPTH, &bounds, &storage);
            let mut copy = term
                .checked_copy(&bounds, &storage)
                .expect("the deep fixture copies");
            assert_eq!(term, copy);
            let text = format!("{term:?}");
            assert_eq!(text.matches("Const(\"deep-target\")").count(), 1);
            assert_eq!(text.matches("Not(").count(), (DEPTH - 1) / 24 + 1);
            assert_eq!(format!("{copy:?}"), text);
            copy = change_deepest(copy, DEPTH, &bounds, &storage);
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
            // Both complete shared owners drop normally when this closure ends.
        })
        .expect("thread starts")
        .join()
        .expect("Term operations and normal drop fit a 512 KiB stack");
}
