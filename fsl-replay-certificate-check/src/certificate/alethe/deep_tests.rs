// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deep-input tests for the Alethe checker's walks: terms and S-expressions
//! nested far beyond what a 512 KiB native stack holds recursively
//! (ADR-030 D-1.2, FR-356-AC-5, TC-902).

use std::collections::{HashMap, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::rc::Rc;

use filament_exact::{Integer, Rational};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

use super::*;

const DEPTH: usize = 100_000;
const SMALL_STACK: usize = 512 * 1024;

fn on_small_stack(stack: usize, body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(stack)
        .spawn(body)
        .expect("the thread starts")
        .join()
        .expect("the walk does not overflow the stack");
}

fn symbol(name: &str) -> Rc<Term> {
    Rc::new(Term::Symbol(name.into()))
}

fn one() -> Rc<Term> {
    let root = crate::exec_fixture::Root::new();
    let ctx = root.ctx();
    Rc::new(Term::Number {
        value: Rational::from_parts(
            &Integer::one(),
            &Integer::one(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("one is bounded"),
        real: false,
    })
}

/// `(not (not ... leaf))`, `depth` applications deep.
fn nots(depth: usize, leaf: Rc<Term>) -> Rc<Term> {
    (0..depth).fold(leaf, |inner, _| {
        Rc::new(Term::App("not".into(), vec![inner]))
    })
}

/// `(+ 1 (+ 1 ... 1))`, `depth` sums deep.
fn sums(depth: usize) -> Rc<Term> {
    (0..depth).fold(one(), |inner, _| {
        Rc::new(Term::App("+".into(), vec![one(), inner]))
    })
}

fn query() -> Query {
    let root = crate::exec_fixture::Root::new();
    let ctx = root.ctx();
    read_query(
        b"(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n",
        &ctx,
    )
    .expect("query parsing completes")
    .expect("the query reads")
}

fn hash_of(term: &Term) -> u64 {
    let mut hasher = DefaultHasher::new();
    term.hash(&mut hasher);
    hasher.finish()
}

/// Equality, order, hashing, debug output and drop of a term nested 100,000
/// deep.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn term_traits_and_drop_are_iterative() {
    on_small_stack(SMALL_STACK, || {
        let left = nots(DEPTH, symbol("x"));
        let right = nots(DEPTH, symbol("x"));
        let other = nots(DEPTH, symbol("y"));
        assert!(left == right);
        assert!(left != other);
        assert_eq!(left.cmp(&right), std::cmp::Ordering::Equal);
        assert_eq!(left.cmp(&other), std::cmp::Ordering::Less);
        assert_eq!(hash_of(&left), hash_of(&right));
        assert!(format!("{left:?}").len() > DEPTH);
        let shared = HashSet::from([left.clone(), right, other]);
        assert_eq!(shared.len(), 2);
        drop(shared);
        drop(left);
    });
}

/// The term walks of the proof rules run over a 100,000-deep term.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn term_walks_run_on_a_small_stack() {
    on_small_stack(SMALL_STACK, || {
        let query = query();
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let deep = nots(DEPTH, symbol("x"));
        let mut free = HashSet::new();
        free_symbols(&deep, &mut Vec::new(), &mut free);
        assert_eq!(free, HashSet::from([Rc::<str>::from("x")]));
        assert_eq!(
            ExpandedNodes::new(&ctx).count(&deep).unwrap(),
            DEPTH as u128 + 1
        );
        let map = HashMap::from([(Rc::<str>::from("x"), symbol("y"))]);
        let renamed = substitute(&deep, &map);
        assert!(alpha_equal(&renamed, &nots(DEPTH, symbol("y"))));
        assert!(!alpha_equal(&renamed, &deep));
        assert_eq!(aci_normal(&deep).as_deref(), Some(&*deep));
        let truths = nots(DEPTH, symbol("true"));
        assert_eq!(sort_of(&truths, &query, &mut Vec::new()), Ok(Sort::Bool));

        let total = fixture_integer_value(i128::from(i64::try_from(DEPTH).unwrap() + 1));
        let sum = sums(DEPTH);
        assert_eq!(evaluate_integer(&sum, &ctx).unwrap(), Some(total));
        assert_eq!(sort_of(&sum, &query, &mut Vec::new()), Ok(Sort::Int));
        let normal = polynomial(&sum, &query, &ctx)
            .unwrap()
            .expect("an integer polynomial");
        assert_eq!(
            normal.get(&Vec::new()),
            Some(&fixture_integer_value(i128::from(
                i64::try_from(DEPTH).unwrap() + 1
            )))
        );
        let combination = linear(&sum, &ctx).unwrap().expect("linear");
        let expected = Rational::from_parts(
            &fixture_integer_value(i128::from(i64::try_from(DEPTH).unwrap() + 1)),
            &Integer::one(),
            ctx.bounds(),
            ctx.builder(),
        )
        .unwrap();
        assert_eq!(combination.constant, expected);
    });
}

/// Text nested 100,000 deep, once refused past depth 512, reads as a query,
/// term and rendered form.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn deep_text_reads_on_a_small_stack() {
    on_small_stack(SMALL_STACK, || {
        let text = format!("{}x{}", "(not ".repeat(DEPTH), ")".repeat(DEPTH));
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let read = read_sexprs(&text).expect("balanced text reads");
        let [deep] = read.as_slice() else {
            panic!("one expression");
        };
        let term = Names::new(&ctx).term(deep).expect("the term reads");
        assert_eq!(
            ExpandedNodes::new(&ctx).count(&term).unwrap(),
            DEPTH as u128 + 1
        );
        assert_eq!(render(deep), text);
        let annotated = format!("(let ((y x)) {})", text);
        let read = read_sexprs(&annotated).expect("reads");
        let [let_deep] = read.as_slice() else {
            panic!("one expression");
        };
        assert!(Names::new(&ctx).term(let_deep).is_some());
        let query = format!(
            "(set-logic QF_LIA)\n(declare-const x Int)\n(assert {})\n(check-sat)\n",
            text.replace('x', "true"),
        );
        assert!(read_query(query.as_bytes(), &ctx).unwrap().is_some());
    });
}

/// A resolution search through thousands of premises runs on a small stack.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn resolution_search_runs_on_a_small_stack() {
    on_small_stack(64 * 1024, || {
        let atoms: Vec<Rc<Term>> = (0..=4_000).map(|n| symbol(&format!("a{n}"))).collect();
        let rest: Vec<Rc<[Rc<Term>]>> = atoms
            .windows(2)
            .map(|pair| Rc::from(vec![Term::not(&pair[0]), pair[1].clone()]))
            .collect();
        let wanted_literal = atoms[4_000].clone();
        let wanted = HashSet::from([&wanted_literal]);
        let mut budget = 1 << 20;
        assert_eq!(
            search(vec![atoms[0].clone()], &rest, &wanted, &mut budget),
            Check::Holds
        );
    });
}
