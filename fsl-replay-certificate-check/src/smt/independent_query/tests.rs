// SPDX-License-Identifier: AGPL-3.0-or-later
//! Literal controls for checker-owned SMT construction and normalization.

use super::script::{Script, Term};
use ix_trace_rs::trace;
use std::ops::Not;

#[test]
#[trace("FR-315-AC-57")]
fn checker_normalizes_two_linear_presentations_to_the_authored_literal() {
    let x = || Term::constant("x");
    let y = || Term::constant("y");
    let first = Term::int(1)
        .times(Term::int(1).plus(x()).minus(y()))
        .unwrap();
    let second = Term::int(1)
        .times(x().minus(Term::int(-1).plus(y())))
        .unwrap();
    assert_eq!(first.normal().unwrap().text(), "(+ x (- y) 1)");
    assert_eq!(second.normal().unwrap().text(), "(+ x (- y) 1)");
    assert!(x().times(y()).is_none());
}

#[test]
#[trace("FR-315-AC-56")]
fn checker_normalization_removes_constant_and_duplicate_boolean_operands() {
    let p = Term::constant("p");
    let term = Term::all([
        Term::truth(true),
        p.clone(),
        Term::all([p.clone(), p.clone().not().not()]),
    ]);
    assert_eq!(term.normal().unwrap().text(), "p");
}

#[test]
#[trace("FR-315-AC-44")]
fn checker_script_counts_the_closing_command_at_the_exact_byte_boundary() {
    let expected = b"(set-logic QF_LIA)\n(assert false)\n(check-sat)\n";
    let mut exact = Script::with_max_bytes(expected.len() as u64);
    exact.assert(&Term::truth(false));
    assert!(!exact.closing_command_exceeded());
    assert_eq!(exact.render(), expected);
    let mut short = Script::with_max_bytes(expected.len() as u64 - 1);
    short.assert(&Term::truth(false));
    assert!(short.closing_command_exceeded());
}
