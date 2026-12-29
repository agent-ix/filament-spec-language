// SPDX-License-Identifier: AGPL-3.0-or-later
//! Literal controls for checker-owned SMT construction and normalization.

use super::relation::translated_parameter_sort;
use super::script::{Script, Term};
use filament_exact::ValueType;
use fsl_eval::simulation::model::ParameterValues;
use fsl_eval::smt::{Refusal, SmtEncodingRefusal};
use ix_trace_rs::trace;
use std::ops::Not;

#[test]
#[trace("FR-315-AC-63", "FR-315-AC-69")]
fn checker_refuses_only_untranslated_symbolic_parameter_types() {
    let root = crate::exec_fixture::Root::new();
    let exec = root.exec();
    let unsupported = translated_parameter_sort(
        "widen",
        "text",
        &ValueType::String,
        &ParameterValues::Unbounded,
        &exec,
    );
    assert!(matches!(
        unsupported,
        Err(SmtEncodingRefusal::Refused(Refusal::ParameterDomain {
            operation,
            parameter
        })) if operation == "widen" && parameter == "text"
    ));
    assert!(translated_parameter_sort(
        "finite",
        "text",
        &ValueType::String,
        &ParameterValues::Values(Vec::new()),
        &exec,
    )
    .expect("finite domains keep the existing policy")
    .is_none());
}

#[test]
#[trace("FR-315-AC-57")]
fn checker_normalizes_two_linear_presentations_to_the_authored_literal() {
    let root = crate::exec_fixture::Root::new();
    let exec = root.exec();
    let x = || Term::constant("x");
    let y = || Term::constant("y");
    let first = Term::int(1)
        .times(Term::int(1).plus(x()).minus(y()))
        .unwrap();
    let second = Term::int(1)
        .times(x().minus(Term::int(-1).plus(y())))
        .unwrap();
    assert_eq!(
        first.normal(&exec).unwrap().text(&exec).unwrap(),
        "(+ x (- y) 1)"
    );
    assert_eq!(
        second.normal(&exec).unwrap().text(&exec).unwrap(),
        "(+ x (- y) 1)"
    );
    assert!(x().times(y()).is_none());
}

#[test]
#[trace("FR-315-AC-56")]
fn checker_normalization_removes_constant_and_duplicate_boolean_operands() {
    let root = crate::exec_fixture::Root::new();
    let exec = root.exec();
    let p = Term::constant("p");
    let term = Term::all([
        Term::truth(true),
        p.clone(),
        Term::all([p.clone(), p.clone().not().not()]),
    ]);
    assert_eq!(term.normal(&exec).unwrap().text(&exec).unwrap(), "p");
}

#[test]
#[trace("FR-315-AC-56")]
fn checker_folds_negated_boolean_literals_like_the_producer() {
    let root = crate::exec_fixture::Root::new();
    let exec = root.exec();
    assert_eq!(Term::literal(true).not().text(&exec).unwrap(), "false");
    assert_eq!(Term::literal(false).not().text(&exec).unwrap(), "true");
}

#[test]
#[trace("FR-315-AC-44")]
fn checker_script_counts_the_closing_command_at_the_exact_byte_boundary() {
    let root = crate::exec_fixture::Root::new();
    let exec = root.exec();
    let expected = b"(set-logic QF_LIA)\n(assert false)\n(check-sat)\n";
    let mut exact = Script::with_max_bytes(expected.len() as u64);
    exact.assert(&Term::truth(false), &exec).unwrap();
    assert!(!exact.closing_command_exceeded());
    assert_eq!(exact.render(), expected);
    let mut short = Script::with_max_bytes(expected.len() as u64 - 1);
    short.assert(&Term::truth(false), &exec).unwrap();
    assert!(short.closing_command_exceeded());
}
