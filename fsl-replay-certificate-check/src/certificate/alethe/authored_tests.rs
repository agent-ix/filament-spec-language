// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::trace;

use crate::exec_fixture;

use super::{ProofOutcome, Query, Reading};

fn query() -> Query {
    let root = exec_fixture::Root::new();
    super::read_query(
        b"(declare-const x Int) (declare-const y Int) (declare-const p Bool)
          (declare-const r Real) (assert (= x y))",
        &root.ctx(),
    )
    .unwrap()
    .unwrap()
}

// Actual cvc5 1.4.2 stdout, with --dump-proofs --proof-format-mode=alethe
// and --proof-granularity=dsl-rewrite-strict. As the provider does, remove
// only the status line and the outer list delimiters.
fn commands(stdout: &[u8]) -> &[u8] {
    stdout
        .strip_prefix(b"unsat\n(")
        .and_then(|list| list.strip_suffix(b")\n"))
        .expect("fixture is an UNSAT result followed by a proof list")
}

#[trace("TC-893", "FR-314-AC-21", "FR-314-AC-25")]
#[test]
fn cvc5_authored_integer_proofs_refute_their_queries() {
    let cases: [(&str, &[u8], &[u8]); 2] = [
        (
            "base",
            include_bytes!("fixtures/base.normal.smt2"),
            include_bytes!("fixtures/base.normal.out"),
        ),
        (
            "step",
            include_bytes!("fixtures/step.normal.smt2"),
            include_bytes!("fixtures/step.normal.out"),
        ),
    ];
    for (role, script, stdout) in cases {
        let root = exec_fixture::Root::new();
        let ctx = root.ctx();
        let query = super::read_query(script, &ctx).unwrap().unwrap();
        let proof_bytes = commands(stdout);
        let Reading::Read(proof) = super::read_proof(proof_bytes, &query, &ctx) else {
            panic!("{role} proof must parse");
        };
        assert_ne!(proof.len(), 0, "{role} proof has commands");
        let invalid = proof.invalid_step(&query, &ctx).unwrap();
        assert_eq!(invalid, None, "{role} proof must check every step");
        let outcome = proof.outcome(&query, &ctx).unwrap();
        if outcome != ProofOutcome::Refutes {
            let undecided: Vec<_> = proof
                .commands
                .iter()
                .enumerate()
                .filter_map(|(index, command)| {
                    (command.judge(&query, &ctx).unwrap() == super::Check::Undecided)
                        .then_some(index)
                })
                .collect();
            panic!("{role} proof has unchecked commands at {undecided:?}");
        }
        assert_eq!(
            proof.not_refutation(),
            None,
            "{role} must end with an empty clause"
        );

        let unrelated_query = super::read_query(
            b"(declare-const x Int) (declare-const y Int) (assert true)",
            &ctx,
        )
        .unwrap()
        .unwrap();
        assert_eq!(proof.invalid_step(&unrelated_query, &ctx).unwrap(), Some(0));
        assert!(matches!(
            super::read_proof(&proof_bytes[..proof_bytes.len() - 2], &query, &ctx),
            Reading::Malformed
        ));
    }
}

#[trace("TC-893", "FR-314-AC-25")]
#[test]
fn authored_subproof_padding_cannot_change_the_discharged_clause() {
    let root = exec_fixture::Root::new();
    let ctx = root.ctx();
    let query = super::read_query(include_bytes!("fixtures/step.normal.smt2"), &ctx)
        .unwrap()
        .unwrap();
    let proof = std::str::from_utf8(commands(include_bytes!("fixtures/step.normal.out"))).unwrap();
    let original =
        "(step t85 (cl @p_40 @p_55 @p_54 false) :rule subproof :discharge (t85.a0 t85.a1 t85.a2))";
    assert_eq!(
        proof.matches(original).count(),
        1,
        "mutate exactly one closing command"
    );
    let mutations = [
        (
            "(step t85 (cl @p_40 @p_55 @p_54) :rule subproof :discharge (t85.a0 t85.a1 t85.a2))",
            None,
        ),
        (
            "(step t85 (cl @p_40 @p_55 @p_54 true) :rule subproof :discharge (t85.a0 t85.a1 t85.a2))",
            Some(136),
        ),
        (
            "(step t85 (cl @p_40 @p_55 false) :rule subproof :discharge (t85.a0 t85.a1 t85.a2))",
            Some(136),
        ),
        (
            "(step t85 (cl @p_40 @p_55 @p_54 false) :rule subproof :discharge (t85.a0 t85.a1))",
            Some(136),
        ),
    ];
    for (closing, invalid) in mutations {
        let mutated = proof.replace(original, closing);
        // Removing the neutral `false` does not change the closing clause,
        // but downstream solver commands do explicitly carry that literal.
        // Check the affected command and its valid proof prefix in isolation.
        let prefix_end = mutated.find(closing).unwrap() + closing.len();
        let Reading::Read(prefix) =
            super::read_proof(&mutated.as_bytes()[..prefix_end], &query, &ctx)
        else {
            panic!("the proof prefix must parse");
        };
        assert_eq!(
            prefix.invalid_step(&query, &ctx).unwrap(),
            invalid,
            "{closing}"
        );
    }
}

#[trace("TC-893", "FR-314-AC-21")]
#[test]
fn authored_local_rules_reject_false_results() {
    let root = exec_fixture::Root::new();
    let ctx = root.ctx();
    let query = query();
    let cases = [
        (
            "(= (and p false) false)",
            "(= (and p false) p)",
            "and_simplify",
            "",
        ),
        (
            "(= (=> p false) (not p))",
            "(= (=> p false) p)",
            "implies_simplify",
            "",
        ),
        (
            "(= (= x y) (and (>= x y) (<= x y)))",
            "(= (= x y) (and (>= x y) (< x y)))",
            "rare_rewrite",
            r#" :args ("arith-eq-elim-int" x y)"#,
        ),
        (
            "(= (<= x y) (not (>= x (+ y 1))))",
            "(= (<= x y) (not (>= x (+ x 1))))",
            "rare_rewrite",
            r#" :args ("arith-leq-norm" x y)"#,
        ),
        ("(= (<= 0 -1) false)", "(= (<= 0 -1) true)", "evaluate", ""),
        (
            "(= (>= (+ 1 1) 2) true)",
            "(= (>= (+ 1 1) 2) false)",
            "evaluate",
            "",
        ),
        (
            "(= (not true) false)",
            "(= (not true) true)",
            "evaluate",
            "",
        ),
    ];
    for (right, wrong, rule, arguments) in cases {
        for (term, invalid) in [(right, None), (wrong, Some(0))] {
            let text = format!("(step t (cl {term}) :rule {rule}{arguments})");
            let Reading::Read(proof) = super::read_proof(text.as_bytes(), &query, &ctx) else {
                panic!("read {text}");
            };
            assert_eq!(proof.invalid_step(&query, &ctx).unwrap(), invalid, "{text}");
            if invalid.is_none() {
                assert_eq!(proof.outcome(&query, &ctx).unwrap(), ProofOutcome::Refutes);
            }
        }
    }
    for unsupported in [
        "(step t (cl (= (>= x y) true)) :rule evaluate)",
        r#"(step t (cl (= (<= x r) (not (>= x (+ r 1))))) :rule rare_rewrite :args ("arith-leq-norm" x r))"#,
    ] {
        let Reading::Read(proof) = super::read_proof(unsupported.as_bytes(), &query, &ctx) else {
            panic!("{unsupported} must parse");
        };
        assert_eq!(
            proof.outcome(&query, &ctx).unwrap(),
            ProofOutcome::Unverifiable { step: 0 }
        );
    }
}

#[trace("TC-893", "FR-314-AC-21")]
#[test]
fn integer_bound_rewrite_refuses_real_shadowing_in_an_anchor() {
    let root = exec_fixture::Root::new();
    let ctx = root.ctx();
    let query = query();
    for shadowed in ["x", "y"] {
        let text = format!(
            r#"(anchor :step close :args (({shadowed} Real)))
              (step t (cl (= (<= x y) (not (>= x (+ y 1)))))
                :rule rare_rewrite :args ("arith-leq-norm" x y))
              (step close (cl (= x x)) :rule refl)"#,
        );
        let Reading::Read(proof) = super::read_proof(text.as_bytes(), &query, &ctx) else {
            panic!("the anchor shadowing {shadowed} must parse");
        };
        assert_eq!(proof.invalid_step(&query, &ctx).unwrap(), None);
        assert_eq!(
            proof.outcome(&query, &ctx).unwrap(),
            ProofOutcome::Unverifiable { step: 1 },
            "the rewrite must be undecided when the active anchor shadows {shadowed}"
        );
    }
}

#[trace("TC-893", "FR-314-AC-21")]
#[test]
fn symmetry_requires_a_visible_unchanged_unit_equality() {
    let root = exec_fixture::Root::new();
    let ctx = root.ctx();
    let query = query();
    let cases = [
        (
            "(assume a (! (= x y) :named @xy))
             (step b (cl (! (= y x) :named @yx)) :rule symm :premises (a))
             (step c (cl @xy) :rule symm :premises (b))
             (step d (cl @yx) :rule symm :premises (c))",
            None,
        ),
        (
            "(assume a (= x y))
             (step b (cl (= 0 x)) :rule symm :premises (a))",
            Some(1),
        ),
        (
            "(assume a (= x y))
             (step b (cl (= x y) p) :rule symm :premises (a))",
            Some(1),
        ),
        (
            "(step a (cl (not (and (= x y) p)) (= x y)) :rule and_pos :args (0))
             (step b (cl (= x y)) :rule symm :premises (a))",
            Some(1),
        ),
        (
            "(anchor :step close)
             (assume local (= x y))
             (step close (cl (not (= x y)) (= x y)) :rule subproof :discharge (local))
             (step b (cl (= x y)) :rule symm :premises (local))",
            Some(3),
        ),
        (
            "(assume a (= x y))
             (step b (cl (= x y)) :rule symm :premises (a) :args (x))",
            Some(1),
        ),
    ];
    for (text, invalid) in cases {
        let Reading::Read(proof) = super::read_proof(text.as_bytes(), &query, &ctx) else {
            panic!("read {text}");
        };
        assert_eq!(proof.invalid_step(&query, &ctx).unwrap(), invalid, "{text}");
        if invalid.is_none() {
            assert_eq!(proof.outcome(&query, &ctx).unwrap(), ProofOutcome::Refutes);
        }
    }
}

#[trace("TC-893", "FR-314-AC-21")]
#[test]
fn authored_proof_read_honors_cancellation() {
    let cancel = Cancel::new();
    let root = exec_fixture::Root::with_cancel(&cancel);
    let query = query();
    cancel.cancel(CancelCause::Requested);
    assert!(matches!(
        super::read_proof(
            commands(include_bytes!("fixtures/step.normal.out")),
            &query,
            &root.ctx()
        ),
        Reading::Interrupted(super::Interrupt::Stopped(_))
    ));
}
