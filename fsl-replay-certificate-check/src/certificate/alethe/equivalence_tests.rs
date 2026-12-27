// SPDX-License-Identifier: AGPL-3.0-or-later

use ix_trace_rs::trace;

use crate::exec_fixture::Root;

use super::{read_proof, read_query, Check, EvalContext, Proof, Query, Reading};

fn query(ctx: &EvalContext<'_>) -> Query {
    read_query(
        b"(declare-const p Bool) (declare-const q Bool) (declare-const r Bool)
          (declare-const x Int) (declare-const y Int)
          (assert (= p q)) (assert (not (= p q))) (assert (and p q))
          (assert (= x y)) (assert (= (= (= x y) true) (= x y)))",
        ctx,
    )
    .expect("query reading completes")
    .expect("query parses")
}

fn proof(text: &str, query: &Query, ctx: &EvalContext<'_>) -> Proof {
    let Reading::Read(proof) = read_proof(text.as_bytes(), query, ctx) else {
        panic!("proof commands must parse: {text}");
    };
    proof
}

#[trace("TC-893", "FR-314-AC-26")]
#[test]
fn equivalence_elimination_checks_both_operand_orientations() {
    let root = Root::new();
    let ctx = root.ctx();
    let query = query(&ctx);
    for (rule, premise, pairs) in [
        ("equiv1", "(= p q)", ["(not p) q", "(not q) p"]),
        ("equiv2", "(= p q)", ["p (not q)", "q (not p)"]),
        ("not_equiv1", "(not (= p q))", ["p q", "q p"]),
        (
            "not_equiv2",
            "(not (= p q))",
            ["(not p) (not q)", "(not q) (not p)"],
        ),
    ] {
        for pair in pairs {
            let text =
                format!("(assume a0 {premise})(step t0 (cl {pair}) :rule {rule} :premises (a0))");
            let proof = proof(&text, &query, &ctx);
            assert_eq!(proof.invalid_step(&query, &ctx).unwrap(), None, "{text}");
            assert_eq!(proof.commands[1].judge(&query, &ctx).unwrap(), Check::Holds);
        }
    }

    // The Step proof's nested A = B premise, isolated as a query assumption.
    let text = "(assume a0 (= (! (= (! (= x y) :named b) true) :named a) b))
                (step t0 (cl a (not b)) :rule equiv2 :premises (a0))";
    let proof = proof(text, &query, &ctx);
    assert_eq!(proof.invalid_step(&query, &ctx).unwrap(), None);
    assert_eq!(proof.commands[1].judge(&query, &ctx).unwrap(), Check::Holds);
}

#[trace("TC-893", "FR-314-AC-26")]
#[test]
fn equivalence_elimination_requires_the_exact_premise_and_pair() {
    let root = Root::new();
    let ctx = root.ctx();
    let query = query(&ctx);
    let assert_invalid = |text: &str, index| {
        let proof = proof(text, &query, &ctx);
        assert_eq!(
            proof.invalid_step(&query, &ctx).unwrap(),
            Some(index),
            "{text}"
        );
    };
    let premise = "(assume a0 (= p q))";
    for pair in ["p (not r)", "(not q) p", "p", "p p", "p (not q) p"] {
        assert_invalid(
            &format!("{premise}(step t0 (cl {pair}) :rule equiv2 :premises (a0))"),
            1,
        );
    }
    for wrong_premise in [
        "(assume a0 (not (= p q)))",
        "(assume a0 (and p q))",
        "(step a0 (cl (= p q) r) :rule hole)",
    ] {
        assert_invalid(
            &format!("{wrong_premise}(step t0 (cl p (not q)) :rule equiv2 :premises (a0))"),
            1,
        );
    }
    for (preamble, clause_and_rule, extra, index) in [
        (premise, "(cl p q) :rule not_equiv1", ":premises (a0)", 1),
        (premise, "(cl p (not q)) :rule equiv2", "", 1),
        (
            "(assume a0 (= p q))(assume a1 (and p q))",
            "(cl p (not q)) :rule equiv2",
            ":premises (a0 a1)",
            2,
        ),
        (
            premise,
            "(cl p (not q)) :rule equiv2",
            ":premises (a0) :args (true)",
            1,
        ),
        (
            "(assume a0 (= x y))",
            "(cl x (not y)) :rule equiv2",
            ":premises (a0)",
            1,
        ),
    ] {
        assert_invalid(
            &format!("{preamble}(step t0 {clause_and_rule} {extra})"),
            index,
        );
    }
}

#[trace("TC-893", "FR-314-AC-26")]
#[test]
fn equivalence_elimination_observes_visibility_and_anchor_context() {
    let root = Root::new();
    let ctx = root.ctx();
    let query = query(&ctx);
    let forward = "(step t0 (cl p (not q)) :rule equiv2 :premises (a0))
                   (assume a0 (= p q))";
    assert_eq!(
        proof(forward, &query, &ctx)
            .invalid_step(&query, &ctx)
            .unwrap(),
        Some(0)
    );

    let anchor = "(assume a0 (= p q))
                  (anchor :step close :args ((local Bool)))
                  (step close.t0 (cl p (not q)) :rule equiv2 :premises (a0))
                  (step close (cl (= local local)) :rule refl)";
    let proof = proof(anchor, &query, &ctx);
    assert_eq!(proof.invalid_step(&query, &ctx).unwrap(), None);
    assert_eq!(
        proof.commands[2].judge(&query, &ctx).unwrap(),
        Check::Undecided
    );
}
