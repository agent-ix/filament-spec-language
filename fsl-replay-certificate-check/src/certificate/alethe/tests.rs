// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local Alethe parser and rule checks.

use ix_trace_rs::trace;

use super::{Check, ProofOutcome, Query, Reading};

fn context() -> crate::exec_fixture::Root {
    crate::exec_fixture::Root::new()
}

fn read_query(bytes: &[u8]) -> Option<Query> {
    let root = context();
    super::read_query(bytes, &root.ctx()).ok().flatten()
}

fn read_proof(bytes: &[u8], query: &Query) -> Reading {
    let root = context();
    super::read_proof(bytes, query, &root.ctx())
}

fn invalid_step(proof: &super::Proof, query: &Query) -> Result<Option<u64>, ()> {
    let root = context();
    proof.invalid_step(query, &root.ctx()).map_err(|_| ())
}

fn outcome(proof: &super::Proof, query: &Query) -> Result<ProofOutcome, ()> {
    let root = context();
    proof.outcome(query, &root.ctx()).map_err(|_| ())
}

const A: &str = "(> x 0)";

fn query() -> Query {
    read_query(
        b"(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const y Int)\n\
          (assert (> x 0))\n(assert (< x 1))\n(assert (= y (+ x 1)))\n(check-sat)\n",
    )
    .expect("the query reads")
}

/// The two admitted cvc5 polynomial rules check the captured row-1
/// normalization, while unsupported arithmetic remains undecided.
#[trace("TC-893", "FR-314-AC-18", "FR-314-AC-19", "FR-314-AC-20")]
#[test]
fn polynomial_rules_check_int_normalization_only() {
    let q = query();
    let t28 = "(step t28 (cl (= (* 1 (- (+ 1 x) y)) (* 1 (- x (+ (- 1) y))))) :rule poly_simp)";
    let t29 =
        "(step t29 (cl (= (= (+ 1 x) y) (= x (+ (- 1) y)))) :rule poly_simp_rel :premises (t28))";
    let checked = format!("{t28}{t29}");
    let Reading::Read(proof) = read_proof(checked.as_bytes(), &q) else {
        panic!("captured polynomial proof reads");
    };
    assert_eq!(invalid_step(&proof, &q), Ok(None));

    let qsl_1306_swapped_equality =
        "(step t23 (cl (= (* 1 (- x (+ 1 y))) (* (- 1) (- (+ 1 y) x)))) :rule poly_simp)\
         (step t24 (cl (= (= (+ 1 y) x) (= x (+ 1 y)))) :rule poly_simp_rel :premises (t23))";
    let Reading::Read(proof) = read_proof(qsl_1306_swapped_equality.as_bytes(), &q) else {
        panic!("QSL-1306 swapped equality steps read");
    };
    assert_eq!(invalid_step(&proof, &q), Ok(None));

    let qsl_1306_alias_query = read_query(
        b"(set-logic QF_LIA)\n\
          (declare-const s0.c.value Int)\n\
          (declare-const s1.c.value Int)\n\
          (assert (! (+ 1 s0.c.value) :named @p_43))\n\
          (assert (! (= s1.c.value @p_43) :named @p_72))\n\
          (check-sat)\n",
    )
    .expect("QSL-1306 query aliases read");
    let qsl_1306_alias_steps =
        "(step t23 (cl (= (* 1 (- s1.c.value @p_43)) (* (- 1) (- @p_43 s1.c.value)))) :rule poly_simp)\
         (step t24 (cl (= @p_72 (! (= @p_43 s1.c.value) :named @p_44))) :rule poly_simp_rel :premises (t23))";
    let Reading::Read(proof) = read_proof(qsl_1306_alias_steps.as_bytes(), &qsl_1306_alias_query)
    else {
        panic!("QSL-1306 named-alias t23/t24 steps read");
    };
    assert_eq!(invalid_step(&proof, &qsl_1306_alias_query), Ok(None));
    assert_eq!(
        outcome(&proof, &qsl_1306_alias_query),
        Ok(ProofOutcome::Refutes)
    );

    let qsl_1306_outer_alias_query = read_query(
        b"(set-logic QF_LIA)\n\
          (declare-const x Int)\n\
          (declare-const y Int)\n\
          (assert (! (= (< x y) (< x y)) :named @p_70))\n\
          (check-sat)\n",
    )
    .expect("QSL-1306 outer relation alias reads");
    let qsl_1306_outer_alias_steps = "(step t29 (cl (= (- x y) (- x y))) :rule poly_simp)\
         (step t30 (cl @p_70) :rule poly_simp_rel :premises (t29))";
    let Reading::Read(proof) = read_proof(
        qsl_1306_outer_alias_steps.as_bytes(),
        &qsl_1306_outer_alias_query,
    ) else {
        panic!("QSL-1306 outer-alias t29/t30 steps read");
    };
    assert_eq!(invalid_step(&proof, &qsl_1306_outer_alias_query), Ok(None));
    assert_eq!(
        outcome(&proof, &qsl_1306_outer_alias_query),
        Ok(ProofOutcome::Refutes)
    );

    let changing_named_alias_query = read_query(
        b"(set-logic QF_LIA)\n\
          (assert (! (- 3) :named @n))\n\
          (check-sat)\n",
    )
    .expect("changing named-alias query reads");
    let mutating_relation =
        "(step p0 (cl (= 1 1)) :rule poly_simp)\
         (step p1 (cl (= (< 0 @n) (< 0 (let ((v (! (- 10 (* @n @n)) :named @n))) v)))) :rule poly_simp_rel :premises (p0))";
    let Reading::Read(proof) =
        read_proof(mutating_relation.as_bytes(), &changing_named_alias_query)
    else {
        panic!("changing named-alias relation steps read");
    };
    assert_eq!(
        invalid_step(&proof, &changing_named_alias_query),
        Ok(Some(1))
    );

    let ordered_alias_query = read_query(
        b"(set-logic QF_LIA)\n\
          (declare-const x Int)\n\
          (declare-const y Int)\n\
          (assert (! (< x y) :named @less_xy))\n\
          (assert (! (< y x) :named @less_yx))\n\
          (check-sat)\n",
    )
    .expect("ordered relation aliases read");
    let reversed_order_aliases = "(step p0 (cl (= (- x y) (- x y))) :rule poly_simp)\
         (step p1 (cl (= @less_xy @less_yx)) :rule poly_simp_rel :premises (p0))";
    let Reading::Read(proof) = read_proof(reversed_order_aliases.as_bytes(), &ordered_alias_query)
    else {
        panic!("aliased order-relation step reads");
    };
    assert_eq!(invalid_step(&proof, &ordered_alias_query), Ok(Some(1)));

    let nonlinear = "(step t0 (cl (= (* x y) (* y x))) :rule poly_simp)";
    let Reading::Read(proof) = read_proof(nonlinear.as_bytes(), &q) else {
        panic!("nonlinear polynomial step reads");
    };
    assert_eq!(invalid_step(&proof, &q), Ok(None));

    let distributed =
        "(step t0 (cl (= (* (+ x y) (+ y 1)) (+ (* x y) x (* y y) y))) :rule poly_simp)";
    let Reading::Read(proof) = read_proof(distributed.as_bytes(), &q) else {
        panic!("distributed polynomial step reads");
    };
    assert_eq!(invalid_step(&proof, &q), Ok(None));

    let zero_cancellation = "(step t0 (cl (= (- x x) 0)) :rule poly_simp)";
    let Reading::Read(proof) = read_proof(zero_cancellation.as_bytes(), &q) else {
        panic!("zero cancellation step reads");
    };
    assert_eq!(invalid_step(&proof, &q), Ok(None));

    let negative_equality = "(step p0 (cl (= (+ x (- y)) (+ x (- y)))) :rule poly_simp)\
         (step p1 (cl (= (= x y) (= (- x) (- y)))) :rule poly_simp_rel :premises (p0))";
    let Reading::Read(proof) = read_proof(negative_equality.as_bytes(), &q) else {
        panic!("negative equality relation reads");
    };
    assert_eq!(invalid_step(&proof, &q), Ok(None));

    let changed_relation =
        "(step p0 (cl (= (* 1 (- (+ 1 x) y)) (* 1 (- x (+ (- 1) y))))) :rule poly_simp)\
         (step p1 (cl (= (= (+ 1 x) y) (= x (+ 1 y)))) :rule poly_simp_rel :premises (p0))";
    let Reading::Read(proof) = read_proof(changed_relation.as_bytes(), &q) else {
        panic!("changed relation step reads");
    };
    assert_eq!(invalid_step(&proof, &q), Ok(Some(1)));

    let scaled_premise_query = read_query(
        b"(set-logic QF_LIA)\n(declare-const x Int)\n(declare-const y Int)\n(declare-const u Int)\n(declare-const v Int)\n(assert (= (* 2 (- x y)) (* (- 2) (- u v))))\n(check-sat)\n",
    )
    .expect("scaled-premise query reads");
    let scaled_premise = "(assume p0 (= (* 2 (- x y)) (* (- 2) (- u v))))\
         (step p1 (cl (= (< x y) (< u v))) :rule poly_simp_rel :premises (p0))";
    let Reading::Read(proof) = read_proof(scaled_premise.as_bytes(), &scaled_premise_query) else {
        panic!("scaled-premise proof reads");
    };
    assert_eq!(invalid_step(&proof, &scaled_premise_query), Ok(Some(1)));

    let negative_same_order = "(step p0 (cl (= (+ x (- y)) (+ x (- y)))) :rule poly_simp)\
         (step p1 (cl (= (< x y) (< (- x) (- y)))) :rule poly_simp_rel :premises (p0))";
    let Reading::Read(proof) = read_proof(negative_same_order.as_bytes(), &q) else {
        panic!("same-order negative relation reads");
    };
    assert_eq!(invalid_step(&proof, &q), Ok(Some(1)));

    let negative_reversed_order = "(step p0 (cl (= (+ x (- y)) (+ x (- y)))) :rule poly_simp)\
         (step p1 (cl (= (< x y) (> (- x) (- y)))) :rule poly_simp_rel :premises (p0))";
    let Reading::Read(proof) = read_proof(negative_reversed_order.as_bytes(), &q) else {
        panic!("reversed negative relation reads");
    };
    assert_eq!(
        outcome(&proof, &q),
        Ok(ProofOutcome::Unverifiable { step: 1 })
    );

    let false_step = "(step t0 (cl (= (* 2 x) x)) :rule poly_simp)";
    let Reading::Read(proof) = read_proof(false_step.as_bytes(), &q) else {
        panic!("false polynomial step reads");
    };
    assert_eq!(invalid_step(&proof, &q), Ok(Some(0)));

    let nary_equality = "(step t0 (cl (= x x x)) :rule poly_simp)";
    let Reading::Read(proof) = read_proof(nary_equality.as_bytes(), &q) else {
        panic!("n-ary equality conclusion reads");
    };
    assert_eq!(invalid_step(&proof, &q), Ok(Some(0)));

    for unsupported in [
        "(step t0 (cl (= (div x 2) (div x 2))) :rule poly_simp)",
        "(step t0 (cl (= (mod x 2) (mod x 2))) :rule poly_simp)",
    ] {
        let Reading::Read(proof) = read_proof(unsupported.as_bytes(), &q) else {
            panic!("unsupported division or modulo step reads");
        };
        assert_eq!(
            outcome(&proof, &q),
            Ok(ProofOutcome::Unverifiable { step: 0 })
        );
    }

    for unchecked in [
        "(step t0 (cl (= x x)) :rule hole)",
        "(step t0 (cl (= x x)) :rule lia_generic)",
        "(step t0 (cl (= x x)) :rule rare_rewrite :args (unknown-rewrite))",
    ] {
        let Reading::Read(proof) = read_proof(unchecked.as_bytes(), &q) else {
            panic!("unchecked rule step reads");
        };
        assert_eq!(
            outcome(&proof, &q),
            Ok(ProofOutcome::Unverifiable { step: 0 }),
            "{unchecked}"
        );
    }

    let wrong_shape = "(step t0 (cl true) :rule poly_simp)";
    let Reading::Read(proof) = read_proof(wrong_shape.as_bytes(), &q) else {
        panic!("non-equality polynomial conclusion reads");
    };
    assert_eq!(invalid_step(&proof, &q), Ok(Some(0)));

    let real_query =
        read_query(b"(set-logic QF_LRA)\n(declare-const r Real)\n(assert (= r r))\n(check-sat)\n")
            .expect("real query reads");
    let real_step = "(step t0 (cl (= (* 1.0 r) r)) :rule poly_simp)";
    let Reading::Read(proof) = read_proof(real_step.as_bytes(), &real_query) else {
        panic!("unsupported real step reads");
    };
    assert_eq!(
        outcome(&proof, &real_query),
        Ok(ProofOutcome::Unverifiable { step: 0 })
    );

    let Reading::Read(_) = read_proof(t28.as_bytes(), &q) else {
        panic!("captured polynomial step reads");
    };
}

/// Only the named rewrite instances and literal local rules used by the
/// QSL-1306 dsl-rewrite proof are checked; unknown names remain holes.
#[trace("TC-893", "FR-314-AC-21")]
#[test]
fn target_named_rewrites_evaluate_and_aci_are_locally_checked() {
    let query = read_query(
        b"(set-logic QF_LIA)\n\
          (declare-const x Int)\n(declare-const y Int)\n\
          (declare-const b Bool)\n\
          (assert (! (>= x 3) :named @p_20))\n\
          (assert (! (not (not (>= x 3))) :named @p_32))\n\
          (assert (! (< x 2) :named @p_10))\n\
          (assert (! (>= x 2) :named @p_45))\n\
          (assert (! (<= (- 1) x) :named @p_76))\n\
          (assert (! (>= x (- 1)) :named @p_47))\n\
          (assert (! (<= x 1) :named @p_6))\n\
          (assert (! (not (>= x (+ 1 1))) :named @p_75))\n\
          (assert (= (! (- 1) :named @p_7) (- 1)))\n\
          (assert (= (! (+ 1 1) :named @p_73) 2))\n\
          (assert (! (= x x) :named @p_63))\n\
          (assert (! b :named @p_21))\n\
          (assert (! (not b) :named @p_28))\n\
          (assert (! (and @p_21 @p_28 true) :named @p_62))\n\
          (assert (! (and @p_21 @p_28) :named @p_40))\n\
          (assert (! (<= x 2) :named @p_1))\n\
          (assert (! (not (>= x (+ 2 1))) :named @p_25))\n\
          (assert (= (! (+ 2 1) :named @p_23) 3))\n\
          (assert (! (<= 0 x) :named @p_2))\n\
          (assert (! (>= x 0) :named @p_26))\n\
          (assert (! (= @p_2 @p_26) :named @p_29))\n\
          (check-sat)\n",
    )
    .expect("query with named proof aliases reads");
    let proof = "\
      (step t1 (cl (= @p_32 @p_20)) :rule rare_rewrite :args (\"bool-double-not-elim\" @p_20))\n\
      (step t5 (cl (= @p_10 (not @p_45))) :rule rare_rewrite :args (\"arith-elim-lt\" x 2))\n\
      (step t12 (cl (= @p_76 @p_47)) :rule rare_rewrite :args (\"arith-elim-leq\" (- 1) x))\n\
      (step t14 (cl (= @p_6 @p_75)) :rule rare_rewrite :args (\"arith-leq-norm\" x 1))\n\
      (step t9 (cl (= @p_7 (- 1))) :rule evaluate)\n\
      (step t15 (cl (= @p_73 2)) :rule evaluate)\n\
      (step t15mul (cl (= (* 2 3) 6)) :rule evaluate)\n\
      (step t66 (cl (= @p_63 true)) :rule rare_rewrite :args (\"eq-refl\" x))\n\
      (step t69 (cl (= @p_62 @p_40)) :rule aci_simp)\n\
      (step t96 (cl (= @p_1 @p_25)) :rule rare_rewrite :args (\"arith-leq-norm\" x 2))\n\
      (step t97 (cl (= @p_23 3)) :rule evaluate)\n\
      (step t104 (cl @p_29) :rule rare_rewrite :args (\"arith-elim-leq\" 0 x))\n\
      (step t105 (cl (= (= b true) b)) :rule rare_rewrite :args (\"bool-eq-true\" b))\n\
      (step t106 (cl (= (=> b false) (not b))) :rule rare_rewrite :args (\"bool-impl-false1\" b))\n\
      (step t107 (cl @p_29) :rule comp_simplify)\n";
    let Reading::Read(proof) = read_proof(proof.as_bytes(), &query) else {
        panic!("target named rewrite proof reads");
    };
    assert_eq!(invalid_step(&proof, &query), Ok(None));
    assert_eq!(outcome(&proof, &query), Ok(ProofOutcome::Refutes));

    let unknown =
        "(step t0 (cl (= @p_20 @p_32)) :rule rare_rewrite :args (\"unlisted-rewrite\" @p_20))";
    let Reading::Read(proof) = read_proof(unknown.as_bytes(), &query) else {
        panic!("unknown named rewrite reads");
    };
    assert_eq!(
        outcome(&proof, &query),
        Ok(ProofOutcome::Unverifiable { step: 0 })
    );

    for invalid in [
        "(step t0 (cl (= b b)) :rule rare_rewrite :args (\"bool-double-not-elim\" b))",
        "(step t0 (cl (= (< x 2) (not (>= y 2)))) :rule rare_rewrite :args (\"arith-elim-lt\" x 2))",
        "(step t0 (cl (= (<= 0 x) (>= y 0))) :rule rare_rewrite :args (\"arith-elim-leq\" 0 x))",
        "(step t0 (cl (= (<= x 1) (not (>= x 3)))) :rule rare_rewrite :args (\"arith-leq-norm\" x 1))",
        "(step t0 (cl (= (= x y) true)) :rule rare_rewrite :args (\"eq-refl\" x))",
        "(step t0 (cl (= (= b true) (not b))) :rule rare_rewrite :args (\"bool-eq-true\" b))",
        "(step t0 (cl (= (=> b false) b)) :rule rare_rewrite :args (\"bool-impl-false1\" b))",
        "(step t0 (cl (= (>= x 0) (<= 0 y))) :rule comp_simplify)",
        "(step t0 (cl @p_29) :rule comp_simplify :args (0))",
        "(step t0 (cl (= (+ 1 1) 3)) :rule evaluate)",
        "(step t0 (cl (= (and b true) (or b true))) :rule aci_simp)",
    ] {
        let Reading::Read(proof) = read_proof(invalid.as_bytes(), &query)
        else {
            panic!("invalid local-rule vector reads");
        };
        assert_eq!(invalid_step(&proof, &query), Ok(Some(0)), "{invalid}");
    }

    for unsupported_evaluate in [
        "(step t0 (cl (= (+ x 1) x)) :rule evaluate)",
        "(step t0 (cl (= (div 4 2) 2)) :rule evaluate)",
    ] {
        let Reading::Read(proof) = read_proof(unsupported_evaluate.as_bytes(), &query) else {
            panic!("unsupported evaluate vector reads");
        };
        assert_eq!(
            outcome(&proof, &query),
            Ok(ProofOutcome::Unverifiable { step: 0 })
        );
    }

    let real_query = read_query(
        b"(set-logic QF_LRA)\n(declare-const r Real)\n(assert (< r 2.0))\n(check-sat)\n",
    )
    .expect("real rewrite query reads");
    let real_rewrite = "(step t0 (cl (= (< r 2.0) (not (>= r 2.0)))) :rule rare_rewrite :args (\"arith-elim-lt\" r 2.0))";
    let Reading::Read(proof) = read_proof(real_rewrite.as_bytes(), &real_query) else {
        panic!("real arithmetic rewrite reads");
    };
    assert_eq!(
        outcome(&proof, &real_query),
        Ok(ProofOutcome::Unverifiable { step: 0 })
    );

    for compound_norm in [
        "(step t0 (cl (= (<= x (+ 1 1)) (not (>= x (+ (+ 1 1) 1))))) :rule rare_rewrite :args (\"arith-leq-norm\" x (+ 1 1)))",
        "(step t0 (cl (= (<= x (* 999999999999999999999 999999999999999999999)) (not (>= x (+ (* 999999999999999999999 999999999999999999999) 1))))) :rule rare_rewrite :args (\"arith-leq-norm\" x (* 999999999999999999999 999999999999999999999)))",
    ] {
        let Reading::Read(proof) =
            read_proof(compound_norm.as_bytes(), &query)
        else {
            panic!("compound normalization bound reads");
        };
        assert_eq!(invalid_step(&proof, &query), Ok(None));
        assert_eq!(outcome(&proof, &query), Ok(ProofOutcome::Refutes));
    }

    let int_double_not =
        "(step t0 (cl (= x (not (not x)))) :rule rare_rewrite :args (\"bool-double-not-elim\" x))";
    let Reading::Read(proof) = read_proof(int_double_not.as_bytes(), &query) else {
        panic!("non-Boolean double-not vector reads");
    };
    assert_eq!(invalid_step(&proof, &query), Ok(Some(0)));
}

#[trace("TC-893", "FR-314-AC-21")]
#[test]
fn la_disequality_checks_the_exact_flat_or_wrapped_clause() {
    let query = read_query(
        b"(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)
          (declare-const p Bool) (declare-const q Bool)
          (assert (<= x y)) (check-sat)",
    )
    .unwrap();
    for clause in [
        "(= x y) (not (<= x y)) (not (<= y x))",
        "(or (= x y) (not (<= x y)) (not (<= y x)))",
        "(or (= x y) (not (<= y x)) (not (<= x y)))",
    ] {
        let input = format!("(step t (cl {clause}) :rule la_disequality)");
        let Reading::Read(proof) = read_proof(input.as_bytes(), &query) else {
            panic!("{input}");
        };
        assert_eq!(invalid_step(&proof, &query), Ok(None), "{input}");
        assert_eq!(proof.not_refutation(), Some(0), "{input}");
    }
    for (input, invalid) in [
        ("(step t (cl (or (= x y) (<= x y) (not (<= y x)))) :rule la_disequality)", 0),
        ("(step t (cl (or (= x y) (not (<= x y)) (not (<= y 0)))) :rule la_disequality)", 0),
        ("(step t (cl (or (= x y) (not (<= x y)))) :rule la_disequality)", 0),
        ("(step t (cl (or (= p q) (not (<= p q)) (not (<= q p)))) :rule la_disequality)", 0),
        ("(assume a (<= x y)) (step t (cl (or (= x y) (not (<= x y)) (not (<= y x)))) :rule la_disequality :premises (a))", 1),
    ] {
        let Reading::Read(proof) = read_proof(input.as_bytes(), &query) else {
            panic!("{input}");
        };
        assert_eq!(invalid_step(&proof, &query), Ok(Some(invalid)), "{input}");
    }
}

#[trace("TC-893", "FR-314-AC-21")]
#[test]
fn strict_alethe_checks_only_the_admitted_rewrite_and_evaluate_forms() {
    let query = read_query(
        b"(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)
          (declare-const b Bool) (declare-const c Bool)
          (assert (! b :named @b)) (check-sat)",
    )
    .unwrap();
    let accepted = [
        r#"(step s (cl (= (not @b) (= false b))) :rule rare_rewrite :args ("bool-eq-false" @b))"#,
        r#"(step s (cl (= (= y x) (= x y))) :rule rare_rewrite :args ("eq-symm" x y))"#,
        "(step s (cl (= (= (+ 1 1) 2) true)) :rule evaluate)",
        "(step s (cl (= (and true false true) false)) :rule evaluate)",
        "(step s (cl (= (or false true false false) true)) :rule evaluate)",
    ];
    for text in accepted {
        let Reading::Read(proof) = read_proof(text.as_bytes(), &query) else {
            panic!("{text}");
        };
        assert_eq!(invalid_step(&proof, &query), Ok(None), "{text}");
        assert_eq!(outcome(&proof, &query), Ok(ProofOutcome::Refutes), "{text}");
    }
    for text in [
        r#"(step s (cl (= b (= false b))) :rule rare_rewrite :args ("bool-eq-false" b))"#,
        r#"(step s (cl (= (= x y) (= x x))) :rule rare_rewrite :args ("eq-symm" x y))"#,
        r#"(step s (cl (= (<= x (+ y 1)) (not (>= x (+ (+ y 1) 2))))) :rule rare_rewrite :args ("arith-leq-norm" x (+ y 1)))"#,
        r#"(step s (cl (= (<= x (+ x true)) (not (>= x (+ (+ x true) 1))))) :rule rare_rewrite :args ("arith-leq-norm" x (+ x true)))"#,
        "(step s (cl (= (= 1 2) true)) :rule evaluate)",
        "(step s (cl (= (and true 1) false)) :rule evaluate)",
        "(step s (cl (= (or false true) false)) :rule evaluate)",
    ] {
        let Reading::Read(proof) = read_proof(text.as_bytes(), &query) else {
            panic!("{text}");
        };
        assert_eq!(invalid_step(&proof, &query), Ok(Some(0)), "{text}");
    }
    for text in [
        r#"(step s (cl (= (not b) (= false b))) :rule rare_rewrite :args ("bool-eq-false" x))"#,
        r#"(step s (cl (= (not b) (= false b))) :rule rare_rewrite :args ("bool-eq-false" unknown))"#,
        r#"(step s (cl (= (= y x) (= x y))) :rule rare_rewrite :args ("eq-symm" b x))"#,
        r#"(step s (cl (= (= y x) (= x y))) :rule rare_rewrite :args ("eq-symm" x unknown))"#,
        r#"(step s (cl (= (<= x 1) (not (>= x 2)))) :rule rare_rewrite :args ("arith-leq-norm" x (+ y 1.0)))"#,
        r#"(step s (cl (= (<= x 1) (not (>= x 2)))) :rule rare_rewrite :args ("arith-leq-norm" x (+ unknown 1)))"#,
        "(step s (cl (= (= x 2) false)) :rule evaluate)",
        "(step s (cl (= (or true b) true)) :rule evaluate)",
        "(step s (cl (= (and false b) false)) :rule evaluate)",
    ] {
        let Reading::Read(proof) = read_proof(text.as_bytes(), &query) else {
            panic!("{text}");
        };
        assert_eq!(invalid_step(&proof, &query), Ok(None), "{text}");
        assert_eq!(
            outcome(&proof, &query),
            Ok(ProofOutcome::Unverifiable { step: 0 }),
            "{text}"
        );
    }
    for rewrite in [accepted[0], accepted[1]] {
        let text = format!(
            "(anchor :step close :args ((local Bool))) {rewrite}
             (step close (cl (= local local)) :rule refl)"
        );
        let Reading::Read(proof) = read_proof(text.as_bytes(), &query) else {
            panic!("{text}");
        };
        assert_eq!(invalid_step(&proof, &query), Ok(None), "{text}");
        assert_eq!(
            outcome(&proof, &query),
            Ok(ProofOutcome::Unverifiable { step: 1 }),
            "{text}"
        );
    }
}

/// What FR-314's proof rules say of `proof`: `Err("malformed")`,
/// `Err("empty")`, `Err("invalid N")`, `Err("short N")`, or the outcome.
fn verdict(proof: &str) -> Result<ProofOutcome, String> {
    let query = query();
    let read = read_proof(proof.as_bytes(), &query);
    let Reading::Read(proof) = read else {
        return Err("malformed".to_owned());
    };
    if proof.len() == 0 {
        return Err("empty".to_owned());
    }
    if let Some(index) = invalid_step(&proof, &query).expect("no stop") {
        return Err(format!("invalid {index}"));
    }
    if let Some(index) = proof.not_refutation() {
        return Err(format!("short {index}"));
    }
    Ok(outcome(&proof, &query).expect("no stop"))
}

/// FR-314's command numbering and its subproof, malformed and
/// not-refutation vectors, over a refinement part's proof reader.
#[trace("TC-893")]
#[test]
fn commands_number_in_flattened_text_order() {
    let premise_later = format!(
        "(assume a0 {A})(anchor :step t2)(assume t2.a0 {A})\
         (step t2.t1 (cl) :rule resolution :premises (t2.t2))\
         (step t2.t2 (cl {A}) :rule hole)\
         (step t2 (cl (not {A})) :rule subproof :discharge (t2.a0))"
    );
    assert_eq!(verdict(&premise_later), Err("invalid 3".to_owned()));
    let renamed = premise_later
        .replace("t2.a0", "t0.t8")
        .replace("t2.t1", "t0.t7")
        .replace("t2.t2", "t0.t1")
        .replace("a0 ", "t9 ")
        .replace("t2", "t0");
    assert_eq!(verdict(&renamed), Err("invalid 3".to_owned()));
    assert_eq!(
        verdict(&format!(
            "(assume a0 {A})(anchor :step t2)(assume t2.a0 {A})\
             (step t2.t1 (cl {A}) :rule hole)\
             (step t2 (cl (not {A}) {A}) :rule subproof :discharge (t2.a0))"
        )),
        Err("short 4".to_owned())
    );
    assert_eq!(
        verdict(&format!(
            "(assume a0 {A})(anchor :step t2)(assume t2.a0 {A})\
             (step t2.t1 (cl) :rule hole)\
             (step t2 (cl (not {A})) :rule subproof :discharge (t2.a0))\
             (step t3 (cl) :rule resolution :premises (a0 t2))"
        )),
        Ok(ProofOutcome::Unverifiable { step: 3 })
    );
    assert_eq!(verdict(""), Err("empty".to_owned()));
    for malformed in [
        format!("(assume a0 {A}"),
        format!("(assume a0 {A})(assume a0 {A})"),
        format!("(assume a0 {A})(anchor :step t2)(assume t2.a0 {A})"),
    ] {
        assert_eq!(
            verdict(&malformed),
            Err("malformed".to_owned()),
            "{malformed}"
        );
    }
    assert!(matches!(read_proof(&[0xff], &query()), Reading::Malformed));
}

/// A refutation by checked rules refutes; each rule checks its own
/// conclusion, so a wrong coefficient, a pivot that is not one, or an
/// assumption that is no assertion is invalid.
#[trace("TC-893")]
#[test]
fn checked_rules_check_their_conclusions() {
    let refutation = "(assume a0 (> x 0))(assume a1 (< x 1))\
         (step t0 (cl (not (> x 0)) (not (< x 1))) :rule la_generic :args (1 1))\
         (step t1 (cl) :rule resolution :premises (t0 a0 a1))";
    assert_eq!(verdict(refutation), Ok(ProofOutcome::Refutes));
    // Coefficients that leave an atom uncancelled prove nothing.
    let wrong = refutation.replace(":args (1 1)", ":args (1 2)");
    assert_eq!(verdict(&wrong), Err("invalid 2".to_owned()));
    let false_pivot = "(assume a0 (> x 0))(assume a1 (< x 1))\
         (step t1 (cl) :rule resolution :premises (a0 a1))";
    assert_eq!(verdict(false_pivot), Err("invalid 2".to_owned()));
    let unasserted = "(assume a0 (> x 5))(step t1 (cl) :rule hole :premises (a0))";
    assert_eq!(verdict(unasserted), Err("invalid 0".to_owned()));
    // An assertion's equality is assumed in either orientation.
    assert_eq!(
        verdict("(assume a0 (= (+ x 1) y))(step t1 (cl) :rule hole :premises (a0))"),
        Ok(ProofOutcome::Unverifiable { step: 1 })
    );
    let tautology = "(assume a0 (> x 0))\
         (step t0 (cl (> x 0) (not (> x 0))) :rule hole)\
         (step t1 (cl true) :rule tautology :premises (t0))\
         (step t2 (cl false) :rule tautology :premises (a0))";
    assert_eq!(verdict(tautology), Err("invalid 3".to_owned()));
}

/// `la_generic` needs nonzero coefficients: a zero one drops its literal
/// from the sum yet keeps it strict, which would refute any query with
/// no assumption.
#[trace("TC-893", "FR-314-AC-24")]
#[test]
fn la_generic_refuses_a_zero_coefficient() {
    let proof = "(step t1 (cl (>= (abs 1) 2)) :rule la_generic :args (0))\
         (step t2 (cl (<= (abs 1) 1)) :rule la_generic :args (0))\
         (step t3 (cl (not (>= (abs 1) 2)) (not (<= (abs 1) 1))) \
         :rule la_generic :args (1 1))\
         (step t4 (cl) :rule resolution :premises (t1 t3 t2))";
    assert_eq!(verdict(proof), Err("invalid 0".to_owned()));
    let valid = "(assume a0 (> x 0))(assume a1 (< x 1))\
         (step t0 (cl (not (> x 0)) (not (< x 1))) :rule la_generic :args (1 1))\
         (step t1 (cl) :rule resolution :premises (t0 a0 a1))";
    assert_eq!(verdict(valid), Ok(ProofOutcome::Refutes));
    // The `x` atoms cancel and the zero-weighted `y` literal adds nothing,
    // so the zero coefficient is the only defect.
    let zero = "(assume a0 (> x 0))(assume a1 (< x 1))\
         (step t0 (cl (not (> x 0)) (not (< x 1)) (>= y 0)) :rule la_generic :args (1 1 0))";
    assert_eq!(verdict(zero), Err("invalid 2".to_owned()));
}

/// `resolution` checks its conclusion exactly: named pivots are
/// matched as given, unnamed ones are searched for, and a clause other
/// than the one the chain derives is invalid.
#[trace("TC-893")]
#[test]
fn resolution_matches_its_pivots_exactly() {
    let refutation = "(assume a0 (> x 0))(assume a1 (< x 1))\
         (step t0 (cl (not (> x 0)) (not (< x 1))) :rule la_generic :args (1 1))\
         (step t1 (cl) :rule resolution :premises (t0 a0 a1) \
         :args ((> x 0) false (< x 1) false))";
    assert_eq!(verdict(refutation), Ok(ProofOutcome::Refutes));
    let wrong_flag = refutation.replace("(> x 0) false", "(> x 0) true");
    assert_eq!(verdict(&wrong_flag), Err("invalid 3".to_owned()));
    let short_args = refutation.replace(" (< x 1) false", "");
    assert_eq!(verdict(&short_args), Err("invalid 3".to_owned()));
    let premises = "(step h0 (cl p q) :rule hole)(step h1 (cl (not p) (not q)) :rule hole)";
    for (conclusion, expected) in [
        ("(cl q (not q))", "short 2"),
        ("(cl p (not p))", "short 2"),
        ("(cl p (not q))", "invalid 2"),
        ("(cl q (not q) r)", "invalid 2"),
    ] {
        let proof = format!("{premises}(step t0 {conclusion} :rule resolution :premises (h0 h1))");
        assert_eq!(verdict(&proof), Err(expected.to_owned()), "{conclusion}");
    }
}

/// `and`, `not_or`, `and_pos` and `or_neg` take their index argument.
#[trace("TC-893")]
#[test]
fn conjunct_rules_take_their_index() {
    let premise = "(step h0 (cl (and p q)) :rule hole)";
    assert_eq!(
        verdict(&format!(
            "{premise}(step t0 (cl q) :rule and :premises (h0) :args (1))"
        )),
        Err("short 1".to_owned())
    );
    for args in ["", ":args (0)", ":args (2)", ":args (1 1)"] {
        assert_eq!(
            verdict(&format!(
                "{premise}(step t0 (cl q) :rule and :premises (h0) {args})"
            )),
            Err("invalid 1".to_owned()),
            "{args}"
        );
    }
    assert_eq!(
        verdict("(step t0 (cl (not (and p q)) q) :rule and_pos)"),
        Err("invalid 0".to_owned())
    );
}

/// A `define-fun` with parameters is expanded where it is applied.
#[trace("TC-893")]
#[test]
fn a_defined_function_expands_at_its_application() {
    let proof = "(define-fun f ((z Int)) Bool (> z 0))\
         (assume a0 (f x))(assume a1 (< x 1))\
         (step t0 (cl (not (f x)) (not (< x 1))) :rule la_generic :args (1 1))\
         (step t1 (cl) :rule resolution :premises (t0 a0 a1))";
    assert_eq!(verdict(proof), Ok(ProofOutcome::Refutes));
    let wrong = proof.replace("(assume a0 (f x))", "(assume a0 (f y))");
    assert_eq!(verdict(&wrong), Err("invalid 1".to_owned()));
}

/// An anchor's context: `refl` and `cong` under `subst(Γ)`, and `bind`
/// closing the subproof (the Alethe specification's Example 4).
#[trace("TC-893")]
#[test]
fn an_anchor_context_renames_a_bound_variable() {
    let renaming = "(anchor :step t5 :args ((y Int) (:= (x Int) y)))\
         (step t3 (cl (= x y)) :rule refl)\
         (step t4 (cl (= (> x 0) (> y 0))) :rule cong :premises (t3))\
         (step t5 (cl (= (forall ((x Int)) (> x 0)) (forall ((y Int)) (> y 0)))) :rule bind)";
    assert_eq!(verdict(renaming), Err("short 3".to_owned()));
    // `refl` is checked under the context's substitution.
    let unrenamed = renaming.replace("(cl (= x y)) :rule refl", "(cl (= x x)) :rule refl");
    assert_eq!(verdict(&unrenamed), Err("invalid 1".to_owned()));
    // The conclusion's equality is oriented in a non-empty context.
    let reversed = renaming.replace("(cl (= x y)) :rule refl", "(cl (= y x)) :rule refl");
    assert_eq!(verdict(&reversed), Err("invalid 1".to_owned()));
    // `bind` binds the variables the anchor fixes and maps.
    let other = renaming.replace("(forall ((y Int)) (> y 0))", "(forall ((z Int)) (> z 0))");
    assert_eq!(verdict(&other), Err("invalid 3".to_owned()));
    let free = renaming.replace("(forall ((x Int)) (> x 0))", "(forall ((x Int)) (> y 0))");
    assert_eq!(verdict(&free), Err("invalid 3".to_owned()));
    // A rule that needs an empty context is not decided inside one.
    let context_free = format!(
        "{}(step t6 (cl) :rule hole)",
        renaming.replace(
            "(step t4 (cl (= (> x 0) (> y 0))) :rule cong :premises (t3))",
            "(step t2 (cl (not (not (not true))) true) :rule not_not)\
             (step t4 (cl (= (> x 0) (> y 0))) :rule cong :premises (t3))"
        )
    );
    assert_eq!(
        verdict(&context_free),
        Ok(ProofOutcome::Unverifiable { step: 2 })
    );
}

/// The numerals' forgery: `0`, `1` and `2` read as Booleans through
/// `equiv_neg1` and `equiv_neg2`, with `la_tautology`'s disequalities,
/// would refute any query from no assumption.
pub(super) fn numeral_forgery() -> String {
    let mut proof = String::new();
    for (a, b, id) in [("0", "1", "p"), ("0", "2", "q"), ("1", "2", "r")] {
        proof.push_str(&format!(
            "(step {id}d (cl (not (= {a} {b}))) :rule la_tautology)\n\
             (step {id}n (cl (= {a} {b}) (not {a}) (not {b})) :rule equiv_neg1)\n\
             (step {id}p (cl (= {a} {b}) {a} {b}) :rule equiv_neg2)\n\
             (step {id}1 (cl (not {a}) (not {b})) :rule resolution :premises ({id}n {id}d))\n\
             (step {id}2 (cl {a} {b}) :rule resolution :premises ({id}p {id}d))\n"
        ));
    }
    proof.push_str(
        "(step s1 (cl 0 (not 2)) :rule resolution :premises (p2 r1))\n\
         (step s2 (cl 0) :rule resolution :premises (q2 s1))\n\
         (step s3 (cl 2 (not 0)) :rule resolution :premises (r2 p1))\n\
         (step s4 (cl (not 0)) :rule resolution :premises (q1 s3))\n\
         (step s5 (cl) :rule resolution :premises (s2 s4))\n",
    );
    proof
}

/// SR-1788001 FND-001: a literal or formula operand that is not
/// `Bool`-sorted is `ProofStepInvalid`, so the numerals' forgery fails at
/// its first `equiv_neg1`, and the other propositional shapes over an
/// `Int` term fail too.
#[trace("TC-893")]
#[test]
fn an_ill_sorted_literal_is_invalid() {
    assert_eq!(verdict(&numeral_forgery()), Err("invalid 1".to_owned()));
    for step in [
        "(step t0 (cl (= 0 1) (not 0) (not 1)) :rule equiv_neg1)",
        "(step t0 (cl (= 0 1) 0 1) :rule equiv_neg2)",
        "(step t0 (cl (not (not (not x))) x) :rule not_not)",
        "(step t0 (cl (not (ite (> x 0) x y)) (> x 0) y) :rule ite1)",
        "(step t0 (cl (not (and x y)) x) :rule and :args (0))",
        "(step t0 (cl (not (= x y)) (not x) y) :rule eq_congruent_pred)",
    ] {
        assert_eq!(verdict(step), Err("invalid 0".to_owned()), "{step}");
    }
}

/// SR-1788001 FND-002: integer strengthening needs integral
/// coefficients, so `(* (/ 1 2) x) > 0` is not strengthened to `≥ 1`
/// and the refutation of the satisfiable `x > 0 ∧ x < 2` fails at it.
#[trace("TC-893")]
#[test]
fn strengthening_needs_integral_coefficients() {
    let query = read_query(
        b"(set-logic QF_LIA)\n(declare-const x Int)\n\
          (assert (> x 0))\n(assert (< x 2))\n(check-sat)\n",
    )
    .expect("the query reads");
    let invalid = |proof: &str| {
        let Reading::Read(proof) = read_proof(proof.as_bytes(), &query) else {
            panic!("the proof reads");
        };
        invalid_step(&proof, &query).expect("no stop")
    };
    assert_eq!(
        invalid(
            "(assume a0 (> x 0))\n(assume a1 (< x 2))\n\
             (step t0 (cl (not (> x 0)) (> (* (/ 1 2) x) 0)) :rule la_generic :args (1 2))\n\
             (step t1 (cl (not (> (* (/ 1 2) x) 0)) (not (< x 2))) :rule la_generic :args (2 1))\n\
             (step t2 (cl) :rule resolution :premises (a0 t0 t1 a1))\n"
        ),
        Some(3)
    );
    assert_eq!(
        invalid("(step t0 (cl (not (> (* (/ 1 2) x) 0)) (not (< x 2))) :rule la_tautology)\n"),
        Some(0)
    );
    // An integral coefficient is still strengthened.
    assert_eq!(
        invalid("(step t0 (cl (not (> (* 2 x) 0)) (not (< x 1))) :rule la_generic :args (1 2))\n"),
        None
    );
}

/// `cong` over a binary `=`: the equality holds its arguments in
/// canonical order, but cvc5's premises follow the source order of the
/// arguments, so a `cong` whose application is `=` is checked in either
/// orientation of each side (the Alethe implicit reordering of
/// equalities), with a reflexive argument omitted from the premises, and
/// a premise in either orientation.
#[trace("TC-893")]
#[test]
fn cong_over_an_equality_reads_its_arguments_in_source_order() {
    let premises = "(step t0 (cl (= y (+ y 1))) :rule hole)\
         (step t1 (cl (= x (+ x 1))) :rule hole)\
         (step t2 (cl (= y (+ x 1))) :rule hole)";
    let conclusion = |text: &str, ids: &str| {
        format!("{premises}(step t3 (cl {text}) :rule cong :premises ({ids}))")
    };
    let accepted = |proof: String| verdict(&proof) == Err("short 3".to_owned());
    // Both arguments differ, the sides' canonical orders disagree.
    assert!(accepted(conclusion(
        "(= (= y x) (= (+ y 1) (+ x 1)))",
        "t0 t1"
    )));
    // The conclusion's orientation and each premise's do not matter.
    assert!(accepted(conclusion(
        "(= (= (+ x 1) (+ y 1)) (= x y))",
        "t1 t0"
    )));
    // A reflexive argument is omitted from the premises.
    assert!(accepted(conclusion("(= (= y y) (= (+ y 1) y))", "t0")));
    // The premises must still match the arguments in some orientation.
    assert!(!accepted(conclusion(
        "(= (= y x) (= (+ y 1) (+ x 1)))",
        "t0 t2"
    )));
    assert!(!accepted(conclusion(
        "(= (= y x) (= (+ y 1) (+ x 1)))",
        "t0"
    )));
}

/// cvc5's shape of a `cong` over a shared reflexive term: the premise is
/// the equality of two `define-fun` proxies, the other premise is the
/// `refl` of a `:named` reflexive term, and the conclusion is a proxy.
#[trace("TC-893")]
#[test]
fn cong_accepts_proxy_conclusion_with_a_named_refl_premise() {
    let proof = "(define-fun @p_67 () Int y)(define-fun @p_45 () Int (+ y 1))\
         (define-fun @p_71 () Bool (= (= @p_67 x) (= @p_45 x)))\
         (step t34 (cl (= @p_67 @p_45)) :rule hole)\
         (step t35 (cl (! (= x x) :named @p_65)) :rule refl)\
         (step t36 (cl @p_71) :rule cong :premises (t34 t35))";
    assert_eq!(verdict(proof), Err("short 5".to_owned()));
    let wrong = proof.replace("(= @p_45 x)))", "(= @p_45 y)))");
    assert_eq!(verdict(&wrong), Err("invalid 5".to_owned()));
}

/// Only `=` is symmetric: `cong` over any other head reads its arguments
/// in source order, so swapped premises or a swapped side are refused,
/// while an n-ary application and an `=` of more than two operands are
/// read argument by argument with a reflexive operand omitted.
#[trace("TC-893")]
#[test]
fn cong_reorders_only_the_arguments_of_an_equality() {
    let premises = "(step t0 (cl (= y (+ y 1))) :rule hole)\
         (step t1 (cl (= x (+ x 1))) :rule hole)";
    let accepted = |text: &str, ids: &str| {
        let proof = format!("{premises}(step t2 (cl (= {text})) :rule cong :premises ({ids}))");
        match verdict(&proof) {
            Err(reason) if reason == "short 2" => true,
            Err(reason) if reason == "invalid 2" => false,
            other => panic!("{text} {ids}: {other:?}"),
        }
    };
    for head in ["-", "<", "+"] {
        let same = format!("({head} y x) ({head} (+ y 1) (+ x 1))");
        assert!(accepted(&same, "t0 t1"), "{head}");
        assert!(!accepted(&same, "t1 t0"), "{head}");
        let swapped = format!("({head} x y) ({head} (+ y 1) (+ x 1))");
        assert!(!accepted(&swapped, "t0 t1"), "{head}");
        assert!(!accepted(&swapped, "t1 t0"), "{head}");
    }
    // N-ary: the reflexive operand is omitted from the premises.
    assert!(accepted("(+ y 1 x) (+ (+ y 1) 1 (+ x 1))", "t0 t1"));
    assert!(!accepted("(+ y 1 x) (+ (+ y 1) 1 (+ x 1))", "t1 t0"));
    // An `=` of three operands is not reordered.
    assert!(accepted("(= y x 1) (= (+ y 1) (+ x 1) 1)", "t0 t1"));
    assert!(!accepted("(= y x 1) (= (+ y 1) (+ x 1) 1)", "t1 t0"));
}

fn boolean_rule_query() -> Query {
    read_query(
        b"(declare-const p Bool) (declare-const q Bool) (declare-const r Bool)
          (declare-const x Int) (declare-const y Int)
          (assert p) (assert (= p q)) (assert (not (= p q))) (assert (and p q))
          (assert (= x y)) (assert (= (= (= x y) true) (= x y)))",
    )
    .expect("the Boolean rule query reads")
}

fn read_rule_proof(text: &str, query: &Query) -> super::Proof {
    let Reading::Read(proof) = read_proof(text.as_bytes(), query) else {
        panic!("proof commands must parse: {text}");
    };
    proof
}

#[trace("TC-893", "FR-314-AC-26")]
#[test]
fn equivalence_elimination_checks_both_operand_orientations() {
    let root = context();
    let ctx = root.ctx();
    let query = boolean_rule_query();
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
            let proof = read_rule_proof(&text, &query);
            assert_eq!(proof.invalid_step(&query, &ctx).unwrap(), None, "{text}");
            assert_eq!(proof.commands[1].judge(&query, &ctx).unwrap(), Check::Holds);
        }
    }

    // The Step proof's nested A = B premise, isolated as a query assumption.
    let text = "(assume a0 (= (! (= (! (= x y) :named b) true) :named a) b))
                (step t0 (cl a (not b)) :rule equiv2 :premises (a0))";
    let proof = read_rule_proof(text, &query);
    assert_eq!(proof.invalid_step(&query, &ctx).unwrap(), None);
    assert_eq!(proof.commands[1].judge(&query, &ctx).unwrap(), Check::Holds);
}

#[trace("TC-893", "FR-314-AC-26")]
#[test]
fn equivalence_elimination_requires_the_exact_premise_and_pair() {
    let root = context();
    let ctx = root.ctx();
    let query = boolean_rule_query();
    let assert_invalid = |text: &str, index| {
        let proof = read_rule_proof(text, &query);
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
    let root = context();
    let ctx = root.ctx();
    let query = boolean_rule_query();
    let forward = "(step t0 (cl p (not q)) :rule equiv2 :premises (a0))
                   (assume a0 (= p q))";
    assert_eq!(
        read_rule_proof(forward, &query)
            .invalid_step(&query, &ctx)
            .unwrap(),
        Some(0)
    );

    let anchor = "(assume a0 (= p q))
                  (anchor :step close :args ((local Bool)))
                  (step close.t0 (cl p (not q)) :rule equiv2 :premises (a0))
                  (step close (cl (= local local)) :rule refl)";
    let proof = read_rule_proof(anchor, &query);
    assert_eq!(proof.invalid_step(&query, &ctx).unwrap(), None);
    assert_eq!(
        proof.commands[2].judge(&query, &ctx).unwrap(),
        Check::Undecided
    );
}

#[trace("TC-893", "FR-314-AC-27")]
#[test]
fn captured_boolean_simplifications_check_and_charge_expanded_terms() {
    let root = context();
    let ctx = root.ctx();
    let query = boolean_rule_query();
    let text = "(step t45 (cl (= (or (! (= x y) :named c) true) true)) :rule or_simplify)
                (step t46 (cl (= true (or true c))) :rule or_simplify)
                (step ite (cl (= (or c q) (ite c true q)))
                          :rule rare_rewrite :args (\"ite-then-true\" c q))
                (anchor :step close)
                (step close.t0 (cl (= (= c false) (not c))) :rule equiv_simplify)
                (step close.t1 (cl (= c (= true c))) :rule equiv_simplify)
                (step close (cl (= c c)) :rule refl)";
    let checked = read_rule_proof(text, &query);
    for index in [0, 1, 2, 4, 5] {
        assert_eq!(
            checked.commands[index].judge(&query, &ctx).unwrap(),
            Check::Holds
        );
    }
    let unchecked = text
        .replace(":rule or_simplify", ":rule unsupported")
        .replace(":rule equiv_simplify", ":rule unsupported")
        .replace("ite-then-true", "unsupported");
    let unchecked = read_rule_proof(&unchecked, &query);
    assert!(checked.edges() > unchecked.edges());
    for index in [0, 1, 2, 4, 5] {
        assert_eq!(
            unchecked.commands[index].judge(&query, &ctx).unwrap(),
            Check::Undecided
        );
    }
}

#[trace("TC-893", "FR-314-AC-27")]
#[test]
fn captured_boolean_simplifications_reject_supported_mutations() {
    let root = context();
    let ctx = root.ctx();
    let query = boolean_rule_query();
    for (conclusion_and_rule, extra) in [
        ("(= (or p true) false) :rule or_simplify", ""),
        ("(= (or p true) true) :rule or_simplify", ":args (p)"),
        ("(= (or p true) true) :rule or_simplify", ":premises (a0)"),
        ("(= (or p true) true) :rule or_simplify", ":discharge (a0)"),
        ("(= (or x true) true) :rule or_simplify", ""),
        ("(= (= p true) q) :rule equiv_simplify", ""),
        ("(= (= p false) p) :rule equiv_simplify", ""),
        ("(= (= p false) (not q)) :rule equiv_simplify", ""),
        ("(= (= p false) (not p)) :rule equiv_simplify", ":args (p)"),
        ("(= (= x true) p) :rule equiv_simplify", ""),
        (
            "(= (ite p true q) (or p r)) :rule rare_rewrite",
            ":args (\"ite-then-true\" p q)",
        ),
        (
            "(= (ite p true q) (or p q)) :rule rare_rewrite",
            ":args (\"ite-then-true\" r q)",
        ),
        (
            "(= (ite p true q) (or p q)) :rule rare_rewrite",
            ":args (\"ite-then-true\" p)",
        ),
        (
            "(= (ite p true q) (or p q)) :rule rare_rewrite",
            ":args (\"ite-then-true\" p q r)",
        ),
        (
            "(= (ite x true q) (or x q)) :rule rare_rewrite",
            ":args (\"ite-then-true\" x q)",
        ),
    ] {
        let (clause, rule) = conclusion_and_rule.split_once(" :rule ").unwrap();
        let text = format!("(assume a0 p)(step t0 (cl {clause}) :rule {rule} {extra})");
        let proof = read_rule_proof(&text, &query);
        assert_eq!(proof.invalid_step(&query, &ctx).unwrap(), Some(1), "{text}");
    }
    let multi = "(step t0 (cl (= (or p true) true) q) :rule or_simplify)";
    assert_eq!(
        read_rule_proof(multi, &query)
            .invalid_step(&query, &ctx)
            .unwrap(),
        Some(0)
    );
    let malformed = b"(step t0 (cl (= (or p true) true)) :rule or_simplify :args true)";
    assert!(matches!(read_proof(malformed, &query), Reading::Malformed));
}

#[trace("TC-893", "FR-314-AC-27")]
#[test]
fn captured_boolean_simplifications_require_list_attributes_when_present() {
    let root = context();
    let ctx = root.ctx();
    let query = boolean_rule_query();
    for body in [
        "(cl (= (or p true) true)) :rule or_simplify",
        "(cl (= (= p false) (not p))) :rule equiv_simplify",
    ] {
        let absent = read_rule_proof(&format!("(step t0 {body})"), &query);
        let empty = read_rule_proof(
            &format!("(step t0 {body} :args () :premises () :discharge ())"),
            &query,
        );
        for proof in [&absent, &empty] {
            assert_eq!(proof.commands[0].judge(&query, &ctx).unwrap(), Check::Holds);
        }
        assert_eq!(absent.edges(), empty.edges());
        for attribute in [":args", ":premises", ":discharge"] {
            let bare = format!("(step t0 {body} {attribute})");
            let (clause, rule) = body.split_once(" :rule ").unwrap();
            let before_rule = format!("(step t0 {clause} {attribute} :rule {rule})");
            for text in [bare, before_rule] {
                assert!(
                    matches!(read_proof(text.as_bytes(), &query), Reading::Malformed),
                    "{text}"
                );
            }
        }
    }
    let clause = "(cl (= (ite p true q) (or p q)))";
    let rule = ":rule rare_rewrite";
    let args = r#":args ("ite-then-true" p q)"#;
    let named = read_rule_proof(&format!("(step t0 {clause} {rule} {args})"), &query);
    let empty = read_rule_proof(
        &format!("(step t0 {clause} {rule} {args} :premises () :discharge ())"),
        &query,
    );
    assert_eq!(empty.commands[0].judge(&query, &ctx).unwrap(), Check::Holds);
    assert_eq!(named.edges(), empty.edges());
    let define_alias =
        format!(r#"(step t0 {clause} {rule} :args ((! "ite-then-true" :named tag) p q))"#);
    let expanded = read_rule_proof(
        &format!("{define_alias}(step t1 {clause} {rule} :args (tag p q))"),
        &query,
    );
    assert_eq!(
        expanded.commands[1].judge(&query, &ctx).unwrap(),
        Check::Holds
    );
    assert_eq!(expanded.edges(), 2 * named.edges());
    for text in [
        format!("(step t0 {clause} {rule} :args)"),
        format!("(step t0 {clause} :args {rule})"),
    ] {
        let unnamed = read_rule_proof(&text, &query);
        assert_eq!(
            unnamed.commands[0].judge(&query, &ctx).unwrap(),
            Check::Undecided
        );
    }
    for text in [
        format!("(step t0 {clause} {rule} {args} :premises)"),
        format!("(step t0 {clause} {rule} :premises {args})"),
        format!("(step t0 {clause} {rule} {args} :discharge)"),
        format!("(step t0 {clause} {rule} :discharge {args})"),
        format!("{define_alias}(step t1 {clause} {rule} :args (tag p q) :premises)"),
        format!("{define_alias}(step t1 {clause} {rule} :discharge :args (tag p q))"),
    ] {
        assert!(
            matches!(read_proof(text.as_bytes(), &query), Reading::Malformed),
            "{text}"
        );
    }
}

#[trace("TC-893", "FR-314-AC-27")]
#[test]
fn captured_boolean_simplifications_distinguish_the_overlapping_ite_rules() {
    let root = context();
    let ctx = root.ctx();
    let query = boolean_rule_query();
    for (result, expected) in [
        ("(or true q)", Check::Holds),
        ("true", Check::Undecided),
        ("false", Check::Fails),
        ("(or true r)", Check::Fails),
    ] {
        let text = format!(
            r#"(step t0 (cl (= (ite true true q) {result}))
                        :rule rare_rewrite :args ("ite-then-true" true q))"#
        );
        let proof = read_rule_proof(&text, &query);
        assert_eq!(
            proof.commands[0].judge(&query, &ctx).unwrap(),
            expected,
            "{text}"
        );
    }
}

#[trace("TC-893", "FR-314-AC-27")]
#[test]
fn other_simplifications_and_substitution_contexts_stay_unchecked() {
    let root = context();
    let ctx = root.ctx();
    let query = boolean_rule_query();
    for step in [
        "(cl (= (ite true p q) p)) :rule rare_rewrite :args (\"ite-then-true\" p q)",
        "(cl (= (ite p false q) (and (not p) q))) :rule rare_rewrite :args (\"ite-then-true\" p q)",
        "(cl (= (ite p true q) (or p q))) :rule rare_rewrite :args (\"ite-then-true\" x q)",
        "(cl (= (or p false) p)) :rule or_simplify",
        "(cl (= (or p q true) true)) :rule or_simplify",
        "(cl (= (= p q) (= q p))) :rule equiv_simplify",
        "(cl (= (= true false) false)) :rule equiv_simplify",
        "(cl (= (>= x y) (>= (- x y) 0))) :rule rare_rewrite :args (\"arith-geq-norm1-int\" x y)",
    ] {
        let text = format!("(step t0 {step})");
        let proof = read_rule_proof(&text, &query);
        assert_eq!(
            proof.commands[0].judge(&query, &ctx).unwrap(),
            Check::Undecided,
            "{text}"
        );
    }
    for step in [
        "(cl (= (ite p true q) (or p q))) :rule rare_rewrite :args (\"ite-then-true\" p q)",
        "(cl (= (or p true) true)) :rule or_simplify",
        "(cl (= (= p false) (not p))) :rule equiv_simplify",
    ] {
        let text = format!(
            "(anchor :step close :args ((p Bool)))
             (step close.t0 {step})(step close (cl (= p p)) :rule refl)"
        );
        let proof = read_rule_proof(&text, &query);
        assert_eq!(
            proof.commands[1].judge(&query, &ctx).unwrap(),
            Check::Undecided,
            "{text}"
        );
    }
}
