// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 "Refinement queries" (TC-900) and FR-314 "Refinement certificates"
//! (TC-893, TC-1165): `encode_refinement_query` and
//! `check_refinement_smt_proof` over ADR-020 §8's `CasRefinesCounter`, with
//! hand-written Alethe refutations of its queries; and FR-146's settlement of
//! the per-step simulation records and the safety half from them (TC-551).

mod false_claim;

use filament_exact::Cancel;
use fsl_eval::smt::{
    RefinementCertificateRequest, RefinementQueryKind, Refusal, SmtEncodingRefusal,
};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_replay::{
    certify_step_records, check_refinement_smt_proof, settle_step_records, CertificateCheckLimits,
    CertificateLocus, CertificateRejection, CertificateRule, Certification, IncompleteCause,
    InconclusiveCause, ItemLabel, ModelCheckLimit, OtherBackendResult, ProofBasis, ProofFormat,
    QueryPart, RefinementFailure, RefinementSmtCertificate, RefinementTraceSettlement,
    SettlementBasis, SmtProofCheck, StepCertification, StepRecordVerdict, StepRecordsSettlement,
    TerminalValue, UnavailabilityCause,
};
use ix_trace_rs::trace;

use crate::refinement_fixture::{
    cas_refines_counter, cas_refines_counter_add, mutated, Variant, World,
};
use crate::refinement_proofs::{
    assertions, certificate, encode, operands, part, row_of, smt_request, with_request,
};

fn check(
    request: &RefinementCertificateRequest<'_>,
    certificate: &RefinementSmtCertificate,
) -> Result<SmtProofCheck, CertificateRejection> {
    check_refinement_smt_proof(
        &smt_request(request),
        certificate,
        &CertificateCheckLimits::default(),
        &Cancel::new(),
    )
}

fn assert_rejected(
    result: Result<SmtProofCheck, CertificateRejection>,
    rule: CertificateRule,
    at: CertificateLocus,
) {
    let Err(actual) = result else {
        panic!("the certificate must be rejected: {result:?}");
    };
    assert_eq!(actual.rule, rule);
    match (&actual.at, &at) {
        (CertificateLocus::Query { part: actual }, CertificateLocus::Query { part: expected }) => {
            assert_eq!(actual, expected);
        }
        (
            CertificateLocus::ProofStep {
                part: actual_part,
                index: actual_index,
            },
            CertificateLocus::ProofStep {
                part: expected_part,
                index: expected_index,
            },
        ) => {
            assert_eq!(actual_part, expected_part);
            assert_eq!(actual_index, expected_index);
        }
        (
            CertificateLocus::CertificatePointer(actual),
            CertificateLocus::CertificatePointer(expected),
        ) => {
            assert_eq!(actual, expected);
        }
        _ => panic!(
            "certificate locus variant changed: actual={:?} expected={at:?}",
            actual.at
        ),
    }
}

fn step_part(row: u64) -> QueryPart {
    QueryPart::Step { row: Some(row) }
}

fn output_owner() -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        work_units: 100_000,
        output_bytes: 1_000_000,
    })
}

fn holding_verdicts(count: usize) -> Vec<StepRecordVerdict> {
    (0..count).map(|_| StepRecordVerdict::Holds).collect()
}

fn assert_inductive_proof(value: &TerminalValue, expected: Certification) {
    let TerminalValue::Proved {
        basis,
        certification,
    } = value.native_value()
    else {
        panic!("expected an inductive proof, got {value:?}");
    };
    assert!(
        matches!(basis, ProofBasis::Inductive { depth: 1 }),
        "{basis:?}"
    );
    assert_eq!(*certification, expected);
}

fn assert_certificate_rejection(
    value: &TerminalValue,
    rule: CertificateRule,
    at: CertificateLocus,
) {
    let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
        rule: actual_rule,
        at: actual_at,
    }) = value.native_value()
    else {
        panic!("expected a certificate rejection, got {value:?}");
    };
    assert_eq!(*actual_rule, rule);
    match (actual_at.as_locus(), &at) {
        (CertificateLocus::Query { part: actual }, CertificateLocus::Query { part: expected }) => {
            assert_eq!(actual, expected);
        }
        (
            CertificateLocus::ProofStep {
                part: actual_part,
                index: actual_index,
            },
            CertificateLocus::ProofStep {
                part: expected_part,
                index: expected_index,
            },
        ) => {
            assert_eq!(actual_part, expected_part);
            assert_eq!(actual_index, expected_index);
        }
        _ => panic!(
            "certificate rejection locus changed: {:?}",
            actual_at.as_locus()
        ),
    }
}

/// `proof` with its command `index` (one command per line) replaced by
/// `command`.
fn with_command(proof: &[u8], index: usize, command: &str) -> Vec<u8> {
    let text = String::from_utf8(proof.to_vec()).expect("UTF-8");
    let mut lines: Vec<String> = text.lines().map(str::to_owned).collect();
    lines[index] = command.to_owned();
    lines.join("\n").into_bytes()
}

/// FR-315-AC-6 (TC-900): the `Initial` and `Step` queries of
/// `CasRefinesCounter`, their determinism, and the `any`, `_` and
/// out-of-fragment refusals.
#[trace("TC-900", "FR-315-AC-6")]
#[test]
fn refinement_queries_encode_the_initial_and_step_obligations() {
    let world = World::new(&cas_refines_counter());
    let peek = row_of(&world, "peek");
    let commit = row_of(&world, "commitA");
    with_request(&world, |request| {
        let initial = encode(request, RefinementQueryKind::Initial).expect("encodes");
        assert_eq!(
            initial,
            "(set-logic QF_LIA)\n\
             (declare-const s0.c.busyA Bool)\n\
             (declare-const s0.c.busyB Bool)\n\
             (declare-const s0.c.tmpA Int)\n\
             (declare-const s0.c.tmpB Int)\n\
             (declare-const s0.c.value Int)\n\
             (assert (and (<= 0 s0.c.tmpA) (<= s0.c.tmpA 2)))\n\
             (assert (and (<= 0 s0.c.tmpB) (<= s0.c.tmpB 2)))\n\
             (assert (and (<= 0 s0.c.value) (<= s0.c.value 2)))\n\
             (assert (and (not s0.c.busyA) (not s0.c.busyB) (= s0.c.tmpA 0) (= s0.c.tmpB 0) (= s0.c.value 0)))\n\
             (assert (not (= s0.c.value 0)))\n\
             (check-sat)\n"
        );
        assert_eq!(
            encode(request, RefinementQueryKind::Initial).expect("encodes"),
            initial
        );

        let stutter = encode(request, RefinementQueryKind::Step { row: peek }).expect("encodes");
        assert!(stutter.contains("(declare-const s1.c.value Int)\n"));
        assert_eq!(
            assertions(&stutter).last().copied(),
            Some(
                "(and (= s1.c.busyA s0.c.busyA) (= s1.c.busyB s0.c.busyB) \
                 (= s1.c.tmpA s0.c.tmpA) (= s1.c.tmpB s0.c.tmpB) (= s1.c.value s0.c.value) \
                 (not (= s1.c.value s0.c.value)))"
            )
        );
        assert_eq!(
            encode(request, RefinementQueryKind::Step { row: peek }).expect("encodes"),
            stutter
        );

        let operation =
            encode(request, RefinementQueryKind::Step { row: commit }).expect("encodes");
        assert_eq!(
            assertions(&operation).last().copied(),
            Some(
                "(and s0.c.busyA (= s0.c.tmpA s0.c.value) (< s0.c.value 2) \
                 (or (not (< s0.c.tmpA 2)) (and (<= (- 1) s0.c.tmpA) (<= s0.c.tmpA 1))) \
                 (< s0.c.tmpA 2) (= s1.c.value (+ s0.c.tmpA 1)) (not s1.c.busyA) \
                 (= s1.c.busyB s0.c.busyB) (= s1.c.tmpA s0.c.tmpA) (= s1.c.tmpB s0.c.tmpB) \
                 (not (and (< s0.c.value 2) \
                 (or (not (< s0.c.value 2)) (and (<= (- 1) s0.c.value) (<= s0.c.value 1))) \
                 (= s1.c.value (+ s0.c.value 1)))))"
            )
        );
    });

    let any = World::new(&mutated(
        &cas_refines_counter(),
        "step Impl::Counter::commitB -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitB -> any;",
    ));
    let commit_b = row_of(&any, "commitB");
    with_request(&any, |request| {
        assert_eq!(
            encode(request, RefinementQueryKind::Step { row: commit_b }),
            Err(Refusal::RefinementAnyRow { row: commit_b }.into())
        );
    });

    let add = World::with(Variant::ADD, &cas_refines_counter_add());
    let bump = row_of(&add, "bump");
    with_request(&add, |request| {
        assert_eq!(
            encode(request, RefinementQueryKind::Step { row: bump }),
            Err(Refusal::RefinementOpenArgument {
                row: bump,
                argument: 0
            }
            .into())
        );
    });

    let nonlinear = World::new(&mutated(
        &cas_refines_counter(),
        "value = self.value;",
        "value = if self.value * self.tmpA = 0 then self.value else self.tmpA;",
    ));
    with_request(&nonlinear, |request| {
        let refused = encode(request, RefinementQueryKind::Initial).expect_err("refuses");
        let SmtEncodingRefusal::Refused(Refusal::OutOfFragment { locus, .. }) = &refused else {
            panic!("out-of-fragment, not {refused:?}");
        };
        assert_eq!(refused.code(), Some("out-of-fragment"));
        assert_eq!(locus.clause, "c.value");
    });
}

/// FR-314-AC-4 (TC-893): `CasRefinesCounter`'s refinement certificate is
/// verified, and each of AC-4's tamperings is rejected, unverifiable or
/// unencodable at its part.
#[trace("TC-893", "FR-314-AC-4", "FR-314-AC-9")]
#[test]
fn refinement_certificates_check_part_by_part() {
    let world = World::new(&cas_refines_counter());
    with_request(&world, |request| {
        let valid = certificate(request, 7);
        assert!(matches!(
            check(request, &valid),
            Ok(SmtProofCheck::Verified)
        ));

        let mut short = valid.clone();
        short.steps.pop();
        short.steps[0].proof = with_command(
            &valid.steps[0].proof,
            3,
            "(step t9 (cl) :rule hole :premises (a1 t0))",
        );
        assert_rejected(
            check(request, &short),
            CertificateRule::ShapeMismatch,
            CertificateLocus::Query { part: step_part(6) },
        );
        let mut long = valid.clone();
        long.steps.push(valid.steps[0].clone());
        long.steps[0].proof = with_command(
            &valid.steps[0].proof,
            3,
            "(step t9 (cl) :rule hole :premises (a1 t0))",
        );
        assert_rejected(
            check(request, &long),
            CertificateRule::ShapeMismatch,
            CertificateLocus::Query { part: step_part(7) },
        );

        let mut swapped = valid.clone();
        std::mem::swap(&mut swapped.base, &mut swapped.steps[0]);
        assert_rejected(
            check(request, &swapped),
            CertificateRule::QueryMismatch,
            CertificateLocus::Query {
                part: QueryPart::Base,
            },
        );

        let mut replaced = valid.clone();
        replaced.steps[2].query = valid.steps[3].query.clone();
        assert_rejected(
            check(request, &replaced),
            CertificateRule::QueryMismatch,
            CertificateLocus::Query { part: step_part(2) },
        );

        let mut invalid = valid.clone();
        invalid.steps[4].proof = with_command(
            &valid.steps[4].proof,
            3,
            "(step t9 (cl false) :rule and :premises (a0))",
        );
        assert_rejected(
            check(request, &invalid),
            CertificateRule::ProofStepInvalid,
            CertificateLocus::ProofStep {
                part: step_part(4),
                index: 3,
            },
        );

        let mut hole = valid.clone();
        hole.base.proof = with_command(
            &valid.base.proof,
            3,
            "(step t1 (cl) :rule hole :premises (a1 t0))",
        );
        assert!(matches!(
            check(request, &hole),
            Ok(SmtProofCheck::Unverifiable {
                part: QueryPart::Base,
                step: 3
            })
        ));
    });

    let add = World::with(Variant::ADD, &cas_refines_counter_add());
    let bump = row_of(&add, "bump");
    with_request(&add, |request| {
        let mut unencodable = certificate(request, 8);
        unencodable.steps[usize::try_from(bump).expect("small")] =
            part("anything".to_owned(), "(not a proof".to_owned());
        assert!(
            matches!(check(request, &unencodable), Ok(SmtProofCheck::Unencodable {
            part: QueryPart::Step { row: Some(row) }
        }) if row == bump)
        );
    });
}

/// Part of FR-314-AC-5 (TC-1165): `CasRefinesCounter`'s certificate checked
/// with `max_certificate_bytes` 1 stops naming `max_certificate_bytes`, and
/// twice under one budget gives one result; a cancelled handle stops it.
#[trace("TC-1165")]
#[test]
fn a_refinement_check_stops_at_its_byte_budget() {
    let world = World::new(&cas_refines_counter());
    with_request(&world, |request| {
        let certificate = certificate(request, 7);
        let limits = CertificateCheckLimits {
            max_certificate_bytes: 1,
            ..CertificateCheckLimits::default()
        };
        for _ in 0..2 {
            assert!(matches!(
                check_refinement_smt_proof(
                    &smt_request(request),
                    &certificate,
                    &limits,
                    &Cancel::new()
                ),
                Ok(SmtProofCheck::Stopped(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::CertificateMaxBytes,
                    value: 1,
                    required: None
                }))
            ));
        }
        let cancel = Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            check_refinement_smt_proof(
                &smt_request(request),
                &certificate,
                &CertificateCheckLimits::default(),
                &cancel
            ),
            Ok(SmtProofCheck::Stopped(IncompleteCause::Cancelled {
                source: filament_exact::CancelCause::Requested
            }))
        ));
    });
}

/// FR-314-AC-19 (TC-893): polynomial normalization charges the same edge
/// budget as reading the certificate, and exhaustion stops the check.
#[trace("TC-893", "FR-314-AC-19")]
#[test]
fn polynomial_normalization_stops_at_the_certificate_edge_budget() {
    let world = World::new(&cas_refines_counter());
    with_request(&world, |request| {
        let mut certificate = certificate(request, 7);
        let base_proof = std::str::from_utf8(&certificate.base.proof).expect("proof is UTF-8");
        certificate.base.proof = format!(
            "(step qsl1373_poly_budget (cl (= (* (+ s0.c.value s0.c.tmpA) (+ s0.c.tmpA 1)) (+ (* s0.c.value s0.c.tmpA) s0.c.value (* s0.c.tmpA s0.c.tmpA) s0.c.tmpA))) :rule poly_simp)\n{base_proof}"
        )
        .into_bytes();

        let mut full_budget = CertificateCheckLimits::default().max_certificate_edges;
        let verified = |max_certificate_edges| {
            let limits = CertificateCheckLimits {
                max_certificate_edges,
                ..CertificateCheckLimits::default()
            };
            check_refinement_smt_proof(&smt_request(request), &certificate, &limits, &Cancel::new())
        };
        assert!(matches!(verified(full_budget), Ok(SmtProofCheck::Verified)));

        let mut too_small = 0;
        while full_budget - too_small > 1 {
            let candidate = too_small + (full_budget - too_small) / 2;
            match verified(candidate) {
                Ok(SmtProofCheck::Verified) => full_budget = candidate,
                Ok(SmtProofCheck::Stopped(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::CertificateMaxEdges,
                    value,
                    ..
                })) if value == candidate => too_small = candidate,
                result => panic!("unexpected check at edge budget {candidate}: {result:?}"),
            }
        }

        assert!(matches!(verified(full_budget), Ok(SmtProofCheck::Verified)));
        let one_short = full_budget - 1;
        let stopped = IncompleteCause::LimitReached {
            limit: ModelCheckLimit::CertificateMaxEdges,
            value: one_short,
            required: None,
        };
        assert!(matches!(verified(one_short), Ok(SmtProofCheck::Stopped(
            IncompleteCause::LimitReached {
                limit: ModelCheckLimit::CertificateMaxEdges, value, required: None
            }
        )) if value == one_short));
        let checked = StepCertification::of_check(
            Some(Ok(SmtProofCheck::Stopped(stopped))),
            7,
            output_owner(),
        )
        .expect("the fixture native construction succeeds");
        let settled = settle_step_records(holding_verdicts(8), checked, &[], no_replay)
            .expect("the fixture native construction succeeds");
        assert!(settled.records.iter().all(|record| matches!(
            record.value.incomplete_cause(), Some(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::CertificateMaxEdges, value, required: None
            }) if *value == one_short
        )));
        assert!(matches!(settled.safety().value.incomplete_cause(),
            Some(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::CertificateMaxEdges, value, required: None
            }) if *value == one_short));
    });
}

const AA_INV: &str = "invariant AaInv using inf on Impl::Counter at current { self.tmpA <= 2 }\n";
const CAS_INV: &str = "invariant CasInv using inf on Impl::Counter at current { \
     self.busyA or self.tmpA <= self.value }\n";
const ABS_INV: &str =
    "invariant AbsInv using inf on Spec::Counter at current { self.value <= 2 }\n";

/// TC-900's `CasRefinesCounter2`: two counters `c0` < `c1`, with `clauses`
/// after the refinement.
fn counter2(clauses: &str) -> World {
    World::with_keys(
        Variant::CAS,
        &format!("{}\n{clauses}", cas_refines_counter()),
        &["c0", "c1"],
    )
}

/// The command heads of `script`, in order.
fn heads(script: &str) -> Vec<&str> {
    script
        .lines()
        .map(|line| line[1..].split([' ', ')']).next().unwrap_or_default())
        .collect()
}

/// FR-315-AC-53 (TC-900): the refinement queries' normative layout over
/// `CasRefinesCounter2`, and each layout mutation rejected `QueryMismatch`.
#[trace("TC-900", "FR-315-AC-53")]
#[test]
fn refinement_queries_print_in_the_normative_order() {
    let world = counter2(&format!("{AA_INV}{CAS_INV}{ABS_INV}"));
    let commit = row_of(&world, "commitA");
    let (initial, step) = with_request(&world, |request| {
        (
            encode(request, RefinementQueryKind::Initial).expect("encodes"),
            encode(request, RefinementQueryKind::Step { row: commit }).expect("encodes"),
        )
    });
    let declarations = 10;
    let ranges = 6;
    let mut expected = vec!["set-logic"];
    expected.extend(std::iter::repeat_n("declare-const", declarations));
    expected.extend(std::iter::repeat_n("assert", ranges + 1 + 4 + 1));
    expected.push("check-sat");
    assert_eq!(heads(&initial), expected);
    let declared: Vec<&str> = initial
        .lines()
        .filter_map(|line| line.strip_prefix("(declare-const "))
        .map(|rest| rest.split(' ').next().unwrap_or_default())
        .collect();
    assert_eq!(
        declared,
        [
            "s0.c0.busyA",
            "s0.c0.busyB",
            "s0.c0.tmpA",
            "s0.c0.tmpB",
            "s0.c0.value",
            "s0.c1.busyA",
            "s0.c1.busyB",
            "s0.c1.tmpA",
            "s0.c1.tmpB",
            "s0.c1.value",
        ]
    );
    let hypotheses = [
        "(<= s0.c0.tmpA 2)",
        "(<= s0.c1.tmpA 2)",
        "(or s0.c0.busyA (<= s0.c0.tmpA s0.c0.value))",
        "(or s0.c1.busyA (<= s0.c1.tmpA s0.c1.value))",
    ];
    let asserted = assertions(&initial);
    assert_eq!(asserted[ranges + 1..ranges + 5], hypotheses);
    assert!(asserted[ranges + 5].starts_with("(not "));

    let step_asserted = assertions(&step);
    assert_eq!(step_asserted.len(), 2 * ranges + 4 + 1);
    assert_eq!(step_asserted[2 * ranges..2 * ranges + 4], hypotheses);
    assert!(
        !step.contains("(not s0.c0.busyA) (not s0.c0.busyB)"),
        "no initial predicate"
    );
    let row = step_asserted[2 * ranges + 4];
    let applications = operands(row);
    assert_eq!(applications.len(), 3, "(or <c0> <c1>)");
    assert_eq!(applications[0], "or");
    assert!(applications[1].contains("s0.c0.busyA") && !applications[1].contains("s0.c1.busyA"));
    assert!(applications[2].contains("s0.c1.busyA"));
    for application in &applications[1..] {
        let conjuncts = operands(application);
        assert!(conjuncts
            .last()
            .is_some_and(|last| last.starts_with("(not ")));
    }
    with_request(&world, |request| {
        assert_eq!(
            encode(request, RefinementQueryKind::Initial).expect("encodes"),
            initial
        );
        assert_eq!(
            encode(request, RefinementQueryKind::Step { row: commit }).expect("encodes"),
            step
        );
    });

    // No digest-derived order: renaming moves the clause, source order
    // changes nothing.
    let renamed = counter2(&format!("{}{CAS_INV}", AA_INV.replace("AaInv", "ZzInv")));
    let renamed_initial = with_request(&renamed, |request| {
        encode(request, RefinementQueryKind::Initial)
    })
    .expect("encodes");
    assert_eq!(
        assertions(&renamed_initial)[ranges + 1..ranges + 5],
        [hypotheses[2], hypotheses[3], hypotheses[0], hypotheses[1]]
    );
    let reversed = counter2(&format!("{ABS_INV}{CAS_INV}{AA_INV}"));
    assert_eq!(
        with_request(&reversed, |request| encode(
            request,
            RefinementQueryKind::Initial
        ))
        .expect("encodes"),
        initial
    );

    // Each mutation is rejected `QueryMismatch` at the row's part.
    let replace = |from: &str, to: &str| step.replacen(from, to, 1);
    let line = |term: &str| format!("(assert {term})\n");
    let initial_predicate = assertions(&initial)[ranges];
    let without_rule = |application: &str| {
        let conjuncts = operands(application);
        format!("({})", conjuncts[..conjuncts.len() - 1].join(" "))
    };
    let mutations = [
        replace(
            row,
            &format!("(or {} {})", applications[2], applications[1]),
        ),
        replace(
            &format!("{}{}", line(hypotheses[1]), line(hypotheses[2])),
            &format!("{}{}", line(hypotheses[2]), line(hypotheses[1])),
        )
        .replacen(&line(hypotheses[0]), &line(hypotheses[2]), 1)
        .replacen(&line(hypotheses[3]), &line(hypotheses[1]), 1),
        replace(&line(hypotheses[0]), &line("(<= s1.c0.tmpA 2)")),
        replace(
            &line(hypotheses[0]),
            &format!("{}{}", line(initial_predicate), line(hypotheses[0])),
        ),
        replace(
            &line(row),
            &format!("{}{}", line(applications[1]), line(applications[2])),
        ),
        replace(
            &line(row),
            &format!(
                "{}{}",
                line(&format!(
                    "(or {} {})",
                    without_rule(applications[1]),
                    without_rule(applications[2])
                )),
                line("(not (or R_c0 R_c1))")
            ),
        ),
    ];
    with_request(&world, |request| {
        let rows = u64::try_from(world.refinement().steps().len()).expect("small");
        let honest = |row: u64| {
            part(
                encode(request, RefinementQueryKind::Step { row }).expect("encodes"),
                String::new(),
            )
        };
        for mutated in mutations {
            assert_ne!(mutated, step);
            let certificate = RefinementSmtCertificate {
                format: ProofFormat::Alethe,
                base: part(initial.clone(), String::new()),
                steps: (0..rows)
                    .map(|row| {
                        if row == commit {
                            part(mutated.clone(), String::new())
                        } else {
                            honest(row)
                        }
                    })
                    .collect(),
            };
            assert_rejected(
                check(request, &certificate),
                CertificateRule::QueryMismatch,
                CertificateLocus::Query {
                    part: step_part(commit),
                },
            );
        }
    });
}

/// FR-314: a refused initial query has no expected query, so the base part
/// is rejected `QueryMismatch`, never `Unencodable`.
#[trace("TC-893")]
#[test]
fn a_refused_initial_query_rejects_the_base_part() {
    let world = World::new(&mutated(
        &cas_refines_counter(),
        "value = self.value;",
        "value = if self.value * self.tmpA = 0 then self.value else self.tmpA;",
    ));
    with_request(&world, |request| {
        let certificate = RefinementSmtCertificate {
            format: ProofFormat::Alethe,
            base: part("(check-sat)\n".to_owned(), String::new()),
            steps: (0..7).map(|_| part(String::new(), String::new())).collect(),
        };
        assert_rejected(
            check(request, &certificate),
            CertificateRule::QueryMismatch,
            CertificateLocus::Query {
                part: QueryPart::Base,
            },
        );
    });
}

fn proved(certification: Certification) -> TerminalValue {
    TerminalValue::Proved {
        basis: ProofBasis::Inductive { depth: 1 },
        certification,
    }
}

fn no_replay() -> Result<RefinementTraceSettlement, fsl_replay::ReplayRefusal> {
    panic!("only an initial counterexample is replayed")
}

/// TC-551, the certificate part of FR-146-AC-4: every record of
/// `CasRefinesCounter` whose obligation holds settles `Certified` exactly when
/// FR-314 verifies the refinement's certificate, `Uncertified` with no
/// certificate, and every record of `CasRefinesCounterAdd`, whose `_` row
/// FR-315 refuses to encode, `Uncertified`.
#[trace("TC-551", "FR-146-AC-4", "FR-314-AC-9")]
#[test]
fn step_records_are_certified_only_by_a_verified_certificate() {
    let world = World::new(&cas_refines_counter());
    with_request(&world, |request| {
        let valid = certificate(request, 7);
        let limits = CertificateCheckLimits::default();
        let cancel = Cancel::new();
        for (certificate, certification) in [
            (Some(&valid), Certification::Certified),
            (None, Certification::Uncertified),
        ] {
            let checked = certify_step_records(
                &smt_request(request),
                certificate,
                7,
                &limits,
                &cancel,
                output_owner(),
            )
            .expect("the fixture native construction succeeds");
            let settled = settle_step_records(holding_verdicts(8), checked, &[], no_replay)
                .expect("the fixture native construction succeeds");
            assert!(settled.records.iter().all(|record| {
                assert_inductive_proof(&record.value, certification);
                record.basis == SettlementBasis::DecisiveWitness
            }));
            assert_inductive_proof(&settled.safety().value, certification);
            assert_eq!(settled.safety().basis, SettlementBasis::DecisiveWitness);
        }
    });

    let add = World::with(Variant::ADD, &cas_refines_counter_add());
    let bump = usize::try_from(row_of(&add, "bump")).expect("small");
    with_request(&add, |request| {
        let mut unencodable = certificate(request, 8);
        unencodable.steps[bump] = part("anything".to_owned(), "(not a proof".to_owned());
        let checked = certify_step_records(
            &smt_request(request),
            Some(&unencodable),
            8,
            &CertificateCheckLimits::default(),
            &Cancel::new(),
            output_owner(),
        )
        .expect("the fixture native construction succeeds");
        let settled = settle_step_records(holding_verdicts(9), checked, &[], no_replay)
            .expect("the fixture native construction succeeds");
        assert!(settled.records.iter().all(|record| {
            assert_inductive_proof(&record.value, Certification::Uncertified);
            true
        }));
        assert_inductive_proof(&settled.safety().value, Certification::Uncertified);
    });
}

/// FR-146-AC-7 (TC-551): the settlement map fed FR-314's results directly.
/// A rejection at a part makes that part's record `CertificateRejected`
/// with FR-314's rule and locus, never `proved`, and every other record
/// `Uncertified`; an unverifiable certificate leaves every holding record
/// `Proved{Inductive{1}, Uncertified}`.
#[trace("TC-551", "FR-146-AC-7")]
#[test]
fn a_rejected_part_rejects_only_its_record() {
    for (part, record) in [(QueryPart::Base, 0), (step_part(2), 3)] {
        let rejection = CertificateRejection {
            rule: CertificateRule::ProofStepInvalid,
            at: CertificateLocus::ProofStep { part, index: 3 },
        };
        let checked = StepCertification::of_check(Some(Err(rejection)), 7, output_owner())
            .expect("the fixture native construction succeeds");
        let settled = settle_step_records(holding_verdicts(8), checked, &[], no_replay)
            .expect("the fixture native construction succeeds");
        assert_eq!(settled.records.len(), 8);
        for (index, actual) in settled.records.iter().enumerate() {
            if index == record {
                assert_certificate_rejection(
                    &actual.value,
                    CertificateRule::ProofStepInvalid,
                    CertificateLocus::ProofStep { part, index: 3 },
                );
            } else {
                assert_inductive_proof(&actual.value, Certification::Uncertified);
            }
        }
        assert_eq!(settled.records[record].basis, SettlementBasis::Unsettled);
        assert_certificate_rejection(
            &settled.safety().value,
            CertificateRule::ProofStepInvalid,
            CertificateLocus::ProofStep { part, index: 3 },
        );
    }

    // A shape mismatch past the last row names no record: every record is
    // `Uncertified`, and the half is still rejected.
    let checked = StepCertification::of_check(
        Some(Err(CertificateRejection {
            rule: CertificateRule::ShapeMismatch,
            at: CertificateLocus::Query { part: step_part(7) },
        })),
        7,
        output_owner(),
    )
    .expect("the fixture native construction succeeds");
    let settled = settle_step_records(holding_verdicts(8), checked, &[], no_replay)
        .expect("the fixture native construction succeeds");
    assert!(settled.records.iter().all(|record| {
        assert_inductive_proof(&record.value, Certification::Uncertified);
        true
    }));
    assert_certificate_rejection(
        &settled.safety().value,
        CertificateRule::ShapeMismatch,
        CertificateLocus::Query { part: step_part(7) },
    );

    for check in [
        SmtProofCheck::Unverifiable {
            part: step_part(1),
            step: 3,
        },
        SmtProofCheck::Unencodable { part: step_part(1) },
    ] {
        let checked = StepCertification::of_check(Some(Ok(check)), 7, output_owner())
            .expect("the fixture native construction succeeds");
        let settled = settle_step_records(holding_verdicts(8), checked, &[], no_replay)
            .expect("the fixture native construction succeeds");
        assert!(settled.records.iter().all(|record| {
            assert_inductive_proof(&record.value, Certification::Uncertified);
            true
        }));
    }
}

/// TC-551, FSpec FR-468 "Settlement": the safety half takes the first rule
/// that applies, in the order initial counterexample, hypothesis item not
/// `proved`, step counterexample, certificate shown wrong, other backend
/// result, then the proof, `Certified` only when every record and every
/// hypothesis item is.
#[trace("TC-551", "FR-146-AC-8")]
#[test]
fn the_safety_half_settles_by_the_first_rule_that_applies() {
    let hypothesis = filament_exact::NodeKey::new(
        "fixture",
        vec![filament_exact::PathSegment::Text("7".to_owned())],
        0,
    )
    .expect("a fixture node");
    let settle = |verdicts: Vec<StepRecordVerdict>, rejected: bool, item: TerminalValue| {
        let check = if rejected {
            Err(CertificateRejection {
                rule: CertificateRule::QueryMismatch,
                at: CertificateLocus::Query { part: step_part(4) },
            })
        } else {
            Ok(SmtProofCheck::Verified)
        };
        let certification = StepCertification::of_check(Some(check), 7, output_owner())
            .expect("the fixture native construction succeeds");
        let hypotheses = [(hypothesis.clone(), item)];
        settle_step_records(verdicts, certification, &hypotheses, no_replay)
            .expect("the fixture native construction succeeds")
    };
    let certified = settle(holding_verdicts(8), false, proved(Certification::Certified));
    assert_inductive_proof(&certified.safety().value, Certification::Certified);
    let uncertified = settle(
        holding_verdicts(8),
        false,
        proved(Certification::Uncertified),
    );
    assert_inductive_proof(&uncertified.safety().value, Certification::Uncertified);
    let unproved = TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 });
    let not_established = settle(holding_verdicts(8), false, unproved);
    let TerminalValue::Inconclusive(InconclusiveCause::HypothesesNotEstablished {
        hypothesis: actual,
        result: ItemLabel::Inconclusive,
    }) = not_established.safety().value.native_value()
    else {
        panic!("an unproved hypothesis must block the safety proof");
    };
    assert_eq!(actual, &hypothesis);

    let mut step_failed = holding_verdicts(8);
    step_failed[5] = StepRecordVerdict::Counterexample;
    let induction = settle(step_failed, false, proved(Certification::Certified));
    assert!(matches!(
        induction.safety().value.native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 })
    ));
    let mut rejected_step = holding_verdicts(8);
    rejected_step[5] = StepRecordVerdict::Counterexample;
    let rejected_induction = settle(rejected_step, true, proved(Certification::Certified));
    assert!(matches!(
        rejected_induction.safety().value.native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 })
    ));
    let mut absent = holding_verdicts(8);
    absent[2] = StepRecordVerdict::NoCandidate;
    let unsupported = settle(absent, false, proved(Certification::Certified));
    assert!(matches!(
        unsupported.safety().value.native_value(),
        TerminalValue::Unsupported(UnavailabilityCause::BackendAbsent)
    ));
    let rejected = settle(holding_verdicts(8), true, proved(Certification::Certified));
    assert_certificate_rejection(
        &rejected.safety().value,
        CertificateRule::QueryMismatch,
        CertificateLocus::Query { part: step_part(4) },
    );

    // An initial counterexample settles the safety half as refuted only when its replay reproduces it.
    let mut initial_failed = holding_verdicts(8);
    initial_failed[0] = StepRecordVerdict::Counterexample;
    let certification =
        StepCertification::of_check(Some(Ok(SmtProofCheck::Verified)), 7, output_owner())
            .expect("the fixture native construction succeeds");
    let reproduced = settle_step_records(initial_failed, certification, &[], || {
        Ok(RefinementTraceSettlement::Reproduced {
            failure: RefinementFailure::InitialNotAbstract { initial: 0 },
            mapped: Vec::new(),
        })
    })
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        reproduced.safety().value.native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(
        reproduced.safety().basis,
        SettlementBasis::DecisiveCounterexample
    );
}

/// TC-551, FSpec FR-468 "Other backend results": a backend result that
/// neither holds nor fails settles its record as FR-331 records it, and the
/// safety half takes the first such record's result in record order, after
/// every rule before it.
#[trace("TC-551", "FR-146-AC-8")]
#[test]
fn other_backend_results_settle_the_record_and_the_half() {
    let verdicts = || {
        let mut verdicts = holding_verdicts(8);
        verdicts[2] =
            StepRecordVerdict::of_backend(TerminalValue::Incomplete(IncompleteCause::TimedOut))
                .expect("an other result");
        verdicts[5] = StepRecordVerdict::of_backend(TerminalValue::Inconclusive(
            InconclusiveCause::SolverInconclusive {
                trace: None,
                replay: None,
            },
        ))
        .expect("an other result");
        verdicts[6] = StepRecordVerdict::NoCandidate;
        verdicts
    };
    let settled = settle_step_records(
        verdicts(),
        StepCertification::of_check(Some(Ok(SmtProofCheck::Verified)), 7, output_owner())
            .expect("the fixture native construction succeeds"),
        &[],
        no_replay,
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        settled.records[2].value.native_value(),
        TerminalValue::Incomplete(IncompleteCause::TimedOut)
    ));
    assert_eq!(settled.records[2].basis, SettlementBasis::Unavailable);
    assert!(matches!(
        settled.records[5].value.native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive {
            trace: None,
            replay: None
        })
    ));
    assert_eq!(settled.records[5].basis, SettlementBasis::Unsettled);
    assert!(matches!(
        settled.records[6].value.native_value(),
        TerminalValue::Unsupported(UnavailabilityCause::BackendAbsent)
    ));
    assert!(matches!(
        settled.safety().value.native_value(),
        TerminalValue::Incomplete(IncompleteCause::TimedOut)
    ));

    // A step counterexample comes before any other result.
    let mut with_counterexample = verdicts();
    with_counterexample[7] = StepRecordVerdict::Counterexample;
    let counterexample = settle_step_records(
        with_counterexample,
        StepCertification::of_check(Some(Ok(SmtProofCheck::Verified)), 7, output_owner())
            .expect("the fixture native construction succeeds"),
        &[],
        no_replay,
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        counterexample.safety().value.native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 })
    ));

    assert!(matches!(
        StepRecordVerdict::of_backend(proved(Certification::Uncertified)),
        Some(StepRecordVerdict::Holds)
    ));
    assert!(matches!(
        StepRecordVerdict::of_backend(TerminalValue::Refuted),
        Some(StepRecordVerdict::Counterexample)
    ));
    assert!(matches!(
        StepRecordVerdict::of_backend(TerminalValue::Failed),
        Some(StepRecordVerdict::Other(OtherBackendResult::Failed))
    ));
    assert!(matches!(
        StepRecordVerdict::of_backend(TerminalValue::Tested),
        None
    ));
}

/// SR-1788001 FND-001 (TC-893): a certificate whose every proof is the
/// numerals' forgery (`0`, `1` and `2` read as Booleans through
/// `equiv_neg1` and `equiv_neg2`), which assumes nothing, is rejected
/// `ProofStepInvalid` at the base part's first `equiv_neg1`, never
/// `Verified`.
#[trace("TC-893")]
#[test]
fn a_proof_over_ill_sorted_literals_is_rejected() {
    let mut forged = String::new();
    for (a, b, id) in [("0", "1", "p"), ("0", "2", "q"), ("1", "2", "r")] {
        forged.push_str(&format!(
            "(step {id}d (cl (not (= {a} {b}))) :rule la_tautology)\n\
             (step {id}n (cl (= {a} {b}) (not {a}) (not {b})) :rule equiv_neg1)\n\
             (step {id}p (cl (= {a} {b}) {a} {b}) :rule equiv_neg2)\n\
             (step {id}1 (cl (not {a}) (not {b})) :rule resolution :premises ({id}n {id}d))\n\
             (step {id}2 (cl {a} {b}) :rule resolution :premises ({id}p {id}d))\n"
        ));
    }
    forged.push_str(
        "(step s1 (cl 0 (not 2)) :rule resolution :premises (p2 r1))\n\
         (step s2 (cl 0) :rule resolution :premises (q2 s1))\n\
         (step s3 (cl 2 (not 0)) :rule resolution :premises (r2 p1))\n\
         (step s4 (cl (not 0)) :rule resolution :premises (q1 s3))\n\
         (step s5 (cl) :rule resolution :premises (s2 s4))\n",
    );
    let world = World::new(&cas_refines_counter());
    with_request(&world, |request| {
        let mut forgery = certificate(request, 7);
        forgery.base.proof = forged.clone().into_bytes();
        for step in &mut forgery.steps {
            step.proof = forged.clone().into_bytes();
        }
        assert_rejected(
            check(request, &forgery),
            CertificateRule::ProofStepInvalid,
            CertificateLocus::ProofStep {
                part: QueryPart::Base,
                index: 1,
            },
        );
    });
}

/// TC-551, FR-314 "Outputs" settlement rule: a certificate check that a
/// limit or a cancellation stops settles every holding record V-7 with its
/// cause, and one that faults settles them `failed`, never `Uncertified`;
/// the safety half takes the first record's result.
#[trace("TC-551", "FR-146-AC-8")]
#[test]
fn a_stopped_or_faulted_check_settles_incomplete_or_failed() {
    let limit = IncompleteCause::LimitReached {
        limit: ModelCheckLimit::CertificateMaxBytes,
        value: 1,
        required: None,
    };
    let fault = filament_semantic_value::catalog::InternalFault::new("smt", "broken");
    for (check, stopped) in [
        (SmtProofCheck::Stopped(limit), true),
        (SmtProofCheck::Fault(fault), false),
    ] {
        let checked = StepCertification::of_check(Some(Ok(check)), 7, output_owner())
            .expect("the fixture native construction succeeds");
        let settled = settle_step_records(holding_verdicts(8), checked, &[], no_replay)
            .expect("the fixture native construction succeeds");
        assert!(settled
            .records
            .iter()
            .all(|record| record.basis == SettlementBasis::Unavailable));
        for record in &settled.records {
            if stopped {
                assert!(matches!(
                    record.value.incomplete_cause(),
                    Some(IncompleteCause::LimitReached {
                        limit: ModelCheckLimit::CertificateMaxBytes,
                        value: 1,
                        required: None
                    })
                ));
            } else {
                assert!(matches!(record.value.native_value(), TerminalValue::Failed));
            }
        }
        if stopped {
            assert!(matches!(
                settled.safety().value.incomplete_cause(),
                Some(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::CertificateMaxBytes,
                    value: 1,
                    required: None
                })
            ));
        } else {
            assert!(matches!(
                settled.safety().value.native_value(),
                TerminalValue::Failed
            ));
        }
    }
}

/// FR-146-AC-4's refused-`Initial` part and FR-314-AC-9 (TC-551): over
/// `CasRefinesCounter` with a mapping row outside `QF_LIA`, the checker
/// rejects the base part `QueryMismatch` at `Base`, so the `Initial` record
/// is `CertificateRejected{QueryMismatch, Base}`, every other record
/// `Uncertified`, and the safety half `CertificateRejected`.
#[trace("TC-551", "FR-146-AC-4", "FR-314-AC-9")]
#[test]
fn a_refused_initial_query_rejects_the_initial_record() {
    let world = World::new(&mutated(
        &cas_refines_counter(),
        "value = self.value;",
        "value = if self.value * self.tmpA = 0 then self.value else self.tmpA;",
    ));
    with_request(&world, |request| {
        let certificate = RefinementSmtCertificate {
            format: ProofFormat::Alethe,
            base: part(String::new(), String::new()),
            steps: (0..7)
                .map(|row| {
                    part(
                        format!("ignored step query {row}"),
                        "(not a proof)".to_owned(),
                    )
                })
                .collect(),
        };
        let checked = certify_step_records(
            &smt_request(request),
            Some(&certificate),
            7,
            &CertificateCheckLimits::default(),
            &Cancel::new(),
            output_owner(),
        )
        .expect("the fixture native construction succeeds");
        let settled = settle_step_records(holding_verdicts(8), checked, &[], no_replay)
            .expect("the fixture native construction succeeds");
        for (index, record) in settled.records.iter().enumerate() {
            if index == 0 {
                assert_certificate_rejection(
                    &record.value,
                    CertificateRule::QueryMismatch,
                    CertificateLocus::Query {
                        part: QueryPart::Base,
                    },
                );
            } else {
                assert_inductive_proof(&record.value, Certification::Uncertified);
            }
        }
        assert_certificate_rejection(
            &settled.safety().value,
            CertificateRule::QueryMismatch,
            CertificateLocus::Query {
                part: QueryPart::Base,
            },
        );
    });
}

/// TC-551 and FR-146-AC-8, by FSpec FR-468 "Settlement" as STD-570 fixes it
/// (FSpec FR-468-AC-11 to AC-18): the half takes the first rule in rule
/// order whatever the position of the queries that trigger it, and within
/// a rule the first query (initial, then step rows in `steps` order).
#[trace("TC-551", "FR-146-AC-8")]
#[test]
fn the_rule_order_outranks_the_query_order() {
    let hypothesis = filament_exact::NodeKey::new(
        "fixture",
        vec![filament_exact::PathSegment::Text("7".to_owned())],
        0,
    )
    .expect("a fixture node");
    let settle =
        |changes: &[(usize, u8)], check_kind: u8, hypothesis_result: Option<TerminalValue>| {
            let mut verdicts = holding_verdicts(8);
            for (index, kind) in changes {
                verdicts[*index] = match kind {
                    0 => StepRecordVerdict::Other(OtherBackendResult::Inconclusive(
                        InconclusiveCause::SolverInconclusive {
                            trace: None,
                            replay: None,
                        },
                    )),
                    1 => StepRecordVerdict::Other(OtherBackendResult::Incomplete(
                        IncompleteCause::TimedOut,
                    )),
                    2 => StepRecordVerdict::Counterexample,
                    _ => unreachable!("known fixture verdict"),
                };
            }
            let check = match check_kind {
                0 => Ok(SmtProofCheck::Verified),
                1 => Err(CertificateRejection {
                    rule: CertificateRule::QueryMismatch,
                    at: CertificateLocus::Query { part: step_part(4) },
                }),
                2 => Ok(SmtProofCheck::Stopped(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::CertificateMaxBytes,
                    value: 1,
                    required: None,
                })),
                _ => unreachable!("known fixture check"),
            };
            let certification = StepCertification::of_check(Some(check), 7, output_owner())
                .expect("the fixture native construction succeeds");
            let hypotheses = hypothesis_result
                .map(|value| vec![(hypothesis.clone(), value)])
                .unwrap_or_default();
            settle_step_records(verdicts, certification, &hypotheses, no_replay)
                .expect("the fixture native construction succeeds")
        };
    let assert_induction = |settled: &StepRecordsSettlement| {
        assert!(matches!(
            settled.safety().value.native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 })
        ));
    };

    // AC-11 and AC-12: a counterexample outranks earlier unknown results and later timeouts.
    assert_induction(&settle(&[(2, 0), (4, 2)], 0, None));
    assert_induction(&settle(&[(0, 0), (4, 2)], 0, None));
    assert_induction(&settle(&[(2, 2), (4, 1)], 0, None));
    // AC-13: the first other result in query order wins.
    let two_others = settle(&[(2, 0), (4, 1)], 0, None);
    assert!(matches!(
        two_others.safety().value.native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive {
            trace: None,
            replay: None
        })
    ));
    // AC-14: an unproved hypothesis outranks an unknown initial query.
    let not_established = settle(
        &[(0, 0)],
        0,
        Some(TerminalValue::Inconclusive(
            InconclusiveCause::InductionNotClosed { depth: 1 },
        )),
    );
    let TerminalValue::Inconclusive(InconclusiveCause::HypothesesNotEstablished {
        hypothesis: actual,
        result: ItemLabel::Inconclusive,
    }) = not_established.safety().value.native_value()
    else {
        panic!(
            "the unproved hypothesis must determine safety: {:?}",
            not_established.safety().value
        );
    };
    assert_eq!(actual, &hypothesis);
    // AC-15: a rejected certificate outranks other backend results.
    for changes in [&[(2, 0), (4, 1)][..], &[(0, 1)][..]] {
        let rejected = settle(changes, 1, None);
        assert_certificate_rejection(
            &rejected.safety().value,
            CertificateRule::QueryMismatch,
            CertificateLocus::Query { part: step_part(4) },
        );
    }
    // AC-16: a counterexample outranks a rejected certificate.
    assert_induction(&settle(&[(7, 2)], 1, None));
    // AC-17: a stopped check follows the first other result, but a counterexample wins.
    let stopped = settle(&[], 2, None);
    assert!(matches!(
        stopped.safety().value.incomplete_cause(),
        Some(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::CertificateMaxBytes,
            value: 1,
            required: None
        })
    ));
    assert_induction(&settle(&[(3, 2)], 2, None));
    let stopped_unknown = settle(&[(0, 0)], 2, None);
    assert!(matches!(
        stopped_unknown.safety().value.native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive {
            trace: None,
            replay: None
        })
    ));
    // AC-18: declaration order picks the first counterexample.
    assert_induction(&settle(&[(2, 2), (4, 2)], 0, None));
}

/// Every subterm of `term` that FR-315's refinement-query normal form
/// rewrites, as `(rule, subterm)`.
fn unnormal(term: &str) -> Vec<(&'static str, String)> {
    let mut found = Vec::new();
    if !term.starts_with('(') {
        return found;
    }
    let parts = operands(term);
    let (head, args) = (parts[0], &parts[1..]);
    let constant = |t: &str| t == "true" || t == "false";
    let literal = |t: &str| {
        t.parse::<i64>().is_ok()
            || t.strip_prefix("(- ")
                .is_some_and(|n| n.trim_end_matches(')').parse::<u64>().is_ok())
    };
    let mut flag = |rule| found.push((rule, term.to_owned()));
    match head {
        "not" if args[0].starts_with("(not ") => flag("double negation"),
        "not" | "and" | "or" if args.iter().any(|a| constant(a)) => flag("Boolean constant"),
        "and" if args.iter().any(|a| a.starts_with("(and ")) => flag("nested and"),
        "or" if args.iter().any(|a| a.starts_with("(or ")) => flag("nested or"),
        "and" | "or" if (1..args.len()).any(|i| args[..i].contains(&args[i])) => {
            flag("repeated operand")
        }
        "and" | "or" if args.len() < 2 => flag("unary junction"),
        "=>" => flag("implication"),
        "=" if args.iter().any(|a| constant(a)) => flag("Boolean constant equality"),
        "=" | "<" | "<=" | ">" | ">=" if args.iter().all(|a| literal(a)) || args[0] == args[1] => {
            flag("foldable relation")
        }
        "+" if args.iter().filter(|a| literal(a)).count() > 1
            || args.iter().any(|a| a.starts_with("(+ ")) =>
        {
            flag("foldable sum")
        }
        "ite"
            if constant(args[0])
                || args[1] == args[2]
                || constant(args[1])
                || constant(args[2]) =>
        {
            flag("foldable ite")
        }
        "-" if args.iter().all(|a| literal(a)) && args.len() == 2 => flag("foldable difference"),
        "mod" if args.iter().all(|a| literal(a)) => flag("foldable remainder"),
        _ => {}
    }
    let summed_literal =
        |t: &str| t.starts_with("(+ ") && operands(t).last().is_some_and(|last| literal(last));
    match head {
        "=" | "<" | "<=" | ">" | ">="
            if (literal(args[0]) && summed_literal(args[1]))
                || (summed_literal(args[0]) && literal(args[1])) =>
        {
            flag("unshifted relation")
        }
        _ => {}
    }
    if head != "-" || args.len() != 1 || !literal(term) {
        for arg in args {
            found.extend(unnormal(arg));
        }
    }
    found
}

/// FR-315-AC-56 (TC-900): every assertion of every `CasRefinesCounter` and
/// `CasRefinesCounter2` refinement query, the `commitB` row (row 1)
/// included, is in normal form: no double negation, Boolean constant
/// operand, nested or repeated junction operand, implication, Boolean
/// constant equality or foldable arithmetic.
#[trace("TC-900", "FR-315-AC-56")]
#[test]
fn refinement_queries_are_in_normal_form() {
    for world in [
        World::new(&cas_refines_counter()),
        counter2(&format!("{AA_INV}{CAS_INV}{ABS_INV}")),
    ] {
        let rows = u64::try_from(world.refinement().steps().len()).expect("small");
        assert_eq!(row_of(&world, "commitB"), 1);
        with_request(&world, |request| {
            let kinds = std::iter::once(RefinementQueryKind::Initial)
                .chain((0..rows).map(|row| RefinementQueryKind::Step { row }));
            for kind in kinds {
                let query = encode(request, kind).expect("encodes");
                for assertion in assertions(&query) {
                    assert_eq!(unnormal(assertion), [], "{kind:?}: {assertion}");
                }
            }
        });
    }
    let world = World::new(&cas_refines_counter());
    let commit = row_of(&world, "commitA");
    with_request(&world, |request| {
        let initial = encode(request, RefinementQueryKind::Initial).expect("encodes");
        let [.., predicate, negation] = assertions(&initial)[..] else {
            panic!("an initial query asserts its predicate and its negation");
        };
        assert_eq!(
            predicate,
            "(and (not s0.c.busyA) (not s0.c.busyB) (= s0.c.tmpA 0) (= s0.c.tmpB 0) (= s0.c.value 0))"
        );
        assert_eq!(negation, "(not (= s0.c.value 0))");
        let step = encode(request, RefinementQueryKind::Step { row: commit }).expect("encodes");
        assert_eq!(
            assertions(&step).last().copied(),
            Some(
                "(and s0.c.busyA (= s0.c.tmpA s0.c.value) (< s0.c.value 2) \
                 (or (not (< s0.c.tmpA 2)) (and (<= (- 1) s0.c.tmpA) (<= s0.c.tmpA 1))) \
                 (< s0.c.tmpA 2) (= s1.c.value (+ s0.c.tmpA 1)) (not s1.c.busyA) \
                 (= s1.c.busyB s0.c.busyB) (= s1.c.tmpA s0.c.tmpA) (= s1.c.tmpB s0.c.tmpB) \
                 (not (and (< s0.c.value 2) \
                 (or (not (< s0.c.value 2)) (and (<= (- 1) s0.c.value) (<= s0.c.value 1))) \
                 (= s1.c.value (+ s0.c.value 1)))))"
            )
        );
    });
    let probe = "(and (not (not a)) (or b true) (and c d) (=> e f) (= g false) (<= 1 2) \
                 (+ x 1 2) (ite h i i) (- 3 1) (<= 0 (+ x 1)) (= (+ y 2) 3) (mod 7 3))";
    let rules: Vec<&str> = unnormal(probe).into_iter().map(|(rule, _)| rule).collect();
    assert_eq!(
        rules,
        [
            "nested and",
            "double negation",
            "Boolean constant",
            "implication",
            "Boolean constant equality",
            "foldable relation",
            "foldable sum",
            "foldable ite",
            "foldable difference",
            "unshifted relation",
            "unshifted relation",
            "foldable remainder"
        ]
    );
}

/// FR-315-AC-63 (TC-900): `widen(n)` ranges over 70,001 values, more than
/// FR-120 enumerates, and maps to the abstract `inc` although it changes
/// nothing. Neither encoder drops the operation to an unsatisfiable step
/// query: the producer refuses `parameter-domain`, and the checker's
/// independent encoder does not accept any certificate for the step.
#[trace("TC-900", "FR-315-AC-63")]
#[test]
fn an_operation_over_a_too_large_domain_is_refused_not_dropped() {
    let world = World::with(
        Variant {
            wide: true,
            ..Variant::CAS
        },
        &mutated(
            &cas_refines_counter(),
            "step Impl::Counter::peek -> stutter;\n",
            "step Impl::Counter::peek -> stutter;\n\
             step Impl::Counter::widen -> Spec::Counter::inc(self);\n",
        ),
    );
    let widen = row_of(&world, "widen");
    with_request(&world, |request| {
        assert_eq!(
            encode(request, RefinementQueryKind::Step { row: widen }),
            Err(Refusal::ParameterDomain {
                operation: "widen".to_owned(),
                parameter: "n".to_owned(),
            }
            .into())
        );
        let certificate = RefinementSmtCertificate {
            format: ProofFormat::Alethe,
            base: part(String::new(), String::new()),
            steps: (0..8)
                .map(|_| {
                    part(
                        "(assert false)\n(check-sat)\n".to_owned(),
                        "unsat".to_owned(),
                    )
                })
                .collect(),
        };
        let checked = check(request, &certificate);
        assert!(
            matches!(checked, Err(_)),
            "a false step must not verify: {checked:?}"
        );
    });
}
