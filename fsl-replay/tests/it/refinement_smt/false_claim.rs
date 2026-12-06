// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-43 (refinement SMT proof): a proof written for the
//! query of a false refinement, using the inference the true mapping would
//! allow, is rejected at that inference.

use filament_exact::Cancel;
use fsl_eval::smt::RefinementQueryKind;
use fsl_replay::{
    certify_step_records, settle_step_records, CertificateCheckLimits, CertificateLocus,
    CertificateRule, InconclusiveCause, ProofFormat, RefinementSmtCertificate, SmtProofCheck,
    StepRecordVerdict, TerminalValue,
};
use ix_trace_rs::trace;

use super::{check, no_replay, step_part};
use crate::refinement_fixture::{cas_refines_counter, mutated, World};
use crate::refinement_proofs::{
    and_step, assertions, certificate, encode, initial_proof, operands, part, row_of, smt_request,
    step_proof, with_request,
};

/// R-43: `CasRefinesCounter` maps `commitA` to `inc`, which is true
/// (`commitA` writes `value = tmpA + 1` with `tmpA = value`). The same
/// refinement with `commitA` mapped to `stutter` is false: `commitA` changes
/// the value, so no abstract stutter matches it.
///
/// Hand derivation: for the false refinement the step query of the `commitA`
/// row asks for a `commitA` step with `s1.c.value = s0.c.tmpA + 1`,
/// `tmpA = value < 2`, that is not an abstract stutter: its last assertion is
/// `(and ... (= s1.c.value (+ s0.c.tmpA 1)) ... (not (= s1.c.value
/// s0.c.value)))`. It is satisfiable (value 0, tmpA 0, then value 1), so it
/// has no refutation. A stutter refutation of that row would need the frame
/// equality `(= s1.c.value s0.c.value)` as a conjunct to contradict the
/// conjunct `(not (= s1.c.value s0.c.value))`; it is not a conjunct. The
/// forger's proof assumes the query's own last assertion (command 0, a
/// genuine assertion), extracts the frame equality by `and` at the position
/// of the conjunct `(= s1.c.value (+ s0.c.tmpA 1))` (command 1, written by
/// hand because the proof builder refuses it), extracts the negated frame
/// equality (command 2) and resolves them (command 3). Command 1 is the
/// inference the true mapping allows and the false one does not: the check
/// rejects it `ProofStepInvalid` at index 1 of the `commitA` row. The query
/// carried is the one the checker rebuilds, so the query identity holds. The
/// true refinement's own certificate is verified, and the false one never
/// settles proved: its settlement is `CertificateRejected` at that command,
/// and without a certificate the honest `Counterexample` verdict refutes.
#[trace("FR-1051-AC-16")]
#[test]
fn r43_a_stutter_refutation_written_for_a_false_refinement_is_rejected_at_its_extraction() {
    let truth = World::new(&cas_refines_counter());
    with_request(&truth, |request| {
        assert!(matches!(
            check(request, &certificate(request, 7)),
            Ok(SmtProofCheck::Verified)
        ));
    });
    let false_refinement = mutated(
        &cas_refines_counter(),
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitA -> stutter;",
    );
    let world = World::new(&false_refinement);
    let commit = row_of(&world, "commitA");
    with_request(&world, |request| {
        let base = encode(request, RefinementQueryKind::Initial).expect("encodes");
        let steps = (0..7)
            .map(|row| {
                let query = encode(request, RefinementQueryKind::Step { row }).expect("encodes");
                let proof = if row == commit {
                    let whole = *assertions(&query).last().expect("a step query asserts");
                    let at = operands(whole)[1..]
                        .iter()
                        .position(|operand| *operand == "(= s1.c.value (+ s0.c.tmpA 1))")
                        .expect("the commit effect is a conjunct");
                    format!(
                        "(assume a0 {whole})\n\
                         (step t0 (cl (= s1.c.value s0.c.value)) :rule and :premises (a0) :args ({at}))\n\
                         {}\n\
                         (step t2 (cl) :rule resolution :premises (t1 t0))\n",
                        and_step(
                            "t1",
                            "(not (= s1.c.value s0.c.value))",
                            "a0",
                            whole
                        )
                    )
                } else {
                    step_proof(&query)
                };
                part(query, proof)
            })
            .collect();
        let forged = RefinementSmtCertificate {
            format: ProofFormat::Alethe,
            base: part(base.clone(), initial_proof(&base)),
            steps,
        };
        let at = CertificateLocus::ProofStep {
            part: step_part(commit),
            index: 1,
        };
        let rejection = check(request, &forged).expect_err("the forged proof is rejected");
        assert_eq!(
            rejection.rule,
            CertificateRule::ProofStepInvalid,
            "{rejection:?}"
        );
        assert!(
            matches!(rejection.at, CertificateLocus::ProofStep { part, index: 1 } if part == step_part(commit)),
            "{rejection:?}"
        );

        let limits = CertificateCheckLimits::default();
        let output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 1_000_000,
                output_bytes: 1_048_576,
            },
        );
        let checked = certify_step_records(
            &smt_request(request),
            Some(&forged),
            7,
            &limits,
            &Cancel::new(),
            output_owner,
        )
        .expect("the fixture native construction succeeds");
        let settled = settle_step_records(
            (0..8).map(|_| StepRecordVerdict::Holds).collect(),
            checked,
            &[],
            no_replay,
        )
        .expect("the fixture native construction succeeds");
        let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule,
            at: retained,
        }) = settled.safety().value.native_value()
        else {
            panic!("the forged certificate cannot certify the safety settlement");
        };
        assert_eq!(*rule, CertificateRule::ProofStepInvalid);
        assert!(
            matches!(retained.as_locus(), CertificateLocus::ProofStep { part, index: 1 } if *part == step_part(commit))
        );
        let CertificateLocus::ProofStep { part, index } = at else {
            unreachable!()
        };
        assert_eq!((part, index), (step_part(commit), 1));
        let mut honest: Vec<_> = (0..8).map(|_| StepRecordVerdict::Holds).collect();
        honest[usize::try_from(commit).expect("small") + 1] = StepRecordVerdict::Counterexample;
        let uncertified = certify_step_records(
            &smt_request(request),
            None,
            7,
            &limits,
            &Cancel::new(),
            settled.output_owner,
        )
        .expect("the fixture native construction succeeds");
        let refuted = settle_step_records(honest, uncertified, &[], no_replay)
            .expect("the fixture native construction succeeds");
        assert!(
            !matches!(
                refuted.safety().value.native_value(),
                TerminalValue::Proved { .. }
            ),
            "{:?}",
            refuted.safety().value.native_value()
        );
    });
}
