// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-43 (refinement SMT proof): the refutation of a
//! true refinement's step query, carried under the query of a false
//! refinement, is rejected at its proof step.

use fsl_eval::smt::RefinementQueryKind;
use fsl_replay::{
    CertificateLocus, CertificateRule, ProofFormat, RefinementSmtCertificate, SmtProofCheck,
};
use ix_trace_rs::trace;

use super::{check, step_part};
use crate::refinement_fixture::{cas_refines_counter, mutated, World};
use crate::refinement_proofs::{
    certificate, encode, initial_proof, part, row_of, step_proof, with_request,
};

/// R-43: `CasRefinesCounter` maps `commitA` to `inc`, which is true
/// (`commitA` writes `value = tmpA + 1` with `tmpA = value`). The same
/// refinement with `commitA` mapped to `stutter` is false: `commitA` changes
/// the value, so no abstract stutter matches it.
///
/// Hand derivation: for the false refinement the step query of the `commitA`
/// row asks for a `commitA` step with `s1.c.value = s0.c.tmpA + 1`,
/// `tmpA = value < 2`, that is not an abstract stutter. It is satisfiable
/// (value 0, tmpA 0, then value 1), so it has no refutation. The certificate
/// built here has, for that row, the query the checker rebuilds for the
/// false refinement (so the query identity holds) under the refutation of
/// the true refinement's `commitA` query; every other row and the base are
/// the refutations of the unchanged queries. The true refutation assumes the
/// true row's last assertion as its first assumption, and the false query's
/// last assertion is another term, so the proof's first command is not an
/// assertion of the query: the check rejects it `ProofStepInvalid` at that
/// command of the `commitA` row. The true refinement's own certificate is
/// verified.
#[trace("FR-1051-AC-16")]
#[test]
fn r43_a_commit_refutation_carried_under_the_query_of_a_false_refinement_is_rejected() {
    let truth = World::new(&cas_refines_counter());
    let commit = row_of(&truth, "commitA");
    let true_commit_proof = with_request(&truth, |request| {
        assert_eq!(
            check(request, &certificate(request, 7)),
            Ok(SmtProofCheck::Verified)
        );
        let query = encode(request, RefinementQueryKind::Step { row: commit }).expect("encodes");
        step_proof(&query)
    });
    let false_refinement = mutated(
        &cas_refines_counter(),
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitA -> stutter;",
    );
    let world = World::new(&false_refinement);
    assert_eq!(row_of(&world, "commitA"), commit);
    with_request(&world, |request| {
        let base = encode(request, RefinementQueryKind::Initial).expect("encodes");
        let steps = (0..7)
            .map(|row| {
                let query = encode(request, RefinementQueryKind::Step { row }).expect("encodes");
                let proof = if row == commit {
                    true_commit_proof.clone()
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
        let checked = check(request, &forged);
        let rejection = checked.expect_err("the forged proof is rejected");
        assert_eq!(
            rejection.rule,
            CertificateRule::ProofStepInvalid,
            "{rejection:?}"
        );
        assert!(
            matches!(&rejection.at, CertificateLocus::ProofStep { part, .. }
                if *part == step_part(commit)),
            "{rejection:?}"
        );
    });
}
