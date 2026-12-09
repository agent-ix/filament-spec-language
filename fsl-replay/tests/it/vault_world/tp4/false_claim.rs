// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-42 (SMT proof): a refutation template built onto
//! the query of a false bounded claim is rejected at its proof step.

use ix_trace_rs::trace;

use super::*;

/// FR-1051-AC-16, route R-42 (SMT proof): the bounded claim
/// `always[0,3] holds(v.l = v.l)` is true (every position equals
/// itself), and `always[0,3] holds(v.l = 0)` is false over the secure
/// vault, whose `step(i)` sets `l` to `i`.
///
/// Hand derivation: from `l = 0`, `step(1)` makes `l = 1` at position 1
/// and `l = 0` is false there, so the unrolling query of the false claim
/// is satisfiable and has no refutation. The certificate built here
/// carries the query the checker rebuilds for the false claim (so the
/// query identity holds) and the true claim's refutation template, whose
/// steps are the reflexive equalities `s{p}.v.l = s{p}.v.l` for p = 0 to
/// 3. Those equalities are true, so each reflexivity step is valid, but
/// the false query's disjuncts are `not (s{p}.v.l = 0)`, which they do
/// not resolve, so the closing resolution step does not derive the empty
/// clause: the check rejects it `ProofStepInvalid` at that step, command 19
/// of the unrolling proof. The settlement of that certificate is
/// `Inconclusive(CertificateRejected)`, never proved.
#[trace("FR-1051-AC-16")]
#[test]
fn r42_a_refutation_template_built_onto_a_false_bounded_query_is_rejected() {
    let temporal = "temporal Bounded using ep over (v: V::Vault) clock \"model-steps\" on origin { always[0,3] holds(v.l = 0) }";
    let world = World::new(&["v"], false, &format!("{FORALL_EXISTS}\n{temporal}"));
    let request = tp2_request(&world);
    let clause = world.temporal_clause.as_ref().expect("fixture is a clause");
    let query = encode_smt_query(
        &world.subject(),
        SmtItem::Clause(clause),
        SmtQueryKind::Unrolling { depth: 3 },
        &request.smt_encoding,
    )
    .expect("depth 3 reaches the TP-2 horizon");
    let certificate = SmtProofCertificate::BoundedComplete {
        format: ProofFormat::Alethe,
        unrolling: RefutedQuery {
            proof: bounded_always_refutation_of(&query, &[0, 1, 2, 3], false),
            query,
        },
    };
    let checked = check_smt_proof(
        &request,
        &SmtProofBasis::BoundedComplete { depth: 3 },
        &certificate,
        &CertificateCheckLimits::default(),
        &Cancel::new(),
    );
    let rejection = checked.expect_err("the forged refutation is rejected");
    assert_eq!(
        rejection.rule,
        fsl_qualification::conformance_support::fsl_replay::CertificateRule::ProofStepInvalid,
        "{rejection:?}"
    );
    // Commands 0 to 17 are the initial flag, three history transitions of four
    // commands, four reflexivity steps and the final assumption; 18 splits it
    // and 19 is the closing resolution.
    let at = fsl_qualification::conformance_support::fsl_replay::CertificateLocus::ProofStep {
        part: fsl_qualification::conformance_support::fsl_replay::QueryPart::Unrolling,
        index: 19,
    };
    assert!(
        matches!(
            rejection.at,
            fsl_qualification::conformance_support::fsl_replay::CertificateLocus::ProofStep {
                part: fsl_qualification::conformance_support::fsl_replay::QueryPart::Unrolling,
                index: 19,
            }
        ),
        "{rejection:?}"
    );
    let mut output_owner = super::super::settlement_output_owner();
    let settled = settle_smt_proof(
        &request,
        &SmtProofOutcome {
            basis: SmtProofBasis::BoundedComplete { depth: 3 },
            certificate: Some(certificate),
        },
        &CertificateCheckLimits::default(),
        &mut output_owner,
        &Cancel::new(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        settled,
        TerminalValue::Inconclusive(fsl_qualification::conformance_support::fsl_replay::InconclusiveCause::CertificateRejected { rule, at: settled_at })
            if rule == fsl_qualification::conformance_support::fsl_replay::CertificateRule::ProofStepInvalid
                && matches!(settled_at.as_locus(), fsl_qualification::conformance_support::fsl_replay::CertificateLocus::ProofStep { part: fsl_qualification::conformance_support::fsl_replay::QueryPart::Unrolling, index: 19 })
    ));
}
