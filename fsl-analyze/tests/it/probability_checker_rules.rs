// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent document rules at reward and temporal boundaries.

use crate::long_run_certificate::produce;
use crate::long_run_support::limits;
use crate::prob_world::{Model, Operation, World};
use filament_exact::Cancel;
use fsl_analyze::analyze::claim_identity;
use fsl_replay::{
    assemble_probability_proof_document, read_probability_proof_document,
    write_value_bounds_proof_document, CertificateRole, ExactProbabilityCertificateCheck,
    ProbabilityCertificateLocus, ProbabilityCertificateRejection, ProbabilityCertificateRule,
    ProofProfile, SubsystemBoundKind,
};
use ix_trace_rs::trace;

#[trace("FR-201-AC-44")]
#[test]
fn qsl4565_reward_upper_rejects_a_non_target_dead_end_before_properness() {
    let package = "test/reward-upper-dead-end";
    let world = World::new(&Model {
        package,
        object: "Job",
        population: "jobs",
        key: "j",
        integers: vec![("Phase", 0, 2)],
        fields: vec![("phase", format!("ix://{package}/Phase"))],
        operations: ["left", "right"].into_iter().map(|name| Operation {
            name, parameters: vec![], modifies: vec!["phase"], deletes: false,
        }).collect(),
        body: "pre L using v on M::Job::left { self.phase = 0 }\n\
            post LD using v on M::Job::left { self.phase = 1 }\n\
            pre R using v on M::Job::right { self.phase = 0 }\n\
            post RD using v on M::Job::right { self.phase = 1 }\n\
            reward cost on Job::left = 1;\n\
            reward cost on Job::right = 1;\n\
            probabilistic Control using inf on M over (j: M::Job) under every scheduler on origin { expected accumulate cost until holds(j.phase = 1) <= 1 }\n\
            probabilistic False using inf on M over (j: M::Job) under every scheduler on origin { expected accumulate cost until holds(j.phase = 2) <= 1 }\n".to_owned(),
        initial: serde_json::json!({"phase":{"integer":"0"}}),
    });
    let limits = limits();
    let honest = read_probability_proof_document(&produce(&world, "Control"), limits, &Cancel::new())
        .expect("the finite control has an exact document");
    let dead_end = honest.document().targets[0].clone();
    let subject = world.checker();
    let claims = world.package.checked().probabilistic_model().claims();
    let control = assemble_probability_proof_document(honest.document().clone(), ProofProfile::CyclicMdp, vec![]);
    let control_bytes = write_value_bounds_proof_document(
        &control, SubsystemBoundKind::Upper,
        fsl_analyze::analyze::proof_members(&control, SubsystemBoundKind::Upper).unwrap(),
        limits, &Cancel::new(), None,
    ).unwrap();
    assert!(matches!(subject.check_document(
        claims, &control.document().identity, &control_bytes, limits, &Cancel::new(),
    ), Ok(ExactProbabilityCertificateCheck::Accepted(_))), "the target dead end is a valid finite upper");
    let mut base = honest.document().clone();
    base.identity = claim_identity(world.claim("False")).unwrap();
    base.targets.clear();
    let forged = assemble_probability_proof_document(base, ProofProfile::CyclicMdp, vec![]);
    let encoded = write_value_bounds_proof_document(
        &forged, SubsystemBoundKind::Upper,
        fsl_analyze::analyze::proof_members(&forged, SubsystemBoundKind::Upper).unwrap(),
        limits, &Cancel::new(), None,
    ).expect("the finite upper remains structurally valid");
    let checked = subject.check_document_as(
        claims, &forged.document().identity, &encoded, CertificateRole::Claim, limits, &Cancel::new(),
    );
    assert!(matches!(checked,
        Ok(ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::RankBroken,
            at: ProbabilityCertificateLocus::ProductState(ref key),
        })) if *key == dead_end),
        "a non-target dead end has infinite reward, not a finite upper: {checked:?}");
}
