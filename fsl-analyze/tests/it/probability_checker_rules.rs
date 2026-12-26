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
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

fn ratio(n: i64, d: i64) -> filament_exact::Rational {
    fixture_rational(n, d)
}

/// Move the certificate members out of a proof before assigning a different profile.
fn take_base(
    mut proof: fsl_replay::ProbabilityProofDocument,
) -> fsl_replay::ProbabilityCertificateDocument {
    let base = proof.document_mut();
    fsl_replay::ProbabilityCertificateDocument {
        cyclic_dtmc: base.cyclic_dtmc,
        identity: base.identity.clone(),
        targets: std::mem::take(&mut base.targets),
        event: base.event.take(),
        failures: std::mem::take(&mut base.failures),
        reward: base.reward.take(),
        optimization: base.optimization,
        timed: base.timed.take(),
        values: std::mem::take(&mut base.values),
        ranking: std::mem::take(&mut base.ranking),
        policy: base.policy.take(),
    }
}

fn weighted_nested(valid_half: bool) -> World {
    let package = "test/weighted-nested-zero";
    let (a, a_weight, d, d_weight, b, c, predicate, claims) = if valid_half {
        (1, 0, 2, 1, 0, 1, "s.phase = 0", "probabilistic Low using inf on M over (s: M::Node) under every scheduler on origin { long_run_fraction holds(s.phase = 0) weighted by cost >= rational(1,2) }\nprobabilistic High using inf on M over (s: M::Node) under every scheduler on origin { long_run_fraction holds(s.phase = 0) weighted by cost <= rational(1,2) }\n")
    } else {
        (1, 1, 1, 0, 0, 1, "s.phase = 1", "probabilistic False using inf on M over (s: M::Node) under every scheduler on origin { long_run_fraction holds(s.phase = 1) weighted by cost >= rational(1,2) }\nprobabilistic Mirror using inf on M over (s: M::Node) under every scheduler on origin { long_run_fraction holds(s.phase = 0) weighted by cost <= rational(1,2) }\n")
    };
    World::new(&Model {
        package, object: "Node", population: "nodes", key: "s",
        integers: vec![("Phase", 0, 2)], fields: vec![("phase", format!("ix://{package}/Phase"))],
        operations: ["edge_a", "edge_d", "edge_b", "edge_c"].into_iter().map(|name| Operation { name, parameters: vec![], modifies: vec!["phase"], deletes: false }).collect(),
        body: format!("pre A using v on M::Node::edge_a {{ self.phase = 0 }}\npost AA using v on M::Node::edge_a {{ self.phase = {a} }}\n\
          pre D using v on M::Node::edge_d {{ self.phase = 0 }}\npost DD using v on M::Node::edge_d {{ self.phase = {d} }}\n\
          pre B using v on M::Node::edge_b {{ self.phase = 1 }}\npost BB using v on M::Node::edge_b {{ self.phase = {b} }}\n\
          pre C using v on M::Node::edge_c {{ self.phase = 2 }}\npost CC using v on M::Node::edge_c {{ self.phase = {c} }}\n\
          reward cost on Node::edge_a = {a_weight};\nreward cost on Node::edge_d = {d_weight};\nreward cost on Node::edge_b = 0;\nreward cost on Node::edge_c = 1;\n\
          probabilistic Control using inf on M over (s: M::Node) under every scheduler on origin {{ long_run_fraction holds(true) weighted by cost >= rational(3,4) }}\n\
          probabilistic Predicate using inf on M over (s: M::Node) under every scheduler on origin {{ long_run_fraction holds({predicate}) weighted by cost <= rational(7,8) }}\n{claims}"),
        initial: serde_json::json!({"phase":{"integer":"0"}}),
    })
}

#[trace("FR-199-AC-6", "FR-201-AC-92")]
#[test]
fn qsl4565_weighted_nested_zero_actions_keep_their_true_weight() {
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_eval::simulation::TransitionSystem;
    let world = weighted_nested(false);
    let mut value: serde_json::Value = serde_json::from_slice(&produce(&world, "Control")).unwrap();
    for component in value["components"].as_array_mut().unwrap() {
        component.as_object_mut().unwrap().remove("zero_weight");
    }
    let mut document = fsl_replay::read_weighted_long_run_probability_certificate(
        &serde_json::to_vec(&value).unwrap(),
        limits(),
        &Cancel::new(),
    )
    .unwrap();
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let state0 = system.try_initial(&mut exec).unwrap().remove(0);
    let actions0 = system.actions(&state0, &mut exec).unwrap().unwrap();
    let a = actions0
        .iter()
        .find(|action| action.identity.operation.contains("edge_a"))
        .unwrap();
    let d = actions0
        .iter()
        .find(|action| action.identity.operation.contains("edge_d"))
        .unwrap();
    let state1 = a.draws[0].successors[0].1.clone();
    let actions1 = system.actions(&state1, &mut exec).unwrap().unwrap();
    let b = actions1
        .iter()
        .find(|action| action.identity.operation.contains("edge_b"))
        .unwrap();
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("False"))
        .expect("the fixture has an `over` binding")
        .reference;
    let key = |state| {
        fsl_replay::model_state_product_key(
            Some(&binding),
            &system
                .state_key(state, Default::default(), &exec)
                .unwrap()
                .0,
        )
        .unwrap()
    };
    let (key0, key1) = (key(&state0), key(&state1));
    for (name, optimization, sign, predicate) in [
        (
            "False",
            fsl_replay::LongRunOptimization::Minimum,
            1,
            key1.clone(),
        ),
        (
            "Mirror",
            fsl_replay::LongRunOptimization::Maximum,
            -1,
            key0.clone(),
        ),
    ] {
        document.certificate.identity = claim_identity(world.claim(name)).unwrap();
        document.certificate.optimization = optimization;
        document.certificate.predicate_states = vec![predicate];
        for row in &mut document.certificate.values {
            row.value = ratio(1, 2);
        }
        let component = &mut document.certificate.components[0];
        component.zero_weight = None;
        component.value = ratio(1, 2);
        component.gain = ratio(1, 2);
        for row in &mut component.bias {
            row.value = if row.state == key0 {
                ratio(0, 1)
            } else {
                ratio(sign, 2)
            };
        }
        for row in component.policy.as_mut().unwrap() {
            let action = if row.state == key0 {
                &a.identity
            } else {
                &b.identity
            };
            row.choice = fsl_replay::LongRunPolicyChoice::Deterministic(
                fsl_replay::ProductAction::Identity(
                    fsl_replay::Schedule::of(&system, action).unwrap(),
                ),
            );
        }
        let bytes = fsl_replay::write_weighted_long_run_probability_certificate(
            &document,
            limits(),
            &Cancel::new(),
        )
        .unwrap();
        let reread = fsl_replay::read_weighted_long_run_probability_certificate(
            &bytes,
            limits(),
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(
            fsl_replay::write_weighted_long_run_probability_certificate(
                &reread,
                limits(),
                &Cancel::new()
            )
            .unwrap(),
            bytes
        );
        let checked = world.checker().check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &document.certificate.identity,
            &bytes,
            CertificateRole::Claim,
            limits(),
            &Cancel::new(),
        );
        assert!(
            matches!(
                checked,
                Ok(ExactProbabilityCertificateCheck::Rejected(
                    ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::Malformed,
                        at: ProbabilityCertificateLocus::Member("components"),
                    }
                ))
            ),
            "the old incomplete shape must refuse: {checked:?}"
        );
        let component = &mut document.certificate.components[0];
        component.gain = ratio(0, 1);
        let policy = component
            .policy
            .as_ref()
            .unwrap()
            .iter()
            .map(|row| fsl_replay::LongRunPolicyRow {
                state: row.state.clone(),
                choice: fsl_replay::LongRunPolicyChoice::Deterministic(
                    fsl_replay::ProductAction::Identity(
                        fsl_replay::Schedule::of(
                            &system,
                            if row.state == key0 {
                                &d.identity
                            } else {
                                &b.identity
                            },
                        )
                        .unwrap(),
                    ),
                ),
            })
            .collect();
        component.zero_weight = Some(fsl_replay::LongRunClassPair {
            value: ratio(1, 2),
            gain: ratio(0, 1),
            bias: component
                .bias
                .iter()
                .map(|row| fsl_replay::ExactProbabilityValue {
                    state: row.state.clone(),
                    value: row.value.fixture_copy(),
                })
                .collect(),
            policy,
        });
        let bytes = fsl_replay::write_weighted_long_run_probability_certificate(
            &document,
            limits(),
            &Cancel::new(),
        )
        .unwrap();
        let checked = world.checker().check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &document.certificate.identity,
            &bytes,
            CertificateRole::Claim,
            limits(),
            &Cancel::new(),
        );
        assert!(
            matches!(checked, Ok(ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::InequalityFails, at: ProbabilityCertificateLocus::ProductState(ref key),
        })) if *key == key1),
            "{name}: actual primary weights must reject at state1: {checked:?}"
        );
    }
}

#[trace("FR-199-AC-6", "FR-201-AC-33", "FR-201-AC-92")]
#[test]
fn qsl4565_distinct_weighted_and_zero_component_biases_preserve_half() {
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_eval::simulation::TransitionSystem;
    let world = weighted_nested(true);
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let initial = system.try_initial(&mut exec).unwrap().remove(0);
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("Low"))
        .expect("the fixture has an `over` binding")
        .reference;
    let key_a = fsl_replay::model_state_product_key(
        Some(&binding),
        &system
            .state_key(&initial, Default::default(), &exec)
            .unwrap()
            .0,
    )
    .unwrap();
    for name in ["Low", "High"] {
        let bytes = produce(&world, name);
        let document = fsl_replay::read_weighted_long_run_probability_certificate(
            &bytes,
            limits(),
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(document.certificate.components[0].value, ratio(1, 2));
        let encoded: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        let zero = &encoded["components"][0]["zero_weight"];
        assert_eq!(zero["bias"].as_array().unwrap().len(), 2);
        assert_eq!(zero["policy"].as_array().unwrap().len(), 2);
        assert!(matches!(
            world.checker().check_document_as(
                world.package.checked().probabilistic_model().claims(),
                &document.certificate.identity,
                &bytes,
                CertificateRole::Claim,
                limits(),
                &Cancel::new()
            ),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ));
        assert_eq!(
            fsl_replay::write_weighted_long_run_probability_certificate(
                &document,
                limits(),
                &Cancel::new()
            )
            .unwrap(),
            bytes
        );
        let check = |value: &serde_json::Value| {
            world.checker().check_document_as(
                world.package.checked().probabilistic_model().claims(),
                &document.certificate.identity,
                &serde_json::to_vec(value).unwrap(),
                CertificateRole::Claim,
                limits(),
                &Cancel::new(),
            )
        };
        let mut missing = encoded.clone();
        missing["components"][0]
            .as_object_mut()
            .unwrap()
            .remove("zero_weight");
        assert!(matches!(
            check(&missing),
            Ok(ExactProbabilityCertificateCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("components"),
                }
            ))
        ));
        let mut duplicate = encoded.clone();
        let duplicate_rows = duplicate["components"][0]["zero_weight"]["bias"]
            .as_array_mut()
            .unwrap();
        duplicate_rows.push(duplicate_rows[0].clone());
        assert!(matches!(
            check(&duplicate),
            Ok(ExactProbabilityCertificateCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("components"),
                }
            ))
        ));
        let mut wrong = encoded.clone();
        wrong["components"][0]["zero_weight"]["bias"][1]["value"] =
            serde_json::json!({"numerator":"0", "denominator":"1"});
        // The selected zero-weight A-B recurrence must attain 1/2 as well as
        // bound it. With both auxiliary biases zero, its A equation is
        // 0 = 1/2, so A is the first offending state in either direction.
        let wrong_result = check(&wrong);
        assert!(
            matches!(wrong_result, Ok(ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::InequalityFails, at: ProbabilityCertificateLocus::ProductState(ref actual),
        })) if actual == &key_a),
            "{name}: expected auxiliary inequality at A, got {wrong_result:?}"
        );
        let cancel = Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let fixture = FixtureContext::new().with_cancel(cancel);
        assert!(matches!(
            world.checker().check_document_as(
                world.package.checked().probabilistic_model().claims(),
                &document.certificate.identity,
                &bytes,
                CertificateRole::Claim,
                limits(),
                fixture.bounds().cancel()
            ),
            Err(fsl_replay::ProbabilityDocumentError::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        ));
        let mut tiny = limits();
        tiny.states = 1;
        assert!(matches!(
            world.checker().check_document_as(
                world.package.checked().probabilistic_model().claims(),
                &document.certificate.identity,
                &bytes,
                CertificateRole::Claim,
                tiny,
                &Cancel::new()
            ),
            Err(fsl_replay::ProbabilityDocumentError::Stopped(ref stop))
                if stop.cause == fsl_foundation::stop_record::StopCause::SearchLimit
                    && stop.setting == Some("exact_prob.max_states")
        ));
    }
}

fn timed_result(
    world: &crate::timed_world::World,
    name: &str,
) -> fsl_analyze::analyze::AnalyzeRecord {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    let request = fsl_analyze::exact_probabilistic::ProductRequest {
        subject: fsl_eval::model_subject::ModelSubject {
            simulation: world.request(),
            proof_bounds: vec![],
        },
        claim: crate::claims::claim_ref(world.package.checker_record(), name),
        limits: fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
    };
    let output = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut owner = crate::analyze_cli_support::output_admission_for_limits(&output);
    analyze_items(
        &Engines::fsl().unwrap(),
        vec![exact_probabilistic_item(
            fsl_foundation::RequestIndex::new(0),
            request,
            crate::route::value_limits(),
        )],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut owner,
    )
    .unwrap()
    .remove(0)
}

#[trace("FR-920-AC-16")]
#[test]
fn qsl4565_deadline_document_cannot_censor_an_elapsed_comparison_at_zero() {
    let body = format!("{}\
        pre Go using v on M::Call::go {{ not self.late and self.x >= 1 ms }}\n\
        post Gone using v on M::Call::go {{ self.late = true }}\n\
        probabilistic Control using ev on M over (c: M::Call) under every scheduler on origin {{ probability <= rational(1,4) [ elapsed from holds(not c.late) until holds(c.late) within 0 ms <= 5 ms ] }}\n\
        probabilistic False using ev on M over (c: M::Call) under every scheduler on origin {{ probability <= rational(1,4) [ elapsed from holds(not c.late) until holds(c.late) within 10 ms <= 5 ms ] }}\n", crate::timed_world::DENSE);
    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("go", &["late"])]),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
    );
    let control = timed_result(&world, "Control");
    let bytes = control
        .terminal()
        .expect("zero horizon control settles")
        .exact_certificate_document()
        .expect("zero horizon has an exact proof");
    let mut document = read_probability_proof_document(bytes, limits(), &Cancel::new()).unwrap();
    let subject = world.checker();
    let claims = world.package.checked().probabilistic_model().claims();
    assert!(matches!(
        subject.check_document(
            claims,
            &document.document().identity,
            bytes,
            limits(),
            &Cancel::new()
        ),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
    let mut base = take_base(document);
    base.identity = claim_identity(crate::claims::claim_ref(
        world.package.checker_record(),
        "False",
    ))
    .unwrap();
    base.timed.as_mut().unwrap().form = fsl_replay::TimedProbabilityForm::Deadline;
    assert!(base.targets.is_empty());
    assert!(base.values.iter().all(|row| row.value == ratio(0, 1)));
    document = assemble_probability_proof_document(base, ProofProfile::Exact, vec![]);
    let forged =
        fsl_replay::write_probability_proof_document(&document, limits(), &Cancel::new()).unwrap();
    assert_eq!(
        read_probability_proof_document(&forged, limits(), &Cancel::new()).unwrap(),
        document
    );
    assert!(
        matches!(
            subject.check_document_as(
                claims,
                &document.document().identity,
                &forged,
                CertificateRole::Claim,
                limits(),
                &Cancel::new()
            ),
            Err(fsl_replay::ProbabilityDocumentError::ObjectiveMismatch)
        ),
        "deadline cannot stand for elapsed within10 with maximum1"
    );
}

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
    let honest_bytes = produce(&world, "Control");
    let honest = read_probability_proof_document(&honest_bytes, limits, &Cancel::new())
        .expect("the finite control has an exact document");
    let dead_end = honest.document().targets[0].clone();
    let subject = world.checker();
    let claims = world.package.checked().probabilistic_model().claims();
    let control = assemble_probability_proof_document(
        take_base(
            read_probability_proof_document(&honest_bytes, limits, &Cancel::new())
                .expect("the same finite control reads"),
        ),
        ProofProfile::CyclicMdp,
        vec![],
    );
    let control_bytes = write_value_bounds_proof_document(
        &control,
        SubsystemBoundKind::Upper,
        fsl_analyze::analyze::proof_members(&control, SubsystemBoundKind::Upper).unwrap(),
        limits,
        &Cancel::new(),
        None,
    )
    .unwrap();
    assert!(
        matches!(
            subject.check_document(
                claims,
                &control.document().identity,
                &control_bytes,
                limits,
                &Cancel::new(),
            ),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ),
        "the target dead end is a valid finite upper"
    );
    let mut base = take_base(honest);
    base.identity = claim_identity(world.claim("False")).unwrap();
    base.targets.clear();
    let forged = assemble_probability_proof_document(base, ProofProfile::CyclicMdp, vec![]);
    let encoded = write_value_bounds_proof_document(
        &forged,
        SubsystemBoundKind::Upper,
        fsl_analyze::analyze::proof_members(&forged, SubsystemBoundKind::Upper).unwrap(),
        limits,
        &Cancel::new(),
        None,
    )
    .expect("the finite upper remains structurally valid");
    let checked = subject.check_document_as(
        claims,
        &forged.document().identity,
        &encoded,
        CertificateRole::Claim,
        limits,
        &Cancel::new(),
    );
    assert!(
        matches!(checked,
        Ok(ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::RankBroken,
            at: ProbabilityCertificateLocus::ProductState(ref key),
        })) if *key == dead_end),
        "a non-target dead end has infinite reward, not a finite upper: {checked:?}"
    );
}
