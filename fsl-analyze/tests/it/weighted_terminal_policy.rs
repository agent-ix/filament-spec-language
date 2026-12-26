// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordinary terminal policy rows retain explicit independently checked coverage.
use crate::long_run_certificate::produce;
use crate::long_run_support::limits;
use crate::prob_world::{Model, Operation, World};
use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::claim_identity;
use fsl_eval::simulation::{model::ModelSystem, TransitionSystem};
use fsl_replay::{
    CertificateRole, ExactProbabilityCertificateCheck, LongRunOptimization, LongRunPolicyChoice,
    ProbabilityCertificateLocus, ProbabilityCertificateRule, ProductAction, Schedule,
    WeightedLongRunProbabilityDocument,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

fn q(n: i64, d: i64) -> Rational {
    fixture_rational(n, d)
}
fn world(terminal: bool) -> World {
    world_with_weight(terminal, true)
}
fn world_with_weight(terminal: bool, weighted: bool) -> World {
    let package = "test/weighted-terminal-policy";
    let mut model = Model { package,object:"Node",population:"nodes",key:"s",
        integers:vec![("Phase",0,0)],fields:vec![("phase",format!("ix://{package}/Phase"))],
        operations:vec![Operation{name:"tick",parameters:vec![],modifies:vec!["phase"],deletes:false}],
        body:format!("pre Enabled using v on M::Node::tick {{ {} }}\npost Same using v on M::Node::tick {{ self.phase = 0 }}\nreward cost on Node::tick = 0;\nterminal End using v on M when {{ {terminal} }};\nprobabilistic Low using inf on M over (s: M::Node) under every scheduler on origin {{ long_run_fraction holds(true) weighted by cost >= rational(3,4) }}\nprobabilistic High using inf on M over (s: M::Node) under every scheduler on origin {{ long_run_fraction holds(true) weighted by cost <= rational(3,4) }}\n", !terminal),
        initial:serde_json::json!({"phase":{"integer":"0"}}) };
    if !weighted {
        model.body = model
            .body
            .replace(" weighted by cost", "")
            .replace("reward cost on Node::tick = 0;\n", "");
    }
    World::new(&model)
}
fn encode(document: &WeightedLongRunProbabilityDocument) -> Vec<u8> {
    fsl_replay::write_weighted_long_run_probability_certificate(document, limits(), &Cancel::new())
        .unwrap()
}
fn check(
    world: &World,
    document: &WeightedLongRunProbabilityDocument,
) -> ExactProbabilityCertificateCheck {
    world
        .checker()
        .check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &document.certificate.identity,
            &encode(document),
            CertificateRole::Claim,
            limits(),
            &Cancel::new(),
        )
        .unwrap()
}
fn rejected(
    result: ExactProbabilityCertificateCheck,
    rule: ProbabilityCertificateRule,
    at: ProbabilityCertificateLocus,
) {
    assert!(
        matches!(result,ExactProbabilityCertificateCheck::Rejected(ref r) if r.rule==rule && r.at==at),
        "{result:?}"
    );
}

#[trace("FR-199-AC-4", "FR-201-AC-33", "FSpec-FR-412-AC-48")]
#[test]
fn terminal_policy_scalar_pair_has_one_stutter_row_and_no_zero_pair() {
    let world = world(true);
    let bytes = produce(&world, "Low");
    let document = fsl_replay::read_weighted_long_run_probability_certificate(
        &bytes,
        limits(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(document.certificate.components.len(), 1);
    let component = &document.certificate.components[0];
    assert_eq!(component.value, q(1, 1));
    assert_eq!(component.gain, q(0, 1));
    assert_eq!(component.bias.len(), 1);
    assert_eq!(component.bias[0].value, q(0, 1));
    assert!(component.zero_weight.is_none());
    let policy = component.policy.as_ref().unwrap();
    assert_eq!(policy.len(), 1);
    assert!(matches!(
        &policy[0].choice,
        LongRunPolicyChoice::Deterministic(ProductAction::TerminalStutter)
    ));
    let encoded: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        encoded["components"][0]["policy"][0]["choice"],
        serde_json::json!(["terminal-stutter"])
    );
    crate::provider_schema_support::assert_valid(
        &crate::provider_schema_support::provider_definition("ProbabilityCertificate"),
        &encoded,
        "ordinary terminal component",
    );
    assert_eq!(encode(&document), bytes);
    assert!(matches!(
        check(&world, &document),
        ExactProbabilityCertificateCheck::Accepted(_)
    ));
    let decode = || {
        fsl_replay::read_weighted_long_run_probability_certificate(&bytes, limits(), &Cancel::new())
            .expect("the fixture certificate reads")
    };
    let mut maximum = decode();
    maximum.certificate.identity = claim_identity(world.claim("High")).unwrap();
    maximum.certificate.optimization = LongRunOptimization::Maximum;
    rejected(
        check(&world, &maximum),
        ProbabilityCertificateRule::ThresholdMissed,
        ProbabilityCertificateLocus::ProductState(component.bias[0].state.clone()),
    );
    let mut missing = decode();
    missing.certificate.components[0]
        .policy
        .as_mut()
        .unwrap()
        .clear();
    rejected(
        check(&world, &missing),
        ProbabilityCertificateRule::Malformed,
        ProbabilityCertificateLocus::Member("policy"),
    );
    let mut gain = decode();
    gain.certificate.components[0].gain = q(1, 1);
    rejected(
        check(&world, &gain),
        ProbabilityCertificateRule::InequalityFails,
        ProbabilityCertificateLocus::ProductState(component.bias[0].state.clone()),
    );
    let mut extra = decode();
    let donor = decode().certificate.components.remove(0);
    extra.certificate.components[0].zero_weight = Some(fsl_replay::LongRunClassPair {
        value: q(1, 1),
        gain: q(0, 1),
        bias: donor.bias,
        policy: donor.policy.expect("the terminal policy exists"),
    });
    rejected(
        check(&world, &extra),
        ProbabilityCertificateRule::Malformed,
        ProbabilityCertificateLocus::Member("components"),
    );
}

#[trace("FR-201-AC-33", "FSpec-FR-412-AC-48")]
#[test]
fn terminal_policy_enabledness_is_rebuilt_and_stutter_is_not_randomized() {
    let running = world(false);
    let stopped = world(true);
    let mut running_doc = fsl_replay::read_weighted_long_run_probability_certificate(
        &produce(&running, "Low"),
        limits(),
        &Cancel::new(),
    )
    .unwrap();
    let mut stopped_doc = fsl_replay::read_weighted_long_run_probability_certificate(
        &produce(&stopped, "Low"),
        limits(),
        &Cancel::new(),
    )
    .unwrap();
    running_doc.certificate.components[0]
        .policy
        .as_mut()
        .unwrap()[0]
        .choice = LongRunPolicyChoice::Deterministic(ProductAction::TerminalStutter);
    rejected(
        check(&running, &running_doc),
        ProbabilityCertificateRule::Malformed,
        ProbabilityCertificateLocus::Member("policy"),
    );
    let system = ModelSystem::new(
        running.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let state = system.try_initial(&mut exec).unwrap().remove(0);
    let action = system
        .actions(&state, &mut exec)
        .unwrap()
        .unwrap()
        .remove(0);
    let identity = ProductAction::Identity(Schedule::of(&system, &action.identity).unwrap());
    stopped_doc.certificate.components[0]
        .policy
        .as_mut()
        .unwrap()[0]
        .choice = LongRunPolicyChoice::Deterministic(identity.clone());
    rejected(
        check(&stopped, &stopped_doc),
        ProbabilityCertificateRule::Malformed,
        ProbabilityCertificateLocus::Member("policy"),
    );
    stopped_doc.certificate.components[0]
        .policy
        .as_mut()
        .unwrap()[0]
        .choice = LongRunPolicyChoice::Randomized(vec![
        (ProductAction::TerminalStutter, q(1, 2)),
        (identity, q(1, 2)),
    ]);
    assert!(matches!(
        fsl_replay::write_weighted_long_run_probability_certificate(
            &stopped_doc,
            limits(),
            &Cancel::new()
        ),
        Err(fsl_replay::ProbabilityDocumentError::MalformedMember(
            "policy"
        ))
    ));
    let mut encoded: serde_json::Value = serde_json::from_slice(&produce(&stopped, "Low")).unwrap();
    let running_json: serde_json::Value =
        serde_json::from_slice(&produce(&running, "Low")).unwrap();
    encoded["components"][0]["policy"][0]["choice"] = serde_json::json!({"type":"randomized","choices":[
        {"choice":["terminal-stutter"],"probability":{"numerator":"1","denominator":"2"}},
        {"choice":running_json["components"][0]["policy"][0]["choice"],"probability":{"numerator":"1","denominator":"2"}}]});
    assert!(matches!(
        fsl_replay::read_weighted_long_run_probability_certificate(
            &serde_json::to_vec(&encoded).unwrap(),
            limits(),
            &Cancel::new()
        ),
        Err(fsl_replay::ProbabilityDocumentError::MalformedMember(
            "policy"
        ))
    ));
    assert!(
        !crate::provider_schema_support::provider_definition("ProbabilityCertificate")
            .is_valid(&encoded)
    );
}

#[trace("FR-201-AC-33", "FSpec-FR-412-AC-48")]
#[test]
fn terminal_policy_true_and_false_components_accept_both_nontrivial_bounds() {
    let package = "test/weighted-terminal-branch";
    let world=World::new(&Model { package,object:"Node",population:"nodes",key:"s",
        integers:vec![("Phase",0,2)],fields:vec![("phase",format!("ix://{package}/Phase"))],
        operations:vec![Operation{name:"choose",parameters:vec![("coin",crate::prob_world::BOOLEAN.to_owned())],modifies:vec!["phase"],deletes:false}],
        body:"pre Enabled using v on M::Node::choose { self.phase = 2 }\npost Chosen using v on M::Node::choose { (coin and self.phase = 0) or (not coin and self.phase = 1) }\nrandom Node::choose(coin) ~ { true: 1, false: 1 };\nreward cost on Node::choose = 0;\nterminal End using v on M when { self.phase < 2 };\nprobabilistic Low using inf on M over (s: M::Node) under every scheduler on origin { long_run_fraction holds(s.phase = 0) weighted by cost >= rational(1,2) }\nprobabilistic High using inf on M over (s: M::Node) under every scheduler on origin { long_run_fraction holds(s.phase = 0) weighted by cost <= rational(1,2) }\n".to_owned(),
        initial:serde_json::json!({"phase":{"integer":"2"}}) });
    for name in ["Low", "High"] {
        let bytes = produce(&world, name);
        let document = fsl_replay::read_weighted_long_run_probability_certificate(
            &bytes,
            limits(),
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(document.certificate.components.len(), 2);
        let fractions = document
            .certificate
            .components
            .iter()
            .map(|component| {
                assert_eq!(component.gain, q(0, 1));
                assert!(component.zero_weight.is_none());
                assert_eq!(component.bias.len(), 1);
                assert_eq!(component.bias[0].value, q(0, 1));
                let policy = component.policy.as_ref().unwrap();
                assert_eq!(policy.len(), 1);
                assert!(matches!(
                    &policy[0].choice,
                    LongRunPolicyChoice::Deterministic(ProductAction::TerminalStutter)
                ));
                component.value.fixture_copy()
            })
            .collect::<Vec<_>>();
        assert!(fractions.contains(&q(0, 1)));
        assert!(fractions.contains(&q(1, 1)));
        assert_eq!(encode(&document), bytes);
        crate::provider_schema_support::assert_valid(
            &crate::provider_schema_support::provider_definition("ProbabilityCertificate"),
            &serde_json::from_slice(&bytes).unwrap(),
            "two terminal weighted components",
        );
        assert!(matches!(
            check(&world, &document),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
    }
}

#[trace("FR-201-AC-33", "FSpec-FR-412-AC-48")]
#[test]
fn terminal_policy_pinned_transport_vectors_match_the_owned_schema() {
    let vectors = crate::published_fspec::json(
        "proposals/backend-provider-v1/terminal-long-run-vectors.json",
    );
    let schema = crate::provider_schema_support::provider_definition("ProbabilityCertificate");
    let cases = vectors["cases"].as_array().unwrap();
    assert!(!cases.is_empty());
    for case in cases {
        let mut value = vectors["base"].clone();
        value["objective"]["optimization"] = case["optimization"].clone();
        value["components"][0]["policy"] = case["policy"].clone();
        assert_eq!(
            schema.is_valid(&value),
            case["schema_valid"].as_bool().unwrap(),
            "{}",
            case["id"]
        );
    }
}

#[trace("FR-201-AC-71")]
#[test]
fn native_unweighted_policy_keeps_its_gain_marker_and_action_body_bytes() {
    for terminal in [true, false] {
        let world = world_with_weight(terminal, false);
        let bytes = produce(&world, "Low");
        let document =
            fsl_replay::read_long_run_probability_certificate(&bytes, limits(), &Cancel::new())
                .unwrap();
        assert_eq!(document.components[0].value, q(1, 1));
        assert_eq!(document.components[0].gain, q(1, 1));
        assert_eq!(
            fsl_replay::write_long_run_probability_certificate(&document, limits(), &Cancel::new())
                .unwrap(),
            bytes
        );
        let encoded: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(
            encoded["objective"]["profile"],
            "filament.probability-objective/dtmc-long-run/v1"
        );
        let choice = &encoded["components"][0]["policy"][0]["choice"];
        assert_eq!(
            choice[0],
            if terminal {
                "terminal-stutter"
            } else {
                "identity"
            }
        );
        assert!(matches!(
            world
                .checker()
                .check_document_as(
                    world.package.checked().probabilistic_model().claims(),
                    &document.identity,
                    &bytes,
                    CertificateRole::Claim,
                    limits(),
                    &Cancel::new()
                )
                .unwrap(),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        if terminal {
            crate::provider_schema_support::assert_valid(
                &crate::provider_schema_support::provider_definition("ProbabilityCertificate"),
                &encoded,
                "native unweighted terminal transport shape, not shared centered-gain semantics",
            );
        } else {
            let weighted = world_with_weight(false, true);
            let weighted_json: serde_json::Value =
                serde_json::from_slice(&produce(&weighted, "Low")).unwrap();
            let mut different = encoded;
            different["components"][0]["policy"][0]["choice"] =
                weighted_json["components"][0]["policy"][0]["choice"].clone();
            assert!(matches!(
                fsl_replay::read_long_run_probability_certificate(
                    &serde_json::to_vec(&different).unwrap(),
                    limits(),
                    &Cancel::new()
                ),
                Err(fsl_replay::ProbabilityDocumentError::MalformedMember(
                    "policy"
                ))
            ));
        }
    }
}
