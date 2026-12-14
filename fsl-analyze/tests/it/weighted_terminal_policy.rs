// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordinary terminal policy rows retain explicit independently checked coverage.
use crate::long_run_certificate::produce;
use crate::long_run_support::limits;
use crate::prob_world::{Model, Operation, World};
use filament_exact::{Cancel, Integer, Rational};
use fsl_analyze::analyze::claim_identity;
use fsl_eval::simulation::{model::ModelSystem, TransitionSystem};
use fsl_replay::{
    CertificateRole, ExactProbabilityCertificateCheck, LongRunOptimization, LongRunPolicyChoice,
    ProbabilityCertificateLocus, ProbabilityCertificateRule, ProductAction, Schedule,
    WeightedLongRunProbabilityDocument,
};
use ix_trace_rs::trace;

fn q(n: i64, d: i64) -> Rational {
    Rational::new(Integer::from(n), Integer::from(d)).unwrap()
}
fn world(terminal: bool) -> World {
    let package = "test/weighted-terminal-policy";
    World::new(&Model { package,object:"Node",population:"nodes",key:"s",
        integers:vec![("Phase",0,0)],fields:vec![("phase",format!("ix://{package}/Phase"))],
        operations:vec![Operation{name:"tick",parameters:vec![],modifies:vec!["phase"],deletes:false}],
        body:format!("pre Enabled using v on M::Node::tick {{ {} }}\npost Same using v on M::Node::tick {{ self.phase = 0 }}\nreward cost on Node::tick = 0;\nterminal End using v on M when {{ {terminal} }};\nprobabilistic Low using inf on M over (s: M::Node) under every scheduler on origin {{ long_run_fraction holds(true) weighted by cost >= rational(3,4) }}\nprobabilistic High using inf on M over (s: M::Node) under every scheduler on origin {{ long_run_fraction holds(true) weighted by cost <= rational(3,4) }}\n", !terminal),
        initial:serde_json::json!({"phase":{"integer":"0"}}) })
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
    let mut maximum = document.clone();
    maximum.certificate.identity = claim_identity(world.claim("High")).unwrap();
    maximum.certificate.optimization = LongRunOptimization::Maximum;
    rejected(
        check(&world, &maximum),
        ProbabilityCertificateRule::ThresholdMissed,
        ProbabilityCertificateLocus::ProductState(component.bias[0].state.clone()),
    );
    let mut missing = document.clone();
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
    let mut gain = document.clone();
    gain.certificate.components[0].gain = q(1, 1);
    rejected(
        check(&world, &gain),
        ProbabilityCertificateRule::InequalityFails,
        ProbabilityCertificateLocus::ProductState(component.bias[0].state.clone()),
    );
    let mut extra = document.clone();
    extra.certificate.components[0].zero_weight = Some(fsl_replay::LongRunClassPair {
        value: q(1, 1),
        gain: q(0, 1),
        bias: component.bias.clone(),
        policy: policy.clone(),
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
    let system = ModelSystem::new(running.subject().simulation).unwrap();
    let state = system.try_initial().unwrap().remove(0);
    let action = system.actions(&state).unwrap().unwrap().remove(0);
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
