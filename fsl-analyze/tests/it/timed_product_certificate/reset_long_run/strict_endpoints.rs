// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-derived strict-guard witnesses and distinct boundary post laws.

use super::*;

use fsl_replay::{
    LongRunPolicyChoice, ProbabilityWitnessError, ProbabilityWitnessReplay, ProductAction,
    ResetLongRunDocument, ResetLongRunRealization,
};

fn typed(document: &Value) -> ResetLongRunDocument {
    fsl_replay::read_reset_long_run_probability_certificate(
        &serde_json::to_vec(document).expect("certificate JSON"),
        limits(),
        &Cancel::new(),
    )
    .expect("typed reset-position certificate")
}

fn key_value(key: &fsl_replay::ProbabilityProductKey) -> Value {
    serde_json::from_slice(key.as_bytes()).expect("canonical region key")
}

fn wire(document: &ResetLongRunDocument) -> Value {
    serde_json::from_slice(
        &fsl_replay::write_reset_long_run_probability_certificate(
            document,
            limits(),
            &Cancel::new(),
        )
        .expect("well-formed candidate document"),
    )
    .expect("certificate JSON")
}

/// The point operation at x=2 enters the one-unit false phase. The
/// neighboring open cell instead enables an operation entering the nine-unit
/// false phase. At the same elapsed boundary, these have different post laws.
#[trace("FR-922-AC-11", "FR-204-AC-43", "FR-921-AC-25")]
#[test]
fn a_singleton_post_law_cannot_replace_a_one_sided_closure_law() {
    let package = timed_world::document(
        &["x"],
        &[
            ("interval_up", &["phase", "x"]),
            ("point_up", &["phase", "x"]),
            ("down", &["phase", "x"]),
        ],
    );
    let body = format!(
        "{}\
         pre Open using v on M::Call::interval_up {{ self.phase = 0 and self.x > 1 ms and self.x < 2 ms }}\n\
         post Opened using v on M::Call::interval_up {{ self.phase = 2 and self.x = 0 ms }}\n\
         pre Point using v on M::Call::point_up {{ self.phase = 0 and self.x = 2 ms }}\n\
         post Pointed using v on M::Call::point_up {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Down using v on M::Call::down {{ (self.phase = 1 and self.x >= 1 ms) or (self.phase = 2 and self.x >= 9 ms) }}\n\
         post Downed using v on M::Call::down {{ self.phase = 0 and self.x = 0 ms }}\n\
         time invariant A when {{ self.phase = 0 }} {{ self.x <= 2 ms }}\n\
         time invariant B when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
         time invariant C when {{ self.phase = 2 }} {{ self.x <= 9 ms }}\n{}",
        timed_world::DENSE,
        claim("Upper", "on origin", "<= rational(2, 3)")
    );
    let world = timed_world::world(&package, PROFILES, &body);
    let record = settle(&world, "Upper");
    // The actual point cycle gives 2/(2+1). Open-cell cycles have supremum
    // 2/(2+9), including the one-sided approach to x=2.
    assert_eq!(proved_value(&record), ratio(2, 3));
    let proof = document(&record);
    assert!(accepted(&world, "Upper", &proof));
    let mut offered = typed(&proof);
    assert_eq!(offered.realization, ResetLongRunRealization::Fixed);
    assert_eq!(offered.certificate.components.len(), 1);

    let mut point = None;
    let mut closure = None;
    for row in &offered.certificate.values {
        let key = key_value(&row.state);
        let control = &key[5];
        // Pending draw rows expose their actual feasible post-state choices.
        if control[1] != "endpoint" || control[2] != true || key[7].is_null() {
            continue;
        }
        if control[5]["lower"] == "2" && control[5]["upper"] == "2" {
            assert_eq!(control[6], "point");
            assert!(point.replace(row.state.clone()).is_none());
        }
        if control[5]["lower"] == "1" && control[5]["upper"] == "2" && control[6] == "upper" {
            assert_eq!(control[5]["upper_closed"], false);
            assert!(closure.replace(row.state.clone()).is_none());
        }
    }
    let point = point.expect("the singleton's pending draw is reachable");
    let closure = closure.expect("the open interval's upper approach is reachable");
    assert_ne!(point, closure);
    assert_eq!(key_value(&point)[5][3], key_value(&closure)[5][3]);
    let policy = offered.certificate.components[0]
        .policy
        .as_mut()
        .expect("complete component policy");
    let point_post = &policy
        .iter()
        .find(|row| row.state == point)
        .expect("singleton draw policy")
        .choice;
    let LongRunPolicyChoice::Deterministic(action @ ProductAction::PostState(_)) = point_post
    else {
        panic!("the singleton draw chooses its complete post");
    };
    let point_post = LongRunPolicyChoice::Deterministic(action.clone());
    let closure_post = policy
        .iter_mut()
        .find(|row| row.state == closure)
        .expect("open-cell draw policy");
    assert!(matches!(
        &point_post,
        LongRunPolicyChoice::Deterministic(ProductAction::PostState(_))
    ));
    assert_ne!(closure_post.choice, point_post, "the complete posts differ");
    // Substitute the singleton's actual short-return post for the open
    // cell's long-return post, retaining every key, value and numerical row.
    closure_post.choice = point_post;
    let result = check(&world, "Upper", &wire(&offered));
    assert!(
        matches!(
            result,
            Ok(ExactProbabilityCertificateCheck::Rejected(
                fsl_replay::ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("policy"),
                }
            ))
        ),
        "an open-cell post cannot be replaced by the singleton law: {result:?}"
    );
}

#[trace("FR-922-AC-11", "FR-921-AC-28")]
#[test]
fn a_fixed_witness_at_the_excluded_strict_guard_endpoint_is_rejected() {
    let world = two_phase(
        &["x"],
        &[],
        "",
        &claim("Lower", "on origin", ">= rational(3, 5)"),
    );
    let record = settle(&world, "Lower");
    assert!(is_refuted(&record), "{record:#?}");
    assert_eq!(refuted_ratio_value(&record), ratio(1, 2));
    let mut witness = super::super::witness_run::copy_witness(
        &world.system(),
        record
            .probabilistic_counterexample
            .as_ref()
            .expect("independently replayed epsilon refutation")
            .found
            .evidence(),
    );
    let honest = world.checker().replay_witness(
        &witness.item,
        &witness,
        &ExactProbLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(honest, Ok(ProbabilityWitnessReplay::Reproduced(_))),
        "{honest:?}"
    );

    let mut offered = typed(&checked_document(&record));
    assert!(matches!(
        offered.realization,
        ResetLongRunRealization::Epsilon(_)
    ));
    offered.realization = ResetLongRunRealization::Fixed;
    let checked = check(&world, "Lower", &wire(&offered));
    assert!(
        matches!(
            checked,
            Ok(ExactProbabilityCertificateCheck::Rejected(
                fsl_replay::ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("realization"),
                }
            ))
        ),
        "fixed realization must fail the strict guard before threshold acceptance: {checked:?}"
    );
    let bytes = fsl_replay::write_reset_long_run_probability_certificate(
        &offered,
        limits(),
        &Cancel::new(),
    )
    .expect("fixed is a wire-valid candidate, before semantic replay");
    witness.subsystem = Some(Box::new(
        fsl_replay::subsystem_from_bytes(&bytes, limits(), &Cancel::new())
            .expect("candidate subsystem syntax"),
    ));
    let replayed = world.checker().replay_witness(
        &witness.item,
        &witness,
        &ExactProbLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(replayed, Err(ProbabilityWitnessError::Refused)),
        "literal d=1 violates x>1; no reproduced refutation is issued: {replayed:?}"
    );
}

/// The fixed delay 3/2 is strictly inside the authored guard 1<x<3. It is
/// an included invariant boundary, not an excluded strict-guard endpoint.
/// Its recurrent ratio (3/2)/(3/2+1)=3/5 strictly exceeds 7/12.
#[trace("FR-922-AC-11", "FR-921-AC-28")]
#[test]
fn a_rational_guard_interior_fixed_policy_replays_past_the_threshold() {
    let package = timed_world::document(
        &["x"],
        &[("up", &["phase", "x"]), ("down", &["phase", "x"])],
    );
    let body = format!(
        "{}\
         pre Up using v on M::Call::up {{ self.phase = 0 and self.x > 1 ms and self.x < 3 ms }}\n\
         post Upped using v on M::Call::up {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Down using v on M::Call::down {{ self.phase = 1 and self.x >= 1 ms }}\n\
         post Downed using v on M::Call::down {{ self.phase = 0 and self.x = 0 ms }}\n\
         time invariant A when {{ self.phase = 0 }} {{ self.x <= 1.5 ms }}\n\
         time invariant B when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n{}",
        timed_world::DENSE,
        claim("Interior", "on origin", "<= rational(7, 12)")
    );
    let world = timed_world::world(&package, PROFILES, &body);
    let record = settle(&world, "Interior");
    assert!(is_refuted(&record), "{record:#?}");
    assert_eq!(refuted_ratio_value(&record), ratio(3, 5));
    let offered = typed(&checked_document(&record));
    assert_eq!(offered.scale, 2);
    assert_eq!(offered.realization, ResetLongRunRealization::Fixed);
    let policy = offered.certificate.components[0]
        .policy
        .as_ref()
        .expect("fixed recurrent policy");
    let true_root = policy
        .iter()
        .find(|row| {
            let key = key_value(&row.state);
            key[5][1] == "reset" && key[5][2] == true
        })
        .expect("the policy schedules the true phase");
    let LongRunPolicyChoice::Deterministic(ProductAction::PostState(endpoint)) = &true_root.choice
    else {
        panic!("the reset policy must select its actual endpoint");
    };
    let selected = key_value(endpoint);
    assert_eq!(selected[5][6], "upper");
    assert_eq!(selected[5][5]["upper"], "3");
    assert_eq!(selected[5][5]["upper_closed"], true);
    // Three ticks at scale two is the actual legal delay 3/2, rather than
    // the excluded lower delay of two ticks at scale two.
    assert_eq!(selected[5][5]["lower"], "2");
    assert_eq!(selected[5][5]["lower_closed"], false);

    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("refutation witness")
        .found
        .evidence();
    let replayed = world.checker().replay_witness(
        &witness.item,
        witness,
        &ExactProbLimits::default(),
        &Cancel::new(),
    );
    let Ok(ProbabilityWitnessReplay::Reproduced(token)) = replayed else {
        panic!("the fresh source checker must recompute and accept 3/5>7/12: {replayed:?}");
    };
    assert_eq!(token.mass(), Some(&ratio(1, 1)));
}
