// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settlement consumes checker-established roles and initial identities.
use super::prob_world::World;
use super::several_initial_bounds::{costs_under, for_claim, proved, run};
use base64::Engine as _;
use filament_exact::Cancel;
use fsl_analyze::analyze::claim_identity;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::settle::ProofBasisSettlement;
use fsl_replay::{
    BoundsMethod, CertificateRole, ExactBound, ExactProbabilityCertificateCheck,
    ProbabilityProductKey, ProofBasis,
};
use fsl_replay_base::test_support::{fixture_less, FixtureContext};
use ix_trace_rs::trace;

pub(super) fn known_roots(world: &World, name: &str) -> Vec<ProbabilityProductKey> {
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let system = ModelSystem::new(world.subject().simulation, &mut exec).expect("admitted subject");
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim(name))
        .map(|binding| binding.reference);
    let initials = system.try_initial(&mut exec).expect("authored initials");
    initials
        .iter()
        .map(|state| {
            let model = system
                .state_key(state, Default::default(), &exec)
                .expect("complete state key")
                .0;
            fsl_replay::model_state_product_key(binding.as_ref(), &model)
                .expect("complete product key")
        })
        .collect()
}

fn checked(
    world: &World,
    name: &str,
    document: &serde_json::Value,
    role: CertificateRole,
) -> ExactProbabilityCertificateCheck {
    let identity = claim_identity(world.claim(name)).expect("checked identity");
    let check = world
        .checker()
        .check_document_as(
            world.package.checked().probabilistic_model().claims(),
            &identity,
            &serde_json::to_vec(document).expect("document bytes"),
            role,
            super::long_run_support::limits(),
            &Cancel::new(),
        )
        .expect("a well-formed document checks");
    assert!(
        matches!(check, ExactProbabilityCertificateCheck::Accepted(_)),
        "{name} {role:?}: {check:?}"
    );
    check
}

fn documents(
    world: &World,
    name: &str,
    bits: u64,
) -> (serde_json::Value, serde_json::Value, BoundsMethod) {
    let record = run(world, name, |limits| limits.max_rational_bits = bits);
    let (basis, claim) = proved(&record);
    let ProofBasis::ValueBounds { method, .. } = basis else {
        panic!("a bound proof: {basis:?}")
    };
    let counterpart = record
        .terminal()
        .expect("terminal")
        .exact_counterpart_document()
        .expect("counterpart");
    (
        claim,
        serde_json::from_slice(counterpart).expect("counterpart JSON"),
        *method,
    )
}

fn pair(
    claim: &ExactProbabilityCertificateCheck,
    counterpart: &ExactProbabilityCertificateCheck,
    method: BoundsMethod,
) -> Option<ProofBasis> {
    let fixture = FixtureContext::new();
    ProofBasis::from_probability_bounds(claim, counterpart, method, None, None, &fixture.exec())
        .expect("bounded settlement")
}

fn omit_root(document: &serde_json::Value, root: &ProbabilityProductKey) -> serde_json::Value {
    let key = base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(root.as_bytes());
    let mut document = document.clone();
    for member in ["values", "ranking", "policy"] {
        if let Some(rows) = document
            .get_mut(member)
            .and_then(serde_json::Value::as_array_mut)
        {
            rows.retain(|row| row["state"].as_str() != Some(key.as_str()));
        }
    }
    document
}

/// Counterpart acceptance never establishes a claim, and a bound is not exact.
#[trace("FR-1042-AC-16", "FR-1042-AC-37")]
#[test]
fn qsl4498_settlement_refuses_wrong_roles_in_full_partial_and_exact_proofs() {
    let fixture = FixtureContext::new();
    let exec = fixture.exec();
    for scheduler in ["Even", "every scheduler"] {
        for order in [[0, 2], [2, 0]] {
            let world = costs_under(scheduler, &order);
            let (lower, upper, method) = documents(&world, "Floor", 5);
            let claim = checked(&world, "Floor", &lower, CertificateRole::Claim);
            let counterpart = checked(&world, "Floor", &upper, CertificateRole::Counterpart);
            assert!(pair(&claim, &counterpart, method).is_some());
            assert!(pair(&counterpart, &claim, method).is_none());
            assert!(ProofBasis::from_partial_probability_bounds(
                &claim,
                ExactBound::Infinity,
                method,
                None,
                None,
                &exec
            )
            .expect("bounded settlement")
            .is_some());
            assert!(ProofBasis::from_partial_probability_bounds(
                &counterpart,
                ExactBound::Infinity,
                method,
                None,
                None,
                &exec
            )
            .expect("bounded settlement")
            .is_none());
            for bound in [&claim, &counterpart] {
                assert!(ProofBasis::from_exact_probability(bound, None, None, &exec)
                    .expect("bounded settlement")
                    .is_none());
            }
            let lower_only = checked(&world, "Floor", &lower, CertificateRole::Counterpart);
            assert!(pair(&lower_only, &counterpart, method).is_none());
            assert!(ProofBasis::from_partial_probability_bounds(
                &lower_only,
                ExactBound::Infinity,
                method,
                None,
                None,
                &exec
            )
            .expect("bounded settlement")
            .is_none());

            let false_lower = checked(
                &world,
                "False",
                &for_claim(&world, "False", &lower),
                CertificateRole::Counterpart,
            );
            let false_upper = checked(
                &world,
                "False",
                &for_claim(&world, "False", &upper),
                CertificateRole::Counterpart,
            );
            assert!(
                pair(&false_lower, &false_upper, method).is_none(),
                "two counterparty values cannot prove >=15"
            );
            assert!(ProofBasis::from_partial_probability_bounds(
                &false_lower,
                ExactBound::Infinity,
                method,
                None,
                None,
                &exec
            )
            .expect("bounded settlement")
            .is_none());
            for bound in [&false_lower, &false_upper] {
                assert!(ProofBasis::from_exact_probability(bound, None, None, &exec)
                    .expect("bounded settlement")
                    .is_none());
            }

            let (upper, lower, method) = documents(&world, "Ceiling", 5);
            let upper = checked(&world, "Ceiling", &upper, CertificateRole::Claim);
            let lower = checked(&world, "Ceiling", &lower, CertificateRole::Counterpart);
            assert!(pair(&upper, &lower, method).is_some());
            assert!(ProofBasis::from_partial_probability_bounds(
                &upper,
                ExactBound::Infinity,
                method,
                None,
                None,
                &exec
            )
            .expect("bounded settlement")
            .is_none());
            assert!(
                ProofBasis::from_exact_probability(&upper, None, None, &exec)
                    .expect("bounded settlement")
                    .is_none()
            );

            let record = run(&world, "Floor", |_| {});
            let exact = checked(&world, "Floor", &proved(&record).1, CertificateRole::Claim);
            assert!(
                ProofBasis::from_exact_probability(&exact, None, None, &exec)
                    .expect("bounded settlement")
                    .is_some()
            );
            assert!(pair(&exact, &counterpart, method).is_none());
            assert!(ProofBasis::from_partial_probability_bounds(
                &exact,
                ExactBound::Infinity,
                method,
                None,
                None,
                &exec
            )
            .expect("bounded settlement")
            .is_none());
        }
    }
}

/// Numeric order and equal index/binding counts cannot replace checked identity.
#[trace("FR-1042-AC-37")]
#[test]
fn qsl4498_settlement_refuses_different_claims_and_same_index_foreign_roots() {
    for scheduler in ["Even", "every scheduler"] {
        let world = costs_under(scheduler, &[0, 2]);
        let (lower_document, upper_document, method) = documents(&world, "Floor", 5);
        let lower = checked(&world, "Floor", &lower_document, CertificateRole::Claim);
        let foreign_claim = checked(
            &world,
            "True",
            &for_claim(&world, "True", &upper_document),
            CertificateRole::Counterpart,
        );
        assert!(pair(&lower, &foreign_claim, method).is_none());

        let low_world = costs_under(scheduler, &[2]);
        let high_world = costs_under(scheduler, &[0]);
        assert_eq!(
            claim_identity(low_world.claim("Floor")).unwrap(),
            claim_identity(high_world.claim("Floor")).unwrap()
        );
        assert_ne!(
            known_roots(&low_world, "Floor"),
            known_roots(&high_world, "Floor")
        );
        let roots = known_roots(&world, "Floor");
        let lower = omit_root(&lower_document, &roots[0]);
        let upper = omit_root(&upper_document, &roots[1]);
        let lower = checked(&low_world, "Floor", &lower, CertificateRole::Claim);
        let upper = checked(&high_world, "Floor", &upper, CertificateRole::Counterpart);
        let (
            ExactProbabilityCertificateCheck::Accepted(low),
            ExactProbabilityCertificateCheck::Accepted(high),
        ) = (&lower, &upper)
        else {
            unreachable!()
        };
        assert!(
            !fixture_less(high.value(), low.value()),
            "the identity test is numerically ordered"
        );
        assert!(pair(&lower, &upper, method).is_none());
    }
}

/// Both documents have identical root values, so only identity rejects reversal.
#[trace("FR-1042-AC-37")]
#[test]
fn qsl4498_settlement_refuses_a_reordered_root_pair_with_ordered_values() {
    for scheduler in ["Even", "every scheduler"] {
        let world = costs_under(scheduler, &[0, 2]);
        let reversed = costs_under(scheduler, &[2, 0]);
        let (mut lower, mut upper, method) = documents(&world, "Floor", 5);
        let roots: Vec<_> = known_roots(&world, "Floor")
            .iter()
            .map(|root| base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(root.as_bytes()))
            .collect();
        for (document, value) in [(&mut lower, 5), (&mut upper, 100)] {
            for row in document["values"].as_array_mut().expect("values") {
                if roots
                    .iter()
                    .any(|root| row["state"].as_str() == Some(root.as_str()))
                {
                    row["value"] =
                        serde_json::json!({"numerator": value.to_string(), "denominator": "1"});
                }
            }
        }
        let lower = checked(&world, "Floor", &lower, CertificateRole::Claim);
        let matching = checked(&world, "Floor", &upper, CertificateRole::Counterpart);
        let reversed = checked(&reversed, "Floor", &upper, CertificateRole::Counterpart);
        assert!(pair(&lower, &matching, method).is_some());
        assert!(pair(&lower, &reversed, method).is_none());
    }
}
