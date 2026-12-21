// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite first-target reward proofs with cyclic continuations.

use super::long_run_certificate::produce;
use crate::long_run_support::limits;
use crate::prob_world::{self, Model, Operation, World};
use crate::route::TestRoot;
use filament_exact::Rational;
use fsl_replay_base::test_support::prelude::*;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::analyze::{admit_expected_reward_subject, claim_binding, claim_identity};
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_eval::simulation::{model::ModelSystem, TransitionSystem};
use fsl_foundation::RequestIndex;
use fsl_replay::{
    model_state_product_key, read_probability_certificate, write_probability_certificate,
    ExactProbabilityCertificate, ExactProbabilityCertificateCheck, ExactProbabilityValue,
    ModelCheckLimits, ProbabilityCertificateDocument, ProbabilityCertificateLocus,
    ProbabilityCertificateRejection, ProbabilityCertificateRule, ProbabilityDocumentError,
    ProbabilityDocumentLimits,
};
use ix_trace_rs::trace;

fn ratio(n: i64, d: i64) -> Rational {
    fixture_rational(n, d)
}

fn assert_cancelled<T: std::fmt::Debug>(
    result: Result<T, ProbabilityDocumentError>,
    expected: CancelCause,
) {
    let Err(ProbabilityDocumentError::Cancelled(actual)) = result else {
        panic!("expected cancellation {expected:?}, got {result:?}");
    };
    assert_eq!(actual, expected);
}
pub(super) fn model(cost: &str, initial: i64, target: &str, bound: &str, exit: bool) -> Model {
    let package = "test/cyclic-reward";
    let has_zero_mod = target.contains("1 mod 0 = 0");
    let target = target.replace("1 mod 0 = 0", "zero_mod(0)");
    let zero_mod = if has_zero_mod {
        "function zero_mod using vc(n: Int[0, 2]): Boolean pure { 1 mod n = 0 }\n"
    } else {
        ""
    };
    Model {
        package, object: "Item", population: "items", key: "x",
        integers: vec![("Phase", 0, 2)],
        fields: vec![("phase", format!("ix://{package}/Phase"))],
        operations: vec![
            Operation {name:"step", parameters:vec![("done", prob_world::BOOLEAN.to_owned())], modifies:vec!["phase"], deletes:false},
            Operation {name:"after", parameters:vec![], modifies:vec!["phase"], deletes:false},
        ],
        body: format!("{zero_mod}pre Live using v on M::Item::step {{ self.phase = 0 }}\npost Stepped using v on M::Item::step {{ (done and self.phase = {}) or (not done and self.phase = 0) }}\npre After using v on M::Item::after {{ self.phase > 0 }}\npost Aftered using v on M::Item::after {{ (pre(self.phase) = 1 and self.phase = 2) or (pre(self.phase) = 2 and self.phase = 1) }}\nrandom Item::step(done) ~ {{ true: 1, false: 1 }};\nreward cost on Item::step = {cost};\nreward cost on Item::after = 100;\nworkload Even on M {{ weight Item::step = 1; weight Item::after = 1; }}\nprobabilistic Cost using inf on M over (x: M::Item) under Even on origin {{ expected accumulate cost until holds({target}) {bound} }}\n",i32::from(exit)),
        initial: serde_json::json!({"phase":{"integer":initial.to_string()}}),
    }
}
fn check(
    world: &World,
    bytes: &[u8],
    control: &Cancel,
    limits: ProbabilityDocumentLimits,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let subject = world.checker();
    let item = claim_identity(world.claim("Cost")).unwrap();
    subject.check_document(
        world.package.checked().probabilistic_model().claims(),
        &item,
        bytes,
        limits,
        control,
    )
}
fn doc(world: &World) -> (Vec<u8>, ProbabilityCertificateDocument) {
    let bytes = produce(world, "Cost");
    let value =
        read_probability_certificate(&bytes, limits(), &mut TestRoot::new().exec()).unwrap();
    assert!(value.cyclic_dtmc && value.reward.is_some());
    (bytes, value)
}
fn accepted(world: &World, document: &ProbabilityCertificateDocument) -> bool {
    let bytes =
        write_probability_certificate(document, limits(), &mut TestRoot::new().exec()).unwrap();
    matches!(
        check(world, &bytes, &Cancel::new(), limits()).unwrap(),
        ExactProbabilityCertificateCheck::Accepted(_)
    )
}
#[trace("TC-1403", "FR-201-AC-35", "FR-201-AC-37", "FR-198-AC-3")]
#[test]
fn geometric_rewards_include_entry_once_and_ignore_post_target_cycles() {
    for (cost, value) in [("1", 2), ("if done then 3 else 1", 4)] {
        for op in [">=", "<="] {
            let world = World::new(&model(
                cost,
                0,
                "x.phase = 1",
                &format!("{op} {value}"),
                true,
            ));
            let (bytes, document) = doc(&world);
            assert_eq!(
                document.values.len(),
                2,
                "post-target state is not evidence"
            );
            assert_eq!(document.targets.len(), 1);
            assert_eq!(document.values[0].value, ratio(value, 1));
            assert_eq!(document.values[1].value, ratio(0, 1));
            assert_eq!(
                write_probability_certificate(&document, limits(), &mut TestRoot::new().exec())
                    .unwrap(),
                bytes
            );
            assert!(accepted(&world, &document));
            let mut bad =
                read_probability_certificate(&bytes, limits(), &mut TestRoot::new().exec())
                    .unwrap();
            bad.values[0].value = ratio(value + 1, 1);
            assert!(!accepted(&world, &bad));
            let mut loose =
                read_probability_certificate(&bytes, limits(), &mut TestRoot::new().exec())
                    .unwrap();
            loose.ranking[0].1 = 17;
            assert!(
                accepted(&world, &loose),
                "properness is not exact BFS distance"
            );
            let mut bad = document;
            bad.ranking[0].1 = 0;
            let bytes =
                write_probability_certificate(&bad, limits(), &mut TestRoot::new().exec()).unwrap();
            assert!(matches!(
                check(&world, &bytes, &Cancel::new(), limits()).unwrap(),
                ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::RankBroken,
                    ..
                })
            ));
        }
    }
}
#[trace("TC-1403", "FR-201-AC-36", "FR-201-AC-37", "FR-201-AC-38")]
#[trace("TC-3160", "FR-202-AC-35")]
#[test]
fn zero_reward_still_requires_properness_and_initial_target_is_zero() {
    let world = World::new(&model("0", 0, "x.phase = 1", "<= 0", true));
    let (_, document) = doc(&world);
    assert!(document.values.iter().all(|r| r.value == ratio(0, 1)));
    let mut bad = document;
    bad.ranking[0].1 = 0;
    assert!(!accepted(&world, &bad));
    let initial = World::new(&model("1", 1, "x.phase = 1", "<= 0", true));
    let (_, document) = doc(&initial);
    assert_eq!(document.values.len(), 1);
    assert_eq!(document.values[0].value, ratio(0, 1));
    assert_eq!(document.ranking[0].1, 0);
    let closed = World::new(&model("0", 0, "x.phase = 1", "<= 0", false));
    let system = ModelSystem::new(
        closed.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let root = TestRoot::new();
    let item_exec = fsl_analyze::exact_probabilistic::ItemExec::new(
        root.exec(),
        limits().state_edge_visits,
    );
    let binding = claim_binding(&system, closed.claim("Cost"), &item_exec)
        .unwrap()
        .unwrap();
    let raw = system
        .state_key(
            &system
                .try_initial(&mut crate::route::TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &crate::route::TestRoot::new().exec(),
        )
        .unwrap()
        .0;
    let key = model_state_product_key(Some(&binding.reference), &raw).unwrap();
    let item = claim_identity(closed.claim("Cost")).unwrap();
    let certificate = ExactProbabilityCertificate {
        values: vec![ExactProbabilityValue {
            state: key.clone(),
            value: ratio(0, 1),
        }],
    };
    // FR-201's cyclic DTMC reward document for the closed class, written by
    // hand: the one reachable state, no target, value 0 and rank 0. The
    // objective (reward, unit, optimisation) is the same claim's, read from
    // the open variant's produced document.
    let (_, open) = doc(&initial);
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: true,
        identity: item.clone(),
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        values: certificate.values,
        ranking: vec![(key.clone(), 0)],
        policy: None,
        ..open
    };
    let bytes =
        write_probability_certificate(&document, limits(), &mut TestRoot::new().exec()).unwrap();
    assert_eq!(
        check(&closed, &bytes, &Cancel::new(), limits()).unwrap(),
        ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::RankBroken,
            at: ProbabilityCertificateLocus::ProductState(key.clone())
        })
    );
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                closed.request("Cost", ModelCheckLimits::default()),
                output_limits.value,
            )],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    // The closed zero-cost class never reaches the target, so the expected
    // total is infinite and `<= 0` fails. It is refuted by a replayed finite
    // lower certificate, `(0/1 + 1) * Pr(never target) = 1 > 0`, not settled
    // unsupported (FR-201 cyclic DTMC reward profile; FR-202-AC-35).
    assert!(matches!(
        records[0].terminal().expect("a refutation").value(),
        fsl_replay::TerminalValue::Refuted
    ));
    let found = records[0]
        .probabilistic_counterexample
        .as_ref()
        .expect("the replayed counterexample")
        .evidence();
    let certificate: serde_json::Value =
        serde_json::from_slice(found.subsystem.as_ref().unwrap().as_bytes()).unwrap();
    assert_eq!(certificate["kind"], "lower");
    assert_eq!(
        certificate["values"],
        serde_json::json!([{
            "state": base64::Engine::encode(
                &base64::engine::general_purpose::URL_SAFE_NO_PAD,
                key.as_bytes()
            ),
            "value": {"numerator": "1", "denominator": "1"},
        }])
    );
}
#[trace("TC-1403", "FR-201-AC-36")]
#[test]
fn predicate_undefined_only_after_target_is_not_evaluated() {
    let world = World::new_with_mode(
        &model(
            "1",
            0,
            "if x.phase = 2 then (1 mod 0 = 0) else (x.phase = 1)",
            "<= 2",
            true,
        ),
        CheckMode::Kernel,
    );
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let root = TestRoot::new();
    let exec = fsl_analyze::exact_probabilistic::ItemExec::new(
        root.exec(),
        limits().state_edge_visits,
    );
    assert!(matches!(
        admit_expected_reward_subject(
            &system,
            world.claim("Cost"),
            limits(),
            &Cancel::new(),
            &exec
        ),
        Ok(())
    ));
    let (_, document) = doc(&world);
    assert_eq!(document.values.len(), 2);
    assert!(accepted(&world, &document));
    let relevant = World::new_with_mode(
        &model(
            "1",
            0,
            "if x.phase = 0 then (1 mod 0 = 0) else (x.phase = 1)",
            "<= 2",
            true,
        ),
        CheckMode::Kernel,
    );
    let item = claim_identity(relevant.claim("Cost")).unwrap();
    let mut document = document;
    document.identity = item.clone();
    let bytes =
        write_probability_certificate(&document, limits(), &mut TestRoot::new().exec()).unwrap();
    let rejection = check(&relevant, &bytes, &Cancel::new(), limits());
    assert!(matches!(
        &rejection,
        Err(ProbabilityDocumentError::UndefinedPredicate(_))
    ));
    let relevant_system = ModelSystem::new(
        relevant.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let relevant_root = TestRoot::new();
    let relevant_exec = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(
        relevant_root.exec(),
        limits().state_edge_visits,
    );
    let admitted = admit_expected_reward_subject(
        &relevant_system,
        relevant.claim("Cost"),
        limits(),
        &Cancel::new(),
        &relevant_exec,
    );
    let expected = rejection.map(|_| ());
    match (admitted, expected) {
        (
            Err(ProbabilityDocumentError::UndefinedPredicate(actual)),
            Err(ProbabilityDocumentError::UndefinedPredicate(expected)),
        ) => assert_eq!(actual, expected),
        (actual, expected) => {
            panic!("the native undefined cause is preserved: {actual:?} / {expected:?}");
        }
    }
}
#[trace("TC-1403", "FR-201-AC-35", "FR-201-AC-37")]
#[test]
fn cyclic_reward_units_normalize_to_selected_comparison_unit() {
    let mut source = model(
        "if done then 6 ms else 2 ms",
        0,
        "x.phase = 1",
        "<= 0.008 s",
        true,
    );
    source.body=format!("dimension Time;\nunit ms : Time = rational(1,1);\nunit s : Time = rational(1000,1) * ms;\n{}",source.body);
    source.body = source.body.replace(
        "reward cost on Item::after = 100;",
        "reward cost on Item::after = 100 ms;",
    );
    let world = World::new(&source);
    let (_, document) = doc(&world);
    assert_eq!(document.values[0].value, ratio(8, 1));
    assert!(document.reward.as_ref().unwrap().unit.is_some());
    assert!(accepted(&world, &document));
}
#[trace("TC-1403", "FR-201-AC-38")]
#[test]
fn actual_cyclic_reward_cancellation_causes_remain_typed() {
    let world = World::new(&model("1", 0, "x.phase = 1", "<= 2", true));
    let (bytes, _) = doc(&world);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let fixture = match cause {
            CancelCause::Requested => {
                let cancel = Cancel::new();
                cancel.cancel(CancelCause::Requested);
                FixtureContext::new().with_cancel(cancel)
            }
            CancelCause::Deadline => FixtureContext::new().with_deadline(),
        };
        assert_cancelled(check(&world, &bytes, fixture.bounds().cancel(), limits()), cause);
    }
}

#[trace("TC-1403", "FR-201-AC-38")]
#[test]
fn phase_observed_stops_use_original_token_in_every_cyclic_reward_pass() {
    use fsl_replay::{PhaseProbe, RewardProbabilityPhase as P};
    let world = World::new(&model(
        "if done then 3 else 1",
        0,
        "x.phase = 1",
        "<= 4",
        true,
    ));
    let (bytes, _) = doc(&world);
    let subject = world.checker();
    let item = claim_identity(world.claim("Cost")).unwrap();
    for phase in [
        P::Unit,
        P::Original,
        P::Key,
        P::Stopped,
        P::Predicate,
        P::Draw,
        P::Reward,
        P::Ranks,
        P::Progress,
        P::Arithmetic,
    ] {
        let mut probe = PhaseProbe::watching();
        let baseline = FixtureContext::new();
        assert!(matches!(
            subject
                .check_cyclic_reward_observing(
                    world.package.checked().probabilistic_model().claims(),
                    &item,
                    &bytes,
                    limits(),
                    baseline.bounds().cancel(),
                    &mut probe
                )
                .unwrap(),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
        assert!(probe.has_reached(phase), "baseline must reach {phase:?}");
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancelled = FixtureContext::new();
            let mut probe = PhaseProbe::stopping_at(phase, cause);
            let result = subject.check_cyclic_reward_observing(
                world.package.checked().probabilistic_model().claims(),
                &item,
                &bytes,
                limits(),
                cancelled.bounds().cancel(),
                &mut probe,
            );
            assert!(
                probe.has_reached(phase),
                "{phase:?} must be actual before {cause:?}"
            );
            assert_cancelled(result, cause);
        }
    }
}

#[trace("TC-1403", "FR-201-AC-38")]
#[test]
fn fallback_retains_the_same_cumulative_storage_quota() {
    let world = World::new(&model("1", 0, "x.phase = 1", "<= 2", true));
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let direct = |bytes| {
        let mut cap = limits();
        cap.storage_bytes = bytes;
        let root = TestRoot::new();
        let exec = fsl_analyze::exact_probabilistic::ItemExec::new(
            root.exec(),
            cap.state_edge_visits,
        );
        fsl_analyze::analyze::admit_cyclic_eventual_subject(
            &system,
            world.claim("Cost"),
            cap,
            &Cancel::new(),
            &exec,
        )
    };
    let admit = |cap: ProbabilityDocumentLimits| {
        let root = TestRoot::new();
        let exec = fsl_analyze::exact_probabilistic::ItemExec::new(
            root.exec(),
            cap.state_edge_visits,
        );
        admit_expected_reward_subject(&system, world.claim("Cost"), cap, &Cancel::new(), &exec)
    };
    let (mut low, mut high) = (0, limits().storage_bytes);
    assert!(direct(high).is_ok());
    while low < high {
        let mid = low + (high - low) / 2;
        if direct(mid).is_ok() {
            high = mid;
        } else {
            low = mid + 1;
        }
    }
    assert!(direct(low).is_ok());
    let mut cap = limits();
    cap.storage_bytes = low;
    assert!(
        matches!(
            admit(cap),
            Err(ProbabilityDocumentError::Limit {
                limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ),
        "failed legacy attempt must consume the same quota as the stopped fallback"
    );
    assert!(admit(limits()).is_ok());
}
/// The Kernel world checks only function bodies under `Kernel`: the same
/// possibly-zero `mod` written directly in the declared `probabilistic`
/// clause's target still refuses `unproved-nonzero` at S3, as under `Linked`.
#[trace("TC-1403", "FR-495-AC-3")]
#[test]
fn a_declared_claim_target_refuses_an_unproved_divisor_under_a_kernel_world() {
    use fsl_semantics::check::{CheckCause, Obligation};
    let mut source = model("1", 0, "x.phase = 1", "<= 2", true);
    source.body = source
        .body
        .replace("holds(x.phase = 1)", "holds(1 mod x.phase = 0)");
    let Err(refusals) = World::try_new_with_mode(&source, CheckMode::Kernel) else {
        panic!("a declared clause never admits an unproved divisor");
    };
    assert!(
        refusals.iter().any(|refusal| matches!(
            refusal.cause.as_ref(),
            CheckCause::Unproved(Obligation::Nonzero)
        )),
        "{refusals:?}"
    );
}

#[trace("FR-201-AC-91", "FR-201-AC-36", "FR-201-AC-38", "FSpec-FR-412-AC-45")]
#[test]
fn mixed_infinity_dtmc_rows_keep_finite_properness_and_original_progress() {
    use fsl_replay::{
        assemble_probability_proof_document, read_probability_proof_document,
        write_probability_proof_document, ProbabilityProofDocument, ProofProfile,
    };

    let mut source = model("1", 0, "x.phase = 1", ">= 1", true);
    source.body = source
        .body
        .replace("under Even on origin", "under every scheduler on origin")
        .replace(
            "(pre(self.phase) = 1 and self.phase = 2) or (pre(self.phase) = 2 and self.phase = 1)",
            "self.phase = 2",
        );
    let finite_world = World::new(&source);
    let finite_bytes = produce(&finite_world, "Cost");
    let finite_document =
        read_probability_proof_document(&finite_bytes, limits(), &mut TestRoot::new().exec())
            .unwrap();
    assert!(finite_document.document().cyclic_dtmc);
    assert!(!finite_document.is_cyclic_mdp());

    let world = World::with_object_initials(
        &source,
        &["x"],
        &[
            serde_json::json!({"phase":{"integer":"0"}}),
            serde_json::json!({"phase":{"integer":"2"}}),
        ],
    );
    let produced = produce(&world, "Cost");
    let native =
        read_probability_proof_document(&produced, limits(), &mut TestRoot::new().exec()).unwrap();
    assert!(native.is_cyclic_mdp_reward());
    // The original graph is the same single-distribution graph admitted
    // above; the additional initial root makes its trap part of the proof.
    let dtmc = |mut native: ProbabilityProofDocument| {
        let infinity = native.positive_infinity_values().to_vec();
        let base = native.document_mut();
        let base = ProbabilityCertificateDocument {
            cyclic_dtmc: true,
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
        };
        assemble_probability_proof_document(base, ProofProfile::Exact, Vec::new())
            .with_positive_infinity_values(infinity)
    };
    let document = dtmc(native);
    let bytes =
        write_probability_proof_document(&document, limits(), &mut TestRoot::new().exec()).unwrap();
    let wire: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let encode = |wire: &serde_json::Value| fsl_foundation::canonical_json::encode(wire).unwrap();
    assert!(document.document().cyclic_dtmc);
    assert_eq!(document.positive_infinity_values().len(), 1);
    let finite = document
        .document()
        .values
        .iter()
        .find(|row| row.value == ratio(2, 1))
        .expect("the retry root has exact value two")
        .state
        .clone();
    let finite_wire = wire["values"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["value"] == serde_json::json!({"numerator":"2","denominator":"1"}))
        .unwrap()["state"]
        .clone();
    let checked = check(&world, &bytes, &Cancel::new(), limits()).unwrap();
    let ExactProbabilityCertificateCheck::Accepted(accepted) = checked else {
        panic!("the finite minimum and infinite trap are checked: {checked:?}");
    };
    assert_eq!(accepted.value(), &ratio(2, 1));
    assert_eq!(accepted.document(), Some(bytes.as_slice()));

    for replacement in [
        serde_json::json!({"numerator":"3","denominator":"1"}),
        serde_json::json!({"positive_infinity":true}),
    ] {
        let mut wrong = wire.clone();
        wrong["values"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["state"] == finite_wire)
            .unwrap()["value"] = replacement;
        assert_eq!(
            check(&world, &encode(&wrong), &Cancel::new(), limits()).unwrap(),
            ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::InequalityFails,
                at: ProbabilityCertificateLocus::ProductState(finite.clone()),
            })
        );
    }

    let mut bad = wire.clone();
    bad["ranking"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["state"] == finite_wire)
        .unwrap()["rank"] = serde_json::json!(0);
    assert_eq!(
        check(&world, &encode(&bad), &Cancel::new(), limits()).unwrap(),
        ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::RankBroken,
            at: ProbabilityCertificateLocus::ProductState(finite),
        })
    );
    let mut missing = wire.clone();
    missing["ranking"]
        .as_array_mut()
        .unwrap()
        .retain(|row| row["state"] != finite_wire);
    assert_eq!(
        check(&world, &encode(&missing), &Cancel::new(), limits()).unwrap(),
        ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::Malformed,
            at: ProbabilityCertificateLocus::Member("ranking"),
        })
    );
    let subject = world.checker();
    let claims = world.package.checked().probabilistic_model().claims();
    let item = claim_identity(world.claim("Cost")).unwrap();
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancelled = FixtureContext::new();
        let mut probe = fsl_replay::PhaseProbe::stopping_at(
            fsl_replay::RewardProbabilityPhase::Progress,
            cause,
        );
        assert_cancelled(
            subject.check_cyclic_reward_observing(
                claims,
                &item,
                &bytes,
                limits(),
                cancelled.bounds().cancel(),
                &mut probe,
            ),
            cause,
        );
        assert!(probe.has_reached(fsl_replay::RewardProbabilityPhase::Progress));
    }

    let mut nondeterministic = source;
    let after = "post Aftered using v on M::Item::after { self.phase = 2 }";
    assert!(nondeterministic.body.contains(after));
    nondeterministic.body = nondeterministic
        .body
        .replace("self.phase > 0", "self.phase >= 0")
        .replace(
            after,
            "post Aftered using v on M::Item::after { self.phase = 1 }",
        );
    let nondeterministic = World::new(&nondeterministic);
    let produced = produce(&nondeterministic, "Cost");
    let native =
        read_probability_proof_document(&produced, limits(), &mut TestRoot::new().exec()).unwrap();
    assert!(native.is_cyclic_mdp_reward());
    assert!(native.positive_infinity_values().is_empty());
    let offered =
        write_probability_proof_document(&dtmc(native), limits(), &mut TestRoot::new().exec())
            .unwrap();
    assert!(matches!(
        check(&nondeterministic, &offered, &Cancel::new(), limits()),
        Err(ProbabilityDocumentError::Unsupported)
    ));
}

/// The acyclic maximum retains both scheduler choices. False deeper values
/// cannot certify even when the forged initial row satisfies its own equation
/// and the requested bound; every height remains independently checked.
#[trace("FR-198-AC-2", "FR-201-AC-21", "FR-201-AC-22")]
#[test]
fn acyclic_scheduler_rewards_check_every_value_and_height_before_certifying() {
    let world = World::new(&prob_world::link(
        "probabilistic Cost using inf on M over (m:M::Msg) under every scheduler on origin { expected accumulate cost until holds(m.delivered or m.attempts = 2) <= rational(6,5) }",
    ));
    let bytes = produce(&world, "Cost");
    let document =
        read_probability_certificate(&bytes, limits(), &mut TestRoot::new().exec()).unwrap();
    assert!(!document.cyclic_dtmc);
    assert!(document.reward.is_some());
    let ExactProbabilityCertificateCheck::Accepted(accepted) =
        check(&world, &bytes, &Cancel::new(), limits()).unwrap()
    else {
        panic!("the actual acyclic maximum must certify");
    };
    assert_eq!(accepted.value(), &ratio(6, 5));
    assert_eq!(accepted.document(), Some(bytes.as_slice()));
    let next = document
        .values
        .iter()
        .find(|row| row.value == ratio(1, 1))
        .expect("one further send costs exactly one")
        .state
        .clone();
    let mut wrong =
        read_probability_certificate(&bytes, limits(), &mut TestRoot::new().exec()).unwrap();
    for row in &mut wrong.values {
        if row.state == next {
            row.value = ratio(1, 2);
        } else if row.value == ratio(6, 5) {
            row.value = ratio(11, 10);
        }
    }
    let forged =
        write_probability_certificate(&wrong, limits(), &mut TestRoot::new().exec()).unwrap();
    assert_eq!(
        check(&world, &forged, &Cancel::new(), limits()).unwrap(),
        ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::InequalityFails,
            at: ProbabilityCertificateLocus::ProductState(next.clone()),
        })
    );
    let mut wrong = document;
    wrong
        .ranking
        .iter_mut()
        .find(|(key, _)| key == &next)
        .expect("every stopped state has its own height")
        .1 = 0;
    let forged =
        write_probability_certificate(&wrong, limits(), &mut TestRoot::new().exec()).unwrap();
    assert_eq!(
        check(&world, &forged, &Cancel::new(), limits()).unwrap(),
        ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::RankBroken,
            at: ProbabilityCertificateLocus::ProductState(next),
        })
    );
}
