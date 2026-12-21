// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own fairness records and long-run subject (FR-1051 P-3,
//! QSL-3501), checked against record octets written from FR-201's record
//! form for four fair profiles, then compared with the checker-path
//! document only here.
use crate::route::TestRoot;
use crate::long_run_support::limits;
use crate::prob_world::{self, Model, Operation, World};
use crate::timed_world;
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_exact::{Cancel, CancelCause};
use fsl_replay_certificate_check::probability_certificate::{ProbabilityBounds, ProbabilityCheck};
use fsl_analyze::analyze::{
    admit_fair_profile, fairness_records, long_run_document, long_run_subject, measure_objective,
    write_timed_fair_document,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{
    FairnessRecord, MeasurePayoffKind, ProbabilityDocumentError, ProbabilityDocumentLimits,
};
use ix_trace_rs::trace;

/// FR-201's canonical record: `{fairness_kind, granularity, target:
/// {declaration: NodeId, kind: "operation", name}}` in RFC 8785 member
/// order, the declaration being the model node `[model, object_type, N]` of
/// package `P` at ordinal 0. `P` and `N` are the declaring type's model key
/// (trusted base B-6), not the encoder's output.
fn record(kind: &str, granularity: &str, package: &str, node: &str, name: &str) -> Vec<u8> {
    let package = serde_json::to_string(package).unwrap();
    let node = serde_json::to_string(node).unwrap();
    format!(
        "{{\"fairness_kind\":\"{kind}\",\"granularity\":\"{granularity}\",\"target\":\
         {{\"declaration\":{{\"ordinal\":0,\"package\":{package},\"path\":[\"model\",\
         \"object_type\",{node}]}},\"kind\":\"operation\",\"name\":\"{name}\"}}}}"
    )
    .into_bytes()
}

/// The declaring type's model key of the claim's first constraint.
fn declaring(system: &ModelSystem<'_>, claim: &CheckedProbabilisticClaim) -> (String, String) {
    let operation = claim.fairness()[0].operation();
    let key = system
        .declaration_key_with_work(&operation.declaring_type(), &mut |_| Ok::<(), ()>(()))
        .unwrap()
        .expect("a declared type");
    (key.package.clone(), key.node.clone())
}

fn derive(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    cancel: &Cancel,
) -> Result<Vec<Vec<u8>>, ProbabilityDocumentError> {
    let limits = limits();
    let root = TestRoot::with_cancel(cancel);
    fairness_records(
        system,
        claim,
        limits,
        cancel,
        &fsl_replay_spine::route::route_exec(root.bounds()),
        &mut 0,
    )
}

/// A fairness record read from its canonical octets under a probability check
/// observing `cancel`.
fn read_record(
    octets: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    storage: &mut u64,
) -> Result<FairnessRecord, ProbabilityDocumentError> {
    let bounds = ProbabilityBounds::new(&limits, cancel);
    let check = ProbabilityCheck::start(&bounds);
    FairnessRecord::from_canonical_bytes(octets, limits, cancel, &check, storage)
}

const BOUNDED_FAIR: &str = "probabilistic Likely using ev on M over (m: M::Msg) under every scheduler fair weak Msg::send_a fair strong each Msg::send_b on origin { probability >= 0.95 [ eventually[0,2] holds(m.delivered) ] }\n";

/// Bounded fair (FR-201's bounded-fair profile): strong/each `send_b`
/// sorts before weak/whole `send_a` ("s" < "w"); an authored repeat of a
/// constraint resolves to the same set.
#[trace("FR-201-AC-48")]
#[test]
fn bounded_fair_records_are_canonical_sorted_and_deduplicated() {
    for claim in [
        BOUNDED_FAIR.to_owned(),
        BOUNDED_FAIR.replace(
            "fair strong each Msg::send_b",
            "fair strong each Msg::send_b fair weak Msg::send_a",
        ),
    ] {
        let world = World::new(&prob_world::link(&claim));
        let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
        let claim = world.claim("Likely");
        let (package, node) = declaring(&system, claim.claim());
        assert_eq!(
            derive(&system, claim, &Cancel::new()).unwrap(),
            vec![
                record("strong", "each", &package, &node, "send_b"),
                record("weak", "whole", &package, &node, "send_a"),
            ]
        );
    }
}

/// The checker-path document carries the same records; compared here only.
#[test]
fn bounded_fair_records_equal_the_checker_documents() {
    let world = World::new(&prob_world::link(BOUNDED_FAIR));
    let bytes = super::long_run_certificate::produce(&world, "Likely");
    let document: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let checker: Vec<Vec<u8>> = document["objective"]["fairness"]
        .as_array()
        .expect("a fairness array")
        .iter()
        .map(|record| {
            let text = serde_json::to_vec(record).unwrap();
            let parsed = filament_canonical::read(&text, u64::MAX).unwrap();
            filament_canonical::to_vec(&parsed, filament_canonical::Limits::new(u64::MAX)).unwrap()
        })
        .collect();
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    assert_eq!(
        derive(&system, world.claim("Likely"), &Cancel::new()).unwrap(),
        checker
    );
}

/// Cyclic-MDP fair (an unbounded `eventually` over every scheduler).
#[trace("FR-201-AC-48")]
#[test]
fn cyclic_mdp_fair_records() {
    let world = World::new(&prob_world::link(
        "probabilistic Fair using inf on M over (m: M::Msg) under every scheduler fair strong Msg::send_a on origin { probability >= 0.5 [ eventually holds(m.delivered) ] }\n",
    ));
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let claim = world.claim("Fair");
    let (package, node) = declaring(&system, claim.claim());
    assert_eq!(
        derive(&system, claim, &Cancel::new()).unwrap(),
        vec![record("strong", "whole", &package, &node, "send_a")]
    );
}

/// The timed expected-elapsed fair fixture (FR-198-AC-6's `MeanLow`), or
/// the same claim with no fairness clause when `fair` is false.
fn timed_world(fair: bool) -> timed_world::World {
    let mut document: serde_json::Value =
        serde_json::from_slice(&timed_world::document(&["x"], &[("send", &["late", "x"])]))
            .unwrap();
    document["types"][1]["operations"][0]["params"] = serde_json::json!([{
        "identity": timed_world::ident("Call/send/lost"),
        "name": "lost",
        "typeRef": "ix://filament/native/Boolean",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    let body = format!(
        "{}pre Send using v on M::Call::send {{ not self.late and self.x >= 1 ms }}\n\
         post Sent using v on M::Call::send {{ self.late = not lost }}\n\
         random M::Call::send(lost) ~ {{ true: 1, false: 9 }};\n\
         time invariant Deadline when {{ not self.late }} {{ self.x <= 2 ms }}\n\
         probabilistic MeanLow using inf on M over (c: M::Call) under every scheduler{} on origin {{ expected elapsed until holds(c.late) >= 1 ms }}\n",
        timed_world::DENSE,
        if fair { " fair strong Call::send" } else { "" },
    );
    timed_world::world(
        &serde_json::to_vec(&document).unwrap(),
        "profile ev = \"filament.temporal.timed/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &body,
    )
}

fn timed_claim(world: &timed_world::World) -> fsl_replay::ClaimRef<'_> {
    crate::claims::claim_ref(world.package.checker_record(), "MeanLow")
}

/// Timed expected-elapsed fair (FR-198-AC-6's `MeanLow`).
#[trace("FR-201-AC-48")]
#[test]
fn timed_expected_elapsed_fair_records() {
    let world = timed_world(true);
    let system = world.system();
    let claim = timed_claim(&world);
    let (package, node) = declaring(&system, claim.claim());
    assert_eq!(
        derive(&system, claim, &Cancel::new()).unwrap(),
        vec![record("strong", "whole", &package, &node, "send")]
    );
}

/// An expected-elapsed document for `claim`'s timed subject, with no rows:
/// the writer encodes only what it is given.
fn elapsed_document(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    form: fsl_replay::TimedProbabilityForm,
) -> fsl_replay::ProbabilityCertificateDocument {
    let exec = crate::route::TestRoot::new().exec();
    let timed = fsl_eval::simulation::model::TimedSystem::new(
        system,
        &claim.subject().alias,
        &exec,
    )
        .unwrap_or_else(|_| panic!("a timed subject"));
    fsl_replay::ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: fsl_analyze::analyze::claim_identity(claim).unwrap(),
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: fsl_replay::ProbabilityObjective::Minimum,
        timed: Some(fsl_replay::TimedProbabilityObjective {
            route: fsl_replay::TimedProbabilityRoute::Region,
            unit: timed.source().unit_node().clone(),
            scale: 1,
            form,
            chain: None,
        }),
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    }
}

/// The producer's timed fair writer puts exactly the hand-written FR-201
/// record into the objective's `fairness` member, read back by the checker's
/// record reader as the one record; a non-elapsed document and a claim with
/// no fairness are refused before any record is derived.
#[trace("FR-201-AC-48")]
#[test]
fn timed_fair_writer_carries_the_records() {
    let world = timed_world(true);
    let system = world.system();
    let claim = timed_claim(&world);
    let (package, node) = declaring(&system, claim.claim());
    let limits = limits();
    let cancel = Cancel::new();
    let elapsed = elapsed_document(
        &system,
        claim,
        fsl_replay::TimedProbabilityForm::ExpectedElapsed,
    );
    let bytes = write_timed_fair_document(&system, claim, &elapsed, limits, &cancel, &fsl_replay_spine::route::route_exec(TestRoot::new().bounds())).unwrap();
    let written: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let expected: serde_json::Value =
        serde_json::from_slice(&record("strong", "whole", &package, &node, "send")).unwrap();
    assert_eq!(
        written["objective"]["fairness"],
        serde_json::json!([expected])
    );
    let octets = serde_json::to_vec(&written["objective"]["fairness"][0]).unwrap();
    let octets = filament_canonical::to_vec(
        &filament_canonical::read(&octets, u64::MAX).unwrap(),
        filament_canonical::Limits::new(u64::MAX),
    )
    .unwrap();
    let decoded =
        read_record(&octets, limits, &cancel, &mut 0).unwrap();
    let expected = read_record(
        &record("strong", "whole", &package, &node, "send"),
        limits,
        &cancel,
        &mut 0,
    )
    .unwrap();
    assert_eq!(decoded, expected);
    let reach = elapsed_document(&system, claim, fsl_replay::TimedProbabilityForm::Reach);
    assert!(matches!(
        write_timed_fair_document(&system, claim, &reach, limits, &cancel, &fsl_replay_spine::route::route_exec(TestRoot::new().bounds())),
        Err(ProbabilityDocumentError::ObjectiveMismatch)
    ));
    let unfair = timed_world(false);
    let unfair_system = unfair.system();
    let unfair_claim = timed_claim(&unfair);
    let elapsed = elapsed_document(
        &unfair_system,
        unfair_claim,
        fsl_replay::TimedProbabilityForm::ExpectedElapsed,
    );
    assert!(matches!(
        write_timed_fair_document(&unfair_system, unfair_claim, &elapsed, limits, &cancel, &fsl_replay_spine::route::route_exec(TestRoot::new().bounds())),
        Err(ProbabilityDocumentError::ObjectiveMismatch)
    ));
}

fn growth(claim: &str) -> World {
    let package = "test/producer-long-run";
    World::new(&Model {
        package,
        object: "Server",
        population: "servers",
        key: "s",
        integers: vec![("Level", 0, 99)],
        fields: vec![("level", format!("ix://{package}/Level"))],
        operations: vec![Operation {
            name: "grow",
            parameters: vec![],
            modifies: vec!["level"],
            deletes: false,
        }],
        body: format!(
            "pre Live using v on M::Server::grow {{ self.level = 0 }}\n\
             post Grown using v on M::Server::grow {{ self.level = 99 }}\n\
             reward cost on Server::grow = 3;\n\
             workload Steady on M {{ weight Server::grow = 1; }}\n{claim}"
        ),
        initial: serde_json::json!({"level": {"integer": "0"}}),
    })
}

/// Long-run fair: the subject's binding, its every-scheduler workload, no
/// weight, and its one weak record.
#[trace("FR-201-AC-48")]
#[test]
fn long_run_fair_subject_and_records() {
    let world = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under every scheduler fair weak Server::grow on origin { long_run_fraction holds(s.level = 99) >= rational(1,2) }",
    );
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let claim = world.claim("Growth");
    let (package, node) = declaring(&system, claim.claim());
    let cancel = Cancel::new();
    let limits = limits();
    let root = TestRoot::with_cancel(&cancel);
    let exec = fsl_replay_spine::route::route_exec(root.bounds());
    let subject = long_run_subject(&system, claim, limits, &cancel, &exec, &mut 0).unwrap();
    assert!(subject.binding.is_some());
    assert!(subject.workload.is_none());
    assert!(subject.weight.is_none());
    let expected = read_record(
        &record("weak", "whole", &package, &node, "grow"),
        limits,
        &cancel,
        &mut 0,
    )
    .unwrap();
    assert_eq!(subject.fairness, vec![expected]);
}

/// A weighted claim reads its integer reward's unit; a fair weighted claim
/// over every scheduler is outside the long-run profiles; a non-long-run
/// form is refused; a tripped cancel stops the records.
#[test]
fn long_run_subject_refusals() {
    let cancel = Cancel::new();
    let limits = limits();
    let read = |world: &World, name: &str, cancel: &Cancel| {
        let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
        let root = TestRoot::with_cancel(cancel);
        long_run_subject(
            &system,
            world.claim(name),
            limits,
            cancel,
            &fsl_replay_spine::route::route_exec(root.bounds()),
            &mut 0,
        )
        .map(|subject| {
            (
                subject.workload.is_some(),
                subject
                    .weight
                    .map(|weight| (weight.name.as_str().to_owned(), weight.unit)),
                subject.fairness.len(),
            )
        })
    };
    let weighted = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under Steady on origin { long_run_fraction holds(s.level = 99) weighted by cost >= rational(1,2) }",
    );
    assert_eq!(
        read(&weighted, "Growth", &cancel).unwrap(),
        (true, Some(("cost".to_owned(), None)), 0)
    );
    let fair_weighted = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under every scheduler fair weak Server::grow on origin { long_run_fraction holds(s.level = 99) weighted by cost >= rational(1,2) }",
    );
    assert!(matches!(
        read(&fair_weighted, "Growth", &cancel),
        Err(ProbabilityDocumentError::Unsupported)
    ));
    let reach = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under Steady on origin { probability >= rational(1,2) [ eventually holds(s.level = 99) ] }",
    );
    assert!(matches!(
        read(&reach, "Growth", &cancel),
        Err(ProbabilityDocumentError::Unsupported)
    ));
    let fair = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under every scheduler fair weak Server::grow on origin { long_run_fraction holds(s.level = 99) >= rational(1,2) }",
    );
    let stopped = Cancel::new();
    stopped.cancel(CancelCause::Deadline);
    assert!(matches!(
        read(&fair, "Growth", &stopped),
        Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
    ));
}

const CYCLIC_FAIR: &str = "probabilistic Fair using inf on M over (m: M::Msg) under every scheduler fair strong Msg::send_a on origin { probability >= 0.5 [ eventually holds(m.delivered) ] }\n";

/// The fair-profile form, written from FR-201's fair profiles: fairness must
/// be non-empty, the scheduler `every`, and the temporal profile the form's
/// own. A bounded `eventually[0,h]` formula and an unbounded `eventually`
/// reachability are admitted; the same claims without a fairness clause, and
/// the long-run form (read through its own subject), are not.
#[trace("FR-201-AC-48")]
#[test]
fn the_fair_profile_form_check_admits_fair_eventualities_only() {
    let admitted = [
        ("bounded formula", prob_world::link(BOUNDED_FAIR), "Likely"),
        ("unbounded reach", prob_world::link(CYCLIC_FAIR), "Fair"),
    ];
    for (name, source, claim) in admitted {
        let world = World::new(&source);
        admit_fair_profile(world.claim(claim)).unwrap_or_else(|error| panic!("{name}: {error:?}"));
    }
    let unfair = BOUNDED_FAIR
        .replace(" fair weak Msg::send_a", "")
        .replace(" fair strong each Msg::send_b", "");
    let world = World::new(&prob_world::link(&unfair));
    assert!(
        matches!(
            admit_fair_profile(world.claim("Likely")),
            Err(ProbabilityDocumentError::Unsupported)
        ),
        "no fairness clause"
    );
    let world = World::new(&prob_world::link(
        &CYCLIC_FAIR.replace(" fair strong Msg::send_a", ""),
    ));
    assert!(
        matches!(
            admit_fair_profile(world.claim("Fair")),
            Err(ProbabilityDocumentError::Unsupported)
        ),
        "no fairness clause on an unbounded reach"
    );
    let world = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under every scheduler fair weak Server::grow on origin { long_run_fraction holds(s.level = 99) >= rational(1,2) }",
    );
    assert!(
        matches!(
            admit_fair_profile(world.claim("Growth")),
            Err(ProbabilityDocumentError::Unsupported)
        ),
        "the long-run form has its own subject"
    ); // The mean-time arm: a fair expected-elapsed claim under the
       // infinite-trace profile.
    admit_fair_profile(timed_claim(&timed_world(true))).expect("mean time");
    assert!(
        matches!(
            admit_fair_profile(timed_claim(&timed_world(false))),
            Err(ProbabilityDocumentError::Unsupported)
        ),
        "mean time with no fairness clause"
    );
    // The event-position arm: a fair quantile under the event-position
    // false-extension profile is admitted; the same quantile under the
    // infinite-trace profile is not.
    let quantile = |profile: &str| {
        prob_world::link(&format!(
            "probabilistic FairQuantile using {profile} on M over (m: M::Msg) under every scheduler fair weak Msg::send_a on origin {{ quantile 0.8 of (steps from holds(true) until holds(m.delivered) within 4) <= 1 }}\n"
        ))
    };
    let world = World::new(&quantile("ev"));
    admit_fair_profile(world.claim("FairQuantile")).expect("quantile");
    let world = World::new(&quantile("inf"));
    assert!(
        matches!(
            admit_fair_profile(world.claim("FairQuantile")),
            Err(ProbabilityDocumentError::Unsupported)
        ),
        "quantile under the infinite-trace profile"
    );
}

const FAIR_GROWTH: &str = "probabilistic Growth using inf on M over (s: M::Server) under every scheduler fair weak Server::grow on origin { long_run_fraction holds(s.level = 99) >= rational(1,2) }";

/// The producer's long-run document for the fair `Growth` claim, written
/// from FR-201's long-run profile by hand: identity of the claim, `minimum`
/// for a `>=` bound under every scheduler, the one weak record, and exactly
/// the reached state where `level = 99` holds (the post-state of `grow`; the
/// initial `level = 0` state is not one). The checker's accepted document
/// carries the same members, and the checker refuses each wrong member.
#[trace("FR-201-AC-27", "FR-201-AC-48")]
#[test]
fn long_run_document_members_match_hand_written_and_checker_readings() {
    let world = growth(FAIR_GROWTH);
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let claim = world.claim("Growth");
    let item = fsl_analyze::analyze::claim_identity(claim).unwrap();
    let cancel = Cancel::new();
    let limits = limits();
    let document =
        long_run_document(&system, claim, &item, vec![], vec![], limits, &cancel, &fsl_replay_spine::route::route_exec(TestRoot::with_cancel(&cancel).bounds())).unwrap();
    // Hand-written: the reached `level = 99` state is the post-state of the
    // initial state's one action.
    let binding = fsl_analyze::analyze::claim_binding(&system, claim)
        .unwrap()
        .expect("an `over` binding");
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let actions = system
        .actions(&initial, &mut TestRoot::with_cancel(&cancel).exec())
        .unwrap()
        .unwrap();
    let [action] = actions.as_slice() else {
        panic!("one enabled action at the initial state");
    };
    let [draw] = action.draws.as_slice() else {
        panic!("one draw");
    };
    let [(_, grown)] = draw.successors.as_slice() else {
        panic!("one post-state");
    };
    let raw = system
        .state_key(
            grown,
            filament_semantic_value::identity_limits::IdentityLimits::default(), &TestRoot::new().exec())
        .unwrap()
        .0;
    let grown = fsl_replay::model_state_product_key(Some(&binding.reference), &raw).unwrap();
    assert_eq!(document.identity, item);
    assert_eq!(
        document.optimization,
        fsl_replay::LongRunOptimization::Minimum
    );
    assert_eq!(document.predicate_states, vec![grown]);
    let (package, node) = declaring(&system, claim.claim());
    assert_eq!(
        document.fairness,
        vec![read_record(
            &record("weak", "whole", &package, &node, "grow"),
            limits,
            &cancel,
            &mut 0
        )
        .unwrap()]
    );
    // The checker's accepted document for the same claim.
    let accepted = fsl_replay::read_long_run_probability_certificate(
        &super::long_run_certificate::produce(&world, "Growth"),
        limits,
        &cancel,
    )
    .unwrap();
    assert_eq!(accepted.identity, document.identity);
    assert_eq!(accepted.optimization, document.optimization);
    assert_eq!(accepted.fairness, document.fairness);
    assert_eq!(accepted.predicate_states, document.predicate_states);
    // Wrong members through the real check entry.
    let check = |document: &fsl_replay::LongRunProbabilityDocument| {
        let bytes =
            fsl_replay::write_long_run_probability_certificate(document, limits, &cancel).unwrap();
        world.checker().check_document(
            world.package.checked().probabilistic_model().claims(),
            &item,
            &bytes,
            limits,
            &cancel,
        )
    };
    let mut wrong = accepted.clone();
    wrong.fairness.clear();
    assert!(
        matches!(
            check(&wrong),
            Err(ProbabilityDocumentError::ObjectiveMismatch)
        ),
        "record dropped"
    );
    let mut wrong = accepted.clone();
    wrong.predicate_states.clear();
    assert!(
        matches!(
            check(&wrong),
            Err(ProbabilityDocumentError::ObjectiveMismatch)
        ),
        "predicate state dropped"
    );
    let mut wrong = accepted.clone();
    wrong.optimization = fsl_replay::LongRunOptimization::Maximum;
    assert!(
        matches!(
            check(&wrong),
            Err(ProbabilityDocumentError::ObjectiveMismatch)
        ),
        "optimisation"
    );
    assert!(matches!(
        check(&accepted),
        Ok(fsl_replay::ExactProbabilityCertificateCheck::Accepted(_))
    ));
}

/// The weighted writer carries the claim's checked reward objective, written
/// by hand: the reward `cost`, an integer reward (no unit) and the model's
/// root node in the subject package; an unweighted claim has none, and each
/// writer refuses the other's claims.
#[trace("FR-201-AC-31")]
#[test]
fn weighted_long_run_document_carries_the_reward_objective() {
    let weighted = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under Steady on origin { long_run_fraction holds(s.level = 99) weighted by cost >= rational(1,2) }",
    );
    let system = ModelSystem::new(weighted.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let claim = weighted.claim("Growth");
    let item = fsl_analyze::analyze::claim_identity(claim).unwrap();
    let cancel = Cancel::new();
    let limits = limits();
    let document = fsl_analyze::analyze::weighted_long_run_document(
        &system,
        claim,
        &item,
        vec![],
        vec![],
        limits,
        &cancel,
        &fsl_replay_spine::route::route_exec(TestRoot::with_cancel(&cancel).bounds()),
    )
    .unwrap();
    assert_eq!(document.weight.name.as_str(), "cost");
    assert_eq!(document.weight.unit, None);
    let root = weighted
        .package
        .checker_record()
        .model_roots()
        .find(|(selection, _)| **selection == claim.subject().package)
        .map(|(_, node)| node)
        .expect("the claim's model root");
    assert_eq!(document.weight.model, root);
    assert_eq!(
        document.certificate.optimization,
        fsl_replay::LongRunOptimization::Workload
    );
    assert!(matches!(
        long_run_document(&system, claim, &item, vec![], vec![], limits, &cancel, &fsl_replay_spine::route::route_exec(TestRoot::with_cancel(&cancel).bounds())),
        Err(ProbabilityDocumentError::Unsupported)
    ));
    let unweighted = growth(FAIR_GROWTH);
    let system = ModelSystem::new(unweighted.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let claim = unweighted.claim("Growth");
    let item = fsl_analyze::analyze::claim_identity(claim).unwrap();
    assert!(matches!(
        fsl_analyze::analyze::weighted_long_run_document(
            &system,
            claim,
            &item,
            vec![],
            vec![],
            limits,
            &cancel,
            &fsl_replay_spine::route::route_exec(TestRoot::with_cancel(&cancel).bounds()),
        ),
        Err(ProbabilityDocumentError::Unsupported)
    ));
}

/// The producer's octets read back as the checker's one record type, and
/// octets that are not one record are refused.
#[trace("FR-201-AC-48")]
#[test]
fn producer_octets_read_back_as_the_checkers_record() {
    let world = World::new(&prob_world::link(BOUNDED_FAIR));
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
    let claim = world.claim("Likely");
    let octets = derive(&system, claim, &Cancel::new()).unwrap();
    assert_eq!(octets.len(), 2);
    let cancel = Cancel::new();
    let limits = limits();
    let mut storage = 0;
    let record =
        read_record(&octets[0], limits, &cancel, &mut storage)
            .unwrap();
    // Re-reading the same octets yields an equal record, one type.
    let again =
        read_record(&octets[0], limits, &cancel, &mut storage)
            .unwrap();
    assert_eq!(record, again);
    assert_ne!(
        record,
        read_record(&octets[1], limits, &cancel, &mut storage)
            .unwrap()
    );
    for bad in [&b"[]"[..], b"{}", b"not json", &[0xff][..]] {
        assert!(matches!(
            read_record(bad, limits, &cancel, &mut storage),
            Err(ProbabilityDocumentError::MalformedMember("objective"))
        ));
    }
}

/// A fair profile's records cost the item what their derivation costs and
/// nothing more: the measure objective of a fair quantile retains the
/// storage of the same quantile without its fairness clause plus that of the
/// claim's fairness records, so no record is read back from its octets.
#[trace("FR-201-AC-48")]
#[test]
fn fair_records_charge_only_their_derivation() {
    let fair = "probabilistic FairQuantile using ev on M over (m: M::Msg) under every scheduler fair weak Msg::send_a on origin { quantile 0.8 of (steps from holds(true) until holds(m.delivered) within 4) <= 1 }\n";
    let unfair = fair.replace(" fair weak Msg::send_a", "");
    let limits = limits();
    let cancel = Cancel::new();
    let charged = |source: &str, records: bool| {
        let world = World::new(&prob_world::link(source));
        let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
        let claim = world.claim("FairQuantile");
        let root = TestRoot::with_cancel(&cancel);
        let exec = fsl_replay_spine::route::route_exec(root.bounds());
        let mut storage = 0;
        if records {
            fairness_records(&system, claim, limits, &cancel, &exec, &mut storage).unwrap();
        } else {
            measure_objective(
                &system,
                claim,
                MeasurePayoffKind::Satisfied,
                limits,
                &cancel,
                &exec,
                &mut storage,
            )
            .unwrap();
        }
        storage
    };
    let fair_storage = charged(fair, false);
    let plain_storage = charged(&unfair, false);
    let record_storage = charged(fair, true);
    assert_eq!(fair_storage, plain_storage + record_storage);
}
