// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own fairness records and long-run subject (FR-1051 P-3,
//! QSL-3501), checked against record octets written from FR-201's record
//! form for four fair profiles, then compared with the checker-path
//! document only here.
use crate::long_run_support::limits;
use crate::prob_world::{self, Model, Operation, World};
use crate::timed_world;
use filament_exact::{Cancel, CancelCause, Meter};
use fsl_analyze::analyze::{admit_fair_profile, fairness_records, long_run_subject};
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::{FairnessRecord, ProbabilityDocumentError};
use fsl_semantics::check::CheckedProbabilisticClaim;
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
    let operation = claim.fairness[0].operation();
    let key = system
        .declaration_key_with_work(&operation.declaring_type(), &mut |_| Ok::<(), ()>(()))
        .unwrap()
        .expect("a declared type");
    (key.package.clone(), key.node.clone())
}

fn derive(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    cancel: &Cancel,
) -> Result<Vec<Vec<u8>>, ProbabilityDocumentError> {
    let limits = limits();
    let mut meter = Meter::new(limits.accounting).with_cancel(cancel.clone());
    fairness_records(system, claim, limits, cancel, &mut meter, &mut 0)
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
        let system = ModelSystem::new(world.subject().simulation).unwrap();
        let claim = world.claim("Likely");
        let (package, node) = declaring(&system, claim);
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
            let parsed = quire_canonical::read(&text, u64::MAX).unwrap();
            quire_canonical::to_vec(&parsed, quire_canonical::Limits::new(u64::MAX)).unwrap()
        })
        .collect();
    let system = ModelSystem::new(world.subject().simulation).unwrap();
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
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let claim = world.claim("Fair");
    let (package, node) = declaring(&system, claim);
    assert_eq!(
        derive(&system, claim, &Cancel::new()).unwrap(),
        vec![record("strong", "whole", &package, &node, "send_a")]
    );
}

/// Timed expected-elapsed fair (FR-198-AC-6's `MeanLow`).
#[trace("FR-201-AC-48")]
#[test]
fn timed_expected_elapsed_fair_records() {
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
         probabilistic MeanLow using inf on M over (c: M::Call) under every scheduler fair strong Call::send on origin {{ expected elapsed until holds(c.late) >= 1 ms }}\n",
        timed_world::DENSE,
    );
    let world = timed_world::world(
        &serde_json::to_vec(&document).unwrap(),
        "profile ev = \"filament.temporal.timed/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &body,
    );
    let system = world.system();
    let claim = world
        .package
        .graph()
        .probabilistic_model()
        .claim("MeanLow")
        .expect("the claim checks");
    let (package, node) = declaring(&system, claim);
    assert_eq!(
        derive(&system, claim, &Cancel::new()).unwrap(),
        vec![record("strong", "whole", &package, &node, "send")]
    );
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
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let claim = world.claim("Growth");
    let (package, node) = declaring(&system, claim);
    let cancel = Cancel::new();
    let limits = limits();
    let mut meter = Meter::new(limits.accounting).with_cancel(cancel.clone());
    let subject = long_run_subject(&system, claim, limits, &cancel, &mut meter, &mut 0).unwrap();
    assert!(subject.binding.is_some());
    assert!(subject.workload.is_none());
    assert!(subject.weight.is_none());
    assert_eq!(
        subject.fairness,
        vec![record("weak", "whole", &package, &node, "grow")]
    );
}

/// A weighted claim reads its integer reward's unit; a fair weighted claim
/// over every scheduler is outside the long-run profiles; a non-long-run
/// form is refused; a tripped cancel stops the records.
#[test]
fn long_run_subject_refusals() {
    let cancel = Cancel::new();
    let limits = limits();
    let read = |world: &World, name: &str, cancel: &Cancel| {
        let system = ModelSystem::new(world.subject().simulation).unwrap();
        let mut meter = Meter::new(limits.accounting).with_cancel(cancel.clone());
        long_run_subject(
            &system,
            world.claim(name),
            limits,
            cancel,
            &mut meter,
            &mut 0,
        )
        .map(|subject| {
            (
                subject.workload.is_some(),
                subject.weight,
                subject.fairness.len(),
            )
        })
    };
    let weighted = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under Steady on origin { long_run_fraction holds(s.level = 99) weighted by cost >= rational(1,2) }",
    );
    assert_eq!(
        read(&weighted, "Growth", &cancel),
        Ok((true, Some(None), 0))
    );
    let fair_weighted = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under every scheduler fair weak Server::grow on origin { long_run_fraction holds(s.level = 99) weighted by cost >= rational(1,2) }",
    );
    assert_eq!(
        read(&fair_weighted, "Growth", &cancel),
        Err(ProbabilityDocumentError::Unsupported)
    );
    let reach = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under Steady on origin { probability >= rational(1,2) [ eventually holds(s.level = 99) ] }",
    );
    assert_eq!(
        read(&reach, "Growth", &cancel),
        Err(ProbabilityDocumentError::Unsupported)
    );
    let fair = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under every scheduler fair weak Server::grow on origin { long_run_fraction holds(s.level = 99) >= rational(1,2) }",
    );
    let stopped = Cancel::new();
    stopped.cancel(CancelCause::Deadline);
    assert_eq!(
        read(&fair, "Growth", &stopped),
        Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
    );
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
        assert_eq!(admit_fair_profile(world.claim(claim)), Ok(()), "{name}");
    }
    let unfair = BOUNDED_FAIR
        .replace(" fair weak Msg::send_a", "")
        .replace(" fair strong each Msg::send_b", "");
    let world = World::new(&prob_world::link(&unfair));
    assert_eq!(
        admit_fair_profile(world.claim("Likely")),
        Err(ProbabilityDocumentError::Unsupported),
        "no fairness clause"
    );
    let world = World::new(&prob_world::link(&CYCLIC_FAIR.replace(" fair strong Msg::send_a", "")));
    assert_eq!(
        admit_fair_profile(world.claim("Fair")),
        Err(ProbabilityDocumentError::Unsupported),
        "no fairness clause on an unbounded reach"
    );
    let world = growth(
        "probabilistic Growth using inf on M over (s: M::Server) under every scheduler fair weak Server::grow on origin { long_run_fraction holds(s.level = 99) >= rational(1,2) }",
    );
    assert_eq!(
        admit_fair_profile(world.claim("Growth")),
        Err(ProbabilityDocumentError::Unsupported),
        "the long-run form has its own subject"
    );
}

/// The producer's octets read back as the checker's one record type, and
/// octets that are not one record are refused.
#[trace("FR-201-AC-48")]
#[test]
fn producer_octets_read_back_as_the_checkers_record() {
    let world = World::new(&prob_world::link(BOUNDED_FAIR));
    let system = ModelSystem::new(world.subject().simulation).unwrap();
    let claim = world.claim("Likely");
    let octets = derive(&system, claim, &Cancel::new()).unwrap();
    assert_eq!(octets.len(), 2);
    let cancel = Cancel::new();
    let limits = limits();
    let mut meter = Meter::new(limits.accounting).with_cancel(cancel.clone());
    let mut storage = 0;
    let record =
        FairnessRecord::from_canonical_bytes(&octets[0], limits, &cancel, &mut meter, &mut storage)
            .unwrap();
    // Re-reading the same octets yields an equal record, one type.
    let again =
        FairnessRecord::from_canonical_bytes(&octets[0], limits, &cancel, &mut meter, &mut storage)
            .unwrap();
    assert_eq!(record, again);
    assert_ne!(
        record,
        FairnessRecord::from_canonical_bytes(&octets[1], limits, &cancel, &mut meter, &mut storage)
            .unwrap()
    );
    for bad in [&b"[]"[..], b"{}", b"not json", &[0xff][..]] {
        assert!(matches!(
            FairnessRecord::from_canonical_bytes(bad, limits, &cancel, &mut meter, &mut storage),
            Err(ProbabilityDocumentError::MalformedMember("objective"))
        ));
    }
}
