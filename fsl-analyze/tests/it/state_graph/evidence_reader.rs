// SPDX-License-Identifier: AGPL-3.0-or-later
//! The replay boundary reads the written FSpec FR-393 `graph-evidence` document
//! and refuses a document that breaks a rule of its "Validation" section before
//! any replay runs.

use super::replay_contracts::{evidence, returned};
use super::*;
use fsl_replay::ReplayRefusal;
use serde_json::{json, Value};

/// The document of the returned witnesses of `ReachesTwo`, and the claim's world.
fn written() -> (World, Value) {
    let (world, over, paths) = returned(&[vec![0], vec![1]], false);
    let bytes = crate::fixture_ids::evidence_document(
        &world.package,
        world.subject(&["a"], UNLIMITED).simulation,
        world.claim("ReachesTwo"),
        &evidence(&paths, &over),
    );
    (
        world,
        serde_json::from_slice(&bytes).expect("a JSON document"),
    )
}

fn canonical(value: &Value) -> Vec<u8> {
    filament_canonical::to_vec(value, filament_canonical::Limits::new(u64::MAX)).expect("canonical")
}

fn read(
    world: &World,
    document: Vec<u8>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<GraphReplaySettlement, ReplayRefusal> {
    world
        .replay_document(
            world.claim("ReachesTwo"),
            document,
            &["a"],
            ReplayLimits::default(),
            output_owner,
        )
        .map(|replayed| replayed.settlement)
}

/// FSpec FR-393-AC-1: the written document reads back, byte for byte, into the
/// evidence that replays.
#[trace("FSpec-FR-393-AC-1", "FR-170-AC-1")]
#[test]
fn the_written_witness_document_reads_back_and_replays() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let (world, document) = written();
    assert!(matches!(
        &(read(&world, canonical(&document), &mut graph_output_owner)
            .expect("the written document reads")),
        GraphReplaySettlement::Reproduced
    ));
}

/// FSpec FR-393 "Validation" (AC-3, AC-5, AC-6, AC-8): each rule a document
/// can break refuses at the named member, as a reader refusal and not a replay
/// disagreement.
#[trace("FSpec-FR-393-AC-3", "FSpec-FR-393-AC-6", "FSpec-FR-393-AC-8")]
#[test]
fn a_document_that_breaks_a_validation_rule_is_refused_before_replay() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let (world, document) = written();
    type Edit = fn(&mut Value);
    let cases: [(&str, Edit, &str); 9] = [
        (
            "null parameter",
            |d| d["instance"]["parameter"] = Value::Null,
            "/instance",
        ),
        (
            "null key",
            |d| d["instance"]["key"] = Value::Null,
            "/instance",
        ),
        (
            "other parameter",
            |d| d["instance"]["parameter"] = json!("zz"),
            "/instance/parameter",
        ),
        (
            "unknown key",
            |d| d["instance"]["key"]["identity"] = json!("999"),
            "/instance/key",
        ),
        (
            "one path short",
            |d| {
                d["paths"].as_array_mut().expect("paths").pop();
            },
            "/paths",
        ),
        (
            "initial beyond",
            |d| d["paths"][0]["path"]["initial"] = json!("99"),
            "/paths/0/path/initial",
        ),
        (
            "paths out of order",
            |d| d["paths"].as_array_mut().expect("paths").reverse(),
            "/paths/0/path/initial",
        ),
        (
            "loop entry on a path",
            |d| d["paths"][0]["loop_entry"] = json!("0"),
            "/paths/0/loop_entry",
        ),
        (
            "stem on a witness",
            |d| d["stem"] = d["paths"][0]["path"].clone(),
            "/stem",
        ),
    ];
    for (name, edit, pointer) in cases {
        let mut broken = document.clone();
        edit(&mut broken);
        match read(&world, canonical(&broken), &mut graph_output_owner) {
            Err(ReplayRefusal::ModelGraphEvidence { pointer: found }) => {
                assert!(found.starts_with(pointer), "{name}: {found}");
            }
            other => panic!("{name}: expected a reader refusal, got {other:?}"),
        }
    }
}

/// FSpec FR-393-AC-1: a document that is not the RFC 8785 encoding of its value
/// is no document.
#[trace("FSpec-FR-393-AC-1")]
#[test]
fn a_document_that_is_not_canonical_is_refused() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let (world, document) = written();
    let spaced = serde_json::to_vec_pretty(&document).expect("pretty");
    assert!(matches!(
        read(&world, spaced, &mut graph_output_owner),
        Err(ReplayRefusal::ModelGraphEvidence { .. })
    ));
}

/// FR-170-AC-11, FSpec FR-393-AC-4: the replay reads the subject part of a
/// single-existential envelope for the kind it resolved and the subject it
/// rebuilt, and only then reads the evidence.
#[trace("FR-170-AC-11", "FSpec-FR-393-AC-4")]
#[test]
fn a_single_existential_envelope_is_checked_for_its_kind_and_subject() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    use fsl_route::deadlock::ObligationKind;
    let world = crate::graph_world::temporal_config_world();
    let occurrence = world
        .package
        .graph()
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == "HyperProgress")
        .and_then(|clause| clause.assembled_occurrence())
        .expect("the clause has an occurrence")
        .clone();
    let mut replay = |kind: ObligationKind, identity: &[&str]| {
        world.replay_envelope(
            &occurrence,
            kind,
            identity,
            b"{}".to_vec(),
            &["a"],
            ReplayLimits::default(),
            &mut graph_output_owner,
        )
    };
    let member = |result: Result<_, ReplayRefusal>| match result {
        Err(ReplayRefusal::ModelGraphMismatch { member }) => member,
        Err(ReplayRefusal::ModelGraphEvidence { .. }) => "evidence",
        other => panic!("unexpected {other:?}"),
    };
    // The kind of a state-graph claim names no single-existential clause.
    assert_eq!(
        member(replay(
            ObligationKind::StateGraphAuthored(occurrence.clone()),
            &["a"]
        )),
        "obligation_identity"
    );
    // Another subject.
    assert_eq!(
        member(replay(
            ObligationKind::Authored(occurrence.clone()),
            &["a", "b"]
        )),
        "obligation_identity"
    );
    // The right kind and subject reach the evidence reader.
    assert_eq!(
        member(replay(ObligationKind::Authored(occurrence.clone()), &["a"])),
        "evidence"
    );
}

/// FSpec FR-393 "Validation" (AC-3, AC-5, AC-6, AC-8), the members the first
/// table leaves out: each is refused as a reader refusal before any replay.
#[trace("FSpec-FR-393-AC-3", "FSpec-FR-393-AC-6", "FSpec-FR-393-AC-8")]
#[test]
fn the_remaining_validation_rules_refuse_before_replay() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let (world, document) = written();
    type Edit = fn(&mut Value);
    let cases: [(&str, Edit, &str); 7] = [
        ("unknown arm", |d| d["arm"] = json!("zz"), "/arm"),
        (
            "missing instance",
            |d| {
                d.as_object_mut().expect("object").remove("instance");
            },
            "",
        ),
        ("unknown member", |d| d["extra"] = json!("1"), ""),
        (
            "undefined member on a witness",
            |d| {
                d["undefined"] = json!({"cause": "x", "where": {}});
            },
            "/undefined",
        ),
        (
            "stem on a witness holding paths",
            |d| d["stem"] = json!({"initial": "0", "steps": []}),
            "/stem",
        ),
        (
            "non-canonical initial index",
            |d| d["paths"][0]["path"]["initial"] = json!("00"),
            "/paths/0/path/initial",
        ),
        (
            "a delay on a step of an untimed subject",
            |d| {
                let paths = d["paths"].as_array_mut().expect("paths");
                let step = paths
                    .iter_mut()
                    .find_map(|path| path["path"]["steps"].get_mut(0))
                    .expect("a path with a step");
                step["delay"] = json!({"numerator": "1", "denominator": "1"});
            },
            "/delay",
        ),
    ];
    for (name, edit, pointer) in cases {
        let mut broken = document.clone();
        edit(&mut broken);
        match read(&world, canonical(&broken), &mut graph_output_owner) {
            Err(ReplayRefusal::ModelGraphEvidence { pointer: found }) => {
                assert!(found.contains(pointer), "{name}: {found}");
            }
            other => panic!("{name}: expected a reader refusal, got {other:?}"),
        }
    }
}

/// FSpec FR-393-AC-1, FR-170-AC-3: a path pair (`unique path`, the arm with two
/// sequences and the predicate letters `X` and `Y`) reads back from its written
/// document and replays.
#[trace("FSpec-FR-393-AC-1", "FR-170-AC-3")]
#[test]
fn a_written_path_pair_reads_back_and_replays() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = crate::graph_world::job_world(false, false);
    let mut result = run(
        world.request(&["j"], vec![world.item("InOneWay")], no_samples()),
        &mut graph_output_owner,
    );
    let [instance] = result.items[0].as_slice() else {
        panic!("one job instance")
    };
    let StateGraphOutcome::PathPair {
        stem,
        first,
        second,
    } = &instance.outcome
    else {
        panic!("InOneWay returns a path pair")
    };
    let over = ModelInstance {
        population: world.subject(&["j"], UNLIMITED).simulation.universes[0]
            .population
            .clone(),
        key: "j".to_owned(),
    };
    let replayed = world
        .replay_evidence(
            world.claim("InOneWay"),
            GraphEvidence::PathPair {
                stem: stem.clone(),
                first: first.clone(),
                second: second.clone(),
                over: vec![over],
            },
            &["j"],
            ReplayLimits::default(),
            &mut graph_output_owner,
        )
        .expect("the written path pair is read");
    assert!(matches!(
        &(replayed.settlement),
        GraphReplaySettlement::Reproduced
    ));
}

/// FR-170-AC-11, FSpec FR-393-AC-4: a state-graph envelope that names a
/// single-existential kind, and a claim other than the one the document
/// serves, are refused before the evidence is read.
#[trace("FR-170-AC-11", "FSpec-FR-393-AC-4")]
#[test]
fn a_state_graph_envelope_with_another_kind_or_claim_is_refused() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    use fsl_route::deadlock::ObligationKind;
    let world = crate::graph_world::temporal_config_world();
    let occurrence = world
        .claim("ReachesTwo")
        .occurrence()
        .expect("a checked claim has an occurrence")
        .clone();
    let hyper = world
        .package
        .graph()
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == "HyperProgress")
        .and_then(|clause| clause.assembled_occurrence())
        .expect("the clause has an occurrence")
        .clone();
    let member = |result: Result<_, ReplayRefusal>| match result {
        Err(ReplayRefusal::ModelGraphMismatch { member }) => member,
        other => panic!("unexpected {other:?}"),
    };
    // The single-existential kind on a state-graph claim's occurrence.
    assert_eq!(
        member(world.replay_envelope(
            &occurrence,
            ObligationKind::Authored(occurrence.clone()),
            &["a"],
            b"{}".to_vec(),
            &["a"],
            ReplayLimits::default(),
            &mut graph_output_owner,
        )),
        "obligation_identity"
    );
    // The state-graph kind naming another claim than the envelope's.
    assert_eq!(
        member(world.replay_envelope(
            &occurrence,
            ObligationKind::StateGraphAuthored(hyper),
            &["a"],
            b"{}".to_vec(),
            &["a"],
            ReplayLimits::default(),
            &mut graph_output_owner,
        )),
        "obligation_identity"
    );
}
