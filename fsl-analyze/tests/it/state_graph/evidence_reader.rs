// SPDX-License-Identifier: AGPL-3.0-or-later
//! The replay boundary reads the written FSpec FR-393 `graph-evidence` document
//! and refuses a document that breaks a rule of its "Validation" section before
//! any replay runs.

use super::replay_contracts::{evidence, returned};
use super::*;
use filament_semantic_value::catalog::Category;
use fsl_replay::ReplayRefusal;
use serde_json::{json, Value};

#[path = "evidence_reader/hp5_alias.rs"]
mod hp5_alias;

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
        .checked()
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == "HyperProgress")
        .and_then(|clause| clause.occurrence())
        .expect("the clause has an occurrence")
        .clone();
    let mut replay = |kind: ObligationKind, identity: &[&str]| {
        world.replay_envelope(
            &occurrence,
            kind,
            identity,
            b"{}".to_vec(),
            &["a"],
            crate::graph_world::GraphReplayControls {
                limits: ReplayLimits::default(),
                output_owner: &mut graph_output_owner,
            },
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

/// Version 0 advances to 1, then 2 and back to 0. A guard can make 1 terminal.
fn event_position_world(target: u8, horizon: u8, guard: &str) -> World {
    use crate::graph_world::CONFIG_CONTRACT;

    event_position_case(
        config_version(),
        &format!("{guard}{CONFIG_CONTRACT}"),
        target,
        horizon,
        &[&[("a", &[("versionNumber", 0)])]],
    )
}

fn event_position_case(
    model: Model,
    contracts: &str,
    target: u8,
    horizon: u8,
    starts: &[&[crate::graph_world::Object<'_>]],
) -> World {
    World::with_profiles(
        model,
        "profile t = \"filament.temporal.event-position.false-extension/v1\";\n",
        &format!(
            "{contracts}hyper HyperProgress using t over behaviours (c: Config::ConfigVersion) \
             exists trace a of Config {{ eventually [0, {horizon}] holds(c.versionNumber @ a = {target}) }}\n"
        ),
        starts,
    )
}

/// Take the analyzer's complete evidence document for the sole instance.
fn analyzed_arm(world: &World, expected: &str, deadlock_freedom: &str) -> Value {
    use crate::analyze_cli_support::{analyze, label, request_over, Workspace};

    let ws = Workspace::new("hp5-closed-replay");
    let run = analyze(&request_over(
        &ws,
        std::str::from_utf8(world.source_bytes()).expect("UTF-8 source"),
        world.document_bytes(),
        &world
            .snapshot_bytes()
            .map(|(_, bytes)| bytes.clone())
            .collect::<Vec<_>>(),
        json!({
            "program": {"source": {"file": "program.fsl", "authority": "agent-ix",
                "identity": "graph", "document": "graph.native", "formal_revision": 1}},
            "items": [{"claim": "HyperProgress", "temporal": {"witness_samples": 0}}]
        }),
    ));
    let item = run.item(0);
    assert_eq!(item["claim_name"], "HyperProgress");
    // A disabled final transition closes the hyper witness while refuting
    // the separate deadlock-freedom item. The exit covers both items.
    let derived = run.item(1);
    assert_eq!(
        derived["request"]["temporal"]["item_kind"],
        "deadlock-freedom"
    );
    assert_eq!(label(&derived), deadlock_freedom, "{derived}");
    let exit = if expected == "trap" || deadlock_freedom == "refuted" {
        10
    } else {
        0
    };
    assert_eq!(run.exit, exit, "{}", run.document());
    let arm = if expected == "witness" {
        assert_eq!(label(&item), "proved", "{item}");
        let evidence = &item["record"]["evidence"];
        assert_eq!(evidence.as_array().map(Vec::len), Some(1), "{item}");
        &evidence[0]
    } else {
        assert_eq!(label(&item), "refuted", "{item}");
        &item["counterexample"]
    };
    assert_eq!(arm["arm"], expected, "{item}");
    arm.clone()
}

fn replay_arm(world: &World, arm: &Value) -> Result<GraphReplaySettlement, ReplayRefusal> {
    use fsl_route::deadlock::ObligationKind;
    let occurrence = world.package.checked().hyper_clauses()[0]
        .occurrence()
        .expect("HyperProgress occurrence");
    let limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    world
        .replay_envelope(
            occurrence,
            ObligationKind::Authored(occurrence.clone()),
            &["a"],
            canonical(arm),
            &["a"],
            crate::graph_world::GraphReplayControls {
                limits: ReplayLimits::default(),
                output_owner: &mut crate::analyze_cli_support::output_admission_for_limits(&limits),
            },
        )
        .map(|replay| replay.settlement)
}

/// FSpec main FR-393-AC-9 and FR-394-AC-10 specify an explored finite
/// path with no loop and standalone replay of all three positions.
#[trace("FR-170-AC-12")]
#[test]
fn an_event_position_single_existential_analyzer_witness_replays_standalone() {
    let world = event_position_world(2, 2, "");
    let mut witness = analyzed_arm(&world, "witness", "proved");
    assert_eq!(
        witness["paths"].as_array().map(Vec::len),
        Some(1),
        "{witness}"
    );
    let path = &witness["paths"][0];
    assert_eq!(path["source"], json!({"type":"explored"}));
    assert_eq!(path["path"]["initial"], "0");
    assert_eq!(
        path["path"]["steps"].as_array().map(Vec::len),
        Some(2),
        "{path}"
    );
    assert!(path.get("loop_entry").is_none(), "{path}");
    let replay = replay_arm(&world, &witness)
        .expect("the standalone checker reads the analyzer's closed witness");
    assert!(
        matches!(replay, GraphReplaySettlement::Reproduced),
        "{replay:?}"
    );

    for source in [
        json!({"type": "sampled", "seed": "1", "trace_index": "0"}),
        json!({"type": "unrolled", "depth": "2"}),
    ] {
        let mut altered = witness.clone();
        altered["paths"][0]["source"] = source;
        let error = replay_arm(&world, &altered).expect_err("a closed witness must be explored");
        assert!(
            matches!(&error, ReplayRefusal::ModelGraphEvidence { pointer } if pointer == "/paths/0/source/type"),
            "{altered}: {error:?}"
        );
    }

    witness["paths"][0]["loop_entry"] = json!("0");
    let error = replay_arm(&world, &witness).expect_err("a closed path has no loop");
    assert!(
        matches!(error, ReplayRefusal::ModelGraphEvidence {ref pointer} if pointer == "/paths/0/loop_entry"),
        "{error:?}"
    );
}

fn assert_verdicts(replay: GraphReplaySettlement, expected: (Category, Category)) {
    let GraphReplaySettlement::Inconclusive(fsl_replay::DisagreementCause::Verdicts {
        proved,
        replayed,
    }) = replay
    else {
        panic!("expected a verdict disagreement: {replay:?}");
    };
    assert_eq!((proved.category(), replayed.category()), expected);
}

/// FSpec main FR-393-AC-9 and FR-394-AC-10 give the trap an empty stem.
/// Replay must search from that initial state under the requested body.
#[trace("FR-170-AC-12")]
#[test]
fn an_event_position_witness_and_trap_depend_on_the_replayed_body() {
    let possible = event_position_world(2, 2, "");
    let impossible = event_position_world(3, 2, "");
    let witness = analyzed_arm(&possible, "witness", "proved");
    let trap = analyzed_arm(&impossible, "trap", "proved");
    assert_eq!(trap["stem"]["initial"], "0");
    assert_eq!(trap["stem"]["steps"], json!([]));
    let replay = replay_arm(&impossible, &trap).expect("the trap is re-explored");
    assert!(
        matches!(replay, GraphReplaySettlement::Reproduced),
        "{replay:?}"
    );

    // Same instance and transitions. Only the body differs.
    for (world, arm, expected) in [
        (
            &impossible,
            &witness,
            (Category::Success, Category::Violation),
        ),
        (&possible, &trap, (Category::Violation, Category::Success)),
    ] {
        let replay = replay_arm(world, arm).expect("well-formed evidence for the same model");
        assert_verdicts(replay, expected);
    }
}

/// Initial 0 walks 0,1 and initial 1 walks 1,2.
fn two_initials(target: u8) -> World {
    event_position_case(
        config_version(),
        crate::graph_world::CONFIG_CONTRACT,
        target,
        1,
        &[
            &[("a", &[("versionNumber", 0)])],
            &[("a", &[("versionNumber", 1)])],
        ],
    )
}

#[trace("FR-170-AC-12")]
#[test]
fn an_event_position_trap_rechecks_only_the_named_initial() {
    let world = two_initials(0);
    let mut trap = analyzed_arm(&world, "trap", "proved");
    assert_eq!(trap["stem"]["initial"], "1");
    let replay = replay_arm(&world, &trap).expect("the second initial never visits 0");
    assert!(
        matches!(replay, GraphReplaySettlement::Reproduced),
        "{replay:?}"
    );

    trap["stem"]["initial"] = json!("0");
    let replay = replay_arm(&world, &trap).expect("the first initial already satisfies the body");
    assert_verdicts(replay, (Category::Violation, Category::Success));
}

#[trace("FR-170-AC-12")]
#[test]
fn an_event_position_false_first_path_cannot_hide_a_bad_second_path() {
    let mut witness = analyzed_arm(&two_initials(1), "witness", "proved");
    let paths = witness["paths"].as_array().expect("witness paths");
    assert_eq!(paths.len(), 2);
    assert_eq!(paths[0]["path"]["initial"], "0");
    assert_eq!(paths[1]["path"]["initial"], "1");

    // Both paths visit 1, but only the second visits 2.
    let world = two_initials(2);
    let replay = replay_arm(&world, &witness).expect("both paths execute");
    assert_verdicts(replay, (Category::Success, Category::Violation));

    let first_post = paths[0]["path"]["steps"][0]["post_state"].clone();
    assert_ne!(first_post, paths[1]["path"]["steps"][0]["post_state"]);
    witness["paths"][1]["path"]["steps"][0]["post_state"] = first_post;
    let error = replay_arm(&world, &witness).expect_err("the second path must advance from 1 to 2");
    assert!(
        matches!(&error, ReplayRefusal::ModelTrace(reason)
            if matches!(**reason, fsl_replay::ModelTraceRefusal::PostState { step: 0, .. })),
        "{error:?}"
    );
}

#[trace("FR-170-AC-12")]
#[test]
fn an_event_position_trap_checks_both_histories_that_return_to_zero() {
    // One operation gives 0,1,0 and the other starts 0,2,0. Both histories
    // end at the same state. Only their middle positions distinguish them.
    let branching = |target| {
        let mut model = config_version();
        model.operations.push(Operation {
            name: "alternate",
            modifies: &["versionNumber"],
        });
        event_position_case(
            model,
            "post Advance using v on Config::ConfigVersion::attemptUpdate { \
             (pre(self.versionNumber) = 0 and self.versionNumber = 1) or \
             (pre(self.versionNumber) > 0 and self.versionNumber = 0) }\n\
             pre AtZero using v on Config::ConfigVersion::alternate { self.versionNumber = 0 }\n\
             post Jump using v on Config::ConfigVersion::alternate { self.versionNumber = 2 }\n",
            target,
            2,
            &[&[("a", &[("versionNumber", 0)])]],
        )
    };
    let exhausted = branching(3);
    let trap = analyzed_arm(&exhausted, "trap", "proved");
    let replay = replay_arm(&exhausted, &trap).expect("neither history visits 3");
    assert!(
        matches!(replay, GraphReplaySettlement::Reproduced),
        "{replay:?}"
    );
    // Whichever child comes first, one of these searches must visit its sibling.
    for target in [1, 2] {
        let replay = replay_arm(&branching(target), &trap).expect("both histories are reachable");
        assert_verdicts(replay, (Category::Violation, Category::Success));
    }
}

#[trace("FR-170-AC-12", "FR-170-AC-4")]
#[test]
fn an_event_position_witness_ends_at_a_terminal_or_the_horizon() {
    use fsl_replay::ModelTraceRefusal;
    let terminal = event_position_world(
        1,
        2,
        "pre Once using v on Config::ConfigVersion::attemptUpdate { self.versionNumber = 0 }\n",
    );
    let short = analyzed_arm(&terminal, "witness", "refuted");
    assert_eq!(
        short["paths"][0]["path"]["steps"].as_array().map(Vec::len),
        Some(1)
    );
    let replay = replay_arm(&terminal, &short).expect("the first successor is terminal");
    assert!(
        matches!(replay, GraphReplaySettlement::Reproduced),
        "{replay:?}"
    );

    let open = event_position_world(1, 2, "");
    let full = analyzed_arm(&open, "witness", "proved");
    assert_eq!(
        full["paths"][0]["path"]["steps"].as_array().map(Vec::len),
        Some(2)
    );
    // Both paths reach version 1. The same short path now ends too early,
    // and the full path takes one real step beyond the shorter horizon.
    for (world, path) in [(&open, &short), (&event_position_world(1, 1, ""), &full)] {
        let error = replay_arm(world, path).expect_err("the witness does not end at closure");
        assert!(
            matches!(&error, ReplayRefusal::ModelTrace(reason) if matches!(**reason, ModelTraceRefusal::HyperShape {..})),
            "{error:?}"
        );
    }
    let error = replay_arm(&terminal, &full).expect_err("the second step is disabled");
    assert!(
        matches!(&error, ReplayRefusal::ModelTrace(reason) if matches!(**reason, ModelTraceRefusal::NotEnabled {step:1,..})),
        "{error:?}"
    );
}

#[trace("FR-170-AC-12")]
#[test]
fn an_event_position_witness_must_reach_each_recorded_post_state() {
    let world = event_position_world(2, 2, "");
    let mut witness = analyzed_arm(&world, "witness", "proved");
    let steps = &mut witness["paths"][0]["path"]["steps"];
    steps[0]["post_state"] = steps[1]["post_state"].clone();
    let error = replay_arm(&world, &witness).expect_err("version 0 cannot advance directly to 2");
    assert!(
        matches!(&error, ReplayRefusal::ModelTrace(reason) if matches!(**reason, fsl_replay::ModelTraceRefusal::PostState {step:0,..})),
        "{error:?}"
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
        .checked()
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == "HyperProgress")
        .and_then(|clause| clause.occurrence())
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
            crate::graph_world::GraphReplayControls {
                limits: ReplayLimits::default(),
                output_owner: &mut graph_output_owner,
            },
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
            crate::graph_world::GraphReplayControls {
                limits: ReplayLimits::default(),
                output_owner: &mut graph_output_owner,
            },
        )),
        "obligation_identity"
    );
}
