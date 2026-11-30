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
    (world, serde_json::from_slice(&bytes).expect("a JSON document"))
}

fn canonical(value: &Value) -> Vec<u8> {
    quire_canonical::to_vec(value, quire_canonical::Limits::new(u64::MAX)).expect("canonical")
}

fn read(world: &World, document: Vec<u8>) -> Result<GraphReplaySettlement, ReplayRefusal> {
    world
        .replay_document(
            world.claim("ReachesTwo"),
            document,
            &["a"],
            ReplayLimits::default(),
        )
        .map(|replayed| replayed.settlement)
}

/// FSpec FR-393-AC-1: the written document reads back, byte for byte, into the
/// evidence that replays.
#[trace("FSpec-FR-393-AC-1", "FR-170-AC-1")]
#[test]
fn the_written_witness_document_reads_back_and_replays() {
    let (world, document) = written();
    assert_eq!(
        read(&world, canonical(&document)).expect("the written document reads"),
        GraphReplaySettlement::Reproduced
    );
}

/// FSpec FR-393 "Validation" (AC-3, AC-5, AC-6, AC-8): each rule a document
/// can break refuses at the named member, as a reader refusal and not a replay
/// disagreement.
#[trace("FSpec-FR-393-AC-3", "FSpec-FR-393-AC-6", "FSpec-FR-393-AC-8")]
#[test]
fn a_document_that_breaks_a_validation_rule_is_refused_before_replay() {
    let (world, document) = written();
    type Edit = fn(&mut Value);
    let cases: [(&str, Edit, &str); 9] = [
        ("null parameter", |d| d["instance"]["parameter"] = Value::Null, "/instance"),
        ("null key", |d| d["instance"]["key"] = Value::Null, "/instance"),
        ("other parameter", |d| d["instance"]["parameter"] = json!("zz"), "/instance/parameter"),
        ("unknown key", |d| d["instance"]["key"]["identity"] = json!("999"), "/instance/key"),
        ("one path short", |d| { d["paths"].as_array_mut().expect("paths").pop(); }, "/paths"),
        ("initial beyond", |d| d["paths"][0]["path"]["initial"] = json!("99"), "/paths/0/path/initial"),
        ("paths out of order", |d| d["paths"].as_array_mut().expect("paths").reverse(), "/paths/0/path/initial"),
        ("loop entry on a path", |d| d["paths"][0]["loop_entry"] = json!("0"), "/paths/0/loop_entry"),
        ("stem on a witness", |d| d["stem"] = d["paths"][0]["path"].clone(), "/stem"),
    ];
    for (name, edit, pointer) in cases {
        let mut broken = document.clone();
        edit(&mut broken);
        match read(&world, canonical(&broken)) {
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
    let (world, document) = written();
    let spaced = serde_json::to_vec_pretty(&document).expect("pretty");
    assert!(matches!(
        read(&world, spaced),
        Err(ReplayRefusal::ModelGraphEvidence { .. })
    ));
}
