// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-393 "Validation": the rules on the `evidence` member of an item's
//! terminal record, an array for a proved single-existential item and a single
//! value for every other, refused before any replay.

use filament_checked::key::DeclarationKey;
use fsl_eval::model_subject::ModelInstance;
use fsl_replay::{
    read_item_evidence, GraphEvidence, ItemEvidenceSubject, ItemOutcome, ModelPath, ReplayRefusal,
    TrapClosure,
};
use ix_trace_rs::trace;
use serde_json::Value;

fn instance(key: &str) -> Vec<ModelInstance> {
    vec![ModelInstance {
        population: DeclarationKey::fixture("ix://test/items/Item"),
        key: key.to_owned(),
    }]
}

fn refusal(pointer: &str) -> ReplayRefusal {
    ReplayRefusal::ModelGraphEvidence {
        pointer: pointer.to_owned(),
    }
}

/// A stand-in single-value reader: `{"arm":"witness"|"trap","key":k}`.
fn read_one(bytes: &[u8]) -> Result<GraphEvidence, ReplayRefusal> {
    let value: Value = serde_json::from_slice(bytes).map_err(|_| refusal(""))?;
    let key = value["key"].as_str().ok_or_else(|| refusal("/key"))?;
    let over = instance(key);
    match value["arm"].as_str() {
        Some("witness") => Ok(GraphEvidence::Witness {
            paths: Vec::new(),
            over,
        }),
        Some("trap") => Ok(GraphEvidence::Trap {
            stem: ModelPath {
                initial: 0,
                steps: Vec::new(),
            },
            closure: TrapClosure::Product,
            over,
        }),
        _ => Err(refusal("/arm")),
    }
}

fn read(
    evidence: &str,
    single_existential: bool,
    outcome: ItemOutcome,
) -> Result<usize, ReplayRefusal> {
    let instances = [instance("p"), instance("q")];
    read_item_evidence(
        evidence.as_bytes(),
        &ItemEvidenceSubject {
            single_existential,
            outcome,
            instances: &instances,
        },
        &read_one,
    )
    .map(|values| values.len())
}

const P: &str = r#"{"arm":"witness","key":"p"}"#;
const Q: &str = r#"{"arm":"witness","key":"q"}"#;

/// FSpec FR-393-AC-7: the array of a proved single-existential item reads per
/// instance in order, and each shape the rule names refuses.
#[trace("FSpec-TC-335", "FSpec-FR-393-AC-7")]
#[test]
fn item_evidence_arrays_follow_the_validation_rules() {
    let proved = ItemOutcome::Proved;
    assert_eq!(read(&format!("[{P},{Q}]"), true, proved).ok(), Some(2));
    let trap = format!(r#"[{P},{{"arm":"trap","key":"q"}}]"#);
    let refused: [(&str, String, bool, ItemOutcome); 9] = [
        ("empty array", "[]".into(), true, proved),
        ("bare object", P.into(), true, proved),
        ("array of one", format!("[{P}]"), true, proved),
        ("wrong order", format!("[{Q},{P}]"), true, proved),
        ("repeated", format!("[{P},{P}]"), true, proved),
        ("trap arm", trap, true, proved),
        (
            "array on a refuted item",
            format!("[{P},{Q}]"),
            true,
            ItemOutcome::Refuted,
        ),
        (
            "array on an inconclusive item",
            format!("[{P},{Q}]"),
            true,
            ItemOutcome::Inconclusive,
        ),
        (
            "array on a non-hyper proved item",
            format!("[{P},{Q}]"),
            false,
            proved,
        ),
    ];
    for (name, document, hyper, outcome) in refused {
        assert!(
            matches!(
                read(&document, hyper, outcome),
                Err(ReplayRefusal::ModelGraphEvidence { .. })
            ),
            "{name}"
        );
    }
    assert_eq!(read(P, false, proved).ok(), Some(1));
}

/// A refusal inside an element names the element's member.
#[trace("FSpec-TC-335", "FSpec-FR-393-AC-7")]
#[test]
fn an_element_refusal_names_its_index() {
    let bad = r#"{"arm":"witness"}"#;
    match read(&format!("[{P},{bad}]"), true, ItemOutcome::Proved) {
        Err(ReplayRefusal::ModelGraphEvidence { pointer }) => {
            assert_eq!(pointer, "/evidence/1/key");
        }
        other => panic!("{other:?}"),
    }
}

/// FSpec FR-393-AC-7: the reader accepts a closure that borrows a local, so
/// the reader's lifetime is not fixed to `'static`.
#[trace("FSpec-TC-335", "FSpec-FR-393-AC-7")]
#[test]
fn item_evidence_reader_accepts_a_borrowing_closure() {
    let calls = std::cell::Cell::new(0_usize);
    let counting = |bytes: &[u8]| {
        calls.set(calls.get() + 1);
        read_one(bytes)
    };
    let instances = [instance("p")];
    let values = read_item_evidence(
        P.as_bytes(),
        &ItemEvidenceSubject {
            single_existential: false,
            outcome: ItemOutcome::Proved,
            instances: &instances,
        },
        &counting,
    )
    .expect("a single value reads");
    assert_eq!((values.len(), calls.get()), (1, 1));
}
