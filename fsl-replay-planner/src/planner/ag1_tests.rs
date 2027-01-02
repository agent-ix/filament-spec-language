// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec TC-2125 over the hand-built `Producer`/`Consumer` composition and
//! FSpec TC-2123's AG-1 rules that the planner decides: the `documents`
//! member, `assumptions_used`, the peer-slot discharge, the discharge
//! record's run members, `conditional_on`, the certification cap, the scope
//! answer and the restricted fairness implication.

use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::super::composition_tests::{
    declaration, positive_pool, request, COMPONENT_CONSUMER, COMPONENT_PRODUCER, ENVIRONMENT,
    LIVENESS,
};
use super::super::declaration::SlotRole;
use super::super::key::SlotKey;
use super::super::settle::PlannerValue;
use super::super::tests::{invalid, refusal, settled};
use super::*;
use fsl_replay_base::proof_result::Certification;

const START: &str = "sha256:606aa978b9566b0a288eb293632dc485ac8e6838adc1eba402078fe762df7215";

/// The `documents` member a request over `declaration` needs: one entry per
/// reference its component subjects name, each with a digest of the
/// reference's own bytes, in canonical order.
pub(in crate::planner) fn documents_for(declaration: &PlannerDeclaration) -> Value {
    let mut entries: Vec<(Vec<u8>, Value)> = Vec::new();
    for derived in &declaration.slots {
        let Some(temporal) = component_key(derived).and_then(|key| key.temporal.as_ref()) else {
            continue;
        };
        for reference in subject_references(&temporal.subject) {
            let bytes = canonical_bytes(&reference).expect("canonical");
            if !entries.iter().any(|(held, _)| *held == bytes) {
                let digest = content_digest(&bytes);
                entries.push((bytes, json!({"reference": reference, "digest": digest})));
            }
        }
    }
    entries.sort_by(|left, right| left.0.cmp(&right.0));
    Value::Array(entries.into_iter().map(|(_, entry)| entry).collect())
}

fn start_subject() -> String {
    super::super::json::canonical_text(&json!({
        "initial_states": [{"authority": "test", "identity": "start"}],
        "proof_bounds": [], "universes": [{"authority": "test", "identity": "start"}]}))
}

/// The positive pool over the shared subject `start`.
fn start_pool() -> Vec<super::super::key::ItemKey> {
    let mut pool = positive_pool();
    for key in &mut pool {
        if let Some(temporal) = &mut key.temporal {
            temporal.subject = start_subject();
        }
    }
    pool
}

/// The positive request over the shared subject `start` with the consumer
/// slot's key assuming the producer.
fn assumed() -> (PlannerDeclaration, Value) {
    let mut declaration = with_start(declaration());
    let peer = declaration.slots[LIVENESS]
        .peer_occurrence
        .clone()
        .expect("peer");
    if let SlotKey::Item(key) = &mut declaration.slots[COMPONENT_PRODUCER].key {
        key.claim = peer;
    }
    if let SlotKey::Item(key) = &mut declaration.slots[COMPONENT_CONSUMER].key {
        key.assumptions = vec![0];
    }
    let mut request = request(&declaration, &start_pool());
    request["documents"] = documents_for(&declaration);
    (declaration, request)
}

/// `declaration` with the component subjects naming the snapshot `start`.
fn with_start(mut declaration: PlannerDeclaration) -> PlannerDeclaration {
    let text = start_subject();
    for derived in &mut declaration.slots {
        if let SlotKey::Item(key) = &mut derived.key {
            if let Some(temporal) = &mut key.temporal {
                temporal.subject = text.clone();
            }
        }
        if derived.premise_subject.is_some() {
            derived.premise_subject = Some(text.clone());
        }
    }
    declaration
}

#[trace("FSpec-TC-2125", "FSpec-FR-176-AC-10")]
#[test]
fn a_content_digest_is_sha256_with_64_lowercase_hex_digits() {
    let digest = content_digest(b"abc");
    assert_eq!(
        digest,
        "sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert!(is_content_digest(&digest));
    assert!(!is_content_digest(
        &digest.to_uppercase().replacen("SHA256", "sha256", 1)
    ));
    assert!(!is_content_digest(&digest[..digest.len() - 1]));
}

#[trace("FSpec-TC-2125", "FSpec-FR-492-AC-23")]
#[test]
fn a_component_result_fills_its_slot_by_weakening_and_records_the_used_set() {
    let (declaration, mut request) = assumed();
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Proved);
    let wire = result.to_wire().expect("wire");
    assert_eq!(
        wire["slots"][COMPONENT_CONSUMER]["assumptions_used"],
        json!([])
    );
    let entry = &wire["discharge"]["discharges"][COMPONENT_CONSUMER];
    assert_eq!(entry["assumptions"], json!([0]));
    assert_eq!(entry["assumptions_used"], json!([]));

    request["slots"][COMPONENT_CONSUMER]["result"]["assumptions_used"] = json!([0]);
    let wire = settled(&declaration, &request).to_wire().expect("wire");
    assert_eq!(wire["value"], "proved");
    assert_eq!(
        wire["slots"][COMPONENT_CONSUMER]["assumptions_used"],
        json!([0])
    );

    let pointer = format!("/slots/{COMPONENT_CONSUMER}/result/assumptions_used");
    for used in [json!([2]), json!([0, 0]), json!([1, 0])] {
        let mut offered = request.clone();
        offered["slots"][COMPONENT_CONSUMER]["result"]["assumptions_used"] = used;
        assert_eq!(refusal(&declaration, &offered), invalid(&pointer));
    }
    let mut producer = request.clone();
    producer["slots"][COMPONENT_PRODUCER]["result"]["assumptions_used"] = json!([0]);
    let pointer = format!("/slots/{COMPONENT_PRODUCER}/result/assumptions_used");
    assert_eq!(refusal(&declaration, &producer), invalid(&pointer));
}

#[trace("FSpec-TC-2125", "FSpec-FR-492-AC-24")]
#[test]
fn the_documents_member_is_required_ordered_digested_and_complete() {
    let declaration = with_start(declaration());
    let mut request = request(&declaration, &start_pool());
    let start = json!({"reference": {"authority": "test", "identity": "start"}, "digest": START});
    request["documents"] = json!([start]);
    assert_eq!(settled(&declaration, &request).value, PlannerValue::Proved);

    let mut missing = request.clone();
    missing.as_object_mut().expect("object").remove("documents");
    assert_eq!(
        refusal(&declaration, &missing),
        (
            "invalid_runtime_input",
            "missing-member",
            "/documents".to_owned()
        )
    );

    for digest in [
        START.to_uppercase().replacen("SHA256", "sha256", 1),
        START[..70].to_owned(),
    ] {
        let mut bad = request.clone();
        bad["documents"][0]["digest"] = json!(digest);
        assert_eq!(refusal(&declaration, &bad), invalid("/documents/0"));
    }
    let other = json!({"reference": {"authority": "test", "identity": "other"}, "digest": START});
    let mut swapped = request.clone();
    swapped["documents"] = json!([start, other]);
    assert_eq!(refusal(&declaration, &swapped), invalid("/documents/1"));
    let mut dropped = request.clone();
    dropped["documents"] = json!([other]);
    assert_eq!(refusal(&declaration, &dropped), invalid("/documents"));
}

#[trace("FSpec-TC-2125", "FSpec-FR-492-AC-26")]
#[trace("FR-622-AC-5")]
#[trace("FR-1044-AC-19", "FSpec-TC-2124", "FSpec-FR-489-AC-15")]
#[test]
fn a_proved_record_carries_the_run_members_and_stays_uncertified() {
    let (declaration, request) = assumed();
    let result = settled(&declaration, &request);
    assert_eq!(result.certification, Some(Certification::Uncertified));
    let wire = result.to_wire().expect("wire");
    // The FSpec FR-492 entry settles a proof by `decisive-witness`, the basis
    // the native analyze item states as its `axes.settlement` (FR-622-AC-5).
    assert_eq!(wire["basis"], "decisive-witness");
    assert_eq!(wire["basis"], result.value.basis().as_str());
    let record = &wire["discharge"];
    assert_eq!(record["rule"], "assume-guarantee");
    let bytes = serde_json::to_vec(&request).expect("bytes");
    let canonical = canonical_digest(&serde_json::from_slice::<Value>(&bytes).expect("json"));
    assert_eq!(record["run"]["digest"], json!(canonical.expect("digest")));
    assert_eq!(record["order"], json!([0, 1]));
    assert_eq!(record["fairness"].as_array().map(Vec::len), Some(1));
    let component = &record["discharges"][COMPONENT_PRODUCER];
    for member in [
        "assumptions",
        "assumptions_used",
        "premise",
        "documents",
        "certificate",
    ] {
        assert!(component.get(member).is_some(), "{member}");
    }
    assert_eq!(
        component["premise"]["request_index"],
        json!(COMPONENT_PRODUCER)
    );
    // The producer's premise result is `certified`, but an FSpec FR-492
    // premise result carries no certificate bytes, so the planner's entry is
    // `null`; the native route writes the digest of its premise item's
    // certificate there instead.
    let premise_result = &request["slots"][COMPONENT_PRODUCER]["result"]["result"];
    assert_eq!(premise_result["certification"], "certified");
    assert!(premise_result.get("certificate").is_none());
    assert_eq!(component["certificate"], Value::Null);
    // The liveness premise names the producer's own slot.
    assert_eq!(
        record["discharges"][LIVENESS]["by"]["slot"],
        json!(COMPONENT_PRODUCER)
    );
}

#[trace("FSpec-TC-2125", "FSpec-FR-492-AC-26")]
#[test]
fn a_discharge_naming_a_pool_entry_other_than_the_peer_slot_result_is_refused() {
    let (declaration, mut request) = assumed();
    request["discharges"] = json!([{"slot": LIVENESS, "guarantee": 0}]);
    assert_eq!(refusal(&declaration, &request), invalid("/discharges/0"));
    let own = request["slots"][COMPONENT_PRODUCER]["result"].clone();
    request["guarantees"][0] = own;
    let result = settled(&declaration, &request).to_wire().expect("wire");
    assert_eq!(
        result["discharge"]["discharges"][LIVENESS]["by"],
        json!({"slot": COMPONENT_PRODUCER, "guarantee": 0})
    );
}

#[trace("FSpec-TC-2125", "FSpec-FR-492-AC-28")]
#[test]
fn an_environment_record_makes_the_result_conditional_on_it() {
    let (declaration, request) = assumed();
    let wire = settled(&declaration, &request).to_wire().expect("wire");
    let environment = &wire["discharge"]["environment"];
    assert_eq!(environment[0]["name"], "E");
    assert!(environment[0]["digest"]
        .as_str()
        .is_some_and(is_content_digest));
    assert_eq!(wire["conditional_on"], *environment);

    let mut unfilled = request.clone();
    unfilled["slots"][ENVIRONMENT]
        .as_object_mut()
        .expect("slot")
        .remove("record");
    let mut without = declaration.clone();
    without.slots[ENVIRONMENT].backing = super::super::declaration::SlotBacking::PlannerLocal;
    without.environment.clear();
    let wire = settled(&without, &unfilled).to_wire().expect("wire");
    assert!(wire.get("conditional_on").is_none());
    assert_eq!(wire["discharge"]["environment"], json!([]));
}

#[trace("FSpec-TC-2123", "FSpec-FR-176-AC-12")]
#[test]
fn weak_each_never_implies_weak_whole_under_ag1() {
    use super::super::declaration::strength_implies as implies;
    use FairnessGranularity::{Each, Whole};
    use FairnessKind::{Strong, Weak};
    assert!(!implies((Weak, Each), (Weak, Whole)));
    assert!(implies((Weak, Whole), (Weak, Whole)));
    assert!(implies((Strong, Each), (Weak, Each)));
    assert!(implies((Weak, Each), (Weak, Each)));
}

#[trace("FSpec-TC-2123", "FSpec-FR-176-AC-9")]
#[trace("FSpec-TC-2125", "FSpec-FR-492-AC-27")]
#[test]
fn an_edge_between_two_subjects_settles_the_scope_answer_before_any_slot() {
    let mut declaration = declaration();
    let peer = declaration.slots[LIVENESS]
        .peer_occurrence
        .clone()
        .expect("peer");
    if let SlotKey::Item(key) = &mut declaration.slots[COMPONENT_PRODUCER].key {
        key.claim = peer;
    }
    if let SlotKey::Item(key) = &mut declaration.slots[COMPONENT_CONSUMER].key {
        key.assumptions = vec![0];
        key.temporal.as_mut().expect("temporal").subject =
            super::super::json::canonical_text(&json!({"package": "consumer@1", "model": "Other"}));
    }
    assert_eq!(
        declaration.slots[COMPONENT_CONSUMER].role,
        SlotRole::ComponentGuarantee
    );
    let request = request(&declaration, &positive_pool());
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Unsupported);
    assert!(result.slots.is_empty());
    let wire = result.to_wire().expect("wire");
    assert_eq!(wire["diagnostic"]["detail"]["form"], "assume-guarantee");
    assert_eq!(wire["diagnostic"]["detail"]["reason"], "subject");
    assert_eq!(wire["diagnostic"]["detail"]["slot"], json!(LIVENESS));
    assert!(wire.get("discharge").is_none());
}

/// FSpec FR-176-AC-9: a bounded peer proved over other bounds than the
/// guarantee that assumes it is not the same extent: the composition
/// settles `unsupported`, reason `extent`, before any slot is read. With the
/// same bounds it settles `proved`.
#[trace("FSpec-TC-2123", "FSpec-FR-176-AC-9")]
#[test]
fn a_bounded_peer_proved_over_other_bounds_is_outside_ag1() {
    let (mut declaration, _) = assumed();
    for slot in [COMPONENT_PRODUCER, COMPONENT_CONSUMER] {
        if let SlotKey::Item(key) = &mut declaration.slots[slot].key {
            key.extent = ExtentClass::Bounded;
        }
    }
    let over = |producer: u64, consumer: u64| {
        let mut request = request(&declaration, &start_pool());
        request["documents"] = documents_for(&declaration);
        for (slot, depth) in [
            (COMPONENT_PRODUCER, producer),
            (COMPONENT_CONSUMER, consumer),
        ] {
            let extent = request
                .pointer_mut(&format!("/slots/{slot}/result/request/extent"))
                .expect("the slot's request item");
            *extent = json!({"classification": "bounded", "bounds": [{"max_depth": depth}]});
        }
        settled(&declaration, &request)
    };
    let other = over(3, 5);
    assert_eq!(other.value, PlannerValue::Unsupported);
    assert!(other.slots.is_empty());
    let wire = other.to_wire().expect("wire");
    assert_eq!(wire["diagnostic"]["detail"]["reason"], "extent");
    assert_eq!(wire["diagnostic"]["detail"]["slot"], json!(LIVENESS));
    assert_eq!(over(3, 3).value, PlannerValue::Proved);
}

#[trace("FSpec-TC-2123", "FSpec-FR-176-AC-9")]
#[test]
fn a_clause_under_another_profile_is_outside_ag1() {
    use filament_exact::PathSegment;
    let node = super::super::test_values::node_key(
        "p",
        vec![
            PathSegment::Text(TEMPORAL_CLAUSE.into()),
            PathSegment::Text("filament.temporal.counted-window/v1".into()),
        ],
        0,
    );
    assert_eq!(
        clause_profile(&node).as_deref(),
        Some("filament.temporal.counted-window/v1")
    );
    assert_ne!(clause_profile(&node).as_deref(), Some(INFINITE_TRACE));
}

#[trace("FR-1044-AC-2", "FSpec-TC-2124", "FSpec-FR-489-AC-15")]
#[trace("FR-622-AC-5")]
#[test]
fn the_native_route_settles_from_its_own_premise_records_as_the_planner_would() {
    use super::super::native::{settle_native, NativePremise};
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::outcome::label::ItemLabel;
    use fsl_replay_base::proof_result::{CertificationPolicy, InconclusiveCause, PremiseOutcome};
    let (declaration, _) = assumed();
    let records = |first: fsl_replay_settle::TerminalRecord| {
        let second = fsl_replay_settle::TerminalRecord::proved(
            RequestIndex::new(7),
            BackendId::new("en-1"),
            1,
        );
        [
            (COMPONENT_PRODUCER, 6, first),
            (COMPONENT_CONSUMER, 7, second),
        ]
        .into_iter()
        .map(|(slot, request_index, record)| {
            (
                slot,
                NativePremise::new(request_index, record, Vec::new(), None, None),
            )
        })
        .collect()
    };
    let run = RunBinding {
        run: content_digest(b"analyze request"),
        documents: Vec::new(),
    };
    let proved =
        fsl_replay_settle::TerminalRecord::proved(RequestIndex::new(6), BackendId::new("en-1"), 1);
    let settlement = settle_native(
        declaration.clone(),
        None,
        records(proved),
        run.clone(),
        CertificationPolicy::default(),
    )
    .expect("settles");
    let result = settlement.result();
    // The rely on `Safe` has no peer slot and the run has no pool or
    // environment record: the first such slot leaves the item unproved.
    assert_eq!(result.value, PlannerValue::Inconclusive);
    let wire = result.to_wire().expect("wire");
    // The analyze writer states `result.value.basis()` as the native item's
    // `axes.settlement`: the `basis` this planner result writes.
    assert_eq!(wire["basis"], result.value.basis().as_str());
    assert_eq!(wire["basis"], "unsettled");
    assert_eq!(wire["discharge"]["run"]["digest"], json!(run.run));
    let premise = &wire["discharge"]["discharges"][COMPONENT_PRODUCER]["premise"];
    assert_eq!(premise["request_index"], json!(6));
    // The planner digests no certificate: the analyze run binds each entry's
    // `certificate` from the premise item it writes.
    assert_eq!(
        wire["discharge"]["discharges"][COMPONENT_PRODUCER]["certificate"],
        Value::Null
    );
    let liveness = wire["discharge"]["discharges"]
        .as_array()
        .and_then(|entries| {
            entries
                .iter()
                .find(|entry| entry["slot"] == json!(LIVENESS))
        })
        .expect("the liveness slot is discharged");
    assert_eq!(liveness["by"], json!({"slot": COMPONENT_PRODUCER}));

    let refuted = crate::native_refutation_fixture::refuted(RequestIndex::new(6), false);
    let settlement = settle_native(
        declaration,
        None,
        records(refuted),
        run,
        CertificationPolicy::default(),
    )
    .expect("settles");
    let result = settlement.result();
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert!(matches!(
        result.cause.as_deref(),
        Some(super::super::settle::PlannerCause::Inconclusive(
            InconclusiveCause::PremiseUnproved {
                premise: 0,
                result: PremiseOutcome::Label(ItemLabel::Refuted),
            }
        ))
    ));
}

#[trace("FR-488", "IR-1785-AC-3")]
#[test]
fn a_component_guarantee_without_its_typed_child_receipt_is_not_met() {
    use super::super::native::{settle_native, NativePremise};
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::outcome::label::ItemLabel;
    use fsl_replay_base::proof_result::CertificationPolicy;
    use std::collections::BTreeMap;

    let (declaration, _) = assumed();
    let root = match &declaration.slots[COMPONENT_PRODUCER].key {
        SlotKey::Item(key) => key.clone(),
        SlotKey::Local(_) => panic!("a component guarantee has an item key"),
    };
    let premise = NativePremise::new(
        6,
        fsl_replay_settle::TerminalRecord::proved(RequestIndex::new(6), BackendId::new("en-1"), 1),
        Vec::new(),
        None,
        None,
    )
    .with_item_key(root.clone())
    .requiring_settlement(root, BTreeMap::new());
    let second = NativePremise::new(
        7,
        fsl_replay_settle::TerminalRecord::proved(RequestIndex::new(7), BackendId::new("en-1"), 1),
        Vec::new(),
        None,
        None,
    );
    let premises = [(COMPONENT_PRODUCER, premise), (COMPONENT_CONSUMER, second)]
        .into_iter()
        .collect();
    let run = RunBinding {
        run: content_digest(b"analyze request"),
        documents: Vec::new(),
    };
    let result = settle_native(
        declaration,
        None,
        premises,
        run,
        CertificationPolicy::default(),
    )
    .expect("a missing child receipt leaves an unsettled slot");

    assert_eq!(result.result().value, PlannerValue::Inconclusive);
    assert_eq!(
        result.result().slots[COMPONENT_PRODUCER].value,
        super::super::settle::SlotValue::Label(ItemLabel::Inconclusive)
    );
}

/// The `refuted` FR-331 pair for the slot keyed `key`, carrying
/// `counterexamples`.
fn refuted_pair(key: &super::super::key::ItemKey, index: usize, counterexamples: Value) -> Value {
    use super::super::tests::{entry_of, item_json};
    json!({
        "request": item_json(key, index),
        "result": entry_of(key, index, json!({"result": "refuted", "counterexample": 0})),
        "counterexamples": counterexamples,
    })
}

/// A lasso of `trace` whose loop is `steps`, made under no fairness.
fn lasso(index: usize, steps: Value) -> Value {
    json!({
        "request_index": index,
        "backend": "en-1",
        "counterexample": {
            "trace": "model", "kind": "formula", "initial_state": 0,
            "prefix": [], "loop": steps, "over_binding": null, "interval": null,
            "fairness": [], "trace_position": 0,
        },
    })
}

fn item_key(declaration: &PlannerDeclaration, slot: usize) -> super::super::key::ItemKey {
    match &declaration.slots[slot].key {
        SlotKey::Item(key) => key.clone(),
        SlotKey::Local(_) => panic!("slot {slot} is item-backed"),
    }
}

#[trace("TC-3308", "FR-530-AC-21")]
#[trace("FSpec-TC-2125", "FSpec-FR-492-AC-25", "FSpec-FR-176-AC-13")]
#[test]
fn a_real_component_refutation_refutes_and_a_closure_stutter_lasso_does_not() {
    use super::super::composition_tests::safety_counterexamples;
    use super::super::tests::{entry_of, item_json};
    use fsl_replay_base::outcome::label::ItemLabel;
    use fsl_replay_base::proof_result::{InconclusiveCause, PremiseOutcome};
    let (declaration, mut request) = assumed();
    let producer = item_key(&declaration, COMPONENT_PRODUCER);
    let consumer = item_key(&declaration, COMPONENT_CONSUMER);
    request["slots"][COMPONENT_PRODUCER]["result"] = refuted_pair(
        &producer,
        COMPONENT_PRODUCER,
        safety_counterexamples(COMPONENT_PRODUCER, 4),
    );
    request["slots"][COMPONENT_CONSUMER]["result"] = json!({
        "request": item_json(&consumer, COMPONENT_CONSUMER),
        "result": entry_of(&consumer, COMPONENT_CONSUMER, json!({
            "result": "inconclusive", "cause": {"type": "undecided-successor"},
        })),
    });
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Refuted);
    let wire = result.to_wire().expect("wire");
    assert_eq!(wire["basis"], "decisive-counterexample");
    assert_eq!(
        wire["counterexamples"],
        safety_counterexamples(COMPONENT_PRODUCER, 4)
    );
    assert!(wire.get("mismatch").is_none());
    assert!(wire.get("cause").is_none());

    // The liveness lasso whose loop is the one closure stutter step is not a
    // behaviour of the subject: the slot stays unproved.
    let closure = json!([{
        "transition": {"type": "closure-stutter"},
        "post_state": {"key": "k0"},
    }]);
    request["slots"][COMPONENT_PRODUCER]["result"] = refuted_pair(
        &producer,
        COMPONENT_PRODUCER,
        lasso(COMPONENT_PRODUCER, closure),
    );
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert!(result.counterexamples.is_none());
    assert!(matches!(
        result.cause.as_deref(),
        Some(super::super::settle::PlannerCause::Inconclusive(
            InconclusiveCause::PremiseUnproved {
                premise: 0,
                result: PremiseOutcome::Label(ItemLabel::Refuted),
            }
        ))
    ));
}

#[trace("TC-3308", "FR-530-AC-21")]
#[trace("FSpec-TC-2123", "FSpec-FR-176-AC-13")]
#[test]
fn a_lasso_that_misses_the_conclusion_fairness_or_a_transcript_only_refutation_is_not_real() {
    let (declaration, mut request) = assumed();
    assert!(!declaration.supplies.is_empty());
    let producer = item_key(&declaration, COMPONENT_PRODUCER);
    let step = json!([{"transition": {"type": "operation"}, "post_state": {"key": "k1"}}]);
    for counterexamples in [
        lasso(COMPONENT_PRODUCER, step),
        json!({"request_index": COMPONENT_PRODUCER, "backend": "en-1", "transcript": 0}),
    ] {
        request["slots"][COMPONENT_PRODUCER]["result"] =
            refuted_pair(&producer, COMPONENT_PRODUCER, counterexamples);
        let result = settled(&declaration, &request);
        assert_eq!(result.value, PlannerValue::Inconclusive);
        assert!(result.counterexamples.is_none());
    }
    // A lasso looping on the terminal stutter enables no operation, so every
    // conclusion-fairness constraint holds on it: it is real.
    let terminal =
        json!([{"transition": {"type": "terminal-stutter"}, "post_state": {"key": "k2"}}]);
    request["slots"][COMPONENT_PRODUCER]["result"] = refuted_pair(
        &producer,
        COMPONENT_PRODUCER,
        lasso(COMPONENT_PRODUCER, terminal),
    );
    assert_eq!(settled(&declaration, &request).value, PlannerValue::Refuted);
}

#[trace("TC-3308", "FR-530-AC-24")]
#[trace("FSpec-TC-2123", "FSpec-FR-176-AC-14")]
#[test]
fn a_round_zero_refutation_that_is_not_real_adds_no_guarantee_and_the_rounds_continue() {
    use super::super::composition_tests::{
        cycle_candidate, selected_cycle, selected_cycle_request, with_assumptions,
    };
    let (_fixture, declaration) = selected_cycle();
    assert!(
        !declaration.supplies.is_empty(),
        "the cycle supplies fairness"
    );
    let slots: Vec<usize> = declaration
        .slots
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.role == SlotRole::ComponentGuarantee)
        .map(|(index, _)| index)
        .collect();
    let (first, second) = (
        item_key(&declaration, slots[0]),
        item_key(&declaration, slots[1]),
    );
    let step = json!([{"transition": {"type": "operation"}, "post_state": {"key": "k1"}}]);
    let guarantees = vec![
        cycle_candidate(&with_assumptions(&first, &[]), 0, "proved"),
        refuted_pair(&with_assumptions(&second, &[]), 1, lasso(1, step)),
        cycle_candidate(&with_assumptions(&second, &[slots[0]]), 2, "proved"),
        cycle_candidate(&with_assumptions(&first, &[slots[1]]), 3, "proved"),
    ];
    let request = selected_cycle_request(&declaration, guarantees);
    let result = settled(&declaration, &request);
    let wire = result.to_wire().expect("wire");
    assert_eq!(result.value, PlannerValue::Proved, "{wire:#}");
    let rounds = wire["discharge"]["iterations"][0]["rounds"]
        .as_array()
        .expect("rounds");
    assert!(rounds.len() >= 3, "{rounds:?}");
    assert_eq!(rounds[0]["results"][1]["result"]["result"], "refuted");
}

#[trace("TC-3308", "FR-530-AC-23")]
#[trace("FSpec-TC-2125", "FSpec-FR-492-AC-27", "FSpec-FR-489-AC-17")]
#[test]
fn an_environment_scheduling_constraint_is_listed_in_the_conclusion_fairness() {
    use super::super::declaration::{EnvSupplies, EnvironmentMember, SchedulingPremise};
    let (mut declaration, request) = assumed();
    let before = conclusion_fairness(&declaration).expect("fairness").len();
    let constraint = declaration.supplies[0].clone();
    declaration.environment.push(EnvironmentMember {
        name: "Sched".to_owned(),
        supplier: "kernel".to_owned(),
        supplies: EnvSupplies::Fairness(SchedulingPremise {
            constraint: constraint.clone(),
            operation: super::super::key::OperationRef {
                context: super::super::tests::node("Counter"),
                operation: "inc".to_owned(),
            },
        }),
    });
    let fairness = conclusion_fairness(&declaration).expect("fairness");
    assert_eq!(fairness.len(), before + 1);
    assert_eq!(
        fairness.last(),
        Some(&super::super::settle::fairness_value(&constraint).expect("value"))
    );
    let wire = settled(&declaration, &request).to_wire().expect("wire");
    assert_eq!(wire["discharge"]["fairness"], json!(fairness));
}

#[trace("FR-1044-AC-9", "FR-1044-AC-19", "TC-3307")]
#[trace("FR-622-AC-5")]
#[test]
fn the_native_route_refutes_on_its_premise_items_real_counterexample() {
    use super::super::composition_tests::safety_counterexamples;
    use super::super::native::{settle_native, NativePremise};
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::proof_result::{CertificationPolicy, TerminalValue};
    let (declaration, _) = assumed();
    let premises = |counterexamples: Option<Value>| {
        [
            (
                COMPONENT_PRODUCER,
                NativePremise::new(
                    6,
                    crate::native_refutation_fixture::refuted(RequestIndex::new(6), false),
                    Vec::new(),
                    counterexamples,
                    None,
                ),
            ),
            (
                COMPONENT_CONSUMER,
                NativePremise::new(
                    7,
                    fsl_replay_settle::TerminalRecord::proved(
                        RequestIndex::new(7),
                        BackendId::new("en-1"),
                        1,
                    ),
                    Vec::new(),
                    None,
                    None,
                ),
            ),
        ]
        .into_iter()
        .collect()
    };
    let run = RunBinding {
        run: content_digest(b"analyze request"),
        documents: Vec::new(),
    };
    let real = safety_counterexamples(6, 0);
    let settlement = settle_native(
        declaration.clone(),
        None,
        premises(Some(real.clone())),
        run.clone(),
        CertificationPolicy::default(),
    )
    .expect("settles");
    let result = settlement.result();
    assert_eq!(result.value, PlannerValue::Refuted);
    assert_eq!(result.counterexamples, Some(real));
    assert_eq!(
        result.to_wire().expect("wire")["basis"],
        result.value.basis().as_str()
    );
    assert_eq!(result.value.basis().as_str(), "decisive-counterexample");
    let unreplayed = settle_native(
        declaration,
        None,
        premises(None),
        run,
        CertificationPolicy::default(),
    )
    .expect("settles");
    assert_eq!(unreplayed.result().value, PlannerValue::Inconclusive);
}
