// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1329 and FSpec TC-986 over hand-built declarations: admission,
//! refusals, decision order, premise results, causes and the conclusion
//! record. No source is compiled; the counter guarantee of FSpec TC-984
//! case 1 is built as plain data.

use filament_exact::{NodeKey, PathSegment};
use filament_semantic_value::fairness::{
    FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_semantics::check::ExtentClass;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::*;
use fsl_replay_base::outcome::label::ItemLabel;
use fsl_replay_base::proof_result::{
    Certification, FslOnlyCause, InconclusiveCause, PluginResultRefusal, PremiseOutcome,
    ProofBasis, RetainedOutput, RetainedUncertifiedProof, TerminalValue, TransferReason,
};
use fsl_replay_base::test_support::FixtureContext;
use fsl_replay_certificate_check::proof_result::plugin_read::read_plugin_inconclusive_cause;
use fsl_replay_settle::TerminalRecord;
use std::sync::Arc;

fn read_entry(
    value: &Value,
    item_index: usize,
    origin: ProviderParty,
) -> Result<
    fsl_replay_settle::settle::entry::ResultEntry,
    fsl_replay_settle::settle::entry::ResultEntryRefusal,
> {
    let bounds = filament_exact::Bounds::new(
        fsl_replay_spine::route::test_limits(),
        filament_exact::Cancel::new(),
    );
    let storage = fsl_foundation::exec::StorageOwner::new(
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 10_000_000),
        "storage.builder_bytes",
    );
    let exec = fsl_foundation::exec::Exec::route_root(&bounds, storage);
    match fsl_replay_settle::settle::entry::read_result_entry(value, item_index, origin, &exec) {
        Ok(result) => result,
        Err(stop) => panic!("result entry read stopped: {stop:?}"),
    }
}

pub(super) const PACKAGE: &str = "app@1";

pub(super) fn node_in(package: &str, label: &str) -> NodeKey {
    super::test_values::node_key(package, vec![PathSegment::Text(label.to_owned())], 0)
}

pub(super) fn node(label: &str) -> NodeKey {
    node_in(PACKAGE, label)
}

pub(super) fn constraint(
    kind: FairnessKind,
    granularity: FairnessGranularity,
) -> FairnessConstraint {
    FairnessConstraint::new(
        kind,
        FairnessOperation::new(
            fsl_replay_base::test_support::fixture_effective(7),
            "inc".to_owned(),
        ),
        granularity,
    )
}

pub(super) fn weak_each() -> FairnessConstraint {
    constraint(FairnessKind::Weak, FairnessGranularity::Each)
}

fn inc() -> OperationRef {
    OperationRef {
        context: node("Counter"),
        operation: "inc".to_owned(),
    }
}

pub(super) fn region(start: u64) -> SourceRegion {
    SourceRegion::new(
        RawSourceRef::new("fs", "counter.fsl").expect("a source"),
        start,
        start + 4,
    )
    .expect("a region")
}

fn subject_text() -> String {
    json::canonical_text(&json!({"initial_states": [], "universes": [], "proof_bounds": []}))
}

fn claim(label: &str) -> OccurrenceKey {
    OccurrenceKey::new(node(label), super::test_values::origin("claim", 0))
}

pub(super) fn model_claim_key(stutter: bool, fairness: &[FairnessConstraint]) -> ItemKey {
    let mut set: Vec<FairnessKey> = fairness
        .iter()
        .map(|constraint| FairnessKey::of(constraint).expect("a fairness key"))
        .collect();
    set.sort();
    ItemKey {
        component_package: None,
        assumptions: Vec::new(),
        claim: claim("P"),
        kind: ClaimKind::TemporalSatisfaction,
        temporal: Some(TemporalKey {
            subject: subject_text(),
            item_kind: TemporalItemKind::Formula,
            fairness: set,
            stutter_closure: stutter,
        }),
        correspondence: None,
        premises: Vec::new(),
        extent: ExtentClass::Unbounded,
    }
}

fn contract_key(role: CorrespondenceRole, operation: Option<OperationRef>) -> ItemKey {
    ItemKey {
        component_package: None,
        assumptions: Vec::new(),
        claim: claim("G"),
        kind: ClaimKind::OperationContract,
        temporal: None,
        correspondence: Some(Correspondence { role, operation }),
        premises: Vec::new(),
        extent: ExtentClass::Unbounded,
    }
}

pub(super) fn slot(role: SlotRole, key: SlotKey, backing: SlotBacking, start: u64) -> DerivedSlot {
    DerivedSlot {
        role,
        key,
        backing,
        constraint: None,
        operation: None,
        premise_subject: None,
        peer_clause: None,
        peer_occurrence: None,
        source: Some(region(start)),
    }
}

pub(super) fn local(role: SlotRole, member: &str) -> SlotKey {
    SlotKey::Local(LocalKey {
        role,
        members: vec![member.to_owned()],
    })
}

/// FSpec TC-984 case 1's guarantee: the counter's `Eventually2` under
/// `fair <fp>`, one `inc`, a `progress` member (or none) and one scheduling
/// environment member `E` (weak each).
fn declaration_with(with_progress: bool, fp: &FairnessConstraint) -> PlannerDeclaration {
    let operation = Some(inc());
    let progress = if with_progress {
        slot(
            SlotRole::NoDivergence,
            SlotKey::Item(contract_key(
                CorrespondenceRole::NoDivergence,
                operation.clone(),
            )),
            SlotBacking::Item,
            50,
        )
    } else {
        slot(
            SlotRole::NoDivergence,
            local(SlotRole::NoDivergence, "inc"),
            SlotBacking::Unfilled,
            50,
        )
    };
    let mut fairness = slot(
        SlotRole::FairnessCorrespondence,
        local(SlotRole::FairnessCorrespondence, "inc"),
        SlotBacking::PlannerLocal,
        60,
    );
    fairness.constraint = Some(fp.clone());
    fairness.operation = operation.clone();
    let mut frame = slot(
        SlotRole::Frame,
        SlotKey::Item(contract_key(CorrespondenceRole::Frame, operation.clone())),
        SlotBacking::Item,
        30,
    );
    frame.operation = operation.clone();
    PlannerDeclaration {
        original_requests: Default::default(),
        public_original_requests: Default::default(),
        role: ItemRole::Guarantee,
        node: node("G"),
        package: PACKAGE.to_owned(),
        rule: None,
        composition_profile: None,
        cyclic: false,
        cycle_guarantees: Vec::new(),
        cycle_guarantee_slots: Vec::new(),
        clause: Some(ClauseFacts {
            node: node("P"),
            form: ClauseForm::Liveness,
            fairness: vec![fp.clone()],
            fragment_operator: None,
            clause_text_span: Some(region(100)),
        }),
        relation_sources: vec!["counter::init".to_owned(), "counter::inc".to_owned()],
        relation_node: Some(node("A")),
        environment: vec![EnvironmentMember {
            name: "E".to_owned(),
            supplier: "kernel".to_owned(),
            supplies: EnvSupplies::Fairness(SchedulingPremise {
                constraint: weak_each(),
                operation: inc(),
            }),
        }],
        slots: vec![
            slot(
                SlotRole::ModelClaim,
                SlotKey::Item(model_claim_key(true, std::slice::from_ref(fp))),
                SlotBacking::Item,
                0,
            ),
            slot(
                SlotRole::Initialization,
                SlotKey::Item(contract_key(CorrespondenceRole::Initialization, None)),
                SlotBacking::Item,
                10,
            ),
            slot(
                SlotRole::TransitionSimulation,
                SlotKey::Item(contract_key(
                    CorrespondenceRole::TransitionSimulation,
                    operation,
                )),
                SlotBacking::Item,
                20,
            ),
            frame,
            slot(
                SlotRole::Environment,
                local(SlotRole::Environment, "E"),
                SlotBacking::Environment {
                    member: Some("E".to_owned()),
                },
                40,
            ),
            progress,
            fairness,
        ],
        supplies: Vec::new(),
        mismatch: None,
        contracts: Default::default(),
    }
}

pub(super) fn declaration() -> PlannerDeclaration {
    declaration_with(true, &weak_each())
}

pub(super) const MODEL_CLAIM: usize = 0;
pub(super) const INITIALIZATION: usize = 1;
pub(super) const TRANSITION: usize = 2;
pub(super) const FRAME: usize = 3;
pub(super) const ENVIRONMENT: usize = 4;
pub(super) const NO_DIVERGENCE: usize = 5;
pub(super) const FAIRNESS: usize = 6;

pub(super) fn item_json(key: &ItemKey, index: usize) -> Value {
    let mut item = key.to_wire().expect("an item");
    item["request_index"] = json!(index);
    // Members that are not slot-key members: the reader skips them.
    item["candidates"] = json!({"type": "set", "backends": ["verus"]});
    item["options"] = json!({});
    item
}

pub(super) fn proved_entry(key: &ItemKey, index: usize) -> Value {
    json!({
        "request_index": index,
        "backend": "verus",
        "kind": key.kind.as_str(),
        "result": "proved",
        "basis": {"type": "inductive", "depth": 1},
        "certification": "certified",
    })
}

pub(super) fn entry_of(key: &ItemKey, index: usize, extra: Value) -> Value {
    let mut entry = json!({
        "request_index": index,
        "backend": "verus",
        "kind": key.kind.as_str(),
    });
    for (name, value) in extra.as_object().expect("members").clone() {
        entry[name] = value;
    }
    entry
}

pub(super) fn record_json() -> Value {
    json!({
        "name": "E",
        "supplier": "kernel",
        "supplies": {"fairness": {
            "kind": "weak",
            "granularity": "each",
            "context": node_key_json(&node("Counter")),
            "operation": "inc",
        }},
    })
}

pub(super) fn node_key_json(node: &NodeKey) -> Value {
    super::key::node_value(node).expect("a node")
}

/// The request for `declaration` with every item slot `proved`.
pub(super) fn request_for(declaration: &PlannerDeclaration) -> Value {
    let slots: Vec<Value> = declaration
        .slots
        .iter()
        .enumerate()
        .map(|(index, derived)| {
            let mut wire = json!({
                "role": derived.role.as_str(),
                "identity": derived.key.to_wire().expect("an identity"),
            });
            match (&derived.backing, &derived.key) {
                (SlotBacking::Item, SlotKey::Item(key)) => {
                    wire["result"] = json!({
                        "request": item_json(key, index),
                        "result": proved_entry(key, index),
                    });
                }
                (SlotBacking::Environment { member: Some(_) }, _) => {
                    wire["record"] = record_json();
                }
                _ => {}
            }
            wire
        })
        .collect();
    json!({
        "format": FORMAT,
        "package": PACKAGE,
        "item": {"role": "guarantee", "node": node_key_json(&declaration.node)},
        "slots": slots,
    })
}

pub(super) fn read(
    declaration: &PlannerDeclaration,
    request: &Value,
) -> Result<SettlementRequest, RequestRefusal> {
    read_declared(
        declaration,
        &serde_json::to_vec(request).expect("bytes"),
        &ReadLimits::default(),
    )
}

pub(super) fn settled(declaration: &PlannerDeclaration, request: &Value) -> PlannerResult {
    let read = read(declaration, request).expect("the request is admitted");
    settle_declared(declaration, &read, Budget::default()).expect("the item settles")
}

pub(super) fn refusal(
    declaration: &PlannerDeclaration,
    request: &Value,
) -> (&'static str, &'static str, String) {
    let refusal = read(declaration, request).expect_err("the request is refused");
    (refusal.code(), refusal.cause(), refusal.pointer())
}

pub(super) fn invalid(pointer: &str) -> (&'static str, &'static str, String) {
    ("invalid_runtime_input", "invalid-value", pointer.to_owned())
}

pub(super) fn set_entry(request: &mut Value, slot: usize, entry: Value) {
    request["slots"][slot]["result"]["result"] = entry;
}

pub(super) fn key_of(declaration: &PlannerDeclaration, slot: usize) -> ItemKey {
    match &declaration.slots[slot].key {
        SlotKey::Item(key) => key.clone(),
        SlotKey::Local(_) => panic!("slot {slot} is not item-backed"),
    }
}

pub(super) fn premise(result: &PlannerResult) -> Option<(u64, PremiseOutcome)> {
    match result.cause.as_deref() {
        Some(PlannerCause::Inconclusive(InconclusiveCause::PremiseUnproved {
            premise,
            result,
        })) => Some((*premise, *result)),
        _ => None,
    }
}

// ---- FSpec TC-986 case 1; FR-492-AC-1; FR-529-AC-1 -----------------------

#[trace("TC-1329", "FR-529-AC-1")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-1")]
#[test]
fn a_chain_of_proved_premises_settles_proved_with_its_conclusion_record() {
    let declaration = declaration();
    let result = settled(&declaration, &request_for(&declaration));
    assert_eq!(result.value, PlannerValue::Proved);
    assert_eq!(result.value.basis().as_str(), "decisive-witness");
    assert!(result.cause.is_none());
    // Certified entries read from bytes are read as uncertified.
    assert_eq!(result.certification, Some(Certification::Uncertified));
    let outcomes: Vec<&str> = result
        .slots
        .iter()
        .map(|slot| slot.value.as_str())
        .collect();
    assert_eq!(
        outcomes,
        ["proved", "proved", "proved", "proved", "supplied", "proved", "proved"]
    );
    // The planner settles the fairness-correspondence slot itself, certified.
    assert_eq!(
        result.slots[FAIRNESS].certification,
        Some(Certification::Certified)
    );

    let wire = result.to_wire().expect("a wire form");
    assert_eq!(wire["format"], "filament.planner-result/v1");
    assert_eq!(wire["item"]["role"], "guarantee");
    assert_eq!(wire["value"], "proved");
    assert_eq!(wire["basis"], "decisive-witness");
    assert_eq!(wire["certification"], "uncertified");
    assert_eq!(wire["slots"].as_array().expect("slots").len(), 7);
    assert_eq!(wire["slots"][MODEL_CLAIM]["extent"], "unbounded");
    // Every slot outcome is bound to the declaration member that produced it.
    assert_eq!(wire["slots"][FRAME]["source"]["start"], 30);
    assert_eq!(wire["slots"][FRAME]["source"]["identity"], "counter.fsl");

    let conclusion = &wire["conclusion"];
    assert_eq!(
        conclusion["implementation_sources"],
        json!(["counter::init", "counter::inc"])
    );
    assert_eq!(conclusion["relation"]["package"], PACKAGE);
    assert_eq!(conclusion["clause"]["text_span"]["start"], 100);
    assert_eq!(
        conclusion["clause"]["fairness"]
            .as_array()
            .expect("F_P")
            .len(),
        1
    );
    assert_eq!(conclusion["slots"].as_array().expect("slots").len(), 7);
    assert_eq!(conclusion["assumptions"][0]["name"], "E");
    assert_eq!(conclusion["extent"], "unbounded");
    assert_eq!(
        conclusion["certifications"]
            .as_array()
            .expect("certifications")
            .len(),
        6
    );
}

#[trace("TC-1329", "FR-529-AC-8")]
#[test]
fn settling_one_item_leaves_every_other_item_unchanged() {
    let first = declaration();
    let second = declaration_with(false, &weak_each());
    let before = settled(&first, &request_for(&first))
        .to_wire()
        .expect("wire");
    let sibling = settled(&second, &request_for(&second));
    assert_eq!(sibling.value, PlannerValue::Inconclusive);
    let after = settled(&first, &request_for(&first))
        .to_wire()
        .expect("wire");
    assert_eq!(before, after);
}

// ---- case 2; FR-492-AC-2; FR-529-AC-6 ------------------------------------

#[trace("TC-1329", "FR-529-AC-6")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-2")]
#[test]
fn a_dropped_swapped_relabelled_slot_or_another_package_is_invalid_value() {
    let declaration = declaration();

    let mut dropped = request_for(&declaration);
    dropped["slots"]
        .as_array_mut()
        .expect("slots")
        .remove(FRAME);
    assert_eq!(refusal(&declaration, &dropped), invalid("/slots/3"));

    let mut swapped = request_for(&declaration);
    swapped["slots"].as_array_mut().expect("slots").swap(1, 2);
    assert_eq!(refusal(&declaration, &swapped), invalid("/slots/1"));

    let mut relabelled = request_for(&declaration);
    relabelled["slots"][FRAME]["role"] = json!("transition-simulation");
    assert_eq!(refusal(&declaration, &relabelled), invalid("/slots/3"));

    let mut forged = request_for(&declaration);
    forged["slots"][INITIALIZATION]["identity"]["claim"]["node"]["package"] = json!("other@2");
    assert_eq!(refusal(&declaration, &forged), invalid("/slots/1"));

    let mut elsewhere = request_for(&declaration);
    elsewhere["package"] = json!("other@2");
    assert_eq!(refusal(&declaration, &elsewhere), invalid("/package"));

    let mut extra = request_for(&declaration);
    let duplicate = extra["slots"][NO_DIVERGENCE].clone();
    extra["slots"]
        .as_array_mut()
        .expect("slots")
        .push(duplicate);
    assert_eq!(refusal(&declaration, &extra), invalid("/slots/7"));

    // A short list names the first missing slot, not the whole list.
    let mut short = request_for(&declaration);
    short["slots"].as_array_mut().expect("slots").pop();
    assert_eq!(refusal(&declaration, &short), invalid("/slots/6"));
}

// ---- case 3; FR-492-AC-3 ---------------------------------------------------

#[trace("FSpec-TC-986", "FSpec-FR-492-AC-3")]
#[trace("TC-1329", "FR-529-AC-6")]
#[test]
fn a_boolean_success_flag_is_wrong_value_kind() {
    let declaration = declaration();
    let wrong = |pointer: &str| {
        (
            "invalid_runtime_input",
            "wrong-value-kind",
            pointer.to_owned(),
        )
    };
    let mut slots = request_for(&declaration);
    slots["slots"] = json!(true);
    assert_eq!(refusal(&declaration, &slots), wrong("/slots"));

    let mut slot = request_for(&declaration);
    slot["slots"][3] = json!(true);
    assert_eq!(refusal(&declaration, &slot), wrong("/slots/3"));

    let mut result = request_for(&declaration);
    result["slots"][TRANSITION]["result"] = json!(true);
    assert_eq!(refusal(&declaration, &result), wrong("/slots/2/result"));

    let mut record = request_for(&declaration);
    record["slots"][ENVIRONMENT]["record"] = json!(true);
    assert_eq!(refusal(&declaration, &record), wrong("/slots/4/record"));
}

// ---- case 4; FR-492-AC-4; FR-529-AC-6, FR-529-AC-7 ------------------------

#[trace("TC-1329", "FR-529-AC-6")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-4")]
#[test]
fn a_filled_slot_without_its_result_or_record_is_invalid_value() {
    let declaration = declaration();
    let mut no_result = request_for(&declaration);
    no_result["slots"][INITIALIZATION]
        .as_object_mut()
        .expect("slot")
        .remove("result");
    assert_eq!(refusal(&declaration, &no_result), invalid("/slots/1"));

    let mut no_record = request_for(&declaration);
    no_record["slots"][ENVIRONMENT]
        .as_object_mut()
        .expect("slot")
        .remove("record");
    assert_eq!(refusal(&declaration, &no_record), invalid("/slots/4"));

    // An unfilled slot carries neither.
    let unfilled = declaration_with(false, &weak_each());
    let mut forged = request_for(&unfilled);
    forged["slots"][NO_DIVERGENCE]["record"] = record_json();
    assert_eq!(refusal(&unfilled, &forged), invalid("/slots/5"));
}

#[trace("TC-1329", "FR-529-AC-2")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-4")]
#[test]
fn a_liveness_chain_without_progress_settles_premise_unproved_naming_the_absent_slot() {
    let declaration = declaration_with(false, &weak_each());
    let result = settled(&declaration, &request_for(&declaration));
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert_eq!(
        premise(&result),
        Some((NO_DIVERGENCE as u64, PremiseOutcome::Absent))
    );
    assert_eq!(result.slots[NO_DIVERGENCE].value, SlotValue::Absent);
    let wire = result.to_wire().expect("wire");
    assert_eq!(wire["cause"]["type"], "premise-unproved");
    assert_eq!(wire["cause"]["premise"], 5);
    assert_eq!(wire["cause"]["result"], "absent");
    assert_eq!(wire["basis"], "unsettled");
}

#[trace("TC-1329", "FR-529-AC-7")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-3")]
#[test]
fn a_bare_label_or_a_reference_is_not_a_premise_result() {
    let declaration = declaration();
    let mut label = request_for(&declaration);
    label["slots"][INITIALIZATION]["result"] = json!("proved");
    assert_eq!(
        refusal(&declaration, &label),
        (
            "invalid_runtime_input",
            "wrong-value-kind",
            "/slots/1/result".to_owned()
        )
    );
    let mut reference = request_for(&declaration);
    reference["slots"][INITIALIZATION]["result"] = json!({"result": 3});
    assert_eq!(
        refusal(&declaration, &reference),
        (
            "invalid_runtime_input",
            "missing-member",
            "/slots/1/result/request".to_owned()
        )
    );
    let mut named = request_for(&declaration);
    named["slots"][INITIALIZATION]["result"] = json!({"request": {}, "result": {}});
    let (code, _, pointer) = refusal(&declaration, &named);
    assert_eq!(code, "invalid_runtime_input");
    assert!(pointer.starts_with("/slots/1/result/request"));
}

// ---- case 5; FR-492-AC-5; FR-529-AC-12 -------------------------------------

#[trace("TC-1329", "FR-529-AC-12")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-5", "FSpec-TC-982")]
#[test]
fn a_result_for_another_slot_key_is_invalid_value_at_the_result() {
    let declaration = declaration();
    let at = "/slots/2/result";

    // The frame item's result in the transition-simulation slot.
    let mut frame_in_transition = request_for(&declaration);
    frame_in_transition["slots"][TRANSITION]["result"] =
        frame_in_transition["slots"][FRAME]["result"].clone();
    assert_eq!(refusal(&declaration, &frame_in_transition), invalid(at));

    // A result compiled against a rebound relation.
    let mut rebound = request_for(&declaration);
    let key = key_of(&declaration, TRANSITION);
    let mut other = key.clone();
    other.claim = OccurrenceKey::new(
        node_in("app@2", "G"),
        super::test_values::origin("claim", 0),
    );
    rebound["slots"][TRANSITION]["result"] = json!({
        "request": item_json(&other, TRANSITION),
        "result": proved_entry(&other, TRANSITION),
    });
    assert_eq!(refusal(&declaration, &rebound), invalid(at));

    // A model claim checked without its stutter closure, then under another
    // fairness set.
    let claim = key_of(&declaration, MODEL_CLAIM);
    for changed in [
        model_claim_key(false, &[weak_each()]),
        model_claim_key(
            true,
            &[constraint(FairnessKind::Strong, FairnessGranularity::Each)],
        ),
    ] {
        assert_ne!(changed, claim);
        let mut request = request_for(&declaration);
        request["slots"][MODEL_CLAIM]["result"] = json!({
            "request": item_json(&changed, MODEL_CLAIM),
            "result": proved_entry(&changed, MODEL_CLAIM),
        });
        assert_eq!(refusal(&declaration, &request), invalid("/slots/0/result"));
    }
}

#[trace("FSpec-TC-986", "FSpec-FR-492-AC-5")]
#[trace("TC-1329", "FR-529-AC-13")]
#[test]
fn a_result_entry_the_reader_refuses_keeps_its_refusal_at_the_slot() {
    let declaration = declaration();
    let mut request = request_for(&declaration);
    request["slots"][TRANSITION]["result"]["result"]
        .as_object_mut()
        .expect("entry")
        .remove("certification");
    let refusal = read(&declaration, &request).expect_err("refused");
    assert_eq!(refusal.code(), "invalid_result");
    assert_eq!(refusal.cause(), "missing-member");
    assert_eq!(refusal.pointer(), "/slots/2/result/result/certification");
}

// ---- case 6; FR-492-AC-6; FR-529-AC-4 --------------------------------------

fn frame_entry(declaration: &PlannerDeclaration, extra: Value) -> Value {
    entry_of(&key_of(declaration, FRAME), FRAME, extra)
}

#[trace("TC-1329", "FR-529-AC-4")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-6")]
#[test]
fn an_unsupported_incomplete_or_inconclusive_slot_decides_the_item() {
    let declaration = declaration();

    let mut unsupported = request_for(&declaration);
    set_entry(
        &mut unsupported,
        FRAME,
        frame_entry(
            &declaration,
            json!({"result": "unsupported", "diagnostic": {
                "code": "unsupported_projection",
                "cause": "tool-unavailable",
                "detail": {"kind": "operation-contract", "backend": "verus"},
            }}),
        ),
    );
    let result = settled(&declaration, &unsupported);
    assert_eq!(result.value, PlannerValue::Unsupported);
    let wire = result.to_wire().expect("wire");
    assert_eq!(wire["value"], "unsupported");
    assert_eq!(wire["basis"], "unavailable");
    // The unsupported slot names the capability through its diagnostic.
    assert_eq!(wire["diagnostic"]["detail"]["backend"], "verus");
    assert_eq!(wire["slots"][FRAME]["value"], "unsupported");

    let mut incomplete = request_for(&declaration);
    set_entry(
        &mut incomplete,
        FRAME,
        frame_entry(
            &declaration,
            json!({"result": "incomplete", "cause": {
                "type": "limit-reached",
                "limit": "max_cases",
                "value": 10,
                "setting": "contract_check.max_cases",
            }}),
        ),
    );
    let result = settled(&declaration, &incomplete);
    assert_eq!(result.value, PlannerValue::Incomplete);
    let wire = result.to_wire().expect("wire");
    assert_eq!(wire["cause"]["type"], "limit-reached");
    assert_eq!(wire["cause"]["limit"], "max_cases");
    assert_eq!(wire["cause"]["value"], 10);

    let mut inconclusive = request_for(&declaration);
    set_entry(
        &mut inconclusive,
        FRAME,
        frame_entry(
            &declaration,
            json!({"result": "inconclusive", "cause": {"type": "undecided-successor"}}),
        ),
    );
    let result = settled(&declaration, &inconclusive);
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert_eq!(
        premise(&result),
        Some((FRAME as u64, PremiseOutcome::Label(ItemLabel::Inconclusive)))
    );

    // With two non-proved slots the earlier slot decides.
    let mut both = inconclusive.clone();
    set_entry(
        &mut both,
        INITIALIZATION,
        entry_of(
            &key_of(&declaration, INITIALIZATION),
            INITIALIZATION,
            json!({"result": "inconclusive", "cause": {"type": "no-initial-state"}}),
        ),
    );
    assert_eq!(
        premise(&settled(&declaration, &both)),
        Some((
            INITIALIZATION as u64,
            PremiseOutcome::Label(ItemLabel::Inconclusive)
        ))
    );
}

// ---- FR-529-AC-2: a refuted step -------------------------------------------

#[trace("TC-1329", "FR-529-AC-2")]
#[trace("FSpec-TC-982", "FSpec-FR-488-AC-2")]
#[test]
fn a_refuted_transition_simulation_leaves_the_item_inconclusive_never_refuted() {
    let declaration = declaration();
    let mut request = request_for(&declaration);
    set_entry(
        &mut request,
        TRANSITION,
        entry_of(
            &key_of(&declaration, TRANSITION),
            TRANSITION,
            json!({"result": "refuted", "counterexample": 0}),
        ),
    );
    request["slots"][TRANSITION]["result"]["counterexamples"] =
        json!({"request_index": TRANSITION, "backend": "verus", "transcript": 0});
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert_eq!(
        premise(&result),
        Some((TRANSITION as u64, PremiseOutcome::Label(ItemLabel::Refuted)))
    );
    assert_eq!(result.to_wire().expect("wire")["value"], "inconclusive");

    // A refuted entry without its counterexamples entry is not a premise
    // result.
    request["slots"][TRANSITION]["result"]
        .as_object_mut()
        .expect("result")
        .remove("counterexamples");
    assert_eq!(
        refusal(&declaration, &request),
        invalid("/slots/2/result/counterexamples")
    );
}

// ---- case 7; FR-492-AC-7; FR-529-AC-8 --------------------------------------

#[trace("TC-1329", "FR-529-AC-8")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-7")]
#[test]
fn a_tested_premise_never_promotes_the_item() {
    let declaration = declaration();
    let mut request = request_for(&declaration);
    set_entry(
        &mut request,
        MODEL_CLAIM,
        entry_of(
            &key_of(&declaration, MODEL_CLAIM),
            MODEL_CLAIM,
            json!({"result": "tested"}),
        ),
    );
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert_eq!(
        premise(&result),
        Some((MODEL_CLAIM as u64, PremiseOutcome::Label(ItemLabel::Tested)))
    );
    assert_eq!(result.to_wire().expect("wire")["cause"]["result"], "tested");
}

// ---- case 8; FR-492-AC-8 ---------------------------------------------------

#[trace("FSpec-TC-986", "FSpec-FR-492-AC-8")]
#[trace("TC-1329", "FR-529-AC-12")]
#[test]
fn trust_is_the_weakest_deciding_premise_and_certified_is_never_read_from_bytes() {
    let declaration = declaration();
    let mut request = request_for(&declaration);
    let key = key_of(&declaration, INITIALIZATION);
    set_entry(
        &mut request,
        INITIALIZATION,
        json!({
            "request_index": INITIALIZATION,
            "backend": "acme",
            "kind": key.kind.as_str(),
            "result": "proved",
            "basis": {"type": "exhaustive"},
            "certification": "trusted",
        }),
    );
    let limits = ReadLimits::default();
    let admitted = read_declared(
        &declaration,
        &serde_json::to_vec(&request).expect("bytes"),
        &limits,
    )
    .expect("admitted");
    let trusted = settle_declared(&declaration, &admitted, Budget::default()).expect("settles");
    assert_eq!(trusted.value, PlannerValue::Proved);
    assert_eq!(trusted.certification, Some(Certification::Trusted));

    // Every entry certified: read from bytes, each is uncertified, so the
    // item is uncertified and never certified.
    let all_certified = settled(&declaration, &request_for(&declaration));
    assert_eq!(
        all_certified.certification,
        Some(Certification::Uncertified)
    );
    assert!(all_certified
        .slots
        .iter()
        .filter(|slot| slot.value == SlotValue::Label(ItemLabel::Proved) && slot.slot != FAIRNESS)
        .all(|slot| slot.certification == Some(Certification::Uncertified)));

    // Only a record built in process keeps `certified`.
    let mut in_process = read(&declaration, &request_for(&declaration)).expect("admitted");
    for (index, derived) in declaration.slots.iter().enumerate() {
        if let SlotKey::Item(key) = &derived.key {
            if derived.backing == SlotBacking::Item {
                let item = PremiseItem {
                    key: key.clone(),
                    request_index: index as u64,
                    bounds: Vec::new(),
                };
                let record =
                    TerminalRecord::proved(RequestIndex::new(index), BackendId::new("core"), 1);
                in_process.slots[index].fill =
                    SlotFill::Result(Box::new(PremiseResult::from_record(item, record)));
            }
        }
    }
    let certified = settle_declared(&declaration, &in_process, Budget::default()).expect("settles");
    assert_eq!(certified.certification, Some(Certification::Certified));
}

// ---- case 9; FR-492-AC-9 ---------------------------------------------------

#[trace("FSpec-TC-986", "FSpec-FR-492-AC-9")]
#[trace("TC-1329", "FR-529-AC-4")]
#[test]
fn a_search_step_bound_below_the_slot_count_settles_incomplete_naming_max_steps() {
    let declaration = declaration();
    let mut request = request_for(&declaration);
    request["limits"] = json!({"max_steps": 2});
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Incomplete);
    let wire = result.to_wire().expect("wire");
    assert_eq!(wire["value"], "incomplete");
    assert_eq!(wire["basis"], "unavailable");
    assert_eq!(
        wire["cause"],
        json!({
            "type": "limit-reached",
            "limit": "max_steps",
            "value": 2,
            "setting": "planner.max_steps",
        })
    );
    // A budget equal to the slot count completes.
    request["limits"] = json!({"max_steps": 7});
    assert_eq!(settled(&declaration, &request).value, PlannerValue::Proved);
    // The other stops stay distinct: unsupported and an exhausted premise
    // bound are the slot's own causes, not `max_steps`.
    assert_ne!(
        settled(&declaration, &request).value,
        PlannerValue::Incomplete
    );
}

// ---- FSpec FR-331-AC-65: the producer's guard cause --------------------------

/// No provider's result entry carries `provider-answer-unconfirmed`, whatever
/// item kind the entry answers and whatever the provider's origin: the reader
/// refuses it `invalid_result`/`unknown-cause` at `/cause/type`, and the
/// plugin cause reader and `from_plugin_inconclusive` refuse it as FSL-only.
#[trace("FR-1044-AC-13")]
#[trace("FSpec-FR-331-AC-65")]
#[test]
fn provider_answer_unconfirmed_is_refused_in_every_provider_entry() {
    let cause = json!({"type": "provider-answer-unconfirmed", "premise": 1});
    assert!(matches!(
        read_plugin_inconclusive_cause(&cause).expect("bounded cause read"),
        Err(PluginResultRefusal::FslOnlyCause(
            FslOnlyCause::ProviderAnswerUnconfirmed
        ))
    ));
    for kind in [
        "composition",
        "operation-contract",
        "temporal-satisfaction",
        "value-validity",
    ] {
        let entry = json!({
            "request_index": 0,
            "backend": "verus",
            "kind": kind,
            "result": "inconclusive",
            "cause": cause,
        });
        for origin in [ProviderParty::FirstParty, ProviderParty::ThirdParty] {
            let refusal = read_entry(&entry, 4, origin).expect_err("refused");
            assert_eq!(refusal.pointer, "/cause/type", "{kind}");
            assert_eq!(refusal.cause, EntryCause::UnknownCause, "{kind}");
            assert_eq!(refusal.cause.code(), "invalid_result", "{kind}");
        }
    }
    let unconfirmed = InconclusiveCause::ProviderAnswerUnconfirmed { premise: 1 };
    assert!(matches!(
        TerminalRecord::from_plugin_inconclusive(
            RequestIndex::new(0),
            BackendId::new("verus"),
            InconclusiveCause::ProviderAnswerUnconfirmed { premise: 1 },
        ),
        Err(refused)
            if matches!(
                refused.refusal,
                PluginResultRefusal::FslOnlyCause(FslOnlyCause::ProviderAnswerUnconfirmed)
            )
    ));
    // The producer writes it, with its premise, in the outcome document's
    // own spelling (`kind`, FSpec FR-621); a provider's entry spells the
    // member `type` (FSpec FR-331), which the readers above refuse.
    let mut record =
        TerminalRecord::inconclusive(RequestIndex::new(0), BackendId::new("en-1"), unconfirmed);
    let item = serde_json::to_value(fsl_replay_outcome::outcome::OutcomeItem::from_terminal(
        &mut record,
    ))
    .expect("the item serializes");
    assert_eq!(
        item["cause"],
        json!({"kind": "provider-answer-unconfirmed", "premise": 1})
    );
}

// ---- case 10; FR-492-AC-10; FR-529-AC-10 -----------------------------------

#[trace("TC-1329", "FR-529-AC-10")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-10")]
#[test]
fn planner_only_causes_are_refused_in_every_provider_entry_and_written_by_the_planner() {
    for (cause, only) in [
        (
            json!({"type": "premise-unproved", "premise": 3, "result": "absent"}),
            FslOnlyCause::PremiseUnproved,
        ),
        (
            json!({"type": "transfer-not-preserving", "reason": "fragment", "operator": "previous"}),
            FslOnlyCause::TransferNotPreserving,
        ),
    ] {
        assert!(matches!(
            read_plugin_inconclusive_cause(&cause).expect("bounded cause read"),
            Err(PluginResultRefusal::FslOnlyCause(found)) if found == only
        ));
        let entry = json!({
            "request_index": 0,
            "backend": "verus",
            "kind": "operation-contract",
            "result": "inconclusive",
            "cause": cause,
        });
        for origin in [ProviderParty::FirstParty, ProviderParty::ThirdParty] {
            let refusal = read_entry(&entry, 4, origin).expect_err("refused");
            assert_eq!(refusal.item_index, 4);
            assert_eq!(refusal.pointer, "/cause/type");
            assert_eq!(refusal.cause, EntryCause::UnknownCause);
            assert_eq!(refusal.cause.code(), "invalid_result");
        }
    }

    let unproved = PlannerCause::Inconclusive(InconclusiveCause::PremiseUnproved {
        premise: 3,
        result: PremiseOutcome::Assumption,
    });
    assert_eq!(
        unproved.to_wire().expect("wire"),
        (
            "cause",
            json!({"type": "premise-unproved", "premise": 3, "result": "assumption"})
        )
    );
    let reasons = [
        (
            TransferReason::Fragment {
                operator: "previous".to_owned(),
            },
            json!({"type": "transfer-not-preserving", "reason": "fragment", "operator": "previous"}),
        ),
        (
            TransferReason::StutterClosure,
            json!({"type": "transfer-not-preserving", "reason": "stutter-closure"}),
        ),
    ];
    for (reason, expected) in reasons {
        let cause = PlannerCause::Inconclusive(InconclusiveCause::TransferNotPreserving { reason });
        assert_eq!(cause.to_wire().expect("wire"), ("cause", expected));
    }
    let fairness = PlannerCause::Inconclusive(InconclusiveCause::TransferNotPreserving {
        reason: TransferReason::Fairness {
            constraint: weak_each(),
        },
    });
    let (_, wire) = fairness.to_wire().expect("wire");
    assert_eq!(wire["reason"], "fairness");
    assert_eq!(wire["constraint"]["kind"], "weak");
    assert_eq!(wire["constraint"]["granularity"], "each");
}

#[trace("FSpec-FR-331-AC-87")]
#[test]
fn retained_uncertified_proof_serializes_the_original_basis_and_certification() {
    let fixture = FixtureContext::new();
    let source = RetainedOutput::admit(
        TerminalValue::Proved {
            basis: ProofBasis::BoundedComplete { depth: 7 },
            certification: Certification::Trusted,
        },
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the native proof fits the fixture storage");
    let proof = RetainedUncertifiedProof::new(source).expect("an uncertified proof source");
    let cause = PlannerCause::Inconclusive(InconclusiveCause::RetainedProofNotCertified(proof));

    assert_eq!(
        cause.to_wire().expect("wire"),
        (
            "cause",
            json!({
                "type": "proof-not-certified",
                "basis": {"type": "bounded-complete", "depth": 7},
                "certification": "trusted",
            })
        )
    );
}

#[trace("FR-529-AC-12", "FSpec-FR-492-AC-8", "FSpec-FR-331-AC-87")]
#[test]
fn retained_shared_byte_cap_serializes_effective_uncertified_certification() {
    let fixture = FixtureContext::new();
    let source = RetainedOutput::admit(
        TerminalValue::Proved {
            basis: ProofBasis::BoundedComplete { depth: 7 },
            certification: Certification::Certified,
        },
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the native proof fits the fixture storage");
    let original_basis = source.proof_view().expect("original proof").0;
    let capped = TerminalValue::Shared(Arc::clone(&source)).cap_certification_from_bytes();
    let (basis, certification) = capped.proof_view().expect("capped proof view");
    assert!(std::ptr::eq(basis, original_basis));
    assert_eq!(certification, Certification::Uncertified);
    assert_eq!(
        source.proof_view().expect("source proof").1,
        Certification::Certified
    );

    let capped = RetainedOutput::admit(capped, fixture.bounds(), fixture.storage())
        .expect("the capped proof fits the same fixture storage");
    let proof = RetainedUncertifiedProof::new(capped)
        .expect("the effective byte-read proof is uncertified");
    let cause = PlannerCause::Inconclusive(InconclusiveCause::RetainedProofNotCertified(proof));

    assert_eq!(
        cause.to_wire().expect("wire"),
        (
            "cause",
            json!({
                "type": "proof-not-certified",
                "basis": {"type": "bounded-complete", "depth": 7},
                "certification": "uncertified",
            })
        )
    );
}

// ---- case 11; FR-492-AC-11; FR-529-AC-11 -----------------------------------

#[trace("TC-1329", "FR-529-AC-11")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-11", "FSpec-TC-982")]
#[test]
fn a_clause_outside_the_fragment_is_not_preserved_whatever_the_premises() {
    for operator in ["interval", "previous"] {
        let mut declaration = declaration();
        declaration
            .clause
            .as_mut()
            .expect("a clause")
            .fragment_operator = Some(operator.to_owned());
        let result = settled(&declaration, &request_for(&declaration));
        assert_eq!(result.value, PlannerValue::Inconclusive);
        assert!(matches!(
            result.cause.as_deref(),
            Some(PlannerCause::Inconclusive(
                InconclusiveCause::TransferNotPreserving {
                    reason: TransferReason::Fragment { operator: actual }
                }
            )) if actual == operator
        ));
        let wire = result.to_wire().expect("wire");
        assert_eq!(wire["cause"]["reason"], "fragment");
        assert_eq!(wire["cause"]["operator"], operator);
        assert_eq!(wire["basis"], "unsettled");
    }
}

// ---- case 12; FR-492-AC-12 -------------------------------------------------

#[trace("FSpec-TC-986", "FSpec-FR-492-AC-12")]
#[test]
fn a_model_claim_naming_an_unsupplied_assumption_is_premise_unproved() {
    let declaration = declaration();
    let mut admitted = read(&declaration, &request_for(&declaration)).expect("admitted");
    let SlotFill::Result(claim) = &mut admitted.slots[MODEL_CLAIM].fill else {
        panic!("the model claim is filled");
    };
    claim.model_claim_assumptions = ["Fair".to_owned()].into();
    let result = settle_declared(&declaration, &admitted, Budget::default()).expect("settles");
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert_eq!(
        premise(&result),
        Some((
            MODEL_CLAIM as u64,
            PremiseOutcome::Label(ItemLabel::Inconclusive)
        ))
    );
    // An environment record of that name supplies it.
    let SlotFill::Record(record) = &mut admitted.slots[ENVIRONMENT].fill else {
        panic!("the environment slot is filled");
    };
    record.name = "Fair".to_owned();
    let SlotFill::Result(claim) = &mut admitted.slots[MODEL_CLAIM].fill else {
        panic!("the model claim is filled");
    };
    claim.model_claim_assumptions = ["Fair".to_owned()].into();
    let result = settle_declared(&declaration, &admitted, Budget::default()).expect("settles");
    assert_eq!(result.value, PlannerValue::Proved);
}

// ---- FR-529-AC-3: progress and fairness correspondence --------------------

#[trace("TC-1329", "FR-529-AC-3")]
#[trace("FSpec-TC-982", "FSpec-FR-488-AC-4")]
#[test]
fn a_not_proved_no_divergence_result_is_premise_unproved_naming_its_slot() {
    let declaration = declaration();
    let mut request = request_for(&declaration);
    set_entry(
        &mut request,
        NO_DIVERGENCE,
        entry_of(
            &key_of(&declaration, NO_DIVERGENCE),
            NO_DIVERGENCE,
            json!({"result": "inconclusive", "cause": {"type": "induction-not-closed", "depth": 3}}),
        ),
    );
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert_eq!(
        premise(&result),
        Some((
            NO_DIVERGENCE as u64,
            PremiseOutcome::Label(ItemLabel::Inconclusive)
        ))
    );
}

#[trace("TC-1329", "FR-529-AC-3")]
#[trace("FSpec-TC-982", "FSpec-FR-488-AC-4")]
#[test]
fn a_constraint_stronger_than_every_scheduling_premise_fails_the_fairness_slot() {
    let strong = constraint(FairnessKind::Strong, FairnessGranularity::Each);
    let declaration = declaration_with(true, &strong);
    let result = settled(&declaration, &request_for(&declaration));
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert_eq!(
        premise(&result),
        Some((
            FAIRNESS as u64,
            PremiseOutcome::Label(ItemLabel::Inconclusive)
        ))
    );
    assert!(matches!(
        result.slots[FAIRNESS].cause.as_deref(),
        Some(PlannerCause::Inconclusive(InconclusiveCause::TransferNotPreserving {
            reason: TransferReason::Fairness { constraint },
        })) if *constraint == strong
    ));
    let wire = result.to_wire().expect("wire");
    assert_eq!(
        wire["slots"][FAIRNESS]["cause"]["type"],
        "transfer-not-preserving"
    );
    assert_eq!(wire["slots"][FAIRNESS]["cause"]["reason"], "fairness");
    assert_eq!(wire["cause"]["premise"], 6);
}

#[trace("TC-1329", "FR-529-AC-3")]
#[test]
#[trace("FSpec-FR-362-AC-9")]
fn fairness_implication_follows_the_kind_and_granularity_rule() {
    use FairnessGranularity::{Each, Whole};
    use FairnessKind::{Strong, Weak};
    let supplies = |kind, granularity| {
        EnvSupplies::Fairness(SchedulingPremise {
            constraint: constraint(kind, granularity),
            operation: inc(),
        })
    };
    let cases = [
        // (supplied, needed, implied)
        ((Weak, Whole), (Weak, Whole), true),
        ((Weak, Whole), (Weak, Each), false),
        ((Weak, Whole), (Strong, Whole), false),
        ((Weak, Whole), (Strong, Each), false),
        ((Weak, Each), (Weak, Whole), false),
        ((Weak, Each), (Weak, Each), true),
        ((Weak, Each), (Strong, Whole), false),
        ((Weak, Each), (Strong, Each), false),
        ((Strong, Whole), (Weak, Whole), true),
        ((Strong, Whole), (Weak, Each), false),
        ((Strong, Whole), (Strong, Whole), true),
        ((Strong, Whole), (Strong, Each), false),
        ((Strong, Each), (Weak, Whole), true),
        ((Strong, Each), (Weak, Each), true),
        ((Strong, Each), (Strong, Whole), true),
        ((Strong, Each), (Strong, Each), true),
    ];
    for ((supplied_kind, supplied_granularity), (needed_kind, needed_granularity), implied) in cases
    {
        assert_eq!(
            supplies(supplied_kind, supplied_granularity)
                .implies(&inc(), &constraint(needed_kind, needed_granularity)),
            implied,
            "{supplied_kind:?} {supplied_granularity:?} => {needed_kind:?} {needed_granularity:?}"
        );
    }
    // Another operation is not implied, and an assumption supplies no
    // scheduling.
    let elsewhere = OperationRef {
        context: node("Counter"),
        operation: "dec".to_owned(),
    };
    assert!(!supplies(Strong, Each).implies(&elsewhere, &weak_each()));
    assert!(!EnvSupplies::Assumption(node("N")).implies(&inc(), &weak_each()));
}

// ---- case 13; FR-529-AC-12 ------------------------------------------------

#[trace("TC-1329", "FR-529-AC-12")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-5")]
#[test]
fn a_fairness_slot_with_no_frame_binding_is_not_implied() {
    // Remove inc's frame binding: the scheduling premise no longer implies
    // the constraint.
    let mut declaration = declaration();
    declaration.slots[FRAME].operation = None;
    let result = settled(&declaration, &request_for(&declaration));
    assert!(matches!(
        result.slots[FAIRNESS].cause.as_deref(),
        Some(PlannerCause::Inconclusive(InconclusiveCause::TransferNotPreserving {
            reason: TransferReason::Fairness { constraint },
        })) if *constraint == weak_each()
    ));
}

// ---- step 1 and step 2 of admission ----------------------------------------

#[trace("TC-1329", "FR-529-AC-6")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-2")]
#[test]
fn the_document_and_its_members_are_checked_first() {
    let declaration = declaration();
    let bytes = |text: &str| {
        read_declared(&declaration, text.as_bytes(), &ReadLimits::default()).expect_err("refused")
    };
    let cause = |refusal: RequestRefusal| (refusal.code(), refusal.cause(), refusal.pointer());
    assert_eq!(
        cause(bytes("{")),
        ("invalid_runtime_input", "malformed-json", String::new())
    );
    assert_eq!(
        cause(bytes("[]")),
        ("invalid_runtime_input", "malformed-json", String::new())
    );
    assert_eq!(
        cause(bytes(r#"{"format":"a","format":"b"}"#)),
        (
            "invalid_runtime_input",
            "duplicate-member",
            "/format".to_owned()
        )
    );
    assert_eq!(
        cause(bytes("{}")),
        (
            "invalid_runtime_input",
            "missing-member",
            "/format".to_owned()
        )
    );

    let mut extra = request_for(&declaration);
    extra["zeta"] = json!(1);
    assert_eq!(
        refusal(&declaration, &extra),
        (
            "invalid_runtime_input",
            "unknown-member",
            "/zeta".to_owned()
        )
    );
    // A guarantee item has no pool.
    let mut pool = request_for(&declaration);
    pool["guarantees"] = json!([]);
    assert_eq!(
        refusal(&declaration, &pool),
        (
            "invalid_runtime_input",
            "unknown-member",
            "/guarantees".to_owned()
        )
    );
    let mut format = request_for(&declaration);
    format["format"] = json!("filament.planner-settlement/v2");
    assert_eq!(refusal(&declaration, &format), invalid("/format"));
    let mut node = request_for(&declaration);
    node["item"]["node"] = node_key_json(&self::node("Other"));
    assert_eq!(refusal(&declaration, &node), invalid("/item/node"));
    let mut role = request_for(&declaration);
    role["item"]["role"] = json!("composition");
    assert_eq!(refusal(&declaration, &role), invalid("/item/role"));
    let mut limits = request_for(&declaration);
    limits["limits"] = json!({"max_steps": "many"});
    assert_eq!(
        refusal(&declaration, &limits),
        (
            "invalid_runtime_input",
            "wrong-value-kind",
            "/limits/max_steps".to_owned()
        )
    );

    let tight = ReadLimits { input_bytes: 8 };
    let over = read_declared(
        &declaration,
        &serde_json::to_vec(&request_for(&declaration)).expect("bytes"),
        &tight,
    )
    .expect_err("over the reader bound");
    assert_eq!(over.code(), "stage_limit_exceeded");
}

#[trace("TC-1329", "FR-529-AC-6")]
#[test]
fn an_environment_record_that_differs_from_its_member_is_invalid_value() {
    let declaration = declaration();
    for edit in [
        |record: &mut Value| record["name"] = json!("F"),
        |record: &mut Value| record["supplier"] = json!("someone"),
        |record: &mut Value| record["supplies"]["fairness"]["kind"] = json!("strong"),
        |record: &mut Value| record["supplies"]["fairness"]["operation"] = json!("dec"),
    ] {
        let mut request = request_for(&declaration);
        edit(&mut request["slots"][ENVIRONMENT]["record"]);
        assert_eq!(refusal(&declaration, &request), invalid("/slots/4/record"));
    }
}

#[trace("TC-1329", "FR-529-AC-6")]
#[test]
fn a_composition_whose_rule_is_not_assume_guarantee_is_refused_at_admission() {
    let mut declaration = declaration();
    declaration.role = ItemRole::Composition;
    declaration.rule = Some("interface".to_owned());
    let mut request = request_for(&declaration);
    request["item"]["role"] = json!("composition");
    assert_eq!(refusal(&declaration, &request), invalid("/item/role"));
}

// ---- FR-529-AC-13: premise items and result entries ----------------------

#[trace("TC-1329", "FR-529-AC-13")]
#[test]
fn every_derived_item_reads_back_with_an_equal_slot_key() {
    let declaration = declaration();
    for (index, derived) in declaration.slots.iter().enumerate() {
        let SlotKey::Item(key) = &derived.key else {
            continue;
        };
        let item = read_premise_item(&item_json(key, index)).expect("the item reads");
        assert_eq!(&item.key, key, "slot {index}");
        assert_eq!(item.request_index, index as u64);
        assert_eq!(item.key.identity().unwrap(), key.identity().unwrap());
    }
    // A bounded extent keeps its bounds beside the key.
    let mut bounded = item_json(&key_of(&declaration, MODEL_CLAIM), 0);
    bounded["extent"] = json!({"classification": "bounded", "bounds": [{"domain": 1}]});
    let item = read_premise_item(&bounded).expect("reads");
    assert_eq!(item.key.extent, ExtentClass::Bounded);
    assert_eq!(item.bounds, vec![json!({"domain": 1})]);
}

#[trace("TC-1329", "FR-529-AC-13")]
#[test]
fn a_malformed_slot_key_member_is_refused_and_other_members_are_skipped() {
    let key = key_of(&declaration(), TRANSITION);
    let mut item = item_json(&key, 2);
    item["limits"] = json!({"max_cases": 9});
    item["check"] = json!({"limits": {"max_cases": 9}});
    assert!(read_premise_item(&item).is_ok());

    let fault = |edit: fn(&mut Value)| {
        let mut item = item_json(&key, 2);
        edit(&mut item);
        let fault = read_premise_item(&item).expect_err("refused");
        (fault.cause.as_str(), fault.pointer)
    };
    assert_eq!(
        fault(|item| item["claim"]["node"] = json!("n")),
        ("wrong-value-kind", "/claim/node".to_owned())
    );
    assert_eq!(
        fault(|item| {
            item.as_object_mut().expect("item").remove("kind");
        }),
        ("missing-member", "/kind".to_owned())
    );
    assert_eq!(
        fault(|item| item["kind"] = json!("nonsense")),
        ("invalid-value", "/kind".to_owned())
    );
    assert_eq!(
        fault(|item| item["temporal"] = json!({})),
        ("invalid-value", "/temporal".to_owned())
    );
    assert_eq!(
        fault(|item| item["correspondence"]["operation"] = json!(3)),
        ("wrong-value-kind", "/correspondence/operation".to_owned())
    );
    assert_eq!(
        fault(|item| item["premises"] = json!([])),
        ("invalid-value", "/premises".to_owned())
    );
    assert_eq!(
        fault(|item| item["extent"]["classification"] = json!("both")),
        ("invalid-value", "/extent/classification".to_owned())
    );
    assert_eq!(
        fault(|item| item["request_index"] = json!(-1)),
        ("invalid-value", "/request_index".to_owned())
    );
    // A temporal member on a model claim: a bad `stutter_closure`.
    let claim = key_of(&declaration(), MODEL_CLAIM);
    let mut item = item_json(&claim, 0);
    item["temporal"]["stutter_closure"] = json!(false);
    let fault = read_premise_item(&item).expect_err("refused");
    assert_eq!(fault.pointer, "/temporal/stutter_closure");
}

fn entry_defect(entry: &Value, origin: ProviderParty) -> (String, EntryCause) {
    let refusal = read_entry(entry, 0, origin).expect_err("the entry is refused");
    (refusal.pointer, refusal.cause)
}

fn base(result: &str) -> Value {
    json!({
        "request_index": 0,
        "backend": "verus",
        "kind": "operation-contract",
        "result": result,
    })
}

fn with(mut entry: Value, members: Value) -> Value {
    for (name, value) in members.as_object().expect("members").clone() {
        entry[name] = value;
    }
    entry
}

#[trace("FSpec-FR-419-AC-6")]
#[test]
fn incomplete_schedulability_entries_read_and_bind_task_search_frontiers() {
    let identity = json!({
        "node_id": super::key::node_value(&node("Task"))
            .expect("node identity writes"),
        "model": "app@1",
        "ordinal": 0
    });
    let search = json!({
        "type": "task-search-frontier",
        "identity": identity,
        "nodes": [{
            "state": {"key": "0000000000000000000000000000000000000000000000000000000000000000"},
            "depth": 0,
            "zone": [[{"bound": "0", "strict": false}]],
            "expanded": false
        }],
        "edges": [],
        "frontier": [{"node": 0, "reason": "work-limit", "open": ["successors"]}],
        "limit": {"type": "limit-reached", "limit": "max_steps", "value": 1, "setting": "max_steps"}
    });
    let entry = with(
        base("incomplete"),
        json!({
            "kind": "schedulability",
            "cause": {"type": "limit-reached", "limit": "max_steps", "value": 1, "setting": "max_steps"},
            "task_search": search
        }),
    );
    let read = read_entry(&entry, 0, ProviderParty::FirstParty).expect("task search reads");
    let evidence = read.task_search.expect("task search is retained");
    assert_eq!(evidence.nodes.len(), 1);
    assert_eq!(evidence.frontier[0].reason, "work-limit");
    assert_eq!(evidence.limit.expect("limit evidence").value, 1);

    let mut mismatched = entry.clone();
    mismatched["task_search"]["limit"]["value"] = json!(2);
    assert_eq!(
        entry_defect(&mismatched, ProviderParty::FirstParty).0,
        "/task_search"
    );

    let mut unreachable = entry;
    unreachable["task_search"]["nodes"][0]["expanded"] = json!(true);
    assert_eq!(
        entry_defect(&unreachable, ProviderParty::FirstParty).0,
        "/task_search/frontier/node"
    );
}

/// FSpec FR-418's DBM entry has one reader (`shared_wire::DbmBound`), so a task
/// search zone bound that is no canonical integer string is refused at its
/// `bound`, where the hand-written reader once admitted any non-empty text.
#[trace("FSpec-FR-418")]
#[test]
fn a_task_search_zone_bound_is_read_by_the_shared_dbm_entry() {
    let identity = json!({
        "node_id": super::key::node_value(&node("Task"))
            .expect("node identity writes"),
        "model": "app@1",
        "ordinal": 0
    });
    let entry = |bound: &str| {
        with(
            base("incomplete"),
            json!({
                "kind": "schedulability",
                "cause": {"type": "bounded-search-incomplete", "reason": "unresolved-dynamics"},
                "task_search": {
                    "type": "task-search-frontier",
                    "identity": identity,
                    "nodes": [{"state": {"key": "0000000000000000000000000000000000000000000000000000000000000000"}, "depth": 0, "zone": [[{"bound": bound, "strict": false}]], "expanded": false}],
                    "edges": [],
                    "frontier": [{"node": 0, "reason": "unresolved-choice", "open": ["demand"]}]
                }
            }),
        )
    };
    read_entry(&entry("-4"), 0, ProviderParty::FirstParty).expect("a canonical bound reads");
    for bound in ["01", "-0"] {
        let (pointer, cause) = entry_defect(&entry(bound), ProviderParty::FirstParty);
        assert!(pointer.ends_with("/bound"), "{bound}: {pointer}");
        assert_eq!(cause, EntryCause::InvalidValue, "{bound}");
    }
}

#[trace("FSpec-FR-419-AC-6")]
#[test]
fn unresolved_task_search_requires_the_unresolved_dynamics_cause() {
    let identity = json!({
        "node_id": super::key::node_value(&node("Task"))
            .expect("node identity writes"),
        "model": "app@1",
        "ordinal": 0
    });
    let entry = with(
        base("incomplete"),
        json!({
            "kind": "schedulability",
            "cause": {"type": "bounded-search-incomplete", "reason": "unresolved-dynamics"},
            "task_search": {
                "type": "task-search-frontier",
                "identity": identity,
                "nodes": [{"state": {"key": "0000000000000000000000000000000000000000000000000000000000000000"}, "depth": 0, "zone": [[{"bound": "0", "strict": false}]], "expanded": false}],
                "edges": [],
                "frontier": [{"node": 0, "reason": "unresolved-choice", "open": ["demand"]}]
            }
        }),
    );
    let read = read_entry(&entry, 0, ProviderParty::FirstParty).expect("unresolved frontier reads");
    assert!(read
        .task_search
        .expect("task search is retained")
        .limit
        .is_none());

    let mut timed_out = entry;
    timed_out["cause"] = json!({"type": "timed-out"});
    assert_eq!(
        entry_defect(&timed_out, ProviderParty::FirstParty).0,
        "/task_search"
    );
}

#[trace("TC-1329", "FR-529-AC-13")]
#[test]
fn a_result_entry_is_refused_at_its_first_defect_in_the_reading_order() {
    let first = ProviderParty::FirstParty;
    // 1 to 2.
    assert_eq!(
        entry_defect(&json!(1), first),
        (String::new(), EntryCause::WrongValueKind)
    );
    assert_eq!(
        entry_defect(&json!({}), first),
        ("/result".to_owned(), EntryCause::MissingMember)
    );
    assert_eq!(
        entry_defect(&json!({"result": 1}), first),
        ("/result".to_owned(), EntryCause::WrongValueKind)
    );
    assert_eq!(
        entry_defect(&json!({"result": "nope"}), first),
        ("/result".to_owned(), EntryCause::InvalidValue)
    );
    // 3.
    assert_eq!(
        entry_defect(
            &with(base("measured"), json!({"basis": {"type": "exhaustive"}})),
            first
        ),
        ("/basis".to_owned(), EntryCause::MeasuredWithTruth)
    );
    assert_eq!(
        entry_defect(&with(base("measured"), json!({"truth": true})), first),
        ("/truth".to_owned(), EntryCause::MeasuredWithTruth)
    );
    // 4 before 5.
    let mut missing = base("tested");
    missing
        .as_object_mut()
        .expect("entry")
        .remove("request_index");
    missing["zeta"] = json!(1);
    assert_eq!(
        entry_defect(&missing, first),
        ("/request_index".to_owned(), EntryCause::MissingMember)
    );
    assert_eq!(
        entry_defect(
            &with(base("proved"), json!({"basis": {"type": "exhaustive"}})),
            first
        ),
        ("/certification".to_owned(), EntryCause::MissingMember)
    );
    // 5.
    assert_eq!(
        entry_defect(
            &with(
                base("refuted"),
                json!({"counterexample": 0, "certification": 7})
            ),
            first
        ),
        ("/certification".to_owned(), EntryCause::UnknownMember)
    );
    assert_eq!(
        entry_defect(
            &with(
                base("unsupported"),
                json!({"cause": {"type": "missing-confidence"}, "diagnostic": {}})
            ),
            first
        ),
        ("/diagnostic".to_owned(), EntryCause::UnknownMember)
    );
    // 6.
    let proved = |certification: Value, basis: Value| {
        with(
            base("proved"),
            json!({"basis": basis, "certification": certification}),
        )
    };
    let exhaustive = json!({"type": "exhaustive"});
    assert_eq!(
        entry_defect(&proved(json!(7), exhaustive.clone()), first),
        ("/certification".to_owned(), EntryCause::WrongValueKind)
    );
    assert_eq!(
        entry_defect(&proved(json!("bogus"), exhaustive.clone()), first),
        ("/certification".to_owned(), EntryCause::InvalidValue)
    );
    assert_eq!(
        entry_defect(
            &proved(json!("certified"), exhaustive.clone()),
            ProviderParty::ThirdParty
        ),
        (
            "/certification".to_owned(),
            EntryCause::CertificationMismatch {
                expected: Some(Certification::Trusted),
                actual: Certification::Certified
            }
        )
    );
    assert_eq!(
        entry_defect(&proved(json!("trusted"), exhaustive.clone()), first),
        (
            "/certification".to_owned(),
            EntryCause::CertificationMismatch {
                expected: None,
                actual: Certification::Trusted
            }
        )
    );
    assert_eq!(
        entry_defect(
            &proved(
                json!("certified"),
                json!({"type": "inductive-solver", "method": "inductive-enclosure"})
            ),
            first
        ),
        (
            "/certification".to_owned(),
            EntryCause::CertificationMismatch {
                expected: Some(Certification::Uncertified),
                actual: Certification::Certified
            }
        )
    );
    // 7: the basis or cause first, then the other members in name order.
    assert_eq!(
        entry_defect(&proved(json!("certified"), json!({"type": "nope"})), first),
        ("/basis/type".to_owned(), EntryCause::UnknownCause)
    );
    assert_eq!(
        entry_defect(
            &proved(
                json!("certified"),
                json!({"type": "exact-value", "value": "1"})
            ),
            first
        ),
        (
            "/basis/type".to_owned(),
            EntryCause::UnsupportedFeature {
                feature: "exact-value".to_owned()
            }
        )
    );
    assert_eq!(
        entry_defect(
            &with(
                proved(json!("certified"), exhaustive.clone()),
                json!({"certificate": {}, "kind": "bogus"})
            ),
            first
        ),
        (
            "/certificate".to_owned(),
            EntryCause::UnsupportedFeature {
                feature: "certificate".to_owned()
            }
        )
    );
    assert_eq!(
        entry_defect(
            &with(
                proved(json!("certified"), exhaustive),
                json!({"kind": "bogus"})
            ),
            first
        ),
        ("/kind".to_owned(), EntryCause::InvalidValue)
    );
    assert_eq!(
        entry_defect(
            &with(
                base("measured"),
                json!({"verdict": {"decision": "accepted"}})
            ),
            first
        ),
        (
            "/verdict".to_owned(),
            EntryCause::UnsupportedFeature {
                feature: "verdict".to_owned()
            }
        )
    );
    assert_eq!(
        entry_defect(
            &with(base("inconclusive"), json!({"cause": {"type": "made-up"}})),
            first
        ),
        ("/cause/type".to_owned(), EntryCause::UnknownCause)
    );
    assert_eq!(
        entry_defect(
            &with(
                base("inconclusive"),
                json!({"cause": {"type": "replay-parity"}})
            ),
            first
        ),
        (
            "/cause/type".to_owned(),
            EntryCause::UnsupportedFeature {
                feature: "replay-parity".to_owned()
            }
        )
    );
}

#[trace("TC-1329", "FR-529-AC-13")]
#[test]
fn every_result_value_reads_into_its_terminal_value() {
    let read = |entry: Value, origin| {
        read_entry(&entry, 0, origin)
            .expect("the entry reads")
            .record
    };
    let first = ProviderParty::FirstParty;
    assert!(matches!(
        read(
            with(
                base("proved"),
                json!({"basis": {"type": "bounded-proof", "checks": 4}, "certification": "certified"})
            ),
            first
        )
        .value(),
        TerminalValue::Proved {
            certification: Certification::Certified,
            ..
        }
    ));
    assert!(matches!(
        read(
            with(
                base("proved"),
                json!({"basis": {"type": "exhaustive"}, "certification": "trusted"})
            ),
            ProviderParty::ThirdParty
        )
        .value(),
        TerminalValue::Proved {
            certification: Certification::Trusted,
            ..
        }
    ));
    assert!(matches!(
        read(base("tested"), first).value(),
        TerminalValue::Tested
    ));
    assert!(matches!(
        read(with(base("refuted"), json!({"counterexample": 0})), first).value(),
        TerminalValue::Refuted
    ));
    assert!(matches!(
        read(
            with(
                base("inconclusive"),
                json!({"cause": {"type": "kani_vacuous_proof"}})
            ),
            first
        )
        .value(),
        TerminalValue::Inconclusive(InconclusiveCause::KaniVacuousProof)
    ));
    assert!(matches!(
        read(
            with(base("incomplete"), json!({"cause": {"type": "timed-out"}})),
            first
        )
        .value(),
        TerminalValue::Incomplete(_)
    ));
    assert!(matches!(
        read(
            with(
                base("incomplete"),
                json!({"cause": {"type": "cancelled", "source": "deadline"}})
            ),
            first
        )
        .value(),
        TerminalValue::Incomplete(_)
    ));
    assert!(matches!(
        read(
            with(
                base("declined"),
                json!({
                    "cause": {"type": "refused"},
                    "diagnostic": {"code": "kani_vacuous_proof", "cause": "x", "detail": {}},
                })
            ),
            first
        )
        .value(),
        TerminalValue::Declined { .. }
    ));
    assert!(matches!(
        read(
            with(
                base("failed"),
                json!({"cause": {"type": "tool-failure", "defect": "crash"}})
            ),
            first
        )
        .value(),
        TerminalValue::Failed
    ));
    assert!(matches!(
        read(
            with(
                base("unsupported"),
                json!({"cause": {"type": "confidence-beyond-precision"}})
            ),
            first
        )
        .value(),
        TerminalValue::Unsupported(_)
    ));
}

#[trace("FSpec-FR-419-AC-6")]
#[test]
fn task_search_state_keys_are_unpadded_base64url() {
    let identity = json!({
        "node_id": super::key::node_value(&node("Task"))
            .expect("node identity writes"),
        "model": "app@1",
        "ordinal": 0
    });
    let entry_with = |key: &str| {
        with(
            base("incomplete"),
            json!({
                "kind": "schedulability",
                "cause": {"type": "bounded-search-incomplete", "reason": "unresolved-dynamics"},
                "task_search": {
                    "type": "task-search-frontier",
                    "identity": identity,
                    "nodes": [{"state": {"key": key}, "depth": 0, "zone": [[{"bound": "0", "strict": false}]], "expanded": false}],
                    "edges": [],
                    "frontier": [{"node": 0, "reason": "unresolved-choice", "open": ["demand"]}]
                }
            }),
        )
    };
    let read = read_entry(&entry_with("_-8"), 0, ProviderParty::FirstParty)
        .expect("an unpadded base64url key reads");
    assert!(matches!(
        read.record.value(),
        fsl_replay_base::proof_result::TerminalValue::Incomplete(
            fsl_replay_base::result::terminal_data::IncompleteCause::UnresolvedDynamics
        )
    ));
    for refused in ["AQ==", "AQ+/", "a", "AR"] {
        assert_eq!(
            entry_defect(&entry_with(refused), ProviderParty::FirstParty).0,
            "/task_search/nodes/0/state/key",
            "{refused}"
        );
    }
}

#[trace("FSpec-FR-419-AC-6")]
#[test]
fn a_certificate_unchecked_cause_reads_without_task_search_evidence() {
    let entry = with(
        base("incomplete"),
        json!({
            "kind": "schedulability",
            "cause": {"type": "bounded-search-incomplete", "reason": "certificate-unchecked"}
        }),
    );
    let read = read_entry(&entry, 0, ProviderParty::FirstParty).expect("the cause reads");
    assert!(matches!(
        read.record.value(),
        TerminalValue::Incomplete(
            fsl_replay_base::result::terminal_data::IncompleteCause::CertificateUnchecked
        )
    ));
    assert!(read.task_search.is_none());
}

// FR-192-AC-9 reader clause is tracked by QSL-2944 and left untagged: the
// only reader refuses every `verdict` at entry (planner/entry.rs).
/// FSpec FR-331-AC-67 (the amended `required` as an exact decimal string): a
/// fixed-N statistical preflight `limit-reached` cause carries `required`,
/// a positive integer as canonical decimal text, which the entry reader
/// admits at any size and the settled wire keeps; a zero, signed,
/// zero-padded or non-text `required` is refused.
#[trace("FSpec-FR-331-AC-67")]
#[test]
fn a_preflight_limit_reached_cause_carries_its_required_count() {
    let declaration = declaration();
    let cause = |required: Value| {
        json!({"result": "incomplete", "cause": {
            "type": "limit-reached",
            "limit": "max_samples",
            "value": 1_000_000,
            "setting": "statistical.max_samples",
            "required": required,
        }})
    };

    for required in ["9210341", "123456789012345678901234567890"] {
        let mut request = request_for(&declaration);
        set_entry(
            &mut request,
            FRAME,
            frame_entry(&declaration, cause(json!(required))),
        );
        let result = settled(&declaration, &request);
        assert_eq!(result.value, PlannerValue::Incomplete);
        assert_eq!(
            result.to_wire().expect("wire")["cause"],
            json!({
                "type": "limit-reached",
                "limit": "max_samples",
                "value": 1_000_000,
                "setting": "statistical.max_samples",
                "required": required,
            })
        );
    }

    for required in [
        json!(""),
        json!("0"),
        json!("-5"),
        json!("007"),
        json!("1.5"),
        json!(9_210_341),
    ] {
        let mut refused = request_for(&declaration);
        set_entry(
            &mut refused,
            FRAME,
            frame_entry(&declaration, cause(required.clone())),
        );
        let (code, _, pointer) = refusal(&declaration, &refused);
        assert_eq!(
            (code, pointer.ends_with("/cause/required")),
            ("invalid_result", true),
            "{required}"
        );
    }
}

/// FSpec FR-331: a `not-stochastic` cause names the identity at fault or an
/// idle tail, never both or neither, and `idle_tail` is `true`.
#[test]
fn a_not_stochastic_cause_names_exactly_one_of_identity_and_idle_tail() {
    let defect = |members: Value| {
        let mut cause = json!({"type": "not-stochastic", "state": {}});
        for (name, value) in members.as_object().expect("members").clone() {
            cause[name] = value;
        }
        entry_defect(
            &with(base("unsupported"), json!({"cause": cause})),
            ProviderParty::FirstParty,
        )
    };
    let at = |pointer: &str| pointer.to_owned();
    assert_eq!(
        defect(json!({})),
        (at("/cause/identity"), EntryCause::MissingMember)
    );
    assert_eq!(
        defect(json!({"identity": {}, "idle_tail": true})),
        (at("/cause/idle_tail"), EntryCause::UnknownMember)
    );
    assert_eq!(
        defect(json!({"idle_tail": false})),
        (at("/cause/idle_tail"), EntryCause::InvalidValue)
    );
    // A well-formed one passes the rule: the reader then refuses the cause as
    // one a result entry does not carry.
    assert_eq!(defect(json!({"idle_tail": true})).0, at("/cause/type"));
}

#[trace("FR-990-AC-16", "FR-990-AC-18")]
#[test]
fn planner_recording_entry_uses_shared_contract_and_preserves_other_kinds() {
    use crate::planner::{EntryCause, ProviderParty};
    use fsl_replay_base::test_support::recording_result_entry as entry;
    let mut value = entry();
    value["request_index"] = json!(0);
    value["backend"] = json!("fsl-analyze");
    value["kind"] = json!("global-conformance");
    value["result"] = json!("tested");
    value
        .as_object_mut()
        .expect("item")
        .remove("unrelated_extension");
    read_entry(&value, 4, ProviderParty::FirstParty).expect("validated recording fields admitted");
    value["obligations"][0]
        .as_object_mut()
        .expect("row")
        .remove("witness");
    let error =
        read_entry(&value, 4, ProviderParty::FirstParty).expect_err("shared missing witness");
    assert_eq!(error.item_index, 4);
    assert_eq!(error.cause, EntryCause::MissingMember);
    assert_eq!(error.pointer, "/obligations/0/witness");
    value["kind"] = json!("composition");
    let error = read_entry(&value, 4, ProviderParty::FirstParty)
        .expect_err("composition does not admit recording members");
    assert_eq!(error.cause, EntryCause::UnknownMember);
    assert_ne!(error.pointer, "/obligations/0/witness");
}
