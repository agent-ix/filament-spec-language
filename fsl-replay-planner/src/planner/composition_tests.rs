// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1330 and FSpec TC-983 and TC-986 over hand-built declarations: an
//! `assume-guarantee` composition of `Producer` and `Consumer` is discharged
//! from the pool, the supplied constraints and the `discharges` records. No
//! source is compiled.

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::check::ExtentClass;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::admitted_fixture::{AdmittedCompositionFixture, CompositionCase};
use super::settle::settle_declared_under;
use super::tests::{
    constraint, declaration as guarantee_declaration, entry_of, invalid, item_json, local, node,
    node_in, node_key_json, premise, proved_entry, read, refusal, request_for as guarantee_request,
    settled, slot, weak_each, PACKAGE,
};
use super::*;
use filament_exact::NodeKey;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use fsl_foundation::RequestIndex;
use fsl_replay_base::outcome::label::ItemLabel;
use fsl_replay_base::proof_result::{
    Certification, CertificationPolicy, InconclusiveCause, PremiseOutcome, ProofBasis,
    TerminalValue,
};
use fsl_replay_settle::TerminalRecord;

const PRODUCER: &str = "producer@1";
const CONSUMER: &str = "consumer@1";
const THIRD: &str = "third@1";

pub(super) const COMPONENT_PRODUCER: usize = 0;
pub(super) const COMPONENT_CONSUMER: usize = 1;
pub(super) const RELY: usize = 2;
pub(super) const LIVENESS: usize = 3;
pub(super) const FAIRNESS: usize = 4;
pub(super) const ENVIRONMENT: usize = 5;

fn subject(package: &str) -> String {
    json::canonical_text(&json!({"package": package, "model": "Model"}))
}

/// A temporal guarantee item of `package`'s clause `label`.
fn guarantee_key(package: &str, label: &str, fairness: &[FairnessConstraint]) -> ItemKey {
    let mut set: Vec<FairnessKey> = fairness
        .iter()
        .map(|constraint| FairnessKey::of(constraint).expect("a fairness key"))
        .collect();
    set.sort();
    ItemKey {
        component_package: Some(package.to_owned()),
        assumptions: Vec::new(),
        claim: OccurrenceKey::new(
            node_in(package, label),
            super::test_values::origin("claim", 0),
        ),
        kind: ClaimKind::TemporalSatisfaction,
        temporal: Some(TemporalKey {
            subject: subject(package),
            item_kind: TemporalItemKind::Formula,
            fairness: set,
            stutter_closure: true,
        }),
        correspondence: None,
        premises: Vec::new(),
        extent: ExtentClass::Unbounded,
    }
}

fn sends() -> ItemKey {
    guarantee_key(PRODUCER, "Sends", &[weak_each()])
}

/// The producer's own component guarantee: not the clause the consumer's
/// premises name, so those premises are discharged from the pool.
fn emits() -> ItemKey {
    guarantee_key(PRODUCER, "Emits", &[weak_each()])
}

fn done() -> ItemKey {
    guarantee_key(CONSUMER, "Done", &[])
}

/// A safety guarantee is not checked over the stutter closure (FR-491).
fn safe() -> ItemKey {
    let mut key = guarantee_key(PRODUCER, "Safe", &[]);
    key.temporal.as_mut().expect("temporal").stutter_closure = false;
    key
}

fn pool_slot(
    role: SlotRole,
    members: &[&str],
    subject: Option<String>,
    peer: Option<NodeKey>,
    start: u64,
) -> DerivedSlot {
    let mut derived = slot(
        role,
        SlotKey::Local(LocalKey {
            role,
            members: members.iter().map(|member| (*member).to_owned()).collect(),
        }),
        SlotBacking::Pool,
        start,
    );
    derived.premise_subject = subject;
    derived.peer_occurrence = peer
        .as_ref()
        .map(|node| OccurrenceKey::new(node.clone(), super::test_values::origin("claim", 0)));
    derived.peer_clause = peer;
    derived
}

fn composition_shell(slots: Vec<DerivedSlot>) -> PlannerDeclaration {
    // Every component package declares no `pre` or `post` clause.
    let contracts = slots
        .iter()
        .enumerate()
        .filter(|(_, derived)| derived.role == SlotRole::ComponentGuarantee)
        .map(|(index, _)| (index, Vec::new()))
        .collect();
    PlannerDeclaration {
        original_requests: Default::default(),
        public_original_requests: Default::default(),
        role: ItemRole::Composition,
        node: node("S"),
        package: PACKAGE.to_owned(),
        rule: Some("assume-guarantee".to_owned()),
        composition_profile: None,
        cyclic: false,
        cycle_guarantees: Vec::new(),
        cycle_guarantee_slots: Vec::new(),
        clause: None,
        relation_sources: Vec::new(),
        relation_node: None,
        environment: vec![EnvironmentMember {
            name: "E".to_owned(),
            supplier: "kernel".to_owned(),
            supplies: EnvSupplies::Assumption(node("N")),
        }],
        slots,
        supplies: vec![weak_each()],
        mismatch: None,
        contracts,
    }
}

/// `Consumer`'s liveness guarantee depends on `Producer`'s `Sends` under
/// `fair weak each` and relies on `Producer`'s safety guarantee `Safe`
/// (FSpec TC-983).
pub(super) fn declaration() -> PlannerDeclaration {
    let mut fairness = pool_slot(SlotRole::Fairness, &["Sends", "inc"], None, None, 40);
    fairness.constraint = Some(weak_each());
    composition_shell(vec![
        slot(
            SlotRole::ComponentGuarantee,
            SlotKey::Item(emits()),
            SlotBacking::Item,
            0,
        ),
        slot(
            SlotRole::ComponentGuarantee,
            SlotKey::Item(done()),
            SlotBacking::Item,
            10,
        ),
        pool_slot(
            SlotRole::Rely,
            &["Done", "Safe"],
            Some(subject(PRODUCER)),
            Some(node_in(PRODUCER, "Safe")),
            20,
        ),
        pool_slot(
            SlotRole::LivenessDependency,
            &["Done", "Sends"],
            Some(subject(PRODUCER)),
            Some(node_in(PRODUCER, "Sends")),
            30,
        ),
        fairness,
        slot(
            SlotRole::Environment,
            local(SlotRole::Environment, "E"),
            SlotBacking::Environment {
                member: Some("E".to_owned()),
            },
            50,
        ),
    ])
}

fn pool_entry(key: &ItemKey, index: usize) -> Value {
    json!({"request": item_json(key, index), "result": proved_entry(key, index)})
}

/// The request for `declaration`: every item slot `proved`, the environment
/// record filled and `pool` as the guarantee pool.
pub(super) fn request(declaration: &PlannerDeclaration, pool: &[ItemKey]) -> Value {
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
                    wire["result"] = pool_entry(key, index);
                }
                (SlotBacking::Environment { member: Some(_) }, _) => {
                    wire["record"] = json!({
                        "name": "E",
                        "supplier": "kernel",
                        "supplies": {"assumption": node_key_json(&node("N"))},
                    });
                }
                _ => {}
            }
            wire
        })
        .collect();
    let guarantees: Vec<Value> = pool
        .iter()
        .enumerate()
        .map(|(at, key)| pool_entry(key, 100 + at))
        .collect();
    json!({
        "format": FORMAT,
        "package": PACKAGE,
        "item": {"role": "composition", "node": node_key_json(&declaration.node)},
        "slots": slots,
        "documents": [],
        "guarantees": guarantees,
    })
}

pub(super) fn positive_pool() -> Vec<ItemKey> {
    vec![sends(), safe()]
}

pub(super) fn with_assumptions(key: &ItemKey, assumptions: &[usize]) -> ItemKey {
    let mut key = key.clone();
    key.assumptions = assumptions
        .iter()
        .map(|index| u64::try_from(*index).expect("slot index"))
        .collect();
    key
}

pub(super) fn selected_cycle() -> (AdmittedCompositionFixture, PlannerDeclaration) {
    let fixture = AdmittedCompositionFixture::new(CompositionCase::CyclicSelected);
    let composition = fixture
        .source
        .checker_record()
        .compositions()
        .first()
        .expect("one selected composition");
    let declaration = PlannerDeclaration::from_package(&fixture.source, composition.node())
        .expect("the exact selected profile admits the cyclic planner declaration");
    (fixture, declaration)
}

fn selected_multi_cycle() -> (AdmittedCompositionFixture, PlannerDeclaration) {
    let fixture = AdmittedCompositionFixture::new(CompositionCase::CyclicMultiSelected);
    let composition = fixture
        .source
        .checker_record()
        .compositions()
        .first()
        .expect("one selected composition");
    let declaration = PlannerDeclaration::from_package(&fixture.source, composition.node())
        .expect("the selected profile admits all source SCCs");
    (fixture, declaration)
}

fn selected_acyclic_prefix() -> (AdmittedCompositionFixture, PlannerDeclaration) {
    let fixture = AdmittedCompositionFixture::new(CompositionCase::AcyclicPrefixSelected);
    let composition = fixture
        .source
        .checker_record()
        .compositions()
        .first()
        .expect("one selected composition");
    let declaration = PlannerDeclaration::from_package(&fixture.source, composition.node())
        .expect("the selected profile admits its cyclic SCC");
    (fixture, declaration)
}

pub(super) fn selected_cycle_request(
    declaration: &PlannerDeclaration,
    guarantees: Vec<Value>,
) -> Value {
    let slots = declaration
        .slots
        .iter()
        .enumerate()
        .map(|(index, derived)| {
            let mut wire = json!({
                "role": derived.role.as_str(),
                "identity": derived.key.to_wire().expect("slot identity"),
            });
            match (&derived.backing, &derived.key) {
                (SlotBacking::Item, SlotKey::Item(_))
                    if derived.role == SlotRole::ComponentGuarantee => {}
                (SlotBacking::Item, SlotKey::Item(key)) => {
                    wire["result"] = pool_entry(key, 500 + index);
                }
                (SlotBacking::Environment { member: Some(_) }, _) => {
                    wire["record"] = json!({
                        "name": "E",
                        "supplier": "kernel",
                        "supplies": {"assumption": node_key_json(&node("N"))},
                    });
                }
                _ => {}
            }
            wire
        })
        .collect::<Vec<_>>();
    json!({
        "format": FORMAT,
        "package": &declaration.package,
        "item": {"role": "composition", "node": node_key_json(&declaration.node)},
        "slots": slots,
        "documents": [],
        "guarantees": guarantees,
    })
}

pub(super) fn cycle_candidate(key: &ItemKey, index: usize, result: &str) -> Value {
    let entry = if result == "proved" {
        proved_entry(key, index)
    } else {
        entry_of(
            key,
            index,
            json!({
                "result": result,
                "cause": {"type": "undecided-successor"},
            }),
        )
    };
    json!({"request": item_json(key, index), "result": entry})
}

/// An FR-331 `counterexamples` entry carrying an FR-364 model-arm bad
/// prefix: a reachable safety violation, a real counterexample on the shared
/// subject (FSpec FR-176 "Failed component check"). `position` tells entries
/// apart.
pub(super) fn safety_counterexamples(index: usize, position: usize) -> Value {
    json!({
        "request_index": index,
        "backend": "en-1",
        "counterexample": {
            "trace": "model", "kind": "formula", "initial_state": 0,
            "prefix": [], "loop": [], "over_binding": null, "interval": null,
            "fairness": [], "trace_position": position,
        },
    })
}

fn refuted_cycle_candidate(key: &ItemKey, index: usize, position: usize) -> Value {
    let entry = entry_of(
        key,
        index,
        json!({"result": "refuted", "counterexample": position}),
    );
    json!({
        "request": item_json(key, index),
        "result": entry,
        "counterexamples": safety_counterexamples(index, position),
    })
}

fn tested_cycle_candidate(key: &ItemKey, index: usize) -> Value {
    let entry = entry_of(key, index, json!({"result": "tested"}));
    json!({"request": item_json(key, index), "result": entry})
}

fn unsupported_cycle_candidate(key: &ItemKey, index: usize) -> Value {
    let entry = entry_of(
        key,
        index,
        json!({
            "result": "unsupported",
            "diagnostic": {
                "code": "unsupported_projection",
                "cause": "tool-unavailable",
                "detail": {"kind": "temporal-satisfaction"},
            },
        }),
    );
    json!({"request": item_json(key, index), "result": entry})
}

fn incomplete_cycle_candidate(key: &ItemKey, index: usize) -> Value {
    let entry = entry_of(
        key,
        index,
        json!({
            "result": "incomplete",
            "cause": {"type": "cancelled", "source": "requested"},
        }),
    );
    json!({"request": item_json(key, index), "result": entry})
}

pub(super) fn authorized_assumptions(key: &ItemKey) -> Vec<usize> {
    key.assumptions
        .iter()
        .map(|index| usize::try_from(*index).expect("slot index"))
        .collect()
}

#[trace("TC-1330", "FR-530-AC-11", "FR-530-AC-12", "FR-530-AC-13")]
#[test]
fn a_selected_cycle_converges_synchronously_with_exact_prior_round_keys() {
    let (_fixture, declaration) = selected_cycle();
    let component_slots = declaration
        .slots
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.role == SlotRole::ComponentGuarantee)
        .collect::<Vec<_>>();
    assert_eq!(component_slots.len(), 2);
    let mut guarantees = Vec::new();
    for (_, slot) in &component_slots {
        let SlotKey::Item(base) = &slot.key else {
            panic!("component guarantee has an item key");
        };
        guarantees.push(cycle_candidate(
            &with_assumptions(base, &[]),
            guarantees.len(),
            "proved",
        ));
    }
    for (_, slot) in &component_slots {
        let SlotKey::Item(base) = &slot.key else {
            panic!("component guarantee has an item key");
        };
        guarantees.push(cycle_candidate(
            &with_assumptions(base, &authorized_assumptions(base)),
            guarantees.len(),
            "proved",
        ));
    }
    let request = selected_cycle_request(&declaration, guarantees);
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Proved);

    let wire = result.to_wire().expect("planner result");
    let discharge = &wire["discharge"];
    assert_eq!(
        discharge["composition_profile"],
        json!({
            "authority": "agent-ix",
            "identity": "filament.composition.guarantee-powerset/v1"
        })
    );
    let iterations = discharge["iterations"].as_array().expect("iterations");
    assert_eq!(iterations.len(), 1, "one SCC group");
    let group = &iterations[0];
    assert_eq!(group["scc"], 0);
    assert_eq!(group["kind"], "cyclic");
    assert_eq!(
        group["component_guarantees"],
        json!(component_slots
            .iter()
            .map(|(index, _)| index)
            .collect::<Vec<_>>())
    );
    let rounds = group["rounds"].as_array().expect("SCC rounds");
    assert_eq!(rounds.len(), 2, "one growth round and one equality round");
    assert_eq!(rounds[0]["round"], 0);
    assert_eq!(rounds[0]["assumptions"], json!([]));
    assert_eq!(rounds[1]["round"], 1);
    assert_eq!(
        rounds[1]["assumptions"],
        json!(component_slots
            .iter()
            .map(|(index, _)| index)
            .collect::<Vec<_>>())
    );
    for (round, iteration) in rounds.iter().enumerate() {
        let results = iteration["results"].as_array().expect("round results");
        assert_eq!(results.len(), component_slots.len());
        for (position, (_, slot)) in component_slots.iter().enumerate() {
            let SlotKey::Item(base) = &slot.key else {
                panic!("component guarantee has an item key");
            };
            let expected = if round == 0 {
                Vec::new()
            } else {
                authorized_assumptions(base)
            };
            assert_eq!(
                results[position]["request"]["assumptions"],
                json!(expected),
                "round {round}, component slot {}",
                component_slots[position].0
            );
            assert_eq!(results[position]["scc"], 0);
            assert_eq!(results[position]["slot"], component_slots[position].0);
            assert_eq!(results[position]["result"]["result"], "proved");
        }
    }

    let bytes = serde_json::to_vec(&request).expect("request bytes");
    let admitted = read_declared_with_budget(
        &declaration,
        &bytes,
        &ReadLimits::default(),
        Budget { max_steps: 16 },
    )
    .expect("four expected keys each compare the four-entry pool");
    assert_eq!(admitted.fixed_point_comparisons, 16);
    assert!(!admitted.fixed_point_exhausted);
    let limited = settle_declared(&declaration, &admitted, Budget::default())
        .expect("a larger settlement budget cannot enlarge the admission allowance");
    assert_eq!(limited.value, PlannerValue::Incomplete);
    assert!(limited.slots.is_empty());
    assert_eq!(limited.to_wire().expect("wire")["cause"]["value"], 16);

    let mut explicit = request;
    explicit["limits"] = json!({"max_steps": 100_000});
    let zero_fallback = Budget { max_steps: 0 };
    let admitted = read_declared_with_budget(
        &declaration,
        &serde_json::to_vec(&explicit).expect("request bytes"),
        &ReadLimits::default(),
        zero_fallback,
    )
    .expect("an explicit request cap takes precedence during admission");
    let explicit_result = settle_declared(&declaration, &admitted, zero_fallback)
        .expect("an explicit request cap takes precedence during settlement");
    assert_eq!(explicit_result.value, PlannerValue::Proved);
}

/// Pool-key admission stops at the caller's fallback budget when the request
/// omits `limits.max_steps`, and settlement reports the reached step bound.
#[trace("TC-1330", "FR-530-AC-13")]
#[test]
fn a_selected_cycle_stops_pool_key_admission_at_caller_budget() {
    let (_fixture, declaration) = selected_cycle();
    let base = declaration
        .slots
        .iter()
        .find(|slot| slot.role == SlotRole::ComponentGuarantee)
        .and_then(|slot| match &slot.key {
            SlotKey::Item(key) => Some(key),
            _ => None,
        })
        .expect("the selected cycle has a component guarantee");
    let expected = with_assumptions(base, &[]);
    let request = selected_cycle_request(
        &declaration,
        vec![
            cycle_candidate(&expected, 900, "proved"),
            cycle_candidate(&expected, 901, "proved"),
        ],
    );
    let budget = Budget { max_steps: 1 };
    let admitted = read_declared_with_budget(
        &declaration,
        &serde_json::to_vec(&request).expect("bytes"),
        &ReadLimits::default(),
        budget,
    )
    .expect("the bounded request is admitted");
    assert_eq!(admitted.fixed_point_comparisons, 1);
    assert!(admitted.fixed_point_exhausted);
    assert!(admitted
        .fixed_point
        .as_ref()
        .and_then(|groups| groups.first())
        .is_some_and(|group| group.rounds.is_empty()));

    for settlement_budget in [budget, Budget::default()] {
        let result = settle_declared(&declaration, &admitted, settlement_budget).expect("settles");
        assert_eq!(result.value, PlannerValue::Incomplete);
        assert!(result.slots.is_empty());
        assert_eq!(
            result.to_wire().expect("wire")["cause"],
            json!({
                "type": "limit-reached",
                "limit": "max_steps",
                "value": 1,
                "setting": "planner.max_steps",
            })
        );
    }
}

#[trace("TC-1330", "FR-530-AC-12")]
#[test]
fn selected_cycle_rejects_a_foreign_assumption_key() {
    let (_fixture, declaration) = selected_cycle();
    let component_slots = declaration
        .slots
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.role == SlotRole::ComponentGuarantee)
        .collect::<Vec<_>>();
    let mut guarantees = Vec::new();
    for (_, slot) in &component_slots {
        let SlotKey::Item(base) = &slot.key else {
            panic!("component guarantee has an item key");
        };
        guarantees.push(cycle_candidate(
            &with_assumptions(base, &[]),
            guarantees.len(),
            "proved",
        ));
    }
    let SlotKey::Item(base) = &component_slots[0].1.key else {
        panic!("component guarantee has an item key");
    };
    let mut foreign = with_assumptions(base, &[]);
    let subject: Value =
        serde_json::from_str(&foreign.temporal.as_ref().expect("temporal").subject)
            .expect("canonical subject");
    let mut subject = subject;
    subject["identity"] = json!("foreign:subject");
    foreign.temporal.as_mut().expect("temporal").subject = json::canonical_text(&subject);
    let foreign_index = guarantees.len();
    guarantees.push(cycle_candidate(&foreign, foreign_index, "proved"));
    let request = selected_cycle_request(&declaration, guarantees);
    assert_eq!(
        refusal(&declaration, &request),
        invalid(&format!("/guarantees/{foreign_index}/request"))
    );
}

#[trace("TC-1330", "FR-530-AC-12")]
#[test]
fn selected_cycle_rejects_a_source_unauthorized_assumption() {
    let (_fixture, declaration) = selected_cycle();
    let component_slots = declaration
        .slots
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.role == SlotRole::ComponentGuarantee)
        .collect::<Vec<_>>();
    let mut guarantees = Vec::new();
    for (_, slot) in &component_slots {
        let SlotKey::Item(base) = &slot.key else {
            panic!("component guarantee has an item key");
        };
        guarantees.push(cycle_candidate(
            &with_assumptions(base, &[]),
            guarantees.len(),
            "proved",
        ));
    }
    let (slot_index, slot) = component_slots[0];
    let SlotKey::Item(base) = &slot.key else {
        panic!("component guarantee has an item key");
    };
    let unauthorized = with_assumptions(base, &[slot_index]);
    let unauthorized_index = guarantees.len();
    guarantees.push(cycle_candidate(&unauthorized, unauthorized_index, "proved"));
    let request = selected_cycle_request(&declaration, guarantees);
    assert_eq!(
        refusal(&declaration, &request),
        invalid(&format!(
            "/guarantees/{unauthorized_index}/request/assumptions"
        ))
    );
}

#[trace("TC-1330", "FR-530-AC-12")]
#[test]
fn selected_cycle_rejects_a_source_peer_before_it_is_proved() {
    let (_fixture, declaration) = selected_cycle();
    let component_slots = declaration
        .slots
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.role == SlotRole::ComponentGuarantee)
        .collect::<Vec<_>>();
    let mut guarantees = Vec::new();
    for (_, slot) in &component_slots {
        let SlotKey::Item(base) = &slot.key else {
            panic!("component guarantee has an item key");
        };
        let unproved_peer = authorized_assumptions(base);
        let pool_index = guarantees.len();
        guarantees.push(cycle_candidate(
            &with_assumptions(base, &unproved_peer),
            pool_index,
            "proved",
        ));
    }
    let request = selected_cycle_request(&declaration, guarantees);
    assert_eq!(refusal(&declaration, &request), invalid("/guarantees"));
}

#[trace("TC-1330", "FR-530-AC-13")]
#[test]
fn a_cyclic_round_refutation_wins_and_keeps_the_lowest_slot_counterexample() {
    let (_fixture, declaration) = selected_cycle();
    let component_slots = declaration
        .slots
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.role == SlotRole::ComponentGuarantee)
        .collect::<Vec<_>>();
    let mut guarantees = Vec::new();
    for (position, (_, slot)) in component_slots.iter().enumerate() {
        let SlotKey::Item(base) = &slot.key else {
            panic!("component guarantee has an item key");
        };
        guarantees.push(refuted_cycle_candidate(
            &with_assumptions(base, &[]),
            guarantees.len(),
            if position == 0 { 21 } else { 22 },
        ));
    }
    let request = selected_cycle_request(&declaration, guarantees);
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Refuted);
    let wire = result.to_wire().expect("planner result");
    assert_eq!(wire["basis"], "decisive-counterexample");
    assert_eq!(
        wire["counterexamples"]["counterexample"]["trace_position"],
        21
    );
    let group = &wire["discharge"]["iterations"][0];
    assert_eq!(group["rounds"].as_array().unwrap().len(), 1);
    assert_eq!(group["rounds"][0]["results"][0]["slot"], 0);
    assert_eq!(
        group["rounds"][0]["results"][0]["counterexamples"]["counterexample"]["trace_position"],
        21
    );
    assert_eq!(
        group["rounds"][0]["results"][1]["counterexamples"]["counterexample"]["trace_position"],
        22
    );
    let SlotKey::Item(first) = &component_slots[0].1.key else {
        panic!("component guarantee has an item key");
    };
    let SlotKey::Item(second) = &component_slots[1].1.key else {
        panic!("component guarantee has an item key");
    };
    let request = selected_cycle_request(
        &declaration,
        vec![
            refuted_cycle_candidate(&with_assumptions(first, &[]), 31, 31),
            unsupported_cycle_candidate(&with_assumptions(second, &[]), 32),
        ],
    );
    assert_eq!(settled(&declaration, &request).value, PlannerValue::Refuted);
}

#[trace("TC-1330", "FR-530-AC-13")]
#[test]
fn a_cyclic_round_preserves_the_first_typed_nonrefutation_outcome() {
    let (_fixture, declaration) = selected_cycle();
    let component_slots = declaration
        .slots
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.role == SlotRole::ComponentGuarantee)
        .collect::<Vec<_>>();
    let mut guarantees = Vec::new();
    for (position, (_, slot)) in component_slots.iter().enumerate() {
        let SlotKey::Item(base) = &slot.key else {
            panic!("component guarantee has an item key");
        };
        let pool_index = guarantees.len();
        let key = with_assumptions(base, &[]);
        guarantees.push(if position == 0 {
            incomplete_cycle_candidate(&key, pool_index)
        } else {
            unsupported_cycle_candidate(&key, pool_index)
        });
    }
    let request = selected_cycle_request(&declaration, guarantees);
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Incomplete);
    assert_eq!(
        result.to_wire().expect("planner result")["cause"],
        json!({"type": "cancelled", "source": "requested"})
    );
}

#[trace("TC-1330", "FR-530-AC-13")]
#[test]
fn a_stable_proper_subset_remains_unsupported_after_its_equality_round() {
    let (_fixture, declaration) = selected_cycle();
    let component_slots = declaration
        .slots
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.role == SlotRole::ComponentGuarantee)
        .collect::<Vec<_>>();
    let mut guarantees = Vec::new();
    let SlotKey::Item(first) = &component_slots[0].1.key else {
        panic!("component guarantee has an item key");
    };
    // The first member's empty-subset result is reused in round 1 because its
    // source peer remains unproved, so this exact request identity is stable.
    let pool_index = guarantees.len();
    guarantees.push(cycle_candidate(
        &with_assumptions(first, &[]),
        pool_index,
        "proved",
    ));
    let SlotKey::Item(second) = &component_slots[1].1.key else {
        panic!("component guarantee has an item key");
    };
    let pool_index = guarantees.len();
    guarantees.push(cycle_candidate(
        &with_assumptions(second, &[]),
        pool_index,
        "inconclusive",
    ));
    let pool_index = guarantees.len();
    guarantees.push(cycle_candidate(
        &with_assumptions(second, &[component_slots[0].0]),
        pool_index,
        "inconclusive",
    ));
    let request = selected_cycle_request(&declaration, guarantees);
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Unsupported);
    let wire = result.to_wire().expect("planner result");
    assert_eq!(
        wire["diagnostic"]["detail"]["guarantees"],
        json!(declaration.cycle_guarantees[0])
    );
    let rounds = wire["discharge"]["iterations"][0]["rounds"]
        .as_array()
        .expect("rounds");
    assert_eq!(rounds.len(), 2);
    assert_eq!(rounds[0]["assumptions"], json!([]));
    assert_eq!(rounds[1]["assumptions"], json!([component_slots[0].0]));
}

#[trace("TC-1330", "FR-530-AC-13")]
#[test]
fn a_nonproved_acyclic_singleton_stops_later_scc_groups() {
    let (_fixture, declaration) = selected_acyclic_prefix();
    let SlotKey::Item(tail) = &declaration.slots[0].key else {
        panic!("acyclic guarantee has an item key");
    };
    let request = selected_cycle_request(&declaration, vec![tested_cycle_candidate(tail, 700)]);
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert_eq!(
        premise(&result),
        Some((0, PremiseOutcome::Label(ItemLabel::Tested)))
    );
    let groups = result.to_wire().expect("planner result")["discharge"]["iterations"].clone();
    assert_eq!(groups.as_array().expect("groups").len(), 1);
    assert_eq!(groups[0]["scc"], 0);
    assert_eq!(groups[0]["kind"], "acyclic");
    assert_eq!(groups[0]["component_guarantees"], json!([0]));
    assert_eq!(groups[0]["rounds"].as_array().unwrap().len(), 1);
}

#[trace("TC-1330", "FR-530-AC-13")]
#[test]
fn cancellation_in_an_acyclic_singleton_keeps_its_typed_incomplete_result() {
    let (_fixture, declaration) = selected_acyclic_prefix();
    let SlotKey::Item(first) = &declaration.slots[0].key else {
        panic!("acyclic guarantee has an item key");
    };
    let request =
        selected_cycle_request(&declaration, vec![incomplete_cycle_candidate(first, 700)]);
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Incomplete);
    let wire = result.to_wire().expect("planner result");
    assert_eq!(
        wire["cause"],
        json!({"type": "cancelled", "source": "requested"})
    );
    assert_eq!(wire["discharge"]["iterations"].as_array().unwrap().len(), 1);
    assert_eq!(wire["discharge"]["iterations"][0]["kind"], "acyclic");
}

#[trace("TC-1330", "FR-530-AC-12")]
#[test]
fn selected_composition_records_dependency_first_scc_groups_and_external_peers() {
    let (_fixture, declaration) = selected_multi_cycle();
    let component_slots = declaration
        .slots
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.role == SlotRole::ComponentGuarantee)
        .collect::<Vec<_>>();
    assert_eq!(component_slots.len(), 5);
    let mut guarantees = Vec::new();
    let mut guarantee_keys = Vec::new();
    let mut candidate =
        |guarantees: &mut Vec<Value>, slot_index: usize, assumptions: Vec<usize>| {
            let SlotKey::Item(base) = &component_slots[slot_index].1.key else {
                panic!("component guarantee has an item key");
            };
            let key = with_assumptions(base, &assumptions);
            if guarantee_keys.contains(&key) {
                return;
            }
            let pool_index = guarantees.len();
            guarantees.push(cycle_candidate(&key, pool_index, "proved"));
            guarantee_keys.push(key);
        };

    let alpha_first = component_slots[0].0;
    let alpha_second = component_slots[2].0;
    let beta_first = component_slots[1].0;
    let beta_second = component_slots[3].0;
    let tail_slot = component_slots[4].0;

    // Alpha's SCC has slots [0, 2], then an equality round.
    candidate(&mut guarantees, 0, Vec::new());
    candidate(&mut guarantees, 2, Vec::new());
    candidate(&mut guarantees, 0, vec![alpha_second]);
    candidate(&mut guarantees, 2, vec![alpha_first]);
    // Beta's SCC depends on Alpha; its exact provider keys retain [2] or [0]
    // while its local `assumptions` record contains only Beta's own slots.
    candidate(&mut guarantees, 1, vec![alpha_second]);
    candidate(&mut guarantees, 3, vec![alpha_first]);
    candidate(&mut guarantees, 1, vec![alpha_second, beta_second]);
    candidate(&mut guarantees, 3, vec![alpha_first, beta_first]);
    // The acyclic singleton keeps its complete declaration-derived key [1].
    let SlotKey::Item(tail_key) = &component_slots[4].1.key else {
        panic!("tail guarantee has an item key");
    };
    let tail_assumptions = authorized_assumptions(tail_key);
    candidate(&mut guarantees, 4, tail_assumptions);

    let reversed_request =
        selected_cycle_request(&declaration, guarantees.iter().cloned().rev().collect());
    let request = selected_cycle_request(&declaration, guarantees);
    let result = settled(&declaration, &request);
    assert_eq!(result.value, PlannerValue::Proved);
    let wire = result.to_wire().expect("planner result");
    let groups = wire["discharge"]["iterations"]
        .as_array()
        .expect("ordered SCC groups");
    assert_eq!(groups.len(), 3);
    assert_eq!(groups[0]["scc"], 0);
    assert_eq!(groups[0]["kind"], "cyclic");
    assert_eq!(
        groups[0]["component_guarantees"],
        json!([alpha_first, alpha_second])
    );
    assert_eq!(groups[1]["scc"], 1);
    assert_eq!(groups[1]["kind"], "cyclic");
    assert_eq!(
        groups[1]["component_guarantees"],
        json!([beta_first, beta_second])
    );
    assert_eq!(groups[2]["scc"], 2);
    assert_eq!(groups[2]["kind"], "acyclic");
    assert_eq!(groups[2]["component_guarantees"], json!([tail_slot]));
    assert_eq!(groups[0]["rounds"].as_array().unwrap().len(), 2);
    assert_eq!(groups[1]["rounds"][0]["assumptions"], json!([]));
    assert_eq!(
        groups[1]["rounds"][1]["assumptions"],
        json!([beta_first, beta_second])
    );
    assert_eq!(
        groups[1]["rounds"][0]["results"][0]["request"]["assumptions"],
        json!([alpha_second])
    );
    assert_eq!(
        groups[1]["rounds"][0]["results"][1]["request"]["assumptions"],
        json!([alpha_first])
    );
    assert_eq!(groups[2]["rounds"].as_array().unwrap().len(), 1);
    assert_eq!(groups[2]["rounds"][0]["assumptions"], json!([]));
    assert_eq!(
        groups[2]["rounds"][0]["results"][0]["request"]["assumptions"],
        json!([beta_first])
    );
    let reversed = settled(&declaration, &reversed_request);
    assert_eq!(reversed.value, PlannerValue::Proved);
    let reversed_groups =
        reversed.to_wire().expect("reversed planner result")["discharge"]["iterations"].clone();
    assert_eq!(reversed_groups, wire["discharge"]["iterations"]);
}

fn entry_for(result: &PlannerResult, slot: usize) -> &DischargeEntry {
    result
        .discharge
        .as_ref()
        .expect("a discharge record")
        .entries
        .iter()
        .find(|entry| entry.slot == slot)
        .expect("the slot is discharged")
}

fn discharged(result: &PlannerResult, slot: usize) -> bool {
    result
        .discharge
        .as_ref()
        .is_some_and(|record| record.entries.iter().any(|entry| entry.slot == slot))
}

/// An unrelated supported guarantee of the same package settles unchanged.
fn unrelated_unchanged() {
    let declaration = guarantee_declaration();
    let result = settled(&declaration, &guarantee_request(&declaration));
    assert_eq!(result.value, PlannerValue::Proved);
}

// ---- FR-530-AC-3; FSpec TC-983 case 1; FR-489-AC-3 -------------------------

#[trace("TC-1330", "FR-530-AC-3")]
#[trace("FSpec-TC-983", "FSpec-FR-489-AC-3")]
#[test]
fn a_producer_consumer_composition_with_every_premise_discharged_settles_proved() {
    unrelated_unchanged();
    let declaration = declaration();
    let result = settled(&declaration, &request(&declaration, &positive_pool()));
    assert_eq!(result.value, PlannerValue::Proved);
    assert_eq!(result.value.basis().as_str(), "decisive-witness");
    assert_eq!(result.certification, Some(Certification::Uncertified));

    let rely = entry_for(&result, RELY);
    assert!(matches!(rely.source, DischargeSource::Pool(1)));
    assert_eq!(rely.relation, Relation::Identity);
    assert_eq!(rely.subject, Some(subject(PRODUCER)));
    let liveness = entry_for(&result, LIVENESS);
    assert!(matches!(liveness.source, DischargeSource::Pool(0)));
    assert_eq!(liveness.certification, Some(Certification::Uncertified));
    assert_eq!(liveness.extent, Some(ExtentClass::Unbounded));
    let fairness = entry_for(&result, FAIRNESS);
    assert!(matches!(fairness.source, DischargeSource::Supplied(_)));
    assert_eq!(fairness.relation, Relation::FairnessImplication);
    let environment = entry_for(&result, ENVIRONMENT);
    assert_eq!(environment.relation, Relation::Assumption);
    assert_eq!(
        entry_for(&result, COMPONENT_PRODUCER).relation,
        Relation::Identity
    );
    assert_eq!(
        entry_for(&result, COMPONENT_CONSUMER).relation,
        Relation::Identity
    );

    let wire = result.to_wire().expect("wire");
    assert_eq!(wire["value"], "proved");
    assert_eq!(wire["basis"], "decisive-witness");
    let record = wire["discharge"]["discharges"].as_array().expect("entries");
    assert_eq!(record.len(), 6);
    assert_eq!(record[LIVENESS]["by"], json!({"guarantee": 0}));
    assert_eq!(record[LIVENESS]["relation"], "identity");
    assert_eq!(record[FAIRNESS]["relation"], "fairness-implication");
    assert_eq!(record[ENVIRONMENT]["relation"], "assumption");
}

// ---- FR-530-AC-2; FSpec TC-983 case 3; FR-489-AC-2 -------------------------

#[trace("TC-1330", "FR-530-AC-2")]
#[trace("FSpec-TC-983", "FSpec-FR-489-AC-2")]
#[test]
fn a_supplied_guarantee_that_does_not_imply_the_premise_leaves_it_undischarged() {
    let declaration = declaration();
    let strong_each = constraint(FairnessKind::Strong, FairnessGranularity::Each);
    let mismatches: [(&str, ItemKey); 8] = [
        // The dependency's guarantee over `Consumer` instead of `Producer`.
        (
            "another subject",
            ItemKey {
                temporal: Some(TemporalKey {
                    subject: subject(CONSUMER),
                    ..sends().temporal.expect("temporal")
                }),
                ..sends()
            },
        ),
        (
            "a weaker clause",
            guarantee_key(PRODUCER, "WeakSends", &[weak_each()]),
        ),
        (
            "a safety guarantee",
            guarantee_key(PRODUCER, "SafeOnly", &[]),
        ),
        (
            "another kind",
            ItemKey {
                kind: ClaimKind::Refinement,
                temporal: None,
                ..sends()
            },
        ),
        (
            "a same-named guarantee of another package",
            guarantee_key(THIRD, "Sends", &[weak_each()]),
        ),
        (
            "another item kind",
            ItemKey {
                temporal: Some(TemporalKey {
                    item_kind: TemporalItemKind::DeadlockFreedom,
                    stutter_closure: false,
                    ..sends().temporal.expect("temporal")
                }),
                ..sends()
            },
        ),
        (
            "no stutter closure",
            ItemKey {
                temporal: Some(TemporalKey {
                    stutter_closure: false,
                    ..sends().temporal.expect("temporal")
                }),
                ..sends()
            },
        ),
        // Fairness no supplied constraint implies.
        (
            "an unimplied fairness set",
            guarantee_key(PRODUCER, "Sends", &[strong_each]),
        ),
    ];
    for (name, wrong) in mismatches {
        let result = settled(&declaration, &request(&declaration, &[wrong, safe()]));
        assert_eq!(result.value, PlannerValue::Inconclusive, "{name}");
        assert_eq!(
            premise(&result),
            Some((LIVENESS as u64, PremiseOutcome::Absent)),
            "{name}"
        );
        assert!(!discharged(&result, LIVENESS), "{name}");
        // The other premises are discharged as before.
        assert!(discharged(&result, RELY), "{name}");
        assert!(discharged(&result, FAIRNESS), "{name}");
    }
    // A pool that holds the right guarantee later still discharges it.
    let result = settled(
        &declaration,
        &request(
            &declaration,
            &[guarantee_key(PRODUCER, "WeakSends", &[]), sends(), safe()],
        ),
    );
    assert_eq!(result.value, PlannerValue::Proved);
    assert!(matches!(
        entry_for(&result, LIVENESS).source,
        DischargeSource::Pool(1)
    ));
}

// ---- FR-530-AC-9; FR-492 "Interface mismatch" --------------------------------

fn mismatch(premise: usize, reason: MismatchReason) -> InterfaceMismatch {
    InterfaceMismatch {
        component: "Producer".to_owned(),
        interface: node_in(PRODUCER, "Sends"),
        premise,
        reason,
    }
}

/// A declaration holding a mismatch settles `refuted` whatever the request
/// supplies, when the work limit suffices: no cause, certification or
/// conclusion, the complete slot list, and the mismatch member.
#[trace("TC-1330", "FR-530-AC-9")]
#[test]
fn a_mismatch_settles_refuted_with_every_slot_when_the_step_bound_suffices() {
    let mut declaration = declaration();
    declaration.mismatch = Some(mismatch(LIVENESS, MismatchReason::Weaker));
    // Every premise is supplied and proved: the declaration alone decides.
    let mut tight = request(&declaration, &positive_pool());
    tight["limits"] = json!({"max_steps": 1000});
    let result = settled(&declaration, &tight);
    assert_eq!(result.value, PlannerValue::Refuted);
    assert!(result.cause.is_none() && result.certification.is_none());
    assert!(result.conclusion.is_none());
    assert_eq!(result.slots.len(), declaration.slots.len());
    let wire = result.to_wire().expect("wire");
    assert_eq!(wire["basis"], "decisive-counterexample");
    assert_eq!(wire["mismatch"]["premise"], LIVENESS);
    assert_eq!(wire["mismatch"]["reason"], "weaker");
    assert_eq!(wire["mismatch"]["component"], "Producer");
    assert!(wire.get("cause").is_none());
    assert_eq!(
        mismatch(LIVENESS, MismatchReason::Weaker)
            .to_wire()
            .expect("wire")["type"],
        "interface-mismatch"
    );
}

/// FSpec FR-492 "Interface mismatch" relaxes none of the limits: the same
/// declaration under a step bound below its slot count settles `incomplete`
/// naming `max_steps`, with the slots read so far, no mismatch and no
/// refutation.
#[trace("TC-1330", "FR-530-AC-9")]
#[test]
fn a_declaration_with_a_mismatch_honours_an_exhausted_step_bound() {
    let mut declaration = declaration();
    declaration.mismatch = Some(mismatch(LIVENESS, MismatchReason::Weaker));
    let mut tight = request(&declaration, &positive_pool());
    tight["limits"] = json!({"max_steps": 1});
    let result = settled(&declaration, &tight);
    assert_eq!(result.value, PlannerValue::Incomplete);
    assert!(result.mismatch.is_none());
    assert!(result.slots.len() < declaration.slots.len());
    let wire = result.to_wire().expect("wire");
    assert_eq!(wire["cause"]["limit"], "max_steps");
    assert!(wire.get("mismatch").is_none());
}

// ---- FR-530-AC-6; FSpec TC-983 case 5; FR-489-AC-6, 8, 9, 11 ---------------

fn limits() -> ReadLimits {
    ReadLimits::default()
}

#[trace("TC-1330", "FR-530-AC-6")]
#[trace("FSpec-TC-983", "FSpec-FR-489-AC-6", "FSpec-FR-489-AC-8")]
#[trace("FSpec-TC-983", "FSpec-FR-489-AC-9", "FSpec-FR-489-AC-11")]
#[test]
fn trusted_assumption_only_failed_check_and_exhausted_budget_keep_distinct_outcomes() {
    let declaration = declaration();

    // A premise discharged by a `trusted` plugin result settles `proved`,
    // `trusted`, the record citing the pool entry.
    let mut trusted = request(&declaration, &positive_pool());
    trusted["guarantees"][0]["result"] = json!({
        "request_index": 100,
        "backend": "acme",
        "kind": "temporal-satisfaction",
        "result": "proved",
        "basis": {"type": "exhaustive"},
        "certification": "trusted",
    });
    let admitted = read_declared(
        &declaration,
        &serde_json::to_vec(&trusted).expect("bytes"),
        &limits(),
    )
    .expect("admitted");
    let result = settle_declared(&declaration, &admitted, Budget::default()).expect("settles");
    assert_eq!(result.value, PlannerValue::Proved);
    assert_eq!(result.certification, Some(Certification::Trusted));
    let entry = entry_for(&result, LIVENESS);
    assert!(matches!(entry.source, DischargeSource::Pool(0)));
    assert_eq!(entry.certification, Some(Certification::Trusted));
    assert_eq!(result.to_wire().expect("wire")["certification"], "trusted");

    // A premise whose only discharger is an environment record is an
    // assumption: not `proved`, not `trusted`.
    let mut assumed = request(&declaration, &[safe()]);
    assumed["discharges"] = json!([{"slot": LIVENESS, "environment": ENVIRONMENT}]);
    let result = settled(&declaration, &assumed);
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert_eq!(
        premise(&result),
        Some((LIVENESS as u64, PremiseOutcome::Assumption))
    );
    assert_eq!(result.slots[LIVENESS].value, SlotValue::Assumption);
    assert_eq!(result.slots[ENVIRONMENT].value, SlotValue::Supplied);
    assert_eq!(result.certification, None);
    let wire = result.to_wire().expect("wire");
    assert_eq!(wire["basis"], "unsettled");
    assert_eq!(wire["cause"]["result"], "assumption");

    // An unsupported component slot decides `unsupported`.
    let mut unsupported = request(&declaration, &positive_pool());
    let key = sends();
    unsupported["slots"][COMPONENT_PRODUCER]["result"]["result"] = entry_of(
        &key,
        COMPONENT_PRODUCER,
        json!({"result": "unsupported", "diagnostic": {
            "code": "unsupported_projection",
            "cause": "tool-unavailable",
            "detail": {"kind": "temporal-satisfaction", "backend": "verus"},
        }}),
    );
    let result = settled(&declaration, &unsupported);
    assert_eq!(result.value, PlannerValue::Unsupported);
    assert_eq!(result.to_wire().expect("wire")["basis"], "unavailable");

    // A failed component check leaves the item `inconclusive`, naming the
    // component's slot.
    let mut failed = request(&declaration, &positive_pool());
    failed["slots"][COMPONENT_CONSUMER]["result"]["result"] = entry_of(
        &done(),
        COMPONENT_CONSUMER,
        json!({"result": "inconclusive", "cause": {"type": "undecided-successor"}}),
    );
    let result = settled(&declaration, &failed);
    assert_eq!(
        premise(&result),
        Some((
            COMPONENT_CONSUMER as u64,
            PremiseOutcome::Label(ItemLabel::Inconclusive)
        ))
    );

    // An exhausted budget is `incomplete` naming `max_steps`; the slots read
    // so far and their discharges are kept.
    let mut exhausted = request(&declaration, &positive_pool());
    exhausted["limits"] = json!({"max_steps": 3});
    let result = settled(&declaration, &exhausted);
    assert_eq!(result.value, PlannerValue::Incomplete);
    let wire = result.to_wire().expect("wire");
    assert_eq!(wire["basis"], "unavailable");
    assert_eq!(wire["cause"]["limit"], "max_steps");
    assert_eq!(wire["cause"]["value"], 3);
    assert_eq!(result.slots.len(), 2);
    // The budget counts the slot reads and the pool entries compared.
    exhausted["limits"] = json!({"max_steps": 6});
    assert_eq!(
        settled(&declaration, &exhausted).value,
        PlannerValue::Incomplete
    );
    exhausted["limits"] = json!({"max_steps": 9});
    assert_eq!(
        settled(&declaration, &exhausted).value,
        PlannerValue::Proved
    );
}

// ---- FR-530-AC-7; FSpec TC-983 case 6; FR-489-AC-10 ------------------------

#[trace("TC-1330", "FR-530-AC-7")]
#[trace("FSpec-TC-983", "FSpec-FR-489-AC-10")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-12")]
#[test]
fn a_discharge_record_is_admitted_against_its_slot_and_a_non_proved_result_discharges_nothing() {
    let declaration = declaration();

    // Naming no pool entry.
    let mut no_entry = request(&declaration, &positive_pool());
    no_entry["discharges"] = json!([{"slot": LIVENESS, "guarantee": 9}]);
    assert_eq!(refusal(&declaration, &no_entry), invalid("/discharges/0"));

    // A pool entry over another subject.
    let mut other_subject = request(&declaration, &[done(), sends()]);
    other_subject["discharges"] = json!([{"slot": LIVENESS, "guarantee": 0}]);
    assert_eq!(
        refusal(&declaration, &other_subject),
        invalid("/discharges/0")
    );

    // A slot that is neither a `rely` nor a `liveness-dependency` slot, and
    // an `environment` entry that is no filled environment slot.
    let mut wrong_slot = request(&declaration, &positive_pool());
    wrong_slot["discharges"] = json!([{"slot": FAIRNESS, "guarantee": 0}]);
    assert_eq!(refusal(&declaration, &wrong_slot), invalid("/discharges/0"));
    let mut wrong_environment = request(&declaration, &positive_pool());
    wrong_environment["discharges"] = json!([{"slot": RELY, "environment": RELY}]);
    assert_eq!(
        refusal(&declaration, &wrong_environment),
        invalid("/discharges/0")
    );

    // A boolean in place of the records or the pool is `wrong-value-kind`.
    for member in ["discharges", "guarantees", "slots"] {
        let mut flag = request(&declaration, &positive_pool());
        flag[member] = json!(true);
        assert_eq!(
            refusal(&declaration, &flag),
            (
                "invalid_runtime_input",
                "wrong-value-kind",
                format!("/{member}")
            )
        );
    }

    // A named entry over the right subject whose result is `inconclusive`
    // discharges nothing, and a named record does not bypass the check.
    let mut inconclusive = request(&declaration, &[sends(), safe()]);
    inconclusive["guarantees"][0]["result"] = entry_of(
        &sends(),
        100,
        json!({"result": "inconclusive", "cause": {"type": "undecided-successor"}}),
    );
    inconclusive["discharges"] = json!([{"slot": LIVENESS, "guarantee": 0}]);
    let result = settled(&declaration, &inconclusive);
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert_eq!(
        premise(&result),
        Some((LIVENESS as u64, PremiseOutcome::Absent))
    );
    assert!(!discharged(&result, LIVENESS));

    // A valid record is used after the same check as the pool scan.
    let mut named = request(&declaration, &[safe(), sends()]);
    named["discharges"] = json!([{"slot": LIVENESS, "guarantee": 1}]);
    let result = settled(&declaration, &named);
    assert_eq!(result.value, PlannerValue::Proved);
    assert!(matches!(
        entry_for(&result, LIVENESS).source,
        DischargeSource::Pool(1)
    ));
}

// ---- FR-530-AC-8; FSpec TC-986 case 2/5 ------------------------------------

#[trace("TC-1330", "FR-530-AC-8")]
#[trace("FSpec-TC-986", "FSpec-FR-492-AC-2")]
#[test]
fn a_forged_reordered_or_misidentified_slot_is_refused_and_an_unrelated_item_settles() {
    let declaration = declaration();
    let good = request(&declaration, &positive_pool());

    let mut reordered = good.clone();
    reordered["slots"]
        .as_array_mut()
        .expect("slots")
        .swap(RELY, LIVENESS);
    assert_eq!(
        refusal(&declaration, &reordered),
        invalid(&format!("/slots/{RELY}"))
    );

    let mut forged = good.clone();
    forged["slots"][LIVENESS]["identity"]["members"] = json!(["Done", "Forged"]);
    assert_eq!(
        refusal(&declaration, &forged),
        invalid(&format!("/slots/{LIVENESS}"))
    );

    // A premise result for another slot's identity.
    let mut misidentified = good.clone();
    let swapped = misidentified["slots"][COMPONENT_CONSUMER]["result"].clone();
    misidentified["slots"][COMPONENT_PRODUCER]["result"] = swapped;
    assert_eq!(
        refusal(&declaration, &misidentified),
        invalid(&format!("/slots/{COMPONENT_PRODUCER}/result"))
    );

    // The same request, unforged, settles, and so does an unrelated item.
    unrelated_unchanged();
    assert_eq!(settled(&declaration, &good).value, PlannerValue::Proved);
    let other = {
        let mut declaration = declaration.clone();
        declaration.node = node("T");
        declaration
    };
    let mut other_request = request(&other, &positive_pool());
    other_request["item"]["node"] = node_key_json(&other.node);
    assert_eq!(settled(&other, &other_request).value, PlannerValue::Proved);
    assert!(read(&declaration, &other_request).is_err());
}

// ---- FSpec TC-986 case 12; FR-492-AC-12 ------------------------------------

#[trace("FSpec-TC-986", "FSpec-FR-492-AC-12")]
#[trace("TC-1330", "FR-530-AC-6")]
#[test]
fn a_rely_slot_with_only_an_environment_discharger_is_premise_unproved_assumption() {
    let declaration = declaration();
    let mut assumed = request(&declaration, &[sends()]);
    assumed["discharges"] = json!([{"slot": RELY, "environment": ENVIRONMENT}]);
    let result = settled(&declaration, &assumed);
    assert_eq!(result.value, PlannerValue::Inconclusive);
    assert_eq!(
        premise(&result),
        Some((RELY as u64, PremiseOutcome::Assumption))
    );
    let wire = result.to_wire().expect("wire");
    assert_eq!(
        wire["cause"],
        json!({"type": "premise-unproved", "premise": RELY, "result": "assumption"})
    );
    // The `environment` premise itself is supplied and listed.
    assert_eq!(wire["slots"][ENVIRONMENT]["value"], "supplied");
    assert!(!discharged(&result, RELY));
}

/// FR-489 "Implication": a guarantee of the peer clause with another item
/// kind, or checked over the stutter closure, does not discharge a safety
/// `rely` (admission refuses a `temporal` member on any other claim kind).
#[test]
fn a_rely_is_discharged_only_by_a_guarantee_of_the_premises_form() {
    let declaration = declaration();
    let temporal = safe().temporal.expect("temporal");
    let wrong_forms = [
        ItemKey {
            temporal: Some(TemporalKey {
                stutter_closure: true,
                ..temporal.clone()
            }),
            ..safe()
        },
        ItemKey {
            temporal: Some(TemporalKey {
                item_kind: TemporalItemKind::DeadlockFreedom,
                ..temporal
            }),
            ..safe()
        },
    ];
    for wrong in wrong_forms {
        let result = settled(&declaration, &request(&declaration, &[sends(), wrong]));
        assert!(!discharged(&result, RELY));
        assert!(discharged(&result, LIVENESS));
    }
}

// ---- FSL FR-1052-AC-12: certified premises keep `certified` in process -----

/// The guarantee request with every item premise replaced by a record built in
/// process, as `terminal(index)` builds it. Bytes cap `certified`, so only
/// such a record can carry it.
fn in_process(
    declaration: &PlannerDeclaration,
    terminal: &dyn Fn(usize) -> TerminalRecord,
) -> SettlementRequest {
    let mut request = read(declaration, &guarantee_request(declaration)).expect("admitted");
    for (index, derived) in declaration.slots.iter().enumerate() {
        if let (SlotKey::Item(key), SlotBacking::Item) = (&derived.key, &derived.backing) {
            let item = PremiseItem {
                key: key.clone(),
                request_index: index as u64,
                bounds: Vec::new(),
            };
            request.slots[index].fill =
                SlotFill::Result(Box::new(PremiseResult::from_record(item, terminal(index))));
        }
    }
    request
}

fn proved_under(index: usize, certification: Certification) -> TerminalRecord {
    match certification {
        Certification::Certified => TerminalRecord::proved(
            RequestIndex::new(index),
            fsl_foundation::BackendId::new("fixture"),
            1,
        ),
        other => TerminalRecord::proved_by_provider(
            RequestIndex::new(index),
            fsl_foundation::BackendId::new("fixture"),
            other,
        ),
    }
}

#[trace("TC-3240", "FR-1052-AC-12")]
#[test]
fn require_certified_settles_proved_only_when_every_in_process_premise_is_certified() {
    let declaration = guarantee_declaration();
    let settle = |request: &SettlementRequest| {
        settle_declared_under(
            &declaration,
            request,
            Budget::default(),
            CertificationPolicy::RequireCertified,
        )
        .expect("settles")
    };

    // Every premise `certified`: the fold is `certified`, which the policy
    // admits, so the item is `proved` with its conclusion.
    let certified = settle(&in_process(&declaration, &|index| {
        proved_under(index, Certification::Certified)
    }));
    assert_eq!(certified.value, PlannerValue::Proved);
    assert_eq!(certified.certification, Some(Certification::Certified));
    assert!(certified.cause.is_none());
    assert!(certified.conclusion.is_some());

    // One premise `trusted` folds to `trusted`: withheld.
    let withheld = settle(&in_process(&declaration, &|index| {
        let certification = if index == 0 {
            Certification::Trusted
        } else {
            Certification::Certified
        };
        proved_under(index, certification)
    }));
    assert_eq!(withheld.value, PlannerValue::Inconclusive);
    assert_eq!(withheld.certification, None);
    assert!(withheld.conclusion.is_none());
    assert!(matches!(
        withheld.cause.as_deref(),
        Some(PlannerCause::Inconclusive(
            InconclusiveCause::ProofNotCertified {
                basis: None,
                certification: Certification::Trusted,
            }
        ))
    ));
}
