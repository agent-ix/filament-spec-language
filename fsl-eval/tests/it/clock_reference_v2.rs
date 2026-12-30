// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2178 retains the end-to-end acceptance oracles as explicit debt.
//! Executed controls assert the supported foundation and typed RAW refusals.

use crate::support::route;
use std::collections::BTreeMap;

use filament_eval::{Evaluation, FamilyOutcome, FamilyResult};
use filament_exact::{
    ClockPlaceReference, FieldValue, Integer, ObjectReference, Outcome, Value, ValueType,
};
use filament_semantic_value::admission::{AdmissionRecord, ObservationAdmission, PathStep};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::value::{
    CheckedPackageEvaluation, ProtocolReferenceOccurrence, ProtocolSlot, ProtocolSlotEvaluation,
    ProtocolSuppliedValue, ProtocolSupply, SuppliedValue,
};
use fsl_foundation::QualifiedName;
use fsl_package::{BarePackage, BareSupply, CheckedPackage, EmitLimits, V2ReadLimits};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    admit_observations, AdmissionFailure, AnchorKind, ClauseFacts, ClauseSelection,
    ClauseSelectionInput, DocumentRef, ObservationLimits, Provisions, SelectedAnchor,
    SelectedObject,
};
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

use crate::ring_queue::{self, clock_refinement, key, node, Checked, CLOCKS, QUEUE};

/// FR-829-AC-9: Rust hash identity for a foreign clock reference is its place
/// text, matching equality and collection-key identity.
#[trace("FSpec-FR-829-AC-9")]
#[test]
fn foreign_clock_reference_hash_identity_uses_place_text() {
    use std::collections::HashSet;
    use std::hash::{Hash, Hasher};

    let place = expected_place("c1", "x");
    let left = clock_input_reference(
        crate::support::ids::universe_id(b"hash-identity-left"),
        &place,
    )
    .expect("canonical left clock-place reference");
    let right = clock_input_reference(
        crate::support::ids::universe_id(b"hash-identity-right"),
        &place,
    )
    .expect("canonical foreign clock-place reference");

    assert_ne!(left.universe(), right.universe());
    assert_eq!(
        left, right,
        "equal place text defines identity across universes"
    );
    let mut left_hash = std::collections::hash_map::DefaultHasher::new();
    let mut right_hash = std::collections::hash_map::DefaultHasher::new();
    left.hash(&mut left_hash);
    right.hash(&mut right_hash);
    assert_eq!(
        left_hash.finish(),
        right_hash.finish(),
        "equal clock-place references hash equally"
    );
    assert_eq!(HashSet::from([left, right]).len(), 1);
}

fn fixture(remove_x: bool) -> Checked {
    fixture_with(remove_x, QSlots::None)
}

/// The snapshot-admission route needs a complete v2 package. This variant
/// leaves out the unrelated Clock-place equality invariant, whose timed claim
/// has no standalone clause node in the package wire.
fn clock_reference_admission_fixture(remove_x: bool, q_slots: QSlots) -> Checked {
    fixture_with_stored_invariant(remove_x, q_slots, false)
}

/// The `q: Sequence<Clock>` place a fixture adds.
#[derive(Clone, Copy)]
enum QSlots {
    /// No `q`.
    None,
    /// No declared maximum (FR-106-AC-81).
    Unbounded,
    /// A declared maximum.
    Max(u32),
}

/// The fixture with the `q` place `q` names.
fn fixture_with(remove_x: bool, q_slots: QSlots) -> Checked {
    fixture_with_stored_invariant(remove_x, q_slots, true)
}

fn fixture_with_stored_invariant(
    remove_x: bool,
    q_slots: QSlots,
    include_stored_invariant: bool,
) -> Checked {
    let add_reference = |bytes: Vec<u8>, domain: &str, owner: &str, name: &str| {
        let mut document: Json = serde_json::from_slice(&bytes).expect("model JSON");
        let mut reference = ring_queue::declaration(
            domain,
            "ClockRef",
            "unused",
            json!({"target":"ix://filament/native/Clock"}),
        );
        reference["kind"] = json!("reference");
        document["types"]
            .as_array_mut()
            .expect("types")
            .push(reference);
        let owner = document["types"]
            .as_array_mut()
            .expect("types")
            .iter_mut()
            .find(|ty| ty["identity"] == node(domain, owner))
            .expect("owner");
        owner["fields"]
            .as_array_mut()
            .expect("fields")
            .push(ring_queue::single(
                domain,
                if domain == CLOCKS { "Call" } else { "Queue" },
                name,
                &node(domain, "ClockRef"),
            ));
        document
    };
    let mut queue = add_reference(ring_queue::queue_spec(), QUEUE, "Queue", "chosen");
    queue["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == node(QUEUE, "Queue"))
        .expect("Queue")
        .get_mut("fields")
        .and_then(Json::as_array_mut)
        .expect("Queue fields")
        .push(ring_queue::field(
            QUEUE,
            "Queue",
            "clock_set",
            &node(QUEUE, "ClockRef"),
            (0, 3, false),
        ));
    let queue_fields = queue["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == node(QUEUE, "Queue"))
        .expect("Queue")
        .get_mut("fields")
        .and_then(Json::as_array_mut)
        .expect("Queue fields");
    queue_fields.extend([
        ring_queue::single(QUEUE, "Queue", "set_count", "ix://filament/native/Integer"),
        ring_queue::single(QUEUE, "Queue", "set_exists", "ix://filament/native/Boolean"),
        ring_queue::single(QUEUE, "Queue", "set_all", "ix://filament/native/Boolean"),
        ring_queue::single(QUEUE, "Queue", "set_only", &node(QUEUE, "ClockRef")),
    ]);
    let mut calls = add_reference(ring_queue::clock_calls(), CLOCKS, "Call", "r");
    let call = calls["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == node(CLOCKS, "Call"))
        .expect("Call");
    let fields = call["fields"].as_array_mut().expect("fields");
    let mut y = ring_queue::single(CLOCKS, "Call", "y", "ix://filament/native/Clock");
    y["multiplicity"]["unique"] = json!(false);
    fields.push(y);
    let mut maybe = ring_queue::single(CLOCKS, "Call", "maybe", &node(CLOCKS, "ClockRef"));
    maybe["presence"] = json!("optional");
    fields.push(maybe);
    fields.push(ring_queue::field(
        CLOCKS,
        "Call",
        "refs",
        &node(CLOCKS, "ClockRef"),
        (0, 3, true),
    ));
    fields.push(ring_queue::field(
        CLOCKS,
        "Call",
        "clock_set",
        &node(CLOCKS, "ClockRef"),
        (0, 3, false),
    ));
    if !matches!(q_slots, QSlots::None) {
        let mut q = ring_queue::single(CLOCKS, "Call", "q", "ix://filament/native/Clock");
        q["multiplicity"] = json!({"lower": 0, "ordered": true, "unique": false});
        if let QSlots::Max(upper) = q_slots {
            q["multiplicity"]["upper"] = json!(upper);
        }
        fields.push(q);
    }
    if remove_x {
        fields.retain(|field| field["name"] != "x");
    }
    let selected = if remove_x { "y" } else { "x" };
    // Definedness::range_path documents that presence uses stable_path,
    // which takes a "model read only in a state clause (FR-104)".
    // Its local-root rule is `NodeKind::Local(slot) => break *slot`.
    // Bind the optional read once so present/value share that stable local
    // rather than trying to prove presence of a function's model Attribute.
    let stored_invariant = if include_stored_invariant {
        format!(
            "invariant Stored using m on C::Call at current {{ self.r = ref(self.{selected}) }}\n"
        )
    } else {
        String::new()
    };
    let body = format!(
        "type ClockRefCount = Integer;\n{}\n\
         protocol Places using p over (call: C::Call) on each (opened: Boolean) when (opened) {{\n\
           capture chosen: Reference<Clock> = ref(call.{selected});\n\
           capture used: Integer = count(c in C::calls where ref(c.{selected}) = call.r);\n\
           capture busy: Boolean = only(c in C::calls where c.n = 2: ref(c.{selected})) = call.r;\n\
           capture retained_y: Reference<Clock> = ref(call.y);\n\
           capture echoed: Reference<Clock> = chosen;\n\
           role Observer on C::Call;\n\
           run sequence Main {{ check Ready using v {{ true }}; }}\n\
           finish End as (outcome: Boolean) {{ true }};\n\
         }}\n\
         {stored_invariant}\
         function stored using m(c: Reference<C::Call>): Reference<Clock> pure {{ deref(c).r }}\n\
         function maybe_stored using m(c: Reference<C::Call>): Reference<Clock> pure {{ let maybe = deref(c).maybe in if present(maybe) then value(maybe) else deref(c).r }}\n\
         function has_maybe using m(c: Reference<C::Call>): Boolean pure {{ present(deref(c).maybe) }}\n\
         function stored_refs using m(c: Reference<C::Call>): Sequence<Reference<Clock>>[0, 3] pure {{ deref(c).refs }}",
        clock_refinement(&format!(
            "used = count(c in C::calls where ref(c.{selected}) = self.r);\n\
             busy = only(c in C::calls where c.n = 2: ref(c.{selected})) = self.r;\n\
             chosen = ref(self.{selected});\n\
             set_count = count<ClockRefCount>(item in self.clock_set: item = ref(self.{selected}));\n\
             set_exists = exists(item in self.clock_set: item = ref(self.{selected}));\n\
             set_all = forall(item in self.clock_set: item = ref(self.{selected}));\n\
             set_only = only(item in self.clock_set: item);"
        )),
        stored_invariant = stored_invariant,
    );
    ring_queue::check_models_with_profiles(
        &serde_json::to_vec(&queue).expect("queue"),
        ("C", CLOCKS, &serde_json::to_vec(&calls).expect("calls")),
        true,
        "profile p = \"filament.protocol.finite-global/v1\";\n",
        &body,
    )
    .unwrap_or_else(|refusals| {
        panic!(
            "clock fixture checks: {:?}",
            refusals
                .iter()
                .map(|r| (&r.refusal, r.at.as_str()))
                .collect::<Vec<_>>()
        )
    })
}

/// A small source model with no scalar Reference<Clock> fields. The only
/// clock-reference input is an empty placeholder Set, which the AC test
/// replaces with typed candidates from ModelSystem's domain.
fn clock_set_fixture() -> Checked {
    let mut queue: Json = serde_json::from_slice(&ring_queue::queue_spec()).expect("queue JSON");
    let mut calls: Json = serde_json::from_slice(&ring_queue::clock_calls()).expect("calls JSON");
    for (document, domain) in [(&mut queue, QUEUE), (&mut calls, CLOCKS)] {
        let mut reference = ring_queue::declaration(
            domain,
            "ClockRef",
            "unused",
            json!({"target":"ix://filament/native/Clock"}),
        );
        reference["kind"] = json!("reference");
        document["types"]
            .as_array_mut()
            .expect("types")
            .push(reference);
    }
    queue["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == node(QUEUE, "Queue"))
        .expect("Queue")
        .get_mut("fields")
        .and_then(Json::as_array_mut)
        .expect("Queue fields")
        .extend([
            ring_queue::field(
                QUEUE,
                "Queue",
                "clock_set",
                &node(QUEUE, "ClockRef"),
                (0, 3, false),
            ),
            ring_queue::single(QUEUE, "Queue", "set_count", "ix://filament/native/Integer"),
            ring_queue::single(QUEUE, "Queue", "set_exists", "ix://filament/native/Boolean"),
            ring_queue::single(QUEUE, "Queue", "set_all", "ix://filament/native/Boolean"),
            ring_queue::single(QUEUE, "Queue", "set_only", &node(QUEUE, "ClockRef")),
        ]);
    calls["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == node(CLOCKS, "Call"))
        .expect("Call")
        .get_mut("fields")
        .and_then(Json::as_array_mut)
        .expect("Call fields")
        .push(ring_queue::field(
            CLOCKS,
            "Call",
            "clock_set",
            &node(CLOCKS, "ClockRef"),
            (0, 3, false),
        ));
    let rows = "set_count = count<ClockRefCount>(item in self.clock_set: item = item);\n\
                set_exists = exists(item in self.clock_set: item = item);\n\
                set_all = forall(item in self.clock_set: item = item);\n\
                set_only = only(item in (self.clock_set): item);";
    let body = format!("type ClockRefCount = Integer;\n{}", clock_refinement(rows));
    ring_queue::check_models_with_profiles(
        &serde_json::to_vec(&queue).expect("queue"),
        ("C", CLOCKS, &serde_json::to_vec(&calls).expect("calls")),
        true,
        "",
        &body,
    )
    .unwrap_or_else(|refusals| {
        panic!(
            "Set-only fixture checks: {:?}",
            refusals
                .iter()
                .map(|refusal| (&refusal.refusal, refusal.at.as_str()))
                .collect::<Vec<_>>()
        )
    })
}

fn clock_set_snapshot() -> BTreeMap<DocumentRef, Vec<u8>> {
    let objects = [("c1", "1"), ("c2", "2")]
        .into_iter()
        .map(|(owner, n)| {
            json!({
                "key": owner,
                "type": node(CLOCKS, "Call"),
                "fields": {"n": {"integer": n}, "d": {"integer": "0"}, "clock_set": {"set": []}}
            })
        })
        .collect::<Vec<_>>();
    let document = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "clock-v2"},
        "observation": "current",
        "model": {"identity": CLOCKS},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": node(CLOCKS, "calls"), "complete": true, "objects": objects}]
    });
    BTreeMap::from([(identity(), serde_json::to_vec(&document).expect("snapshot"))])
}

fn replace_encoded_field(node: &mut Json, name: &str, replacement: Json) -> bool {
    match node {
        Json::Object(members) => {
            if members.get("name").and_then(Json::as_str) == Some(name) {
                if let Some(value) = members.get_mut("value") {
                    *value = replacement;
                    return true;
                }
            }
            members
                .values_mut()
                .any(|member| replace_encoded_field(member, name, replacement.clone()))
        }
        Json::Array(items) => items
            .iter_mut()
            .any(|item| replace_encoded_field(item, name, replacement.clone())),
        _ => false,
    }
}

/// Prepare one raw fixture input on the existing finite restoration policy,
/// before the separately measured VM or arena receives it.
fn clock_input_reference(
    universe: filament_exact::UniverseId,
    text: &str,
) -> Result<ClockPlaceReference, filament_exact::Stop> {
    ClockPlaceReference::new(universe, text, &route::bounds(), &route::builder(4_000_000))
}

#[trace("TC-3084", "FR-1040-AC-11", "FR-1040-AC-12")]
#[test]
fn clock_reference_values_restore_from_state_key_with_equality() {
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
    };
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let checked = clock_set_fixture();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = clock_set_snapshot();
    let population = key(CLOCKS, "calls");
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let system = ModelSystem::new(
        ModelSimulationRequest {
            input: ModelCheckInput::source(&package),
            packages: &checked.packages,
            snapshots: &snapshots,
            initial: vec![identity()],
            universes: vec![PopulationUniverse {
                population: population.clone(),
                keys: vec!["c1".to_owned(), "c2".to_owned()],
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000,
                },
                emit: EmitLimits::fixture(),
            },
        },
        &mut ctx,
    )
    .expect("the Source ModelSystem admits ordinary owners");
    let original = &system
        .initial_states(&ctx)
        .expect("the fixture native initial domain constructs")[0];
    let (initial_bytes, _) = system
        .state_key(
            original,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &ctx,
        )
        .expect("state key encodes");
    let mut encoded: Json = serde_json::from_slice(&initial_bytes).expect("canonical state key");
    let clock_set = json!({
        "type": "set",
        "elements": [
            {"type": "clock_reference", "place_id": expected_place("c1", "x")},
            {"type": "clock_reference", "place_id": expected_place("c2", "x")}
        ]
    });
    assert!(replace_encoded_field(&mut encoded, "clock_set", clock_set));
    let bytes = serde_json::to_vec(&encoded).expect("canonical seeded state key");
    let restored = system
        .restore_state_key(
            &bytes,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &ctx,
        )
        .expect("clock-reference state key restores");
    let (restored_bytes, _) = system
        .state_key(
            &restored,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &ctx,
        )
        .expect("restored key encodes");
    assert_eq!(restored_bytes, bytes);

    let field = system
        .fields_of(&key(CLOCKS, "Call"))
        .expect("Call fields")
        .iter()
        .find(|field| field.name == "clock_set")
        .expect("clock_set field")
        .key
        .clone();
    let restored_value = &restored.state().populations[&population]["c1"].fields[&field];
    let Value::Collection(restored_set) = &**restored_value else {
        panic!("restored value is a typed ClockReference Set");
    };
    let restored_ids = restored_set
        .elements()
        .iter()
        .map(|value| match value {
            Value::ClockReference(reference) => reference.text().to_owned(),
            _ => panic!("each restored Set member is a ClockReference"),
        })
        .collect::<Vec<_>>();
    assert_eq!(
        restored_ids,
        [expected_place("c1", "x"), expected_place("c2", "x")]
    );
    for value in restored_set.elements() {
        let Value::ClockReference(reference) = value else {
            unreachable!("checked above")
        };
        let matches_candidate = system
            .clock_reference_identities(&route::root(&route::bounds()))
            .expect("candidate identities")
            .iter()
            .any(|candidate| {
                candidate.object().as_str() == reference.text()
                    && candidate.universe() == reference.universe()
            });
        assert!(
            matches_candidate,
            "restored typed identity equals its model candidate"
        );
    }
}

/// An independent FR-230 grammar oracle. All five components contain only
/// arrays and strings, so serde's compact JSON is already RFC 8785 canonical.
fn expected_place(owner: &str, field: &str) -> String {
    let scope = json!(["model", CLOCKS, node(CLOCKS, "Call")]);
    let components = [
        json!(["model", CLOCKS, node(CLOCKS, "calls")]),
        json!(owner),
        scope.clone(),
        json!([[
            "field",
            scope,
            node(CLOCKS, &format!("Call/{field}")),
            ["clock"]
        ]]),
        json!([]),
    ];
    let mut text = "place/v2".to_owned();
    for component in components {
        text.push('/');
        for byte in serde_json::to_vec(&component).expect("canonical component") {
            use std::fmt::Write;
            write!(&mut text, "{byte:02x}").expect("write to string");
        }
    }
    text
}

fn identity() -> DocumentRef {
    DocumentRef {
        authority: "test".to_owned(),
        identity: "clock-v2".to_owned(),
    }
}

fn raw_reference(reference: &str) -> Json {
    json!({"reference":{"population":node(CLOCKS,"calls"),"key":reference}})
}

fn snapshot(first: &str, second: &str, present: bool) -> BTreeMap<DocumentRef, Vec<u8>> {
    let objects: Vec<_> = [("c1", "1", first), ("c2", "2", second)].into_iter().map(|(owner, n, reference)| json!({
        "key":owner,"type":node(CLOCKS,"Call"),"fields":{
            "n":{"integer":n},"d":{"integer":"0"},"r":raw_reference(reference),
            "maybe":if present {json!({"present":raw_reference(second)})} else {json!({"absent":{}})},
            "refs":{"sequence":[raw_reference(second),raw_reference(first)]},
            // Source admission needs a concrete placeholder; the AC-11 test
            // replaces this field with values from the typed model domain.
            "clock_set":{"set":[]}
        }
    })).collect();
    let document = json!({
        "format":"filament.state.snapshot/v1",
        "identity":{"authority":"test","identity":"clock-v2"},
        "observation":"current","model":{"identity":CLOCKS},
        "anchor":{"kind":"initialization","name":"start"},
        "populations":[{"population":node(CLOCKS,"calls"),"complete":true,"objects":objects}]
    });
    BTreeMap::from([(identity(), serde_json::to_vec(&document).expect("snapshot"))])
}

/// The place identities of the Clock references `value` holds.
fn clock_texts(value: &Value) -> String {
    match value {
        Value::ClockReference(reference) => reference.text().to_owned(),
        Value::Option(option) => option.payload().map(clock_texts).unwrap_or_default(),
        Value::Collection(collection) => collection.elements().iter().map(clock_texts).collect(),
        _ => String::new(),
    }
}

fn completed(evaluation: Evaluation) -> Value {
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => value,
        other => panic!("evaluation completes: {other:?}"),
    }
}

fn owner(environment: &ObjectEnvironment, name: &str) -> ObjectReference {
    environment
        .population_members(&fsl_semantics::model::key::PopulationKey::decode(node(
            CLOCKS, "calls",
        )))
        .expect("calls")
        .iter()
        .find(|owner| owner.object().as_str() == name)
        .expect("admitted owner")
        .clone()
}

fn capture(
    package: &CheckedPackage,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    snapshots: &BTreeMap<DocumentRef, Vec<u8>>,
    index: usize,
    name: &str,
) -> Value {
    let view = fsl_package::evaluation_view::evaluation_view(package);
    let observation = view.admit_protocol_observation(
        &filament_checked::model::domain_package::DomainPackageRef {
            identity: CLOCKS.to_owned(),
        },
        packages,
        ModelNormalizationLimits::default(),
        snapshots,
        &identity(),
        ObservationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    );
    let Ok(ObservationAdmission::Admitted(admitted)) = &observation else {
        panic!("actual protocol observation admits: {observation:?}")
    };
    let environment = admitted.environment();
    let keys = package
        .checked()
        .protocol_node_keys("Places")
        .expect("protocol keys");
    let binder = keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "call")
        .expect("owner binder");
    let supply = ProtocolSupply {
        binders: vec![(
            binder.node().clone(),
            ProtocolSuppliedValue {
                value: SuppliedValue::Value(Value::Reference(owner(environment, name))),
                references: vec![ProtocolReferenceOccurrence {
                    path: Vec::new(),
                    population: environment
                        .population_node(&fsl_semantics::model::key::PopulationKey::decode(node(
                            CLOCKS, "calls",
                        )))
                        .expect("authenticated population")
                        .clone(),
                }],
            },
        )],
        observation: Some(observation.as_ref().expect("the admission completes")),
    };
    let slot = ProtocolSlot {
        node: keys.clause().cloned().expect("protocol root"),
        member: "captures".to_owned(),
        index: Some(index),
    };
    let ProtocolSlotEvaluation::Evaluated(evaluation) = package
        .evaluate_protocol_slot(&slot, &supply, &mut route::root(&route::bounds()))
        .expect("actual seeded protocol capture")
    else {
        panic!("protocol capture must be available")
    };
    completed(evaluation)
}

fn assert_value(actual: &Value, expected: &Value) {
    assert_eq!(
        filament_exact::compare_keys(
            actual,
            expected,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES)
        ),
        Ok(Some(std::cmp::Ordering::Equal)),
        "actual {actual:?}; expected {expected:?}"
    );
}

fn assert_producer_clause(
    package: &CheckedPackage,
    evaluator: &impl CheckedPackageEvaluation,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    snapshots: &BTreeMap<DocumentRef, Vec<u8>>,
    first_matches: bool,
) {
    let clause = package
        .checked()
        .state_clause("Stored")
        .expect("checked invariant");
    let facts = ClauseFacts {
        identity: clause.identity().clone(),
        kind: clause.kind(),
        context: clause.context().clone(),
        operation: None,
        operations: package
            .checked()
            .scope()
            .operations()
            .checked_copy(&route::bounds(), &route::builder(route::STORAGE_BYTES))
            .expect("the route bounds admit the copy"),
        named_populations: fsl_semantics::source::state_clause_named_reads(clause),
        read_members: None,
    };
    for name in ["c1", "c2"] {
        let observations = admit_observations(
            package.model_inputs(),
            types,
            &facts,
            packages,
            ModelNormalizationLimits::default(),
            &Provisions {
                snapshots,
                invocations: &BTreeMap::new(),
            },
            &ClauseSelection {
                name: "Stored".to_owned(),
                input: ClauseSelectionInput::Current {
                    snapshot: identity(),
                    anchor: SelectedAnchor {
                        kind: AnchorKind::Initialization,
                        name: "start".to_owned(),
                    },
                    self_object: Some(SelectedObject {
                        population: fsl_semantics::model::key::PopulationKey::decode(node(
                            CLOCKS, "calls",
                        )),
                        key: name.to_owned(),
                    }),
                },
            },
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("raw clause admission retains explicit owner population");
        assert!(
            observations.self_population.is_some(),
            "producer has authenticated P"
        );
        let evaluation = evaluator
            .evaluate_clause(
                &QualifiedName::unqualified(
                    "Stored",
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("name"),
                &observations,
                &mut route::root(&route::bounds()),
            )
            .expect("actual route evaluates its Clock producer");
        assert_value(
            &completed(evaluation.evaluation),
            &Value::Boolean(name != "c1" || first_matches),
        );
    }
}

fn assert_supplied_clock_data(
    evaluator: &impl CheckedPackageEvaluation,
    observation: &ObservationAdmission<fsl_package::AdmittedProtocolObservation<'_>>,
    slot: &ProtocolSlot,
    binder: &filament_exact::NodeKey,
    reference: &ClockPlaceReference,
    complete: bool,
) {
    use filament_eval::{CallAdmissionFailure, CallAdmissionLocus, CallFailure};
    let ObservationAdmission::Admitted(admitted) = observation else {
        panic!("the current observation admits before binder completeness: {observation:?}")
    };
    let population = admitted
        .environment()
        .population_node(&fsl_semantics::model::key::PopulationKey::decode(node(
            CLOCKS, "calls",
        )))
        .expect("actual supplied owner population")
        .clone();
    let supply = |reference: ClockPlaceReference| ProtocolSupply {
        binders: vec![(
            binder.clone(),
            ProtocolSuppliedValue {
                value: SuppliedValue::Value(Value::ClockReference(reference)),
                // ClockReference is a typed scalar, not an ObjectReference
                // occurrence. Its population admission is checked from the
                // authenticated clock reference itself.
                references: Vec::new(),
            },
        )],
        observation: Some(observation),
    };
    let forged = clock_input_reference(
        reference.universe().clone(),
        &expected_place("c1", "undeclared"),
    )
    .expect("canonical undeclared clock place");
    if complete {
        let ProtocolSlotEvaluation::Evaluated(evaluation) = evaluator
            .evaluate_protocol_slot(
                slot,
                &supply(place_copy(reference)),
                &mut route::root(&route::bounds()),
            )
            .expect("Clock DATA supply")
        else {
            panic!("supplied Clock DATA is available");
        };
        assert_value(
            &completed(evaluation),
            &Value::ClockReference(place_copy(reference)),
        );
    }
    let failure = evaluator
        .evaluate_protocol_slot(slot, &supply(forged), &mut route::root(&route::bounds()))
        .expect_err("an undeclared Clock target is never accepted");
    let CallFailure::Admission(failure) = failure else {
        panic!("typed admission refusal");
    };
    let record = match (*failure, complete) {
        (CallAdmissionFailure::Refused(record), true) => {
            assert_eq!(
                record.record.catalog,
                CatalogCode::new("dangling_reference", "absent-target-in-complete-population")
            );
            record
        }
        (CallAdmissionFailure::Incomplete(record), false) => {
            assert_eq!(
                record.record.catalog,
                CatalogCode::new("incomplete_population", "incomplete-scope")
            );
            record
        }
        (other, _) => {
            panic!("owner population completeness precedes Clock target presence: {other:?}")
        }
    };
    assert!(record.record.path.is_empty());
    if complete {
        assert_eq!(record.locus, CallAdmissionLocus::Binder(binder.to_owned()));
    } else {
        assert_eq!(record.locus, CallAdmissionLocus::Population(population));
    }
}

/// Clock DATA retains explicit P without being tested as a Call object;
/// complete-population admission still precedes declared-place membership.
#[trace("FR-106-AC-65", "FR-390-AC-6", "TC-464")]
#[test]
fn supplied_clock_data_validates_owner_population_on_source_and_bare() {
    let checked = clock_reference_admission_fixture(false, QSlots::None);
    let package = CheckedPackage::link(checked.graph);
    let snapshots = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    let Value::ClockReference(reference) =
        capture(&package, &checked.packages, &snapshots, 0, "c1")
    else {
        panic!("actual seeded producer");
    };
    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).expect("name"),
        &checked.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("actual package read");
    let rows = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("equality");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("Bare")
        .with_call_model(
            &checked.packages,
            ModelNormalizationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the call model");
    let keys = package
        .checked()
        .protocol_node_keys("Places")
        .expect("keys");
    let binder = &keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "chosen")
        .expect("Clock DATA binder")
        .node();
    let slot = ProtocolSlot {
        node: keys.clause().cloned().expect("protocol"),
        member: "captures".to_owned(),
        index: Some(4),
    };
    let model = filament_checked::model::domain_package::DomainPackageRef {
        identity: CLOCKS.to_owned(),
    };
    for complete in [true, false] {
        let mut document: Json =
            serde_json::from_slice(snapshots.get(&identity()).expect("snapshot")).expect("JSON");
        document["populations"][0]["complete"] = json!(complete);
        let snapshots =
            BTreeMap::from([(identity(), serde_json::to_vec(&document).expect("snapshot"))]);
        let view = fsl_package::evaluation_view::evaluation_view(&package);
        let source_observation = view.admit_protocol_observation(
            &model,
            &checked.packages,
            ModelNormalizationLimits::default(),
            &snapshots,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        );
        assert_supplied_clock_data(
            &package,
            source_observation
                .as_ref()
                .expect("the admission completes"),
            &slot,
            binder,
            &reference,
            complete,
        );
        let bare_observation = bare.admit_protocol_observation(
            &model,
            fsl_package_read::ModelDocuments {
                packages: &checked.packages,
                limits: ModelNormalizationLimits::default(),
            },
            fsl_package_read::SnapshotProvision {
                snapshots: &snapshots,
                selected: &identity(),
                limits: ObservationLimits::default(),
            },
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        );
        assert_supplied_clock_data(
            &bare,
            bare_observation
                .as_ref()
                .expect("the route bounds admit the observation"),
            &slot,
            binder,
            &reference,
            complete,
        );
    }
}

#[trace("FR-390-AC-23")]
#[test]
fn external_clock_reference_supply_without_declared_membership_is_typed_dangling_on_source_and_bare(
) {
    use filament_eval::{CallAdmissionFailure, CallAdmissionLocus, CallFailure};

    let checked = clock_reference_admission_fixture(false, QSlots::None);
    let package = CheckedPackage::link(checked.graph);
    let snapshots = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    let Value::ClockReference(reference) =
        capture(&package, &checked.packages, &snapshots, 0, "c1")
    else {
        panic!("actual seeded producer")
    };
    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).expect("name"),
        &checked.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("actual package read");
    let rows = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("equality");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("Bare")
        .with_call_model(
            &checked.packages,
            ModelNormalizationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the call model");
    let model = filament_checked::model::domain_package::DomainPackageRef {
        identity: CLOCKS.to_owned(),
    };
    let source_observation = fsl_package::evaluation_view::evaluation_view(&package)
        .admit_protocol_observation(
            &model,
            &checked.packages,
            ModelNormalizationLimits::default(),
            &snapshots,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        );
    let bare_observation = bare.admit_protocol_observation(
        &model,
        fsl_package_read::ModelDocuments {
            packages: &checked.packages,
            limits: ModelNormalizationLimits::default(),
        },
        fsl_package_read::SnapshotProvision {
            snapshots: &snapshots,
            selected: &identity(),
            limits: ObservationLimits::default(),
        },
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    );
    let keys = package
        .checked()
        .protocol_node_keys("Places")
        .expect("keys");
    let binder = keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "chosen")
        .expect("Clock DATA binder")
        .node()
        .clone();
    let slot = ProtocolSlot {
        node: keys.clause().cloned().expect("protocol root"),
        member: "captures".to_owned(),
        index: Some(4),
    };
    let forged = clock_input_reference(
        reference.universe().clone(),
        &expected_place("c1", "undeclared"),
    )
    .expect("canonical undeclared clock place");
    for (evaluator, observation) in [
        (
            &package as &dyn CheckedPackageEvaluation,
            &source_observation,
        ),
        (&bare as &dyn CheckedPackageEvaluation, &bare_observation),
    ] {
        let supply = ProtocolSupply {
            binders: vec![(
                binder.to_owned(),
                ProtocolSuppliedValue {
                    value: SuppliedValue::Value(Value::ClockReference(place_copy(&forged))),
                    references: Vec::new(),
                },
            )],
            observation: Some(
                observation
                    .as_ref()
                    .expect("the route bounds admit the observation"),
            ),
        };
        let failure = evaluator
            .evaluate_protocol_slot(&slot, &supply, &mut route::root(&route::bounds()))
            .expect_err("an undeclared ClockReference target remains refused");
        let CallFailure::Admission(failure) = failure else {
            panic!("typed dangling-reference refusal")
        };
        let CallAdmissionFailure::Refused(record) = *failure else {
            panic!("typed dangling-reference refusal")
        };
        assert_eq!(
            record.record.catalog,
            CatalogCode::new("dangling_reference", "absent-target-in-complete-population")
        );
        assert_eq!(record.locus, CallAdmissionLocus::Binder(binder.to_owned()));
    }
}

#[trace("TC-464", "TC-3084", "FR-106-AC-72", "FR-106-AC-76")]
#[test]
fn actual_clock_references_roundtrip_as_data_through_source_and_bare() {
    let checked = clock_reference_admission_fixture(false, QSlots::None);
    let package = CheckedPackage::link(checked.graph);
    let model = StateModel::new(
        package.model_inputs(),
        crate::kernel::built(
            package
                .checked()
                .scope()
                .types()
                .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
        ),
        &checked.packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("model");
    let seed = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    let (state, _) = model
        .admit_initial(
            &seed,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("declared v2 seed snapshot");
    model
        .observation(
            &state,
            identity(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("admitted state observes");
    let places: Vec<_> = ["c1", "c2"]
        .into_iter()
        .map(|name| {
            let Value::ClockReference(reference) =
                capture(&package, &checked.packages, &seed, 0, name)
            else {
                panic!("Clock producer returns Reference")
            };
            assert_eq!(reference.text(), expected_place(name, "x"));
            assert_ne!(reference.text(), name, "place is not owner object key");
            reference
        })
        .collect();
    assert_ne!(places[0], places[1], "actual owners distinguish places");
    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).expect("name"),
        &checked.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("Source emits and strict reader admits");
    let rows = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("identity rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("equality rows");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("Bare supply")
        .with_call_model(
            &checked.packages,
            ModelNormalizationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the call model");
    for present in [true, false] {
        let mut snapshots = snapshot(places[0].text(), places[1].text(), present);
        if !present {
            let mut document: Json =
                serde_json::from_slice(&snapshots[&identity()]).expect("snapshot");
            document["populations"][0]["objects"][0]["fields"]["r"] =
                raw_reference(places[1].text());
            snapshots.insert(identity(), serde_json::to_vec(&document).expect("snapshot"));
        }
        let (state, _) = model
            .admit_initial(
                &snapshots,
                &identity(),
                ObservationLimits::default(),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("actual references read back");
        let source = model
            .observation(
                &state,
                identity(),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("readback observation");
        let (bytes, _) = bare
            .admit_call_snapshot(
                fsl_package_read::ModelDocuments {
                    packages: &checked.packages,
                    limits: ModelNormalizationLimits::default(),
                },
                fsl_package_read::SnapshotProvision {
                    snapshots: &snapshots,
                    selected: &identity(),
                    limits: ObservationLimits::default(),
                },
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("actual Bare raw admission");
        for (index, name) in ["c1", "c2"].into_iter().enumerate() {
            for function in ["stored", "has_maybe", "stored_refs"]
                .into_iter()
                .chain(present.then_some("maybe_stored"))
            {
                let function_name = function;
                let function = QualifiedName::unqualified(
                    function_name,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("function");
                let source_value = completed(
                    package
                        .call(
                            &function,
                            vec![Value::Reference(owner(&source.environment, name))],
                            &source.environment,
                            &mut route::root(&route::bounds()),
                        )
                        .expect("source stored-data call"),
                );
                let bare_value = completed(
                    bare.call(
                        &function,
                        vec![Value::Reference(owner(&bytes, name))],
                        &bytes,
                        &mut route::root(&route::bounds()),
                    )
                    .expect("actual Bare stored-data call"),
                );
                assert_value(&bare_value, &source_value);
                match function_name {
                    "stored" => assert_value(
                        &bare_value,
                        &Value::ClockReference(place_copy(
                            &places[if !present && index == 0 { 1 } else { index }],
                        )),
                    ),
                    "maybe_stored" => {
                        assert_value(&bare_value, &Value::ClockReference(place_copy(&places[1])))
                    }
                    "has_maybe" => assert_value(&bare_value, &Value::Boolean(present)),
                    "stored_refs" => {
                        let Value::Collection(refs) = bare_value else {
                            panic!("stored sequence")
                        };
                        assert_eq!(refs.elements().len(), 2);
                        assert_value(
                            &refs.elements()[0],
                            &Value::ClockReference(place_copy(&places[1])),
                        );
                        assert_value(
                            &refs.elements()[1],
                            &Value::ClockReference(place_copy(&places[0])),
                        );
                    }
                    _ => unreachable!("fixture function"),
                }
            }
        }
    }
}

/// The Source protocol-query captures keep their expected results: a query
/// binder inside a capture initializer is not a supplied frame source.
#[trace("TC-464", "FR-106-AC-72", "FR-106-AC-76")]
#[test]
fn clock_reference_query_captures_keep_their_expected_results() {
    let checked = clock_reference_admission_fixture(false, QSlots::None);
    let package = CheckedPackage::link(checked.graph);
    for present in [true, false] {
        let mut snapshots = snapshot(
            &expected_place("c1", "x"),
            &expected_place("c2", "x"),
            present,
        );
        if !present {
            let mut document: Json =
                serde_json::from_slice(&snapshots[&identity()]).expect("snapshot");
            document["populations"][0]["objects"][0]["fields"]["r"] =
                raw_reference(&expected_place("c2", "x"));
            snapshots.insert(identity(), serde_json::to_vec(&document).expect("snapshot"));
        }
        for (index, name) in ["c1", "c2"].into_iter().enumerate() {
            assert_value(
                &capture(&package, &checked.packages, &snapshots, 1, name),
                &Value::Integer(Integer::from(1_i64)),
            );
            assert_value(
                &capture(&package, &checked.packages, &snapshots, 2, name),
                &Value::Boolean(index == 1 || !present),
            );
        }
    }
}

#[trace("TC-464", "FR-106-AC-73", "FR-106-AC-76")]
#[test]
fn removing_x_never_rebinds_its_actual_reference_to_y_at_the_reused_ordinal() {
    let checked = clock_reference_admission_fixture(false, QSlots::None);
    let package = CheckedPackage::link(checked.graph);
    let model = StateModel::new(
        package.model_inputs(),
        crate::kernel::built(
            package
                .checked()
                .scope()
                .types()
                .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
        ),
        &checked.packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("original model");
    let seed = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    let (state, _) = model
        .admit_initial(
            &seed,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("original declared snapshot");
    model
        .observation(
            &state,
            identity(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("original state");
    let Value::ClockReference(old_x) = capture(&package, &checked.packages, &seed, 0, "c1") else {
        panic!("actual old x reference")
    };
    let Value::ClockReference(old_y) = capture(&package, &checked.packages, &seed, 3, "c1") else {
        panic!("actual retained y reference before removing x")
    };
    let old_ordinal = package
        .checker_record()
        .timed_model("C")
        .expect("timed")
        .clock_fields()
        .find(|(_, field)| field.field() == &key(CLOCKS, "Call/x"))
        .expect("x")
        .0;
    let changed = clock_reference_admission_fixture(true, QSlots::None);
    let next = CheckedPackage::link(changed.graph);
    let new_ordinal = next
        .checker_record()
        .timed_model("C")
        .expect("timed")
        .clock_fields()
        .find(|(_, field)| field.field() == &key(CLOCKS, "Call/y"))
        .expect("y retained")
        .0;
    assert_eq!(
        old_ordinal, new_ordinal,
        "y genuinely reuses x's internal clock ordinal"
    );
    let model = StateModel::new(
        next.model_inputs(),
        crate::kernel::built(
            next.checked()
                .scope()
                .types()
                .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
        ),
        &changed.packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("changed model");
    let read = fsl_package::read_evaluation_package(
        &next,
        fsl_semantics::library::LibraryName::new(next.checked().package_name()).expect("name"),
        &changed.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("changed emitted package reads");
    let rows = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("equality");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("Bare supply");
    let valid = snapshot(&expected_place("c1", "y"), &expected_place("c2", "y"), true);
    let (state, _) = model
        .admit_initial(
            &valid,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("retained y admits");
    model
        .observation(
            &state,
            identity(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("changed state");
    let Value::ClockReference(y) = capture(&next, &changed.packages, &valid, 0, "c1") else {
        panic!("actual y")
    };
    assert_ne!(
        old_x, y,
        "full actual references cannot alias at a reused ordinal"
    );
    assert_eq!(
        old_y, y,
        "the surviving original declaration retains its full identity"
    );
    bare.admit_call_snapshot(
        fsl_package_read::ModelDocuments {
            packages: &changed.packages,
            limits: ModelNormalizationLimits::default(),
        },
        fsl_package_read::SnapshotProvision {
            snapshots: &valid,
            selected: &identity(),
            limits: ObservationLimits::default(),
        },
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("Bare admits retained y positive control");
    for field in ["r", "maybe", "refs"] {
        let mut document: Json = serde_json::from_slice(&valid[&identity()]).expect("snapshot");
        let old = raw_reference(old_x.text());
        document["populations"][0]["objects"][0]["fields"][field] = match field {
            "r" => old,
            "maybe" => json!({"present":old}),
            "refs" => json!({"sequence":[old, raw_reference(y.text())]}),
            _ => unreachable!("fixture field"),
        };
        let snapshots =
            BTreeMap::from([(identity(), serde_json::to_vec(&document).expect("snapshot"))]);
        let source = model
            .admit_initial(
                &snapshots,
                &identity(),
                ObservationLimits::default(),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect_err("old x must be undeclared");
        let bytes = bare
            .admit_call_snapshot(
                fsl_package_read::ModelDocuments {
                    packages: &changed.packages,
                    limits: ModelNormalizationLimits::default(),
                },
                fsl_package_read::SnapshotProvision {
                    snapshots: &snapshots,
                    selected: &identity(),
                    limits: ObservationLimits::default(),
                },
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect_err("Bare must reject old x, never resolve y");
        let mut path = vec![
            PathStep::Field("populations".to_owned()),
            PathStep::Index(0),
            PathStep::Field("objects".to_owned()),
            PathStep::Index(0),
            PathStep::Field("fields".to_owned()),
            PathStep::Field(field.to_owned()),
        ];
        let suffix = match field {
            "maybe" => {
                path.push(PathStep::OptionValue);
                "/present"
            }
            "refs" => {
                path.push(PathStep::Index(0));
                "/sequence/0"
            }
            _ => "",
        };
        let expected = AdmissionRecord {
            catalog: CatalogCode::new("dangling_reference", "absent-target-in-complete-population"),
            fields: BTreeMap::from([
                ("document", identity().identity),
                ("population", node(CLOCKS, "calls")),
                ("object", "c1".to_owned()),
                ("field", field.to_owned()),
                ("target", old_x.text().to_owned()),
                (
                    "path",
                    format!("/populations/0/objects/0/fields/{field}{suffix}"),
                ),
            ])
            .into(),
            path,
            kernel: None,
        };
        for refusal in [source, bytes] {
            let AdmissionFailure::Refused(record) = refusal else {
                panic!("typed stale-reference refusal")
            };
            assert_eq!(
                *record, expected,
                "exact stale-reference owner, target and nested path"
            );
        }
    }
}

/// Authenticated scope disagreement is malformed input, independently of the
/// dangling outcome for an old field removed from the correct declaration.
#[trace("TC-464", "FR-230-AC-45")]
#[test]
fn clock_reference_scope_disagreement_is_invalid_input_on_source_and_bare() {
    use filament_eval::{CallAdmissionFailure, CallAdmissionLocus, CallFailure};
    use fsl_semantics::model::clock_reference::identity::{DeclarationScope, PlaceIdentity};

    let checked = clock_reference_admission_fixture(false, QSlots::None);
    let package = CheckedPackage::link(checked.graph);
    let model = StateModel::new(
        package.model_inputs(),
        crate::kernel::built(
            package
                .checked()
                .scope()
                .types()
                .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
        ),
        &checked.packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("actual model declarations");
    let valid = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    let Value::ClockReference(reference) = capture(&package, &checked.packages, &valid, 0, "c1")
    else {
        panic!("actual seeded Clock producer");
    };
    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).expect("name"),
        &checked.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("actual checked package emits and reads");
    let rows = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("identity rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("equality rows");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("actual Bare supply")
        .with_call_model(
            &checked.packages,
            ModelNormalizationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the call model");
    model
        .admit_initial(
            &valid,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("unchanged reference admits on Source");
    bare.admit_call_snapshot(
        fsl_package_read::ModelDocuments {
            packages: &checked.packages,
            limits: ModelNormalizationLimits::default(),
        },
        fsl_package_read::SnapshotProvision {
            snapshots: &valid,
            selected: &identity(),
            limits: ObservationLimits::default(),
        },
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("unchanged reference admits on Bare");

    for changed_component in ["population", "scope"] {
        let mut changed =
            PlaceIdentity::decode(reference.text(), filament_canonical::Limits::new(4096))
                .expect("actual producer's canonical identity");
        match changed_component {
            "population" => {
                changed.population = DeclarationScope::Model {
                    identity: QUEUE.to_owned(),
                    declaration: node(QUEUE, "queues"),
                }
            }
            "scope" => {
                changed.template.scope = DeclarationScope::Model {
                    identity: QUEUE.to_owned(),
                    declaration: node(QUEUE, "Queue"),
                }
            }
            _ => unreachable!("two scope components"),
        }
        let changed = changed
            .encode(filament_canonical::Limits::new(4096))
            .expect("canonical hostile payload");
        for field in ["r", "maybe", "refs"] {
            let mut document: Json = serde_json::from_slice(&valid[&identity()]).expect("snapshot");
            let hostile = raw_reference(&changed);
            document["populations"][0]["objects"][0]["fields"][field] = match field {
                "r" => hostile,
                "maybe" => json!({"present":hostile}),
                "refs" => json!({"sequence":[hostile,raw_reference(reference.text())]}),
                _ => unreachable!("three transport fields"),
            };
            let snapshots =
                BTreeMap::from([(identity(), serde_json::to_vec(&document).expect("snapshot"))]);
            let source = model
                .admit_initial(
                    &snapshots,
                    &identity(),
                    ObservationLimits::default(),
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect_err("scope disagreement cannot admit Source state");
            let bytes = bare
                .admit_call_snapshot(
                    fsl_package_read::ModelDocuments {
                        packages: &checked.packages,
                        limits: ModelNormalizationLimits::default(),
                    },
                    fsl_package_read::SnapshotProvision {
                        snapshots: &snapshots,
                        selected: &identity(),
                        limits: ObservationLimits::default(),
                    },
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect_err("scope disagreement cannot admit Bare observation");
            let mut path = vec![
                PathStep::Field("populations".to_owned()),
                PathStep::Index(0),
                PathStep::Field("objects".to_owned()),
                PathStep::Index(0),
                PathStep::Field("fields".to_owned()),
                PathStep::Field(field.to_owned()),
            ];
            let suffix = match field {
                "maybe" => {
                    path.push(PathStep::OptionValue);
                    "/present"
                }
                "refs" => {
                    path.push(PathStep::Index(0));
                    "/sequence/0"
                }
                _ => "",
            };
            let expected = AdmissionRecord {
                catalog: CatalogCode::new("invalid_runtime_input", "invalid-value"),
                fields: BTreeMap::from([
                    ("document", identity().identity),
                    ("target", changed.clone()),
                    ("population", node(CLOCKS, "calls")),
                    ("object", "c1".to_owned()),
                    ("field", field.to_owned()),
                    (
                        "path",
                        format!("/populations/0/objects/0/fields/{field}{suffix}"),
                    ),
                ])
                .into(),
                path,
                kernel: None,
            };
            for failure in [source, bytes] {
                let AdmissionFailure::Refused(record) = failure else {
                    panic!("typed invalid input refusal")
                };
                assert_eq!(
                    *record, expected,
                    "{changed_component} disagreement retains its original {field} locus"
                );
            }
        }
    }

    let (_, foreign_universe) = fsl_semantics::model::observation::declared_type_universe_for(
        package.model_inputs(),
        &checked.packages,
        ModelNormalizationLimits::default(),
        &key(QUEUE, "Queue"),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("actual selected Queue declaration")
    .expect("Queue has a declared universe");
    assert_ne!(
        &foreign_universe,
        reference.universe(),
        "the negative uses a distinct real catalog universe"
    );
    let hostile = clock_input_reference(foreign_universe, reference.text())
        .expect("canonical clock place in a foreign universe");
    let keys = package
        .checked()
        .protocol_node_keys("Places")
        .expect("protocol keys");
    let binder = &keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "chosen")
        .expect("Clock DATA binder")
        .node();
    let slot = ProtocolSlot {
        node: keys.clause().cloned().expect("protocol root"),
        member: "captures".to_owned(),
        index: Some(4),
    };
    let selection = filament_checked::model::domain_package::DomainPackageRef {
        identity: CLOCKS.to_owned(),
    };
    let source_view = fsl_package::evaluation_view::evaluation_view(&package);
    let source = source_view.admit_protocol_observation(
        &selection,
        &checked.packages,
        ModelNormalizationLimits::default(),
        &valid,
        &identity(),
        ObservationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    );
    let bytes = bare.admit_protocol_observation(
        &selection,
        fsl_package_read::ModelDocuments {
            packages: &checked.packages,
            limits: ModelNormalizationLimits::default(),
        },
        fsl_package_read::SnapshotProvision {
            snapshots: &valid,
            selected: &identity(),
            limits: ObservationLimits::default(),
        },
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    );
    for (route, evaluator, observation) in [
        ("Source", &package as &dyn CheckedPackageEvaluation, &source),
        ("Bare", &bare as &dyn CheckedPackageEvaluation, &bytes),
    ] {
        let Ok(ObservationAdmission::Admitted(admitted)) = observation else {
            panic!("{route} complete owner observation admits: {observation:?}")
        };
        let population = admitted
            .environment()
            .population_node(&fsl_semantics::model::key::PopulationKey::decode(node(
                CLOCKS, "calls",
            )))
            .expect("actual owner population")
            .clone();
        let supply = ProtocolSupply {
            binders: vec![(
                (**binder).clone(),
                ProtocolSuppliedValue {
                    value: SuppliedValue::Value(Value::ClockReference(place_copy(&hostile))),
                    references: vec![ProtocolReferenceOccurrence {
                        path: Vec::new(),
                        population,
                    }],
                },
            )],
            observation: Some(
                observation
                    .as_ref()
                    .expect("the route bounds admit the observation"),
            ),
        };
        let failure = evaluator
            .evaluate_protocol_slot(&slot, &supply, &mut route::root(&route::bounds()))
            .expect_err("outer Clock universe disagreement is invalid input");
        let CallFailure::Admission(failure) = failure else {
            panic!("typed call admission refusal")
        };
        let CallAdmissionFailure::Refused(record) = *failure else {
            panic!("complete owner population is not incomplete")
        };
        assert_eq!(
            record.record,
            AdmissionRecord {
                catalog: CatalogCode::new("invalid_runtime_input", "invalid-value"),
                fields: BTreeMap::new().into(),
                path: Vec::new(),
                kernel: None
            }
        );
        assert_eq!(record.locus, CallAdmissionLocus::Binder((**binder).clone()));
    }
}

/// Both routes enter the same atomic declaration table before admission.
/// Colliding entry keys reject both distinct real origins; repeated views of
/// each same original declaration retain one entry and admit real data.
#[trace("FR-106-AC-77", "TC-464")]
#[test]
fn declared_table_collision_refuses_both_origins_and_aliases_admit_on_both_routes() {
    use fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable;
    use fsl_semantics::model::observation::ModelSelections;
    let checked = clock_reference_admission_fixture(false, QSlots::None);
    let package = CheckedPackage::link(checked.graph);
    let snapshots = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    let Value::ClockReference(actual) = capture(&package, &checked.packages, &snapshots, 0, "c1")
    else {
        panic!("actual seeded producer");
    };
    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).expect("name"),
        &checked.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("actual read");
    let rows = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("equality");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("Bare");
    let bare_table = bare
        .clock_declaration_table(&route::bounds(), &route::builder(route::STORAGE_BYTES))
        .expect("actual admitted declarations");
    for (table, types, is_bare) in [
        (
            package.clock_declaration_table(),
            package.checked().scope().types(),
            false,
        ),
        (&bare_table, package.checked().scope().types(), true),
    ] {
        let entries = table.entries().collect::<Vec<_>>();
        let (template, first) = entries[0];
        let (_, second) = entries
            .iter()
            .copied()
            .find(|(_, origin)| *origin != first)
            .expect("two distinct actual original declarations");
        // Exercise the declared-table entry boundary under its collision
        // precondition, using genuine origins from this route. This is not
        // a claim that the fixture's valid source normalizes inconsistently.
        let collision = ClockDeclarationTable::from_entries([
            (template.clone(), first.clone()),
            (template.clone(), second.clone()),
        ])
        .expect_err("a conflicting table is not returned to admission");
        assert_eq!(&collision.first, first);
        assert_eq!(&collision.second, second);
        let cause =
            fsl_semantics::check::CheckCause::DuplicateClockDeclaration(Box::new(collision));
        assert_eq!(
            cause.code(),
            fsl_foundation::diagnostic::Code::ConflictingDeclaration
        );
        assert_eq!(cause.cause(), Some("duplicate-declaration"));
        let aliases = ClockDeclarationTable::from_entries(
            table
                .entries()
                .chain(table.entries())
                .map(|(template, origin)| (template.clone(), origin.clone())),
        )
        .expect("two aliases of each original retain one table view")
        .with_source_declarations(table.source_declarations().clone())
        .with_run_places(table.run_places().map(|(node, place)| {
            (
                node.clone(),
                place.owner.clone(),
                place.template.as_ref().clone(),
            )
        }))
        .expect("actual run declarations retain their checked identity");
        assert_eq!(
            aliases.entries().collect::<Vec<_>>(),
            table.entries().collect::<Vec<_>>()
        );
        if !is_bare {
            let selections = [filament_checked::model::domain_package::DomainPackageRef {
                identity: CLOCKS.to_owned(),
            }];
            let model = StateModel::new(
                ModelSelections::new(&selections, &[]).with_clock_declaration_table(&aliases),
                crate::kernel::built(
                    types.checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
                ),
                &checked.packages,
                ModelNormalizationLimits::default(),
                &crate::kernel::bounds(),
                &crate::kernel::storage(),
            )
            .expect("alias table enters the actual Model");
            let (state, _) = model
                .admit_initial(
                    &snapshots,
                    &identity(),
                    ObservationLimits::default(),
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("otherwise valid snapshot admits with the single alias view");
            let stored =
                &state.populations[&key(CLOCKS, "calls")]["c1"].fields[&key(CLOCKS, "Call/r")];
            assert_value(stored, &Value::ClockReference(place_copy(&actual)));
            model
                .observation(
                    &state,
                    identity(),
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("no partial or counterfeit observation");
        } else {
            let (state, _) = bare
                .admit_call_snapshot(
                    fsl_package_read::ModelDocuments {
                        packages: &checked.packages,
                        limits: ModelNormalizationLimits::default(),
                    },
                    fsl_package_read::SnapshotProvision {
                        snapshots: &snapshots,
                        selected: &identity(),
                        limits: ObservationLimits::default(),
                    },
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("otherwise valid snapshot admits through Bare's raw route");
            assert!(!state.references().is_empty());
        }
    }
}

/// Source and Bare admit a declared Clock identity and refuse an undeclared
/// or malformed one at its actual value locus (FR-106-AC-72/73).
#[trace("FR-106-AC-72", "FR-106-AC-73", "TC-464")]
#[test]
fn raw_clock_data_admits_declared_and_refuses_undeclared_identities() {
    let checked = clock_reference_admission_fixture(false, QSlots::None);
    let package = CheckedPackage::link(checked.graph);
    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).expect("name"),
        &checked.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("the foundation emits and its strict reader admits");
    let rows = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("actual identity rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("actual equality rows");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("the actual Bare view")
        .with_call_model(
            &checked.packages,
            ModelNormalizationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the call model");
    for target in [
        expected_place("c1", "x"),
        expected_place("c1", "removed"),
        "place/v1/not-supported".to_owned(),
    ] {
        let snapshots = snapshot(&target, &expected_place("c2", "x"), true);
        let selected = filament_checked::model::domain_package::DomainPackageRef {
            identity: CLOCKS.to_owned(),
        };
        let source = fsl_package::evaluation_view::evaluation_view(&package)
            .admit_protocol_observation(
                &selected,
                &checked.packages,
                ModelNormalizationLimits::default(),
                &snapshots,
                &identity(),
                ObservationLimits::default(),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            );
        let refusal = if target == expected_place("c1", "x") {
            assert!(
                matches!(source, Ok(ObservationAdmission::Admitted(_))),
                "the declared place admits: {source:?}"
            );
            None
        } else if target.starts_with("place/v2/") {
            Some(CatalogCode::new(
                "dangling_reference",
                "absent-target-in-complete-population",
            ))
        } else {
            Some(CatalogCode::new("invalid_runtime_input", "invalid-value"))
        };
        let expected = refusal.map(|catalog| AdmissionRecord {
            catalog,
            fields: BTreeMap::from([
                ("document", identity().identity),
                ("population", node(CLOCKS, "calls")),
                ("object", "c1".to_owned()),
                ("field", "r".to_owned()),
                ("target", target),
                ("path", "/populations/0/objects/0/fields/r".to_owned()),
            ])
            .into(),
            path: vec![
                PathStep::Field("populations".to_owned()),
                PathStep::Index(0),
                PathStep::Field("objects".to_owned()),
                PathStep::Index(0),
                PathStep::Field("fields".to_owned()),
                PathStep::Field("r".to_owned()),
            ],
            kernel: None,
        });
        match (&source, &expected) {
            (Ok(ObservationAdmission::Admitted(_)), None) => {}
            (Ok(ObservationAdmission::Refused(actual)), Some(expected)) => {
                assert_eq!(actual, expected, "typed Source refusal")
            }
            _ => panic!("Source outcome matches declared/invalid target: {source:?}"),
        }
        let admission = bare
            .admit_protocol_observation(
                &selected,
                fsl_package_read::ModelDocuments {
                    packages: &checked.packages,
                    limits: ModelNormalizationLimits::default(),
                },
                fsl_package_read::SnapshotProvision {
                    snapshots: &snapshots,
                    selected: &identity(),
                    limits: ObservationLimits::default(),
                },
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("the route bounds admit the observation");
        match (&admission, &expected) {
            (ObservationAdmission::Admitted(_), None) => {}
            (ObservationAdmission::Refused(actual), Some(expected)) => {
                assert_eq!(actual, expected, "typed Bare refusal")
            }
            _ => panic!("Bare outcome matches declared/invalid target: {admission:?}"),
        }
    }
}

/// An ordinary snapshot supplies real owner population authority; generated
/// Clock references do not require accepting transported Clock DATA.
#[trace(
    "FR-230-AC-71",
    "TC-3084",
    "FSpec-FR-829-AC-8",
    "FSpec-FR-829-AC-9",
    "FR-1040-AC-10",
    "FR-1040-AC-11"
)]
#[test]
fn source_uses_place_text_clock_reference_equality() {
    let body = format!("{}
        protocol Places using p over (call: C::Call) on each (opened: Boolean) when (opened) {{
            capture chosen: Reference<Clock> = ref(call.x);
            role Observer on C::Call;
            run sequence Main {{ check Ready using v {{ true }}; }}
            finish End as (outcome: Boolean) {{ true }};
        }}
        invariant Stored using m on C::Call at current {{ ref(self.x) = ref(self.x) }}
        function same_clock(left: Reference<Clock>, right: Reference<Clock>): Boolean pure {{ left = right }}
        function differ(left: Reference<Clock>, right: Reference<Clock>): Boolean pure {{ left != right }}
        function same_option(left: Option<Reference<Clock>>, right: Option<Reference<Clock>>): Boolean pure {{ left = right }}
        function same_sequence(left: Sequence<Reference<Clock>>, right: Sequence<Reference<Clock>>): Boolean pure {{ left = right }}
        function same_set(left: Set<Reference<Clock>>, right: Set<Reference<Clock>>): Boolean pure {{ left = right }}
        ",
        clock_refinement("used = count(c in C::calls where true); busy = false;"));
    let checked = ring_queue::check_models_with_profiles(
        &ring_queue::queue_spec(),
        ("C", CLOCKS, &ring_queue::clock_calls()),
        true,
        "profile p = \"filament.protocol.finite-global/v1\";\n",
        &body,
    )
    .unwrap_or_else(|refusals| {
        panic!(
            "the ordinary-owner fixture checks: {:?}",
            refusals
                .iter()
                .map(|refusal| (&refusal.refusal, refusal.at.as_str()))
                .collect::<Vec<_>>()
        )
    });
    let package = CheckedPackage::link(checked.graph);
    let objects: Vec<_> = [("c1", "1"), ("c2", "2")].into_iter().map(|(key, n)| json!({
        "key":key, "type":node(CLOCKS,"Call"), "fields":{"n":{"integer":n},"d":{"integer":"0"}}
    })).collect();
    let document = json!({
        "format":"filament.state.snapshot/v1", "identity":{"authority":"test","identity":"clock-v2"},
        "observation":"current", "model":{"identity":CLOCKS}, "anchor":{"kind":"initialization","name":"start"},
        "populations":[{"population":node(CLOCKS,"calls"),"complete":true,"objects":objects}]
    });
    let snapshots =
        BTreeMap::from([(identity(), serde_json::to_vec(&document).expect("snapshot"))]);
    assert_producer_clause(
        &package,
        &package,
        package.checked().scope().types(),
        &checked.packages,
        &snapshots,
        true,
    );

    let model = source_model(&checked.packages, &package);
    let (state, _) = model
        .admit_initial(
            &snapshots,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the complete ordinary-owner population admits");
    let observation = model
        .observation(
            &state,
            identity(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the admitted state observes");
    let same_clock = QualifiedName::unqualified(
        "same_clock",
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("function name");
    let universe = crate::support::ids::universe_id(b"clock-reference-test");
    let clock = |owner: &str, field: &str| {
        Value::ClockReference(
            clock_input_reference(universe.clone(), &expected_place(owner, field))
                .expect("canonical place reference"),
        )
    };
    let compare = |left: Value, right: Value| {
        completed(
            package
                .call(
                    &same_clock,
                    vec![left, right],
                    &observation.environment,
                    &mut route::root(&route::bounds()),
                )
                .expect("typed ClockReference comparison completes"),
        )
    };
    assert!(matches!(
        compare(clock("c1", "x"), clock("c1", "x")),
        Value::Boolean(true)
    ));
    assert!(matches!(
        compare(clock("c1", "x"), clock("c1", "y")),
        Value::Boolean(false)
    ));
    assert!(matches!(
        compare(clock("c1", "x"), clock("c2", "x")),
        Value::Boolean(false)
    ));
    // FR-829-AC-8: across universes `=` and `!=` never refuse; references
    // are equal exactly when their place id texts are.
    let foreign_universe = crate::support::ids::universe_id(b"foreign-clock-reference-test");
    let foreign = |owner: &str, field: &str| {
        Value::ClockReference(
            clock_input_reference(foreign_universe.clone(), &expected_place(owner, field))
                .expect("place reference in another universe"),
        )
    };
    assert!(matches!(
        compare(clock("c1", "x"), foreign("c1", "x")),
        Value::Boolean(true)
    ));
    assert!(matches!(
        compare(clock("c1", "x"), foreign("c2", "x")),
        Value::Boolean(false)
    ));
    assert!(matches!(
        compare(clock("c1", "x"), foreign("c1", "y")),
        Value::Boolean(false)
    ));

    // FR-829-AC-8: equality remains text-only when clock references are
    // nested inside options, sequences, and set keys.
    let option = |value| crate::admitted_option(ValueType::ClockReference, Some(value));
    let sequence = |value| {
        crate::admitted(
            filament_exact::CollectionType::new(
                filament_exact::CollectionKind::Sequence,
                ValueType::ClockReference,
                None,
            ),
            vec![value],
        )
    };
    let set = |values| match filament_exact::form_collection(
        &filament_exact::CollectionType::new(
            filament_exact::CollectionKind::Set,
            ValueType::ClockReference,
            None,
        ),
        values,
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    ) {
        Outcome::Completed(value) => value,
        other => panic!("clock-reference set completes: {other:?}"),
    };
    let compare_named = |name: &str, left, right| {
        let function = QualifiedName::unqualified(
            name,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("function name");
        completed(
            package
                .call(
                    &function,
                    vec![left, right],
                    &observation.environment,
                    &mut route::root(&route::bounds()),
                )
                .expect("composite ClockReference comparison completes"),
        )
    };
    for (name, left, right, expected) in [
        (
            "same_option",
            option(clock("c1", "x")),
            option(foreign("c1", "x")),
            true,
        ),
        (
            "same_option",
            option(clock("c1", "x")),
            option(foreign("c2", "x")),
            false,
        ),
        (
            "same_sequence",
            sequence(clock("c1", "x")),
            sequence(foreign("c1", "x")),
            true,
        ),
        (
            "same_sequence",
            sequence(clock("c1", "x")),
            sequence(foreign("c1", "y")),
            false,
        ),
        (
            "same_set",
            set(vec![clock("c1", "x")]),
            set(vec![foreign("c1", "x")]),
            true,
        ),
        (
            "same_set",
            set(vec![clock("c1", "x")]),
            set(vec![foreign("c2", "x")]),
            false,
        ),
    ] {
        assert!(
            matches!(
                compare_named(name, left, right),
                Value::Boolean(result) if result == expected
            ),
            "{name} expected {expected}"
        );
    }
    let Value::Collection(coalesced) = set(vec![clock("c1", "x"), foreign("c1", "x")]) else {
        panic!("the set constructor returns a collection");
    };
    assert_eq!(
        coalesced.elements().len(),
        1,
        "same-text foreign keys coalesce"
    );
    let differ = QualifiedName::unqualified(
        "differ",
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("function name");
    let compare_ne = |left: Value, right: Value| {
        completed(
            package
                .call(
                    &differ,
                    vec![left, right],
                    &observation.environment,
                    &mut route::root(&route::bounds()),
                )
                .expect("typed ClockReference inequality completes"),
        )
    };
    assert!(matches!(
        compare_ne(clock("c1", "x"), foreign("c1", "x")),
        Value::Boolean(false)
    ));
    assert!(matches!(
        compare_ne(clock("c1", "x"), foreign("c2", "x")),
        Value::Boolean(true)
    ));

    let mut generated = Vec::new();
    for owner in ["c1", "c2"] {
        let Value::ClockReference(reference) =
            capture(&package, &checked.packages, &snapshots, 0, owner)
        else {
            panic!("the actual producer returns a clock-place reference")
        };
        assert_eq!(reference.text(), expected_place(owner, "x"));
        generated.push(reference);
    }
    assert_eq!(generated[0].universe(), generated[1].universe());
    assert_ne!(generated[0].text(), generated[1].text());
}

/// Native clock references are eligible map keys and use place-text identity
/// on the in-process Source route (FR-829-AC-9, FR-1040-AC-11).
#[trace("FSpec-FR-829-AC-9", "FR-1040-AC-11")]
#[test]
fn source_compares_clock_reference_map_keys_by_place_text() {
    let body = format!(
        "{}
        protocol Places using p over (call: C::Call) on each (opened: Boolean) when (opened) {{
            capture chosen: Reference<Clock> = ref(call.x);
            role Observer on C::Call;
            run sequence Main {{ check Ready using v {{ true }}; }}
            finish End as (outcome: Boolean) {{ true }};
        }}
        invariant Stored using m on C::Call at current {{ ref(self.x) = ref(self.x) }}
        function same_map(left: Map<Reference<Clock>, Boolean>, right: Map<Reference<Clock>, Boolean>): Boolean pure {{ left = right }}
        ",
        clock_refinement("used = count(c in C::calls where true); busy = false;")
    );
    let checked = ring_queue::check_models_with_profiles(
        &ring_queue::queue_spec(),
        ("C", CLOCKS, &ring_queue::clock_calls()),
        true,
        "profile p = \"filament.protocol.finite-global/v1\";\n",
        &body,
    )
    .unwrap_or_else(|refusals| {
        panic!(
            "the map-key Source fixture checks: {:?}",
            refusals
                .iter()
                .map(|refusal| (&refusal.refusal, refusal.at.as_str()))
                .collect::<Vec<_>>()
        )
    });
    let package = CheckedPackage::link(checked.graph);
    let objects: Vec<_> = [("c1", "1"), ("c2", "2")]
        .into_iter()
        .map(|(key, n)| {
            json!({
                "key":key,
                "type":node(CLOCKS,"Call"),
                "fields":{"n":{"integer":n},"d":{"integer":"0"}}
            })
        })
        .collect();
    let document = json!({
        "format":"filament.state.snapshot/v1",
        "identity":{"authority":"test","identity":"clock-map-key-v1"},
        "observation":"current",
        "model":{"identity":CLOCKS},
        "anchor":{"kind":"initialization","name":"start"},
        "populations":[{"population":node(CLOCKS,"calls"),"complete":true,"objects":objects}]
    });
    let snapshots =
        BTreeMap::from([(identity(), serde_json::to_vec(&document).expect("snapshot"))]);
    let model = source_model(&checked.packages, &package);
    let (state, _) = model
        .admit_initial(
            &snapshots,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the ordinary-owner population admits");
    let observation = model
        .observation(
            &state,
            identity(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the admitted state observes");

    let universe = crate::support::ids::universe_id(b"clock-map-key-source");
    let foreign_universe = crate::support::ids::universe_id(b"clock-map-key-foreign");
    let clock = |owner: &str, field: &str| {
        Value::ClockReference(
            clock_input_reference(universe.clone(), &expected_place(owner, field))
                .expect("canonical place reference"),
        )
    };
    let foreign = |owner: &str, field: &str| {
        Value::ClockReference(
            clock_input_reference(foreign_universe.clone(), &expected_place(owner, field))
                .expect("place reference in another universe"),
        )
    };
    let map_type =
        filament_exact::MapType::new(ValueType::ClockReference, ValueType::Boolean, None)
            .expect("Reference<Clock> is an admitted map key");
    let map = |key| {
        filament_exact::from_admitted_map(
            map_type_copy(&map_type),
            vec![(key, Value::Boolean(true))],
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("one admitted clock key")
    };
    let function = QualifiedName::unqualified(
        "same_map",
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("function name");
    let compare = |left, right| {
        completed(
            package
                .call(
                    &function,
                    vec![left, right],
                    &observation.environment,
                    &mut route::root(&route::bounds()),
                )
                .expect("Source Map<Reference<Clock>> comparison completes"),
        )
    };
    assert!(matches!(
        compare(map(clock("c1", "x")), map(foreign("c1", "x"))),
        Value::Boolean(true)
    ));
    assert!(matches!(
        compare(map(clock("c1", "x")), map(foreign("c1", "y"))),
        Value::Boolean(false)
    ));
}

/// FR-1040-AC-11: all four set aggregators consume ClockReference elements in
/// the same canonical place-id order, regardless of the constructor order.
#[trace("TC-3084", "FR-1040-AC-11")]
#[test]
fn clock_reference_set_aggregators_use_the_canonical_member_order() {
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
    };
    use fsl_eval::value::evaluate_refinement_row;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::observation::declared_type_universe_for;

    let checked = clock_set_fixture();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = clock_set_snapshot();
    let initial = identity();
    let population = key(CLOCKS, "calls");
    let system = ModelSystem::new(
        ModelSimulationRequest {
            input: ModelCheckInput::source(&package),
            packages: &checked.packages,
            snapshots: &snapshots,
            initial: vec![initial.clone()],
            universes: vec![PopulationUniverse {
                population: population.clone(),
                keys: vec!["c1".to_owned(), "c2".to_owned()],
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000,
                },
                emit: EmitLimits::fixture(),
            },
        },
        &mut route::root(&route::bounds()),
    )
    .expect("the Source ModelSystem admits ordinary owners");
    let initial_state = &system
        .initial_states(&route::root(&route::bounds()))
        .expect("the fixture native initial domain constructs")[0];
    let visible = initial_state.state();
    let call = &visible.populations[&population]["c1"];
    let field = system
        .fields_of(&call.type_identity)
        .expect("Call fields")
        .iter()
        .find(|field| field.name == "clock_set")
        .expect("the unordered ClockReference Set field")
        .key
        .clone();
    let anchor = initial_state.anchor().expect("anchored state").clone();
    let mut budget = 1_000_000;
    let completed = system
        .complete_open_fields(
            visible,
            &anchor,
            &[(population.clone(), "c1".to_owned(), field.clone())],
            &mut budget,
            &mut route::root(&route::bounds()),
        )
        .expect("the typed model domain supplies ClockReference Sets");
    let (call_type, call_universe) = declared_type_universe_for(
        package.checked().model_selections(),
        &checked.packages,
        ModelNormalizationLimits::default(),
        &key(CLOCKS, "Call"),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("Call universe resolves")
    .expect("Call is selected");
    let receiver = crate::object_reference(call_universe, call_type, crate::object_id("c1"));
    let [refinement] = package.checked().refinements() else {
        panic!("one refinement");
    };
    let [queue, _cell] = refinement.objects() else {
        panic!("Queue and Cell rows");
    };
    let model = source_model(&checked.packages, &package);
    let row_value = |state: &_, name: &str| {
        let field = key(QUEUE, &format!("Queue/{name}"));
        let expression = &queue
            .fields()
            .iter()
            .find(|row| *row.field() == field)
            .unwrap_or_else(|| {
                panic!(
                    "aggregate row {name} not found among {:?}",
                    queue
                        .fields()
                        .iter()
                        .map(|row| row.field())
                        .collect::<Vec<_>>()
                )
            })
            .expression();
        let environment = model
            .observation(
                state,
                DocumentRef {
                    authority: "test".to_owned(),
                    identity: "clock-v2".to_owned(),
                },
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("generated typed Set state observes")
            .environment;
        evaluate_refinement_row(
            &package,
            expression,
            &environment,
            vec![Value::Reference(receiver.clone())],
            &mut route::root(&route::bounds()),
        )
        .expect("Set aggregate row evaluates")
        .outcome
    };
    assert!(!completed.is_empty(), "the Set domain has values");
    for state in &completed {
        let Some(Value::Collection(set)) = state.populations[&population]["c1"]
            .fields
            .get(&field)
            .map(|value| &**value)
        else {
            panic!("the generated field is a typed Set");
        };
        let refs = set.elements();
        let place_ids = refs.iter().map(|value| {
            let Value::ClockReference(reference) = value else {
                panic!("a Set member is a clock reference");
            };
            reference.text().as_bytes()
        });
        assert!(place_ids.is_sorted());
        let count = row_value(state, "set_count");
        assert!(
            matches!(
                count,
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(ref value)))
                    if value == &Integer::from(refs.len() as i64)
            ),
            "count over {} Set members: {count:?}",
            refs.len()
        );
        assert!(matches!(
            row_value(state, "set_exists"),
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value)))
                if value == !refs.is_empty()
        ));
        assert!(matches!(
            row_value(state, "set_all"),
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value)))
                if value
        ));
        let only = row_value(state, "set_only");
        if refs.len() == 1 {
            let FamilyOutcome::Evaluated(Outcome::Completed(value)) = only else {
                panic!("only over one Set member completes: {only:?}");
            };
            assert_value(&value, refs.first().expect("one Set member"));
        } else {
            let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) = only else {
                panic!("only over {} Set members: {only:?}", refs.len());
            };
            let record = cause.undefined_record();
            assert_eq!(record.reason.as_str(), "only-not-one");
            assert_eq!(record.fields["population"], "collection");
        }
    }
}

/// FR-106-AC-81: a valid `Reference<Clock>` identity whose selector lies
/// beyond the exploration-derived range is admitted as data. `q` declares no
/// maximum, so slot 7 is valid for its template although `max_clocks` 4 with
/// four live scalar places derives a smaller range; the seed is never refused
/// or truncated, and reading it back preserves the exact identity.
#[trace("TC-464", "TC-3084", "FR-106-AC-80", "FR-106-AC-81")]
#[test]
fn clock_reference_seed_ref_outside_timed_selector_range_remains_admitted() {
    use fsl_semantics::model::clock_reference::identity::{
        Decimal, PathEntry, PlaceIdentity, SlotIndex,
    };
    let checked = clock_reference_admission_fixture(false, QSlots::Unbounded);
    let package = CheckedPackage::link(checked.graph);
    let table = package.clock_declaration_table();
    let template = table
        .entries()
        .map(|(template, _)| template)
        .find(|template| matches!(template.path.last(), Some(PathEntry::Collection { .. })))
        .expect("the declared Call.q collection-of-Clock place");
    let population = PlaceIdentity::decode(
        &expected_place("c1", "x"),
        filament_canonical::Limits::new(1 << 16),
    )
    .expect("canonical producer identity")
    .population;
    let seed = PlaceIdentity {
        population,
        owner: "c1".to_owned(),
        template: template.clone(),
        indices: vec![SlotIndex {
            path_position: Decimal::new("1").expect("decimal"),
            index: Decimal::new("7").expect("decimal"),
        }],
    }
    .encode(filament_canonical::Limits::new(1 << 16))
    .expect("canonical seed identity");
    assert!(seed.starts_with("place/v2/"));
    let snapshots = snapshot(&seed, &expected_place("c2", "x"), true);
    let model = StateModel::new(
        package.model_inputs(),
        crate::kernel::built(
            package
                .checked()
                .scope()
                .types()
                .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
        ),
        &checked.packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("model");
    let (state, _) = model
        .admit_initial(
            &snapshots,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("Source retains the out-of-range reference as data");
    let stored = &state.populations[&key(CLOCKS, "calls")]["c1"].fields[&key(CLOCKS, "Call/r")];
    let Value::ClockReference(stored) = &**stored else {
        panic!("a stored Clock reference");
    };
    assert_eq!(stored.text(), seed);
    let observation = model
        .observation(
            &state,
            identity(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the admitted state observes");
    let function = QualifiedName::unqualified(
        "stored",
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("function");
    let read = completed(
        package
            .call(
                &function,
                vec![Value::Reference(owner(&observation.environment, "c1"))],
                &observation.environment,
                &mut route::root(&route::bounds()),
            )
            .expect("stored-data call"),
    );
    assert_value(&read, &Value::ClockReference(place_copy(stored)));
    // The Bare route admits the same snapshot and reads the same identity.
    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).expect("name"),
        &checked.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("package read");
    let rows = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("equality");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("Bare supply")
        .with_call_model(
            &checked.packages,
            ModelNormalizationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the call model");
    let (bytes, _) = bare
        .admit_call_snapshot(
            fsl_package_read::ModelDocuments {
                packages: &checked.packages,
                limits: ModelNormalizationLimits::default(),
            },
            fsl_package_read::SnapshotProvision {
                snapshots: &snapshots,
                selected: &identity(),
                limits: ObservationLimits::default(),
            },
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("Bare retains the out-of-range reference as data");
    let bare_value = completed(
        bare.call(
            &function,
            vec![Value::Reference(owner(&bytes, "c1"))],
            &bytes,
            &mut route::root(&route::bounds()),
        )
        .expect("Bare stored-data call"),
    );
    assert_value(&bare_value, &Value::ClockReference(place_copy(stored)));
}

/// The canonical identity of the declared `Call.q` place of `owner` with the
/// given `(path position, index)` selectors.
fn q_identity(package: &CheckedPackage, owner: &str, selectors: &[(&str, &str)]) -> String {
    use fsl_semantics::model::clock_reference::identity::{
        Decimal, PathEntry, PlaceIdentity, SlotIndex,
    };
    let template = package
        .clock_declaration_table()
        .entries()
        .map(|(template, _)| template)
        .find(|template| matches!(template.path.last(), Some(PathEntry::Collection { .. })))
        .expect("the declared Call.q place");
    let population = PlaceIdentity::decode(
        &expected_place("c1", "x"),
        filament_canonical::Limits::new(1 << 16),
    )
    .expect("canonical producer identity")
    .population;
    PlaceIdentity {
        population,
        owner: owner.to_owned(),
        template: template.clone(),
        indices: selectors
            .iter()
            .map(|(position, index)| SlotIndex {
                path_position: Decimal::new(position).expect("decimal"),
                index: Decimal::new(index).expect("decimal"),
            })
            .collect(),
    }
    .encode(filament_canonical::Limits::new(1 << 16))
    .expect("canonical identity")
}

/// The `Call.q` identity of `owner` whose selector component is the raw JSON
/// `indices`, bypassing the codec's own validation (a hostile payload).
fn q_identity_raw(package: &CheckedPackage, owner: &str, indices: &str) -> String {
    let valid = q_identity(package, owner, &[("1", "0")]);
    let (head, _) = valid.rsplit_once('/').expect("five components");
    let mut text = format!("{head}/");
    for byte in indices.bytes() {
        text.push_str(&format!("{byte:02x}"));
    }
    text
}

/// `identity` retargeted to another owner key.
fn retargeted(identity: &str, owner: &str) -> String {
    let mut decoded = fsl_semantics::model::clock_reference::identity::PlaceIdentity::decode(
        identity,
        filament_canonical::Limits::new(1 << 16),
    )
    .expect("canonical identity");
    decoded.owner = owner.to_owned();
    decoded
        .encode(filament_canonical::Limits::new(1 << 16))
        .expect("canonical identity")
}

/// The snapshot with `field` of `c1` holding `reference` (nested as the field
/// needs), and the population's `complete` flag.
fn snapshot_with(
    base: &BTreeMap<DocumentRef, Vec<u8>>,
    field: &str,
    reference: &str,
    complete: bool,
) -> BTreeMap<DocumentRef, Vec<u8>> {
    let mut document: Json = serde_json::from_slice(&base[&identity()]).expect("snapshot");
    let hostile = raw_reference(reference);
    document["populations"][0]["objects"][0]["fields"][field] = match field {
        "r" => hostile,
        "maybe" => json!({"present": hostile}),
        "refs" => json!({"sequence": [hostile, raw_reference(&expected_place("c2", "x"))]}),
        _ => unreachable!("three transport fields"),
    };
    document["populations"][0]["complete"] = json!(complete);
    BTreeMap::from([(identity(), serde_json::to_vec(&document).expect("snapshot"))])
}

/// The exact Source refusal record of `field` of `c1` naming `target`.
fn source_record(catalog: CatalogCode, field: &str, target: &str) -> AdmissionRecord {
    let mut path = vec![
        PathStep::Field("populations".to_owned()),
        PathStep::Index(0),
        PathStep::Field("objects".to_owned()),
        PathStep::Index(0),
        PathStep::Field("fields".to_owned()),
        PathStep::Field(field.to_owned()),
    ];
    let suffix = match field {
        "maybe" => {
            path.push(PathStep::OptionValue);
            "/present"
        }
        "refs" => {
            path.push(PathStep::Index(0));
            "/sequence/0"
        }
        _ => "",
    };
    AdmissionRecord {
        catalog,
        fields: BTreeMap::from([
            ("document", identity().identity),
            ("target", target.to_owned()),
            ("population", node(CLOCKS, "calls")),
            ("object", "c1".to_owned()),
            ("field", field.to_owned()),
            (
                "path",
                format!("/populations/0/objects/0/fields/{field}{suffix}"),
            ),
        ])
        .into(),
        path,
        kernel: None,
    }
}

fn source_model(
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    package: &CheckedPackage,
) -> StateModel {
    StateModel::new(
        package.model_inputs(),
        crate::kernel::built(
            package
                .checked()
                .scope()
                .types()
                .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
        ),
        packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("model")
}

/// The Source protocol observation of `snapshots`, which admits an incomplete
/// population that an initial state refuses.
fn observe<'p>(
    package: &'p CheckedPackage,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    snapshots: &BTreeMap<DocumentRef, Vec<u8>>,
) -> ObservationAdmission<fsl_package::AdmittedProtocolObservation<'p>> {
    fsl_package::evaluation_view::evaluation_view(package)
        .admit_protocol_observation(
            &filament_checked::model::domain_package::DomainPackageRef {
                identity: CLOCKS.to_owned(),
            },
            packages,
            ModelNormalizationLimits::default(),
            snapshots,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the route bounds admit the observation")
}

fn refused_with(
    model: &StateModel,
    snapshots: &BTreeMap<DocumentRef, Vec<u8>>,
    what: &str,
) -> AdmissionRecord {
    let failure = model
        .admit_initial(
            snapshots,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect_err(what);
    let AdmissionFailure::Refused(record) = failure else {
        panic!("{what}: a typed refusal")
    };
    *record
}

/// FR-106-AC-80: a selector the declared template does not admit refuses
/// `invalid_runtime_input`/`invalid-value` on Source, whatever the shape of
/// the fault; a valid selector, and any selector of an unbounded slot, admits.
#[trace("TC-464", "FR-106-AC-80")]
#[test]
fn invalid_clock_selectors_refuse_invalid_value_on_source() {
    let invalid = CatalogCode::new("invalid_runtime_input", "invalid-value");
    let checked = fixture_with(false, QSlots::Max(2));
    let package = CheckedPackage::link(checked.graph);
    let model = source_model(&checked.packages, &package);
    let base = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    for (what, indices) in [
        ("a missing selector", r#"[]"#),
        (
            "an extra selector",
            r#"[["slot","1","0"],["slot","1","0"]]"#,
        ),
        ("a wrong path position", r#"[["slot","0","0"]]"#),
        ("an index at the declared maximum", r#"[["slot","1","2"]]"#),
        (
            "an index above the declared maximum",
            r#"[["slot","1","7"]]"#,
        ),
    ] {
        let target = q_identity_raw(&package, "c1", indices);
        for field in ["r", "maybe", "refs"] {
            let snapshots = snapshot_with(&base, field, &target, true);
            assert_eq!(
                refused_with(&model, &snapshots, what),
                source_record(invalid, field, &target),
                "{what} in {field}"
            );
        }
    }
    for index in ["0", "1"] {
        let target = q_identity(&package, "c1", &[("1", index)]);
        let snapshots = snapshot_with(&base, "r", &target, true);
        let (state, _) = model
            .admit_initial(
                &snapshots,
                &identity(),
                ObservationLimits::default(),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("a valid selector admits");
        let stored = &state.populations[&key(CLOCKS, "calls")]["c1"].fields[&key(CLOCKS, "Call/r")];
        let Value::ClockReference(stored) = &**stored else {
            panic!("a stored Clock reference");
        };
        assert_eq!(stored.text(), target);
    }
}

/// FR-106-AC-80 and AC-81, Source half: an unbounded slot admits any index.
#[trace("TC-464", "FR-106-AC-81")]
#[test]
fn any_selector_of_an_unbounded_clock_slot_admits_on_source() {
    let checked = fixture_with(false, QSlots::Unbounded);
    let package = CheckedPackage::link(checked.graph);
    let model = source_model(&checked.packages, &package);
    let base = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    let target = q_identity(&package, "c1", &[("1", "7")]);
    let (state, _) = model
        .admit_initial(
            &snapshot_with(&base, "r", &target, true),
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("slot 7 of an unbounded slot admits");
    let stored = &state.populations[&key(CLOCKS, "calls")]["c1"].fields[&key(CLOCKS, "Call/r")];
    let Value::ClockReference(stored) = &**stored else {
        panic!("a stored Clock reference");
    };
    assert_eq!(stored.text(), target);
}

/// FR-230-AC-45, Source half: a population or scope that disagrees with the
/// authenticated declaration is invalid input at the field's nested locus.
#[trace("TC-464", "FR-230-AC-45")]
#[test]
fn clock_scope_disagreement_is_invalid_input_at_the_nested_locus_on_source() {
    use fsl_semantics::model::clock_reference::identity::{DeclarationScope, PlaceIdentity};
    let checked = fixture(false);
    let package = CheckedPackage::link(checked.graph);
    let model = source_model(&checked.packages, &package);
    let base = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    for component in ["population", "scope"] {
        let mut changed = PlaceIdentity::decode(
            &expected_place("c1", "x"),
            filament_canonical::Limits::new(4096),
        )
        .expect("canonical identity");
        if component == "population" {
            changed.population = DeclarationScope::Model {
                identity: QUEUE.to_owned(),
                declaration: node(QUEUE, "queues"),
            };
        } else {
            changed.template.scope = DeclarationScope::Model {
                identity: QUEUE.to_owned(),
                declaration: node(QUEUE, "Queue"),
            };
        }
        let target = changed
            .encode(filament_canonical::Limits::new(4096))
            .expect("canonical identity");
        for field in ["r", "maybe", "refs"] {
            assert_eq!(
                refused_with(
                    &model,
                    &snapshot_with(&base, field, &target, true),
                    "scope disagreement",
                ),
                source_record(
                    CatalogCode::new("invalid_runtime_input", "invalid-value"),
                    field,
                    &target,
                ),
                "{component} disagreement in {field}"
            );
        }
    }
}

/// An owner the population does not list: dangling in a complete population,
/// tolerated in an incomplete one with the scope and template checks still
/// applied (FR-106 check 7).
#[trace("TC-464", "FR-106-AC-72", "FR-106-AC-73")]
#[test]
fn an_unlisted_clock_owner_is_dangling_when_complete_and_tolerated_when_incomplete() {
    let dangling = CatalogCode::new("dangling_reference", "absent-target-in-complete-population");
    let invalid = CatalogCode::new("invalid_runtime_input", "invalid-value");
    let checked = fixture(false);
    let package = CheckedPackage::link(checked.graph);
    let model = source_model(&checked.packages, &package);
    let base = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    let unlisted = retargeted(&expected_place("c1", "x"), "c9");
    for field in ["r", "maybe", "refs"] {
        assert_eq!(
            refused_with(
                &model,
                &snapshot_with(&base, field, &unlisted, true),
                "complete",
            ),
            source_record(dangling, field, &unlisted),
            "an unlisted owner is dangling in a complete population ({field})"
        );
        let admitted = observe(
            &package,
            &checked.packages,
            &snapshot_with(&base, field, &unlisted, false),
        );
        let ObservationAdmission::Admitted(admitted) = admitted else {
            panic!("an unlisted owner is tolerated in an incomplete population: {admitted:?}");
        };
        // `Debug` of a kernel value names only its kind, so the retained
        // identity is read from the admitted slots' content.
        let rendered: String = admitted
            .environment()
            .objects()
            .iter()
            .filter_map(|(_, attributes)| match attributes.get(field) {
                Some(FieldValue::Present(value)) => Some(clock_texts(value)),
                _ => None,
            })
            .collect();
        assert!(
            rendered.contains(&unlisted),
            "the tolerated identity is retained in {field}"
        );
    }
    let undeclared = retargeted(&expected_place("c1", "removed"), "c9");
    let ObservationAdmission::Refused(record) = observe(
        &package,
        &checked.packages,
        &snapshot_with(&base, "r", &undeclared, false),
    ) else {
        panic!("an undeclared place is refused");
    };
    assert_eq!(
        record,
        source_record(dangling, "r", &undeclared),
        "an unlisted owner does not excuse an undeclared place"
    );
    let mut changed = fsl_semantics::model::clock_reference::identity::PlaceIdentity::decode(
        &unlisted,
        filament_canonical::Limits::new(4096),
    )
    .expect("canonical identity");
    changed.template.scope =
        fsl_semantics::model::clock_reference::identity::DeclarationScope::Model {
            identity: QUEUE.to_owned(),
            declaration: node(QUEUE, "Queue"),
        };
    let mismatched = changed
        .encode(filament_canonical::Limits::new(4096))
        .expect("canonical identity");
    let ObservationAdmission::Refused(record) = observe(
        &package,
        &checked.packages,
        &snapshot_with(&base, "r", &mismatched, false),
    ) else {
        panic!("a scope disagreement is refused");
    };
    assert_eq!(
        record,
        source_record(invalid, "r", &mismatched),
        "an unlisted owner does not excuse a scope disagreement"
    );
}

/// FR-106-AC-73, Source half: after `x` is removed, every stored old `x`
/// identity refuses dangling at its nested locus, never resolving to `y`.
#[trace("TC-464", "FR-106-AC-73")]
#[test]
fn a_removed_clock_place_is_dangling_at_the_nested_locus_on_source() {
    let dangling = CatalogCode::new("dangling_reference", "absent-target-in-complete-population");
    let changed = fixture(true);
    let next = CheckedPackage::link(changed.graph);
    let model = source_model(&changed.packages, &next);
    let valid = snapshot(&expected_place("c1", "y"), &expected_place("c2", "y"), true);
    model
        .admit_initial(
            &valid,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the retained y admits");
    let old_x = expected_place("c1", "x");
    for field in ["r", "maybe", "refs"] {
        assert_eq!(
            refused_with(&model, &snapshot_with(&valid, field, &old_x, true), "old x"),
            source_record(dangling, field, &old_x),
            "old x in {field}"
        );
    }
}

mod funded_producer;

fn place_copy(place: &ClockPlaceReference) -> ClockPlaceReference {
    place
        .checked_copy(&route::bounds(), &route::builder(route::STORAGE_BYTES))
        .expect("the route bounds admit the copy")
}

fn map_type_copy(map_type: &filament_exact::MapType) -> filament_exact::MapType {
    map_type
        .checked_copy(&route::bounds(), &route::builder(route::STORAGE_BYTES))
        .expect("the route bounds admit the copy")
}
