// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-990 (TC-2955): a recording-mode `global-conformance` item enumerates
//! each fan-out member from its `population` member, the activated role
//! instances the request supplies, never from the members the observations
//! name.

use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{
    ProtocolState, ProtocolSystem, ProtocolTransition, Sc, StepKind,
};
use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::analyze_cli_support::{
    analyze, analyze_under, litmus_request, package_selection, Run, Workspace, HANDOFF,
};

/// FR-990-AC-7's fan-out fixture: replicated role `r` over `cells`, with a
/// `parallel` of `left` and `right` joined `all`.
const FANOUT: &str = "protocol R using pp over (k: M::Core) on origin {\n\
     role w on M::Cell;\n\
     role r each M::Cell from cells max 2 lifetime workflow;\n\
     run sequence Main { parallel Both {\n\
       branch left sequence Left { event LeftWork by r as (left_worked: Boolean) { true }; }\n\
       branch right sequence Right { event RightWork by r as (right_worked: Boolean) { true }; }\n\
     } join all [left, right]; }\n\
     finish Done as (d: Boolean) { true };\n}\n";

const LEFT: &str = "R::Main::Both::left";
const RIGHT: &str = "R::Main::Both::right";

fn member(identity: &str) -> Value {
    json!({"authority": "test", "identity": identity})
}

fn work(node: &str, identity: &str) -> Value {
    let event = if node == LEFT {
        "Left::LeftWork"
    } else {
        "Right::RightWork"
    };
    json!({"kind": "event", "node": format!("{node}::{event}"), "role": "r",
           "role_instance": member(identity), "keys": {}, "record": true})
}

fn premise(node: &str, identity: &str) -> Value {
    json!({"kind": "branch", "node": node, "role_instance": member(identity)})
}

/// A recording of the members `observed`, with closure `state` stating the
/// branch premises of `premised`.
fn recording(observed: &[&str], premised: &[&str], state: &str) -> Value {
    let mut observations: Vec<Value> = observed
        .iter()
        .flat_map(|identity| [work(LEFT, identity), work(RIGHT, identity)])
        .collect();
    let finish_position = observations.len();
    observations.push(json!({"kind": "finish", "node": "R::Done", "role": "w",
                             "keys": {}, "record": true}));
    for observation in &mut observations {
        observation["instance"] = workflow_instance();
    }
    let order: Vec<usize> = (0..finish_position).collect();
    let mut premises = vec![json!({"kind": "execution", "node": "R::Done"})];
    for node in [LEFT, RIGHT] {
        premises.extend(premised.iter().map(|identity| premise(node, identity)));
    }
    json!({
        "format": "filament.protocol-recording/1", "protocol": "R",
        "identity": {"authority": "test", "identity": "recording"},
        "execution_instance": workflow_instance(),
        "observations": observations, "local_order": {"r": order, "w": [finish_position]}, "correlations": [],
        "closure": {"state": state, "premises": premises}
    })
}

fn workflow_instance() -> Value {
    workflow_instance_for(&[0, 255, 128])
}

fn workflow_instance_for(identity: &[u8]) -> Value {
    serde_json::to_value(
        fsl_foundation::WorkflowInstanceKey::try_new("test-runtime".to_owned(), identity.to_vec())
            .expect("the original selected workflow identity"),
    )
    .expect("the original workflow identity has a wire representation")
}

fn workflow_bindings(recording: &Value, activations: &Value) -> Value {
    let entries = recording["observations"]
        .as_array()
        .expect("recording observations")
        .iter()
        .enumerate()
        .map(|(observation, entry)| {
            let key = entry["instance"].to_string();
            let activation = activations
                .get(&key)
                .expect("each recorded workflow has its native activation")
                .as_u64()
                .expect("the native activation index is numeric");
            json!({"observation": observation, "instance": entry["instance"], "activation": activation})
        })
        .collect::<Vec<_>>();
    json!({"authority": "test-runtime", "entries": entries})
}

fn label(item: &Value) -> &str {
    item["record"]["result"]
        .as_str()
        .unwrap_or_else(|| panic!("an item with a result label: {item}"))
}

fn protocol_subject() -> Value {
    let model = json!({"type": "model-binding", "selection": "test/litmus"});
    json!({
        "protocol": {"protocol": "R",
        "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
        "roles": {"w": model, "r": model}}
    })
}

fn assessed_root(name: &str, protocol: &str) -> Value {
    let ws = Workspace::new(name);
    let request_path = litmus_request(&ws, protocol, json!({"items": []}));
    let request: Value =
        serde_json::from_slice(&std::fs::read(request_path).expect("the original analyze request"))
            .expect("the analyze request is JSON");
    let _ = package_selection(&ws, &request["request"]);
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF))
        .expect("the original public compiler handoff");
    let documents = crate::litmus::Documents::new();
    let subject = documents.subject(compiled.checked(), "R", &[]);
    let system = fsl_eval::simulation::model::ModelSystem::new(
        subject.model.simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the original selected model owner");
    let declared = system
        .reference_model()
        .type_identity(&crate::litmus::key("Core"))
        .expect("the original checked model declares Core");
    let object = system
        .written_reference(declared, &crate::litmus::core())
        .expect("the original model admits core");
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 10_000_000,
            output_bytes: 16_777_216,
        },
    );
    let mut root = fsl_replay::runtime_value_path_json(
        &fsl_replay::RuntimeValuePath {
            observation: fsl_replay::ObservationIdentity {
                authority: "test".to_owned(),
                identity: "selected-origin-claim".to_owned(),
            },
            subject: fsl_replay::ValuePathSubject::Object(object),
            steps: Vec::new(),
        },
        Some(&mut output_owner),
    )
    .expect("the original admitted root has a wire representation");
    root.as_object_mut()
        .expect("the original runtime path writer emits an object")
        .remove("root")
        .expect("the original runtime path carries its root")
}

fn recording_for_instance(
    instance: &str,
    observed: &[&str],
    premised: &[&str],
    state: &str,
) -> Value {
    let mut recording = recording(observed, premised, state);
    for observation in recording["observations"]
        .as_array_mut()
        .expect("observations")
    {
        observation["instance"] = workflow_instance_for(instance.as_bytes());
    }
    for premise in recording["closure"]["premises"]
        .as_array_mut()
        .expect("closure premises")
    {
        premise["instance"] = workflow_instance_for(instance.as_bytes());
    }
    recording
}

fn recordings(mut recordings: Vec<Value>) -> Value {
    let mut combined = recordings.remove(0);
    let mut observations = combined["observations"]
        .as_array()
        .expect("observations")
        .clone();
    let mut premises = combined["closure"]["premises"]
        .as_array()
        .expect("closure premises")
        .clone();
    for recording in recordings {
        observations.extend(
            recording["observations"]
                .as_array()
                .expect("observations")
                .iter()
                .cloned(),
        );
        premises.extend(
            recording["closure"]["premises"]
                .as_array()
                .expect("closure premises")
                .iter()
                .cloned(),
        );
    }
    let mut local_order = serde_json::Map::new();
    for (position, observation) in observations.iter().enumerate() {
        let role = observation["role"].as_str().expect("observation role");
        let order = local_order
            .entry(role.to_owned())
            .or_insert_with(|| Value::Array(Vec::new()));
        order
            .as_array_mut()
            .expect("role order")
            .push(json!(position));
    }
    combined["observations"] = Value::Array(observations);
    combined["local_order"] = Value::Object(local_order);
    combined["closure"]["premises"] = Value::Array(premises);
    combined
}

fn known() -> Value {
    json!([{"role": "r", "members": [member("x"), member("y")]}])
}

/// Analyze `recording` with the item's `population` member, when given.
fn run(name: &str, recording: &Value, population: Option<Value>) -> Run {
    run_protocol(name, FANOUT, recording, population)
}

fn raw_step(
    system: &ProtocolSystem<'_, Sc>,
    transition: &ProtocolTransition,
    next: &ProtocolState<Sc>,
) -> Value {
    let key = system
        .encoded_state_key(next, system.identity_limits())
        .expect("the original native post-state writer");
    let mut raw = json!({
        "transition": fsl_replay::shared_wire::protocol_transition_wire(transition)
            .expect("the original native transition writer"),
        "post_state": fsl_replay::shared_wire::StateLocus::from(&key),
    });
    if let Some(summary) = transition.finished_recovery_summary() {
        raw["recovery_summary"] = json!(summary);
    }
    if let Some(send) = transition.send_record() {
        raw["send_record"] = fsl_replay::shared_wire::protocol_send_record_wire(send)
            .expect("the original native send-record writer");
    }
    raw
}

fn advance_to(
    system: &ProtocolSystem<'_, Sc>,
    initial: ProtocolState<Sc>,
    mut prefix: Vec<Value>,
    target: &str,
    mut select: impl FnMut(&ProtocolTransition) -> bool,
) -> (ProtocolState<Sc>, Vec<Value>, usize) {
    let mut queue = VecDeque::from([(initial, Vec::<Value>::new())]);
    let mut visited = 0usize;
    let mut available = std::collections::BTreeSet::new();
    let mut findings = std::collections::BTreeSet::new();
    while let Some((state, segment)) = queue.pop_front() {
        visited += 1;
        assert!(visited <= 10_000, "the finite fixture route is reachable");
        let expansion = system
            .successors(&state)
            .expect("the original native fixture expands");
        for finding in &expansion.findings {
            findings.insert(format!("{finding:?}"));
        }
        for (transition, next) in expansion.successors {
            available.insert(format!("{:?} {:?}", transition.kind(), transition.node()));
            let mut path = segment.clone();
            path.push(raw_step(system, &transition, &next));
            if select(&transition) {
                let index = prefix.len() + path.len() - 1;
                prefix.extend(path);
                return (next, prefix, index);
            }
            queue.push_back((next, path));
        }
    }
    panic!("the authored observation {target} has an enabled native transition; available={available:?}; findings={findings:?}")
}

fn native_lifecycle(_name: &str, protocol: &str, recording: &Value) -> (Value, Value) {
    let package = crate::litmus::package_called("analyze-unit", protocol);
    let documents = crate::litmus::Documents::new();
    let mut subject = documents.subject(&package, "R", &[]);
    subject.roles = vec![fsl_eval::model_subject::RoleBinding {
        role: "w".to_owned(),
        model: crate::litmus::PACKAGE.to_owned(),
    }];
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the original model owner admits");
    let system =
        ProtocolSystem::new(model, &subject, Sc).expect("the original protocol owner admits");
    let mut state = system
        .try_initial()
        .expect("the original initial states settle")
        .into_iter()
        .next()
        .expect("the model has an initial state");
    let mut prefix = Vec::new();
    let mut bindings = Vec::new();
    let mut activations = serde_json::Map::new();
    let mut native_instances = serde_json::Map::new();
    let on_each = recording.get("execution_instance").is_none();
    let mut prepared_instances = BTreeSet::new();
    let observations = recording["observations"]
        .as_array()
        .expect("recording observations");
    let mut representative_members = BTreeMap::<(String, String), String>::new();
    for observation in observations {
        let Some(branch) = fanout_branch_for(observation["node"].as_str().unwrap_or_default())
        else {
            continue;
        };
        let Some(identity) = observation["role_instance"]["identity"].as_str() else {
            continue;
        };
        let key = (observation["instance"].to_string(), branch.to_owned());
        representative_members
            .entry(key)
            .and_modify(|representative| {
                if identity < representative.as_str() {
                    *representative = identity.to_owned();
                }
            })
            .or_insert_with(|| identity.to_owned());
    }
    for observation in observations {
        let instance_key = observation["instance"].to_string();
        if on_each && !activations.contains_key(&instance_key) {
            let mut activation_ordinal = None;
            let (next, next_prefix, activation_step) = advance_to(
                &system,
                state,
                prefix,
                "workflow activation",
                |transition| {
                    if transition.kind() != StepKind::Activate {
                        return false;
                    }
                    activation_ordinal = transition.started_instance();
                    true
                },
            );
            state = next;
            prefix = next_prefix;
            activations.insert(instance_key.clone(), json!(activation_step));
            native_instances.insert(
                instance_key.clone(),
                json!(activation_ordinal.expect("the selected activation has its native ordinal")),
            );
        }
        if !prepared_instances.insert(instance_key.clone()) {
            continue;
        }
        let role_instances = observations
            .iter()
            .filter(|entry| entry["instance"].to_string() == instance_key)
            .filter_map(|entry| entry["role_instance"]["identity"].as_str())
            .collect::<BTreeSet<_>>();
        let activation_ordinal = native_instances
            .get(&instance_key)
            .and_then(Value::as_u64)
            .unwrap_or(0);
        for identity in role_instances {
            let (next, next_prefix, _) = advance_to(
                &system,
                state,
                prefix,
                &format!("spawn of role r member {identity}"),
                |transition| {
                    if transition.kind() != StepKind::Spawn
                        || !transition
                            .role_instance()
                            .is_some_and(|(role, _, instance)| {
                                role == "r" && instance == activation_ordinal
                            })
                    {
                        return false;
                    }
                    let wire: Value = serde_json::from_slice(
                        &system
                            .transition_key(transition)
                            .expect("the original transition identity"),
                    )
                    .expect("the original transition identity is JSON");
                    wire["object"]["identity"] == identity
                },
            );
            state = next;
            prefix = next_prefix;
        }
    }
    for (observation_index, observation) in recording["observations"]
        .as_array()
        .expect("recording observations")
        .iter()
        .enumerate()
    {
        if let (Some(branch), Some(identity)) = (
            fanout_branch_for(observation["node"].as_str().unwrap_or_default()),
            observation["role_instance"]["identity"].as_str(),
        ) {
            let representative = representative_members
                .get(&(observation["instance"].to_string(), branch.to_owned()));
            if representative.is_some_and(|representative| *representative != identity) {
                continue;
            }
        }
        let kind = match observation["kind"].as_str().expect("observation kind") {
            "finish" => StepKind::Finish,
            "event" => StepKind::Event,
            other => panic!("the fixture observation kind {other} has a native route"),
        };
        let node = observation["node"].as_str().expect("observation node");
        let suffix = node.split_once("::").map_or(node, |(_, suffix)| suffix);
        let suffix = suffix.replace("::", "/");
        let role_instance = observation["role_instance"]["identity"].as_str();
        let instance_key = observation["instance"].to_string();
        let activation_ordinal = native_instances
            .get(&instance_key)
            .and_then(Value::as_u64)
            .unwrap_or(0);
        let (next, next_prefix, transition) = advance_to(
            &system,
            state,
            prefix,
            &format!("observation {observation_index} {node}"),
            |candidate| {
                if candidate
                    .thread()
                    .is_none_or(|thread| thread.instance != activation_ordinal)
                {
                    return false;
                }
                if candidate.kind() != kind
                    || !candidate
                        .node()
                        .is_some_and(|candidate_node| candidate_node.ends_with(&suffix))
                {
                    return false;
                }
                if let Some(record) = observation.get("record") {
                    let wire = fsl_replay::shared_wire::protocol_transition_wire(candidate)
                        .expect("the original recorded event writer");
                    if wire["record"]["value"] != *record {
                        return false;
                    }
                }
                let Some(expected) = role_instance else {
                    return true;
                };
                let Some(actor) = candidate.actor() else {
                    return false;
                };
                if actor.role != "r" {
                    return false;
                }
                let wire: Value = serde_json::from_slice(
                    &system
                        .transition_key(candidate)
                        .expect("the original transition identity"),
                )
                .expect("the original transition identity is JSON");
                wire["actor"]["identity"] == expected
            },
        );
        state = next;
        prefix = next_prefix;
        bindings.push(json!({"observation": observation_index, "transition": transition}));
    }
    let checkpoint = prefix.len();
    (
        json!({
            "initial_state": 0,
            "prefix": prefix,
            "bindings": bindings,
            "horizon": {"observations": recording["observations"].as_array().unwrap().len(),
                "checkpoint": checkpoint},
        }),
        Value::Object(activations),
    )
}

fn fanout_branch_for(node: &str) -> Option<&'static str> {
    [LEFT, RIGHT]
        .into_iter()
        .find(|branch| node.starts_with(&format!("{branch}::")))
}

fn run_protocol(name: &str, protocol: &str, recording: &Value, population: Option<Value>) -> Run {
    run_protocol_inner(name, protocol, recording, population, true, None)
}

fn run_protocol_with_i2_work_units(
    name: &str,
    protocol: &str,
    recording: &Value,
    population: Option<Value>,
    work_units: u64,
) -> Run {
    run_protocol_inner(
        name,
        protocol,
        recording,
        population,
        true,
        Some(work_units),
    )
}

fn run_protocol_without_lifecycle(
    name: &str,
    protocol: &str,
    recording: &Value,
    population: Option<Value>,
) -> Run {
    run_protocol_inner(name, protocol, recording, population, false, None)
}

fn run_protocol_inner(
    name: &str,
    protocol: &str,
    recording: &Value,
    population: Option<Value>,
    build_lifecycle: bool,
    i2_work_units: Option<u64>,
) -> Run {
    let ws = Workspace::new(name);
    let on_each = protocol.contains("on each");
    let mut recording = recording.clone();
    if on_each {
        recording
            .as_object_mut()
            .expect("recording object")
            .remove("execution_instance");
    }
    let activations = if build_lifecycle {
        let (lifecycle, activations) = native_lifecycle(name, protocol, &recording);
        recording["lifecycle"] = lifecycle;
        activations
    } else {
        Value::Object(serde_json::Map::new())
    };
    ws.write("recording.json", recording.to_string().as_bytes());
    let mut item = json!({"claim": "R", "kind": "global-conformance",
                          "assessed_root": assessed_root(name, protocol),
                          "recording": {"authority": "test", "identity": "recording"}});
    if on_each {
        item["workflow_bindings"] = workflow_bindings(&recording, &activations);
    } else {
        item["execution_instance"] = workflow_instance();
    }
    if let Some(population) = population {
        item["population"] = population;
    }
    item["temporal"] = json!({"subject": protocol_subject()});
    let request = litmus_request(
        &ws,
        protocol,
        json!({"items": [item],
        "documents": [
                   {"file": "snapshot-0.json"},
            {"file": "recording.json",
             "identity": {"authority": "test", "identity": "recording"}}
        ]}),
    );
    let run = if let Some(work_units) = i2_work_units {
        analyze_under(
            &request,
            &[(fsl_foundation::Setting::I2WorkUnits, work_units)],
        )
    } else {
        analyze(&request)
    };
    run
}

fn member_control<'a>(item: &'a Value, node: &str, identity: &str) -> &'a Value {
    item["obligations"]
        .as_array()
        .and_then(|entries| {
            entries.iter().find(|entry| {
                entry["obligation"]["kind"] == "control"
                    && entry["obligation"]["node"] == node
                    && entry["obligation"]["role_instance"] == member(identity)
            })
        })
        .unwrap_or_else(|| panic!("a control obligation for {identity} at {node}: {item}"))
}

/// FR-990-AC-7: every supplied member observed and premised settles `proved`.
#[trace("TC-2955", "FR-990-AC-7")]
#[test]
fn every_supplied_member_observed_and_premised_proves_the_recording() {
    let run = run_protocol_with_i2_work_units(
        "population-all-present",
        FANOUT,
        &recording(&["x", "y"], &["x", "y"], "closed"),
        Some(known()),
        10_000_000,
    );
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["global"]["complete"], true, "{item}");
    let joins: Vec<_> = item["obligations"]
        .as_array()
        .expect("public obligations")
        .iter()
        .filter(|entry| entry["obligation"]["node"] == "R::Main::Both")
        .collect();
    assert_eq!(
        joins.len(),
        1,
        "one assessed join retains its identity: {item}"
    );
    assert_eq!(joins[0]["obligation"]["kind"], "control");
    assert_eq!(joins[0]["verdict"], "satisfied");
    assert_eq!(joins[0]["basis"], "observed");
    assert_eq!(item["record"]["obligations"], item["obligations"]);
    for node in [LEFT, RIGHT] {
        for identity in ["x", "y"] {
            assert_eq!(
                member_control(&item, node, identity)["verdict"],
                "satisfied"
            );
        }
    }
}

/// FR-990-AC-8: a member absent from the recording is a refused premise set
/// or a `missing` violation, never incomplete closure.
#[trace("TC-2955", "FR-990-AC-8")]
#[test]
fn a_member_absent_from_the_recording_is_refused_or_refuted() {
    let omitted = run_protocol_with_i2_work_units(
        "population-omitted-premise",
        FANOUT,
        &recording(&["x"], &["x"], "closed"),
        Some(known()),
        10_000_000,
    );
    let item = omitted.item(0);
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{item}"
    );
    let detail = item["record"]["diagnostic"]["detail"].to_string();
    assert!(detail.contains(LEFT) && detail.contains("y"), "{item}");
    assert!(item.get("obligations").is_none(), "{item}");

    let premised = run_protocol_with_i2_work_units(
        "population-unobserved-member",
        FANOUT,
        &recording(&["x"], &["x", "y"], "closed"),
        Some(known()),
        10_000_000,
    );
    let item = premised.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    for node in [LEFT, RIGHT] {
        let entry = member_control(&item, node, "y");
        assert_eq!(entry["verdict"], "violated", "{item}");
        assert_eq!(entry["cause"], "missing", "{item}");
    }

    let open = run_protocol_with_i2_work_units(
        "population-unobserved-open",
        FANOUT,
        &recording(&["x"], &["x", "y"], "open"),
        Some(known()),
        10_000_000,
    );
    let item = open.item(0);
    assert_eq!(label(&item), "inconclusive", "{item}");
    assert_eq!(item["global"]["cause"], "open-history", "{item}");
    assert_eq!(member_control(&item, LEFT, "y")["verdict"], "pending");
}

/// FR-990-AC-9: without a population the member set is unknown, and the
/// item is `incomplete-closure-scope`, never `proved`.
#[trace("TC-2955", "FR-990-AC-9")]
#[test]
fn an_unknown_population_leaves_closure_scope_incomplete() {
    let run = run_protocol_with_i2_work_units(
        "population-unknown",
        FANOUT,
        &recording(&["x", "y"], &["x", "y"], "closed"),
        None,
        10_000_000,
    );
    let item = run.item(0);
    assert_eq!(label(&item), "inconclusive", "{item}");
    assert_eq!(
        item["global"]["cause"], "incomplete-closure-scope",
        "{item}"
    );
    assert_eq!(item["global"]["complete"], false, "{item}");
    assert_eq!(item["closure"]["state"], "closed", "{item}");
    for node in [LEFT, RIGHT] {
        for identity in ["x", "y"] {
            assert_eq!(member_control(&item, node, identity)["verdict"], "pending");
        }
    }
}

/// FR-990's unknown-population result is independent of the closure state.
#[trace("TC-2955", "FR-990-AC-9")]
#[test]
fn an_unknown_population_with_open_closure_keeps_scope_incomplete() {
    let run = run_protocol_with_i2_work_units(
        "population-unknown-open",
        FANOUT,
        &recording(&["x", "y"], &["x", "y"], "open"),
        None,
        10_000_000,
    );
    let item = run.item(0);
    assert_eq!(label(&item), "inconclusive", "{item}");
    assert_eq!(
        item["global"]["cause"], "incomplete-closure-scope",
        "{item}"
    );
    assert_eq!(item["global"]["complete"], false, "{item}");
    assert_eq!(item["closure"]["state"], "open", "{item}");
    for node in [LEFT, RIGHT] {
        for identity in ["x", "y"] {
            assert_eq!(member_control(&item, node, identity)["verdict"], "pending");
        }
    }
}

/// FR-990-AC-10: defective populations refuse the item or the request.
#[trace("TC-2955", "FR-990-AC-10")]
#[test]
fn defective_populations_refuse_the_item_or_the_request() {
    let complete = recording(&["x", "y"], &["x", "y"], "closed");
    let item_refusals = [
        (
            json!([{"role": "q", "members": [member("x")]}]),
            "missing-name",
        ),
        (
            json!([{"role": "", "members": [member("x")]}]),
            "missing-name",
        ),
        (
            json!([{"role": "r", "instance": workflow_instance_for(b"w-1"), "members": [member("x"), member("y")]}]),
            "invalid-value",
        ),
        (
            json!([{"role": "r", "instance": null, "members": [member("x"), member("y")]}]),
            "invalid-value",
        ),
        (
            json!([{"role": "r", "members": [member("x"), member("x"), member("y")]}]),
            "invalid-value",
        ),
        (
            json!([{"role": "r", "members": [member("x")]}]),
            "invalid-value",
        ),
        (json!([]), "missing-member"),
    ];
    for (index, (population, subcode)) in item_refusals.into_iter().enumerate() {
        let run = run_protocol_without_lifecycle(
            &format!("population-item-refusal-{index}"),
            FANOUT,
            &complete,
            Some(population),
        );
        let item = run.item(0);
        assert_eq!(
            item["record"]["diagnostic"]["code"], "invalid_runtime_input",
            "{item}"
        );
        assert!(
            item["record"]["diagnostic"].to_string().contains(subcode),
            "{item}"
        );
        assert!(item.get("obligations").is_none(), "{item}");
    }

    for (index, (population, expected_pointer)) in [
        (json!({"role": "r"}), "/items/0/population"),
        (
            json!([{"role": "r", "members": [{"authority": "test"}]}]),
            "/items/0/population/0/members/0/identity",
        ),
        (
            json!([{"role": "r", "members": [{"authority": "", "identity": "x"}]}]),
            "/items/0/population/0/members/0/authority",
        ),
        (
            json!([{"role": "r", "members": [{"authority": "test", "identity": ""}]}]),
            "/items/0/population/0/members/0/identity",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let run = run_protocol_without_lifecycle(
            &format!("population-request-refusal-{index}"),
            FANOUT,
            &complete,
            Some(population),
        );
        assert_eq!(run.exit, 20);
        let document = run.document();
        assert_eq!(
            document["diagnostics"][0]["code"], "invalid-request",
            "{document}"
        );
        assert!(
            document.to_string().contains(expected_pointer),
            "{document}"
        );
    }

    let ws = Workspace::new("population-without-recording");
    let root = assessed_root("population-without-recording", FANOUT);
    let run = analyze(&litmus_request(
        &ws,
        FANOUT,
        json!({"items": [{"claim": "R", "kind": "global-conformance",
                          "execution_instance": workflow_instance(), "assessed_root": root,
                          "population": known()}]}),
    ));
    assert_eq!(run.exit, 20);
    assert!(run.document().to_string().contains("/items/0/population"));

    let open_with_out_of_population_member = run_protocol_without_lifecycle(
        "population-open-outside-declaration",
        FANOUT,
        &recording(&["x", "z"], &["x", "z"], "open"),
        Some(known()),
    );
    let item = open_with_out_of_population_member.item(0);
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "invalid-value",
        "{item}"
    );
    assert!(
        item["record"]["diagnostic"]["detail"]
            .to_string()
            .contains("z"),
        "{item}"
    );
}

/// FR-990-AC-10: on-each activated groups exactly cover recorded instances.
#[trace("TC-2955", "FR-990-AC-10")]
#[test]
fn on_each_population_groups_match_recorded_instances() {
    let protocol = FANOUT.replace("on origin", "on each (t: M::Cell)");
    let recording = recordings(vec![
        recording_for_instance("a", &["x"], &["x"], "closed"),
        recording_for_instance("b", &["x"], &["x"], "closed"),
    ]);
    let missing_instance_group = run_protocol(
        "population-on-each-missing-group",
        &protocol,
        &recording,
        Some(json!([
            {"role": "r", "instance": workflow_instance_for(b"a"), "members": [member("x")]}
        ])),
    );
    let item = missing_instance_group.item(0);
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "missing-member",
        "{item}"
    );
    assert!(
        item["record"]["diagnostic"]["detail"]
            .to_string()
            .contains("ObjectIdentity([98])"),
        "{item}"
    );

    let extra_instance_group = run_protocol(
        "population-on-each-extra-group",
        &protocol,
        &recording,
        Some(json!([
            {"role": "r", "instance": workflow_instance_for(b"a"), "members": [member("x")]},
            {"role": "r", "instance": workflow_instance_for(b"b"), "members": [member("x")]},
            {"role": "r", "instance": workflow_instance_for(b"extra"), "members": [member("x")]}
        ])),
    );
    let item = extra_instance_group.item(0);
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "invalid-value",
        "{item}"
    );
    assert!(
        item["record"]["diagnostic"]["detail"]
            .to_string()
            .contains("ObjectIdentity([101, 120, 116, 114, 97])"),
        "{item}"
    );
}

/// FR-896-AC-6 (TC-2531): an `on each` recording whose population names an
/// instance listed later in the array is assessed incrementally without a
/// prefix refusing the instance as unrecorded: each prefix assesses the
/// population of the instances it has begun, and the last prefix equals the
/// batch assessment.
#[trace("TC-2531", "FR-896-AC-6", "FR-990-AC-12")]
#[test]
fn an_incremental_prefix_assesses_only_the_instances_it_has_begun() {
    let protocol = FANOUT.replace("on origin", "on each (t: M::Cell)");
    let recording = recordings(vec![
        recording_for_instance("a", &["x"], &["x"], "closed"),
        recording_for_instance("b", &["x"], &["x"], "closed"),
    ]);
    let population = json!([
        {"role": "r", "instance": workflow_instance_for(b"a"), "members": [member("x")]},
        {"role": "r", "instance": workflow_instance_for(b"b"), "members": [member("x")]}
    ]);
    let ws = Workspace::new("population-incremental");
    let mut recording = recording;
    recording
        .as_object_mut()
        .expect("recording object")
        .remove("execution_instance");
    let (lifecycle, activations) =
        native_lifecycle("population-incremental", &protocol, &recording);
    recording["lifecycle"] = lifecycle;
    ws.write("recording.json", recording.to_string().as_bytes());
    let bindings = workflow_bindings(&recording, &activations);
    let root = assessed_root("population-incremental", &protocol);
    let run = |assessment: Option<&str>| {
        let mut item = json!({"claim": "R", "kind": "global-conformance",
                              "workflow_bindings": bindings,
                              "assessed_root": root,
                              "temporal": {"subject": protocol_subject()},
                              "recording": {"authority": "test", "identity": "recording"},
                              "population": population});
        if let Some(assessment) = assessment {
            item["assessment"] = json!(assessment);
        }
        let request = litmus_request(
            &ws,
            &protocol,
            json!({"items": [item],
                   "documents": [{"file": "snapshot-0.json"},
                                 {"file": "recording.json",
                                  "identity": {"authority": "test", "identity": "recording"}}]}),
        );
        analyze_under(
            &request,
            &[(fsl_foundation::Setting::I2WorkUnits, 10_000_000)],
        )
        .item(0)
    };
    let batch = run(None);
    assert_eq!(label(&batch), "proved", "{batch}");
    let incremental = run(Some("incremental"));
    assert_eq!(label(&incremental), "proved", "{incremental}");
    let prefixes = incremental["prefixes"].as_array().expect("prefixes");
    assert_eq!(prefixes.len(), 6, "{incremental}");
    for prefix in prefixes {
        let rows = prefix["obligations"]
            .as_array()
            .expect("prefix obligations");
        let first_closure = rows
            .iter()
            .position(|row| row["obligation"]["kind"] == "closure")
            .expect("prefix closure");
        assert!(
            rows[first_closure..]
                .iter()
                .all(|row| row["obligation"]["kind"] == "closure"),
            "unanchored closures follow all checked subjects: {prefix}"
        );
    }

    assert_eq!(
        prefixes[5]["obligations"], batch["obligations"],
        "the last prefix is the batch assessment"
    );
}
