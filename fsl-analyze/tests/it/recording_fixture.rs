// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical wire envelope shared by analyzer recording fixtures.

use filament_checked::key::DeclarationKey;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{
    ProtocolState, ProtocolSystem, ProtocolTransition, Sc, StepKind,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{RuntimeValuePath, ValuePathSubject};
use serde_json::{json, Value};
use std::collections::{BTreeSet, VecDeque};

pub(crate) fn workflow_instance() -> Value {
    json!({"authority":"runtime-B", "kind":"workflow-instance", "identity":[0,255,128]})
}

/// The explicitly supplied origin observation identity used by these fixtures.
pub(crate) fn observation_instance() -> Value {
    json!({"authority":"runtime-B", "kind":"workflow-instance", "identity":[0,255,128]})
}

pub(crate) fn recording_identity() -> Value {
    json!({"authority":"test", "identity":"recording"})
}

/// Complete a positive recording fixture's origin selection and lifecycle
/// evidence. Malformed and missing-field regression cases should construct
/// their wire values directly instead. The evidence map is explicit so a
/// fixture cannot manufacture a trigger or recovery checkpoint from an
/// observation's other fields.
pub(crate) fn complete_origin_document(
    mut recording: Value,
    execution_instance: Value,
    evidence: &[(usize, Value)],
) -> Value {
    if recording.get("execution_instance").is_none() {
        recording["execution_instance"] = execution_instance.clone();
    }
    let observations = recording["observations"]
        .as_array_mut()
        .expect("recording observations are an array");
    for (index, observation) in observations.iter_mut().enumerate() {
        match observation["kind"].as_str() {
            Some("activate" | "recovery") => {
                let (_, value) = evidence
                    .iter()
                    .find(|(evidence_index, _)| *evidence_index == index)
                    .unwrap_or_else(|| {
                        panic!("lifecycle observation {index} needs typed evidence")
                    });
                observation["evidence"] = value.clone();
            }
            _ => assert!(
                !evidence
                    .iter()
                    .any(|(evidence_index, _)| *evidence_index == index),
                "only activation and recovery observations carry lifecycle evidence"
            ),
        }
    }
    recording
}

/// Add lifecycle authority for an origin recording whose rows already carry
/// explicit typed workflow-instance identities. Every prefix step and
/// observation binding comes from the selected checked protocol's real
/// successor relation. Rows without a typed instance, dynamic-role rows, and
/// causal cycles remain unchanged so malformed or unsupported fixtures do
/// not gain synthetic authority.
pub(crate) fn complete_litmus_origin_document(
    recording: Value,
    source: &str,
    protocol: &str,
    over_population: &str,
    over_key: &str,
    execution_instance: Value,
    evidence: &[(usize, Value)],
) -> Option<Value> {
    if recording.get("lifecycle").is_some() {
        return Some(recording);
    }
    if source.lines().any(|line| {
        let line = line.trim();
        line.starts_with("role ") && line.split_whitespace().any(|word| word == "each")
    }) {
        return None;
    }

    let source_observations = recording["observations"].as_array()?;
    for (index, observation) in source_observations.iter().enumerate() {
        if matches!(observation["kind"].as_str(), Some("activate" | "recovery"))
            && observation.get("evidence").is_none()
            && !evidence
                .iter()
                .any(|(evidence_index, _)| *evidence_index == index)
        {
            return None;
        }
    }

    let mut recording = complete_origin_document(recording, execution_instance, evidence);
    let observations = recording["observations"].as_array()?;
    let observation_count = observations.len();
    let execution = recording.get("execution_instance")?;
    fsl_foundation::WorkflowInstanceKey::read(execution).ok()?;
    for observation in observations {
        fsl_foundation::WorkflowInstanceKey::read(observation.get("instance")?).ok()?;
        if observation.get("role_instance").is_some() {
            return None;
        }
    }
    let order = causal_observation_order(&recording)?;

    let checked = crate::litmus::package_called("recording-fixture", source);
    let documents = crate::litmus::Documents::new();
    let mut subject = documents.subject(&checked, protocol, &[]);
    subject.over = ModelInstance {
        population: crate::litmus::key(over_population),
        key: over_key.to_owned(),
    };
    let checked_protocol = checked.graph().protocol(protocol)?;
    subject.roles = checked_protocol
        .roles
        .iter()
        .map(|role| fsl_eval::model_subject::RoleBinding {
            role: role.name.clone(),
            model: crate::litmus::PACKAGE.to_owned(),
        })
        .collect();
    let model = ModelSystem::new(subject.model.simulation.clone()).ok()?;
    let system = ProtocolSystem::new(model, &subject, Sc).ok()?;
    let mut initial = system.try_initial().ok()?.into_iter().next()?;
    let mut prefix = Vec::new();
    let mut bindings = Vec::new();

    for observation_index in order {
        let observation = observations.get(observation_index)?;
        let kind = observation.get("kind")?.as_str()?;
        if kind == "case" {
            continue;
        }
        let row_kinds = match kind {
            "send" => &[StepKind::Send][..],
            "receive" => &[StepKind::Receive][..],
            "event" | "effect" | "commit" => &[StepKind::Event][..],
            "finish" => &[StepKind::Finish][..],
            "attempt" => &[StepKind::Attempt][..],
            "compensation-attempt" => {
                &[StepKind::CAttempt, StepKind::CFail, StepKind::CTimeout][..]
            }
            "activate" => &[StepKind::Activate][..],
            "recovery" => &[StepKind::CEnd, StepKind::CExpire][..],
            _ => return None,
        };
        let node = observation.get("node")?.as_str()?;
        let role = observation.get("role")?.as_str()?;
        let (next, mut segment, target) = advance_to_observation(
            &system,
            initial,
            node,
            role,
            row_kinds,
            observation.get("outcome").and_then(Value::as_str),
        )?;
        let transition_index = prefix.len() + target;
        prefix.append(&mut segment);
        bindings.push(json!({"observation": observation_index, "transition": transition_index}));
        initial = next;
    }

    let checkpoint = prefix.len();
    recording["lifecycle"] = json!({
        "initial_state": 0,
        "prefix": prefix,
        "bindings": bindings,
        "horizon": {
            "observations": observation_count,
            "checkpoint": checkpoint
        }
    });
    Some(recording)
}

fn causal_observation_order(recording: &Value) -> Option<Vec<usize>> {
    let observations = recording["observations"].as_array()?;
    let count = observations.len();
    let mut outgoing = vec![BTreeSet::new(); count];
    let mut indegree = vec![0usize; count];
    let mut add_edge = |from: usize, to: usize| -> Option<()> {
        if from >= count || to >= count {
            return None;
        }
        if outgoing[from].insert(to) {
            indegree[to] = indegree[to].checked_add(1)?;
        }
        Some(())
    };
    for order in recording["local_order"].as_object()?.values() {
        let order = order.as_array()?;
        let indices = order
            .iter()
            .map(|value| usize::try_from(value.as_u64()?).ok())
            .collect::<Option<Vec<_>>>()?;
        for pair in indices.windows(2) {
            add_edge(pair[0], pair[1])?;
        }
    }
    for pair in recording["correlations"].as_array()? {
        add_edge(
            usize::try_from(pair.get("send")?.as_u64()?).ok()?,
            usize::try_from(pair.get("receive")?.as_u64()?).ok()?,
        )?;
    }
    drop(add_edge);

    let mut available = BTreeSet::new();
    for (index, degree) in indegree.iter().enumerate() {
        if *degree == 0 {
            available.insert(index);
        }
    }
    let mut result = Vec::new();
    while let Some(index) = available.pop_first() {
        result.push(index);
        for next in &outgoing[index] {
            indegree[*next] = indegree[*next].checked_sub(1)?;
            if indegree[*next] == 0 {
                available.insert(*next);
            }
        }
    }
    (result.len() == count).then_some(result)
}

fn advance_to_observation(
    system: &ProtocolSystem<'_, Sc>,
    initial: ProtocolState<Sc>,
    node: &str,
    role: &str,
    kinds: &[StepKind],
    outcome: Option<&str>,
) -> Option<(ProtocolState<Sc>, Vec<Value>, usize)> {
    let mut queue = VecDeque::from([(initial, Vec::<Value>::new())]);
    let mut visited = 0usize;
    while let Some((state, segment)) = queue.pop_front() {
        visited = visited.checked_add(1)?;
        if visited > 10_000 {
            return None;
        }
        let expansion = system.successors(&state).ok()?;
        for (transition, next) in expansion.successors {
            let step = native_prefix_step(system, &transition, &next)?;
            let target = segment.len();
            let mut path = segment.clone();
            path.push(step);
            if observation_matches(&transition, node, role, kinds, outcome) {
                return Some((next, path, target));
            }
            queue.push_back((next, path));
        }
    }
    None
}

fn observation_matches(
    transition: &ProtocolTransition,
    node: &str,
    role: &str,
    kinds: &[StepKind],
    outcome: Option<&str>,
) -> bool {
    kinds.contains(&transition.kind())
        && transition.node() == Some(node)
        && transition.actor().is_some_and(|actor| actor.role == role)
        && outcome.is_none_or(|expected| transition.compensation_outcome() == Some(expected))
}

fn native_prefix_step(
    system: &ProtocolSystem<'_, Sc>,
    transition: &ProtocolTransition,
    next: &ProtocolState<Sc>,
) -> Option<Value> {
    let key = system
        .encoded_state_key(next, system.identity_limits())
        .ok()?;
    let mut step = json!({
        "transition": fsl_replay::shared_wire::protocol_transition_wire(transition)?,
        "post_state": fsl_replay::shared_wire::StateLocus::from(&key),
    });
    if let Some(send) = transition.send_record() {
        step["send_record"] = fsl_replay::shared_wire::protocol_send_record_wire(send)?;
    }
    Some(step)
}

/// Supply the required recording selection and caller root without replacing
/// protocol-specific fields or a test's deliberate malformed value.
pub(crate) fn complete_item(
    mut item: Value,
    assessed_root: Value,
    execution_instance: Value,
    temporal_subject: Option<Value>,
) -> Value {
    if item["kind"] == "global-conformance" && item.get("recording").is_some() {
        if item.get("execution_instance").is_none() {
            item["execution_instance"] = execution_instance;
        }
        if item.get("assessed_root").is_none() {
            item["assessed_root"] = assessed_root;
        }
        if let Some(subject) = temporal_subject {
            if item["temporal"].is_null() {
                item["temporal"] = json!({});
            }
            if item["temporal"]["subject"].is_null() {
                item["temporal"]["subject"] = subject;
            }
        }
    }
    item
}

/// Build the protocol-only temporal subject required by a selected recording.
/// Role bindings come from the checked source's declared role names.
pub(crate) fn protocol_subject(
    source: &str,
    protocol: &str,
    package: &str,
    over_population: &str,
    over_key: &str,
) -> Value {
    let roles: serde_json::Map<String, Value> = source
        .lines()
        .filter_map(|line| line.trim().strip_prefix("role "))
        .filter_map(|tail| tail.split_whitespace().next())
        .map(|role| {
            (
                role.to_owned(),
                json!({"type":"model-binding", "selection":package}),
            )
        })
        .collect();
    json!({"protocol":{"protocol":protocol,
        "over":{"reference":{"population":format!("ix://{package}/{over_population}"),
            "key":over_key}},
        "roles":roles}})
}

/// Build the exact object-root wire value from the original selected model.
pub(crate) fn caller_root(
    system: &ModelSystem<'_>,
    object_type: &DeclarationKey,
    instance: &ModelInstance,
) -> Value {
    let declared = system
        .reference_model()
        .type_identity(object_type)
        .expect("fixture's checked model declares the selected type");
    let object = system
        .written_reference(declared, instance)
        .expect("fixture's model admits the selected object");
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 10_000_000,
            output_bytes: 16_777_216,
        },
    );
    let mut root = fsl_replay::runtime_value_path_json(
        &RuntimeValuePath {
            observation: fsl_replay::ObservationIdentity {
                authority: "test".to_owned(),
                identity: "selected-origin-claim".to_owned(),
            },
            subject: ValuePathSubject::Object(object),
            steps: Vec::new(),
        },
        Some(&mut output_owner),
    )
    .expect("the object root has an admitted wire representation");
    root.as_object_mut()
        .expect("the root writer emits an object")
        .remove("root")
        .expect("the object root includes its selected object")
}

/// Resolve a caller root for the usual litmus protocol subject. `key` is the
/// selected member of `population` (for example `cores/core` or `cells/x`).
pub(crate) fn litmus_root(
    source: &str,
    protocol: &str,
    object_type: &str,
    population: &str,
    key: &str,
) -> Value {
    let checked = crate::litmus::package_called("recording-fixture", source);
    let documents = crate::litmus::Documents::new();
    let subject = documents.subject(&checked, protocol, &[]);
    let system =
        ModelSystem::new(subject.model.simulation).expect("the selected litmus model is admitted");
    caller_root(
        &system,
        &crate::litmus::key(object_type),
        &ModelInstance {
            population: crate::litmus::key(population),
            key: key.to_owned(),
        },
    )
}

pub(crate) fn litmus_subject(source: &str, protocol: &str, population: &str, key: &str) -> Value {
    protocol_subject(source, protocol, "test/litmus", population, key)
}

pub(crate) fn fill_subject(source: &str, protocol: &str, population: &str, key: &str) -> Value {
    protocol_subject(source, protocol, "test/fill", population, key)
}

/// Resolve a caller root for the fill protocol fixture.
pub(crate) fn fill_root(source: &str, protocol: &str, over: &str) -> Value {
    let checked = crate::fill::package(source);
    let mut documents = crate::fill::Documents::new();
    let initial = documents.start("recording-fixture", &[(over, 0)]);
    let subject = crate::fill::subject(&checked, &documents, vec![initial], protocol, over);
    let system =
        ModelSystem::new(subject.model.simulation).expect("the selected fill model is admitted");
    caller_root(
        &system,
        &crate::fill::key("Cell"),
        &ModelInstance {
            population: crate::fill::key("cells"),
            key: over.to_owned(),
        },
    )
}
