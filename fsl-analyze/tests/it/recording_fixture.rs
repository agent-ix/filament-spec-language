// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical wire envelope shared by analyzer recording fixtures.

use crate::fill::CellStarts as _;
use filament_checked::key::DeclarationKey;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{
    ProtocolState, ProtocolSystem, ProtocolTransition, Sc, StepKind,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{RuntimeValuePath, ValuePathSubject};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureContext};
use serde_json::{json, Value};
use std::collections::BTreeSet;

pub(crate) mod origin;

/// Add supplied documents without replacing the selected model snapshots.
pub(crate) fn append_documents(request: &std::path::Path, files: Vec<Value>) {
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(request).expect("the fixture request exists"))
            .expect("the fixture request is JSON");
    document["request"]["documents"]
        .as_array_mut()
        .expect("the request retains the selected model snapshots")
        .extend(files);
    std::fs::write(request, serde_json::to_vec(&document).unwrap())
        .expect("the fixture request keeps snapshots and supplied document");
}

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

/// Why [`complete_litmus_origin_document`] attached no lifecycle.
#[derive(Debug)]
pub(crate) enum NoPrefix {
    /// This builder does not cover the recording: replicated or dynamic roles,
    /// a missing typed instance or lifecycle evidence, or an unbuildable system.
    Unsupported,
    /// The search reached its state bound before it finished.
    Bounded,
    /// Every enabled successor sequence was tried and none covers the rows.
    Exhausted { visited: usize },
    /// A canonical stop record interrupted the native prefix search.
    Stopped(fsl_foundation::stop_record::StopRecord),
}

fn record_kernel_stop(stop: filament_exact::Stop) -> fsl_foundation::stop_record::StopRecord {
    fsl_foundation::stop_record::StopRecord::from_kernel(
        stop,
        fsl_foundation::Setting::ModelCheckSpillMemoryCeilingBytes.name(),
    )
    .expect("a fixture kernel stop has a canonical stop record")
}

/// Add lifecycle authority for an origin recording whose rows already carry
/// explicit typed workflow-instance identities. Every prefix step and
/// observation binding comes from the selected checked protocol's real
/// successor relation, matched on kind, node, role and record (FSpec FR-737
/// "Closed scope and causal coverage"), in an order consistent with local
/// order and correlations.
pub(crate) fn complete_litmus_origin_document(
    recording: Value,
    source: &str,
    protocol: &str,
    over_population: &str,
    over_key: &str,
    execution_instance: Value,
    evidence: &[(usize, Value)],
) -> Result<Value, NoPrefix> {
    if recording.get("lifecycle").is_some() {
        return Ok(recording);
    }
    let mut visited = 0usize;
    let mut stopped = None;
    let prefix = origin_prefix(
        recording,
        source,
        protocol,
        over_population,
        over_key,
        execution_instance,
        evidence,
        &mut visited,
        &mut stopped,
    );
    if let Some(stop) = stopped {
        return Err(NoPrefix::Stopped(stop));
    }
    match prefix {
        Some(Some(recording)) => Ok(recording),
        Some(None) => Err(NoPrefix::Exhausted { visited }),
        None if visited > SEARCH_BOUND => Err(NoPrefix::Bounded),
        None => Err(NoPrefix::Unsupported),
    }
}

const SEARCH_BOUND: usize = 10_000;

/// `None` when the builder cannot search, `Some(None)` when the search
/// finished without a covering prefix.
#[allow(clippy::too_many_arguments)]
fn origin_prefix(
    recording: Value,
    source: &str,
    protocol: &str,
    over_population: &str,
    over_key: &str,
    execution_instance: Value,
    evidence: &[(usize, Value)],
    visited: &mut usize,
    stopped: &mut Option<fsl_foundation::stop_record::StopRecord>,
) -> Option<Option<Value>> {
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
    let checked = crate::litmus::package_called("analyze-unit", source);
    let documents = crate::litmus::Documents::new();
    let mut subject = documents.subject(&checked, protocol, &[]);
    subject.over = ModelInstance {
        population: crate::litmus::key(over_population),
        key: over_key.to_owned(),
    };
    let checked_protocol = checked.checked().protocol(protocol)?;
    subject.roles = checked_protocol
        .roles()
        .iter()
        .map(|role| fsl_eval::model_subject::RoleBinding {
            role: role.name().to_owned(),
            model: crate::litmus::PACKAGE.to_owned(),
        })
        .collect();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let model = match ModelSystem::new(subject.model.simulation.clone(), &mut exec) {
        Ok(model) => model,
        Err(fsl_semantics::model::observation::AdmissionFailure::Stopped(stop)) => {
            *stopped = Some(record_kernel_stop(stop));
            return None;
        }
        Err(fsl_semantics::model::observation::AdmissionFailure::Recorded(record)) => {
            *stopped = Some(record);
            return None;
        }
        Err(_) => return None,
    };
    let system = match ProtocolSystem::new(model, &subject, Sc, &mut exec) {
        Ok(system) => system,
        Err(fsl_eval::simulation::protocol::ProtocolRefusal::Stopped(record)) => {
            *stopped = Some(record);
            return None;
        }
        Err(_) => return None,
    };
    let initial = match system.try_initial(&mut exec) {
        Ok(initial) => initial.into_iter().next()?,
        Err(fsl_eval::simulation::protocol::ProtocolRefusal::Stopped(record)) => {
            *stopped = Some(record);
            return None;
        }
        Err(_) => return None,
    };
    let mut prefix = Vec::new();
    let mut bindings = Vec::new();
    let remaining = observations
        .iter()
        .enumerate()
        .filter_map(|(index, observation)| (observation["kind"] != "case").then_some(index))
        .collect::<BTreeSet<_>>();
    let preds = causal_predecessors(&recording)?;
    let observations = recording["observations"].as_array()?;
    if !match_native_successors(
        &system,
        initial,
        observations,
        &preds,
        remaining,
        &mut prefix,
        &mut bindings,
        visited,
        &mut exec,
        stopped,
    )? {
        return Some(None);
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
    Some(Some(recording))
}

/// Each observation's immediate predecessors under local order and
/// correlations, looking through `case` rows, which bind no step.
fn causal_predecessors(recording: &Value) -> Option<Vec<Vec<usize>>> {
    let observations = recording["observations"].as_array()?;
    let mut preds = vec![Vec::new(); observations.len()];
    for order in recording["local_order"].as_object()?.values() {
        let mut previous = None;
        for index in order.as_array()? {
            let index = usize::try_from(index.as_u64()?).ok()?;
            preds.get_mut(index)?.extend(previous);
            if observations.get(index)?["kind"] != "case" {
                previous = Some(index);
            }
        }
    }
    for pair in recording["correlations"].as_array()? {
        let send = usize::try_from(pair["send"].as_u64()?).ok()?;
        let receive = usize::try_from(pair["receive"].as_u64()?).ok()?;
        preds.get_mut(receive)?.push(send);
    }
    Some(preds)
}

fn match_native_successors(
    system: &ProtocolSystem<'_, Sc>,
    state: ProtocolState<Sc>,
    observations: &[Value],
    preds: &[Vec<usize>],
    remaining: BTreeSet<usize>,
    prefix: &mut Vec<Value>,
    bindings: &mut Vec<Value>,
    visited: &mut usize,
    exec: &mut EvalContext<'_>,
    stopped: &mut Option<fsl_foundation::stop_record::StopRecord>,
) -> Option<bool> {
    if remaining.is_empty() {
        return Some(true);
    }
    *visited = (*visited).checked_add(1)?;
    if *visited > SEARCH_BOUND {
        return None;
    }
    let expansion = match system.successors(&state, exec) {
        Ok(expansion) => expansion,
        Err(failure) => {
            if let fsl_eval::simulation::ExpansionFailure::Stopped(record) = failure {
                *stopped = Some(record);
            }
            return None;
        }
    };
    for (transition, next) in expansion.successors {
        let step = match native_prefix_step(system, &transition, &next) {
            Ok(Some(step)) => step,
            Ok(None) | Err(fsl_eval::simulation::StateKeyError::Encoding(_)) => continue,
            Err(fsl_eval::simulation::StateKeyError::Stopped(stop)) => {
                *stopped = Some(stop);
                return None;
            }
            Err(failure @ fsl_eval::simulation::StateKeyError::NotAStop(_)) => {
                std::panic::panic_any(failure)
            }
        };
        let transition_index = prefix.len();
        let mut matching = Vec::new();
        for observation_index in &remaining {
            if preds[*observation_index]
                .iter()
                .any(|pred| remaining.contains(pred))
            {
                continue;
            }
            let observation = observations.get(*observation_index)?;
            let kind = observation.get("kind")?.as_str()?;
            let row_kinds = match kind {
                "send" => &[StepKind::Send][..],
                "receive" => &[StepKind::Receive][..],
                "event" | "effect" | "commit" => &[StepKind::Event][..],
                "finish" => &[StepKind::Finish][..],
                "attempt" => &[StepKind::Attempt][..],
                "recommend" => &[StepKind::Recommend][..],
                "compensation-attempt" => {
                    &[StepKind::CAttempt, StepKind::CFail, StepKind::CTimeout][..]
                }
                "activate" => &[StepKind::Activate][..],
                "recovery" => &[StepKind::CEnd, StepKind::CExpire][..],
                _ => return None,
            };
            if record_agrees(&step, kind, observation)
                && observation_matches(
                    &transition,
                    observation.get("node")?.as_str()?,
                    observation.get("role")?.as_str()?,
                    row_kinds,
                    observation.get("outcome").and_then(Value::as_str),
                )
            {
                matching.push(*observation_index);
            }
        }
        if !matching.is_empty() {
            for observation_index in matching {
                let mut next_remaining = remaining.clone();
                next_remaining.remove(&observation_index);
                prefix.push(step.clone());
                bindings.push(json!({
                    "observation": observation_index,
                    "transition": transition_index
                }));
                let matched = match_native_successors(
                    system,
                    next.clone(),
                    observations,
                    preds,
                    next_remaining,
                    prefix,
                    bindings,
                    visited,
                    exec,
                    stopped,
                );
                if stopped.is_some() {
                    return None;
                }
                if matched? {
                    return Some(true);
                }
                bindings.pop();
                prefix.pop();
            }
        } else if matches!(
            transition.kind(),
            StepKind::Fork | StepKind::Join | StepKind::Spawn | StepKind::Retire
        ) {
            prefix.push(step);
            let matched = match_native_successors(
                system,
                next,
                observations,
                preds,
                remaining.clone(),
                prefix,
                bindings,
                visited,
                exec,
                stopped,
            );
            if stopped.is_some() {
                return None;
            }
            if matched? {
                return Some(true);
            }
            prefix.pop();
        }
    }
    Some(false)
}

/// Whether the observation states the record its native step carries: a send's
/// payload fields or an event/finish's actual bound scalar or record fields.
pub(crate) fn record_agrees(step: &Value, kind: &str, observation: &Value) -> bool {
    let native = match kind {
        "send" => &step["send_record"]["payload"],
        "event" | "finish" => &step["transition"]["record"],
        _ => return true,
    };
    let Some(record) = observation.get("record") else {
        return true;
    };
    let Some(supplied) = record.as_object() else {
        return native.get("value") == Some(record);
    };
    native["fields"].as_array().is_some_and(|fields| {
        fields.len() == supplied.len()
            && fields.iter().all(|field| {
                field["name"].as_str().and_then(|name| supplied.get(name))
                    == Some(&field["value"]["value"])
            })
    })
}

pub(crate) fn observation_matches(
    transition: &ProtocolTransition,
    node: &str,
    role: &str,
    kinds: &[StepKind],
    outcome: Option<&str>,
) -> bool {
    kinds.contains(&transition.kind())
        && transition.node()
            == node
                .split_once("::")
                .map(|(_, path)| path.replace("::", "/"))
                .as_deref()
        && transition.actor().is_none_or(|actor| actor.role == role)
        && outcome.is_none_or(|expected| transition.compensation_outcome() == Some(expected))
}

pub(crate) fn native_prefix_step(
    system: &ProtocolSystem<'_, Sc>,
    transition: &ProtocolTransition,
    next: &ProtocolState<Sc>,
) -> Result<Option<Value>, fsl_eval::simulation::StateKeyError> {
    let bounds = native_fixture_bounds(system);
    let exec = fsl_replay_spine::route::route_ctx(&bounds, crate::route::storage());
    let key = system.encoded_state_key(next, system.identity_limits(), &exec)?;
    let Some(transition_wire) = fsl_replay::shared_wire::protocol_transition_wire(transition)
    else {
        return Ok(None);
    };
    let mut step = json!({
        "transition": transition_wire,
        "post_state": fsl_replay::shared_wire::StateLocus::from(&key),
    });
    if let Some(summary) = transition.finished_recovery_summary() {
        step["recovery_summary"] = json!(summary);
    }
    if let Some(send) = transition.send_record() {
        let Some(record) = fsl_replay::shared_wire::protocol_send_record_wire(send) else {
            return Ok(None);
        };
        step["send_record"] = record;
    }
    Ok(Some(step))
}

pub(crate) fn native_fixture_bounds(system: &ProtocolSystem<'_, Sc>) -> filament_exact::Bounds {
    match system.model().input().reference_budget() {
        Some((owner, _)) => owner.bounds().clone(),
        None => FixtureContext::new().bounds().clone(),
    }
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
        .filter_map(|line| {
            let line = line.trim();
            line.strip_prefix("observe role ")
                .or_else(|| line.strip_prefix("role "))
        })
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
        .written_reference(declared, instance, fixture_bounds(), fixture_storage())
        .expect("the fixture object reference fits")
        .expect("fixture's model admits the selected object");
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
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
        &fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage()),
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
    let checked = crate::litmus::package_called("analyze-unit", source);
    let documents = crate::litmus::Documents::new();
    let subject = documents.subject(&checked, protocol, &[]);
    let system = ModelSystem::new(
        subject.model.simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the selected litmus model is admitted");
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
    let mut documents = crate::fill::documents();
    let initial = documents.start("recording-fixture", &[(over, 0)]);
    let subject = crate::fill::subject(&checked, &documents, vec![initial], protocol, over);
    let system = ModelSystem::new(
        subject.model.simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the selected fill model is admitted");
    caller_root(
        &system,
        &crate::fill::key("Cell"),
        &ModelInstance {
            population: crate::fill::key("cells"),
            key: over.to_owned(),
        },
    )
}
