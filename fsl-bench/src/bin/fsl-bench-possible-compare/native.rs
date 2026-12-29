// SPDX-License-Identifier: AGPL-3.0-or-later

use std::time::Instant;

use fsl_analyze::model_check::{check_state_graph, StateGraphItem, StateGraphRequest};
use fsl_bench::{
    field_fixture::commit_possible,
    route,
    world::{World, AMPLE},
};
use fsl_eval::simulation::{
    model::{ModelSimState, ModelSystem},
    TransitionSystem,
};
use fsl_replay::spine::ModelTransitionRead;
use fsl_replay::{
    GraphWitness, ModelCheckLimits, OpenCause, OperationIdentities, RunEnd, StateGraphOutcome,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

#[derive(Debug, Deserialize, Serialize)]
struct Step {
    transition: ModelTransitionRead,
    post_state: String,
}

#[derive(Debug, Deserialize, Serialize)]
struct Path {
    initial: u32,
    source: Value,
    steps: Vec<Step>,
}

fn limits() -> ModelCheckLimits {
    ModelCheckLimits {
        witness_samples: 0,
        ..ModelCheckLimits::default()
    }
}

pub(super) fn world(size: usize) -> Result<World, String> {
    World::build_with_context(&commit_possible(size), &fsl_cst::ParserContext::new())
        .map_err(|error| format!("QSL model admission: {error}"))
}

fn receipt(paths: &[GraphWitness]) -> Result<Vec<Path>, String> {
    paths
        .iter()
        .map(|witness| {
            let steps = witness
                .path
                .steps
                .iter()
                .map(|step| {
                    if step.delay.is_some() {
                        return Err("unexpected delay in untimed commit witness".to_owned());
                    }
                    Ok(Step {
                        transition: ModelTransitionRead::Transition(step.transition.clone()),
                        post_state: std::str::from_utf8(step.post_state.as_bytes())
                            .map_err(|error| format!("QSL state key: {error}"))?
                            .to_owned(),
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Path {
                initial: witness.path.initial,
                source: serde_json::to_value(&witness.source).map_err(|error| error.to_string())?,
                steps,
            })
        })
        .collect()
}

pub(super) fn run(size: usize, horizon: usize) -> Result<Value, String> {
    let setup = Instant::now();
    let world = world(size)?;
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "CommitReachable")
        .ok_or("QSL model lacks CommitReachable")?;
    let bounds = route::bounds(AMPLE);
    let mut context = route::root(&bounds);
    let limits = limits();
    let setup_seconds = setup.elapsed().as_secs_f64();
    let engine = Instant::now();
    let result = check_state_graph(
        StateGraphRequest {
            subject: world.subject(),
            temporal_clock_selections: Vec::new(),
            items: vec![StateGraphItem::new(claim)],
            reductions: Default::default(),
            deadlock_freedom: false,
            max_depth: Some(horizon),
            limits,
            workers: 1,
            seed: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            retained: None,
        },
        &mut context,
    );
    let search_seconds = engine.elapsed().as_secs_f64();
    let run = match result {
        Ok(run) => run,
        Err(error) => {
            return Ok(json!({
                "outcome": "refused", "detail": format!("{error:?}"), "proof_strength": "none",
                "setup_s": setup_seconds, "explicit_search_s": search_seconds,
            }))
        }
    };
    let [instances] = run.items.as_slice() else {
        return Err("QSL did not return exactly the requested Possible item".into());
    };
    let [instance] = instances.as_slice() else {
        return Err("QSL did not retain the one bound object instance".into());
    };
    let completed = matches!(&run.graph.end, RunEnd::Completed);
    let mut value = match &instance.outcome {
        StateGraphOutcome::NoDecision { end, open } => json!({
            "outcome": "NoDecision", "open": format!("{open:?}"),
            "horizon_only": matches!(end, RunEnd::Completed)
                && open.len() == 1 && open.contains(&OpenCause::MaxDepth),
            "proof_strength": "none",
        }),
        StateGraphOutcome::WitnessedUnchecked { paths, open, .. } => json!({
            "outcome": "WitnessedUnchecked", "open": format!("{open:?}"),
            "horizon_only": open.len() == 1 && open.contains(&OpenCause::MaxDepth),
            "paths": receipt(paths)?, "proof_strength": "unchecked",
        }),
        StateGraphOutcome::Witnessed { paths, .. } => json!({
            "outcome": "Witnessed", "paths": receipt(paths)?,
            "proof_strength": "closed_graph_certificate",
        }),
        other => json!({
            "outcome": "unexpected", "detail": format!("{other:?}"), "proof_strength": "none",
        }),
    };
    value["completed"] = json!(completed);
    value["end"] = json!(format!("{:?}", run.graph.end));
    let stop = match &run.graph.end {
        RunEnd::Stopped(stop) => Some(stop),
        RunEnd::StoppedShared { stop } => Some(&***stop),
        _ => None,
    };
    if let Some(stop) = stop {
        value["stop"] = serde_json::to_value(stop.wire::<(), _>(|_| ()))
            .map_err(|error| format!("serialize explicit stop: {error}"))?;
    }
    value["states"] = json!(run.graph.stats.nodes);
    value["edges"] = json!(run.graph.stats.edges);
    value["max_depth"] = json!(horizon);
    value["max_states"] = json!(limits.limits.max_states);
    value["max_transitions"] = json!(limits.limits.max_transitions);
    value["setup_s"] = json!(setup_seconds);
    value["explicit_search_s"] = json!(search_seconds);
    Ok(value)
}

fn coordinator_committed(state: &ModelSimState) -> Result<bool, String> {
    let mut objects = state
        .state()
        .populations
        .values()
        .filter_map(|objects| objects.get("system"));
    let system = objects.next().ok_or("replay state lacks system object")?;
    if objects.next().is_some() {
        return Err("replay state has ambiguous system objects".into());
    }
    let mut values = system
        .fields
        .iter()
        .filter(|(key, _)| key.node.rsplit('/').next() == Some("coordinator"));
    let Some((_, value)) = values.next() else {
        return Err("replay state lacks coordinator field".into());
    };
    if values.next().is_some() {
        return Err("replay state has ambiguous coordinator fields".into());
    }
    match &**value {
        filament_exact::Value::Integer(integer) => {
            Ok(*integer == filament_exact::Integer::from(2_i64))
        }
        _ => Err("replay coordinator is not an integer phase".into()),
    }
}

pub(super) fn validate(
    world: &World,
    value: &Value,
    size: usize,
    horizon: usize,
) -> Result<(), String> {
    if value["completed"] != true || value["horizon_only"] != true {
        return Err("the explicit search did not complete with only horizon-open nodes".into());
    }
    if horizon == size + 1 && value["outcome"] == "NoDecision" {
        return Ok(());
    }
    if horizon != size + 2 || value["outcome"] != "WitnessedUnchecked" {
        return Err("QSL outcome differs from the required open prefix or first hit".into());
    }
    let paths: Vec<Path> = serde_json::from_value(value["paths"].clone())
        .map_err(|error| format!("QSL witness receipt: {error}"))?;
    let bounds = route::bounds(AMPLE);
    let mut context = route::root(&bounds);
    let system = ModelSystem::new(world.subject().simulation, &mut context)
        .map_err(|error| format!("QSL replay setup: {error:?}"))?;
    let operations = OperationIdentities::from_identity_texts(system.operation_identity_texts());
    let initials = system
        .try_initial(&mut context)
        .map_err(|error| format!("QSL replay initial: {error:?}"))?;
    if paths.len() != initials.len() || paths.is_empty() {
        return Err("witness count did not match the original per-initial coverage".into());
    }
    for (index, (path, mut state)) in paths.into_iter().zip(initials).enumerate() {
        if usize::try_from(path.initial).ok() != Some(index) || path.steps.len() != horizon {
            return Err("QSL witness has the wrong initial index or first-hit depth".into());
        }
        for (position, step) in path.steps.into_iter().enumerate() {
            if coordinator_committed(&state)? {
                return Err("QSL witness visits the target before its last state".into());
            }
            let ModelTransitionRead::Transition(expected) = step.transition else {
                return Err("QSL witness did not name a source operation".into());
            };
            // FR-120 writes the operation's node URI. Restore its exact
            // declaration identity from the checked subject before replay.
            let expected = operations.restore(expected).map_err(|error| {
                format!("QSL replay initial {index}, step {position}: operation identity {error:?}")
            })?;
            let successors = system
                .successors(&state, &mut context)
                .map_err(|error| format!("QSL replay expansion: {error:?}"))?;
            let mut matched = None;
            for (transition, successor) in successors.successors {
                if transition == expected {
                    let (_, key) = system
                        .state_key(&successor, limits().identity, &context)
                        .map_err(|error| format!("QSL replay state key: {error:?}"))?;
                    if key.as_bytes() == step.post_state.as_bytes() {
                        matched = Some(successor);
                        break;
                    }
                }
            }
            state = matched.ok_or_else(|| {
                format!("QSL replay initial {index}, step {position}: no successor with the received identity and key")
            })?;
        }
        if !coordinator_committed(&state)? {
            return Err("QSL replay did not reach the commit target".into());
        }
    }
    Ok(())
}
