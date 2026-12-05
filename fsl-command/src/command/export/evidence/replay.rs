// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1022-AC-18: translate TLC states through the export name map, then
//! require the checked-source replay oracle to reproduce the violation.

use super::tlc;
use crate::command::export::Assembled;
use filament_exact::{IeeeWidth, ValueType};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{
    CounterexampleKind, DeclaredDomain, EnvelopeSource, Lasso, ModelStep, ReplayTarget,
    TemporalCounterexample, TracePosition, WitnessEnvelope, WitnessPacket,
};
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};
use std::collections::BTreeSet;

/// Whether a decoded trace is a legal native path that replays the selected
/// temporal clause as violated. Every mapping or replay failure is a
/// non-reproducing observation.
#[implements("FR-1022-AC-18")]
#[implements("FR-262-AC-14")]
pub(super) fn reproduces(
    assembled: &Assembled,
    trace: &tlc::Trace,
    obligation: &str,
) -> Result<Result<(), &'static str>, fsl_eval::simulation::ExpansionStop> {
    let Some(system) = assembled.replay.model_system() else {
        return Ok(Err("the source export has no admitted initial observation"));
    };
    let checked = assembled.replay.checked.package();
    let Some(node) = checked
        .graph()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == obligation)
    else {
        return Ok(Err(
            "the checked source package has no matching temporal clause",
        ));
    };
    let name_map = assembled.export["name_map"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    let mut keys = Vec::with_capacity(trace.states.len());
    for state in &trace.states {
        let Some(document) = trace_snapshot(&assembled.replay, &system, state, name_map) else {
            return Ok(Err(
                "a TLC state could not be decoded through the export name map",
            ));
        };
        let Ok(bytes) = serde_json::to_vec(&document) else {
            return Ok(Err(
                "a decoded TLC state could not be encoded as a native snapshot",
            ));
        };
        let Ok(supplied) = fsl_replay::spine::SuppliedObservation::from_document(
            &format!("tlc-trace-state-{}", state.number),
            bytes,
        ) else {
            return Ok(Err(
                "a decoded TLC state was not admitted as a native snapshot",
            ));
        };
        let snapshots = fsl_semantics::model::observation::DocumentProvision::from([(
            supplied.reference.clone(),
            supplied.bytes,
        )]);
        let Some(trace_system) = assembled
            .replay
            .model_system_for(&supplied.reference, &snapshots)
        else {
            return Ok(Err(
                "a decoded TLC state could not bind to the checked model",
            ));
        };
        let Some(state) = trace_system.initial_iter().next().transpose()? else {
            return Ok(Err("a decoded TLC state has no native model state"));
        };
        let Some(key) = state_key(&trace_system, &state) else {
            return Ok(Err("a decoded TLC state has no canonical native state key"));
        };
        keys.push(key);
    }

    let mut initial_index = None;
    let mut current = None;
    for (index, candidate) in system.initial_iter().enumerate() {
        let candidate = candidate?;
        if state_key(&system, &candidate).as_ref() == keys.first() {
            initial_index = Some(index);
            current = Some(candidate);
            break;
        }
    }
    let (Some(initial_state), Some(mut current)) = (initial_index, current) else {
        return Ok(Err(
            "the first TLC state does not match an admitted native initial state",
        ));
    };
    let mut steps = Vec::with_capacity(keys.len().saturating_sub(1));
    for expected in keys.iter().skip(1) {
        let expansion = TransitionSystem::successors(&system, &current)?;
        let next = expansion
            .successors
            .into_iter()
            .find(|(_, post)| state_key(&system, post).as_ref() == Some(expected));
        let Some((transition, post_state)) = next else {
            return Ok(Err("a TLC state pair is not a native transition"));
        };
        let Some((_, post_key)) = state_key_pair(&system, &post_state) else {
            return Ok(Err("a native successor has no state key"));
        };
        steps.push(ModelStep {
            transition,
            post_state: post_key,
            delay: None,
        });
        current = post_state;
    }

    let lasso = keys
        .last()
        .and_then(|last| keys.iter().position(|candidate| candidate == last))
        .filter(|entry| *entry + 1 < keys.len())
        .map(|entry| Lasso {
            entry,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        });
    let Some(subject) = assembled.replay.checked_subject() else {
        return Ok(Err(
            "the export retains its original checked replay subject",
        ));
    };
    let (_, over_type) = node.clause().over();
    let ValueType::Reference(effective) = over_type else {
        return Ok(Err("the temporal clause does not bind a model reference"));
    };
    let Some(type_key) = system.reference_model().type_key(effective.clone()) else {
        return Ok(Err(
            "the temporal clause model type is absent from the checked model",
        ));
    };
    let final_state = &current;
    let candidates = system
        .populations()
        .iter()
        .filter(|population| population.member_types.contains(type_key))
        .filter_map(|population| {
            final_state
                .state()
                .populations
                .get(&population.key)
                .map(|objects| {
                    objects
                        .keys()
                        .map(|key| fsl_eval::model_subject::ModelInstance {
                            population: population.key.clone(),
                            key: key.to_string(),
                        })
                        .collect::<Vec<_>>()
                })
        })
        .flatten()
        .collect::<Vec<_>>();
    if candidates.is_empty() {
        return Ok(Err("the final TLC state has no candidate model binding"));
    }
    let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
        node.identity(),
        node.claim().clone(),
    );
    let Ok(obligation_identity) =
        fsl_package::ObligationIdentity::from_claim_occurrence(&occurrence)
    else {
        return Ok(Err("the temporal clause has no replay obligation identity"));
    };
    let Ok(identifier) = fsl_replay::Identifier::new(node.clause().name().to_owned()) else {
        return Ok(Err("the temporal clause name is not a replay identifier"));
    };
    let Ok(name) = fsl_replay::QualifiedName::new(vec![identifier]) else {
        return Ok(Err("the temporal clause qualified name is invalid"));
    };
    let target = ReplayTarget::state_clause(name);
    let replay_target = match fsl_replay::ReplayTargetMembers::try_from(target) {
        Ok(target) => target,
        Err(_) => return Ok(Err("the selected replay target is internal")),
    };
    let run_limits = fsl_replay::spine::default_accounting(fsl_replay::spine::DEFAULT_WORK_UNITS);
    for over_binding in candidates {
        let payload = TemporalCounterexample {
            initial_state,
            prefix: steps.clone(),
            over_binding: Some(over_binding),
            fairness: node.clause().fairness().to_vec(),
            kind: CounterexampleKind::Formula,
            lasso: lasso.clone(),
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let packet = WitnessPacket {
            obligation_identity: Some(obligation_identity.clone()),
            occurrence_key: Some(occurrence.clone()),
            clause_node: Some(node.identity()),
            replay_target: replay_target.clone(),
            profile_selections: Some(Vec::new()),
            run_limits: Some(run_limits),
            declared_domains: Some(Vec::<DeclaredDomain>::new()),
            backend: Some("tlc-json-trace".to_owned()),
            trace_position: Some(Some(TracePosition::new(
                trace
                    .states
                    .last()
                    .map_or_else(String::new, |state| state.number.to_string()),
            ))),
            source: Some(EnvelopeSource::Input(Vec::new())),
            family_payload: Some(payload),
        };
        let Ok(envelope) =
            WitnessEnvelope::reconstruct(packet, fsl_replay::ReplayLimits::default())
        else {
            continue;
        };
        if matches!(
            fsl_replay::replay_checked_source_model_trace(
                &subject,
                &envelope,
                false,
                system.identity_limits(),
                &assembled.replay.cancel,
            ),
            Ok(fsl_replay::ModelTraceReplayResult {
                settlement: fsl_replay::ModelTraceSettlement::Reproduced { .. },
                ..
            })
        ) {
            return Ok(Ok(()));
        }
    }
    Ok(Err("native replay did not reproduce the TLC violation"))
}

fn state_key(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
) -> Option<fsl_eval::simulation::StateKey> {
    state_key_pair(system, state).map(|(_, key)| key)
}

fn state_key_pair(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
) -> Option<(Vec<u8>, fsl_eval::simulation::StateKey)> {
    system.state_key(state, IdentityLimits::default()).ok()
}

fn trace_snapshot(
    replay: &super::super::ReplayDerivation,
    system: &ModelSystem<'_>,
    state: &tlc::TraceState,
    name_map: &[Value],
) -> Option<Value> {
    let initial = replay.initial.as_ref()?;
    let mut populations = Vec::new();
    let mut consumed = BTreeSet::new();
    for population in system.populations() {
        let mut objects = Vec::new();
        for type_key in &population.member_types {
            let type_node =
                fsl_semantics::model::key::declaring_node_key(type_key, &replay.package_identity)?;
            let type_node = fsl_foundation::node_wire::node_key_to_text(&type_node).ok()?;
            let variable = name_map.iter().find_map(|entry| {
                (entry["node"].as_str() == Some(type_node.as_str()))
                    .then(|| entry["name"].as_str())
                    .flatten()
                    .filter(|name| name.starts_with("v_"))
            })?;
            let encoded_objects = state.variables.get(variable)?.as_object()?;
            let fields = system.reference_model().fields(type_key).ok()??;
            for (key, encoded) in encoded_objects {
                let encoded = encoded.as_object()?;
                let mut snapshot_fields = Map::new();
                for field in &fields {
                    let tla_name = super::super::map::mangle("fld_", &field.name);
                    let raw = encoded.get(&tla_name)?;
                    let value = snapshot_value(
                        raw,
                        &field.value_type,
                        field.optional,
                        &type_node,
                        system,
                        name_map,
                    )?;
                    snapshot_fields.insert(field.name.clone(), value);
                }
                if encoded.len() != snapshot_fields.len() {
                    return None;
                }
                objects.push(json!({"key": key, "type": type_key.node, "fields": snapshot_fields}));
            }
            consumed.insert(variable.to_owned());
        }
        populations.push(json!({
            "population": population.key.node,
            "complete": true,
            "objects": objects,
        }));
    }
    if consumed.len() != state.variables.len()
        || state.variables.keys().any(|name| !consumed.contains(name))
    {
        return None;
    }
    let mut document = initial.document.clone();
    document["identity"] = json!({
        "authority": "fsl-export-evidence",
        "identity": format!("tlc-trace-state-{}", state.number),
    });
    document["populations"] = Value::Array(populations);
    Some(document)
}

pub(super) fn snapshot_value(
    raw: &Value,
    value_type: &ValueType,
    optional: bool,
    owner_node: &str,
    system: &ModelSystem<'_>,
    name_map: &[Value],
) -> Option<Value> {
    match value_type {
        ValueType::Boolean => Some(json!({"boolean": raw.as_bool()?})),
        ValueType::Integer | ValueType::Int(_) => {
            Some(json!({"integer": raw.as_number()?.to_string()}))
        }
        ValueType::Reference(target) => {
            let key = raw.as_str()?;
            if key == "NoParent" && optional {
                return Some(json!({"absent": {}}));
            }
            if key == "NoParent" {
                return None;
            }
            let type_key = system.reference_model().type_key(target.clone())?;
            let populations = system
                .populations()
                .iter()
                .filter(|population| population.member_types.contains(type_key))
                .collect::<Vec<_>>();
            let [population] = populations.as_slice() else {
                return None;
            };
            Some(json!({
                "present": {
                    "reference": {
                        "population": population.key.node,
                        "key": key
                    }
                }
            }))
        }
        ValueType::Enum(shape) => {
            let text = raw.as_str()?;
            let matches = shape
                .variants()
                .filter_map(|variant| {
                    let suffix = format!("_{}", super::super::map::mangle("", variant.case()));
                    name_map.iter().find_map(|entry| {
                        (entry["binding"].as_str() == Some(owner_node)
                            && entry["name"].as_str().is_some_and(|name| {
                                name.starts_with("e_") && name.ends_with(&suffix)
                            }))
                        .then(|| entry["name"].as_str())
                        .flatten()
                        .filter(|name| *name == text)
                        .map(|_| variant)
                    })
                })
                .collect::<Vec<_>>();
            let [variant] = matches.as_slice() else {
                return None;
            };
            let enum_type = fsl_foundation::node_wire::node_key_to_text(variant.owner()).ok()?;
            Some(json!({"variant":{"type":enum_type,"case":variant.case()}}))
        }
        ValueType::Float(float_type) if float_type.width() == IeeeWidth::Binary64 => {
            float_snapshot(raw)
        }
        _ => None,
    }
}

fn float_snapshot(raw: &Value) -> Option<Value> {
    let object = raw.as_object()?;
    match object.get("tag")?.as_str()? {
        "nan" => {
            let bits = object.get("bits")?.as_str()?;
            (bits.len() == 16 && bits.bytes().all(|byte| byte.is_ascii_hexdigit()))
                .then(|| json!({"kind":"float64","bits":bits}))
        }
        "inf" => {
            let sign = object.get("sign")?.as_str()?;
            let bits = match sign {
                "positive" => "7ff0000000000000",
                "negative" => "fff0000000000000",
                _ => return None,
            };
            Some(json!({"kind":"float64","bits":bits}))
        }
        "finite" => {
            let sign = object.get("sign")?.as_str()?;
            let significand = object.get("significand")?.as_u64()?;
            let exponent = object.get("exponent")?.as_i64()?;
            let (exponent_bits, fraction) = if significand == 0 && exponent == -1074 {
                (0, 0)
            } else if (-1074..=-1023).contains(&exponent) && significand < (1_u64 << 52) {
                (0, significand)
            } else {
                let biased = exponent.checked_add(1075)?;
                if !(1..=2046).contains(&biased) || significand < (1_u64 << 52) {
                    return None;
                }
                (u64::try_from(biased).ok()?, significand - (1_u64 << 52))
            };
            if fraction >= (1_u64 << 52) {
                return None;
            }
            let sign_bit = match sign {
                "positive" => 0,
                "negative" => 1_u64 << 63,
                _ => return None,
            };
            let bits = format!("{:016x}", sign_bit | (exponent_bits << 52) | fraction);
            Some(json!({"kind":"float64","bits":bits}))
        }
        _ => None,
    }
}
