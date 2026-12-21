// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1022-AC-18: translate TLC states through the export name map, then
//! require the checked-source replay oracle to reproduce the violation.

use super::tlc;
use super::Assembled;
use filament_exact::{IeeeWidth, ValueType};
use filament_exact::{Identifier, SemanticStop, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::{ExpansionStop, InitialStream, StateKeyError, TransitionSystem};
use fsl_replay::{
    CounterexampleKind, DeclaredDomain, EnvelopeSource, Lasso, ModelStep, ReplayRefusal,
    ReplayTarget, TemporalCounterexample, TracePosition, WitnessEnvelope, WitnessPacket,
};
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};
use std::collections::BTreeSet;

#[cfg(test)]
mod snapshot_tests;

/// Why a decoded TLC trace does not replay as the native violation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub(crate) enum ReplayMismatch {
    /// The source export has no admitted initial observation.
    #[error("the source export has no admitted initial observation")]
    NoInitialObservation,
    /// The checked source package has no matching temporal clause.
    #[error("the checked source package has no matching temporal clause")]
    NoTemporalClause,
    /// A TLC state could not be decoded through the export name map.
    #[error("a TLC state could not be decoded through the export name map")]
    StateNotDecoded,
    /// A decoded TLC state could not be encoded as a native snapshot.
    #[error("a decoded TLC state could not be encoded as a native snapshot")]
    StateNotEncoded,
    /// A decoded TLC state was not admitted as a native snapshot.
    #[error("a decoded TLC state was not admitted as a native snapshot")]
    StateNotAdmitted,
    /// A decoded TLC state could not bind to the checked model.
    #[error("a decoded TLC state could not bind to the checked model")]
    StateNotBound,
    /// A decoded TLC state has no native model state.
    #[error("a decoded TLC state has no native model state")]
    NoModelState,
    /// A decoded TLC state has no canonical native state key.
    #[error("a decoded TLC state has no canonical native state key")]
    NoStateKey,
    /// The first TLC state does not match an admitted native initial state.
    #[error("the first TLC state does not match an admitted native initial state")]
    InitialStateMismatch,
    /// A TLC state pair is not a native transition.
    #[error("a TLC state pair is not a native transition")]
    NotATransition,
    /// A native successor has no state key.
    #[error("a native successor has no state key")]
    NoSuccessorKey,
    /// The export retains its original checked replay subject.
    #[error("the export retains its original checked replay subject")]
    NoReplaySubject,
    /// The temporal clause does not bind a model reference.
    #[error("the temporal clause does not bind a model reference")]
    NotAModelReference,
    /// The temporal clause model type is absent from the checked model.
    #[error("the temporal clause model type is absent from the checked model")]
    AbsentModelType,
    /// The final TLC state has no candidate model binding.
    #[error("the final TLC state has no candidate model binding")]
    NoCandidateBinding,
    /// The temporal clause has no replay obligation identity.
    #[error("the temporal clause has no replay obligation identity")]
    NoObligationIdentity,
    /// The temporal clause name is not a replay identifier.
    #[error("the temporal clause name is not a replay identifier")]
    NotAnIdentifier,
    /// The temporal clause qualified name is invalid.
    #[error("the temporal clause qualified name is invalid")]
    InvalidQualifiedName,
    /// The selected replay target is internal.
    #[error("the selected replay target is internal")]
    InternalTarget,
    /// Native replay did not reproduce the TLC violation.
    #[error("native replay did not reproduce the TLC violation")]
    NotReproduced,
    /// Native state expansion was refused.
    #[error("native state expansion was refused")]
    ExpansionRefused,
}

/// Whether a decoded trace is a legal native path that replays the selected
/// temporal clause as violated. Every mapping or replay failure is a
/// non-reproducing observation.
#[implements("FR-1022-AC-18")]
#[implements("FR-262-AC-14")]
pub(crate) fn reproduces(
    assembled: &Assembled,
    trace: &tlc::Trace,
    obligation: &str,
) -> Result<Result<(), ReplayMismatch>, ExpansionStop> {
    let bounds = assembled.replay.bounds();
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let Some(system) = assembled.replay.model_system(&mut ctx)? else {
        return Ok(Err(ReplayMismatch::NoInitialObservation));
    };
    let checked = assembled.replay.checked.package();
    let Some(node) = checked
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == obligation)
    else {
        return Ok(Err(ReplayMismatch::NoTemporalClause));
    };
    let name_map = assembled.export["name_map"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    let mut keys = Vec::with_capacity(trace.states.len());
    for state in &trace.states {
        let Some(document) = trace_snapshot(&assembled.replay, &system, state, name_map, &ctx)?
        else {
            return Ok(Err(ReplayMismatch::StateNotDecoded));
        };
        let Ok(bytes) = serde_json::to_vec(&document) else {
            return Ok(Err(ReplayMismatch::StateNotEncoded));
        };
        let Ok(supplied) = fsl_replay::spine::SuppliedObservation::from_document(
            &format!("tlc-trace-state-{}", state.number),
            bytes,
        ) else {
            return Ok(Err(ReplayMismatch::StateNotAdmitted));
        };
        let snapshots = fsl_semantics::model::observation::DocumentProvision::from([(
            supplied.reference.clone(),
            supplied.bytes,
        )]);
        let Some(trace_system) =
            assembled
                .replay
                .model_system_for(&supplied.reference, &snapshots, &mut ctx)?
        else {
            return Ok(Err(ReplayMismatch::StateNotBound));
        };
        let Some(state) = trace_system
            .initial_iter()
            .next_with(&mut ctx)
            .transpose()?
        else {
            return Ok(Err(ReplayMismatch::NoModelState));
        };
        let Some(key) = state_key(&trace_system, &state, &ctx)? else {
            return Ok(Err(ReplayMismatch::NoStateKey));
        };
        keys.push(key);
    }

    let mut initial_index = None;
    let mut initials = system.initial_iter();
    let mut index = 0_usize;
    while let Some(candidate) = initials.next_with(&mut ctx) {
        let candidate = candidate?;
        if state_key(&system, &candidate, &ctx)?.as_ref() == keys.first() {
            initial_index = Some(index);
            break;
        }
        index += 1;
    }
    let Some(initial_state) = initial_index else {
        return Ok(Err(ReplayMismatch::InitialStateMismatch));
    };
    let path = replay_path(&system, initial_state, &keys, &mut ctx)?;
    let Some((_, current)) = path else {
        return Ok(Err(ReplayMismatch::NotATransition));
    };
    let lasso_entry = keys
        .last()
        .and_then(|last| keys.iter().position(|candidate| candidate == last))
        .filter(|entry| *entry + 1 < keys.len());
    let Some(subject) = assembled.replay.checked_subject() else {
        return Ok(Err(ReplayMismatch::NoReplaySubject));
    };
    let (_, over_type) = node.clause().over();
    let ValueType::Reference(effective) = over_type else {
        return Ok(Err(ReplayMismatch::NotAModelReference));
    };
    let Some(type_key) = system.reference_model().type_key(effective.clone()) else {
        return Ok(Err(ReplayMismatch::AbsentModelType));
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
        return Ok(Err(ReplayMismatch::NoCandidateBinding));
    }
    let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
        node.identity().clone(),
        node.claim().clone(),
    );
    let Ok(obligation_identity) =
        fsl_package::ObligationIdentity::from_claim_occurrence(&occurrence)
    else {
        return Ok(Err(ReplayMismatch::NoObligationIdentity));
    };
    let identifier = match Identifier::construct(
        node.clause().name().to_owned(),
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(identifier) => identifier,
        Err(Stop::Semantic(SemanticStop::InvalidIdentifier)) => {
            return Ok(Err(ReplayMismatch::NotAnIdentifier));
        }
        Err(stop) => return Err(stop.into()),
    };
    let Ok(name) = fsl_replay::QualifiedName::new(vec![identifier]) else {
        return Ok(Err(ReplayMismatch::InvalidQualifiedName));
    };
    let target = ReplayTarget::state_clause(name);
    let replay_target = match fsl_replay::ReplayTargetMembers::try_from(target) {
        Ok(target) => target,
        Err(_) => return Ok(Err(ReplayMismatch::InternalTarget)),
    };
    let run_limits = fsl_foundation::default_value_limits();
    for over_binding in candidates {
        let path = replay_path(&system, initial_state, &keys, &mut ctx)?;
        let Some((steps, _)) = path else {
            return Ok(Err(ReplayMismatch::NotATransition));
        };
        let payload = TemporalCounterexample {
            initial_state,
            prefix: steps,
            over_binding: Some(over_binding),
            fairness: node.clause().fairness().to_vec(),
            kind: CounterexampleKind::Formula,
            lasso: lasso_entry.map(|entry| Lasso {
                entry,
                terminal_stutter: false,
                terminal_stutter_delay: None,
            }),
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let packet = WitnessPacket {
            obligation_identity: Some(obligation_identity.clone()),
            occurrence_key: Some(occurrence.clone()),
            clause_node: Some(node.identity().clone()),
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
        let envelope = match WitnessEnvelope::reconstruct(
            packet,
            fsl_replay::ReplayLimits::default(),
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok(envelope) => envelope,
            Err(fsl_replay::WitnessRefusal::Stopped(stop)) => return Err(stop.into()),
            Err(_) => continue,
        };
        match fsl_replay::replay_checked_source_model_trace(
            &subject,
            &envelope,
            false,
            system.identity_limits(),
            &mut ctx,
        ) {
            Ok(result)
                if matches!(
                    result.settlement(),
                    fsl_replay::ModelTraceObservation::Reproduced { .. }
                ) =>
            {
                return Ok(Ok(()));
            }
            Err(ReplayRefusal::NativeExpansion(stop)) => return Err(stop),
            Err(ReplayRefusal::ValueMaterialization(stop)) => return Err(stop.into()),
            Ok(_) | Err(_) => {}
        }
    }
    Ok(Err(ReplayMismatch::NotReproduced))
}

fn state_key(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    ctx: &EvalContext<'_>,
) -> Result<Option<fsl_eval::simulation::StateKey>, ExpansionStop> {
    Ok(state_key_pair(system, state, ctx)?.map(|(_, key)| key))
}

/// The state's canonical bytes and key. A state with no canonical encoding
/// has none; a stop of the route is carried as the stop it is.
fn state_key_pair(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    ctx: &EvalContext<'_>,
) -> Result<Option<(Vec<u8>, fsl_eval::simulation::StateKey)>, ExpansionStop> {
    match system.state_key(state, IdentityLimits::default(), ctx) {
        Ok(pair) => Ok(Some(pair)),
        Err(StateKeyError::Stopped(stop)) => Err(stop.into()),
        Err(StateKeyError::Encoding(_)) => Ok(None),
    }
}

/// Rebuild the native witness path from its admitted state keys. Model steps
/// are intentionally not cloneable, so each candidate binding receives a
/// freshly replayed sequence of transitions.
fn replay_path(
    system: &ModelSystem<'_>,
    initial_index: usize,
    keys: &[fsl_eval::simulation::StateKey],
    ctx: &mut EvalContext<'_>,
) -> Result<Option<(Vec<ModelStep>, ModelSimState)>, ExpansionStop> {
    let mut initials = system.initial_iter();
    let mut current = None;
    let mut index = 0_usize;
    while let Some(candidate) = initials.next_with(ctx) {
        let candidate = candidate?;
        if index == initial_index {
            current = Some(candidate);
            break;
        }
        index += 1;
    }
    let Some(mut current) = current else {
        return Ok(None);
    };
    let mut steps = Vec::with_capacity(keys.len().saturating_sub(1));
    for expected in keys.iter().skip(1) {
        let expansion = TransitionSystem::successors(system, &current, ctx)?;
        let next = expansion
            .successors
            .into_iter()
            .find_map(|(transition, post)| match state_key(system, &post, ctx) {
                Ok(Some(key)) if &key == expected => Some(Ok((transition, post))),
                Ok(_) => None,
                Err(stop) => Some(Err(stop)),
            })
            .transpose()?;
        let Some((transition, post_state)) = next else {
            return Ok(None);
        };
        let Some((_, post_key)) = state_key_pair(system, &post_state, ctx)? else {
            return Ok(None);
        };
        steps.push(ModelStep {
            transition,
            post_state: post_key,
            delay: None,
        });
        current = post_state;
    }
    Ok(Some((steps, current)))
}

/// `None` when the decoded state has no native snapshot; a stop of the route
/// is carried as the stop it is.
fn trace_snapshot(
    replay: &super::ReplayDerivation,
    system: &ModelSystem<'_>,
    state: &tlc::TraceState,
    name_map: &[Value],
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, ExpansionStop> {
    macro_rules! some {
        ($value:expr) => {
            match $value {
                Some(value) => value,
                None => return Ok(None),
            }
        };
    }
    let initial = some!(replay.initial.as_ref());
    let mut populations = Vec::new();
    let mut consumed = BTreeSet::new();
    for population in system.populations() {
        let mut objects = Vec::new();
        for type_key in &population.member_types {
            let type_node = match fsl_semantics::model::key::declaring_node_key(
                type_key,
                &replay.package_identity,
                ctx.bounds(),
                ctx.builder(),
            ) {
                Ok(Some(key)) => key,
                Ok(None) => return Ok(None),
                Err(stop) => return Err(stop.into()),
            };
            let type_node = match fsl_foundation::node_wire::node_key_to_text(
                &type_node,
                ctx.bounds(),
                ctx.builder(),
            ) {
                Ok(text) => text,
                Err(stop) => return Err(stop.into()),
            };
            let variable = some!(name_map.iter().find_map(|entry| {
                (entry["node"].as_str() == Some(type_node.as_str()))
                    .then(|| entry["name"].as_str())
                    .flatten()
                    .filter(|name| name.starts_with("v_"))
            }));
            let encoded_objects = some!(some!(state.variables.get(variable)).as_object());
            let fields =
                match system
                    .reference_model()
                    .fields(type_key, ctx.bounds(), ctx.builder())
                {
                    Ok(Some(fields)) => fields,
                    Ok(None) => return Ok(None),
                    Err(fsl_semantics::model::observation::AdmissionFailure::Stopped(stop)) => {
                        return Err(stop.into());
                    }
                    Err(_) => return Ok(None),
                };
            for (key, encoded) in encoded_objects {
                let encoded = some!(encoded.as_object());
                let mut snapshot_fields = Map::new();
                for field in &fields {
                    let tla_name = crate::mangle("fld_", &field.name);
                    let raw = some!(encoded.get(&tla_name));
                    let value = some!(snapshot_value(
                        raw,
                        &field.value_type,
                        field.optional,
                        system,
                        name_map,
                        ctx
                    )?);
                    snapshot_fields.insert(field.name.clone(), value);
                }
                if encoded.len() != snapshot_fields.len() {
                    return Ok(None);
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
        return Ok(None);
    }
    let mut document = initial.document.clone();
    document["identity"] = json!({
        "authority": "fsl-export-evidence",
        "identity": format!("tlc-trace-state-{}", state.number),
    });
    document["populations"] = Value::Array(populations);
    Ok(Some(document))
}

/// Decode a TLC value according to the checked source value type and export
/// name map, preserving optional and bounded-field admission.
#[implements("FR-1022-AC-18")]
fn snapshot_value(
    raw: &Value,
    value_type: &ValueType,
    optional: bool,
    system: &ModelSystem<'_>,
    name_map: &[Value],
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, ExpansionStop> {
    match value_type {
        ValueType::Boolean => Ok(raw.as_bool().map(|value| json!({"boolean": value}))),
        ValueType::Integer | ValueType::Int(_) => {
            Ok(raw
                .as_number()
                .map(|value| json!({"integer": value.to_string()})))
        }
        ValueType::Reference(target) => {
            let Some(key) = raw.as_str() else { return Ok(None) };
            if key == "NoParent" && optional {
                return Ok(Some(json!({"absent": {}})));
            }
            if key == "NoParent" {
                return Ok(None);
            }
            let Some(type_key) = system.reference_model().type_key(target.clone()) else {
                return Ok(None);
            };
            let populations = system
                .populations()
                .iter()
                .filter(|population| population.member_types.contains(type_key))
                .collect::<Vec<_>>();
            let [population] = populations.as_slice() else {
                return Ok(None);
            };
            Ok(Some(json!({
                "present": {
                    "reference": {
                        "population": population.key.node,
                        "key": key
                    }
                }
            })))
        }
        ValueType::Enum(shape) => {
            let Some(text) = raw.as_str() else { return Ok(None) };
            let mut selected = None;
            for variant in shape.variants() {
                let token = crate::lower::enum_member_name(variant.case());
                if text != token {
                    continue;
                }
                let owner = match fsl_foundation::node_wire::node_key_to_text(
                    variant.owner(),
                    ctx.bounds(),
                    ctx.builder(),
                ) {
                    Ok(owner) => owner,
                    Err(stop) => return Err(stop.into()),
                };
                let matches = name_map
                    .iter()
                    .filter(|entry| {
                        entry["name"].as_str() == Some(token.as_str())
                            && entry["binding"].as_str() == Some(owner.as_str())
                    })
                    .count();
                if matches == 1 {
                    if selected.is_some() {
                        return Ok(None);
                    }
                    selected = Some(variant);
                }
            }
            let Some(variant) = selected else { return Ok(None) };
            let mut owner_path = variant.owner().view().path();
            let (
                Some(filament_exact::PathSegmentView::Text("model")),
                Some(filament_exact::PathSegmentView::Text("variant_type")),
                Some(filament_exact::PathSegmentView::Text(enum_type)),
                None,
            ) = (
                owner_path.next(),
                owner_path.next(),
                owner_path.next(),
                owner_path.next(),
            )
            else {
                return Ok(None);
            };
            Ok(Some(json!({"variant":{"type":enum_type,"case":variant.case()}})))
        }
        ValueType::Float(float_type) if float_type.width() == IeeeWidth::Binary64 => {
            Ok(float_snapshot(raw))
        }
        _ => Ok(None),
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
