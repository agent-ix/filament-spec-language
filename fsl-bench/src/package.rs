// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixed timed-model inputs for package emit, package read and replay/request.
//!
//! Each model document describes one object type, with one clock field, one
//! integer value field and one operation. The corresponding source unit has
//! one time declaration, a timed pre/post transition, and one temporal claim
//! per selected model.

use crate::world::{Model, Operation};
use filament_exact::NodeKey;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use std::path::Path;

/// A package fixture prepared once and reused by the package axes.
pub struct Fixture {
    /// The emission budget used to prepare this fixture.
    pub emission_limits: fsl_package::EmitLimits,
    /// The selected, checked source unit.
    pub checked: fsl_replay::spine::CheckedUnit,
    /// The admitted model documents used by package read.
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
    /// The checked package's current wire emission.
    pub emission: std::sync::Arc<fsl_package::Emission>,
    /// Raw domain-package documents provisioned to replay requests.
    pub documents: Vec<Vec<u8>>,
    /// The checked temporal clock selections used by package emission and replay.
    pub temporal_selections: Vec<fsl_package_base::TemporalClockSelection>,
}

/// Admit the original fixture emission without constructing its evaluation view.
#[implements("NFR-160-AC-4")]
pub fn strict_read(fixture: &Fixture) -> Result<fsl_package::AdmittedPackageRead<'_>, String> {
    fsl_package::read_evaluation_emission_under(
        fixture.checked.package(),
        &fixture.emission,
        fsl_semantics::library::LibraryName::new("package").expect("benchmark library identity"),
        &fixture.packages,
        read_limits(),
        fsl_package::EmitLimits::new(1 << 32),
        fsl_package::SourceWitnessSupplier::new(&fixture.emission),
        &filament_exact::Cancel::new(),
    )
    .map_err(|error| format!("strict package read: {error:?}"))
}

/// Execute positional observed replay after request decoding.
#[implements("NFR-160-AC-4")]
pub fn execute_observed_replay(
    decoded: fsl_replay::ReplayRequest,
    fixture: &Fixture,
    limits: fsl_replay::ReplayLimits,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let bounds = crate::route::bounds(decoded.value_limits());
    let mut context = crate::route::root(&bounds);
    let storage = crate::route::builder();
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    fsl_replay::replay(fsl_replay::ReplayJob {
        route: fsl_replay::ReplayRoute::Source {
            temporal_selections,
        },
        ..fsl_replay::ReplayJob::new(
            Ok(decoded),
            &fixture.packages,
            limits,
            &mut context,
            &mut output_owner,
            &storage,
        )
    })
}

/// Measure the private worker envelope over the function replay fixture.
/// The shipped checked-package bytes remain independently identifiable.
#[implements("NFR-160-AC-4")]
pub fn worker_transport_round_trip(
    path: &Path,
    request: &fsl_replay::ReplayRequestWire,
) -> Result<(fsl_replay::ReplayRequestWire, u64), String> {
    write_replay_probe_artifact(path, request)?;
    let rebuilt = read_replay_probe_artifact(path)?;
    if rebuilt.package.bytes() != request.package.bytes()
        || rebuilt.documents != request.documents
        || rebuilt.observation != request.observation
    {
        return Err("worker transport changed replay evidence".to_owned());
    }
    let envelope_bytes = std::fs::metadata(path)
        .map_err(|err| format!("worker envelope size: {err}"))?
        .len();
    Ok((rebuilt, envelope_bytes))
}

/// Build generous caller limits for the checked package emission fixture.
/// The consuming-use allowance grows with M so large scaling points remain
/// admitted without changing production defaults.
#[implements("NFR-141-AC-1")]
pub fn emit_limits(count: usize) -> fsl_package::EmitLimits {
    let count = u64::try_from(count).unwrap_or(u64::MAX);
    let scaled_use_limit = count.saturating_mul(40_000);
    let use_limit = scaled_use_limit
        .max(fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_WORK_UNITS)
        .max(fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_STORAGE);
    fsl_package::EmitLimits::new(1 << 32).with_use_location_limits(use_limit, use_limit)
}

/// Caller allowance for one selected overlap fixture.
#[implements("NFR-160-AC-1")]
pub fn overlap_emit_limits(count: usize, source_bytes: usize) -> fsl_package::EmitLimits {
    let count = u64::try_from(count).unwrap_or(u64::MAX);
    let per_model = count.saturating_mul(100_000);
    let use_limit = per_model
        .saturating_add(
            u64::try_from(source_bytes)
                .unwrap_or(u64::MAX)
                .saturating_add(count)
                .saturating_add(256)
                .saturating_add(1),
        )
        .max(fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_WORK_UNITS)
        .max(fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_STORAGE);
    fsl_package::EmitLimits::new(1 << 32).with_use_location_limits(use_limit, use_limit)
}

/// Compile one timed-model workload and prepare its read input.
#[implements("NFR-141-AC-1")]
pub fn fixture(count: usize) -> Result<Fixture, String> {
    fixture_from_source(count, source(count))
}

/// Compile the matched timed-package input with the deep sum and let controls.
#[implements("NFR-160-AC-1")]
pub fn fixture_with_workload(
    count: usize,
    sum_additions: usize,
    let_bindings: usize,
) -> Result<Fixture, String> {
    let unit = source_with_workload(count, sum_additions, let_bindings);
    let limits = overlap_emit_limits(count, unit.len());
    fixture_from_source_with_emit_limits(count, unit, limits)
}

fn fixture_from_source(count: usize, unit: String) -> Result<Fixture, String> {
    fixture_from_source_with_emit_limits(count, unit, emit_limits(count))
}

fn fixture_from_source_with_emit_limits(
    count: usize,
    unit: String,
    emission_limits: fsl_package::EmitLimits,
) -> Result<Fixture, String> {
    let models = models(count);
    let documents: Vec<Vec<u8>> = models.iter().map(Model::document).collect();
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let storage = crate::route::builder();
    let input =
        fsl_model_intake::package_input(documents.iter().map(Vec::as_slice), &bounds, &storage)
            .map_err(|error| format!("model package admission: {error:?}"))?;
    let identity = fsl_foundation::SourceIdentity::new("bench", "package");
    let cancel = filament_exact::Cancel::new();
    let mut limits = fsl_replay::spine::SpineLimits::default();
    limits.source = limits
        .source
        .with_tokens(source_token_limit(unit.len()))
        .with_nodes(source_node_limit(unit.len()));
    let parsed = fsl_replay::spine::parse(
        &fsl_replay::spine::ParseRequest {
            source: &identity,
            path: "package.native",
            bytes: unit.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .map_err(|error| format!("source parse: {error:?}"))?
    .into_value();
    let selected = fsl_replay::spine::select(&parsed, &input, limits.model, &bounds, &storage)
        .map_err(|error| format!("model selection: {error:?}"))?
        .into_value();
    let checked = fsl_replay::spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "package".to_owned(),
            &selected,
            &fsl_replay::spine::DependencyInput::default(),
            limits,
            &bounds,
            &storage,
        ),
    )
    .map_err(|error| format!("source check: {error:?}"))?
    .into_value();
    let checked_package = checked.package();
    let clocks = fsl_replay::RequestClocks::default();
    let temporal_selections =
        fsl_replay_engine::spine::request_package_selections(&clocks, &checked, &[&parsed])
            .map_err(|error| format!("package temporal clock selection: {error:?}"))?;
    let mut emission_owner = fsl_package::UseEmissionBudget::new(emission_limits, &cancel);
    let emission = fsl_package::source_emission_operation(checked_package, &mut emission_owner)
        .and_then(|mut operation| {
            operation.emit(
                &fsl_package::EmitRequest::new(emission_limits)
                    .selections(&temporal_selections)
                    .regions(&|location| checked_package.checker_record().region(location)),
            )
        })
        .map_err(|error| format!("package emission: {error:?}"))?;
    Ok(Fixture {
        emission_limits,
        checked,
        packages: input,
        emission,
        documents,
        temporal_selections,
    })
}

/// The workload sizes required for package and replay measurements.
pub const MODEL_COUNTS: [usize; 3] = [1, 10, 100];

/// The emission scaling points used to measure timed-model package emission.
pub const EMIT_MODEL_COUNTS: [usize; 6] = [1, 10, 100, 250, 500, 1_000];

/// The matched TC-3321 endpoint fixtures used for owner overlap comparison.
pub const OVERLAP_WORKLOADS: [(usize, usize, usize); 2] =
    [(10, 2_500, 2_500), (500, 10_000, 5_000)];

/// Source-token allowance for the checked package benchmark fixture.
#[implements("NFR-160-AC-1")]
pub fn source_token_limit(source_bytes: usize) -> usize {
    let default = fsl_replay::spine::SpineLimits::default().source.tokens;
    source_bytes.saturating_add(1).max(default)
}

/// Source-node allowance for the checked package benchmark fixture.
#[implements("NFR-160-AC-1")]
pub fn source_node_limit(source_bytes: usize) -> usize {
    let default = fsl_replay::spine::SpineLimits::default().source.nodes;
    source_bytes.saturating_add(1).max(default)
}

/// Whether a package overlap command selects one validated TC-3321 fixture.
#[must_use]
#[implements("NFR-160-AC-1")]
pub fn is_overlap_workload(count: usize, sum_additions: usize, let_bindings: usize) -> bool {
    OVERLAP_WORKLOADS.contains(&(count, sum_additions, let_bindings))
}

/// Adapt the replay request's domain-package documents into FSL's neutral input.
pub fn packages_for_request(
    request: &fsl_replay::ReplayRequestWire,
) -> Result<fsl_semantics::model::intake::ModelPackageInput, String> {
    let bounds = crate::route::bounds(request.value_limits);
    let storage = crate::route::builder();
    fsl_model_intake::package_input_from_documents(
        request.documents.iter().map(Vec::as_slice),
        &bounds,
        &storage,
    )
    .map_err(|error| format!("model package intake: {error:?}"))
}

/// Strict-read limits shared by the timed package/read axis and its probes:
/// Fixed headroom for the largest timed fixture, independent of product defaults.
#[must_use]
#[implements("NFR-141-AC-2")]
pub fn read_limits() -> fsl_package::V2ReadLimits {
    fsl_package::V2ReadLimits::bounded(1 << 30)
        .with_read_storage_bytes(1 << 30)
        .with_artifact_bytes(1 << 27)
        .with_nodes(1 << 20)
        .with_edges(1 << 22)
        .with_occurrences(1 << 22)
}

#[implements("NFR-141-AC-3")]
fn replay_stage_limits() -> std::collections::BTreeMap<String, u64> {
    use fsl_foundation::{Setting, SettingLimits};
    read_limits()
        .bounds()
        .into_iter()
        .chain([
            (Setting::S1Nodes, 1 << 20),
            (Setting::S1Tokens, 1 << 20),
            (Setting::EmitOutputBytes, 1 << 27),
            (Setting::EmitUseLocationSteps, 1 << 30),
            (Setting::EmitUseLocationStorage, 1 << 30),
        ])
        .map(|(setting, limit)| (setting.name().to_owned(), limit))
        .collect()
}

/// Build the checked-domain inputs for one workload size.
///
/// # Panics
/// Panics only if `count` is zero, since a package axis requires a model.
pub fn models(count: usize) -> Vec<Model> {
    assert!(count > 0, "a package workload has at least one model");
    (0..count)
        .map(|index| Model {
            package: format!("bench/timed{index}"),
            object: format!("Clocked{index}"),
            population: "clocked".to_owned(),
            symmetric: false,
            integers: Vec::new(),
            fields: vec![
                ("clock".to_owned(), "ix://filament/native/Clock".to_owned()),
                (
                    "value".to_owned(),
                    "ix://filament/native/Integer".to_owned(),
                ),
            ],
            operations: vec![Operation {
                name: "step".to_owned(),
                parameters: Vec::new(),
                modifies: vec!["clock".to_owned(), "value".to_owned()],
            }],
            profiles: String::new(),
            body: String::new(),
            objects: Vec::new(),
            unrelated: 0,
        })
        .collect()
}

/// Generate the source unit that times every selected model and gives it a
/// single transition and temporal claim.
pub fn source(count: usize) -> String {
    assert!(count > 0, "a package workload has at least one model");
    let mut source = String::from(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile q = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         profile tt = \"filament.temporal.timed/v1\";\n",
    );
    for index in 0..count {
        source.push_str(&format!("model M{index} = \"bench/timed{index}\";\n"));
    }
    source.push_str("dimension Time;\nunit ms : Time = rational(1, 1);\n");
    for index in 0..count {
        source.push_str(&format!("time M{index} dense unit ms;\n"));
    }
    for index in 0..count {
        source.push_str(&format!(
            "pre Ready{index} using v on M{index}::Clocked{index}::step {{ self.value >= 0 }}\n\
             post Advanced{index} using v on M{index}::Clocked{index}::step {{ self.value = pre(self.value) + 1 }}\n\
             temporal Claim{index} using tt over (m: M{index}::Clocked{index}) clock \"model-time\" on origin {{ eventually holds(m.value >= 0) }}\n"
        ));
    }
    source.push_str("function replay_probe using q(x: Integer): Boolean pure { x >= 0 }\n");
    source
}

/// Add one deep sum and one nested-let chain to the matched timed source.
pub fn source_with_workload(count: usize, sum_additions: usize, let_bindings: usize) -> String {
    let mut source = source(count);
    let replay_probe = source
        .rfind("function replay_probe ")
        .expect("base package source has its replay probe");
    source.truncate(replay_probe);
    let sum = std::iter::repeat_n("x", sum_additions.saturating_add(1))
        .collect::<Vec<_>>()
        .join(" + ");
    source.push_str(&format!(
        "function deep_sum using q(x: Integer): Integer pure {{ {sum} }}\n"
    ));
    let mut body = String::new();
    let mut value = "x".to_owned();
    for index in 0..let_bindings {
        let name = format!("v{index}");
        body.push_str(&format!("let {name}: Integer = {value} in "));
        value = name;
    }
    source.push_str(&format!(
        "function replay_probe using q(x: Integer): Boolean pure {{ deep_sum({body}{value}) >= 0 }}\n"
    ));
    source
}

/// Build a separate positional observed-replay control package. Its extra
/// infinite-trace clause never enters the TC-3321 measured package source.
#[implements("NFR-160-AC-1")]
pub fn observed_temporal_control_fixture(
    count: usize,
    sum_additions: usize,
    let_bindings: usize,
) -> Result<(Fixture, String), String> {
    let mut unit = source_with_workload(count, sum_additions, let_bindings);
    let model = unit
        .find("model M0 ")
        .ok_or_else(|| "control source has no model declaration".to_owned())?;
    unit.insert_str(
        model,
        "profile ti = \"filament.temporal.infinite-trace/v1\";\n",
    );
    let deep_sum = unit
        .find("function deep_sum ")
        .ok_or_else(|| "control source has no deep-sum declaration".to_owned())?;
    unit.insert_str(
        deep_sum,
        "temporal ObservedClaim using ti over (m: M0::Clocked0) clock \"model-time\" on origin { always holds(m.value >= 0) }\n",
    );
    let limits = overlap_emit_limits(count, unit.len());
    let fixture = fixture_from_source_with_emit_limits(count, unit.clone(), limits)?;
    Ok((fixture, unit))
}

/// The explicit invocation document identity selected by the replay probe
/// fixture. Callers pass it into [`replay_request`]; it is not derived from
/// the source unit's two-label identity.
pub fn invocation_reference() -> filament_semantic_value::value_path::InvocationDocumentRef {
    filament_semantic_value::value_path::InvocationDocumentRef {
        authority: "bench".to_owned(),
        identity: "ix://bench/package/replay-invocation".to_owned(),
        revision_namespace: "fixture".to_owned(),
        revision: "replay-probe-v1".to_owned(),
    }
}

/// Select a pre-state independently of the invocation and provision both
/// source documents for the timed function replay.
#[implements("NFR-141-AC-3", "FSpec-FR-207-AC-14")]
pub fn timed_replay_request(
    fixture: &Fixture,
    unit: &str,
    invocation: &filament_semantic_value::value_path::InvocationDocumentRef,
) -> Result<fsl_replay::ReplayRequestWire, String> {
    let mut request = replay_request(fixture, unit, invocation)?;
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "bench".to_owned(),
        identity: "ix://bench/package/pre".to_owned(),
    };
    let pre = serde_json::json!({
        "authority": observation.authority, "identity": observation.identity
    });
    for document in [
        serde_json::json!({
            "format": "filament.state.invocation/v1",
            "identity": {"authority": invocation.authority, "identity": invocation.identity},
            "context": "ix://bench/package/Context", "operation": "run",
            "self": {"population": "ix://bench/package/items", "key": "item"},
            "pre": {"identity": pre},
            "post": {"identity": {"authority": "bench", "identity": "ix://bench/package/post"}},
            "parameters": {}, "result": null, "created": [], "deleted": []
        }),
        serde_json::json!({
            "format": "filament.state.snapshot/v1", "identity": pre, "observation": "pre",
            "anchor": {"kind": "initialization", "name": "start"}, "populations": []
        }),
    ] {
        request
            .documents
            .push(serde_json::to_vec(&document).map_err(|e| e.to_string())?);
    }
    request.observation = Some(observation);
    Ok(request)
}

/// Build an observed positional-temporal replay request for the end-to-end
/// control paired with the timestamped ClauseRun phase.
#[implements("NFR-160-AC-1")]
pub fn observed_temporal_replay_request(
    fixture: &Fixture,
    unit: &str,
) -> Result<
    (
        fsl_replay::ReplayRequestWire,
        Vec<fsl_package_base::TemporalClockSelection>,
    ),
    String,
> {
    use fsl_replay::{
        EnvelopeSource, ObservedTemporalCounterexample, ReplayOverBinding, ReplaySource,
        ReplayTarget, Witness, WitnessEnvelope, WitnessPacket,
    };
    use fsl_replay_spine::spine::{TemporalVerdict, TraceInput};

    let request_seed = replay_request(fixture, unit, &invocation_reference())?;
    let bounds = crate::route::bounds(request_seed.value_limits);
    let storage = crate::route::builder();
    let name = fsl_replay::QualifiedName::unqualified("ObservedClaim", &bounds, &storage)
        .map_err(|error| format!("temporal claim name: {error:?}"))?;
    let clause = fixture
        .checked
        .package()
        .checked()
        .temporal_clauses()
        .iter()
        .find(|clause| clause.clause().name() == "ObservedClaim")
        .ok_or_else(|| "temporal fixture has no ObservedClaim clause".to_owned())?;
    let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
        clause.identity().clone(),
        clause.claim().clone(),
    );
    let target = ReplayTarget::state_clause(name.clone());
    let target_members = target
        .try_into()
        .map_err(|error| format!("temporal target members: {error:?}"))?;
    let package_document = fixture
        .packages
        .values()
        .next()
        .ok_or_else(|| "temporal fixture has no model package".to_owned())?;
    let package_identity = package_document
        .tree()
        .pointer("/package/identity")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| "temporal model package identity is missing".to_owned())?;
    let population = format!("ix://{package_identity}/clocked");
    let type_identity = format!("ix://{package_identity}/Clocked0");
    let snapshots = (0..2)
        .map(|index| {
            let reference = fsl_replay::DocumentRef {
                authority: "bench".to_owned(),
                identity: format!("ix://bench/package/temporal-{index}"),
            };
            let bytes = serde_json::json!({
                "format": "filament.state.snapshot/v1",
                "identity": {"authority": reference.authority, "identity": reference.identity},
                "observation": "current",
                "anchor": {"kind": "initialization", "name": "start"},
                "model": {"identity": package_identity},
                "populations": [{
                    "population": population,
                    "complete": true,
                    "objects": [{
                        "key": "item",
                        "type": type_identity,
                        "fields": {
                            "value": {"integer": "-1"}
                        }
                    }]
                }]
            });
            serde_json::to_vec(&bytes)
                .map(|bytes| (reference, bytes))
                .map_err(|error| format!("serialize temporal snapshot: {error}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let population_key = fsl_semantics::model::key::PopulationKey::decode(population);
    let over = ReplayOverBinding {
        population: population_key,
        key: "item".to_owned(),
    };
    let temporal_target = fsl_replay::RequestTargetWire::state_clause_over(name, over);
    let trace = TraceInput::Finite(
        snapshots
            .iter()
            .map(|(reference, _)| reference.clone())
            .collect(),
    );
    let payload = fsl_replay_engine::observed_counterexample::with_observed_counterexample(
        clause.clause(),
        &trace,
        Some(&TemporalVerdict::Violated { at: 0 }),
        None,
    )
    .map_err(|error| format!("construct temporal counterexample: {error:?}"))?
    .ok_or_else(|| "temporal fixture did not produce a counterexample".to_owned())?;
    let packet = WitnessPacket::<ObservedTemporalCounterexample> {
        obligation_identity: Some(
            fsl_package::ObligationIdentity::from_claim_occurrence(&occurrence)
                .map_err(|error| format!("temporal obligation identity: {error}"))?,
        ),
        occurrence_key: Some(occurrence.clone()),
        clause_node: Some(clause.identity().clone()),
        replay_target: target_members,
        profile_selections: Some(Vec::new()),
        run_limits: Some(request_seed.value_limits),
        declared_domains: Some(Vec::new()),
        backend: Some("fsl-bench".to_owned()),
        trace_position: Some(Some(fsl_replay::TracePosition::new("0".to_owned()))),
        source: Some(EnvelopeSource::Witness(
            Witness::parse("<<<assertion|fsl-bench|temporal|>>>")
                .map_err(|error| format!("temporal witness transcript: {error:?}"))?,
        )),
        family_payload: Some(payload),
    };
    let envelope = WitnessEnvelope::reconstruct(
        packet,
        fsl_replay::ReplayLimits::default(),
        &bounds,
        &storage,
    )
    .map_err(|error| format!("reconstruct temporal witness envelope: {error:?}"))?;
    let mut request = request_seed;
    request.replay_target = temporal_target;
    request.source = std::sync::Arc::new(ReplaySource::ObservedTemporal(Box::new(envelope)));
    request.obligation_identity =
        fsl_package::ObligationIdentity::from_claim_occurrence(&occurrence)
            .map_err(|error| format!("temporal request obligation identity: {error}"))?;
    request.invocation = None;
    request.source_invocation = None;
    request
        .documents
        .extend(snapshots.into_iter().map(|(_, bytes)| bytes));
    Ok((request, fixture.temporal_selections.clone()))
}

/// The input fixture evaluates replay_probe(1). An admitted replay can
/// still return an incomplete or stopped result.
#[implements("NFR-141-AC-3")]
pub fn replay_completed(result: &fsl_replay::ReplayResult) -> bool {
    matches!(result, fsl_replay::ReplayResult::Input(input)
        if input.category() == filament_semantic_value::catalog::Category::Success
            && matches!(input.value(), Some(fsl_replay::EvaluatedValue::Boolean(true)))
            && input.stop().is_none() && input.pre_call_limit().is_none())
}

/// Whether an observed temporal replay reproduced its positional witness.
#[implements("NFR-160-AC-1")]
pub fn observed_temporal_replay_completed(result: &fsl_replay::ReplayResult) -> bool {
    matches!(result, fsl_replay::ReplayResult::ObservedTemporal(result)
        if result.settlement() == fsl_replay::ObservedTemporalSettlement::ReproducedWithEvaluatedWitness
            && result.stop().is_none())
}

/// Construct the negative control without a selected source observation.
#[implements("NFR-141-AC-3")]
pub fn replay_request(
    fixture: &Fixture,
    unit: &str,
    invocation: &filament_semantic_value::value_path::InvocationDocumentRef,
) -> Result<fsl_replay::ReplayRequestWire, String> {
    if !invocation.is_named() {
        return Err("replay probe invocation reference is incomplete".to_owned());
    }
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let storage = crate::route::builder();
    let name = fsl_replay::QualifiedName::unqualified("replay_probe", &bounds, &storage)
        .map_err(|error| format!("qualified function name: {error:?}"))?;
    let route_exec = fsl_foundation::exec::Exec::route_root(
        &bounds,
        fsl_foundation::exec::StorageOwner::new(storage.clone(), "storage.builder_bytes"),
    );
    let site = fsl_replay_spine::spine::call_site::locate_in_checked(
        &fixture.checked,
        "package",
        &name,
        &route_exec,
    )
    .map_err(|error| format!("replay call site: {error:?}"))?;
    let limits = fsl_replay::ReplayLimits::default().with_input_bytes(1 << 30);
    let package =
        fsl_replay::ReplayPackage::read_emitted(fixture.emission.package(), limits.input_bytes)
            .map_err(|error| format!("replay package: {error:?}"))?;
    Ok(fsl_replay::ReplayRequestWire {
        package,
        profile_selections: Vec::new(),
        dependencies: Vec::new(),
        replay_target: fsl_replay::RequestTargetWire::function(name, site.declaration.clone()),
        source: std::sync::Arc::new(fsl_replay::ReplaySource::Input(vec![
            fsl_replay::CanonicalAssignment {
                parameter: site.parameters[0].1.clone(),
                value: fsl_replay::WitnessValue::Integer(1),
            },
        ])),
        invocation: Some(invocation.clone()),
        // The benchmark's Input source carries no independently selected
        // observation metadata, so invocation labels cannot populate it.
        observation: None,
        source_invocation: Some(invocation.clone()),
        certificate: None,
        obligation_identity: site.obligation_identity().clone(),
        backend: "fsl-bench".to_owned(),
        state_environment: fsl_replay::StateEnvironment::new(Vec::new()),
        value_limits: crate::world::AMPLE,
        stage_limits: replay_stage_limits(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![(
            "bench".to_owned(),
            "package".to_owned(),
            unit.as_bytes().to_vec(),
        )],
        documents: fixture.documents.clone(),
    })
}

/// Write the replay-only portion of a prepared request for a fresh RSS worker.
///
/// The fixture-preparation process owns checked-package compilation and
/// emission. The replay worker reads this artifact and reconstructs only the
/// already prepared request values before timing replay.
pub fn write_replay_probe_artifact(
    path: &Path,
    request: &fsl_replay::ReplayRequestWire,
) -> Result<(), String> {
    let bounds = crate::route::bounds(request.value_limits);
    let storage = crate::route::builder();
    let function = request
        .replay_target
        .members
        .function
        .as_ref()
        .ok_or_else(|| "prepared replay request has no function target".to_owned())?;
    let occurrence = request
        .replay_target
        .occurrence_key
        .as_ref()
        .ok_or_else(|| "prepared replay request has no occurrence key".to_owned())?;
    let assignment = match request.source.as_ref() {
        fsl_replay::ReplaySource::Input(assignments) => assignments
            .first()
            .ok_or_else(|| "prepared replay request has no input assignment".to_owned())?,
        _ => return Err("prepared replay request source is not input".to_owned()),
    };
    if !matches!(&assignment.value, fsl_replay::WitnessValue::Integer(1)) {
        return Err("prepared replay input value differs from the probe fixture".to_owned());
    }
    let (authority, identity, source_document) = request
        .byte_provision
        .first()
        .ok_or_else(|| "prepared replay request has no source document".to_owned())?;
    let artifact = ReplayProbeArtifact {
        package_bytes: request.package.bytes(),
        function: function
            .segments()
            .iter()
            .map(|segment| segment.as_str().to_owned())
            .collect(),
        occurrence: OccurrenceParts {
            node: NodeKeyParts::from_key(occurrence.node(), &bounds, &storage)
                .map_err(|stop| format!("copy replay occurrence node: {stop:?}"))?,
            role: occurrence.origin().role().as_str().to_owned(),
            ordinal: occurrence.origin().ordinal(),
        },
        obligation: ObligationParts {
            node: NodeKeyParts::from_key(request.obligation_identity.node(), &bounds, &storage)
                .map_err(|stop| format!("copy replay obligation node: {stop:?}"))?,
            model: request
                .obligation_identity
                .model()
                .map(|model| model.as_str().to_owned()),
            ordinal: request.obligation_identity.ordinal(),
        },
        parameter: NodeKeyParts::from_key(&assignment.parameter, &bounds, &storage)
            .map_err(|stop| format!("copy replay parameter node: {stop:?}"))?,
        authority: authority.clone(),
        identity: identity.clone(),
        source_document: source_document.as_slice(),
        documents: request.documents.as_slice(),
        observation: request
            .observation
            .as_ref()
            .map(|o| (o.authority.clone(), o.identity.clone())),
        invocation: InvocationParts::from_ref(request.invocation.as_ref().ok_or_else(|| {
            "prepared replay request has no selected invocation reference".to_owned()
        })?),
    };
    use std::io::Write as _;
    let directory = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let mut staging = tempfile::NamedTempFile::new_in(directory)
        .map_err(|error| format!("create replay probe artifact: {error}"))?;
    {
        let mut output = std::io::BufWriter::new(staging.as_file_mut());
        serde_json::to_writer(&mut output, &artifact)
            .map_err(|error| format!("serialize replay probe artifact: {error}"))?;
        output
            .flush()
            .map_err(|error| format!("write replay probe artifact: {error}"))?;
    }
    staging
        .persist(path)
        .map(|_| ())
        .map_err(|error| format!("publish replay probe artifact: {error}"))
}

/// Read a prepared replay request without rebuilding its checked fixture.
pub fn read_replay_probe_artifact(path: &Path) -> Result<fsl_replay::ReplayRequestWire, String> {
    let input = std::fs::File::open(path)
        .map_err(|error| format!("read replay probe artifact: {error}"))?;
    let artifact: ReplayProbeArtifact = serde_json::from_reader(std::io::BufReader::new(input))
        .map_err(|error| format!("decode replay probe artifact: {error}"))?;
    artifact.into_request()
}

#[derive(Serialize, Deserialize)]
struct ReplayProbeArtifact<Bytes = Vec<u8>, Documents = Vec<Vec<u8>>> {
    package_bytes: Bytes,
    function: Vec<String>,
    occurrence: OccurrenceParts,
    obligation: ObligationParts,
    parameter: NodeKeyParts,
    authority: String,
    identity: String,
    source_document: Bytes,
    documents: Documents,
    invocation: InvocationParts,
    observation: Option<(String, String)>,
}

#[derive(Serialize, Deserialize)]
struct InvocationParts {
    authority: String,
    identity: String,
    revision_namespace: String,
    revision: String,
}

impl InvocationParts {
    fn from_ref(reference: &filament_semantic_value::value_path::InvocationDocumentRef) -> Self {
        Self {
            authority: reference.authority.clone(),
            identity: reference.identity.clone(),
            revision_namespace: reference.revision_namespace.clone(),
            revision: reference.revision.clone(),
        }
    }

    fn into_ref(self) -> filament_semantic_value::value_path::InvocationDocumentRef {
        filament_semantic_value::value_path::InvocationDocumentRef {
            authority: self.authority,
            identity: self.identity,
            revision_namespace: self.revision_namespace,
            revision: self.revision,
        }
    }
}

#[derive(Serialize, Deserialize)]
struct OccurrenceParts {
    node: NodeKeyParts,
    role: String,
    ordinal: u64,
}

#[derive(Serialize, Deserialize)]
struct ObligationParts {
    node: NodeKeyParts,
    model: Option<String>,
    ordinal: u32,
}

#[derive(Serialize, Deserialize)]
struct NodeKeyParts(serde_json::Value);

impl NodeKeyParts {
    fn from_key(
        key: &NodeKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        fsl_foundation::node_wire::node_key_to_json(key, bounds, storage).map(Self)
    }

    fn into_key(
        self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<NodeKey, filament_exact::Stop> {
        fsl_foundation::node_wire::node_key_from_json(&self.0, bounds, storage)
    }
}

impl ReplayProbeArtifact {
    #[implements("NFR-141-AC-3", "NFR-141-AC-4")]
    fn into_request(self) -> Result<fsl_replay::ReplayRequestWire, String> {
        let bounds = crate::route::bounds(crate::world::AMPLE);
        let storage = crate::route::builder();
        let invocation = self.invocation.into_ref();
        if !invocation.is_named() {
            return Err("prepared replay probe invocation reference is incomplete".to_owned());
        }
        let function =
            fsl_replay::QualifiedName::unqualified(self.function.join("."), &bounds, &storage)
                .map_err(|error| format!("rebuild replay probe qualified name: {error:?}"))?;
        let role = filament_exact::Role::construct(self.occurrence.role, &bounds, &storage)
            .map_err(|stop| format!("rebuild replay occurrence role: {stop:?}"))?;
        let origin = filament_exact::Origin::construct(role, self.occurrence.ordinal);
        let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
            self.occurrence
                .node
                .into_key(&bounds, &storage)
                .map_err(|stop| format!("rebuild replay occurrence node: {stop:?}"))?,
            origin,
        );
        let model = self.obligation.model.map(fsl_package::ModelIdentity::new);
        let obligation = fsl_package::ObligationIdentity::new(
            self.obligation
                .node
                .into_key(&bounds, &storage)
                .map_err(|stop| format!("rebuild replay obligation node: {stop:?}"))?,
            model,
            self.obligation.ordinal,
        );
        let limits = fsl_replay::ReplayLimits::default().with_input_bytes(1 << 30);
        let package = fsl_replay::ReplayPackage::read(&self.package_bytes, limits.input_bytes)
            .map_err(|error| format!("read prepared replay package: {error}"))?;
        Ok(fsl_replay::ReplayRequestWire {
            package,
            profile_selections: Vec::new(),
            dependencies: Vec::new(),
            replay_target: fsl_replay::RequestTargetWire::function(function, occurrence),
            source: std::sync::Arc::new(fsl_replay::ReplaySource::Input(vec![
                fsl_replay::CanonicalAssignment {
                    parameter: self
                        .parameter
                        .into_key(&bounds, &storage)
                        .map_err(|stop| format!("rebuild replay parameter node: {stop:?}"))?,
                    value: fsl_replay::WitnessValue::Integer(1),
                },
            ])),
            invocation: Some(invocation.clone()),
            observation: self.observation.map(|(authority, identity)| {
                filament_semantic_value::value_path::ObservationIdentity {
                    authority,
                    identity,
                }
            }),
            source_invocation: Some(invocation),
            certificate: None,
            obligation_identity: obligation,
            backend: "fsl-bench".to_owned(),
            state_environment: fsl_replay::StateEnvironment::new(Vec::new()),
            value_limits: crate::world::AMPLE,
            stage_limits: replay_stage_limits(),
            supplied_limits: None,
            object_environment: None,
            declared_domains: Vec::new(),
            byte_provision: vec![(self.authority, self.identity, self.source_document)],
            documents: self.documents,
        })
    }
}

/// One replay/request probe report row: what the isolated replay worker
/// prints, the probe stores and the package report reads back.
#[derive(Clone, Debug, PartialEq)]
pub struct ReplayProbeRow {
    /// The number of models (`M`) the request covered.
    pub count: usize,
    /// Wall time of the replay, setup excluded.
    pub wall_ms: f64,
    /// Process peak RSS; `None` where the platform reports none.
    pub peak_rss_kib: Option<u64>,
    /// Parse calls per source document during the replay.
    pub parse_calls_per_source_document: Option<u64>,
    /// Source documents the request carried.
    pub source_documents: u64,
    /// Whether the replay succeeded.
    pub succeeded: bool,
}

impl std::fmt::Display for ReplayProbeRow {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "axis=replay/request M={} wall_ms={:.6} ",
            self.count, self.wall_ms
        )?;
        match self.peak_rss_kib {
            Some(kib) => write!(formatter, "peak_rss_kib={kib}")?,
            None => write!(formatter, "peak_rss_kib=unavailable")?,
        }
        write!(
            formatter,
            " parse_calls_per_source_document={} source_documents={} succeeded={}",
            self.parse_calls_per_source_document
                .map_or_else(|| "unavailable".to_owned(), |n| n.to_string()),
            self.source_documents,
            self.succeeded
        )
    }
}

impl ReplayProbeRow {
    /// The first replay/request row in a probe's output, decoded.
    #[implements("NFR-141-AC-4", "NFR-141-AC-5")]
    #[ix_trace_rs::string_edge]
    pub fn find(output: &str) -> Result<Self, String> {
        let row = output
            .lines()
            .find(|line| line.starts_with("axis=replay/request "))
            .ok_or_else(|| "probe output has no replay/request row".to_owned())?;
        let fields = row
            .split_whitespace()
            .filter_map(|part| part.split_once('='))
            .collect::<std::collections::BTreeMap<_, _>>();
        let field = |name: &str| {
            fields
                .get(name)
                .copied()
                .ok_or_else(|| format!("probe report is missing {name}: {row}"))
        };
        fn parsed<T: std::str::FromStr>(name: &str, value: &str) -> Result<T, String>
        where
            T::Err: std::fmt::Display,
        {
            value
                .parse()
                .map_err(|error| format!("probe report {name} is invalid: {error}"))
        }
        let peak_rss_kib = match field("peak_rss_kib")? {
            "unavailable" => None,
            value => Some(parsed("peak_rss_kib", value)?),
        };
        Ok(Self {
            count: parsed("M", field("M")?)?,
            wall_ms: parsed("wall_ms", field("wall_ms")?)?,
            peak_rss_kib,
            parse_calls_per_source_document: match field("parse_calls_per_source_document")? {
                "unavailable" => None,
                n => Some(parsed("parse_calls_per_source_document", n)?),
            },
            source_documents: parsed("source_documents", field("source_documents")?)?,
            succeeded: parsed("succeeded", field("succeeded")?)?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{
        fixture_with_workload, models, source, source_with_workload, ReplayProbeRow, MODEL_COUNTS,
    };
    use ix_trace_rs::trace;

    #[trace("NFR-160-AC-1")]
    #[test]
    fn overlap_workloads_reject_zero_and_unbounded_cli_dimensions() {
        for workload in super::OVERLAP_WORKLOADS {
            assert!(super::is_overlap_workload(
                workload.0, workload.1, workload.2
            ));
        }
        assert!(!super::is_overlap_workload(0, 2_500, 2_500));
        assert!(!super::is_overlap_workload(10, usize::MAX, 2_500));
        assert!(!super::is_overlap_workload(10, 2_500, usize::MAX));
        assert!(!super::is_overlap_workload(11, 2_500, 2_500));
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn overlap_source_builds_exact_sum_and_let_controls() {
        let source = source_with_workload(1, 7, 5);
        fixture_with_workload(1, 7, 5).expect("small overlap fixture compiles");
        let sum = source
            .split("function deep_sum ")
            .nth(1)
            .expect("deep sum function exists")
            .split("function replay_probe ")
            .next()
            .expect("sum function has a boundary");
        let expression = sum
            .split_once('{')
            .expect("sum function body starts")
            .1
            .split_once('}')
            .expect("sum function body ends")
            .0;
        assert_eq!(expression.matches(" + ").count(), 7);
        let replay = source
            .split("function replay_probe ")
            .nth(1)
            .expect("replay function exists");
        assert_eq!(replay.matches("let ").count(), 5);
        assert!(replay.contains("deep_sum("));
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn largest_overlap_fixture_fits_its_derived_source_limits() {
        fixture_with_workload(500, 10_000, 5_000)
            .expect("the TC-3321 500-model endpoint parses within its fixture limits");
    }

    #[trace("NFR-141-AC-4", "NFR-141-AC-5")]
    #[test]
    fn replay_probe_row_reads_back_what_it_prints() {
        let row = ReplayProbeRow {
            count: 10,
            wall_ms: 12.5,
            peak_rss_kib: Some(32_768),
            parse_calls_per_source_document: Some(1),
            source_documents: 1,
            succeeded: true,
        };
        let printed = row.to_string();
        assert_eq!(
            printed,
            "axis=replay/request M=10 wall_ms=12.500000 peak_rss_kib=32768 parse_calls_per_source_document=1 source_documents=1 succeeded=true"
        );
        let output = format!("setup line\n{printed}\ntrailer");
        assert_eq!(ReplayProbeRow::find(&output), Ok(row.clone()));
        let unavailable = ReplayProbeRow {
            parse_calls_per_source_document: None,
            peak_rss_kib: None,
            ..row
        };
        assert_eq!(
            ReplayProbeRow::find(&unavailable.to_string()),
            Ok(unavailable)
        );
        assert!(ReplayProbeRow::find("axis=package/emit M=1").is_err());
        assert!(ReplayProbeRow::find("axis=replay/request M=1 wall_ms=x").is_err());
    }

    #[trace("NFR-141-AC-1", "NFR-141-AC-2", "NFR-141-AC-3")]
    #[test]
    fn every_package_fixture_has_one_timed_model_composition() {
        for count in MODEL_COUNTS {
            let models = models(count);
            assert_eq!(models.len(), count);
            for model in &models {
                assert_eq!(model.fields.len(), 2, "one clock and one value");
                assert_eq!(model.fields[0].1, "ix://filament/native/Clock");
                assert_eq!(model.operations.len(), 1, "one operation");
                assert_eq!(model.operations[0].name, "step");
            }
            let unit = source(count);
            assert_eq!(unit.matches("time M").count(), count);
            assert_eq!(unit.matches("pre Ready").count(), count);
            assert_eq!(unit.matches("post Advanced").count(), count);
            assert_eq!(unit.matches("temporal Claim").count(), count);
        }
    }

    #[trace("NFR-141-AC-1", "NFR-141-AC-2")]
    #[test]
    fn the_smallest_timed_package_compiles_through_replay_spine() {
        let fixture = super::fixture(1).expect("timed package fixture compiles");
        assert!(!fixture.emission.package().bytes().is_empty());
    }

    #[trace("NFR-141-AC-2")]
    #[test]
    fn every_timed_package_size_reads_its_emission() {
        for count in MODEL_COUNTS {
            let fixture = super::fixture(count).expect("timed package fixture compiles");
            let result = fsl_package::read_evaluation_emission_under(
                fixture.checked.package(),
                &fixture.emission,
                fsl_semantics::library::LibraryName::new("package")
                    .expect("benchmark library identity"),
                &fixture.packages,
                super::read_limits().with_read_storage_bytes(1 << 30),
                fsl_package::EmitLimits::new(1 << 32),
                fsl_package::SourceWitnessSupplier::new(&fixture.emission),
                &filament_exact::Cancel::new(),
            );
            if let Err(error) = result {
                panic!("M={count} checked package read: {error:?}");
            }
        }
    }

    #[trace("NFR-160-AC-2", "NFR-160-AC-3")]
    #[test]
    fn clause_root_reuse_observes_owner_occurrence_and_cancellation() {
        let fixture = super::fixture(2).expect("temporal package builds");
        let read = super::strict_read(&fixture).expect("first read succeeds");
        let second = super::strict_read(&fixture).expect("independent read succeeds");
        assert_eq!(read.source_map(), second.source_map());
        let clauses = fixture.checked.package().checked().temporal_clauses();
        let occurrence = |index: usize| {
            let clause = &clauses[index];
            filament_semantic_value::provenance::OccurrenceKey::new(
                clause.identity().clone(),
                clause.claim().clone(),
            )
        };
        let first = occurrence(0);
        let other = occurrence(1);
        let bounds = crate::route::bounds(crate::world::AMPLE);
        let root = read
            .root_lookup()
            .clause_root(&first, &bounds)
            .unwrap()
            .unwrap();
        let mut small_limits = crate::world::AMPLE;
        small_limits.text_input_bytes = 0;
        let small = crate::route::bounds(small_limits);
        assert_eq!(
            read.root_lookup()
                .clause_root(&first, &small)
                .unwrap()
                .unwrap(),
            root
        );
        assert!(second.root_lookup().clause_root(&first, &small).is_err());
        assert!(read.root_lookup().clause_root(&other, &small).is_err());
        let builder = crate::route::builder();
        let wrong_role =
            filament_exact::Role::construct("expression".to_owned(), &bounds, &builder).unwrap();
        for origin in [
            filament_exact::Origin::construct(wrong_role, first.origin().ordinal()),
            filament_exact::Origin::construct(
                first.origin().role().clone(),
                first.origin().ordinal() + 1,
            ),
        ] {
            let altered = filament_semantic_value::provenance::OccurrenceKey::new(
                first.node().clone(),
                origin,
            );
            let refused = read
                .root_lookup()
                .clause_root(&altered, &bounds)
                .unwrap()
                .unwrap_err();
            assert_eq!(refused.root, altered);
        }
        assert_eq!(
            second
                .root_lookup()
                .clause_root(&first, &bounds)
                .unwrap()
                .unwrap(),
            root
        );
        let other_root = read
            .root_lookup()
            .clause_root(&other, &bounds)
            .unwrap()
            .unwrap();
        assert_eq!(other_root.occurrence(), &other);
        let first_source = read.source_map().regions(root.occurrence()).unwrap()[0].source();
        let other_source = read.source_map().regions(other_root.occurrence()).unwrap()[0].source();
        assert!(std::ptr::eq(
            first_source.authority(),
            other_source.authority()
        ));

        let cancel = filament_exact::Cancel::new();
        let cancelled = filament_exact::Bounds::new(crate::world::AMPLE, cancel.clone());
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            read.root_lookup().clause_root(&first, &cancelled),
            Err(filament_exact::Stop::Cancelled {
                cause: filament_exact::CancelCause::Requested
            })
        ));
        assert_eq!(
            read.root_lookup()
                .clause_root(&first, &small)
                .unwrap()
                .unwrap(),
            root
        );
    }

    #[trace("FSpec-FR-323-AC-51", "FSpec-FR-207-AC-14")]
    #[test]
    fn function_replay_refuses_without_source_observation() {
        for count in MODEL_COUNTS {
            let fixture = super::fixture(count).expect("timed package fixture compiles");
            assert!(
                !fixture.emission.package().bytes().is_empty(),
                "M={count} emits checked package bytes"
            );
            let unit = source(count);
            let invocation = super::invocation_reference();
            let request =
                super::replay_request(&fixture, &unit, &invocation).expect("replay request builds");
            let limits = fsl_replay::ReplayLimits::default().with_input_bytes(1 << 30);
            let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
                fsl_foundation::budget::OutputAdmissionLimits {
                    projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                },
            );
            let bounds = crate::route::bounds(crate::world::AMPLE);
            let mut context = crate::route::root(&bounds);
            let storage = crate::route::builder();
            let result = fsl_replay::replay(fsl_replay::ReplayJob::new(
                fsl_replay::decode_replay_request(request, limits),
                &fixture.packages,
                limits,
                &mut context,
                &mut output_owner,
                &storage,
            ));
            assert!(
                matches!(
                    &result,
                    Err(fsl_replay::ReplayRefusal::Request(
                        fsl_replay::ReplayRequestRefusal::ObservationIdentity {
                            pointer: "/replay/observation",
                            cause: fsl_replay::InvocationIdentityCause::Missing,
                        }
                    ))
                ),
                "M={count} refuses before evaluation without an independently selected observation: {result:?}"
            );
        }
    }

    #[trace("FSpec-FR-323-AC-51", "FSpec-FR-207-AC-14")]
    #[test]
    fn replay_request_refuses_missing_source_observation_before_i2_read() {
        let fixture = super::fixture(1).expect("timed replay fixture compiles");
        let unit = source(1);
        let invocation = super::invocation_reference();
        let mut request =
            super::replay_request(&fixture, &unit, &invocation).expect("request builds");
        request
            .stage_limits
            .insert(fsl_foundation::Setting::I2Nodes.name().to_owned(), 0);
        let bounds = crate::route::bounds(crate::world::AMPLE);
        let mut context = crate::route::root(&bounds);
        let storage = crate::route::builder();
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        let result = fsl_replay::replay(fsl_replay::ReplayJob::new(
            fsl_replay::decode_replay_request(request, fsl_replay::ReplayLimits::default()),
            &fixture.packages,
            fsl_replay::ReplayLimits::default(),
            &mut context,
            &mut output_owner,
            &storage,
        ));
        assert!(matches!(
            result,
            Err(fsl_replay::ReplayRefusal::Request(
                fsl_replay::ReplayRequestRefusal::ObservationIdentity {
                    pointer: "/replay/observation",
                    cause: fsl_replay::InvocationIdentityCause::Missing,
                }
            ))
        ));
    }

    #[trace("NFR-141-AC-3")]
    #[test]
    fn replay_completion_rejects_incomplete_and_wrong_values() {
        use filament_semantic_value::catalog::Category;
        use fsl_replay::{
            EvaluatedValue, InputArmResult, ReplayResult, ReplayResultVerdict, WitnessCheck,
        };
        for (category, value) in [
            (Category::Incomplete, None),
            (Category::Success, Some(EvaluatedValue::Boolean(false))),
        ] {
            let result = ReplayResult::Input(InputArmResult::settle(
                ReplayResultVerdict::from_category(Category::Violation),
                ReplayResultVerdict::from_category(category),
                category,
                value,
                WitnessCheck::Agrees(None),
                Vec::new(),
            ));
            assert!(!super::replay_completed(&result));
        }
    }

    #[trace("NFR-141-AC-3", "NFR-141-AC-4", "FSpec-FR-207-AC-14", "NFR-160-AC-4")]
    #[test]
    fn timed_replay_round_trip_accepts_independent_pre_state() {
        let fixture = super::fixture(1).expect("fixture compiles");
        let request =
            super::timed_replay_request(&fixture, &source(1), &super::invocation_reference())
                .expect("timed request builds");
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("request.json");
        let (rebuilt, envelope_bytes) =
            super::worker_transport_round_trip(&path, &request).unwrap();
        assert!(envelope_bytes > u64::try_from(request.package.bytes().len()).unwrap());
        assert!(request.observation.is_some());
        assert_eq!(rebuilt.observation, request.observation);
        assert_eq!(rebuilt.documents, request.documents);
        let packages = super::packages_for_request(&rebuilt).unwrap();
        let limits = fsl_replay::ReplayLimits::default().with_input_bytes(1 << 30);
        let bounds = crate::route::bounds(rebuilt.value_limits);
        let mut context = crate::route::root(&bounds);
        let mut output = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        let result = fsl_replay::replay(fsl_replay::ReplayJob::new(
            fsl_replay::decode_replay_request(rebuilt, limits),
            &packages,
            limits,
            &mut context,
            &mut output,
            &crate::route::builder(),
        ))
        .expect("positive replay control must succeed");
        assert!(super::replay_completed(&result), "{result:?}");
    }

    #[trace("NFR-160-AC-1", "NFR-160-AC-2")]
    #[test]
    fn overlap_replay_selects_positional_observed_temporal_route() {
        let (fixture, unit) = super::observed_temporal_control_fixture(10, 2_500, 2_500)
            .expect("the separate positional replay control package compiles");
        let checked_package = fixture.checked.package();
        let emit_limits = fixture.emission_limits;
        let cancel = filament_exact::Cancel::new();
        let mut owner = fsl_package::UseEmissionBudget::new(emit_limits, &cancel);
        let reemitted = fsl_package::source_emission_operation(checked_package, &mut owner)
            .and_then(|mut operation| {
                operation.emit(
                    &fsl_package::EmitRequest::new(emit_limits)
                        .selections(&fixture.temporal_selections)
                        .regions(&|location| checked_package.checker_record().region(location)),
                )
            })
            .expect("real overlap package re-emits");
        assert_eq!(
            reemitted.package().bytes(),
            fixture.emission.package().bytes(),
            "matched emission retains canonical real-package bytes"
        );
        let (request, temporal_selections) =
            super::observed_temporal_replay_request(&fixture, &unit)
                .expect("the observed temporal request builds");
        assert!(std::ptr::eq(
            request.package.bytes(),
            fixture.emission.package().bytes(),
        ));
        assert!(matches!(
            request.source.as_ref(),
            fsl_replay::ReplaySource::ObservedTemporal(_)
        ));
        assert!(temporal_selections.is_empty());
        let (mut missing_snapshot_request, _) =
            super::observed_temporal_replay_request(&fixture, &unit)
                .expect("the missing-snapshot control request builds");
        missing_snapshot_request.documents.pop();
        let limits = fsl_replay::ReplayLimits::default().with_input_bytes(1 << 30);
        let bounds = crate::route::bounds(request.value_limits);
        let mut context = crate::route::root(&bounds);
        let storage = crate::route::builder();
        let mut output = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        let result = fsl_replay::replay(fsl_replay::ReplayJob {
            route: fsl_replay::ReplayRoute::Source {
                temporal_selections: &temporal_selections,
            },
            ..fsl_replay::ReplayJob::new(
                fsl_replay::decode_replay_request(request, limits),
                &fixture.packages,
                limits,
                &mut context,
                &mut output,
                &storage,
            )
        })
        .expect("observed temporal replay completes");
        assert!(
            super::observed_temporal_replay_completed(&result),
            "{result:?}"
        );

        let mut refusal_context = crate::route::root(&bounds);
        let mut refusal_output = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        let refusal = fsl_replay::replay(fsl_replay::ReplayJob {
            route: fsl_replay::ReplayRoute::Source {
                temporal_selections: &temporal_selections,
            },
            ..fsl_replay::ReplayJob::new(
                fsl_replay::decode_replay_request(missing_snapshot_request, limits),
                &fixture.packages,
                limits,
                &mut refusal_context,
                &mut refusal_output,
                &storage,
            )
        });
        let Err(fsl_replay::ReplayRefusal::Admission(
            fsl_semantics::model::observation::AdmissionFailure::Incomplete(record),
        )) = refusal
        else {
            panic!("missing temporal snapshot preserves the typed incomplete refusal: {refusal:?}");
        };
        assert_eq!(record.catalog.code(), "unavailable_observation");
        assert_eq!(record.catalog.cause(), "missing-required-artifact");
    }

    #[trace("NFR-141-AC-4", "FSpec-FR-323-AC-51", "FSpec-FR-207-AC-14")]
    #[test]
    fn isolated_replay_artifact_reconstructs_the_prepared_request() {
        let fixture = super::fixture(1).expect("timed replay fixture compiles");
        let unit = source(1);
        let invocation = super::invocation_reference();
        let request = super::replay_request(&fixture, &unit, &invocation).expect("request builds");
        assert!(
            request.observation.is_none(),
            "the request builder cannot synthesize source observation from invocation"
        );
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("system clock is after epoch")
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "fsl-bench-package-artifact-{}-{stamp}.json",
            std::process::id()
        ));
        super::write_replay_probe_artifact(&path, &request).expect("artifact writes");
        let rebuilt = super::read_replay_probe_artifact(&path).expect("request reconstructs");
        assert!(
            rebuilt.observation.is_none(),
            "artifact reconstruction cannot synthesize source observation from invocation"
        );
        assert_eq!(rebuilt.package.bytes(), request.package.bytes());
        assert_eq!(rebuilt.replay_target, request.replay_target);
        assert_eq!(rebuilt.obligation_identity, request.obligation_identity);
        assert_eq!(rebuilt.invocation, request.invocation);
        assert_eq!(rebuilt.source_invocation, request.source_invocation);
        assert_eq!(rebuilt.byte_provision, request.byte_provision);
        assert_eq!(rebuilt.documents, request.documents);
        assert_eq!(rebuilt.stage_limits, request.stage_limits);
        std::fs::remove_file(path).expect("artifact removed");
    }

    #[cfg(feature = "counters")]
    #[trace("NFR-141-AC-5", "FSpec-FR-323-AC-51", "FSpec-FR-207-AC-14")]
    #[test]
    fn replay_parse_counter_observes_source_identity_refusal_before_parsing() {
        let fixture = super::fixture(1).expect("timed replay fixture compiles");
        let unit = source(1);
        let invocation = super::invocation_reference();
        let request = super::replay_request(&fixture, &unit, &invocation).expect("request builds");
        assert!(request.observation.is_none());
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        let (result, calls) = crate::counters::replay_with_parse_calls(
            request,
            &fixture.packages,
            fsl_replay::ReplayLimits::default(),
            &mut output_owner,
        );
        assert!(matches!(
            result,
            Err(fsl_replay::ReplayRefusal::Request(
                fsl_replay::ReplayRequestRefusal::ObservationIdentity {
                    pointer: "/replay/observation",
                    cause: fsl_replay::InvocationIdentityCause::Missing,
                }
            ))
        ));
        assert_eq!(calls, 0, "missing observation refusal precedes parsing");
    }

    #[cfg(feature = "counters")]
    #[trace(
        "NFR-141-AC-5",
        "NFR-141-AC-30",
        "FSpec-FR-323-AC-51",
        "FSpec-FR-207-AC-14"
    )]
    #[test]
    fn replay_package_counter_observes_source_identity_refusal_before_parsing() {
        let fixture = super::fixture(10).expect("timed replay fixture compiles");
        let unit = source(10);
        let invocation = super::invocation_reference();
        let request = super::replay_request(&fixture, &unit, &invocation).expect("request builds");
        assert!(request.observation.is_none());
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        let (result, source_calls, package_calls) = crate::counters::replay_with_all_parse_calls(
            request,
            &fixture.packages,
            fsl_replay::ReplayLimits::default(),
            &mut output_owner,
        );
        assert!(matches!(
            result,
            Err(fsl_replay::ReplayRefusal::Request(
                fsl_replay::ReplayRequestRefusal::ObservationIdentity {
                    pointer: "/replay/observation",
                    cause: fsl_replay::InvocationIdentityCause::Missing,
                }
            ))
        ));
        assert_eq!(
            source_calls, 0,
            "missing observation refusal precedes parsing"
        );
        assert_eq!(
            package_calls, 0,
            "missing observation refusal precedes parsing"
        );
    }
}
