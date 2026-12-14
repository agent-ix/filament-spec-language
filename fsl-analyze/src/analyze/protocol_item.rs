// SPDX-License-Identifier: AGPL-3.0-or-later
//! The EN-1 item over a protocol subject read from an analyze request (FSL
//! FR-1033): an authored temporal clause, or the derived `deadlock-freedom`
//! or `race-freedom` item of the protocol, decided under the memory model each
//! outermost `parallel` resolves to (FR-219) and replayed under it (FR-217).
//!
//! Like [`super::ClauseSubject`], the item is built from borrows of the
//! caller's inputs; the model system, the clause letters and the protocol
//! subject are built inside its work, where they live as long as the run, its
//! settlement and its replay.

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use ix_trace_rs::implements;

use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::{ModelInstance, ModelLetters, ProtocolSubject};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem,
};
use fsl_eval::simulation::protocol::{classify_accesses, ProtocolTransition, ResolvedMemory};
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::{
    replay_protocol_model_subject_with_temporal_selections,
    replay_protocol_trace_from_model_subject, replay_protocol_trace_with_temporal_selections,
    DeclineCode, ModelCheckItem, ModelTraceReplayResult, ModelTraceSubject, ProofRefusalCause,
    ProtocolTraceSubject, ReplayRefusal, ReplayTargetMembers, RequestTargetWire,
    TemporalCounterexample,
};
use fsl_route::request::ItemKind;
use fsl_route::Mode;

use super::clause_item::{
    clause_name, replay_wire_over, request_and_envelope_model_subject, ReplayInputs, ReplayShape,
    WireParts, CLAUSE_TRANSCRIPT,
};
use super::derived_item::NoLetters;
use super::items::{admission, settle_protocol_item, ProtocolItem, BROKEN};
use super::request::ProtocolBinding;
use super::{
    AnalyzeItem, AnalyzeLimits, EngineReport, Refusal, SourceProvision, SubjectBinding,
    TemporalItem,
};
use crate::claim_family::claim_family;
use crate::model_check::{manifest as en1, ProtocolCheckRequest};
use crate::protocol_analysis::{protocol_subject, SubjectBindings, SubjectPackage, SubjectRefusal};

/// The object `over` binds, as the model's population key and object key; the
/// population's declaration key is the universe's when the request supplied
/// one, else the key its identity spells.
#[ix_trace_rs::string_edge]
pub(crate) fn over_instance(
    binding: &SubjectBinding<'_>,
    over: &(String, String),
) -> ModelInstance {
    let (population, key) = over;
    let declaration = binding
        .universes
        .iter()
        .find(|universe| universe.population.node == *population)
        .map(|universe| universe.population.clone())
        .unwrap_or_else(|| filament_checked::key::DeclarationKey {
            package: population
                .strip_prefix("ix://")
                .and_then(|rest| rest.rsplit_once('/'))
                .map_or_else(String::new, |(package, _)| package.to_owned()),
            node: population.clone(),
        });
    ModelInstance {
        population: declaration,
        key: key.clone(),
    }
}

/// Select the model-subject replay route and its model-root occurrence for a
/// node-less protocol item. The outer `Some` records the selected route even
/// when no model root can be found; the inner value is the occurrence the
/// target construction will use when available.
#[implements("FR-620-AC-17")]
#[implements("FR-620-AC-22")]
pub(crate) fn model_subject_replay_route(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    binding: &SubjectBinding<'_>,
    item_kind: ItemKind,
    protocol: Option<&ProtocolBinding>,
) -> Option<Option<OccurrenceKey>> {
    let is_node_less_item = match item_kind {
        ItemKind::Formula => false,
        ItemKind::DeadlockFreedom | ItemKind::TimeLockFreedom | ItemKind::RaceFreedom => true,
        ItemKind::LoopInvariant | ItemKind::LoopTermination => true,
        ItemKind::Refinement => false,
    };
    if !is_node_less_item {
        return None;
    }
    Some(protocol.and_then(|protocol| {
        protocol
            .over
            .as_ref()
            .map(|over| over_instance(binding, over))
            .and_then(|over| {
                super::clause_item::selected_model_subject_occurrence(
                    input,
                    &over.population.package,
                )
            })
    }))
}

/// Whether this claim uses the typed model-subject target selected by the
/// derived protocol replay route.
#[implements("FR-620-AC-17")]
#[implements("FR-620-AC-22")]
pub(crate) fn uses_model_subject_replay(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    binding: &SubjectBinding<'_>,
    item: &super::request::ClaimItem,
) -> bool {
    let Some(super::request::ItemForm::Temporal(form)) = item.form.as_ref() else {
        return false;
    };
    model_subject_replay_route(input, binding, form.item_kind, form.protocol.as_ref()).is_some()
}

fn simulation<'a>(
    input: &ModelCheckInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: &AnalyzeLimits,
    max_candidates: u64,
) -> ModelSimulationRequest<'a> {
    ModelSimulationRequest {
        input: input.clone(),
        packages: binding.packages,
        snapshots: binding.snapshots,
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: limits.subject.normalization,
            observation: limits.subject.observation,
            expansion: ExpansionLimits { max_candidates },
            meter: limits.subject.meter,
            emit: limits.subject.emit,
        },
    }
}

pub(crate) fn subject_of<'a>(
    input: &ModelCheckInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: &AnalyzeLimits,
    max_candidates: u64,
    protocol: &ProtocolBinding,
    over: &ModelInstance,
) -> Result<ProtocolSubject<'a>, SubjectRefusal> {
    protocol_subject(
        SubjectPackage {
            input: input.clone(),
            packages: binding.packages,
            snapshots: binding.snapshots,
        },
        SubjectBindings {
            protocol: protocol.protocol.clone(),
            over: over.clone(),
            roles: protocol.roles.clone(),
            capacities: protocol.capacities.clone(),
            memory: protocol.memory.clone(),
            initial: binding.initial.clone(),
            universes: binding.universes.clone(),
            normalization: limits.subject.normalization,
            observation: limits.subject.observation,
            expansion: ExpansionLimits { max_candidates },
            meter: limits.subject.meter,
            emit: limits.subject.emit,
        },
    )
}

/// Whether the protocol subject `protocol` binds has a non-atomic shared
/// access (ADR-025 MA-2): the condition under which its race-freedom item is
/// derived (FR-224). A subject EN-1 cannot classify derives none.
pub(super) fn has_non_atomic_access(
    package: &CheckedPackage,
    binding: &SubjectBinding<'_>,
    limits: &AnalyzeLimits,
    protocol: &ProtocolBinding,
) -> bool {
    let Some(over) = protocol.over.as_ref() else {
        return false;
    };
    let over = over_instance(binding, over);
    let Some(checked) = package.checked().protocol(&protocol.protocol) else {
        return false;
    };
    let Ok(memory) = ResolvedMemory::resolve(checked, &protocol.memory) else {
        return false;
    };
    let Ok(model) = ModelSystem::new(simulation(
        &ModelCheckInput::source(package),
        binding,
        limits,
        super::DEFAULT_CLAUSE_MAX_CANDIDATES,
    )) else {
        return false;
    };
    classify_accesses(&model, checked, &memory, &over, &protocol.capacities)
        .is_ok_and(|accesses| !accesses.non_atomic().is_empty())
}

/// The `temporal-satisfaction` item that decides the claim at `claim` over
/// the protocol subject `protocol` binds: the authored clause there, or the
/// derived item `form.item_kind` names anchored there. `None` when the
/// package holds neither.
#[ix_trace_rs::string_edge]
#[implements("FR-1051-AC-4")]
#[implements("FR-159-AC-2", "FR-159-AC-3")]
#[implements("FR-128-AC-20")]
#[implements("FR-621-AC-37")]
#[implements("FSpec-FR-336-AC-20", "FSpec-FR-368-AC-14")]
#[implements("FSpec-FR-520-AC-11")]
#[implements("FR-071-AC-34", "FR-941-AC-8")]
#[implements("FR-620-AC-17")]
#[implements("FR-620-AC-22")]
#[implements("FR-621-AC-31")]
pub(super) fn protocol_clause_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    claim: &OccurrenceKey,
    index: RequestIndex,
    form: &TemporalItem,
) -> Option<AnalyzeItem<'a>> {
    let (package, input) = (analysis.package, &analysis.model);
    let protocol = form.protocol.as_ref()?;
    let diagnostic_grant_required = super::diagnostics::protocol_requires_grant(protocol);
    let model_subject_route =
        model_subject_replay_route(input, binding, form.item_kind, Some(protocol));
    if matches!(
        form.item_kind,
        ItemKind::TimeLockFreedom | ItemKind::Refinement
    ) {
        return None;
    }
    let node: Option<&'a CheckedTemporalClauseNode> = if model_subject_route.is_some() {
        None
    } else {
        match form.item_kind {
            ItemKind::Formula => {
                Some(package.checked().temporal_clauses().iter().find(|node| {
                    node.identity() == claim.node() && node.claim() == claim.origin()
                })?)
            }
            _ => return None,
        }
    };
    let loop_repeat = match form.item_kind {
        ItemKind::LoopInvariant | ItemKind::LoopTermination => {
            if claim.origin().role().as_str() != "declaration" {
                return None;
            }
            let repeat = package
                .checked()
                .protocol_node_keys(&protocol.protocol)?
                .nodes()
                .iter()
                .find_map(|(repeat, node)| (node == claim.node()).then_some(*repeat))?;
            let checked = package.checked().protocol(&protocol.protocol)?;
            checked
                .slots()
                .repeats()
                .iter()
                .any(|candidate| candidate.node() == repeat && candidate.loop_proof().is_some())
                .then_some(repeat)
        }
        _ => None,
    };
    if matches!(
        form.item_kind,
        ItemKind::LoopInvariant | ItemKind::LoopTermination
    ) && loop_repeat.is_none()
    {
        return None;
    }
    if let Some(node) = node {
        clause_name(node).ok()?;
    }
    let family = claim_family(package, form.item_kind, claim);
    let anchored = claim_for(node, claim);
    let model_subject_occurrence = model_subject_route.flatten();
    let (binding, form, protocol, claim, input, invocation, source_observation) = (
        binding.clone(),
        form.clone(),
        protocol.clone(),
        claim.clone(),
        input.clone(),
        analysis.invocation.clone(),
        analysis.source_observation.clone(),
    );
    Some(
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            family,
            Mode::Bounded,
            en1::BACKEND_ID,
            move |cancel, _engine, _claim, _diagnostic, output_owner| {
                let Some((population, key)) = protocol.over.clone() else {
                    let mut detail = serde_json::Map::new();
                    detail.insert("member".to_owned(), serde_json::json!("over"));
                    return Ok(EngineReport::Refused(Refusal::declined_with_detail(
                        ProofRefusalCause::InvalidInput,
                        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                        CatalogCode::new("invalid_runtime_input", "missing-member"),
                        detail,
                    )));
                };
                let over = over_instance(&binding, &(population, key));
                let subject = |max_candidates| {
                    subject_of(&input, &binding, &limits, max_candidates, &protocol, &over)
                };
                let refused = |refusal: &SubjectRefusal| {
                    EngineReport::Refused(match refusal {
                        SubjectRefusal::UnknownProtocol(name) => {
                            let mut detail = serde_json::Map::new();
                            detail.insert("protocol".to_owned(), serde_json::json!(name));
                            Refusal::declined_with_detail(
                                ProofRefusalCause::InvalidInput,
                                DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                                CatalogCode::new("invalid_runtime_input", "invalid-value"),
                                detail,
                            )
                        }
                        SubjectRefusal::Memory(_) => Refusal::Declined(
                            ProofRefusalCause::InvalidInput,
                            DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                            CatalogCode::new("invalid_runtime_input", "invalid-value"),
                        ),
                    })
                };
                let (run_subject, certificate_subject) =
                    match (subject(form.max_candidates), subject(form.max_candidates)) {
                        (Ok(run), Ok(certificate)) => (run, certificate),
                        (Err(refusal), _) | (_, Err(refusal)) => return Ok(refused(&refusal)),
                    };
                let system = match ModelSystem::new(simulation(
                    &input,
                    &binding,
                    &limits,
                    form.max_candidates,
                )) {
                    Ok(system) => system,
                    Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                };
                let clause_letters;
                let letters: &dyn ModelLetters = match node {
                    Some(node) => {
                        clause_letters = match system.clause_letters(node) {
                            Ok(letters) => letters,
                            Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                        };
                        &clause_letters
                    }
                    None => &NoLetters,
                };
                let item = || match node {
                    Some(node) => ModelCheckItem::Clause {
                        clause: node.clause(),
                        letters,
                    },
                    None if form.item_kind == ItemKind::RaceFreedom => ModelCheckItem::RaceFreedom,
                    None if form.item_kind == ItemKind::LoopInvariant => {
                        ModelCheckItem::LoopInvariant {
                            repeat: loop_repeat.expect("loop invariant repeat was validated"),
                        }
                    }
                    None if form.item_kind == ItemKind::LoopTermination => {
                        ModelCheckItem::LoopTermination {
                            repeat: loop_repeat.expect("loop termination repeat was validated"),
                        }
                    }
                    None => ModelCheckItem::DeadlockFreedom,
                };
                let trace = ProtocolTraceSubject {
                    model: ModelTraceSubject {
                        timed: None,
                        initial: binding.initial.clone(),
                        universes: binding.universes.clone(),
                        expansion: ExpansionLimits {
                            max_candidates: form.max_candidates,
                        },
                        stutter_closure: false,
                    },
                    protocol: protocol.protocol.clone(),
                    over: over.clone(),
                    roles: protocol.roles.clone(),
                    capacities: protocol.capacities.clone(),
                    memory: run_subject.memory.clone(),
                    max_store_buffer: form.max_store_buffer,
                    max_messages: form.max_messages,
                    max_live_instances: form.max_live_instances,
                };
                let inputs = ReplayInputs {
                    cancel,
                    reference_budget: super::clause_item::replay_budget(&input),
                    backend: en1::BACKEND_ID,
                    package,
                    binding: &binding,
                    limits: &limits,
                    provision,
                    max_candidates: form.max_candidates,
                    timed: None,
                    stutter_closure: false,
                    invocation: invocation.as_ref(),
                    source_observation: source_observation.as_ref(),
                };
                let unavailable = UnavailableEmission::default();
                let replay = |payload: &TemporalCounterexample<ProtocolTransition>, output_owner: &mut fsl_foundation::budget::OutputAdmission| {
                    replay_protocol(
                        &inputs,
                        &trace,
                        &protocol.protocol,
                        node,
                        (&claim, model_subject_occurrence.as_ref()),
                        payload,
                        output_owner,
                        &unavailable,
                    )
                };
                let Some(certificate) = crate::model_check::protocol_certificate_request(
                    certificate_subject,
                    &[],
                    item(),
                    form.max_store_buffer,
                    form.max_messages,
                    form.max_live_instances,
                    Some(&claim),
                ) else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                };
                settle_protocol_item(
                    index,
                    ProtocolItem {
                        request: ProtocolCheckRequest {
                            fingerprint: limits.model_check_search.fingerprint,
                            spill_memory_ceiling_bytes: limits
                                .model_check_search
                                .spill_memory_ceiling_bytes,
                            workers: 1,
                            temporal_clock_selections: &[],
                            subject: run_subject,
                            item: item(),
                            constraint: form.reductions.constraint.as_deref(),
                            max_depth: if node.is_some() { form.max_depth } else { None },
                            max_store_buffer: form.max_store_buffer,
                            max_messages: form.max_messages,
                            ignore_memory_constraints: false,
                            max_live_instances: form.max_live_instances,
                            limits: form.limits,
                        },
                        certificate,
                        engines: limits.engines,
                        replay: Box::new(replay),
                    },
                    None,
                    &form.reductions,
                    output_owner,
                    cancel,
                )
                .map(|report| match unavailable.take() {
                    Some(refusal) => EngineReport::Refused(Refusal::UnavailableEmission(refusal)),
                    None => report,
                })
            },
        )
        .claimed(anchored)
        .with_diagnostic_grant_requirement(diagnostic_grant_required),
    )
}

fn claim_for(node: Option<&CheckedTemporalClauseNode>, claim: &OccurrenceKey) -> OccurrenceKey {
    node.map_or_else(
        || claim.clone(),
        |node| OccurrenceKey::new(node.identity().clone(), node.claim().clone()),
    )
}

/// The emission refusal a protocol item's replay met, if any.
type UnavailableEmission = std::cell::RefCell<Option<Box<fsl_package_base::EmitRefusal>>>;

/// The package emission a protocol replay reads. An emission the emitter
/// refused for a missing temporal clock selection is kept in `unavailable`:
/// the item needing it then reports that original typed refusal (FR-621
/// "unavailable graph"); any other refusal is the replay's fault.
#[implements("FR-621-AC-31")]
fn replay_emission(
    inputs: &ReplayInputs<'_, '_>,
    unavailable: &UnavailableEmission,
) -> Result<fsl_package_base::Emission, ReplayRefusal> {
    crate::provider::emit_selected(
        inputs.package,
        &super::clause_item::clock_selections(inputs.package, inputs.provision),
        inputs.limits.subject.emit,
    )
    .map_err(|refusal| {
        if matches!(
            refusal,
            fsl_package_base::EmitRefusal::MissingTemporalClockSelection { .. }
                | fsl_package_base::EmitRefusal::ClockSelection(_)
        ) {
            unavailable.replace(Some(Box::new(refusal)));
        }
        ReplayRefusal::Fault(InternalFault::new("analyze", "package-emission"))
    })
}

/// FR-217's replay of `payload` over the same source and protocol subject.
/// Derived protocol items use the typed model subject; formula items use their authored clause.
#[implements(
    "FR-071-AC-34",
    "FR-941-AC-8",
    "FR-620-AC-22",
    "FR-730-AC-1",
    "FR-730-AC-2",
    "FR-621-AC-31"
)]
fn replay_protocol(
    inputs: &ReplayInputs<'_, '_>,
    trace: &ProtocolTraceSubject,
    protocol_name: &str,
    node: Option<&CheckedTemporalClauseNode>,
    (claim, model_subject_occurrence): (&OccurrenceKey, Option<&OccurrenceKey>),
    payload: &TemporalCounterexample<ProtocolTransition>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    unavailable: &UnavailableEmission,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("analyze", cause));
    let replay_occurrence = match &payload.kind {
        fsl_replay::CounterexampleKind::LoopProof(proof) => {
            let protocol_node = inputs
                .package
                .checked()
                .protocol_node_keys(protocol_name)
                .and_then(|keys| keys.clause())
                .ok_or_else(|| fault("loop-proof-protocol-identity"))?;
            OccurrenceKey::new(
                protocol_node.clone(),
                filament_exact::Origin::new(
                    filament_exact::Role::new("repeat"),
                    u64::try_from(proof.repeat).map_err(|_| fault("loop-proof-repeat-ordinal"))?,
                ),
            )
        }
        _ => claim.clone(),
    };
    let result = if matches!(payload.kind, fsl_replay::CounterexampleKind::LoopProof(_)) {
        let model_root = inputs
            .package
            .checker_record()
            .model_roots()
            .map(|(_, root)| root)
            .find(|root| {
                inputs
                    .binding
                    .universes
                    .iter()
                    .any(|universe| universe.population.package.as_str() == root.package())
            })
            .ok_or_else(|| fault("loop-proof-model-root"))?;
        let model_occurrence = OccurrenceKey::generated(model_root.clone());
        let emission = replay_emission(inputs, unavailable)?;
        let package = super::clause_item::read_package(emission.package().bytes(), inputs.limits)?;
        let (wire, target, envelope) = super::clause_item::request_and_envelope_model_subject(
            super::clause_item::WireParts {
                package,
                dependencies: super::request::dependency_wires(inputs.package),
                binding: inputs.binding,
                limits: inputs.limits,
                byte_provision: inputs.provision.wire_entries(),
                backend: inputs.backend,
                invocation: inputs.invocation,
                source_observation: inputs.source_observation,
            },
            &model_occurrence,
            payload,
            output_owner,
        )?;
        replay_protocol_model_subject_with_temporal_selections(
            wire,
            inputs.binding.packages,
            target,
            &replay_occurrence,
            trace,
            &envelope,
            inputs.reference_budget.clone(),
            &super::clause_item::clock_selections(inputs.package, inputs.provision),
            inputs.limits.replay,
        )
    } else if node.is_none() {
        let occurrence = model_subject_occurrence.ok_or_else(|| fault("model-subject-root"))?;
        let emission = replay_emission(inputs, unavailable)?;
        let package = super::clause_item::read_package(emission.package().bytes(), inputs.limits)?;
        let (wire, target, envelope) = request_and_envelope_model_subject(
            WireParts {
                package,
                dependencies: super::request::dependency_wires(inputs.package),
                binding: inputs.binding,
                limits: inputs.limits,
                byte_provision: inputs.provision.wire_entries(),
                backend: inputs.backend,
                invocation: inputs.invocation,
                source_observation: None,
            },
            occurrence,
            payload,
            output_owner,
        )?;
        replay_protocol_trace_from_model_subject(
            wire,
            inputs.binding.packages,
            target,
            trace,
            &envelope,
            inputs.reference_budget.clone(),
            inputs.limits.replay,
        )
    } else {
        let node = node.ok_or_else(|| fault("missing-protocol-clause"))?;
        let name = clause_name(node).map_err(|_| fault("clause-name"))?;
        let shape = ReplayShape {
            target: RequestTargetWire::state_clause(name.clone()),
            members: ReplayTargetMembers::state_clause(name),
            node: node.identity().clone(),
            occurrence: OccurrenceKey::new(node.identity().clone(), node.claim().clone()),
            transcript: CLAUSE_TRANSCRIPT,
        };
        let emission = replay_emission(inputs, unavailable)?;
        let (wire, envelope) = replay_wire_over(inputs, &emission, shape, payload, output_owner)?;
        replay_protocol_trace_with_temporal_selections(
            wire,
            inputs.binding.packages,
            trace,
            &envelope,
            inputs.reference_budget.clone(),
            &super::clause_item::clock_selections(inputs.package, inputs.provision),
            inputs.limits.replay,
        )
    };
    result
}
