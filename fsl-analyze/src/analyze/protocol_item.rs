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
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelInstance, ModelLetters, ProtocolSubject};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem,
};
use fsl_eval::simulation::protocol::{
    classify_accesses, ClassificationMode, ProtocolRefusal, ResolvedMemory, WeakAccesses,
};
use fsl_eval::simulation::{ExpansionFailure, ExpansionLimit};
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::{
    DeclineCode, ModelCheckItem, ProofRefusalCause, ReplayRefusal, ReplayTargetMembers,
    RequestTargetWire,
};
use fsl_route::request::ItemKind;
use fsl_route::Mode;

use super::clause_item::{clause_name, ReplayInputs, ReplayShape, CLAUSE_TRANSCRIPT};
use super::derived_item::NoLetters;
use super::items::{admission, ProtocolItem, BROKEN};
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
///
/// # Errors
///
/// The kernel stop that ended forming the model-root occurrence.
pub(crate) fn model_subject_replay_route(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    binding: &SubjectBinding<'_>,
    item_kind: ItemKind,
    protocol: Option<&ProtocolBinding>,
    exec: &EvalContext<'_>,
) -> Result<Option<Option<OccurrenceKey>>, filament_exact::Stop> {
    let Some(package) = model_subject_replay_package(binding, item_kind, protocol) else {
        return Ok(None);
    };
    match package {
        Some(package) => {
            super::clause_item::selected_model_subject_occurrence(input, &package, exec).map(Some)
        }
        None => Ok(Some(None)),
    }
}

/// The model-subject replay route's selection for a node-less protocol item:
/// `None` when the item does not take that route, otherwise the package of
/// the `over` instance's population whose model root the replay targets.
fn model_subject_replay_package(
    binding: &SubjectBinding<'_>,
    item_kind: ItemKind,
    protocol: Option<&ProtocolBinding>,
) -> Option<Option<String>> {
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
            .map(|over| over_instance(binding, over).population.package)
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
    let _ = input;
    model_subject_replay_package(binding, form.item_kind, form.protocol.as_ref()).is_some()
}

fn simulation<'a>(
    input: &ModelCheckInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: &AnalyzeLimits,
    max_candidates: u64,
) -> ModelSimulationRequest<'a> {
    ModelSimulationRequest {
        input: input.clone().with_session_limits(limits.evaluation),
        packages: binding.packages,
        snapshots: binding.snapshots,
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: limits.subject.normalization,
            observation: limits.subject.observation,
            expansion: ExpansionLimits { max_candidates },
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
            emit: limits.subject.emit,
        },
    )
}

type SelectionStop = (ExpansionFailure, Option<u64>);

/// Item execution settings do not change the obligations selected for a request.
#[implements("FR-224-AC-9")]
fn selection_bound(_limits: &AnalyzeLimits) -> u64 {
    #[cfg(feature = "test-support")]
    if let Some(bound) = _limits.protocol_selection_bound {
        return bound;
    }
    super::DEFAULT_CLAUSE_MAX_CANDIDATES
}

/// Unsupported subjects retain their ordinary admission path. A scan that
/// ran out of a resource or faulted answers nothing. A stopped
/// enumeration cannot establish either presence or absence of an obligation.
#[implements("FR-220-AC-16", "FR-224-AC-7", "FR-224-AC-8", "FR-224-AC-9")]
fn race_candidate(
    max_candidates: u64,
    scan: Result<WeakAccesses, ProtocolRefusal>,
) -> Result<bool, SelectionStop> {
    match scan {
        Ok(accesses) => Ok(!accesses.non_atomic().is_empty()),
        Err(ProtocolRefusal::Stopped(record)) => {
            let bound = (record.setting == Some("expansion.max_candidates")
                && record.bound == Some(max_candidates))
            .then_some(max_candidates);
            Err((ExpansionFailure::Stopped(record), bound))
        }
        Err(ProtocolRefusal::Encoding(EncodingRefusal::Limit(limit))) => {
            let record = fsl_replay::ModelCheckLimit::IdentityInputBytes
                .stop_record(limit.configured_bound(), None);
            Err((ExpansionFailure::Stopped(record), None))
        }
        Err(ProtocolRefusal::Encoding(EncodingRefusal::Allocation { requested })) => {
            Err((ExpansionFailure::allocation(requested), None))
        }
        Err(
            refusal @ (ProtocolRefusal::Allocation { .. }
            | ProtocolRefusal::Fault(_)
            | ProtocolRefusal::CatalogFault(_)),
        ) => Err((refusal.into(), None)),
        Err(
            ProtocolRefusal::Encoding(EncodingRefusal::NoEncoding(_))
            | ProtocolRefusal::PackageNodeFootprint { .. }
            | ProtocolRefusal::PackageParameterType { .. }
            | ProtocolRefusal::UnknownProtocol { .. }
            | ProtocolRefusal::RoleMapping { .. }
            | ProtocolRefusal::Capacity(_)
            | ProtocolRefusal::OverBinding { .. }
            | ProtocolRefusal::RolePopulation { .. }
            | ProtocolRefusal::Memory(_)
            | ProtocolRefusal::WeakAccessShape(_)
            | ProtocolRefusal::Unsupported(_)
            | ProtocolRefusal::NodeFootprint { .. },
        ) => Ok(false),
    }
}

/// A model the race scan could not admit. A stop, a spent allocation or a
/// fault says nothing about its accesses; any other refusal leaves the subject
/// to its ordinary admission path.
#[implements("FR-224-AC-7", "FR-224-AC-8")]
fn unadmitted_model(failure: AdmissionFailure) -> Result<(), ExpansionFailure> {
    match failure {
        AdmissionFailure::Stopped(stop) => Err(stop.into()),
        AdmissionFailure::Recorded(record) => Err(record.into()),
        AdmissionFailure::Fault(fault) => Err(ExpansionFailure::fault(fault.catalog_code())),
        failure @ (AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_)) => failure
            .allocation_requested()
            .map_or(Ok(()), |bytes| Err(ExpansionFailure::allocation(bytes))),
    }
}

/// Whether the protocol subject `protocol` binds has a candidate non-atomic shared
/// access (ADR-025 MA-2): the condition under which its race-freedom item is
/// derived (FR-224).
#[implements("FR-224-AC-3", "FR-224-AC-7", "FR-224-AC-8", "FR-224-AC-9")]
pub(super) fn has_non_atomic_access(
    package: &CheckedPackage,
    binding: &SubjectBinding<'_>,
    limits: &AnalyzeLimits,
    protocol: &ProtocolBinding,
    exec: &mut EvalContext<'_>,
) -> Result<bool, SelectionStop> {
    if !protocol.effective.iter().any(|(_, model)| model.is_weak()) {
        return Ok(false);
    }
    let Some(over) = protocol.over.as_ref() else {
        return Ok(false);
    };
    let over = over_instance(binding, over);
    let Some(checked) = package.checked().protocol(&protocol.protocol) else {
        return Ok(false);
    };
    let Ok(memory) = ResolvedMemory::resolve(checked, &protocol.memory) else {
        return Ok(false);
    };
    let bound = selection_bound(limits);
    let model = match ModelSystem::new(
        simulation(&ModelCheckInput::source(package), binding, limits, bound),
        exec,
    ) {
        Ok(model) => model,
        Err(failure) => {
            return unadmitted_model(failure)
                .map(|()| false)
                .map_err(|failure| (failure, None));
        }
    };
    let scan = classify_accesses(
        &model,
        checked,
        &memory,
        &over,
        &protocol.capacities,
        ClassificationMode::Potential,
        exec,
    );
    race_candidate(bound, scan)
}

/// Use the admitted binding and its resolved memory without constructing a
/// runtime system or applying operation contracts at the first observation.
#[implements("FR-224-AC-3", "FR-224-AC-7", "FR-224-AC-8", "FR-224-AC-9")]
pub(super) fn package_race_candidate<'a>(
    input: &ModelCheckInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: &AnalyzeLimits,
    protocol: &ProtocolBinding,
    exec: &mut EvalContext<'_>,
) -> Result<Option<Result<bool, SelectionStop>>, ExpansionFailure> {
    use fsl_eval::simulation::model::ProtocolDefinition;
    use fsl_eval::simulation::protocol::{Capacities, PackageProtocolProgram};

    if !protocol.effective.iter().any(|(_, model)| model.is_weak()) {
        return Ok(Some(Ok(false)));
    }
    let Some(over) = protocol.over.as_ref() else {
        return Ok(None);
    };
    let over = over_instance(binding, over);
    let bound = selection_bound(limits);
    let Ok(selected) = subject_of(input, binding, limits, bound, protocol, &over) else {
        return Ok(None);
    };
    let model = match ModelSystem::new(selected.model.simulation.clone(), exec) {
        Ok(model) => model,
        Err(failure) => return unadmitted_model(failure).map(|()| None),
    };
    let input = &selected.model.simulation.input;
    let Some(ProtocolDefinition::Package(form)) = input.protocol_definition(&selected.protocol)
    else {
        return Ok(None);
    };
    let program =
        match PackageProtocolProgram::with_memory(input, *form, selected.memory.clone(), exec) {
            Ok(program) => program,
            Err(refusal) => {
                return Ok(Some(race_candidate(bound, Err(refusal.into_protocol()))));
            }
        };
    let capacities = match Capacities::admit_input(input, &selected.protocol, &selected.capacities)
    {
        Ok(capacities) => capacities,
        Err(refusal) => return Ok(Some(race_candidate(bound, Err(refusal.into())))),
    };
    let candidates = fsl_eval::simulation::protocol::classify_package_accesses(
        &model,
        &program,
        &selected.over,
        ClassificationMode::Potential,
        &capacities,
        exec,
    );
    Ok(Some(race_candidate(bound, candidates)))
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
#[implements("FR-255-AC-49")]
pub(super) fn protocol_clause_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    claim: &OccurrenceKey,
    index: RequestIndex,
    form: &'a TemporalItem,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
) -> Option<AnalyzeItem<'a>> {
    let (package, input) = (analysis.package, &analysis.model);
    let protocol = form.protocol.as_ref()?;
    let diagnostic_grant_required = super::diagnostics::protocol_requires_grant(protocol);
    let model_subject_route = model_subject_replay_package(binding, form.item_kind, Some(protocol));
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
    let family = claim_family(package, form.item_kind, claim);
    let anchored = claim_for(node, claim);
    let model_subject_package = evidence_mode
        .is_checked()
        .then(|| model_subject_route.flatten())
        .flatten();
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
            move |cancel, engine, actual_claim, diagnostic, output_owner| {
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
                let run_subject = match subject(form.max_candidates) {
                    Ok(run) => run,
                    Err(refusal) => return Ok(refused(&refusal)),
                };
                let certificate_subject = if evidence_mode.is_checked() {
                    match subject(form.max_candidates) {
                        Ok(certificate) => Some(certificate),
                        Err(refusal) => return Ok(refused(&refusal)),
                    }
                } else {
                    None
                };
                let root = limits.route_root(cancel);
                let mut exec = root.exec();
                let system = match ModelSystem::new(
                    simulation(&input, &binding, &limits, form.max_candidates),
                    &mut exec,
                ) {
                    Ok(system) => system,
                    Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                };
                let clause_letters;
                let letters: &dyn ModelLetters = match node {
                    Some(node) => {
                        clause_letters = match system.clause_letters(node, &exec) {
                            Ok(letters) => letters,
                            Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
                                return Ok(EngineReport::Refused(
                                    super::items::kernel_stop_refusal(stop),
                                ))
                            }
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
                let (certificate, replay) = if let Some(certificate_subject) = certificate_subject {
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
                    let shape = match node {
                        Some(node) => clause_name(node, exec.bounds(), exec.builder())
                            .map(|name| ReplayShape {
                                target: RequestTargetWire::state_clause(name.clone()),
                                members: ReplayTargetMembers::state_clause(name),
                                node: node.identity().clone(),
                                occurrence: OccurrenceKey::new(
                                    node.identity().clone(),
                                    node.claim().clone(),
                                ),
                                transcript: CLAUSE_TRANSCRIPT,
                            })
                            .map_err(|_| {
                                ReplayRefusal::Fault(InternalFault::new("analyze", "clause-name"))
                            }),
                        None => match model_subject_package.as_deref().map(|package| {
                            super::clause_item::selected_model_subject_occurrence(
                                &input, package, &exec,
                            )
                        }) {
                            Some(Ok(Some(occurrence))) => Ok(ReplayShape {
                                target: RequestTargetWire::default(),
                                members: Default::default(),
                                node: occurrence.node().clone(),
                                occurrence,
                                transcript: CLAUSE_TRANSCRIPT,
                            }),
                            Some(Err(stop)) => Err(super::clause_item::replay_stop(stop, &exec)),
                            Some(Ok(None)) | None => Err(ReplayRefusal::Fault(InternalFault::new(
                                "analyze",
                                "model-subject-root",
                            ))),
                        },
                    };
                    let replay = shape
                        .and_then(|shape| super::clause_item::source_replay_data(&inputs, shape));
                    let certificate = match crate::model_check::protocol_certificate_request(
                        certificate_subject,
                        &exec,
                        &[],
                        item(),
                        form.max_store_buffer,
                        form.max_messages,
                        form.max_live_instances,
                        Some(&claim),
                    ) {
                        Ok(Some(certificate)) => certificate,
                        Ok(None) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                        Err(stop) => {
                            return Ok(EngineReport::Refused(
                                super::items::kernel_stop_refusal(stop),
                            ));
                        }
                    };
                    (Some(certificate), Some(replay))
                } else {
                    (None, None)
                };
                let search = limits.effective_model_check_search();
                super::items::settle_protocol_item_with_diagnostics(
                    super::items::ProtocolSettlementTarget {
                        index,
                        kind: Capability::TemporalSatisfaction,
                        engine,
                        claim: actual_claim,
                    },
                    ProtocolItem {
                        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                        request: ProtocolCheckRequest {
                            fingerprint: search.fingerprint,
                            spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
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
                        evidence_mode,
                        certificate,
                        engines: limits.engines,
                        value: limits.value,
                        replay,
                    },
                    super::items::ProtocolSettlementInputs {
                        constraint: None,
                        reductions: &form.reductions,
                        owner: output_owner,
                        cancel,
                    },
                    diagnostic,
                    |report| report,
                )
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

#[cfg(test)]
mod race_candidate_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-224-AC-7")]
    #[test]
    fn a_model_the_scan_cannot_admit_for_want_of_memory_or_by_fault_is_not_no_candidate() {
        let record = || {
            Box::new(fsl_semantics::model::observation::allocation_failed_record(
                64,
            ))
        };
        for failure in [
            AdmissionFailure::Refused(record()),
            AdmissionFailure::Incomplete(record()),
        ] {
            assert_eq!(
                unadmitted_model(failure),
                Err(ExpansionFailure::allocation(64))
            );
        }
        let fault = fsl_semantics::model::observation::observation_admission("test-invariant");
        assert!(matches!(
            unadmitted_model(fault),
            Err(ExpansionFailure::Fault(_))
        ));
    }

    #[trace("FR-224-AC-7")]
    #[test]
    fn a_scan_that_ran_out_of_a_resource_never_reports_no_candidate() {
        for refusal in [
            ProtocolRefusal::Allocation {
                requested_bytes: 64,
            },
            ProtocolRefusal::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: 64,
            }),
        ] {
            let found = race_candidate(8, Err(refusal));
            assert!(
                matches!(
                    found,
                    Err((
                        ExpansionFailure::Allocation {
                            requested_bytes: 64
                        },
                        None
                    ))
                ),
                "{found:?}"
            );
        }
        let unknown = race_candidate(
            8,
            Err(ProtocolRefusal::UnknownProtocol {
                protocol: "P".to_owned(),
            }),
        );
        assert!(matches!(unknown, Ok(false)), "{unknown:?}");
    }
}
