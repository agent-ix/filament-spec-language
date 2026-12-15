// SPDX-License-Identifier: AGPL-3.0-or-later
//! The EN-1 item over a state-graph claim (`possible`, `always possible`,
//! `unique path`; FR-628, FSpec FR-390): built from bytes as
//! [`super::ClauseSubject`] builds an authored clause's, so the checked
//! package, the request's subject binding and the item's budgets are
//! everything it needs.
//!
//! The run decides every instance of the claim (FR-125 Instancing) and settles
//! each one (FR-169), replaying its evidence through `replay_model_graph`
//! (FR-170). A request item carries one terminal record, so the instance that
//! decides the item is the first refuted one, else the first that is not
//! proved, else the first.

use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::state_graph::{StateGraphForm, StateGraphFormView};
use std::num::NonZeroUsize;

use super::accounting;
use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_checked::model::state_graph::PredicateRole;
use filament_exact::{Cancel, ObjectReference, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_engine_kernel::instance_records::InstanceFold;
use fsl_eval::model_subject::{ModelInstance, ModelSubject};
use fsl_eval::simulation::model::PackageModelInput;
use fsl_eval::simulation::model::{
    claim_start, ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem,
    PendingClauseForm, TimedState, TimedSubjectRefusal, TimedSystem, TimedVacuity,
};
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::RequestIndex;
use fsl_package::{CheckedPackage, ObligationIdentity};
use fsl_replay::outcome::accounting::{AccountingError, AccountingSettlement, ItemAccounting};
use fsl_replay::{
    CertificateChecker, CertificateRule, CertifiedItem, Combined, GraphEvidence,
    GraphEvidenceEnvelope, GraphReplayResult, GraphReplaySettlement, InstanceRecordStep,
    InstanceVerdict, ModelTraceSubject, ProfileSelection, ReplayRefusal, ReplayRequestWire,
    ReplayResult, ReplaySource, RequestTargetWire, StateGraphCertificateDecision,
    StateGraphCertificateForm, StateGraphInstanceOutcome, StateGraphOutcome,
    StateGraphPropertyForm, StateGraphRecord, SubjectIdentity, TerminalValue, TrapClosure,
    WitnessPath, ZoneCertificateRequest, ZoneCertificateVerdict,
};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::ObligationReductions;
use fsl_route::StateGraphFormKind;
use ix_trace_rs::implements;

use super::instance_records::{decisive, undecided};
use super::items::{model_refusal, INVALID_VALUE};
use super::timed_item::subject_refusal;
use super::{
    AnalyzeItem, AnalyzeLimits, AnalyzeRefusal, EngineReport, GraphReport, Refusal,
    SourceProvision, SubjectBinding, TemporalItem,
};
use crate::analyze::settlement;
use crate::model_check::digitisable::{digitisation_decline, DigitalItem};
use crate::model_check::manifest as en1;
use crate::model_check::{StateGraphItem, StateGraphPipelineRefusal, StateGraphRequest};
use crate::zone_check::{
    explore_timed_state_graph, TimedStateGraphDecision, ZoneCheckLimit, ZoneCheckRefusal, ZoneStop,
    ZoneUndecided,
};
use fsl_replay::settle::zone_check::undecided_cause;

/// The property form of a checked claim.
fn property_form(form: &StateGraphForm) -> StateGraphPropertyForm {
    match StateGraphFormKind::of(form) {
        StateGraphFormKind::Possible => StateGraphPropertyForm::Possible,
        StateGraphFormKind::AlwaysPossible => StateGraphPropertyForm::AlwaysPossible,
        StateGraphFormKind::UniquePath => StateGraphPropertyForm::UniquePath,
    }
}

/// The item-level binding that identifies a refuting or first non-proved
/// state-graph instance (FR-621, FSpec FR-390).
#[implements("FR-621-AC-24", "FR-628-AC-4")]
fn item_instance(
    record: &StateGraphRecord,
    claim: &CheckedStateGraphClaim,
    over: Option<&ObjectReference>,
) -> Result<Option<fsl_replay::StateGraphInstance>, fsl_replay::CounterexampleWireError> {
    if matches!(record.value().native_value(), TerminalValue::Proved { .. }) {
        return Ok(None);
    }
    let (Some(parameter), Some(over)) = (claim.over(), over) else {
        return Ok(None);
    };
    fsl_replay::StateGraphInstance::new(Some(parameter.name()), Some(over)).map(Some)
}

/// The EN-1 item that decides the state-graph claim at `key` over the
/// binding, with the item's budgets, or `None` when the package holds no
/// such claim.
#[allow(
    clippy::too_many_arguments,
    reason = "the item binds source provision, subject, request identity, method, and independent budgets"
)]
#[ix_trace_rs::string_edge]
pub(super) fn state_graph_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    key: &OccurrenceKey,
    index: RequestIndex,
    form: &TemporalItem,
    method: Option<&str>,
) -> Option<AnalyzeItem<'a>> {
    let (package, input) = (analysis.package, &analysis.model);
    let claim = package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.occurrence() == Some(key))?;
    let (binding, form, input) = (binding.clone(), form.clone(), input.clone());
    let family =
        crate::claim_family::claim_family(package, fsl_route::request::ItemKind::Formula, key);
    let backend = if super::document::timed(package)
        && method != Some(crate::model_check::manifest::METHOD_DIGITAL_CLOCKS)
    {
        crate::zone_check::manifest::BACKEND_ID
    } else {
        en1::BACKEND_ID
    };
    let digital = super::document::timed(package)
        && method == Some(crate::model_check::manifest::METHOD_DIGITAL_CLOCKS);
    Some(
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            family,
            fsl_route::Mode::Bounded,
            backend,
            move |cancel, _engine, _claim, _diagnostic, owner| {
                run(
                    &Run {
                        index,
                        source: Source::Checked { package, provision },
                        input: &input,
                        binding: &binding,
                        limits,
                        claim,
                        form: &form,
                        timed: backend == crate::zone_check::manifest::BACKEND_ID,
                        digital,
                        #[cfg(feature = "test-support")]
                        alter: None,
                    },
                    owner,
                    cancel,
                )
            },
        )
        .claimed(key.clone()),
    )
}

/// What one state-graph run reads.
#[derive(Clone, Copy)]
struct Run<'r, 'a> {
    index: RequestIndex,
    source: Source<'a>,
    input: &'r ModelCheckInput<'a>,
    binding: &'r SubjectBinding<'a>,
    limits: AnalyzeLimits,
    claim: &'r CheckedStateGraphClaim,
    form: &'r TemporalItem,
    timed: bool,
    digital: bool,
    /// Alters an instance's evidence before its replay, so that a test can
    /// make one instance's replay disagree.
    #[cfg(feature = "test-support")]
    alter: Option<AlterEvidence>,
}

/// A change to the evidence an instance replays from.
#[cfg(feature = "test-support")]
pub type AlterEvidence = fn(&mut GraphEvidence);

impl<'a> Run<'_, 'a> {
    /// The span of the claim's declaration, which only the source route's
    /// graph keeps: the package route rebuilds the claim without its facts.
    fn claim_span(&self) -> Option<fsl_foundation::Span> {
        match &self.source {
            Source::Checked { package, .. } => package
                .checker_record()
                .state_graph_claim_facts_of(self.claim)
                .map(|facts| facts.span()),
            Source::Bytes { .. } => None,
        }
    }

    fn simulation(&self) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: self.input.clone(),
            packages: self.binding.packages,
            snapshots: self.binding.snapshots,
            initial: self.binding.initial.clone(),
            universes: self.binding.universes.clone(),
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: self.limits.subject.normalization,
                observation: self.limits.subject.observation,
                expansion: ExpansionLimits {
                    max_candidates: self.form.max_candidates,
                },
                meter: self.limits.subject.meter,
                emit: self.limits.subject.emit,
            },
        }
    }
}

#[implements("FR-621-AC-25", "FR-621-AC-37")]
fn run(
    read: &Run<'_, '_>,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<EngineReport, AnalyzeRefusal> {
    let mut accounting = ItemAccounting::new(read.index, AccountingSettlement::Result);
    let report = run_with_accounting(read, owner, cancel, &mut accounting)?;
    if let EngineReport::Refused(Refusal::Incomplete(cause)) = &report {
        accounting::update(&mut accounting, |record| {
            accounting::incomplete_stop(record, cause)
        });
    }
    Ok(report.with_accounting(accounting))
}

#[implements("FR-621-AC-37")]
#[implements("FSpec-FR-331-AC-87")]
fn run_with_accounting(
    read: &Run<'_, '_>,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
    accounting: &mut Result<ItemAccounting, AccountingError>,
) -> Result<EngineReport, AnalyzeRefusal> {
    if read.digital {
        return Ok(run_digital(read, cancel, accounting, owner));
    }
    if read.timed {
        return Ok(run_timed(read, cancel, accounting, owner));
    }
    let Run { claim, form, .. } = *read;
    let Ok(system) = ModelSystem::new(read.simulation()) else {
        return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
    };
    let mut model_limits = form.limits;
    if let Some(samples) = form.witness_samples {
        model_limits.witness_samples = samples;
    }
    let retained = read
        .limits
        .engines
        .item_budget(read.limits.subject.meter, cancel);
    let request = StateGraphRequest {
        fingerprint: read.limits.model_check_search.fingerprint,
        spill_memory_ceiling_bytes: read.limits.model_check_search.spill_memory_ceiling_bytes,
        subject: ModelSubject {
            simulation: read.simulation(),
            proof_bounds: form.proof_bounds.clone(),
        },
        temporal_clock_selections: Vec::new(),
        items: vec![StateGraphItem::new(claim)],
        reductions: form.reductions.clone(),
        deadlock_freedom: false,
        max_depth: form.max_depth,
        limits: model_limits,
        workers: 1,
        seed: form.seed,
        retained: Some(&retained),
    };
    accounting::update(accounting, |record| {
        if let Some(constraint) = resolved_constraint(read, &system) {
            record.set_constraint(constraint)?;
        }
        Ok(())
    });
    let settled = match (|| {
        let max_depth = request
            .max_depth
            .map(u64::try_from)
            .transpose()
            .map_err(|_| StateGraphPipelineRefusal::HorizonOutOfRange)?;
        let subject = fsl_replay::checked_subject(
            &request.subject.simulation,
            request.subject.proof_bounds.clone(),
        )
        .ok_or(StateGraphPipelineRefusal::AcquisitionShape)?;
        let clocks = request.temporal_clock_selections.clone();
        let limits = request.limits;
        let state_constraint = request.reductions.constraint.is_some();
        let run = crate::model_check::check_state_graph_with_accounting(
            request,
            owner,
            cancel,
            Some(accounting),
        )
        .map_err(StateGraphPipelineRefusal::Engine)?;
        let mut replay = Vec::new();
        for instances in &run.items {
            let mut acquired = Vec::new();
            for instance in instances {
                let data = (|| {
                    #[cfg_attr(not(feature = "test-support"), allow(unused_mut))]
                    let mut evidence = evidence_of(&system, claim, instance).ok_or_else(|| {
                        ReplayRefusal::Fault(InternalFault::new("analyze", "graph-evidence"))
                    })?;
                    #[cfg(feature = "test-support")]
                    if let Some(alter) = read.alter {
                        alter(&mut evidence);
                    }
                    graph_replay_data(read, &evidence, None, false, cancel, owner)
                        .map_err(|error| *error)
                })();
                acquired.push(data);
            }
            replay.push(acquired);
        }
        let method = fsl_replay::StateGraphMethod {
            limits,
            max_depth,
            seed: run.seed,
            state_constraint,
        };
        crate::model_check::settle_state_graph_run(
            run,
            crate::model_check::GraphRunSettlementRequest {
                method,
                subject,
                claims: vec![claim],
                clocks,
                replay,
            },
            owner,
            cancel,
            Some(accounting),
        )
    })() {
        Ok(settled) => settled,
        Err(StateGraphPipelineRefusal::Engine(
            crate::model_check::refusal::ModelCheckRefusal::GraphStopRetention {
                original,
                failure,
            },
        )) => {
            return Err(super::AnalyzeRefusal::GraphStopRetention { original, failure });
        }
        Err(StateGraphPipelineRefusal::Engine(refusal)) => {
            return Ok(EngineReport::Refused(model_refusal(refusal)));
        }
        Err(StateGraphPipelineRefusal::Settlement {
            original,
            refusal,
            allocation,
        }) => {
            return match refusal {
                fsl_replay::ModelCheckSettlementError::NativeConstruction(stop) => {
                    Ok(EngineReport::Refused(match allocation {
                        Some(record) => Refusal::NativeGraphAllocation { original, record },
                        None => Refusal::NativeGraphConstruction { original, stop },
                    }))
                }
                refusal => Err(super::AnalyzeRefusal::StateGraphAdmission {
                    original: Box::new(original),
                    refusal,
                }),
            };
        }
        Err(StateGraphPipelineRefusal::ReplayAllocation { original, record }) => {
            return Ok(EngineReport::Refused(Refusal::NativeGraphAllocation {
                original,
                record,
            }));
        }
        Err(
            StateGraphPipelineRefusal::HorizonOutOfRange
            | StateGraphPipelineRefusal::AcquisitionShape,
        ) => {
            return Ok(EngineReport::Refused(Refusal::Declined(
                fsl_replay::ProofRefusalCause::InvalidInput,
                fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                INVALID_VALUE,
            )));
        }
    };
    let (Some(records), Some(instances)) = (settled.records.first(), settled.run.items.first())
    else {
        return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
    };
    let chosen = decisive(records);
    let (Some(record), Some(instance)) = (records.get(chosen), instances.get(chosen)) else {
        return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
    };
    accounting::update(accounting, |core| {
        core.set_method(
            settlement::accounting::exploration_method(record.value()),
            record.max_depth(),
        )?;
        accounting::reached(core, record.limit_reached())
    });
    let spelled = evidence_of(&system, claim, instance)
        .map(|evidence| evidence_wire(read, &evidence, instance.over.as_ref()));
    let refuted = matches!(record.value().native_value(), TerminalValue::Refuted);
    // A refuted record and a proof by witnesses (FR-628 Outputs) each carry
    // their evidence; one that cannot be spelled is a fault of the engine, never
    // a record without it.
    let witnessed = matches!(record.value().native_value(), TerminalValue::Proved { .. })
        && matches!(
            instance.outcome,
            StateGraphOutcome::Witnessed { .. }
                | StateGraphOutcome::HoldsReduced {
                    witnesses: Some(_),
                    ..
                }
        );
    let wire = spelled.and_then(Result::ok);
    if (refuted || witnessed) && wire.is_none() {
        return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
    }
    let (counterexample, evidence) = if refuted {
        (wire, None)
    } else {
        (None, wire.filter(|_| witnessed))
    };
    let graph = &settled.run.graph;
    let exploration = fsl_replay::RunStats {
        product_states: graph.stats.nodes,
        product_edges: graph.stats.edges,
        depth: graph.stats.depth,
        ..fsl_replay::RunStats::default()
    };
    let Ok(named) = item_instance(record, claim, instance.over.as_ref()) else {
        return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
    };
    let Some(record) = settled
        .records
        .into_iter()
        .next()
        .and_then(|records| records.into_iter().nth(chosen))
    else {
        return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
    };
    let report = EngineReport::StateGraph(Box::new(GraphReport {
        backend_instance: None,
        backend_counterexample: None,
        backend_evidence: None,
        record,
        instance: named,
        exploration,
        counterexample,
        evidence,
        certificate_document: None,
        checker: None,
    }));
    Ok(super::reference_output::graph(&system, report, cancel))
}

#[implements(
    "FR-243-AC-6",
    "FR-852-AC-12",
    "FR-852-AC-13",
    "FR-852-AC-14",
    "FR-852-AC-15",
    "FR-852-AC-20",
    "FR-852-AC-21",
    "FR-852-AC-22",
    "FR-852-AC-23",
    "FR-852-AC-28",
    "FR-852-AC-29",
    "FR-852-AC-30",
    "FR-852-AC-31",
    "FR-621-AC-25"
)]
#[implements("FR-1051-AC-22", "FR-286-AC-31", "FR-621-AC-33", "FR-621-AC-37")]
fn run_digital(
    read: &Run<'_, '_>,
    cancel: &Cancel,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    output_owner: &mut OutputAdmission,
) -> EngineReport {
    let Some(model) = read
        .input
        .time_sources
        .first()
        .map(|source| source.model().to_owned())
    else {
        return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
    };
    let system = match ModelSystem::new(read.simulation()) {
        Ok(system) => system,
        Err(failure) => return EngineReport::Refused(super::items::admission(&failure)),
    };
    let max_clocks = read
        .form
        .max_clocks
        .unwrap_or(fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS);
    let native_reading = fsl_replay::TimedReplay {
        model: model.clone(),
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        max_clocks,
        digital: true,
    };
    accounting::update(accounting, |record| {
        record.set_limit(
            fsl_replay::ModelCheckLimit::MaxClocks.as_str(),
            max_clocks.get(),
        )?;
        if let Some(constraint) = resolved_constraint(read, &system) {
            record.set_constraint(constraint)?;
        }
        Ok(())
    });
    let timed = match TimedSystem::with_max_clocks(&system, &model, max_clocks) {
        Ok(timed) => timed,
        Err(refusal) => return EngineReport::Refused(subject_refusal(&refusal)),
    };
    if let Err(refusal) = digital_state_graph_precheck(read, &timed) {
        return EngineReport::Refused(refusal);
    }
    let initial_count = match timed.initial() {
        Ok(initials) => initials.len(),
        Err(stop) => return EngineReport::Refused(super::items::native_construction(stop)),
    };
    let instances = match timed_instances(read, &system, initial_count) {
        Ok(instances) => instances,
        Err(settled) => return *settled,
    };
    let max_states = u64::try_from(read.form.limits.limits.max_states).unwrap_or(u64::MAX);
    let max_transitions =
        u64::try_from(read.form.limits.limits.max_transitions).unwrap_or(u64::MAX);
    accounting::update(accounting, |record| {
        record.set_method(
            fsl_replay::outcome::accounting::AccountingMethod::Exploration,
            None,
        )?;
        record.set_limit("max_states", max_states)?;
        record.set_limit("max_transitions", max_transitions)?;
        record.set_limit(
            fsl_replay::ModelCheckLimit::MaxCandidates.as_str(),
            read.form.max_candidates,
        )
    });
    let graph = match fsl_replay::explore_digital_state_graph(
        &timed,
        max_states,
        max_transitions,
        cancel,
    ) {
        Ok(graph) => graph,
        Err(limit) => return graph_limit_refusal(limit, cancel),
    };
    if read.claim.occurrence().is_none() {
        return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
    }
    let mut fold = match instance_report_fold(instances.len()) {
        Ok(fold) => fold,
        Err(report) => return *report,
    };
    for instance in instances {
        let mut over = match (read.claim.over(), instance.as_ref()) {
            (None, None) => None,
            (Some(parameter), Some(instance)) => {
                match system.written_reference(parameter.object().clone(), instance) {
                    Ok(reference) => Some(reference),
                    Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
                }
            }
            _ => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        };
        let (source, target) = match read.claim.form().view() {
            StateGraphFormView::Possible { target } => (None, target),
            StateGraphFormView::AlwaysPossible { from, target } => (Some(from), target),
            StateGraphFormView::UniquePath { from, to } => (Some(from), to),
        };
        let (target_values, mut undefined_candidates) = match digital_predicate_values(
            &system,
            &graph.nodes,
            target,
            PredicateRole::Target,
            over.as_ref(),
            cancel,
        ) {
            Ok(values) => values,
            Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        };
        let source_values = match source {
            Some(source) => {
                match digital_predicate_values(
                    &system,
                    &graph.nodes,
                    source,
                    PredicateRole::From,
                    over.as_ref(),
                    cancel,
                ) {
                    Ok((values, mut undefined)) => {
                        undefined_candidates.append(&mut undefined);
                        Some(values)
                    }
                    Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
                }
            }
            None => None,
        };
        let decision = match read.claim.form().view() {
            StateGraphFormView::Possible { .. } => digital_possible_paths(&graph, &target_values),
            StateGraphFormView::AlwaysPossible { .. } => digital_always_possible_failure(
                &graph,
                source_values.as_deref().unwrap_or(&[]),
                &target_values,
            ),
            StateGraphFormView::UniquePath { .. } => digital_unique_path_failure(
                &graph,
                source_values.as_deref().unwrap_or(&[]),
                &target_values,
            ),
        };
        for found in &graph.undefined {
            let state = graph.nodes[found.node].discrete();
            let Ok((_, state_key)) = system.state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            ) else {
                return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
            };
            let Some(cause) = found.reading.cause.clone() else {
                return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
            };
            undefined_candidates.push((
                found.node,
                fsl_replay::GraphUndefined {
                    predicate: None,
                    transition: found.reading.transition.clone(),
                    state_key,
                    locus: found.reading.location.clone(),
                    cause,
                },
            ));
        }
        if let Some(constraint) = read.form.reductions.constraint.as_deref() {
            match digital_constraint_undefined(&system, &graph.nodes, constraint) {
                Ok(found) => undefined_candidates.extend(found),
                Err(refusal) => return EngineReport::Refused(*refusal),
            }
        }
        let decision = prefer_digital_undefined(&graph, decision, undefined_candidates);
        let held = matches!(decision, DigitalDecision::Holds(_));
        let evidence = match decision {
            DigitalDecision::Holds(witnesses)
                if matches!(
                    read.claim.form().view(),
                    StateGraphFormView::Possible { .. }
                ) =>
            {
                let paths = witnesses
                    .into_iter()
                    .map(|(initial, edges)| {
                        digital_model_path(&timed, &graph, initial, &edges).map(|path| {
                            (WitnessPath::Path(path), fsl_replay::WitnessSource::Explored)
                        })
                    })
                    .collect::<Result<Vec<_>, _>>();
                match paths {
                    Ok(paths) => Some(GraphEvidence::Witness {
                        paths,
                        over: instance.iter().cloned().collect(),
                    }),
                    Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
                }
            }
            DigitalDecision::Holds(_) => None,
            DigitalDecision::Trap { initial, stem } => {
                let stem = match digital_model_path(&timed, &graph, initial, &stem) {
                    Ok(stem) => stem,
                    Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
                };
                Some(GraphEvidence::Trap {
                    stem,
                    closure: TrapClosure::StateGraph,
                    over: instance.iter().cloned().collect(),
                })
            }
            DigitalDecision::PathPair {
                initial,
                stem,
                first,
                second,
            } => {
                let stem = match digital_model_path(&timed, &graph, initial, &stem) {
                    Ok(stem) => stem,
                    Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
                };
                let first = match digital_model_steps(&timed, &graph, &first) {
                    Ok(steps) => steps,
                    Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
                };
                let second = match digital_model_steps(&timed, &graph, &second) {
                    Ok(steps) => steps,
                    Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
                };
                Some(GraphEvidence::PathPair {
                    stem,
                    first,
                    second,
                    over: instance.iter().cloned().collect(),
                })
            }
            DigitalDecision::Undefined {
                initial,
                stem,
                node,
                reading,
            } => {
                let stem = match digital_model_path(&timed, &graph, initial, &stem) {
                    Ok(stem) => stem,
                    Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
                };
                let mut reading = reading;
                reading.state_key = match timed_path_state_key(&timed, &stem) {
                    Ok(key) => key,
                    Err(refusal) => return stopped(refusal, read, cancel),
                };
                let Ok(key) = timed.state_key(&graph.nodes[node]) else {
                    return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
                };
                if key != reading.state_key {
                    return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
                }
                Some(GraphEvidence::Undefined {
                    stem,
                    undefined: reading,
                    over: instance.iter().cloned().collect(),
                })
            }
        };
        let record = match checked_native_graph_record(
            read,
            evidence.as_ref(),
            &mut over,
            (None, &native_reading),
            held.then_some((
                fsl_replay::ProofBasis::Exhaustive,
                fsl_replay::Certification::Uncertified,
            )),
            cancel,
            output_owner,
        ) {
            Ok(record) => record,
            Err(refusal) => {
                if super::is_replay_materialization_failure(refusal.as_ref()) {
                    return EngineReport::Refused(Refusal::ReplayMaterialization(refusal));
                }
                let allocation = super::document::effect_decision::ReplayAllocation::default();
                let _: Result<(), _> = allocation.capture(Err(*refusal));
                return allocation.report().unwrap_or_else(|| {
                    EngineReport::Refused(Refusal::Failed(super::items::BROKEN))
                });
            }
        };
        let wire = evidence
            .as_ref()
            .map(|evidence| evidence_wire(read, evidence, over.as_ref()))
            .transpose();
        let wire = match wire {
            Ok(wire) => wire,
            Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        };
        let Ok(selected_instance) = item_instance(&record, read.claim, over.as_ref()) else {
            return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
        };
        let report = GraphReport {
            backend_instance: None,
            backend_counterexample: None,
            backend_evidence: None,
            record,
            instance: selected_instance,
            exploration: fsl_replay::RunStats {
                product_states: u64::try_from(graph.nodes.len()).unwrap_or(u64::MAX),
                product_edges: u64::try_from(graph.edges.len()).unwrap_or(u64::MAX),
                ..fsl_replay::RunStats::default()
            },
            counterexample: (!held).then(|| wire.clone()).flatten(),
            evidence: held.then(|| wire.clone()).flatten(),
            certificate_document: None,
            checker: None,
        };
        if fold.push(instance_report(report, held)) == InstanceRecordStep::Stop {
            break;
        }
    }
    super::reference_output::graph(&system, combined_report(read, fold), cancel)
}

#[implements("FR-243-AC-6")]
fn digital_state_graph_precheck(
    read: &Run<'_, '_>,
    timed: &TimedSystem<'_, '_>,
) -> Result<(), Refusal> {
    if let Some(refusal) = digital_closed_refusal(timed) {
        return Err(refusal);
    }
    // FR-243: `always possible` and `unique path` quantify over timed states
    // the integer-clock reading does not visit.
    match digitisation_decline(DigitalItem::StateGraph(
        read.claim,
        read.claim_span(),
        fsl_replay::not_digitisable_from_state_graph,
    )) {
        Ok(None) => Ok(()),
        Ok(Some(declined)) => Err(super::digital_item::not_digitisable(declined)),
        Err(_) => Err(Refusal::Failed(super::items::BROKEN)),
    }
}

type DigitalPredicateValues = (Vec<bool>, Vec<(usize, fsl_replay::GraphUndefined)>);

/// EN-6's timed state-graph route. The zone certificate is checked by the
/// qualified core before this result is reported; a refutation is accepted
/// only when that checker re-derives the form's failed condition.
#[allow(dead_code)]
#[implements("FR-852-AC-12", "FR-852-AC-20", "FR-852-AC-28")]
fn digital_predicate_values(
    system: &ModelSystem<'_>,
    nodes: &[TimedState],
    predicate: &filament_checked::model::state_graph::CheckedStatePredicate,
    role: PredicateRole,
    over: Option<&ObjectReference>,
    cancel: &Cancel,
) -> Result<DigitalPredicateValues, ()> {
    if predicate.is_constant_true() {
        return Ok((vec![true; nodes.len()], Vec::new()));
    }
    let body = predicate.predicate_body().ok_or(())?;
    let mut values = Vec::with_capacity(nodes.len());
    let mut undefined = Vec::new();
    for (index, node) in nodes.iter().enumerate() {
        let readings = system
            .state_predicates_with_cancel(node.discrete(), &[(body, over)], cancel)
            .map_err(|_| ())?;
        match readings.as_slice() {
            [fsl_eval::simulation::model::PredicateReading::True] => values.push(true),
            [fsl_eval::simulation::model::PredicateReading::False] => values.push(false),
            [fsl_eval::simulation::model::PredicateReading::Undefined { cause, location }] => {
                let (_, state_key) = system
                    .state_key(
                        node.discrete(),
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                    )
                    .map_err(|_| ())?;
                undefined.push((
                    index,
                    fsl_replay::GraphUndefined {
                        predicate: Some(role),
                        transition: None,
                        state_key,
                        locus: location.clone(),
                        cause: cause.clone(),
                    },
                ));
                values.push(false);
            }
            _ => return Err(()),
        }
    }
    Ok((values, undefined))
}

#[implements("FR-852-AC-15", "FR-852-AC-23", "FR-852-AC-31")]
fn digital_constraint_undefined(
    system: &ModelSystem<'_>,
    nodes: &[TimedState],
    constraint: &str,
) -> Result<Vec<(usize, fsl_replay::GraphUndefined)>, Box<Refusal>> {
    let mut undefined = Vec::new();
    for (node, timed) in nodes.iter().enumerate() {
        let value = system
            .constraint_value(timed.discrete(), constraint)
            .map_err(|_| Refusal::Failed(super::items::BROKEN))?;
        let fsl_eval::simulation::ConstraintValue::Undefined { cause, .. } = value else {
            continue;
        };
        let (_, state_key) = system
            .state_key(
                timed.discrete(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| Refusal::Failed(super::items::BROKEN))?;
        undefined.push((
            node,
            fsl_replay::GraphUndefined {
                predicate: None,
                transition: None,
                state_key,
                locus: system.state_clause_locus(constraint),
                cause,
            },
        ));
    }
    Ok(undefined)
}

fn digital_path_to(
    graph: &fsl_replay::DigitalStateGraph,
    initial: usize,
    target: &[bool],
) -> Option<Vec<usize>> {
    let mut parent = vec![None; graph.nodes.len()];
    let mut seen = vec![false; graph.nodes.len()];
    *seen.get_mut(initial)? = true;
    if target.get(initial).copied().unwrap_or(false) {
        return Some(Vec::new());
    }
    let mut queue = std::collections::VecDeque::from([initial]);
    while let Some(node) = queue.pop_front() {
        for (edge_index, edge) in graph
            .edges
            .iter()
            .enumerate()
            .filter(|(_, edge)| edge.from == node)
        {
            if seen.get(edge.to).copied().unwrap_or(true) {
                continue;
            }
            seen[edge.to] = true;
            parent[edge.to] = Some((node, edge_index));
            if target.get(edge.to).copied().unwrap_or(false) {
                let mut path = Vec::new();
                let mut at = edge.to;
                while at != initial {
                    let (previous, edge) = parent.get(at).copied().flatten()?;
                    path.push(edge);
                    at = previous;
                }
                path.reverse();
                return Some(path);
            }
            queue.push_back(edge.to);
        }
    }
    None
}

enum DigitalDecision {
    Holds(Vec<(usize, Vec<usize>)>),
    Trap {
        initial: usize,
        stem: Vec<usize>,
    },
    PathPair {
        initial: usize,
        stem: Vec<usize>,
        first: Vec<usize>,
        second: Vec<usize>,
    },
    Undefined {
        initial: usize,
        stem: Vec<usize>,
        node: usize,
        reading: fsl_replay::GraphUndefined,
    },
}

#[implements("FR-852-AC-13", "FR-852-AC-21", "FR-852-AC-29")]
fn prefer_digital_undefined(
    graph: &fsl_replay::DigitalStateGraph,
    decision: DigitalDecision,
    candidates: Vec<(usize, fsl_replay::GraphUndefined)>,
) -> DigitalDecision {
    let mut candidates = candidates;
    let Some((undefined_node, reading)) = candidates.drain(..).min_by_key(|(node, _)| *node) else {
        return decision;
    };
    let prior = match &decision {
        DigitalDecision::Holds(_) => false,
        DigitalDecision::Trap { initial, stem }
        | DigitalDecision::PathPair { initial, stem, .. } => {
            let start = graph.initials.get(*initial).copied();
            let end = stem
                .last()
                .and_then(|edge| graph.edges.get(*edge))
                .map(|edge| edge.to)
                .or(start);
            end.is_some_and(|node| node < undefined_node)
        }
        DigitalDecision::Undefined { .. } => true,
    };
    if prior {
        return decision;
    }
    let Some((initial, stem)) = digital_stem_to(graph, undefined_node) else {
        return decision;
    };
    DigitalDecision::Undefined {
        initial,
        stem,
        node: undefined_node,
        reading,
    }
}

fn digital_possible_paths(
    graph: &fsl_replay::DigitalStateGraph,
    target: &[bool],
) -> DigitalDecision {
    let mut paths = Vec::new();
    for (initial, &node) in graph.initials.iter().enumerate() {
        let Some(path) = digital_path_to(graph, node, target) else {
            return DigitalDecision::Trap {
                initial,
                stem: Vec::new(),
            };
        };
        paths.push((initial, path));
    }
    DigitalDecision::Holds(paths)
}

fn digital_always_possible_failure(
    graph: &fsl_replay::DigitalStateGraph,
    source: &[bool],
    target: &[bool],
) -> DigitalDecision {
    let reaches_target = digital_predecessors_of(graph, target);
    for (node, (&is_source, &can_reach)) in source.iter().zip(&reaches_target).enumerate() {
        if is_source && !can_reach {
            return digital_stem_to(graph, node)
                .map_or(DigitalDecision::Holds(Vec::new()), |(initial, stem)| {
                    DigitalDecision::Trap { initial, stem }
                });
        }
    }
    DigitalDecision::Holds(Vec::new())
}

fn digital_unique_path_failure(
    graph: &fsl_replay::DigitalStateGraph,
    source: &[bool],
    target: &[bool],
) -> DigitalDecision {
    for node in source
        .iter()
        .copied()
        .enumerate()
        .filter_map(|(node, yes)| yes.then_some(node))
    {
        let dfa = digital_determinize(graph, node, target);
        let words = digital_first_accepted_words(&dfa);
        if words.len() != 1 {
            let Some((initial, stem)) = digital_stem_to(graph, node) else {
                return DigitalDecision::Holds(Vec::new());
            };
            return match words.as_slice() {
                [first, second, ..] => match (
                    digital_path_for_word(graph, node, first, target),
                    digital_path_for_word(graph, node, second, target),
                ) {
                    (Some(first), Some(second)) => DigitalDecision::PathPair {
                        initial,
                        stem,
                        first,
                        second,
                    },
                    _ => DigitalDecision::Holds(Vec::new()),
                },
                _ => DigitalDecision::Trap { initial, stem },
            };
        }
    }
    DigitalDecision::Holds(Vec::new())
}

struct DigitalDfa {
    transitions: Vec<
        Vec<(
            filament_semantic_value::model_transition::ModelTransition,
            usize,
        )>,
    >,
    accepting: Vec<bool>,
}

fn digital_determinize(
    graph: &fsl_replay::DigitalStateGraph,
    start: usize,
    target: &[bool],
) -> DigitalDfa {
    let mut subsets = vec![digital_epsilon_closure(graph, vec![start])];
    let mut transitions = vec![Vec::new()];
    let mut accepting = vec![false];
    let mut at = 0;
    while at < subsets.len() {
        let subset = subsets[at].clone();
        let mut symbols: Vec<(
            filament_semantic_value::model_transition::ModelTransition,
            Vec<usize>,
        )> = Vec::new();
        for node in subset {
            accepting[at] |= target.get(node).copied().unwrap_or(false);
            for edge in graph.edges.iter().filter(|edge| edge.from == node) {
                let Some(symbol) = &edge.transition else {
                    continue;
                };
                if let Some((_, destinations)) = symbols.iter_mut().find(|(old, _)| old == symbol) {
                    destinations.push(edge.to);
                } else {
                    symbols.push((symbol.clone(), vec![edge.to]));
                }
            }
        }
        for (symbol, destinations) in symbols {
            let next = digital_epsilon_closure(graph, destinations);
            let target_state = subsets
                .iter()
                .position(|old| *old == next)
                .unwrap_or_else(|| {
                    let index = subsets.len();
                    subsets.push(next);
                    transitions.push(Vec::new());
                    accepting.push(false);
                    index
                });
            transitions[at].push((symbol, target_state));
        }
        at += 1;
    }
    DigitalDfa {
        transitions,
        accepting,
    }
}

fn digital_epsilon_closure(
    graph: &fsl_replay::DigitalStateGraph,
    starts: Vec<usize>,
) -> Vec<usize> {
    let mut seen = vec![false; graph.nodes.len()];
    let mut queue = std::collections::VecDeque::new();
    for start in starts {
        if let Some(mark) = seen.get_mut(start) {
            if !*mark {
                *mark = true;
                queue.push_back(start);
            }
        }
    }
    while let Some(node) = queue.pop_front() {
        for edge in graph
            .edges
            .iter()
            .filter(|edge| edge.from == node && edge.transition.is_none())
        {
            if let Some(mark) = seen.get_mut(edge.to) {
                if !*mark {
                    *mark = true;
                    queue.push_back(edge.to);
                }
            }
        }
    }
    seen.iter()
        .enumerate()
        .filter_map(|(node, yes)| yes.then_some(node))
        .collect()
}

fn digital_first_accepted_words(
    dfa: &DigitalDfa,
) -> Vec<Vec<filament_semantic_value::model_transition::ModelTransition>> {
    let mut can_accept = dfa.accepting.clone();
    loop {
        let mut changed = false;
        for (from, outgoing) in dfa.transitions.iter().enumerate() {
            if !can_accept[from] && outgoing.iter().any(|(_, to)| can_accept[*to]) {
                can_accept[from] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let max_len = dfa.transitions.len().saturating_mul(2).saturating_add(2);
    let mut queue = std::collections::VecDeque::from([(0_usize, Vec::new())]);
    let mut words = Vec::new();
    while let Some((state, word)) = queue.pop_front() {
        if dfa.accepting[state] {
            words.push(word.clone());
            if words.len() == 2 {
                break;
            }
        }
        if word.len() >= max_len {
            continue;
        }
        for (symbol, next_state) in &dfa.transitions[state] {
            if can_accept[*next_state] {
                let mut next = word.clone();
                next.push(symbol.clone());
                queue.push_back((*next_state, next));
            }
        }
    }
    words
}

fn digital_path_for_word(
    graph: &fsl_replay::DigitalStateGraph,
    start: usize,
    word: &[filament_semantic_value::model_transition::ModelTransition],
    target: &[bool],
) -> Option<Vec<usize>> {
    let mut seen = vec![vec![false; word.len() + 1]; graph.nodes.len()];
    seen.get_mut(start)?.get_mut(0).map(|value| *value = true)?;
    let mut paths = std::collections::VecDeque::from([(start, 0_usize, Vec::new())]);
    while let Some((node, at, path)) = paths.pop_front() {
        if at == word.len() && target.get(node).copied().unwrap_or(false) {
            return Some(path);
        }
        for (edge_index, edge) in graph
            .edges
            .iter()
            .enumerate()
            .filter(|(_, edge)| edge.from == node)
        {
            let next_at = match &edge.transition {
                None => at,
                Some(symbol) if word.get(at) == Some(symbol) => at + 1,
                Some(_) => continue,
            };
            if seen.get(edge.to)?.get(next_at).copied()? {
                continue;
            }
            seen[edge.to][next_at] = true;
            let mut next_path = path.clone();
            next_path.push(edge_index);
            paths.push_back((edge.to, next_at, next_path));
        }
    }
    None
}

fn digital_predecessors_of(graph: &fsl_replay::DigitalStateGraph, target: &[bool]) -> Vec<bool> {
    let mut reaches = target.to_vec();
    let mut queue: std::collections::VecDeque<usize> = reaches
        .iter()
        .enumerate()
        .filter_map(|(index, yes)| yes.then_some(index))
        .collect();
    while let Some(node) = queue.pop_front() {
        for edge in graph.edges.iter().filter(|edge| edge.to == node) {
            if let Some(mark) = reaches.get_mut(edge.from) {
                if !*mark {
                    *mark = true;
                    queue.push_back(edge.from);
                }
            }
        }
    }
    reaches
}

fn digital_stem_to(
    graph: &fsl_replay::DigitalStateGraph,
    target: usize,
) -> Option<(usize, Vec<usize>)> {
    for (initial, &start) in graph.initials.iter().enumerate() {
        let mut parent = vec![None; graph.nodes.len()];
        let mut seen = vec![false; graph.nodes.len()];
        *seen.get_mut(start)? = true;
        let mut queue = std::collections::VecDeque::from([start]);
        while let Some(node) = queue.pop_front() {
            if node == target {
                let mut path = Vec::new();
                let mut at = target;
                while at != start {
                    let (previous, edge) = parent.get(at).copied().flatten()?;
                    path.push(edge);
                    at = previous;
                }
                path.reverse();
                return Some((initial, path));
            }
            for (edge_index, edge) in graph
                .edges
                .iter()
                .enumerate()
                .filter(|(_, edge)| edge.from == node)
            {
                if !seen.get(edge.to).copied().unwrap_or(true) {
                    seen[edge.to] = true;
                    parent[edge.to] = Some((node, edge_index));
                    queue.push_back(edge.to);
                }
            }
        }
    }
    None
}

fn digital_model_path(
    timed: &TimedSystem<'_, '_>,
    graph: &fsl_replay::DigitalStateGraph,
    initial: usize,
    edges: &[usize],
) -> Result<fsl_replay::ModelPath, ()> {
    Ok(fsl_replay::ModelPath {
        initial: u32::try_from(initial).map_err(|_| ())?,
        steps: digital_model_steps(timed, graph, edges)?,
    })
}

fn digital_model_steps(
    timed: &TimedSystem<'_, '_>,
    graph: &fsl_replay::DigitalStateGraph,
    edges: &[usize],
) -> Result<Vec<fsl_replay::ModelStep>, ()> {
    let mut delay = filament_exact::Rational::from_integer(filament_exact::Integer::zero());
    let mut steps = Vec::new();
    for &index in edges {
        let edge = graph.edges.get(index).ok_or(())?;
        let Some(transition) = edge.transition.as_ref() else {
            delay = delay.add(&graph.unit);
            continue;
        };
        let post_state = timed
            .state_key(graph.nodes.get(edge.to).ok_or(())?)
            .map_err(|_| ())?;
        steps.push(fsl_replay::ModelStep {
            transition: transition.clone(),
            post_state,
            delay: Some(delay.clone()),
        });
        delay = filament_exact::Rational::from_integer(filament_exact::Integer::zero());
    }
    Ok(steps)
}

#[implements("FR-1051-AC-22")]
fn digital_closed_refusal(timed: &TimedSystem<'_, '_>) -> Option<Refusal> {
    let locus = fsl_replay::digital_closed_constraint(timed)?;
    let mut detail = serde_json::Map::new();
    match locus {
        fsl_semantics::check::TimedSite::Source(span) => {
            detail.insert(
                "strict_constraint".to_owned(),
                serde_json::json!({"start": span.start, "end": span.end}),
            );
        }
        fsl_semantics::check::TimedSite::PackageOrigin(node) => {
            detail.insert(
                "strict_constraint".to_owned(),
                serde_json::json!({"package_node": node.to_string()}),
            );
        }
    }
    Some(Refusal::declined_with_detail(
        fsl_replay::ProofRefusalCause::InvalidInput,
        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        filament_semantic_value::catalog::CatalogCode::new(
            "invalid_runtime_input",
            "strict-clock-constraint",
        ),
        detail,
    ))
}

/// The instances a timed state-graph item runs over, `None` alone for a claim
/// with no `over` parameter, or the report that settles the item before any
/// run (FR-125 "Instancing", by the timed outcome layer).
#[implements("FR-125-AC-7", "FR-125-AC-13")]
fn timed_instances(
    read: &Run<'_, '_>,
    system: &ModelSystem<'_>,
    initial_states: usize,
) -> Result<Vec<Option<ModelInstance>>, Box<EngineReport>> {
    let vacuous = |vacuity: TimedVacuity| {
        no_timed_graph_decision(read, undecided_cause(&ZoneUndecided::from(vacuity)))
    };
    let Some(parameter) = read.claim.over() else {
        return if initial_states == 0 {
            Err(Box::new(vacuous(TimedVacuity::NoInitialState)))
        } else {
            Ok(vec![None])
        };
    };
    let over = system.claim_instances(&ValueType::Reference(parameter.object().clone()));
    match claim_start(initial_states, over) {
        Ok(Ok(instances)) => Ok(instances.as_slice().iter().cloned().map(Some).collect()),
        Ok(Err(vacuity)) => Err(Box::new(vacuous(vacuity))),
        Err(refusal) => Err(Box::new(EngineReport::Refused(subject_refusal(
            &TimedSubjectRefusal::NotSimulated(refusal),
        )))),
    }
}

fn no_timed_graph_decision(
    read: &Run<'_, '_>,
    cause: fsl_replay::InconclusiveCause,
) -> EngineReport {
    let method = fsl_replay::StateGraphMethod {
        limits: read.form.limits,
        max_depth: read
            .form
            .max_depth
            .and_then(|depth| u64::try_from(depth).ok()),
        seed: read.form.seed.unwrap_or_default(),
        state_constraint: read.form.reductions.constraint.is_some(),
    };
    undecided(cause, &method, read.form.witness_samples.unwrap_or(1))
}

#[implements(
    "FR-852-AC-2",
    "FR-852-AC-8",
    "FR-852-AC-9",
    "FR-852-AC-10",
    "FR-852-AC-11",
    "FR-852-AC-16",
    "FR-852-AC-17",
    "FR-852-AC-18",
    "FR-852-AC-19",
    "FR-852-AC-24",
    "FR-852-AC-25",
    "FR-852-AC-26",
    "FR-852-AC-27",
    "FR-852-AC-32",
    "FR-852-AC-34",
    "FR-621-AC-25"
)]
#[implements("FR-1051-AC-4")]
#[implements("FR-621-AC-37")]
fn run_timed(
    read: &Run<'_, '_>,
    cancel: &Cancel,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    output_owner: &mut OutputAdmission,
) -> EngineReport {
    let Some(model) = read
        .input
        .time_sources
        .first()
        .map(|source| source.model().to_owned())
    else {
        return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
    };
    let simulation = read.simulation();
    let system = match ModelSystem::new(simulation.clone()) {
        Ok(system) => system,
        Err(failure) => return EngineReport::Refused(super::items::admission(&failure)),
    };
    let max_clocks = read
        .form
        .max_clocks
        .unwrap_or(fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS);
    let native_reading = fsl_replay::TimedReplay {
        model: model.clone(),
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        max_clocks,
        digital: false,
    };
    accounting::update(accounting, |record| {
        record.set_limit(
            fsl_replay::ModelCheckLimit::MaxClocks.as_str(),
            max_clocks.get(),
        )?;
        if let Some(constraint) = resolved_constraint(read, &system) {
            record.set_constraint(constraint)?;
        }
        Ok(())
    });
    let timed = match TimedSystem::with_max_clocks(&system, &model, max_clocks) {
        Ok(timed) => timed,
        Err(refusal) => return EngineReport::Refused(subject_refusal(&refusal)),
    };
    let initial_count = match timed.initial() {
        Ok(initials) => initials.len(),
        Err(stop) => return EngineReport::Refused(super::items::native_construction(stop)),
    };
    let instances = match timed_instances(read, &system, initial_count) {
        Ok(instances) => instances,
        Err(settled) => return *settled,
    };
    let bounds = super::timed_item::zone_bounds(read.form, read.limits.engines);
    let limits = super::timed_item::zone_limits(&bounds);
    accounting::update(accounting, |record| {
        crate::analyze::settlement::accounting::zone_limits(record, limits)?;
        record.set_limit(
            fsl_replay::ModelCheckLimit::MaxCandidates.as_str(),
            read.form.max_candidates,
        )
    });
    let graph = match explore_timed_state_graph(&timed, limits, cancel) {
        Ok(graph) => graph,
        Err(refusal) => return stopped(refusal, read, cancel),
    };
    let occurrence = match read.claim.occurrence() {
        Some(occurrence) => occurrence.clone(),
        None => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
    };
    let mut fold = match instance_report_fold(instances.len()) {
        Ok(fold) => fold,
        Err(report) => return *report,
    };
    for instance in instances {
        let mut over = match (read.claim.over(), instance.as_ref()) {
            (None, None) => None,
            (Some(parameter), Some(instance)) => {
                match system.written_reference(parameter.object().clone(), instance) {
                    Ok(reference) => Some(reference),
                    Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
                }
            }
            _ => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        };
        let decision = match crate::zone_check::decide_timed_state_graph_with_constraint(
            &timed,
            &graph,
            read.claim,
            over.as_ref(),
            read.form.reductions.constraint.as_deref(),
            limits,
            cancel,
        ) {
            Ok(decision) => decision,
            Err(refusal) => return stopped(refusal, read, cancel),
        };
        let held = matches!(decision, TimedStateGraphDecision::Holds { .. });
        let undefined_decision = matches!(decision, TimedStateGraphDecision::Undefined { .. });
        let form = certificate_form(read.claim.form());
        let ef_nodes = match &decision {
            TimedStateGraphDecision::Holds { ef_nodes, .. }
            | TimedStateGraphDecision::Refuted { ef_nodes, .. }
            | TimedStateGraphDecision::Undefined { ef_nodes, .. } => ef_nodes,
            // A later instance may still be refuted with a counterexample.
            TimedStateGraphDecision::Unwritten { .. } => {
                fold.push(InstanceVerdict::NotProved(None));
                continue;
            }
        };
        let obligation = ItemObligation {
            subject: (),
            kind: ObligationKind::StateGraphAuthored(occurrence.clone()),
            reductions: ObligationReductions::default(),
        };
        let stored = match crate::zone_check::state_graph_certificate(
            &timed,
            &graph,
            obligation.clone(),
            form,
            ef_nodes,
        ) {
            Ok(certificate) => certificate,
            Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        };
        let Ok(certificate) = fsl_replay::read_stored_certificate(&stored) else {
            return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
        };
        let Some(subject) = fsl_replay::checked_subject(&simulation, Vec::new()) else {
            return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
        };
        let checker_limits = super::timed_item::certificate_limits(&bounds);
        accounting::update(accounting, |record| {
            accounting::zone_checker(record, checker_limits)
        });
        let certificate_request = match super::items::zone_certificate_with_provision(
            ZoneCertificateRequest {
                identity: system.identity_limits(),
                subject,
                package_provision: Ok(None),
                model: &model,
                max_clocks,
                item: CertifiedItem::StateGraph {
                    claim: read.claim,
                    over: over.as_ref(),
                },
            },
            cancel,
        ) {
            Ok(request) => request,
            Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        };
        let check = fsl_replay::check_state_graph_certificate(
            certificate_request,
            &obligation,
            &certificate,
            checker_limits,
            cancel,
        );
        let check = match check {
            Ok(checked) => checked,
            Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        };
        if matches!(check.verdict(), ZoneCertificateVerdict::Stopped(_)) {
            let (ZoneCertificateVerdict::Stopped(cause), _) = check.into_observations() else {
                unreachable!("the observed stopped verdict belongs to the same completion")
            };
            return EngineReport::Refused(Refusal::Incomplete(cause));
        }
        // ADR-018 UE-6: an undefined model-side expression at a reachable
        // state refutes the item as an undefined claim. The zone certificate
        // for that state is accepted, not rejected, so an `Undefined` decision
        // is let through with an accepted certificate and its evidence reaches
        // replay, which reproduces the undefined reading.
        let undefined_accepted = !held
            && undefined_decision
            && matches!(check.verdict(), ZoneCertificateVerdict::Accepted);
        let confirmed =
            undefined_accepted || checker_confirms(held, check.verdict(), check.decision());
        if !confirmed {
            return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
        }
        let evidence = match timed_evidence(&timed, &graph, read.claim, decision, instance.clone())
        {
            Ok(evidence) => evidence,
            Err(refusal) => return stopped(refusal, read, cancel),
        };
        let record = if held {
            let method = fsl_replay::StateGraphMethod {
                limits: read.form.limits,
                max_depth: read
                    .form
                    .max_depth
                    .and_then(|depth| u64::try_from(depth).ok()),
                seed: read.form.seed.unwrap_or_default(),
                state_constraint: read.form.reductions.constraint.is_some(),
            };
            let replay = evidence.as_ref().map(|evidence| {
                let candidate = evidence.clone();
                graph_replay_data(read, &candidate, Some(&stored), false, cancel, output_owner)
                    .map_err(|failure| *failure)
            });
            fsl_replay_settle::model_check::graph_settle::settle_timed_graph_completion(
                check,
                &method,
                read.form.witness_samples.unwrap_or(1),
                &native_reading,
                replay,
                cancel,
                output_owner,
            )
            .map_err(|(_, refusal)| Box::new(refusal))
            .and_then(|(record, _)| {
                record.ok_or_else(|| {
                    Box::new(ReplayRefusal::Fault(InternalFault::new(
                        "analyze",
                        "graph-evidence-reproduced",
                    )))
                })
            })
        } else {
            drop(check);
            checked_native_graph_record(
                read,
                evidence.as_ref(),
                &mut over,
                (Some(&stored), &native_reading),
                None,
                cancel,
                output_owner,
            )
        };
        let record = match record {
            Ok(record) => record,
            Err(refusal) => {
                if super::is_replay_materialization_failure(refusal.as_ref()) {
                    return EngineReport::Refused(Refusal::ReplayMaterialization(refusal));
                }
                let allocation = super::document::effect_decision::ReplayAllocation::default();
                let _: Result<(), _> = allocation.capture(Err(*refusal));
                return allocation.report().unwrap_or_else(|| {
                    EngineReport::Refused(Refusal::Failed(super::items::BROKEN))
                });
            }
        };
        let wire = evidence
            .as_ref()
            .map(|evidence| evidence_wire(read, evidence, over.as_ref()))
            .transpose();
        let wire = match wire {
            Ok(wire) => wire,
            Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        };
        let certificate_document = serde_json::json!({
            "state_graph": {
                "form": form.as_str(),
                "ef_nodes": certificate
                    .state_graph
                    .as_ref()
                    .map_or_else(Vec::new, |part| part.ef_nodes.clone())
            }
        });
        let Ok(selected_instance) = item_instance(&record, read.claim, over.as_ref()) else {
            return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
        };
        let report = GraphReport {
            backend_instance: None,
            backend_counterexample: None,
            backend_evidence: None,
            record,
            instance: selected_instance,
            exploration: fsl_replay::RunStats {
                product_states: graph.stats.symbolic_states,
                product_edges: graph.stats.retained_edges,
                ..fsl_replay::RunStats::default()
            },
            counterexample: (!held).then(|| wire.clone()).flatten(),
            evidence: held.then(|| wire.clone()).flatten(),
            certificate_document: Some(certificate_document),
            checker: Some(CertificateChecker::Zone),
        };
        if fold.push(instance_report(report, held)) == InstanceRecordStep::Stop {
            break;
        }
    }
    super::reference_output::graph(&system, combined_report(read, fold), cancel)
}

/// The shared fold over `count` instances of a timed state-graph item.
type ReportFold = InstanceFold<Option<Box<GraphReport>>>;

fn instance_report_fold(count: usize) -> Result<ReportFold, Box<EngineReport>> {
    NonZeroUsize::new(count)
        .map(InstanceFold::new)
        .ok_or_else(|| Box::new(EngineReport::Refused(Refusal::Failed(super::items::BROKEN))))
}

/// One instance's report as its verdict.
fn instance_report(report: GraphReport, held: bool) -> InstanceVerdict<Option<Box<GraphReport>>> {
    let report = Some(Box::new(report));
    if held {
        InstanceVerdict::Proved(report)
    } else {
        InstanceVerdict::Refuted(report)
    }
}

/// FR-621: the first refuted instance's report; otherwise, where an
/// instance's lasso was not written, that undecided end; otherwise the first
/// instance's proof.
#[implements("FR-621-AC-9")]
fn combined_report(read: &Run<'_, '_>, fold: ReportFold) -> EngineReport {
    let report = match fold.finish() {
        Ok(Combined::Refuted { outcome, .. }) => outcome,
        Ok(Combined::Proved { proofs }) => proofs.into_iter().next().flatten(),
        Ok(Combined::NotProved { .. }) => {
            return no_timed_graph_decision(
                read,
                fsl_replay::InconclusiveCause::LassoNotConcretized,
            );
        }
        Ok(Combined::Stopped { .. }) | Err(_) => None,
    };
    report.map_or_else(
        || EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        EngineReport::StateGraph,
    )
}

fn certificate_form(form: &StateGraphForm) -> StateGraphCertificateForm {
    match form.view() {
        StateGraphFormView::Possible { .. } => StateGraphCertificateForm::Possible,
        StateGraphFormView::AlwaysPossible { .. } => StateGraphCertificateForm::AlwaysPossible,
        StateGraphFormView::UniquePath { .. } => StateGraphCertificateForm::UniquePath,
    }
}

/// A timed exploration or decision that returned no verdict.
fn stopped(refusal: ZoneCheckRefusal, read: &Run<'_, '_>, cancel: &Cancel) -> EngineReport {
    let incomplete = |cause| EngineReport::Refused(Refusal::Incomplete(cause));
    let broken = || EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
    match refusal {
        ZoneCheckRefusal::NativeConstruction(stop) => {
            EngineReport::Refused(super::items::native_construction(stop))
        }
        ZoneCheckRefusal::Stopped(ZoneStop::LimitReached(limit)) => {
            let (limit, value) = match limit {
                ZoneCheckLimit::MaxSymbolicStates(value) => {
                    // FR-852: the item's own `max_states` keeps its name.
                    let stated = read
                        .form
                        .requested_limits
                        .contains(&fsl_replay::ModelCheckLimit::MaxStates);
                    let limit = if stated {
                        fsl_replay::ModelCheckLimit::MaxStates
                    } else {
                        fsl_replay::ModelCheckLimit::ZoneMaxSymbolicStates
                    };
                    (limit, value)
                }
                ZoneCheckLimit::MaxSymbolicTransitions(value) => (
                    fsl_replay::ModelCheckLimit::ZoneMaxSymbolicTransitions,
                    value,
                ),
                ZoneCheckLimit::MaxAutomatonStates(value) => {
                    (fsl_replay::ModelCheckLimit::ZoneMaxAutomatonStates, value)
                }
                ZoneCheckLimit::MaxZoneBytes(value) => {
                    (fsl_replay::ModelCheckLimit::ZoneMaxZoneBytes, value)
                }
                ZoneCheckLimit::MaxClocks(value) => (fsl_replay::ModelCheckLimit::MaxClocks, value),
            };
            incomplete(fsl_replay::IncompleteCause::LimitReached {
                limit,
                value,
                required: None,
            })
        }
        ZoneCheckRefusal::Stopped(ZoneStop::Cancelled) => match cancel.cause() {
            Some(source) => incomplete(fsl_replay::IncompleteCause::Cancelled { source }),
            None => broken(),
        },
        _ => broken(),
    }
}

#[implements(
    "FR-852-AC-8",
    "FR-852-AC-9",
    "FR-852-AC-10",
    "FR-852-AC-11",
    "FR-852-AC-17",
    "FR-852-AC-25"
)]
fn timed_evidence(
    timed: &TimedSystem<'_, '_>,
    graph: &crate::zone_check::TimedStateGraph,
    claim: &CheckedStateGraphClaim,
    decision: TimedStateGraphDecision,
    over: Option<ModelInstance>,
) -> Result<Option<GraphEvidence>, crate::zone_check::ZoneCheckRefusal> {
    let over: Vec<_> = over.into_iter().collect();
    match decision {
        TimedStateGraphDecision::Holds { witness_paths, .. }
            if matches!(claim.form().view(), StateGraphFormView::Possible { .. }) =>
        {
            let paths = witness_paths
                .into_iter()
                .map(|path| (WitnessPath::Path(path), fsl_replay::WitnessSource::Explored))
                .collect();
            Ok(Some(GraphEvidence::Witness { paths, over }))
        }
        TimedStateGraphDecision::Holds { .. } | TimedStateGraphDecision::Unwritten { .. } => {
            Ok(None)
        }
        TimedStateGraphDecision::Refuted { stem, paths, .. } => Ok(Some(match paths {
            Some((first, second)) => GraphEvidence::PathPair {
                stem,
                first,
                second,
                over,
            },
            None => GraphEvidence::Trap {
                stem,
                closure: TrapClosure::StateGraph,
                over,
            },
        })),
        TimedStateGraphDecision::Undefined {
            stem,
            node,
            reading,
            ..
        } => {
            let stem = model_path(timed, graph, &stem, node)?;
            let mut reading = reading;
            reading.state_key = timed_path_state_key(timed, &stem)?;
            Ok(Some(GraphEvidence::Undefined {
                stem,
                undefined: reading,
                over,
            }))
        }
    }
}

fn timed_path_state_key(
    timed: &TimedSystem<'_, '_>,
    path: &fsl_replay::ModelPath,
) -> Result<fsl_eval::simulation::StateKey, ZoneCheckRefusal> {
    if let Some(step) = path.steps.last() {
        return Ok(step.post_state.clone());
    }
    let initial_states = timed.initial()?;
    let initial = initial_states
        .get(path.initial as usize)
        .ok_or(ZoneCheckRefusal::Fault("state-graph-undefined-initial"))?;
    timed
        .state_key(initial)
        .map_err(|_| ZoneCheckRefusal::Fault("state-graph-undefined-key"))
}

fn model_path(
    timed: &TimedSystem<'_, '_>,
    graph: &crate::zone_check::TimedStateGraph,
    edges: &[usize],
    endpoint: usize,
) -> Result<fsl_replay::ModelPath, crate::zone_check::ZoneCheckRefusal> {
    let initial_node = edges
        .first()
        .and_then(|&edge| graph.edges.get(edge).map(|edge| edge.from))
        .unwrap_or(endpoint);
    let initial = graph
        .initials
        .iter()
        .position(|&node| node == initial_node)
        .ok_or(crate::zone_check::ZoneCheckRefusal::Fault(
            "state-graph-path-initial",
        ))?;
    Ok(fsl_replay::ModelPath {
        initial: u32::try_from(initial)
            .map_err(|_| crate::zone_check::ZoneCheckRefusal::Fault("state-graph-initial"))?,
        steps: crate::zone_check::concretise_timed_state_graph_path(timed, graph, edges)?,
    })
}

/// The FR-393 evidence an instance's outcome settles from, bound to the
/// instance it was found for.
fn evidence_of(
    system: &ModelSystem<'_>,
    claim: &CheckedStateGraphClaim,
    instance: &StateGraphInstanceOutcome,
) -> Option<GraphEvidence> {
    let over: Vec<_> = bound_instance(system, claim, instance.over.as_ref())?
        .into_iter()
        .collect();
    let witnesses = |paths: &[fsl_replay::GraphWitness]| {
        paths
            .iter()
            .map(|found| (WitnessPath::Path(found.path.clone()), found.source.clone()))
            .collect()
    };
    match &instance.outcome {
        StateGraphOutcome::Witnessed { paths, .. }
        | StateGraphOutcome::WitnessedUnchecked { paths, .. }
        | StateGraphOutcome::HoldsReduced {
            witnesses: Some(paths),
            ..
        } => Some(GraphEvidence::Witness {
            paths: witnesses(paths),
            over: over.clone(),
        }),
        StateGraphOutcome::Trapped { stem } => Some(GraphEvidence::Trap {
            stem: stem.clone(),
            closure: TrapClosure::StateGraph,
            over: over.clone(),
        }),
        StateGraphOutcome::PathPair {
            stem,
            first,
            second,
        } => Some(GraphEvidence::PathPair {
            stem: stem.clone(),
            first: first.clone(),
            second: second.clone(),
            over: over.clone(),
        }),
        StateGraphOutcome::Undefined { stem, undefined } => Some(GraphEvidence::Undefined {
            stem: stem.clone(),
            undefined: undefined.clone(),
            over: over.clone(),
        }),
        _ => None,
    }
}

/// The instance `reference` is the binding of: `Some(None)` for a claim with
/// no `over` parameter, `None` when the reference names no instance.
#[implements("FR-125-AC-13", "FR-125-AC-23")]
fn bound_instance(
    system: &ModelSystem<'_>,
    claim: &CheckedStateGraphClaim,
    reference: Option<&ObjectReference>,
) -> Option<Option<ModelInstance>> {
    let (Some(over), Some(reference)) = (claim.over(), reference) else {
        return Some(None);
    };
    system
        .claim_instances(&ValueType::Reference(over.object().clone()))
        .ok()?
        .as_slice()
        .iter()
        .find(|instance| {
            system
                .written_reference(over.object().clone(), instance)
                .is_ok_and(|bound| &bound == reference)
        })
        .cloned()
        .map(Some)
}

/// Where a run's evidence replays from.
#[derive(Clone, Copy)]
enum Source<'a> {
    /// The source route: the checked package, recompiled from its
    /// provision.
    Checked {
        package: &'a CheckedPackage,
        provision: &'a SourceProvision,
    },
    /// The package route (FR-940): the admitted package bytes and the
    /// handoff supply, never a source provision.
    Bytes {
        package_bytes: &'a [u8],
        supply: fsl_replay::HandoffSupply<'a>,
        input: &'a PackageModelInput<'a>,
    },
}

#[implements("FR-621-AC-37")]
fn resolved_constraint(
    read: &Run<'_, '_>,
    system: &ModelSystem<'_>,
) -> Option<fsl_package::CheckedNodeId> {
    let name = read.form.reductions.constraint.as_deref()?;
    let key = system.constraint_node(name)?;
    Some(fsl_package::wire_id::structural_id(&key))
}

/// The FSpec FR-393 document of `evidence`: the one writer both the record and
/// the replayed envelope use. An undefined arm's `locus` is the occurrence of
/// the expression with no value.
fn evidence_wire(
    read: &Run<'_, '_>,
    evidence: &GraphEvidence,
    over: Option<&ObjectReference>,
) -> Result<serde_json::Value, fsl_replay::CounterexampleWireError> {
    let locus = match read.source {
        Source::Checked { package, .. } => {
            fsl_replay::graph_undefined_occurrence(package, evidence, read.claim.occurrence())
        }
        Source::Bytes { input, .. } => {
            fsl_replay::package_graph_undefined_occurrence(input, evidence, read.claim.occurrence())
        }
    };
    fsl_replay::graph_evidence_wire(
        evidence,
        property_form(read.claim.form()),
        read.claim.over().map(|over| over.name()),
        over,
        locus.as_ref(),
    )
}

/// FR-170's replay of an instance's evidence over the same source.
#[implements("FR-255-AC-49", "FSpec-FR-461-AC-16")]
fn graph_replay_data<'a>(
    read: &Run<'_, 'a>,
    evidence: &GraphEvidence,
    certificate: Option<&fsl_replay::StoredZoneCertificate<ItemObligation<()>>>,
    digital: bool,
    cancel: &Cancel,
    output_owner: &mut OutputAdmission,
) -> Result<fsl_replay::GraphReplayData<'a>, Box<ReplayRefusal>> {
    let fault =
        |cause: &'static str| Box::new(ReplayRefusal::Fault(InternalFault::new("analyze", cause)));
    let occurrence = read
        .claim
        .occurrence()
        .cloned()
        .ok_or_else(|| fault("graph-claim-occurrence"))?;
    let node = occurrence.node().clone();
    let obligation = ObligationIdentity::new(node.clone(), None, 0);
    let subject_obligation = ItemObligation {
        subject: SubjectIdentity::of(&ModelSubject {
            simulation: read.simulation(),
            proof_bounds: read.form.proof_bounds.clone(),
        }),
        kind: ObligationKind::StateGraphAuthored(occurrence.clone()),
        reductions: read.form.reductions.obligation_identity(),
    };
    let system = ModelSystem::new_with_cancel(read.simulation(), cancel)
        .map_err(|error| Box::new(ReplayRefusal::Admission(error)))?
        .with_identity_limits(read.form.limits.identity);
    system.cancel_plan_with(cancel);
    let over = match (read.claim.over(), evidence.over().first()) {
        (Some(parameter), Some(instance)) => Some(
            system
                .written_reference(parameter.object().clone(), instance)
                .map_err(|_| fault("graph-over-reference"))?,
        ),
        _ => None,
    };
    let document =
        evidence_wire(read, &evidence, over.as_ref()).map_err(|_| fault("graph-evidence-wire"))?;
    let document = filament_canonical::to_vec(&document, filament_canonical::Limits::new(u64::MAX))
        .map_err(|_| fault("graph-evidence-bytes"))?;
    let mut envelope = GraphEvidenceEnvelope::new(
        obligation.clone(),
        subject_obligation,
        occurrence,
        node,
        Vec::<ProfileSelection>::new(),
        read.limits.subject.meter,
        Vec::new(),
        fsl_foundation::BackendId::new(en1::BACKEND_ID),
        document,
    );
    if let Some(certificate) = certificate {
        envelope = envelope.with_zone_certificate(certificate.clone());
    }
    let route = match read.source {
        Source::Checked { package, provision } => fsl_replay::TraceReplayRoute::Source {
            bytes: provision.wire_entries(),
            dependencies: super::request::dependency_wires(package),
            emission_selections: super::clause_item::acquire_clock_selections(package, provision),
        },
        Source::Bytes {
            package_bytes,
            supply,
            ..
        } => fsl_replay::TraceReplayRoute::Package {
            bytes: package_bytes,
            supply,
        },
    };
    Ok(fsl_replay::GraphReplayData {
        expected_over: None,
        envelope,
        route,
        limits: read.limits.replay,
        stage_limits: read
            .limits
            .replay_stage_limits_with_zone_certificate(certificate.is_some()),
    })
}

/// Keep original acquisition and typed refusal order while the settlement
/// owner independently issues a refutation. The candidate copy is the same
/// copy previously passed to replay; its fields move into the native row.
#[implements("FR-289-AC-3", "FR-1051-AC-43")]
fn checked_native_graph_record(
    read: &Run<'_, '_>,
    evidence: Option<&GraphEvidence>,
    over: &mut Option<ObjectReference>,
    timed: (
        Option<&fsl_replay::StoredZoneCertificate<ItemObligation<()>>>,
        &fsl_replay::TimedReplay,
    ),
    holding: Option<(fsl_replay::ProofBasis, fsl_replay::Certification)>,
    cancel: &Cancel,
    output: &mut OutputAdmission,
) -> Result<StateGraphRecord, Box<ReplayRefusal>> {
    let method = fsl_replay::StateGraphMethod {
        limits: read.form.limits,
        max_depth: read
            .form
            .max_depth
            .and_then(|depth| u64::try_from(depth).ok()),
        seed: read.form.seed.unwrap_or_default(),
        state_constraint: read.form.reductions.constraint.is_some(),
    };
    let witness_samples = read.form.witness_samples.unwrap_or(1);
    let fault = || {
        Box::new(ReplayRefusal::Fault(InternalFault::new(
            "analyze",
            "graph-evidence-reproduced",
        )))
    };
    if let Some((basis, certification)) = holding {
        if let Some(evidence) = evidence {
            let checked =
                replay_instance(read, evidence.clone(), timed.0, timed.1, cancel, output)?;
            if !matches!(checked.settlement, GraphReplaySettlement::Reproduced) {
                return Err(fault());
            }
        }
        return Ok(StateGraphRecord::proved(
            basis,
            certification,
            &method,
            witness_samples,
        ));
    }
    let candidate = evidence.ok_or_else(fault)?.clone();
    let data = graph_replay_data(read, &candidate, timed.0, timed.1.digital, cancel, output)?;
    let selected = fsl_replay::checked_subject(&read.simulation(), read.form.proof_bounds.clone())
        .ok_or_else(|| {
            Box::new(ReplayRefusal::Fault(InternalFault::new(
                "analyze",
                "graph-checked-owner",
            )))
        })?;
    let outcome = match candidate {
        GraphEvidence::Trap { stem, .. } => StateGraphOutcome::Trapped { stem },
        GraphEvidence::PathPair {
            stem,
            first,
            second,
            ..
        } => StateGraphOutcome::PathPair {
            stem,
            first,
            second,
        },
        GraphEvidence::Undefined {
            stem, undefined, ..
        } => StateGraphOutcome::Undefined { stem, undefined },
        GraphEvidence::Witness { .. } => StateGraphOutcome::NoInstance,
    };
    let instance = StateGraphInstanceOutcome {
        over: over.take(),
        outcome,
        sampled: Vec::new(),
        walks_stopped: 0,
        boundary_states: 0,
    };
    let (record, original_over) =
        fsl_replay_settle::model_check::graph_settle::settle_graph_refutation(
            instance,
            (&method, &selected, read.claim),
            timed.1,
            witness_samples,
            Ok(data),
            cancel,
            output,
        )
        .map_err(Box::new)?;
    *over = original_over;
    record.ok_or_else(fault)
}

fn replay_instance(
    read: &Run<'_, '_>,
    evidence: GraphEvidence,
    certificate: Option<&fsl_replay::StoredZoneCertificate<ItemObligation<()>>>,
    reading: &fsl_replay::TimedReplay,
    cancel: &Cancel,
    output_owner: &mut OutputAdmission,
) -> Result<GraphReplayResult, Box<ReplayRefusal>> {
    let data = graph_replay_data(
        read,
        &evidence,
        certificate,
        reading.digital,
        cancel,
        output_owner,
    )?;
    let selected = fsl_replay::checked_subject(&read.simulation(), read.form.proof_bounds.clone())
        .ok_or_else(|| {
            Box::new(ReplayRefusal::Fault(InternalFault::new(
                "analyze",
                "graph-checked-owner",
            )))
        })?;
    let claim = read.claim.occurrence().ok_or_else(|| {
        Box::new(ReplayRefusal::Fault(InternalFault::new(
            "analyze",
            "graph-claim-occurrence",
        )))
    })?;
    data.check(
        &selected,
        None,
        claim,
        Some(reading),
        read.form.limits,
        cancel,
        output_owner,
    )
    .map_err(Box::new)
}

/// FR-850, FR-940: the EN-1 item over a state-graph claim on the package
/// route. The claim is the package form of the occurrence its `claim_names`
/// row names ([`PackageModelInput::state_graph_claim`]), the model system is
/// built from the package route's model-check input, every predicate is read
/// through the evaluator port, and an instance's evidence replays from the
/// package bytes and the handoff supply, never from a source provision.
pub struct PackageStateGraphSubject<'a> {
    input: ModelCheckInput<'a>,
    claim: CheckedStateGraphClaim,
    occurrence: OccurrenceKey,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    form: TemporalItem,
    package_bytes: &'a [u8],
    supply: fsl_replay::HandoffSupply<'a>,
    package_input: &'a PackageModelInput<'a>,
    #[cfg(feature = "test-support")]
    alter: Option<AlterEvidence>,
}

impl<'a> PackageStateGraphSubject<'a> {
    /// The subject of the state-graph claim at `key`.
    ///
    /// # Errors
    ///
    /// [`PendingClauseForm`] when the package does not select the claim or
    /// its facts do not rebuild it.
    pub fn new(
        package: &'a PackageModelInput<'a>,
        package_bytes: &'a [u8],
        supply: fsl_replay::HandoffSupply<'a>,
        binding: SubjectBinding<'a>,
        limits: AnalyzeLimits,
        key: &OccurrenceKey,
    ) -> Result<Self, PendingClauseForm> {
        let claim = package.state_graph_claim(
            key,
            filament_semantic_value::checking::CheckingLimits::default().nodes(),
        )?;
        Ok(Self {
            input: package.input(),
            claim,
            occurrence: key.clone(),
            binding,
            limits,
            form: TemporalItem::default(),
            package_bytes,
            supply,
            package_input: package,
            #[cfg(feature = "test-support")]
            alter: None,
        })
    }

    /// The same subject, whose instances replay from evidence that `alter`
    /// has changed. A reproduced replay of altered evidence is impossible
    /// unless the change keeps it true.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn altering_evidence(mut self, alter: AlterEvidence) -> Self {
        self.alter = Some(alter);
        self
    }

    /// The rebuilt claim.
    pub fn claim(&self) -> &CheckedStateGraphClaim {
        &self.claim
    }

    /// The same subject under the item's settings `form`.
    #[must_use]
    pub fn configured(mut self, form: TemporalItem) -> Self {
        self.form = form;
        self
    }

    /// The item that decides the claim as the source route's
    /// `state_graph_item` does.
    pub fn item(self, index: RequestIndex) -> AnalyzeItem<'a> {
        let key = self.occurrence.clone();
        let timed = !self.input.time_sources.is_empty();
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            Some(DeclarationFamily::TemporalTrace),
            fsl_route::Mode::Bounded,
            if timed {
                crate::zone_check::manifest::BACKEND_ID
            } else {
                en1::BACKEND_ID
            },
            move |cancel, _engine, _claim, _diagnostic, owner| {
                run(
                    &Run {
                        index,
                        source: Source::Bytes {
                            package_bytes: self.package_bytes,
                            supply: self.supply,
                            input: self.package_input,
                        },
                        input: &self.input,
                        binding: &self.binding,
                        limits: self.limits,
                        claim: &self.claim,
                        form: &self.form,
                        timed,
                        digital: false,
                        #[cfg(feature = "test-support")]
                        alter: self.alter,
                    },
                    owner,
                    cancel,
                )
            },
        )
        .claimed(key)
    }
}

/// The refusal a digital state graph's stop settles: a named limit is
/// `incomplete` with that limit; a graph that stops at a protocol expression
/// or step guard with no value is `incomplete` with unresolved dynamics, as a
/// graph the engine does not build (the route's refutation of it, ADR-018
/// UE-6, is its own ticket's); cancellation is `incomplete` with its cause.
fn graph_limit_refusal(limit: fsl_replay::DigitalGraphLimit, cancel: &Cancel) -> EngineReport {
    use fsl_replay::{DigitalGraphLimit, IncompleteCause, ModelCheckLimit};
    let limit_reached = |limit, value| {
        EngineReport::Refused(Refusal::Incomplete(IncompleteCause::LimitReached {
            limit,
            value,
            required: None,
        }))
    };
    match limit {
        DigitalGraphLimit::NativeConstruction(stop) => {
            EngineReport::Refused(super::items::native_construction(stop))
        }
        DigitalGraphLimit::States(value) => limit_reached(ModelCheckLimit::MaxStates, value),
        DigitalGraphLimit::Transitions(value) => {
            limit_reached(ModelCheckLimit::MaxTransitions, value)
        }
        DigitalGraphLimit::Clocks(value) => limit_reached(ModelCheckLimit::MaxClocks, value),
        DigitalGraphLimit::UndefinedGuard => {
            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::UnresolvedDynamics))
        }
        DigitalGraphLimit::Cancelled => match cancel.cause() {
            Some(source) => {
                EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Cancelled { source }))
            }
            None => EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        },
    }
}

/// Whether the certificate checker confirms the engine's answer: for a claim
/// the engine proved, an accepted certificate the checker decided holds; for
/// one it refuted, the checker's own decision that the claim is violated.
/// Never the rule a rejection names: the coverage checks reject a broken
/// certificate under the same rules.
#[implements("FR-852-AC-32")]
fn checker_confirms(
    held: bool,
    verdict: &ZoneCertificateVerdict,
    decision: Option<StateGraphCertificateDecision>,
) -> bool {
    match decision {
        Some(StateGraphCertificateDecision::Holds) => {
            held && matches!(verdict, ZoneCertificateVerdict::Accepted)
        }
        Some(StateGraphCertificateDecision::Violated) => !held,
        // An undefined predicate reading is refuted by `Undefined` evidence
        // (QSL-3478), and the checker's rejection of it carries no decision.
        None => {
            !held
                && matches!(
                    verdict,
                    ZoneCertificateVerdict::Rejected(refusal)
                        if refusal.rule == CertificateRule::PredicateUndefined
                )
        }
    }
}

#[cfg(test)]
mod tests {
    use fsl_replay::{
        CertificateLocus, CertificateMember, CertificateRejection, CertificateRule,
        StateGraphCertificateDecision, ZoneCertificateVerdict,
    };
    use ix_trace_rs::trace;

    use super::{checker_confirms, graph_limit_refusal};
    use super::{Cancel, EngineReport, Refusal};

    /// A rejection under a rule a violation also reports, with no decision
    /// of the checker's, confirms neither answer.
    #[trace("FR-852-AC-32")]
    #[test]
    fn a_rejection_without_a_decision_confirms_no_answer() {
        let accepted = ZoneCertificateVerdict::Accepted;
        let holds = Some(StateGraphCertificateDecision::Holds);
        let violated = Some(StateGraphCertificateDecision::Violated);
        for rule in [
            CertificateRule::SuccessorMissing,
            CertificateRule::InitialMissing,
            CertificateRule::CountBroken,
        ] {
            let rejected = ZoneCertificateVerdict::Rejected(CertificateRejection {
                rule,
                at: CertificateLocus::CertificateMember(CertificateMember::Nodes),
            });
            assert!(!checker_confirms(false, &rejected, None), "{rule:?}");
            assert!(!checker_confirms(true, &rejected, None), "{rule:?}");
            assert!(checker_confirms(false, &rejected, violated), "{rule:?}");
            assert!(!checker_confirms(true, &rejected, violated), "{rule:?}");
            assert!(!checker_confirms(true, &rejected, holds), "{rule:?}");
        }
        assert!(checker_confirms(true, &accepted, holds));
        assert!(!checker_confirms(false, &accepted, holds));
        assert!(!checker_confirms(true, &accepted, None));
    }

    /// FR-239-AC-11 (TC-710): a graph that stops at an expression with no
    /// value settles `incomplete`, unresolved dynamics, never `Failed`.
    #[trace("TC-710", "FR-239-AC-11")]
    #[test]
    fn an_undefined_guard_stop_settles_incomplete_unresolved_dynamics() {
        let report = graph_limit_refusal(
            fsl_replay::DigitalGraphLimit::UndefinedGuard,
            &Cancel::new(),
        );
        assert!(
            matches!(
                report,
                EngineReport::Refused(Refusal::Incomplete(
                    fsl_replay::IncompleteCause::UnresolvedDynamics
                ))
            ),
            "the undefined-guard stop is not incomplete unresolved dynamics"
        );
    }
}
