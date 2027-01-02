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
use crate::graph_replay_preparation::{prepare_graph_replay_data, GraphReplaySource as Source};
use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_exact::{Cancel, ObjectReference, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_engine_kernel::instance_records::InstanceFold;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelInstance, ModelSubject};
use fsl_eval::simulation::model::PackageModelInput;
use fsl_eval::simulation::model::{
    claim_start, ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem,
    PendingClauseForm, TimedSubjectRefusal, TimedSystem, TimedVacuity,
};
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::{RequestIndex, Setting};
use fsl_replay::outcome::accounting::{AccountingError, AccountingSettlement, ItemAccounting};
use fsl_replay::{
    CertificateChecker, CertificateRule, CertifiedItem, Combined, GraphEvidence,
    InstanceRecordStep, InstanceVerdict, ReplayRefusal, StateGraphCertificateDecision,
    StateGraphCertificateForm, StateGraphInstanceOutcome, StateGraphOutcome,
    StateGraphPropertyForm, StateGraphRecord, TerminalValue, TrapClosure, WitnessPath,
    ZoneCertificateRequest, ZoneCertificateVerdict,
};
use fsl_replay_base::model_check::graph_replay_request::GraphRunRequest;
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
use crate::model_check::manifest as en1;
use crate::model_check::{
    StateGraphItem, StateGraphPipelineRefusal, StateGraphRequest, StateGraphRun,
};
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

fn copy_proof_bounds(
    proof_bounds: &[fsl_foundation::bound::ProofBound],
    exec: &EvalContext<'_>,
) -> Result<Vec<fsl_foundation::bound::ProofBound>, filament_exact::Stop> {
    proof_bounds
        .iter()
        .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
        .collect()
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
pub(super) fn state_graph_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    key: &OccurrenceKey,
    index: RequestIndex,
    form: &'a TemporalItem,
    method: Option<&str>,
    certification: fsl_replay::CertificationPolicy,
) -> Option<AnalyzeItem<'a>> {
    state_graph_item_with_evidence(
        analysis, binding, limits, provision, key, index, form, method, certification, EvidenceMode::Checked,
    )
}

#[ix_trace_rs::string_edge]
pub(super) fn state_graph_item_with_evidence<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    key: &OccurrenceKey,
    index: RequestIndex,
    form: &'a TemporalItem,
    method: Option<&str>,
    certification: fsl_replay::CertificationPolicy,
    evidence_mode: EvidenceMode,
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
    let symbolic = if method == Some(en1::METHOD_SYMBOLIC_POSSIBLE) {
        SymbolicSelection::Required
    } else if method.is_none() {
        SymbolicSelection::Automatic
    } else {
        SymbolicSelection::Disabled
    };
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
                        symbolic,
                        certification,
                        evidence_mode,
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
    symbolic: SymbolicSelection,
    certification: fsl_replay::CertificationPolicy,
    evidence_mode: EvidenceMode,
    /// Alters an instance's evidence before its replay, so that a test can
    /// make one instance's replay disagree.
    #[cfg(feature = "test-support")]
    alter: Option<AlterEvidence>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum SymbolicSelection {
    Disabled,
    Automatic,
    Required,
}

#[derive(Clone, Copy, Debug)]
enum SymbolicDecline {
    IneligibleRequest,
    RequestedSampling,
    BelowMinDepth,
    SolverUnconfigured,
    SolverDeclined,
    ReplayRejected,
}

impl SymbolicDecline {
    #[implements("FR-628-AC-6")]
    fn reason(self) -> &'static str {
        match self {
            Self::IneligibleRequest => "ineligible-request",
            Self::RequestedSampling => "requested-sampling",
            Self::BelowMinDepth => "below-min-depth",
            Self::SolverUnconfigured => "solver-unconfigured",
            Self::SolverDeclined => "solver-declined",
            Self::ReplayRejected => "replay-rejected",
        }
    }
}

/// Only explicit exploration supplies the published walk count by default.
/// Explicit zero turns sampling off even when a seed or step bound is present.
#[cfg(unix)]
#[implements("FR-628-AC-6")]
fn sampling_requested(form: &TemporalItem, engines: &super::EngineBounds) -> bool {
    match form.witness_samples {
        Some(count) => count != 0,
        None => {
            form.seed.is_some()
                || engines.get(Setting::ModelCheckMaxWalkSteps).is_some()
                || form
                    .requested_limits
                    .contains(&fsl_replay::ModelCheckLimit::MaxWalkSteps)
                || form.limits.max_walk_steps != fsl_replay::DEFAULT_MAX_WALK_STEPS
                || form.limits.witness_samples != fsl_replay::DEFAULT_WITNESS_SAMPLES
        }
    }
}

#[cfg(unix)]
#[implements("FR-628-AC-6")]
fn try_symbolic(
    read: &Run<'_, '_>,
    system: &ModelSystem<'_>,
    request: &StateGraphRequest<'_>,
    limits: fsl_replay::ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<StateGraphRun, SymbolicDecline> {
    let horizon = request
        .max_depth
        .ok_or(SymbolicDecline::IneligibleRequest)?;
    if sampling_requested(read.form, &read.limits.engines) {
        return Err(SymbolicDecline::RequestedSampling);
    }
    if read.symbolic == SymbolicSelection::Automatic
        && horizon < en1::AUTOMATIC_SYMBOLIC_POSSIBLE_MIN_DEPTH
    {
        return Err(SymbolicDecline::BelowMinDepth);
    }
    let published = AnalyzeLimits::published(read.limits.deadline);
    if read.symbolic == SymbolicSelection::Disabled
        || read.timed
        || read.digital
        || !matches!(
            read.claim.form().view(),
            StateGraphFormView::Possible { .. }
        )
        || read.certification != fsl_replay::CertificationPolicy::AdmitAny
        || !request.reductions.selected().is_empty()
        || request.fingerprint.is_some()
        || request.spill_memory_ceiling_bytes.is_some()
        || !request.subject.proof_bounds.is_empty()
        || read.form.max_check_work.is_some()
        || read.form.smt_encoding.is_some()
        || read.form.smt_max_solver_steps.is_some()
        || read.form.smt_max_solver_time.is_some()
        || request.limits.identity != fsl_replay::ModelCheckLimits::default().identity
        || read.limits.value != published.value
        || read.limits.evaluation != published.evaluation
        // The item has absorbed both sampling settings. Every other override
        // still requires an engine that enforces it.
        || super::ENGINE_SETTINGS.iter().any(|&setting| {
            !matches!(
                setting,
                Setting::ModelCheckWitnessSamples | Setting::ModelCheckMaxWalkSteps
            ) && read.limits.engines.get(setting).is_some()
        })
        || !read.input.terminals.as_ref().is_ok_and(Vec::is_empty)
        || !read.input.probabilistic.random_parameters().is_empty()
    {
        return Err(SymbolicDecline::IneligibleRequest);
    }
    let solver = std::env::var_os("FSL_CVC5")
        .filter(|path| !path.is_empty())
        .ok_or(SymbolicDecline::SolverUnconfigured)?;
    fsl_engine_explicit::model_check::check_symbolic_possible(
        system,
        read.claim,
        limits,
        read.form.max_candidates,
        horizon,
        std::path::Path::new(&solver),
        exec,
    )
    .ok_or(SymbolicDecline::SolverDeclined)
    .map(|mut run| {
        run.seed = request.seed.unwrap_or(run.seed);
        run
    })
}

#[cfg(not(unix))]
fn try_symbolic(
    _: &Run<'_, '_>,
    _: &ModelSystem<'_>,
    _: &StateGraphRequest<'_>,
    _: fsl_replay::ModelCheckLimits,
    _: &mut EvalContext<'_>,
) -> Result<StateGraphRun, SymbolicDecline> {
    Err(SymbolicDecline::IneligibleRequest)
}

#[implements("FR-628-AC-6")]
fn symbolic_unavailable(decline: SymbolicDecline) -> EngineReport {
    EngineReport::Refused(Refusal::unsupported_with_detail(
        super::items::NOT_YET,
        serde_json::Map::from_iter([
            ("method".to_owned(), en1::METHOD_SYMBOLIC_POSSIBLE.into()),
            ("reason".to_owned(), decline.reason().into()),
        ]),
    ))
}

pub(super) fn symbolic_requested(item: &super::NegotiatedItem) -> bool {
    item.disposition
        .target()
        .is_some_and(|target| target.id().as_str() == en1::BACKEND_ID)
        && item
            .item
            .options
            .backend_options
            .get(crate::zone_check::manifest::METHOD)
            .is_some_and(|method| method == en1::METHOD_SYMBOLIC_POSSIBLE)
}

pub(super) fn refuse_symbolic_item<'a>(
    item: &super::ClaimItem,
    family: Option<DeclarationFamily>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new(
        item.request_index,
        item.kind,
        family,
        fsl_route::Mode::Bounded,
        en1::BACKEND_ID,
        |_| symbolic_unavailable(SymbolicDecline::IneligibleRequest),
    )
    .report_only()
    .claimed(item.claim.clone())
}

/// A change to the evidence an instance replays from.
#[cfg(feature = "test-support")]
pub type AlterEvidence = fn(&mut GraphEvidence);

impl<'a> Run<'_, 'a> {
    fn simulation(&self) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: self
                .input
                .clone()
                .with_session_limits(self.limits.evaluation),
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
                emit: self.limits.subject.emit,
            },
        }
    }
}

/// The counts of an explored graph (FR-621 `exploration`).
fn graph_counts(run: &StateGraphRun) -> fsl_replay::RunStats {
    fsl_replay::RunStats {
        product_states: run.graph.stats.nodes,
        product_edges: run.graph.stats.edges,
        depth: run.graph.stats.depth,
        ..fsl_replay::RunStats::default()
    }
}

#[implements("FR-621-AC-25", "FR-621-AC-37", "FR-621-AC-47")]
fn run(
    read: &Run<'_, '_>,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<EngineReport, AnalyzeRefusal> {
    let mut accounting = ItemAccounting::new(read.index, AccountingSettlement::Result);
    let root = read.limits.route_root(cancel);
    let mut exec = root.exec();
    let mut explored = None;
    let report = run_with_accounting(
        read,
        owner,
        cancel,
        &mut exec,
        &mut accounting,
        &mut explored,
    )?;
    if let EngineReport::Refused(Refusal::Incomplete(cause)) = &report {
        if let fsl_replay::IncompleteCause::Stopped { stop } = cause {
            accounting::update(&mut accounting, |record| {
                accounting::incomplete_stop(record, stop)
            });
        }
    }
    Ok(report
        .with_accounting(accounting)
        .with_exploration(explored))
}

#[implements("FR-621-AC-37")]
#[implements("FSpec-FR-331-AC-87")]
#[implements("FR-255-AC-49", "FR-628-AC-6")]
fn run_with_accounting(
    read: &Run<'_, '_>,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
    exec: &mut EvalContext<'_>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    explored: &mut Option<fsl_replay::RunStats>,
) -> Result<EngineReport, AnalyzeRefusal> {
    if read.digital {
        return Ok(run_digital(read, cancel, exec, accounting, owner));
    }
    if read.timed {
        if read.symbolic == SymbolicSelection::Required {
            return Ok(symbolic_unavailable(SymbolicDecline::IneligibleRequest));
        }
        return Ok(run_timed(read, cancel, exec, accounting, owner));
    }
    let Run { claim, form, .. } = *read;
    let system = match ModelSystem::new(read.simulation(), exec) {
        Ok(system) => system,
        Err(failure) => return Ok(EngineReport::Refused(super::items::admission(&failure))),
    };
    let mut model_limits = form.limits;
    if let Some(samples) = form.witness_samples {
        model_limits.witness_samples = samples;
    }
    let retained = read.limits.engines.item_budget(cancel);
    let search = read.limits.effective_model_check_search();
    let proof_bounds = match copy_proof_bounds(&form.proof_bounds, exec) {
        Ok(bounds) => bounds,
        Err(stop) => {
            return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                stop,
            )));
        }
    };
    let request = StateGraphRequest {
        fingerprint: search.fingerprint,
        spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
        subject: ModelSubject {
            simulation: read.simulation(),
            proof_bounds,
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
    // Keep the original sampling budget for explicit fallback, including a
    // retry after concrete replay rejects a symbolic proposal.
    let symbolic_limits = fsl_replay::ModelCheckLimits {
        witness_samples: 0,
        ..model_limits
    };
    let attempt = try_symbolic(read, &system, &request, symbolic_limits, exec);
    let (mut symbolic, mut selection) = match attempt {
        Ok(run) => {
            let reason = if read.symbolic == SymbolicSelection::Required {
                "required"
            } else {
                "automatic"
            };
            (Some(run), reason)
        }
        Err(decline) if read.symbolic == SymbolicSelection::Required => {
            return Ok(match exec.poll() {
                Ok(()) => symbolic_unavailable(decline),
                Err(stop) => EngineReport::Refused(Refusal::Incomplete(
                    fsl_replay::IncompleteCause::Stopped { stop },
                )),
            });
        }
        Err(decline) => (None, decline.reason()),
    };
    let mut explicit = Some(request);
    let (settled, used_symbolic) = loop {
        let used_symbolic = symbolic.is_some();
        let Some(request) = explicit.as_ref() else {
            return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
        };
        let max_depth = request.max_depth;
        let clocks = request.temporal_clock_selections.clone();
        let limits = if used_symbolic {
            symbolic_limits
        } else {
            request.limits
        };
        let state_constraint = request.reductions.constraint.is_some();
        let initial_count = request.subject.simulation.initial.len();
        #[expect(
            clippy::result_large_err,
            reason = "FR-169-AC-8 and FR-331-AC-87 require the original state-graph instance to return without allocation on denial; the shared graph refusal remains inline."
        )]
        let settled = match (|| {
            let max_depth = max_depth
                .map(u64::try_from)
                .transpose()
                .map_err(|_| StateGraphPipelineRefusal::HorizonOutOfRange)?;
            let run = if let Some(run) = symbolic.take() {
                run
            } else {
                fsl_engine_explicit::model_check::check_state_graph_with_evidence(
                    explicit
                        .take()
                        .ok_or(StateGraphPipelineRefusal::AcquisitionShape)?,
                    read.evidence_mode,
                    Some(accounting),
                    &mut *exec,
                )
                .map_err(StateGraphPipelineRefusal::Engine)?
            };
            *explored = Some(graph_counts(&run));
            let method = fsl_replay::StateGraphMethod {
                limits,
                max_depth,
                seed: run.seed,
                state_constraint,
            };
            // A solver proposal and a fingerprinted refutation need concrete
            // confirmation before they can establish a result.
            let confirm_finding = used_symbolic || (search.fingerprint.is_some()
                && run.items.iter().flatten().any(|instance| {
                    matches!(
                        instance.outcome,
                        StateGraphOutcome::Trapped { .. }
                            | StateGraphOutcome::PathPair { .. }
                            | StateGraphOutcome::Undefined { .. }
                    )
                }));
            if !read.evidence_mode.is_checked() && !confirm_finding {
                return crate::model_check::settle_state_graph_run_unchecked(
                    run, &method, initial_count, owner, exec, Some(accounting),
                );
            }
            let proof_bounds = copy_proof_bounds(&form.proof_bounds, exec)
                .map_err(|stop| StateGraphPipelineRefusal::Engine(
                    crate::model_check::refusal::ModelCheckRefusal::Admission(Box::new(
                        fsl_semantics::model::observation::AdmissionFailure::Stopped(stop),
                    )),
                ))?;
            let subject = fsl_replay::checked_subject(&read.simulation(), proof_bounds)
                .ok_or(StateGraphPipelineRefusal::AcquisitionShape)?;
            let mut replay = Vec::new();
            for instances in &run.items {
                let mut acquired = Vec::new();
                for instance in instances {
                    let data = (|| {
                        #[cfg_attr(not(feature = "test-support"), allow(unused_mut))]
                        let mut evidence = evidence_of(&system, claim, instance, exec)
                            .map_err(|stop| replay_stop(stop, exec))?
                            .ok_or_else(|| {
                                ReplayRefusal::Fault(InternalFault::new(
                                    "analyze",
                                    "graph-evidence",
                                ))
                            })?;
                        #[cfg(feature = "test-support")]
                        if let Some(alter) = read.alter {
                            alter(&mut evidence);
                        }
                        graph_replay_data(read, &evidence, None, &mut *exec).map_err(|error| *error)
                    })();
                    acquired.push(data);
                }
                replay.push(acquired);
            }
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
                exec,
                (!used_symbolic).then_some(accounting),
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
                return Ok(EngineReport::Refused(model_refusal(refusal, exec)));
            }
            Err(StateGraphPipelineRefusal::Settlement {
                original,
                refusal,
                allocation,
            }) => {
                return match refusal {
                    fsl_replay::ModelCheckSettlementError::NativeConstruction(stop) => {
                        Ok(EngineReport::Refused(match allocation {
                            Some(record) => Refusal::NativeGraphAllocation {
                                _original: original,
                                record,
                            },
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
                    _original: original,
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
        if !used_symbolic
            || !settled
                .records
                .iter()
                .flatten()
                .any(symbolic_replay_rejected)
        {
            break (settled, used_symbolic);
        }
        *explored = None;
        if let Err(stop) = exec.poll() {
            return Ok(EngineReport::Refused(Refusal::Incomplete(
                fsl_replay::IncompleteCause::Stopped { stop },
            )));
        }
        if read.symbolic == SymbolicSelection::Required {
            return Ok(symbolic_unavailable(SymbolicDecline::ReplayRejected));
        }
        selection = SymbolicDecline::ReplayRejected.reason();
    };
    let (Some(records), Some(instances)) = (settled.records.first(), settled.run.items.first())
    else {
        return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
    };
    let chosen = match decisive(records, exec.bounds(), exec.builder()) {
        Ok(index) => index,
        Err(stop) => {
            return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                stop,
            )))
        }
    };
    let (Some(record), Some(instance)) = (records.get(chosen), instances.get(chosen)) else {
        return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
    };
    accounting::update(accounting, |core| {
        let tool = super::linked_tool().with_option("symbolic_possible_selection", selection);
        if used_symbolic {
            core.set_search_depth(record.max_depth())?;
            core.set_sampling(record.seed(), Some(record.witness_samples()))?;
            core.set_tool(tool.with_option(
                crate::zone_check::manifest::METHOD,
                en1::METHOD_SYMBOLIC_POSSIBLE,
            ))?;
        } else {
            if form.max_depth.is_some()
                && matches!(claim.form().view(), StateGraphFormView::Possible { .. })
            {
                core.set_tool(tool)?;
            }
            core.set_method(
                settlement::accounting::exploration_method(record.value()),
                record.max_depth(),
            )?;
        }
        accounting::reached(core, record.stop().cloned())
    });
    let spelled = match evidence_of(&system, claim, instance, exec) {
        Ok(evidence) => evidence,
        Err(stop) => {
            return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                stop,
            )))
        }
    }
    .map(|evidence| evidence_wire(read, &evidence, instance.over.as_ref(), exec));
    let refuted = matches!(record.value().native_value(), TerminalValue::Refuted);
    let proved_witness = matches!(record.value().native_value(), TerminalValue::Proved { .. })
        && matches!(
            instance.outcome,
            StateGraphOutcome::Witnessed { .. }
                | StateGraphOutcome::HoldsReduced {
                    witnesses: Some(_),
                    ..
                }
                | StateGraphOutcome::HoldsUnchecked {
                    witnesses: Some(_),
                    ..
                }
        );
    // The open horizon limits the verdict. A retained path still carries
    // its original sampled, explored or unrolled source.
    let bounded_witness = matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::WellDefinednessUnchecked { .. })
    ) && matches!(
        &instance.outcome,
        StateGraphOutcome::WitnessedUnchecked { end: fsl_replay::RunEnd::Completed, open, .. }
            if open.len() == 1 && open.contains(&fsl_replay::OpenCause::MaxDepth)
    );
    let witnessed = proved_witness || bounded_witness;
    let wire = spelled.and_then(Result::ok);
    if (refuted || witnessed) && wire.is_none() {
        return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
    }
    let (counterexample, evidence) = if refuted {
        (wire, None)
    } else {
        (None, wire.filter(|_| witnessed))
    };
    let exploration = graph_counts(&settled.run);
    let Ok(named) = item_instance(record, claim, instance.over.as_ref()) else {
        return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
    };
    let Some(mut record) = settled
        .records
        .into_iter()
        .next()
        .and_then(|records| records.into_iter().nth(chosen))
    else {
        return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)));
    };
    if used_symbolic {
        record = record.with_symbolic_possible_method();
    }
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
    Ok(super::reference_output::graph(&system, report, exec))
}

fn symbolic_replay_rejected(record: &fsl_replay::StateGraphRecord) -> bool {
    record.stop().is_none()
        && matches!(
            record.value().native_value(),
            TerminalValue::Failed
                | TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::ReplayParity(_)
                        | fsl_replay::InconclusiveCause::ReplayRefused(_)
                )
        )
}

/// The replay refusal of a kernel `stop` met while preparing the replay: its
/// portable record, or the native construction failure a stop that is no
/// bound stop is.
fn replay_stop(
    stop: impl Into<fsl_eval::simulation::ExpansionFailure>,
    _exec: &EvalContext<'_>,
) -> ReplayRefusal {
    match stop.into() {
        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
            ReplayRefusal::Stopped(Box::new(record))
        }
        failure => ReplayRefusal::NativeExpansion(failure),
    }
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
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
fn run_digital(
    read: &Run<'_, '_>,
    cancel: &Cancel,
    exec: &mut EvalContext<'_>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    output_owner: &mut OutputAdmission,
) -> EngineReport {
    use fsl_replay::model_check::digital_graph_execution::{
        execute_digital_graph, DigitalGraphExecution, DigitalGraphExecutionRefusal as R,
        DigitalGraphOptions,
    };
    let Some(model) = read
        .input
        .time_sources
        .first()
        .map(|source| source.model().to_owned())
    else {
        return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
    };
    let method = graph_method(read);
    let reading = fsl_replay::TimedReplay {
        model,
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        max_clocks: read
            .form
            .max_clocks
            .unwrap_or(fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS),
        digital: true,
    };
    let budget = super::clause_item::replay_budget(read.input);
    let request = graph_run_request(read, &method, budget.as_ref());
    let search = read.limits.effective_model_check_search();
    // The graph holds the route's context while it runs; each candidate's
    // replay is prepared under its own context over the same bounds.
    let bounds = exec.bounds();
    let mut prepare_replay =
        |evidence: &GraphEvidence, stage_limits: std::collections::BTreeMap<String, u64>| {
            let mut replay =
                fsl_replay_spine::route::route_ctx(bounds, filament_eval::StorageLimits::default());
            prepare_graph_replay_data(
                request,
                read.source,
                evidence,
                None,
                read.form.reductions.obligation_identity(),
                read.limits.replay,
                stage_limits,
                &mut replay,
            )
        };
    let executed = execute_digital_graph(
        request,
        &reading,
        DigitalGraphOptions {
            fingerprint: search.fingerprint,
            spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
            constraint: read.form.reductions.constraint.as_deref(),
            evidence_mode: read.evidence_mode,
            stage_limits: if read.evidence_mode.is_checked() || search.fingerprint.is_some() {
                read.limits.replay_stage_limits_with_zone_certificate(false)
            } else {
                Default::default()
            },
        },
        &mut prepare_replay,
        &mut *exec,
        output_owner,
        accounting,
    );
    let (execution, system) = match executed {
        Ok(result) => result,
        Err(R::Admission(failure)) => {
            return EngineReport::Refused(super::items::admission(&failure))
        }
        Err(R::Timed(failure)) => return EngineReport::Refused(subject_refusal(&failure)),
        Err(R::Construction(failure)) => {
            return EngineReport::Refused(super::items::native_construction(failure))
        }
        Err(R::Graph(failure)) => return graph_limit_refusal(failure, exec),
        Err(R::Stopped(stop)) => {
            return EngineReport::Refused(super::items::kernel_stop_refusal(stop))
        }
        Err(R::SpillMemory(value)) => {
            return EngineReport::Refused(Refusal::Incomplete(
                fsl_replay::IncompleteCause::Stopped {
                    stop: Box::new(
                        fsl_replay::ModelCheckLimit::SpillMemoryBytes.stop_record(value, None),
                    ),
                },
            ))
        }
        Err(R::SpillStorage(error)) => {
            return EngineReport::Refused(model_refusal(
                crate::model_check::refusal::ModelCheckRefusal::SpillStorage(error),
                exec,
            ))
        }
        Err(R::Strict(site)) => return EngineReport::Refused(digital_closed_refusal(site, exec)),
        Err(R::NotDigitisable(failure)) => {
            return EngineReport::Refused(super::digital_item::not_digitisable(failure))
        }
        Err(R::Replay(failure)) => return graph_replay_refusal(failure),
        Err(R::Invariant) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
    };
    let (record, evidence, over, stats, held) = match execution {
        DigitalGraphExecution::Vacuous(vacuity) => {
            return no_timed_graph_decision(read, undecided_cause(&ZoneUndecided::from(vacuity)))
        }
        DigitalGraphExecution::Holds(completion) => {
            let (record, completion) = match fsl_replay::settle::model_check::digital_graph_settle::settle_digital_graph_completion(*completion, read.evidence_mode, &exec) {
                Ok(result) => result,
                Err(failure) => {
                    let (_, failure) = *failure;
                    return graph_replay_refusal(Box::new(failure));
                }
            };
            let inexact = completion.fingerprint().is_some();
            let (evidence, over, stats) = completion.into_observations();
            (
                record,
                if inexact { None } else { evidence },
                over,
                stats,
                true,
            )
        }
        DigitalGraphExecution::NativeRefutation {
            finding,
            over,
            stats,
        } => {
            let Some(record) =
                fsl_replay::settle::model_check::graph_settle::settle_timed_graph_unchecked(
                    &method,
                    read.form.witness_samples.unwrap_or(1),
                    0,
                    Some(&finding),
                )
            else {
                return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
            };
            (record, Some(*finding), over, stats, false)
        }
        DigitalGraphExecution::Candidate {
            evidence,
            candidate,
            mut over,
            stats,
            replay,
        } => {
            let record = match settle_native_graph_candidate(
                read,
                *candidate,
                &mut over,
                &reading,
                *replay,
                cancel,
                exec,
                output_owner,
            ) {
                Ok(record) => record,
                Err(failure) => return graph_replay_refusal(failure),
            };
            (record, Some(*evidence), over, stats, false)
        }
    };
    if matches!(record.value().native_value(), TerminalValue::Incomplete(_)) {
        let selected_instance = match item_instance(&record, read.claim, over.as_ref()) {
            Ok(instance) => instance,
            Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        };
        return super::reference_output::graph(
            &system,
            EngineReport::StateGraph(Box::new(GraphReport {
                backend_instance: None,
                backend_counterexample: None,
                backend_evidence: None,
                record,
                instance: selected_instance,
                exploration: stats,
                counterexample: None,
                evidence: None,
                certificate_document: None,
                checker: None,
            })),
            exec,
        );
    }
    let wire = match evidence
        .as_ref()
        .map(|evidence| evidence_wire(read, evidence, over.as_ref(), exec))
        .transpose()
    {
        Ok(wire) => wire,
        Err(fsl_replay::CounterexampleWireError::Stopped(stop)) => {
            return stopped(
                ZoneCheckRefusal::NativeConstruction(fsl_eval::simulation::ExpansionFailure::from(
                    stop,
                )),
                read,
                cancel,
            );
        }
        Err(fsl_replay::CounterexampleWireError::KernelFailure(stop)) => {
            return stopped(
                ZoneCheckRefusal::NativeConstruction(
                    fsl_eval::simulation::ExpansionFailure::from_stop(stop.0),
                ),
                read,
                cancel,
            );
        }
        Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
    };
    let selected_instance = if held {
        // A clean search has no deciding instance, including an inexact
        // holding completion that settles with a collision bound.
        Ok(None)
    } else {
        item_instance(&record, read.claim, over.as_ref())
    };
    let Ok(instance) = selected_instance else {
        return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
    };
    let report = GraphReport {
        backend_instance: None,
        backend_counterexample: None,
        backend_evidence: None,
        record,
        instance,
        exploration: stats,
        counterexample: (!held).then(|| wire.clone()).flatten(),
        evidence: held.then_some(wire).flatten(),
        certificate_document: None,
        checker: None,
    };
    super::reference_output::graph(&system, EngineReport::StateGraph(Box::new(report)), exec)
}

fn graph_replay_refusal(refusal: Box<ReplayRefusal>) -> EngineReport {
    if super::is_replay_materialization_failure(refusal.as_ref()) {
        return EngineReport::Refused(Refusal::ReplayMaterialization(refusal));
    }
    match *refusal {
        ReplayRefusal::Stopped(record) => {
            return EngineReport::Refused(Refusal::Incomplete(crate::analyze::stop_cause(&record)));
        }
        ReplayRefusal::NativeExpansion(stop) => {
            return EngineReport::Refused(super::items::native_construction(stop));
        }
        ReplayRefusal::ValueMaterialization(stop) => {
            return EngineReport::Refused(super::items::kernel_stop_refusal(stop));
        }
        refusal => {
            let allocation = super::document::effect_decision::ReplayAllocation::default();
            let _: Result<(), _> = allocation.capture(Err(refusal));
            allocation
                .report()
                .unwrap_or_else(|| EngineReport::Refused(Refusal::Failed(super::items::BROKEN)))
        }
    }
}

#[implements("FR-1051-AC-22")]
fn digital_closed_refusal(
    locus: fsl_semantics::check::TimedSite,
    exec: &EvalContext<'_>,
) -> Refusal {
    use fsl_semantics::check::TimedSite;

    let source =
        |span: fsl_foundation::Span| serde_json::json!({"start": span.start, "end": span.end});
    let constraint = match locus {
        TimedSite::Source(span) => source(span),
        TimedSite::SourceWithSelectors(selection) => source(selection.span()),
        TimedSite::PackageOrigin(node) => {
            let node = match fsl_foundation::node_wire::node_key_to_json(
                &node,
                exec.bounds(),
                exec.builder(),
            ) {
                Ok(node) => node,
                Err(stop) => return super::items::kernel_stop_refusal(stop),
            };
            serde_json::json!({"package_node": node})
        }
    };
    Refusal::declined_with_detail(
        fsl_replay::ProofRefusalCause::InvalidInput,
        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        filament_semantic_value::catalog::CatalogCode::new(
            "invalid_runtime_input",
            "strict-clock-constraint",
        ),
        serde_json::Map::from_iter([("strict_constraint".to_owned(), constraint)]),
    )
}

/// The instances a timed state-graph item runs over, `None` alone for a claim
/// with no `over` parameter, or the report that settles the item before any
/// run (FR-125 "Instancing", by the timed outcome layer).
#[implements("FR-125-AC-7", "FR-125-AC-13")]
fn timed_instances(
    read: &Run<'_, '_>,
    system: &ModelSystem<'_>,
    initial_states: usize,
    exec: &EvalContext<'_>,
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
    let over = system.claim_instances(
        &ValueType::Reference(parameter.object().clone()),
        exec.bounds(),
        exec.builder(),
    );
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
    exec: &mut EvalContext<'_>,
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
    let system = match ModelSystem::new(simulation.clone(), exec) {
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
    let timed = match TimedSystem::with_max_clocks(&system, &model, max_clocks, exec) {
        Ok(timed) => timed,
        Err(refusal) => return EngineReport::Refused(subject_refusal(&refusal)),
    };
    let initial_count = match timed.initial(exec) {
        Ok(initials) => initials.len(),
        Err(stop) => return EngineReport::Refused(super::items::native_construction(stop)),
    };
    let instances = match timed_instances(read, &system, initial_count, exec) {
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
    let graph = match explore_timed_state_graph(&timed, limits, exec) {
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
                match system.written_reference(
                    parameter.object().clone(),
                    instance,
                    exec.bounds(),
                    exec.builder(),
                ) {
                    Ok(Ok(reference)) => Some(reference),
                    Ok(Err(_)) => {
                        return EngineReport::Refused(Refusal::Failed(super::items::BROKEN))
                    }
                    Err(stop) => {
                        return EngineReport::Refused(super::items::kernel_stop_refusal(stop))
                    }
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
            exec,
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
        let finding_report = |record: StateGraphRecord,
                              evidence: Option<&GraphEvidence>,
                              over: Option<&ObjectReference>,
                              certificate_document: Option<serde_json::Value>,
                              exec: &EvalContext<'_>|
         -> Result<GraphReport, Box<EngineReport>> {
            let wire = evidence
                .map(|evidence| evidence_wire(read, evidence, over, exec))
                .transpose()
                .map_err(|error| {
                    Box::new(match error {
                        fsl_replay::CounterexampleWireError::Stopped(stop) => stopped(
                            ZoneCheckRefusal::NativeConstruction(
                                fsl_eval::simulation::ExpansionFailure::from(stop),
                            ),
                            read,
                            cancel,
                        ),
                        fsl_replay::CounterexampleWireError::KernelFailure(stop) => stopped(
                            ZoneCheckRefusal::NativeConstruction(
                                fsl_eval::simulation::ExpansionFailure::from_stop(stop.0),
                            ),
                            read,
                            cancel,
                        ),
                        _ => EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
                    })
                })?;
            let selected_instance = item_instance(&record, read.claim, over).map_err(|_| {
                Box::new(EngineReport::Refused(Refusal::Failed(super::items::BROKEN)))
            })?;
            let (evidence, counterexample) = if held { (wire, None) } else { (None, wire) };
            let checker = certificate_document
                .as_ref()
                .map(|_| CertificateChecker::Zone);
            Ok(GraphReport {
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
                counterexample,
                evidence,
                certificate_document,
                checker,
            })
        };
        if !read.evidence_mode.is_checked() {
            let finding = match timed_evidence(&timed, &graph, read.claim, decision, instance, exec)
            {
                Ok(finding) => finding,
                Err(refusal) => return stopped(refusal, read, cancel),
            };
            let Some(record) =
                fsl_replay::settle::model_check::graph_settle::settle_timed_graph_unchecked(
                    &graph_method(read),
                    read.form.witness_samples.unwrap_or(1),
                    graph.initials.len(),
                    finding.as_ref(),
                )
            else {
                return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
            };
            let report = match finding_report(record, finding.as_ref(), over.as_ref(), None, exec) {
                Ok(report) => report,
                Err(refusal) => return *refusal,
            };
            if fold.push(instance_report(report, held)) == InstanceRecordStep::Stop {
                break;
            }
            continue;
        }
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
            exec,
        ) {
            Ok(certificate) => certificate,
            Err(refusal) => return stopped(refusal, read, cancel),
        };
        let certificate = match fsl_replay::read_stored_certificate(&stored, exec) {
            Ok(certificate) => certificate,
            Err(fsl_replay::ZoneError::Stopped(stop)) => {
                return stopped(
                    ZoneCheckRefusal::NativeConstruction(
                        fsl_eval::simulation::ExpansionFailure::from(stop),
                    ),
                    read,
                    cancel,
                );
            }
            Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
        };
        let Some(subject) = fsl_replay::checked_subject(&simulation, Vec::new()) else {
            return EngineReport::Refused(Refusal::Failed(super::items::BROKEN));
        };
        let checker_limits = super::timed_item::certificate_limits(&bounds);
        accounting::update(accounting, |record| {
            accounting::zone_checker(record, checker_limits)
        });
        let package_provision =
            match super::items::zone_certificate_with_provision(&subject, cancel) {
                Ok(provision) => provision,
                Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
            };
        let certificate_request = ZoneCertificateRequest {
            identity: system.identity_limits(),
            subject,
            package_provision: Ok(package_provision.as_ref()),
            model: &model,
            max_clocks,
            item: CertifiedItem::StateGraph {
                claim: read.claim,
                over: over.as_ref(),
            },
        };
        let check = fsl_replay::check_state_graph_certificate(
            certificate_request,
            &obligation,
            &certificate,
            checker_limits,
            exec,
        );
        let check = match check {
            Ok(checked) => checked,
            Err(fsl_replay::ZoneCertificateRefusal::NativeConstruction(stop)) => {
                return EngineReport::Refused(super::items::native_construction(stop));
            }
            Err(fsl_replay::ZoneCertificateRefusal::Admission(failure)) => match *failure {
                fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                    return EngineReport::Refused(super::items::native_construction(
                        fsl_eval::simulation::ExpansionFailure::from(stop),
                    ));
                }
                fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => {
                    return EngineReport::Refused(super::items::native_construction(
                        fsl_eval::simulation::ExpansionFailure::from(record),
                    ));
                }
                _ => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
            },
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
        let evidence =
            match timed_evidence(&timed, &graph, read.claim, decision, instance.clone(), exec) {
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
                graph_replay_data(read, &candidate, Some(stored), &mut *exec)
                    .map_err(|failure| *failure)
            });
            fsl_replay::settle::model_check::graph_settle::settle_timed_graph_completion(
                check,
                &method,
                read.form.witness_samples.unwrap_or(1),
                &native_reading,
                replay,
                exec,
                output_owner,
            )
            .map_err(|failure| Box::new(failure.1))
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
                (Some(stored), &native_reading),
                cancel,
                &mut *exec,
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
        if matches!(record.value().native_value(), TerminalValue::Incomplete(_)) {
            let selected_instance = match item_instance(&record, read.claim, over.as_ref()) {
                Ok(instance) => instance,
                Err(_) => return EngineReport::Refused(Refusal::Failed(super::items::BROKEN)),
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
                counterexample: None,
                evidence: None,
                certificate_document: None,
                checker: None,
            };
            if fold.push(InstanceVerdict::NotProved(Some(Box::new(report))))
                == InstanceRecordStep::Stop
            {
                break;
            }
            continue;
        }
        let certificate_document = serde_json::json!({
            "state_graph": {
                "form": form.as_str(),
                "ef_nodes": certificate
                    .state_graph
                    .as_ref()
                    .map_or_else(Vec::new, |part| part.ef_nodes.clone())
            }
        });
        let report = match finding_report(
            record,
            evidence.as_ref(),
            over.as_ref(),
            Some(certificate_document),
            exec,
        ) {
            Ok(report) => report,
            Err(refusal) => return *refusal,
        };
        if fold.push(instance_report(report, held)) == InstanceRecordStep::Stop {
            break;
        }
    }
    super::reference_output::graph(&system, combined_report(read, fold), exec)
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
        Ok(Combined::NotProved {
            outcome: Some(report),
            ..
        }) => return EngineReport::StateGraph(report),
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
                ZoneCheckLimit::MaxCheckWork(value) => {
                    (fsl_replay::ModelCheckLimit::ZoneMaxCheckWork, value)
                }
                ZoneCheckLimit::MaxClocks(value) => (fsl_replay::ModelCheckLimit::MaxClocks, value),
            };
            incomplete(fsl_replay::IncompleteCause::Stopped {
                stop: Box::new(limit.stop_record(value, None)),
            })
        }
        ZoneCheckRefusal::Stopped(ZoneStop::Cancelled) => match cancel.cause() {
            Some(source) => incomplete(crate::analyze::interrupted_cause(source)),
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
    exec: &mut EvalContext<'_>,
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
            let stem = model_path(timed, graph, &stem, node, exec)?;
            let mut reading = reading;
            reading.state_key = timed_path_state_key(timed, &stem, exec)?;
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
    exec: &EvalContext<'_>,
) -> Result<fsl_eval::simulation::StateKey, ZoneCheckRefusal> {
    if let Some(step) = path.steps.last() {
        return Ok(step.post_state.clone());
    }
    let initial_states = timed.initial(exec)?;
    let initial = initial_states
        .get(path.initial as usize)
        .ok_or(ZoneCheckRefusal::Fault("state-graph-undefined-initial"))?;
    timed.state_key(initial, exec).map_err(|error| match error {
        fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
            ZoneCheckRefusal::NativeConstruction(fsl_eval::simulation::ExpansionFailure::Stopped(
                stop,
            ))
        }
        fsl_eval::simulation::model::ModelKeyError::KernelFailure(failure) => {
            ZoneCheckRefusal::NativeConstruction(fsl_eval::simulation::ExpansionFailure::from_stop(
                failure.0,
            ))
        }
        _ => ZoneCheckRefusal::Fault("state-graph-undefined-key"),
    })
}

fn model_path(
    timed: &TimedSystem<'_, '_>,
    graph: &crate::zone_check::TimedStateGraph,
    edges: &[usize],
    endpoint: usize,
    exec: &mut EvalContext<'_>,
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
        steps: crate::zone_check::concretise_timed_state_graph_path(timed, graph, edges, exec)?,
    })
}

/// The FR-393 evidence an instance's outcome settles from, bound to the
/// instance it was found for.
///
/// # Errors
///
/// The kernel stop that ended binding the instance.
fn evidence_of(
    system: &ModelSystem<'_>,
    claim: &CheckedStateGraphClaim,
    instance: &StateGraphInstanceOutcome,
    exec: &EvalContext<'_>,
) -> Result<Option<GraphEvidence>, fsl_eval::simulation::ExpansionFailure> {
    let Some(bound) = bound_instance(system, claim, instance.over.as_ref(), exec)? else {
        return Ok(None);
    };
    let over: Vec<_> = bound.into_iter().collect();
    let copy_path = |path: &fsl_replay::ModelPath| path.copy_within(exec.bounds(), exec.builder());
    let copy_steps = |steps: &[fsl_replay::ModelStep]| {
        steps
            .iter()
            .map(|step| step.copy_within(exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>, _>>()
    };
    let result = match &instance.outcome {
        StateGraphOutcome::Witnessed { paths, .. }
        | StateGraphOutcome::WitnessedUnchecked { paths, .. }
        | StateGraphOutcome::HoldsReduced {
            witnesses: Some(paths),
            ..
        }
        | StateGraphOutcome::HoldsUnchecked {
            witnesses: Some(paths),
            ..
        } => Some(GraphEvidence::Witness {
            paths: paths
                .iter()
                .map(|found| {
                    Ok((
                        WitnessPath::Path(copy_path(&found.path)?),
                        found.source.clone(),
                    ))
                })
                .collect::<Result<Vec<_>, filament_exact::Stop>>()?,
            over: over.clone(),
        }),
        StateGraphOutcome::Trapped { stem } => Some(GraphEvidence::Trap {
            stem: copy_path(stem)?,
            closure: TrapClosure::StateGraph,
            over: over.clone(),
        }),
        StateGraphOutcome::PathPair {
            stem,
            first,
            second,
        } => Some(GraphEvidence::PathPair {
            stem: copy_path(stem)?,
            first: copy_steps(first)?,
            second: copy_steps(second)?,
            over: over.clone(),
        }),
        StateGraphOutcome::Undefined { stem, undefined } => Some(GraphEvidence::Undefined {
            stem: copy_path(stem)?,
            undefined: undefined.clone(),
            over: over.clone(),
        }),
        _ => None,
    };
    Ok(result)
}

/// The instance `reference` is the binding of: `Some(None)` for a claim with
/// no `over` parameter, `None` when the reference names no instance.
///
/// # Errors
///
/// The kernel stop that ended listing the instances or writing a reference.
#[implements("FR-125-AC-13", "FR-125-AC-23")]
fn bound_instance(
    system: &ModelSystem<'_>,
    claim: &CheckedStateGraphClaim,
    reference: Option<&ObjectReference>,
    exec: &EvalContext<'_>,
) -> Result<Option<Option<ModelInstance>>, fsl_eval::simulation::ExpansionFailure> {
    use fsl_eval::simulation::model::NoClaimInstances;
    use fsl_eval::simulation::NotSimulated;
    let (Some(over), Some(reference)) = (claim.over(), reference) else {
        return Ok(Some(None));
    };
    let instances = match system.claim_instances(
        &ValueType::Reference(over.object().clone()),
        exec.bounds(),
        exec.builder(),
    ) {
        Ok(instances) => instances,
        Err(NoClaimInstances::NotSimulated(NotSimulated::Stopped(stop))) => return Err(stop.into()),
        Err(_) => return Ok(None),
    };
    for instance in instances.as_slice() {
        let written = system.written_reference(
            over.object().clone(),
            instance,
            exec.bounds(),
            exec.builder(),
        )?;
        if written.is_ok_and(|bound| &bound == reference) {
            return Ok(Some(Some(instance.clone())));
        }
    }
    Ok(None)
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
    exec: &EvalContext<'_>,
) -> Result<serde_json::Value, fsl_replay::CounterexampleWireError> {
    let locus = match read.source {
        Source::Checked { package, .. } => {
            fsl_replay::graph_undefined_occurrence(package, evidence, read.claim.occurrence())
        }
        Source::Bytes { input, .. } => fsl_replay::package_graph_undefined_occurrence(
            input,
            evidence,
            read.claim.occurrence(),
            exec.bounds(),
            exec.builder(),
        )
        .map_err(|stop| match exec.portable_stop(stop, None) {
            Ok(record) => fsl_replay::CounterexampleWireError::Stopped(*record),
            Err(failure) => fsl_replay::CounterexampleWireError::KernelFailure(failure),
        })?,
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
    certificate: Option<fsl_replay::StoredZoneCertificate<ItemObligation<()>>>,
    exec: &mut EvalContext<'_>,
) -> Result<fsl_replay::GraphReplayData<'a>, Box<ReplayRefusal>> {
    let method = graph_method(read);
    let budget = super::clause_item::replay_budget(read.input);
    let has_certificate = certificate.is_some();
    prepare_graph_replay_data(
        graph_run_request(read, &method, budget.as_ref()),
        read.source,
        evidence,
        certificate,
        read.form.reductions.obligation_identity(),
        read.limits.replay,
        read.limits
            .replay_stage_limits_with_zone_certificate(has_certificate),
        exec,
    )
}

fn graph_method(read: &Run<'_, '_>) -> fsl_replay::StateGraphMethod {
    fsl_replay::StateGraphMethod {
        limits: read.form.limits,
        max_depth: read
            .form
            .max_depth
            .and_then(|depth| u64::try_from(depth).ok()),
        seed: read.form.seed.unwrap_or_default(),
        state_constraint: read.form.reductions.constraint.is_some(),
    }
}

#[implements("FR-1051-AC-43")]
fn graph_run_request<'r, 'p>(
    read: &'r Run<'_, 'p>,
    method: &'r fsl_replay::StateGraphMethod,
    budget: Option<&'r fsl_eval::simulation::model::ReferenceBudget>,
) -> GraphRunRequest<'r, 'p> {
    let package = match read.source {
        Source::Checked { package, .. } => fsl_replay::SubjectPackage::Source {
            package,
            read: read.input.source_read,
        },
        Source::Bytes { input, .. } => fsl_replay::SubjectPackage::Package(input),
    };
    GraphRunRequest {
        method,
        witness_samples: read.form.witness_samples.unwrap_or(1),
        package,
        binding: read.binding,
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            expansion: ExpansionLimits {
                max_candidates: read.form.max_candidates,
            },
            ..read.limits.subject
        },
        proof_bounds: &read.form.proof_bounds,
        reference_budget: budget,
        claim: read.claim,
    }
}

/// Keep original acquisition and typed refusal order while the settlement
/// owner independently issues a refutation. The candidate copy is the same
/// copy previously passed to replay; its fields move into the native row.
#[implements("FR-289-AC-3", "FR-1051-AC-43")]
fn copy_graph_evidence(
    evidence: &GraphEvidence,
    exec: &EvalContext<'_>,
) -> Result<GraphEvidence, filament_exact::Stop> {
    let copy_steps = |steps: &[fsl_replay::ModelStep]| {
        steps
            .iter()
            .map(|step| step.copy_within(exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>, _>>()
    };
    Ok(match evidence {
        GraphEvidence::Witness { paths, over } => GraphEvidence::Witness {
            paths: paths
                .iter()
                .map(|(path, source)| {
                    let path = match path {
                        WitnessPath::Path(path) => {
                            WitnessPath::Path(path.copy_within(exec.bounds(), exec.builder())?)
                        }
                        WitnessPath::Lasso(lasso) => {
                            WitnessPath::Lasso(lasso.copy_within(exec.bounds(), exec.builder())?)
                        }
                    };
                    Ok((path, source.clone()))
                })
                .collect::<Result<Vec<_>, filament_exact::Stop>>()?,
            over: over.clone(),
        },
        GraphEvidence::Trap {
            stem,
            closure,
            over,
        } => GraphEvidence::Trap {
            stem: stem.copy_within(exec.bounds(), exec.builder())?,
            closure: *closure,
            over: over.clone(),
        },
        GraphEvidence::PathPair {
            stem,
            first,
            second,
            over,
        } => GraphEvidence::PathPair {
            stem: stem.copy_within(exec.bounds(), exec.builder())?,
            first: copy_steps(first)?,
            second: copy_steps(second)?,
            over: over.clone(),
        },
        GraphEvidence::Undefined {
            stem,
            undefined,
            over,
        } => GraphEvidence::Undefined {
            stem: stem.copy_within(exec.bounds(), exec.builder())?,
            undefined: undefined.clone(),
            over: over.clone(),
        },
    })
}

fn checked_native_graph_record(
    read: &Run<'_, '_>,
    evidence: Option<&GraphEvidence>,
    over: &mut Option<ObjectReference>,
    timed: (
        Option<fsl_replay::StoredZoneCertificate<ItemObligation<()>>>,
        &fsl_replay::TimedReplay,
    ),
    cancel: &Cancel,
    exec: &mut EvalContext<'_>,
    output: &mut OutputAdmission,
) -> Result<StateGraphRecord, Box<ReplayRefusal>> {
    let fault = || {
        Box::new(ReplayRefusal::Fault(InternalFault::new(
            "analyze",
            "graph-evidence-reproduced",
        )))
    };
    let candidate = copy_graph_evidence(evidence.ok_or_else(fault)?, exec)
        .map_err(|stop| Box::new(replay_stop(stop, exec)))?;
    let data = graph_replay_data(read, &candidate, timed.0, exec)?;
    settle_native_graph_candidate(read, candidate, over, timed.1, data, cancel, exec, output)
}

#[implements("FR-289-AC-3", "FR-1051-AC-43")]
fn settle_native_graph_candidate(
    read: &Run<'_, '_>,
    candidate: GraphEvidence,
    over: &mut Option<ObjectReference>,
    reading: &fsl_replay::TimedReplay,
    data: fsl_replay::GraphReplayData<'_>,
    cancel: &Cancel,
    exec: &mut EvalContext<'_>,
    output: &mut OutputAdmission,
) -> Result<StateGraphRecord, Box<ReplayRefusal>> {
    let method = graph_method(read);
    let witness_samples = read.form.witness_samples.unwrap_or(1);
    let fault = || {
        Box::new(ReplayRefusal::Fault(InternalFault::new(
            "analyze",
            "graph-evidence-reproduced",
        )))
    };
    let proof_bounds = copy_proof_bounds(&read.form.proof_bounds, exec)
        .map_err(|stop| Box::new(replay_stop(stop, exec)))?;
    let selected =
        fsl_replay::checked_subject(&read.simulation(), proof_bounds).ok_or_else(|| {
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
        fsl_replay::settle::model_check::graph_settle::settle_graph_refutation(
            instance,
            (&method, &selected, read.claim),
            reading,
            witness_samples,
            Ok(data),
            exec,
            output,
        )
        .map_err(Box::new)?;
    *over = original_over;
    record.ok_or_else(fault)
}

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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, PendingClauseForm> {
        let claim = package.state_graph_claim(
            key,
            filament_semantic_value::checking::CheckingLimits::default().nodes(),
            bounds,
            storage,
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
        self.item_with_evidence(index, EvidenceMode::Checked)
    }

    /// Decide this package subject under the selected independent-check policy.
    pub fn item_with_evidence(self, index: RequestIndex, evidence_mode: EvidenceMode) -> AnalyzeItem<'a> {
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
                        symbolic: SymbolicSelection::Disabled,
                        certification: fsl_replay::CertificationPolicy::AdmitAny,
                        evidence_mode,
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
/// UE-6, is its own ticket's); a kernel stop settles as its stop does.
fn graph_limit_refusal(
    limit: fsl_replay::DigitalGraphLimit,
    exec: &EvalContext<'_>,
) -> EngineReport {
    use fsl_replay::{DigitalGraphLimit, IncompleteCause, ModelCheckLimit};
    let limit_reached = |limit: ModelCheckLimit, value: u64| {
        EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(limit.stop_record(value, None)),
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
        DigitalGraphLimit::Stopped(stop) => {
            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Stopped {
                stop: Box::new(stop),
            }))
        }
        DigitalGraphLimit::StateKey(error) => EngineReport::Refused(model_refusal(
            crate::model_check::refusal::ModelCheckRefusal::KeyConstruction(error),
            exec,
        )),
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
    use super::{EngineReport, Refusal};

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
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let report = graph_limit_refusal(fsl_replay::DigitalGraphLimit::UndefinedGuard, &exec);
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
