// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-6's request adapter for release-backed schedulability claims (FR-249).
//!
//! A claim first runs the concrete event search, which alone can refute and is
//! bounded by the finite task-product state space. When it neither refutes nor is
//! cancelled, the source closure is tried first: when no checked task release
//! is reachable, its ordinary zone proof supplies the no-release certificate.
//! Otherwise the symbolic pass (FR-418) runs: the engine's own zone
//! exploration writes the task-product certificate, the certificate is spelled
//! as JSON and read back, and `check_zone_certificate` runs on what was read.
//! `proved` is settled only for an accepted certificate. Anything else (an
//! uncertifiable set, a reachable deadline miss, a stop or a fault) leaves the
//! concrete search's own outcome to settle.
//!
//! Decisions:
//! - The concrete search runs first because the symbolic quotient of a large
//!   refutable set can exhaust its event-state graph before reaching a miss, while
//!   the concrete search refutes within its own small bound.
//! - An accepted proof overrides a bounded concrete stop. The run-time
//!   cross-check between the shared S3 `TaskAutomaton` lowering and the
//!   concrete FR-419 `TaskProductSystem` is only the concrete search not
//!   refuting; the S3 sampled cross-check tests are the guard for agreement.
//! - The pass stops at the first reachable miss and builds no certificate,
//!   including a miss FR-418 would allow as a time-locked `locked` node: a
//!   completeness loss only, the concrete search then decides.
//! - The pass bounds each symbolic state, edge and stored zone byte, and
//!   retained byte against `zone_check.*` and `analysis.retained_bytes`; the
//!   item's `max_states` and `max_transitions` bound its states and edges.

use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::{Budget, OutputAdmission};
use fsl_eval::context::EvalContext;
use fsl_foundation::task_transition::TaskProductTransition;
use fsl_foundation::RequestIndex;
use fsl_foundation::Setting;
use fsl_route::Mode;

use ix_trace_rs::implements;

use super::accounting;
use super::timed_item::{certificate_limits, with_stated, zone_limits};
use super::{AnalyzeItem, EngineReport, Refusal};
use fsl_replay::outcome::accounting::{AccountingError, AccountingSettlement, ItemAccounting};
use fsl_replay::ZoneCertificateScope;
use fsl_replay_base::proof_result::{RetainedOutput, SharedOutput};

#[cfg(test)]
mod clock_order;
mod readmission_output;
#[cfg(test)]
mod readmission_tests;
pub(super) use readmission_output::readmission_diagnostic;

/// What the symbolic pass and the checker made of a closed task-product search.
#[derive(Debug)]
pub struct TaskProof {
    /// How the proof attempt ended.
    pub verdict: ProofVerdict,
    /// The certificate wire the checker read, when one was built.
    pub certificate: Option<serde_json::Value>,
    native_certificate: Option<Box<fsl_replay::ZoneCertificate<OccurrenceKey>>>,
}

#[cfg(test)]
impl TaskProof {
    pub(super) fn without_certificate(verdict: ProofVerdict) -> Self {
        Self {
            verdict,
            certificate: None,
            native_certificate: None,
        }
    }
}

/// How a task-product proof attempt ended.
#[derive(Debug)]
pub enum ProofVerdict {
    /// FR-418's checker returned this verdict for the certificate.
    Checked(fsl_replay::ZoneCertificateVerdict),
    /// Neither closure method certifies the set, or a miss or an
    /// overflow is reachable: no certificate states a proof.
    Uncertified,
    /// A limit or a cancel stopped the pass.
    Stopped(fsl_replay::IncompleteCause),
    /// The original pass stop retained with its terminal settlement.
    StoppedShared(SharedOutput<fsl_replay::IncompleteCause>),
    /// The original checker stop retained with its terminal settlement.
    CheckedStoppedShared(SharedOutput<fsl_replay::IncompleteCause>),
    /// The original checker rejection and its admitted shared locus.
    CheckedRejectedShared {
        /// The failed checker rule.
        rule: fsl_replay::CertificateRule,
        /// The original typed locus retained beside terminal output.
        at: fsl_replay::SharedCertificateLocus,
    },
    /// The engine or the checker could not run: a tool fault, never a verdict.
    Fault,
}

impl TaskProof {
    /// Move a deciding stop into its one request-funded shared source.
    ///
    /// # Errors
    /// Returns this complete original proof when its request owner refuses storage.
    #[implements("FR-235-AC-1", "FR-226-AC-16", "FSpec-FR-331-AC-87")]
    pub(super) fn into_settlement(
        self,
        outcome: &crate::zone_check::TaskProductSearchOutcome,
        ctx: &EvalContext<'_>,
    ) -> Result<(Self, Option<fsl_replay::TerminalValue>), (Box<Self>, filament_exact::Stop)>
    {
        use fsl_replay::{TerminalValue, ZoneCertificateVerdict};
        let closed = matches!(
            outcome,
            crate::zone_check::TaskProductSearchOutcome::Stopped {
                cause: crate::zone_check::TaskProductSearchStop::RegionClosureRequired,
                ..
            }
        );
        let needs_storage = matches!(&self.verdict, ProofVerdict::Checked(ZoneCertificateVerdict::Stopped(_)))
            || (closed && matches!(&self.verdict, ProofVerdict::Stopped(_)));
        let storage = if needs_storage {
            match RetainedOutput::<fsl_replay::IncompleteCause>::reserve(ctx.bounds(), ctx.builder()) {
                Ok(storage) => Some(storage),
                Err(stop) => return Err((Box::new(self), stop)),
            }
        } else {
            None
        };
        let Self {
            verdict,
            certificate,
            native_certificate,
        } = self;
        let (verdict, value) = match verdict {
            ProofVerdict::Checked(ZoneCertificateVerdict::Accepted) => (
                ProofVerdict::Checked(ZoneCertificateVerdict::Accepted),
                Some(TerminalValue::Proved {
                    basis: fsl_replay::ProofBasis::ZoneCertified,
                    certification: fsl_replay::Certification::Certified,
                }),
            ),
            ProofVerdict::Checked(ZoneCertificateVerdict::Rejected(rejection)) => {
                let rule = rejection.rule;
                let at = match fsl_replay::SharedCertificateLocus::try_new(
                    rejection.at, ctx.bounds(), ctx.builder(),
                ) {
                    Ok(at) => at,
                    Err((at, failure)) => {
                        return Err((
                            Box::new(Self {
                                verdict: ProofVerdict::Checked(ZoneCertificateVerdict::Rejected(
                                    fsl_replay::CertificateRejection { rule, at },
                                )),
                                certificate,
                                native_certificate,
                            }),
                            failure,
                        ));
                    }
                };
                let value = TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::CertificateRejected {
                        rule,
                        at: at.clone(),
                    },
                );
                (
                    ProofVerdict::CheckedRejectedShared { rule, at },
                    Some(value),
                )
            }
            ProofVerdict::CheckedRejectedShared { rule, at } => {
                let value = TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::CertificateRejected {
                        rule,
                        at: at.clone(),
                    },
                );
                (
                    ProofVerdict::CheckedRejectedShared { rule, at },
                    Some(value),
                )
            }
            ProofVerdict::Checked(ZoneCertificateVerdict::Stopped(cause)) => {
                let cause = RetainedOutput::from_reserved(cause, storage.expect("checked stop reserved"));
                let value = TerminalValue::IncompleteShared(std::sync::Arc::clone(&cause));
                (ProofVerdict::CheckedStoppedShared(cause), Some(value))
            }
            ProofVerdict::Stopped(cause) if closed => {
                let cause = RetainedOutput::from_reserved(cause, storage.expect("closed stop reserved"));
                let value = TerminalValue::IncompleteShared(std::sync::Arc::clone(&cause));
                (ProofVerdict::StoppedShared(cause), Some(value))
            }
            ProofVerdict::CheckedStoppedShared(cause) => {
                let value = TerminalValue::IncompleteShared(std::sync::Arc::clone(&cause));
                (ProofVerdict::CheckedStoppedShared(cause), Some(value))
            }
            ProofVerdict::StoppedShared(cause) if closed => {
                let value = TerminalValue::IncompleteShared(std::sync::Arc::clone(&cause));
                (ProofVerdict::StoppedShared(cause), Some(value))
            }
            ProofVerdict::Fault if closed => (ProofVerdict::Fault, Some(TerminalValue::Failed)),
            verdict @ (ProofVerdict::Stopped(_)
            | ProofVerdict::StoppedShared(_)
            | ProofVerdict::Fault
            | ProofVerdict::Uncertified) => (verdict, None),
        };
        Ok((
            Self {
                verdict,
                certificate,
                native_certificate,
            },
            value,
        ))
    }
}

/// The bounded task-product result retained for FR-621 settlement.
#[derive(Debug)]
pub struct TaskProductReport {
    pub(crate) native_refutation: Option<fsl_replay::TerminalRecord>,
    pub(crate) readmission_entered: bool,
    pub(crate) readmission_stop: Option<Box<fsl_foundation::stop_record::StopRecord>>,
    /// The symbolic proof attempt, made if the concrete search did not refute
    /// and was not cancelled.
    pub proof: Option<TaskProof>,
    /// EN-6's task-product search result.
    pub outcome: crate::zone_check::TaskProductSearchOutcome,
    /// FR-364 counterexample wire, populated only after the task trace replays.
    pub counterexample: Option<serde_json::Value>,
    /// FSpec FR-331 `task_search` frontier evidence of a bounded stop, without
    /// its `identity`; present only for a stop that retained a frontier.
    pub task_search: Option<serde_json::Value>,
    pub(crate) backend_counterexample: Option<fsl_replay::ReferenceOutput>,
    pub(crate) backend_task_search: Option<fsl_replay::ReferenceOutput>,
    pub(crate) backend_certificate: Option<fsl_replay::ReferenceOutput>,
    pub(crate) temporal_counterexample:
        Option<Box<fsl_replay::TemporalCounterexample<TaskProductTransition>>>,
}

/// Build EN-6's task-product item when the item's claim names a release-backed
/// schedulability claim. `None` means the checked task set has no releases.
#[implements("FR-940-AC-61", "FR-286-AC-31", "FR-940-AC-67", "FR-940-AC-76")]
#[implements("FR-237-AC-16")]
pub(super) fn item<'a>(
    analysis: &'a super::RunInput<'a>,
    binding: &'a super::SubjectBinding<'a>,
    limits: super::AnalyzeLimits,
    item: &'a super::request::ClaimItem,
    cancel: &filament_exact::Cancel,
) -> Option<AnalyzeItem<'a>> {
    prepared_item(
        super::request::simulation(&analysis.model, binding, &limits),
        limits,
        &item.options,
        &item.claim,
        item.request_index,
        cancel,
    )
}

/// Run the task product over the selected input's original model owners.
#[implements("FR-940-AC-76", "FR-940-AC-67")]
pub(super) fn prepared_item<'a>(
    simulation: fsl_eval::simulation::model::ModelSimulationRequest<'a>,
    limits: super::AnalyzeLimits,
    options: &super::ItemOptions,
    claim: &OccurrenceKey,
    index: RequestIndex,
    cancel: &filament_exact::Cancel,
) -> Option<AnalyzeItem<'a>> {
    let selected = {
        simulation.input.reference_budget()?;
        // The selection runs under the request's bounds and cancel.
        let root = limits.route_root(cancel);
        let exec = root.exec();
        let mut context = fsl_package::input_preparation::InputPreparation::new(
            exec.bounds(),
            exec.builder(),
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "task-product-selection",
            },
        );
        match simulation
            .input
            .prepare_task_occurrence(claim, &mut context)
        {
            Ok(selected) => selected?,
            Err(original) => {
                return Some(AnalyzeItem::new_with_output_admission(
                    index,
                    Capability::Schedulability,
                    Some(DeclarationFamily::RealTime),
                    Mode::Bounded,
                    crate::zone_check::manifest::BACKEND_ID,
                    move |_, _, _, _, _| {
                        Ok(EngineReport::Refused(super::items::preparation_refusal(
                            &original,
                        )))
                    },
                ))
            }
        }
    };
    prepared_item_selected(simulation, limits, options, claim, index, selected)
}

/// Borrow only the original premises already selected by the shared frontend.
#[implements("FR-940-AC-76", "FR-940-AC-67")]
pub(super) fn prepared_item_selected<'a>(
    simulation: fsl_eval::simulation::model::ModelSimulationRequest<'a>,
    limits: super::AnalyzeLimits,
    options: &super::ItemOptions,
    claim: &OccurrenceKey,
    index: RequestIndex,
    selected: fsl_eval::simulation::model::TaskProductSelection<'a>,
) -> Option<AnalyzeItem<'a>> {
    let (_task_sets, checked_claim, _task_set, first_release) = selected;
    let model = first_release.operation().model();
    let package = &first_release.operation().key().package;
    let claim = claim.clone();
    let bounds = bounds(limits.engines, options);
    Some(AnalyzeItem::new_with_output_admission(
        index,
        Capability::Schedulability,
        Some(DeclarationFamily::RealTime),
        Mode::Bounded,
        crate::zone_check::manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, output_admission| {
            let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
            let root = limits.route_root(cancel);
            let mut exec = root.exec();
            let report = (|| {
                let simulation = simulation.clone();
                let Some(replay_subject) = fsl_replay::checked_subject(&simulation, Vec::new())
                else {
                    return EngineReport::Refused(Refusal::Failed(BROKEN));
                };
                let certificate_simulation = simulation.clone();
                let system =
                    match fsl_eval::simulation::model::ModelSystem::new(simulation, &mut exec) {
                        Ok(system) => system,
                        Err(failure) => {
                            return EngineReport::Refused(super::items::admission(&failure))
                        }
                    };
                let timed = match fsl_eval::simulation::model::TimedSystem::in_package(
                    &system, model, package, &exec,
                ) {
                    Ok(timed) => timed,
                    Err(refusal) => {
                        return EngineReport::Refused(super::timed_item::subject_refusal(&refusal))
                    }
                };
                let product = match fsl_eval::simulation::model::TaskProductSystem::from_selection(
                    timed, selected, &exec,
                ) {
                    Ok(product) => product,
                    Err(fsl_eval::simulation::model::TaskProductPlanRefusal::Stopped(
                        fsl_eval::simulation::model::ModelKeyError::Stopped(stop),
                    )) => return EngineReport::Refused(super::items::kernel_stop_refusal(stop)),
                    Err(_) => return EngineReport::Refused(Refusal::Failed(BROKEN)),
                };
                // The concrete search first; only it refutes, so a refutable set
                // never waits on the symbolic pass's far larger quotient. The pass runs only for a search that
                // neither refuted nor was cancelled, and an accepted proof settles
                // the item `proved` over whatever bounded stop the search ended on.
                let mut outcome = match crate::zone_check::check_task_product(
                    &product,
                    &mut exec,
                ) {
                    Ok(outcome) => outcome,
                    Err(crate::zone_check::TaskProductSearchRefusal::Stopped(stop)) => {
                        return EngineReport::Refused(Refusal::Incomplete(
                            super::stop_cause(&stop),
                        ));
                    }
                    Err(crate::zone_check::TaskProductSearchRefusal::TimedSource(
                        fsl_eval::simulation::model::TimedStop::PredicateStopped(stop),
                    )) => {
                        return EngineReport::Refused(super::items::kernel_stop_refusal(stop));
                    }
                    Err(crate::zone_check::TaskProductSearchRefusal::TimedSource(
                        fsl_eval::simulation::model::TimedStop::Expansion(expansion),
                    )) => {
                        if let Some(stop) = expansion.kernel {
                            return EngineReport::Refused(
                                super::items::kernel_stop_refusal(*stop),
                            );
                        }
                        return EngineReport::Refused(Refusal::Failed(BROKEN));
                    }
                    Err(crate::zone_check::TaskProductSearchRefusal::StateKey(
                        fsl_eval::simulation::model::TaskProductStateKeyRefusal::Stopped(stop),
                    )) => {
                        return EngineReport::Refused(super::items::kernel_stop_refusal(stop));
                    }
                    Err(_) => return EngineReport::Refused(Refusal::Failed(BROKEN)),
                };
                let proof = match &outcome {
                    crate::zone_check::TaskProductSearchOutcome::Refuted(_)
                    | crate::zone_check::TaskProductSearchOutcome::Stopped {
                        cause: crate::zone_check::TaskProductSearchStop::Cancelled(_),
                        ..
                    }
                    | crate::zone_check::TaskProductSearchOutcome::Stopped {
                        cause: crate::zone_check::TaskProductSearchStop::Stopped(_),
                        ..
                    } => TaskProof {
                        verdict: ProofVerdict::Uncertified,
                        certificate: None,
                        native_certificate: None,
                    },
                    crate::zone_check::TaskProductSearchOutcome::Stopped { .. } => {
                        match prove(
                            &product,
                            certificate_simulation,
                            TaskProofClaim {
                                model,
                                checked_claim,
                                claim: &claim,
                            },
                            bounds,
                            cancel,
                            &mut exec,
                            &mut accounting,
                        ) {
                            Ok(proof) => proof,
                            Err(stop) => {
                                return EngineReport::Refused(
                                    super::items::kernel_stop_refusal(stop),
                                )
                            }
                        }
                    }
                };
                if let ProofVerdict::Stopped(cause)
                | ProofVerdict::Checked(fsl_replay::ZoneCertificateVerdict::Stopped(cause)) =
                    &proof.verdict
                {
                    accounting::update(&mut accounting, |record| {
                        accounting::incomplete_stop(record, cause)
                    });
                }
                if matches!(
                    proof.verdict,
                    ProofVerdict::Checked(fsl_replay::ZoneCertificateVerdict::Accepted)
                ) {
                    // The proof decides, so no bounded-search frontier is reported.
                    outcome = crate::zone_check::TaskProductSearchOutcome::Stopped {
                        cause: crate::zone_check::TaskProductSearchStop::RegionClosureRequired,
                        frontier: Vec::new(),
                        expanded: 0,
                        transitions: 0,
                    };
                }
                if let crate::zone_check::TaskProductSearchOutcome::Stopped {
                    cause: crate::zone_check::TaskProductSearchStop::Cancelled(source),
                    ..
                } = &outcome
                {
                    return EngineReport::Refused(Refusal::Incomplete(
                        fsl_replay::IncompleteCause::Cancelled { source: *source },
                    ));
                }
                if let crate::zone_check::TaskProductSearchOutcome::Stopped {
                    cause: crate::zone_check::TaskProductSearchStop::Stopped(stop),
                    ..
                } = &outcome
                {
                    return EngineReport::Refused(Refusal::Incomplete(super::stop_cause(stop)));
                }
                let candidate = match &outcome {
                    crate::zone_check::TaskProductSearchOutcome::Refuted(refutation) => {
                        match task_counterexample(&product, &refutation.trace, &claim, &mut exec) {
                            Ok(candidate) => candidate,
                            Err(stop) => {
                                return EngineReport::Refused(Refusal::TaskReplay(Box::new(stop.into())));
                            }
                        }
                    }
                    crate::zone_check::TaskProductSearchOutcome::Stopped { .. } => None,
                };
                let mut replay_resources = fsl_replay::TaskReplayResources {
                    exec: &mut exec,
                    identity: product.source().system().identity_limits(),
                };
                let mut report = match readmitted_report(
                    index,
                    &product,
                    &replay_subject,
                    &claim,
                    candidate,
                    &mut replay_resources,
                    outcome,
                    output_admission,
                ) {
                    Ok(result) => result,
                    Err(refusal) => return EngineReport::Refused(refusal),
                };
                let task_search = match &report.outcome {
                    // Unresolved dynamics carries no claimed limit (FSpec FR-331).
                    crate::zone_check::TaskProductSearchOutcome::Stopped {
                        cause:
                            crate::zone_check::TaskProductSearchStop::UnresolvedChoice
                            | crate::zone_check::TaskProductSearchStop::QueueOverflow,
                        frontier,
                        ..
                    } if !frontier.is_empty() => {
                        match task_search_evidence(&product, frontier, &mut exec) {
                            Ok(evidence) => evidence,
                            Err(stop) => {
                                return EngineReport::Refused(Refusal::TaskReplay(Box::new(stop.into())));
                            }
                        }
                    }
                    _ => None,
                };
                let counterexample = &report.counterexample;
                let mut backend_counterexample = None;
                let mut backend_task_search = None;
                let mut backend_certificate = None;
                let output = super::reference_output::with_system_context(
                    &system,
                    exec.bounds(),
                    exec.builder(),
                    |scope| {
                        backend_counterexample = counterexample
                            .as_ref()
                            .map(|wire| {
                                scope.retain_output(
                                    &serde_json::json!({
                                        "request_index": index.get(),
                                        "backend": crate::zone_check::manifest::BACKEND_ID,
                                        "counterexample": wire,
                                    }),
                                    fsl_replay::ReferenceOutputKind::TaskCounterexample,
                                )
                            })
                            .transpose()?;
                        backend_task_search = task_search
                            .as_ref()
                            .map(|wire| {
                                scope.retain_output(
                                    wire,
                                    fsl_replay::ReferenceOutputKind::TaskSearch,
                                )
                            })
                            .transpose()?;
                        if matches!(
                            proof.verdict,
                            ProofVerdict::Checked(fsl_replay::ZoneCertificateVerdict::Accepted)
                        ) {
                            if let Some(certificate) = &proof.native_certificate {
                                let identity = fsl_replay::certificate_identity_wire(&claim, model)
                                    .map_err(|_| {
                                        fsl_replay::ReferenceOutputError::ZoneWire(
                                            fsl_replay::ZoneCertificateWireError::Unspelled,
                                        )
                                    })?;
                                backend_certificate = Some(scope.retain_zone_certificate(
                                    certificate,
                                    identity,
                                    Some((product.source(), &exec)),
                                )?);
                            }
                        }
                        Ok::<_, fsl_replay::ReferenceOutputError>(())
                    },
                );
                match output {
                    Ok(Some(Ok(()))) | Ok(None) => {}
                    Ok(Some(Err(cause))) | Err(cause) => {
                        return EngineReport::Refused(Refusal::ReferenceOutput(Box::new(cause)))
                    }
                }
                report.task_search = task_search;
                report.backend_counterexample = backend_counterexample;
                report.backend_task_search = backend_task_search;
                report.backend_certificate = backend_certificate;
                report.proof = Some(proof);
                EngineReport::TaskProduct(Box::new(report), None)
            })();
            let report = match report {
                EngineReport::TaskProduct(mut report, _) => {
                    let value = if report.counterexample.is_none() {
                        match report.proof.take() {
                            Some(proof) => {
                                match proof.into_settlement(&report.outcome, &exec) {
                                    Ok((proof, value)) => {
                                        report.proof = Some(proof);
                                        value
                                    }
                                    Err((proof, failure)) => {
                                        report.proof = Some(*proof);
                                        return Err(super::AnalyzeRefusal::TaskProofRetention {
                                            failure,
                                            report,
                                            accounting: Box::new(accounting),
                                        });
                                    }
                                }
                            }
                            None => None,
                        }
                    } else {
                        None
                    };
                    EngineReport::TaskProduct(report, value)
                }
                report => report,
            };
            Ok(report.with_accounting(accounting))
        },
    ))
}

#[implements("FR-237-AC-10")]
fn task_counterexample(
    product: &fsl_eval::simulation::model::TaskProductSystem<'_, '_>,
    trace: &fsl_eval::simulation::model::TaskProductTrace,
    claim: &OccurrenceKey,
    exec: &mut EvalContext<'_>,
) -> Result<Option<(
    fsl_replay::TemporalCounterexample<TaskProductTransition>,
    serde_json::Value,
)>, fsl_eval::simulation::model::TaskProductReplayRefusal> {
    use fsl_replay::{CounterexampleKind, Lasso, ModelStep, TemporalCounterexample};

    // A finite missed-deadline prefix is useful search evidence, but FR-249
    // settles a violation only with FR-364's replay-checked divergent
    // continuation (lasso or terminal stutter). Keep a bare prefix incomplete.
    if trace.lasso_entry.is_none() {
        return Ok(None);
    }
    let states = product.replay_trace_states(trace, exec)?;
    let exec: &EvalContext<'_> = exec;
    let terminal_stutter_delay = match trace.steps.last() {
        Some(step) if matches!(&step.transition, TaskProductTransition::TerminalStutter) => {
            Some(
                step.delay
                    .checked_copy(exec.bounds(), exec.builder())
                    .map_err(|stop| {
                        fsl_eval::simulation::model::TaskProductReplayRefusal::TimedSource(
                            fsl_eval::simulation::model::TimedStop::from(stop),
                        )
                    })?,
            )
        }
        _ => None,
    };
    let prefix_steps = if terminal_stutter_delay.is_some() {
        let Some(end) = trace.steps.len().checked_sub(1) else {
            return Ok(None);
        };
        &trace.steps[..end]
    } else {
        &trace.steps
    };
    let mut prefix = Vec::with_capacity(prefix_steps.len());
    for (index, step) in prefix_steps.iter().enumerate() {
        exec.bounds().poll().map_err(|stop| {
            fsl_eval::simulation::model::TaskProductReplayRefusal::TimedSource(
                fsl_eval::simulation::model::TimedStop::from(stop),
            )
        })?;
        let Some(state) = states.get(index + 1) else {
            return Ok(None);
        };
        let key = match product.state_key(state, exec) {
            Ok(key) => key,
            Err(fsl_eval::simulation::model::TaskProductStateKeyRefusal::Stopped(stop)) => {
                return Err(fsl_eval::simulation::model::TaskProductReplayRefusal::TimedSource(
                    fsl_eval::simulation::model::TimedStop::from(stop),
                ));
            }
            Err(_) => return Ok(None),
        };
        let delay = step
            .delay
            .checked_copy(exec.bounds(), exec.builder())
            .map_err(|stop| {
                fsl_eval::simulation::model::TaskProductReplayRefusal::TimedSource(
                    fsl_eval::simulation::model::TimedStop::from(stop),
                )
            })?;
        prefix.push(ModelStep {
            transition: step.transition.clone(),
            post_state: fsl_eval::simulation::StateKey::from_canonical_bytes(key),
            delay: Some(delay),
        });
    }
    let counterexample = TemporalCounterexample {
        initial_state: trace.initial_state,
        prefix,
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: trace.lasso_entry.map(|entry| Lasso {
            entry,
            terminal_stutter: terminal_stutter_delay.is_some(),
            terminal_stutter_delay,
        }),
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let wire = match fsl_replay::task_temporal_wire(&counterexample, None, Some(claim)) {
        Ok(wire) => wire,
        Err(fsl_replay::outcome::counterexample::CounterexampleWireError::Stopped(stop)) => {
            return Err(fsl_eval::simulation::model::TaskProductReplayRefusal::TimedSource(
                fsl_eval::simulation::model::TimedStop::from(stop),
            ));
        }
        Err(_) => return Ok(None),
    };
    Ok(Some((counterexample, wire)))
}

/// Read the candidate bytes and replay with the original invocation policies.
#[implements("FR-237-AC-10", "FR-237-AC-12", "FR-237-AC-16")]
#[implements("FR-289-AC-3")]
#[expect(
    clippy::result_large_err,
    reason = "FR-169-AC-8 and FR-331-AC-87 require the original state-graph instance to return without allocation on denial; the shared graph refusal remains inline."
)]
fn readmit_task_counterexample(
    index: RequestIndex,
    product: &fsl_eval::simulation::model::TaskProductSystem<'_, '_>,
    subject: &fsl_replay::CheckedSubject<'_>,
    claim: &OccurrenceKey,
    candidate: Option<(
        fsl_replay::TemporalCounterexample<TaskProductTransition>,
        serde_json::Value,
    )>,
    resources: &mut fsl_replay::TaskReplayResources<'_, '_>,
    output: &mut OutputAdmission,
) -> Result<
    Option<(
        fsl_replay::TemporalCounterexample<TaskProductTransition>,
        serde_json::Value,
        fsl_replay::TerminalRecord,
    )>,
    Refusal,
> {
    let Some((counterexample, wire)) = candidate else {
        return Ok(None);
    };
    let operations = fsl_replay::OperationIdentities::from_identity_texts(
        product.source().system().operation_identity_texts(),
    );
    let mut native_refusal = None;
    let mut native_terminal = None;
    let reproduced = fsl_replay::replay_model_trace_document(
        &wire,
        fsl_replay::TraceAlphabet::Task,
        &operations,
        |read| match read {
            fsl_replay::outcome::ReadCounterexample::Task(payload) => {
                match fsl_replay::settle::model_check::task_settle::settle_task_counterexample(
                    index,
                    fsl_foundation::BackendId::new(crate::zone_check::manifest::BACKEND_ID),
                    fsl_replay::settle::model_check::task_settle::TaskCounterexample {
                        subject,
                        claim,
                        max_clocks: product.source().max_clocks(),
                        payload,
                    },
                    resources,
                ) {
                    Ok(Some(terminal)) => {
                        native_terminal = Some(terminal);
                        Ok(true)
                    }
                    Ok(None) => Ok(false),
                    Err(error) => {
                        native_refusal = Some(error);
                        Ok(false)
                    }
                }
            }
            fsl_replay::outcome::ReadCounterexample::Model(_) => Ok(false),
        },
    );
    if let Some(error) = native_refusal {
        return Err(match error {
            fsl_replay::settle::model_check::task_settle::TaskTerminalRefusal::Replay(error) => {
                Refusal::TaskReplay(Box::new(error))
            }
            fsl_replay::settle::model_check::task_settle::TaskTerminalRefusal::Stopped(
                failure,
            ) => Refusal::ReplayMaterialization(Box::new(
                fsl_replay::ReplayRefusal::ValueMaterialization(failure),
            )),
        });
    }
    let reproduced =
        reproduced.map_err(|error| Refusal::TaskCounterexampleWire(Box::new(error)))?;
    Ok(if reproduced {
        native_terminal.map(|terminal| (counterexample, wire, terminal))
    } else {
        None
    })
}

const BROKEN: filament_semantic_value::catalog::CatalogCode =
    filament_semantic_value::catalog::CatalogCode::new(
        "runtime_invariant",
        "established-invariant-broken",
    );

/// The denial's native payload moves to the held item; it is never replayed.
#[implements("FR-237-AC-16")]
#[expect(
    clippy::result_large_err,
    reason = "FR-169-AC-8 and FR-331-AC-87 require the original state-graph instance to return without allocation on denial; the shared graph refusal remains inline."
)]
fn readmission_result<T>(
    result: Result<Option<T>, Refusal>,
) -> Result<
    (
        Option<T>,
        Option<Box<fsl_foundation::stop_record::StopRecord>>,
    ),
    Refusal,
> {
    use fsl_foundation::stop_record::StopCause;
    match result {
        Ok(value) => Ok((value, None)),
        Err(Refusal::TaskReplay(error)) => match *error {
            fsl_replay::outcome::TaskProductTraceReplayRefusal::Resources(
                fsl_replay::TaskReplayResourceRefusal::Stopped(stop),
            ) => match stop.cause {
                // An interruption is an incomplete item, never a bound stop
                // with readmission evidence.
                StopCause::Deadline | StopCause::Cancelled => {
                    Err(Refusal::Incomplete(crate::analyze::stop_cause(&stop)))
                }
                _ => Ok((None, Some(stop))),
            },
            other => Err(Refusal::TaskReplay(Box::new(other))),
        },
        Err(other) => Err(other),
    }
}

/// Construct the same report for an entered replay and a pre-entry search stop.
#[implements("FR-237-AC-16")]
#[implements("FR-289-AC-3")]
#[expect(
    clippy::result_large_err,
    reason = "FR-169-AC-8 and FR-331-AC-87 require the original state-graph instance to return without allocation on denial; the shared graph refusal remains inline."
)]
fn readmitted_report(
    index: RequestIndex,
    product: &fsl_eval::simulation::model::TaskProductSystem<'_, '_>,
    subject: &fsl_replay::CheckedSubject<'_>,
    claim: &OccurrenceKey,
    candidate: Option<(
        fsl_replay::TemporalCounterexample<TaskProductTransition>,
        serde_json::Value,
    )>,
    resources: &mut fsl_replay::TaskReplayResources<'_, '_>,
    outcome: crate::zone_check::TaskProductSearchOutcome,
    output: &mut OutputAdmission,
) -> Result<TaskProductReport, Refusal> {
    let readmission_entered = candidate.is_some();
    let (reproduced, readmission_stop) = readmission_result(readmit_task_counterexample(
        index, product, subject, claim, candidate, resources, output,
    ))?;
    let counterexample = reproduced.as_ref().map(|(_, wire, _)| wire.clone());
    let (temporal_counterexample, native_refutation) = match reproduced {
        Some((temporal, _, terminal)) => (Some(Box::new(temporal)), Some(terminal)),
        None => (None, None),
    };
    Ok(TaskProductReport {
        native_refutation,
        readmission_entered,
        readmission_stop,
        outcome,
        counterexample,
        temporal_counterexample,
        task_search: None,
        backend_counterexample: None,
        backend_task_search: None,
        backend_certificate: None,
        proof: None,
    })
}

/// The FSpec FR-331 `task_search` frontier evidence of a stopped search,
/// without its `identity`, which the result writer adds from the item's
/// certificate identity.
///
/// Nodes are the product states along every frontier path and the frontier
/// states themselves. Each carries its exact clock valuation as a point zone,
/// in the order of the source's clock places followed by each task slot's
/// service and nominal-deadline clocks. Every bound is scaled by one factor,
/// the least common multiple of the valuations' denominators. A path's edges
/// carry the exact transition identities; delays between them are not edges.
/// Returns `None` when a frontier path no longer replays or a state cannot be
/// keyed, so a record is never given evidence that does not replay.
fn task_search_evidence(
    product: &fsl_eval::simulation::model::TaskProductSystem<'_, '_>,
    frontier: &[crate::zone_check::TaskProductSearchFrontier],
    exec: &mut EvalContext<'_>,
) -> Result<Option<serde_json::Value>, fsl_eval::simulation::model::TaskProductReplayRefusal> {
    use crate::zone_check::TaskProductSearchStop as Stop;
    use serde_json::json;

    struct Node {
        key: fsl_eval::simulation::StateKey,
        clocks: Vec<filament_exact::Rational>,
        depth: u64,
        expanded: bool,
    }
    let stopped = |stop| {
        fsl_eval::simulation::model::TaskProductReplayRefusal::TimedSource(
            fsl_eval::simulation::model::TimedStop::from(stop),
        )
    };
    let evidence = (|| -> Result<Option<serde_json::Value>, fsl_eval::simulation::model::TaskProductReplayRefusal> {
    let mut nodes: Vec<Node> = Vec::new();
    let mut lookup = std::collections::HashMap::new();
    // Rationals have bounded equality but intentionally have no Rust `Ord`;
    // compare the retained values directly instead of building an ordered key.
    let mut add = |state: &fsl_eval::simulation::model::TaskProductState,
                   depth: u64,
                   expanded: bool,
                   exec: &EvalContext<'_>|
     -> Result<Option<usize>, fsl_eval::simulation::model::TaskProductReplayRefusal> {
        let key = match product.state_key(state, exec) {
            Ok(bytes) => fsl_eval::simulation::StateKey::from_canonical_bytes(bytes),
            Err(fsl_eval::simulation::model::TaskProductStateKeyRefusal::Stopped(stop)) => {
                return Err(stopped(stop));
            }
            Err(_) => return Ok(None),
        };
        let clocks = clock_values(product, state, exec).map_err(stopped)?;
        let mut clock_key = Vec::with_capacity(clocks.len());
        for value in &clocks {
            let numerator = value
                .numerator()
                .to_decimal_text(exec.bounds(), exec.builder())
                .map_err(stopped)?;
            let denominator = value
                .denominator()
                .to_decimal_text(exec.bounds(), exec.builder())
                .map_err(stopped)?;
            clock_key.push((numerator.as_str().to_owned(), denominator.as_str().to_owned()));
        }
        // A node is a state at one path length, either expanded or an open
        // leaf, so an edge always runs from depth d to depth d + 1 and an
        // open leaf is never also an expanded node. Kernel rationals have no
        // `Clone`, so the lookup key holds its own valuation.
        let at = *lookup
            .entry((
                key.as_bytes().to_vec(),
                clock_key,
                depth,
                expanded,
            ))
            .or_insert(nodes.len());
        if at == nodes.len() {
            nodes.push(Node {
                key,
                clocks,
                depth,
                expanded,
            });
        }
        Ok(Some(at))
    };
    let mut edges = Vec::new();
    let mut open_nodes = std::collections::BTreeMap::new();
    for open in frontier {
        exec.bounds().poll().map_err(stopped)?;
        let states = product.replay_trace_states(&open.trace, exec)?;
        let total = open.trace.steps.len();
        let Some(first) = states.first() else {
            return Ok(None);
        };
        let Some(mut previous) = add(first, 0, total != 0, exec)? else {
            return Ok(None);
        };
        for (index, step) in open.trace.steps.iter().enumerate() {
            exec.bounds().poll().map_err(stopped)?;
            let depth = u64::try_from(index + 1).map_err(|_| {
                fsl_eval::simulation::model::TaskProductReplayRefusal::Transition
            })?;
            // The path ends at the open node, which is not expanded.
            let Some(state) = states.get(index + 1) else {
                return Ok(None);
            };
            let Some(next) = add(state, depth, index + 1 < total, exec)? else {
                return Ok(None);
            };
            let transition: TaskProductTransition = step.transition.clone();
            let transition = match fsl_replay::task_product_transition_wire(&transition) {
                Ok(value) => value,
                Err(fsl_replay::outcome::counterexample::CounterexampleWireError::Stopped(stop)) => {
                    return Err(stopped(stop));
                }
                Err(_) => return Ok(None),
            };
            let edge = json!({"node": previous, "transition": transition, "target": next});
            // Frontier paths share prefixes; each edge is written once.
            let mut duplicate = false;
            for existing in &edges {
                exec.bounds().poll().map_err(stopped)?;
                if *existing == edge {
                    duplicate = true;
                    break;
                }
            }
            if !duplicate {
                edges.push(edge);
            }
            previous = next;
        }
        let node = previous;
        let (reason, mut dimensions) = match &open.stop {
            Stop::UnresolvedChoice => ("unresolved-choice", vec!["demand"]),
            Stop::QueueOverflow => ("unresolved-choice", vec!["queue"]),
            Stop::RegionClosureRequired | Stop::Cancelled(_) | Stop::Stopped(_) => return Ok(None),
        };
        // A search that stopped after a delay leaves that delay open.
        if !open.final_delay.is_zero() {
            dimensions.push("delay");
        }
        open_nodes.entry(node).or_insert((reason, dimensions));
    }
    let mut constants = Vec::new();
    for node in &nodes {
        exec.bounds().poll().map_err(stopped)?;
        for value in &node.clocks {
            exec.bounds().poll().map_err(stopped)?;
            constants.push(value.checked_copy(exec.bounds(), exec.builder()).map_err(stopped)?);
        }
    }
    let scaled = crate::zone_check::scale_constants(&constants, exec.route()).map_err(stopped)?;
    let mut cursor = 0;
    let mut written = Vec::with_capacity(nodes.len());
    for node in &nodes {
        exec.bounds().poll().map_err(stopped)?;
        let width = node.clocks.len();
        let Some(values) = scaled.constants().get(cursor..cursor + width) else {
            return Ok(None);
        };
        cursor += width;
        let bound = |row: usize,
                     column: usize|
         -> Result<Option<serde_json::Value>, fsl_eval::simulation::model::TaskProductReplayRefusal> {
            let at = |index: usize| {
                index
                    .checked_sub(1)
                    .and_then(|clock| values.get(clock))
                    .map(ToOwned::to_owned)
                    .unwrap_or_default()
            };
            let spelling = (at(row) - at(column)).to_string();
            let Some(integer) = fsl_foundation::identity_text::WireLimits::new(
                exec.bounds(),
                exec.builder(),
            )
            .parse_integer(&spelling)
            .map_err(stopped)? else {
                return Ok(None);
            };
            fsl_replay::shared_wire::DbmBound(Some((integer, false)))
                .value(exec.bounds(), exec.builder())
                .map(Some)
                .map_err(stopped)
        };
        let mut zone = Vec::with_capacity(width.saturating_add(1));
        for row in 0..=width {
            let mut values = Vec::with_capacity(width.saturating_add(1));
            for column in 0..=width {
                exec.bounds().poll().map_err(stopped)?;
                let Some(value) = bound(row, column)? else {
                    return Ok(None);
                };
                values.push(value);
            }
            zone.push(values);
        }
        written.push(json!({
            "state": match fsl_replay::state_key_wire(&node.key) {
                Ok(value) => value,
                Err(fsl_replay::outcome::counterexample::CounterexampleWireError::Stopped(stop)) => {
                    return Err(stopped(stop));
                }
                Err(_) => return Ok(None),
            },
            "depth": node.depth,
            "zone": zone,
            "expanded": node.expanded,
        }));
    }
    let mut rows = Vec::with_capacity(open_nodes.len());
    for (node, (reason, open)) in open_nodes {
        exec.bounds().poll().map_err(stopped)?;
        rows.push(json!({"node": node, "reason": reason, "open": open}));
    }
    let mut evidence = json!({
        "type": "task-search-frontier",
        "nodes": written,
        "edges": edges,
        "frontier": rows,
    });
    Ok(Some(evidence))
    })();
    evidence
}

/// The exact clock valuation of a task-product state: the source clock
/// places, then each task slot's service and time since nominal activation.
///
/// # Errors
///
/// The kernel stop of copying or subtracting a valuation under `exec`.
fn clock_values(
    product: &fsl_eval::simulation::model::TaskProductSystem<'_, '_>,
    state: &fsl_eval::simulation::model::TaskProductState,
    exec: &EvalContext<'_>,
) -> Result<Vec<filament_exact::Rational>, filament_exact::Stop> {
    use filament_exact::{Integer, Outcome, Rational, RationalArithmetic};
    let (bounds, storage) = (exec.bounds(), exec.builder());
    let zero = || Rational::from_parts(&Integer::zero(), &Integer::one(), bounds, storage);
    let mut clocks = Vec::with_capacity(state.source().clocks().values().len());
    for value in state.source().clocks().values() {
        bounds.poll()?;
        clocks.push(value.checked_copy(bounds, storage)?);
    }
    for (index, task) in product.plan().tasks.iter().enumerate() {
        bounds.poll()?;
        for slot in 0..task.max_jobs {
            bounds.poll()?;
            let mut live = None;
            for job in state.jobs() {
                bounds.poll()?;
                if job.task_index == index && job.slot == slot {
                    live = Some(job);
                    break;
                }
            }
            clocks.push(match live {
                Some(job) => job.service.checked_copy(bounds, storage)?,
                None => zero()?,
            });
            clocks.push(match live {
                Some(job) => match filament_exact::evaluate_rational_arithmetic(
                    RationalArithmetic::Subtract(state.now(), &job.activated_at),
                    None,
                    bounds,
                    storage,
                ) {
                    Outcome::Completed(value) => value,
                    Outcome::Stopped(stop) => return Err(stop),
                },
                None => zero()?,
            });
        }
    }
    Ok(clocks)
}

/// EN-6's bounds for the task product: the caller's settings, with each
/// member the item states in place of its setting (FR-239 "Budget sources").
fn bounds(engines: super::EngineBounds, options: &super::ItemOptions) -> super::EngineBounds {
    let stated = |member: Option<std::num::NonZeroU64>| member.map(std::num::NonZeroU64::get);
    let mut bounds = with_stated(
        engines,
        stated(options.max_states),
        stated(options.max_transitions),
    );
    bounds
}

struct TaskProofClaim<'a> {
    model: &'a str,
    checked_claim: &'a filament_checked::model::task::CheckedScheduleClaim,
    claim: &'a OccurrenceKey,
}

/// Source closure or the symbolic task pass, then FR-418's checker.
///
/// The engine closes its source graph without a reachable release, or explores
/// its own refined-region task quotient, and writes the certificate. The
/// certificate is then spelled as FR-418 JSON, read back,
/// and the checker runs on what it read, so `proved` rests on the bytes
/// emitted and never on the producer's in-memory value.
#[implements("FR-1051-AC-4", "FR-286-AC-31")]
#[implements("FR-1051-AC-43", "FSpec-FR-418-AC-23")]
fn prove<'a>(
    product: &fsl_eval::simulation::model::TaskProductSystem<'_, '_>,
    simulation: fsl_eval::simulation::model::ModelSimulationRequest<'a>,
    selected: TaskProofClaim<'_>,
    bounds: super::EngineBounds,
    cancel: &filament_exact::Cancel,
    exec: &mut EvalContext<'_>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
) -> Result<TaskProof, filament_exact::Stop> {
    use crate::zone_check::{SymbolicStop, TaskCertificateRefusal};
    let TaskProofClaim {
        model,
        checked_claim,
        claim,
    } = selected;
    let fault = || TaskProof {
        verdict: ProofVerdict::Fault,
        certificate: None,
        native_certificate: None,
    };
    let limits = certificate_limits(&bounds);
    let mut zone_limits = zone_limits(&bounds);
    // Task-product exploration has a finite state graph and cooperative route
    // polls. Do not reintroduce counted-work termination through the shared
    // zone-check limits used by other analysis routes.
    zone_limits.max_check_work = None;
    accounting::update(accounting, |record| {
        crate::analyze::settlement::accounting::zone_limits(record, zone_limits)?;
        record.set_limit(
            fsl_replay::ModelCheckLimit::MaxClocks.as_str(),
            product.source().max_clocks().get(),
        )
    });
    let budget = Budget::from_settings(&bounds, cancel);
    let automaton = match fsl_eval::simulation::model::TaskAutomaton::new(product, exec) {
        Ok(automaton) => automaton,
        Err(stop) => return Err(stop),
    };
    let source = match crate::zone_check::no_release_task_product_certificate(
        product,
        claim.clone(),
        zone_limits,
        exec,
    ) {
        Ok(certificate) => certificate,
        Err(crate::zone_check::ZoneCheckRefusal::Stopped(stop)) => {
            return Ok(TaskProof {
                verdict: ProofVerdict::Stopped(match stop {
                    crate::zone_check::ZoneStop::Cancelled => {
                        fsl_replay::IncompleteCause::Cancelled {
                            source: cancel
                                .cause()
                                .unwrap_or(filament_exact::CancelCause::Requested),
                        }
                    }
                    crate::zone_check::ZoneStop::LimitReached(limit) => {
                        let (limit, value) = match limit {
                            crate::zone_check::ZoneCheckLimit::MaxSymbolicStates(value) =>
                                (fsl_replay::ModelCheckLimit::ZoneMaxSymbolicStates, value),
                            crate::zone_check::ZoneCheckLimit::MaxSymbolicTransitions(value) => (
                                fsl_replay::ModelCheckLimit::ZoneMaxSymbolicTransitions,
                                value,
                            ),
                            crate::zone_check::ZoneCheckLimit::MaxAutomatonStates(value) => (
                                fsl_replay::ModelCheckLimit::ZoneMaxAutomatonStates,
                                value,
                            ),
                            crate::zone_check::ZoneCheckLimit::MaxZoneBytes(value) => {
                                (fsl_replay::ModelCheckLimit::ZoneMaxZoneBytes, value)
                            }
                            crate::zone_check::ZoneCheckLimit::MaxCheckWork(value) => {
                                (fsl_replay::ModelCheckLimit::ZoneMaxCheckWork, value)
                            }
                            crate::zone_check::ZoneCheckLimit::MaxClocks(value) => {
                                (fsl_replay::ModelCheckLimit::MaxClocks, value)
                            }
                        };
                        fsl_replay::IncompleteCause::LimitReached {
                            limit,
                            value,
                            required: None,
                        }
                    }
                }),
                certificate: None,
                native_certificate: None,
            });
        }
        Err(crate::zone_check::ZoneCheckRefusal::NativeConstruction(expansion)) => {
            if let Some(stop) = expansion.kernel {
                return Err(*stop);
            }
            return Ok(fault());
        }
        Err(crate::zone_check::ZoneCheckRefusal::SourceKey {
            original: fsl_eval::simulation::model::ModelKeyError::Stopped(stop),
            ..
        })
        | Err(crate::zone_check::ZoneCheckRefusal::Extent(
            fsl_semantics::family::ClassifyFailure::Stopped(stop),
        )) => return Err(stop),
        Err(_) => return Ok(fault()),
    };
    let built = if let Some(certificate) = source {
        certificate
    } else {
        accounting::update(accounting, |record| {
            record.set_limit(
                fsl_replay::ModelCheckLimit::AnalysisRetainedBytes.as_str(),
                budget.held_bound(fsl_foundation::held_setting!(
                    Setting::AnalysisRetainedBytes
                )),
            )
        });
        let graph = match crate::zone_check::explore_task_symbolic(
            &automaton,
            zone_limits,
            exec,
            same_task_template_identity,
        ) {
            Ok(graph) => graph,
            Err(SymbolicStop::Uncertified | SymbolicStop::Missed) => {
                return Ok(TaskProof {
                    verdict: ProofVerdict::Uncertified,
                    certificate: None,
                    native_certificate: None,
                });
            }
            Err(SymbolicStop::Stopped(stop)) => {
                return Ok(TaskProof {
                    verdict: ProofVerdict::Stopped(crate::analyze::stop_cause(&stop)),
                    certificate: None,
                    native_certificate: None,
                });
            }
            Err(SymbolicStop::Refused(_) | SymbolicStop::Fault(_)) => return Ok(fault()),
        };
        match crate::zone_check::task_product_certificate(&automaton, &graph, claim.clone(), exec) {
            Ok(built) => built,
            Err(
                TaskCertificateRefusal::Missed
                | TaskCertificateRefusal::NoDivergence
                | TaskCertificateRefusal::NoMember,
            ) => {
                return Ok(TaskProof {
                    verdict: ProofVerdict::Uncertified,
                    certificate: None,
                    native_certificate: None,
                });
            }
            Err(TaskCertificateRefusal::Shape) => return Ok(fault()),
            Err(TaskCertificateRefusal::Stopped(stop)) => return Err(stop),
        }
    };
    let Ok(identity) = fsl_replay::certificate_identity_wire(claim, model) else {
        return Ok(fault());
    };
    // Finite products have no source LU rows, but their task templates and
    // subtraction rows still bind arguments to checked source signatures.
    let transported = crate::zone_check::read_back_unchanged_with_source(
        &built,
        identity,
        claim,
        product.source(),
        exec,
    );
    let (wire, read) = match transported {
        Ok(Some(read_back)) => read_back,
        Ok(None) => return Ok(fault()),
        Err(stop) => return Err(stop),
    };
    let Some(subject) = fsl_replay::checked_subject(&simulation, Vec::new()) else {
        return Ok(fault());
    };
    accounting::update(accounting, |record| {
        accounting::zone_checker(record, limits)
    });
    let certificate_request = fsl_replay::ZoneCertificateRequest {
        identity: product.source().system().identity_limits(),
        subject,
        package_provision: Ok(None),
        model,
        max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
        item: fsl_replay::CertifiedItem::Schedulability {
            claim: checked_claim,
        },
    };
    let package_provision = match super::items::zone_certificate_with_provision(
        &certificate_request.subject,
        cancel,
    ) {
        Ok(provision) => provision,
        Err(refusal) => match import_view_stop(refusal) {
            Some(stop) => return Err(stop),
            None => return Ok(fault()),
        },
    };
    let certificate_request = fsl_replay::ZoneCertificateRequest {
        package_provision: Ok(package_provision.as_ref()),
        ..certificate_request
    };
    let verdict = match fsl_replay::check_zone_certificate(
        certificate_request,
        claim,
        &read,
        limits,
        exec,
    ) {
        Ok(verdict) => ProofVerdict::Checked(verdict),
        Err(fsl_replay::ZoneCertificateRefusal::NativeConstruction(expansion)) => {
            if let Some(stop) = expansion.kernel {
                return Err(*stop);
            }
            ProofVerdict::Fault
        }
        Err(fsl_replay::ZoneCertificateRefusal::Admission(failure)) => match *failure {
            fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                return Err(stop)
            }
            _ => ProofVerdict::Fault,
        },
        Err(fsl_replay::ZoneCertificateRefusal::Provision(refusal)) => {
            if let Some(stop) = import_view_stop(*refusal) {
                return Err(stop);
            }
            ProofVerdict::Fault
        }
        Err(fsl_replay::ZoneCertificateRefusal::TimedSubject(refusal)) => match *refusal {
            fsl_eval::simulation::model::TimedSubjectRefusal::Construction(expansion) => {
                if let Some(stop) = expansion.kernel {
                    return Err(*stop);
                }
                ProofVerdict::Fault
            }
            fsl_eval::simulation::model::TimedSubjectRefusal::Cancelled(cause) => {
                return Err(filament_exact::Stop::Cancelled { cause })
            }
            fsl_eval::simulation::model::TimedSubjectRefusal::NotSimulated(
                fsl_eval::simulation::NotSimulated::Stopped(stop),
            ) => return Err(stop),
            _ => ProofVerdict::Fault,
        },
        Err(fsl_replay::ZoneCertificateRefusal::SourceKey(
            fsl_eval::simulation::model::ModelKeyError::Stopped(stop),
        )) => return Err(stop),
        Err(fsl_replay::ZoneCertificateRefusal::TaskProductPlan(refusal)) => match *refusal {
            fsl_eval::simulation::model::TaskProductPlanRefusal::Stopped(
                fsl_eval::simulation::model::ModelKeyError::Stopped(stop),
            ) => return Err(stop),
            _ => ProofVerdict::Fault,
        },
        Err(_) => ProofVerdict::Fault,
    };
    Ok(TaskProof {
        verdict,
        certificate: Some(wire),
        native_certificate: Some(Box::new(read)),
    })
}

fn import_view_stop(refusal: fsl_package::ImportViewRefusal) -> Option<filament_exact::Stop> {
    match refusal {
        fsl_package::ImportViewRefusal::Read { refusal, .. } => match *refusal {
            fsl_foundation::diagnostic::StageFailure::Stopped(stop) => Some(stop),
            fsl_foundation::diagnostic::StageFailure::Cancelled(cause) => {
                Some(filament_exact::Stop::Cancelled { cause })
            }
            _ => None,
        },
        _ => None,
    }
}

/// Compare the producer's finite task identity without using checker decisions.
#[implements("FSpec-FR-418-AC-13", "FR-120-AC-40")]
fn same_task_template_identity(
    left: &fsl_replay::TaskTransitionTemplate,
    right: &fsl_replay::TaskTransitionTemplate,
) -> bool {
    let left_fields = (
        left.action,
        &left.task_set,
        &left.task,
        left.job_rank,
        left.slot,
        left.priority,
    );
    let right_fields = (
        right.action,
        &right.task_set,
        &right.task,
        right.job_rank,
        right.slot,
        right.priority,
    );
    if left_fields != right_fields || !same_task_source_identity(&left.release, &right.release) {
        return false;
    }
    match (&left.source_transition, &right.source_transition) {
        (Some(left), Some(right)) => same_task_source_identity(left, right),
        (None, None) => true,
        (Some(_), None) | (None, Some(_)) => false,
    }
}

/// FR-120's package-free transition spellings identify the same operation.
#[implements("FR-120-AC-40")]
fn same_task_source_identity(left: &ModelTransition, right: &ModelTransition) -> bool {
    left == right
        || matches!(
            (
                fsl_replay::task_source_transition_wire(left),
                fsl_replay::task_source_transition_wire(right),
            ),
            (Ok(left), Ok(right)) if left == right
        )
}

#[cfg(test)]
mod producer_identity_tests {
    use super::{same_task_source_identity, same_task_template_identity};
    use filament_semantic_value::model_transition::ModelTransition;
    use fsl_foundation::task_transition::TaskTransitionAction;
    use fsl_replay::TaskTransitionTemplate;
    use ix_trace_rs::trace;

    fn transition(operation: &str, arguments: Vec<String>) -> ModelTransition {
        ModelTransition::new(
            operation.to_owned(),
            None,
            arguments,
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("canonical transition")
    }

    fn template(release: ModelTransition) -> TaskTransitionTemplate {
        TaskTransitionTemplate {
            action: TaskTransitionAction::Release,
            task_set: "tasks".to_owned(),
            task: "worker".to_owned(),
            job_rank: 0,
            slot: 0,
            release,
            source_transition: None,
            priority: Some(1),
        }
    }

    #[trace("FR-120-AC-40")]
    #[test]
    fn producer_identity_accepts_distinct_native_equal_wire_spellings() {
        let declared = transition(r#"{"node":"ix://p/release","package":"p"}"#, vec![]);
        let read = transition(r#""ix://p/release""#, vec![]);
        assert_ne!(declared, read);
        assert_eq!(
            fsl_replay::task_source_transition_wire(&declared).expect("declared wire"),
            fsl_replay::task_source_transition_wire(&read).expect("read wire"),
        );
        let mut left = template(declared.clone());
        let mut right = template(read.clone());
        assert!(same_task_template_identity(&left, &right));
        assert!(same_task_template_identity(&right, &left));
        left.source_transition = Some(declared);
        right.source_transition = Some(read);
        assert!(same_task_template_identity(&left, &right));
        assert!(same_task_template_identity(&right, &left));
    }

    #[trace("FSpec-FR-418-AC-13")]
    #[test]
    fn producer_identity_distinguishes_every_finite_template_field() {
        let base = template(transition(r#""release""#, vec![]));
        let changes = [
            TaskTransitionTemplate {
                action: TaskTransitionAction::Complete,
                ..base.clone()
            },
            TaskTransitionTemplate {
                task_set: "other".to_owned(),
                ..base.clone()
            },
            TaskTransitionTemplate {
                task: "other".to_owned(),
                ..base.clone()
            },
            TaskTransitionTemplate {
                job_rank: 1,
                ..base.clone()
            },
            TaskTransitionTemplate {
                slot: 1,
                ..base.clone()
            },
            TaskTransitionTemplate {
                priority: Some(2),
                ..base.clone()
            },
            TaskTransitionTemplate {
                priority: None,
                ..base.clone()
            },
        ];
        assert!(same_task_template_identity(&base, &base));
        for changed in changes {
            assert!(!same_task_template_identity(&base, &changed));
            assert!(!same_task_template_identity(&changed, &base));
        }
    }

    #[trace("FR-120-AC-40", "FSpec-FR-418-AC-13")]
    #[test]
    fn producer_identity_keeps_operations_and_optional_source_presence() {
        let first = transition(r#""release""#, vec![]);
        let second = transition(r#""other""#, vec![]);
        let absent = template(first.clone());
        let different_release = template(second.clone());
        assert!(!same_task_template_identity(&absent, &different_release));
        let mut present = absent.clone();
        present.source_transition = Some(first);
        assert!(!same_task_template_identity(&absent, &present));
        assert!(!same_task_template_identity(&present, &absent));
        let mut other_source = present.clone();
        other_source.source_transition = Some(second);
        assert!(!same_task_template_identity(&present, &other_source));
        assert!(!same_task_template_identity(&other_source, &present));
    }

    #[trace("FR-120-AC-40")]
    #[test]
    fn producer_identity_never_equates_failed_distinct_spellings() {
        let deep = format!("{}0{}", "[".repeat(160), "]".repeat(160));
        let deeper = format!("[{deep}]");
        let failed = transition(r#""release""#, vec![deep]);
        let other_failed = transition(r#""release""#, vec![deeper]);
        let valid = transition(r#""release""#, vec![]);
        assert!(fsl_replay::task_source_transition_wire(&failed).is_err());
        assert!(fsl_replay::task_source_transition_wire(&other_failed).is_err());
        assert_ne!(failed, other_failed);
        assert!(!same_task_source_identity(&failed, &other_failed));
        assert!(!same_task_source_identity(&other_failed, &failed));
        assert!(!same_task_source_identity(&failed, &valid));
        assert!(!same_task_source_identity(&valid, &failed));
        assert!(same_task_source_identity(&failed, &failed));
        let mut left = template(valid.clone());
        let mut right = template(valid);
        left.source_transition = Some(failed.clone());
        right.source_transition = Some(other_failed.clone());
        assert!(!same_task_template_identity(&left, &right));
        left.release = failed;
        right.release = other_failed;
        left.source_transition = None;
        right.source_transition = None;
        assert!(!same_task_template_identity(&left, &right));
    }
}
