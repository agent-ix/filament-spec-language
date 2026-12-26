// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked refinement queries in the existing provider batch.

use super::temporal::{checked_projection, encoding_refusal, unsupported, TemporalProviderItem};
use super::{
    account_engine_report, account_report, admitted_owner_result, apply_cross_check,
    replay_parity_record, scalar_smt_inconclusive_record, solver_unavailable_record, AnalyzeItem,
    BackendId, Capability, CheckedPackage, Engine, EngineReport, EvalContext, InternalFault,
    ProviderAnswer, ProviderReport, ProviderRequest, ProviderSelection, ProviderTarget,
    ProviderVerdict, Refusal, RequestIndex, ScalarQueryInconclusiveCause, Shared, SubjectBinding,
    TerminalRecord, ToolFailure,
};
use crate::analyze::{AnalyzeLimits, AnalyzeRefusal, ClaimItem, Engines, ItemForm, TemporalItem};
use fsl_replay::settle::model_check::step_records::settle_linked_refinement_proof;
use fsl_replay::{
    CertificateCheckLimits, CrossCheckRun, InconclusiveCause, RefinementHandoffRefusal,
    RefinementQueryKind, RefinementQueryRequest, RefinementQuerySubject, RefinementSmtCertificate,
    RefinementUniverse, SmtEncodingRefusal, SolverStatus, StepCertificationError,
};
use fsl_route::request::ItemKind;
use fsl_semantics::check::AbstractSide;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;
use std::sync::Arc;

/// The checked FR-315 refinement request, with the original analyze item.
pub struct RefinementSmtSelection<'a> {
    projection: TemporalProviderItem<'a>,
    request: RefinementQueryRequest<'a>,
    certificate_limits: CertificateCheckLimits,
}

impl RefinementSmtSelection<'_> {
    /// The original checked subjects and refinement for Initial and Step encoding.
    pub fn query_request(&self) -> &RefinementQueryRequest<'_> {
        &self.request
    }

    /// The caller's existing FR-314 checker and certificate assembly limits.
    pub fn certificate_limits(&self) -> &CertificateCheckLimits {
        &self.certificate_limits
    }

    pub(super) fn projection(&self) -> &TemporalProviderItem<'_> {
        &self.projection
    }
}

/// An original FSL refusal while preparing a refinement solver result.
#[derive(Debug)]
pub enum RefinementSmtFailure {
    /// The native encoder could not print one of the selected queries.
    Encoding(SmtEncodingRefusal),
    /// The existing certificate assembly owner refused its handoff.
    Certificate(RefinementHandoffRefusal),
}

#[derive(Debug)]
pub(super) enum ResultGroup {
    Unsat {
        certificate: Option<RefinementSmtCertificate>,
        cross_check: CrossCheckRun,
    },
    NonProof {
        role: RefinementQueryKind,
        status: SolverStatus,
        cross_check: CrossCheckRun,
    },
    Failure(RefinementSmtFailure),
}

#[derive(Debug)]
pub(super) struct Contribution {
    binding: Arc<()>,
    group: ResultGroup,
}

impl ProviderRequest<'_> {
    /// Attach the results of the selected Initial and every Step query.
    #[implements("FR-950-AC-6")]
    pub fn refinement_smt_answer(
        &self,
        index: RequestIndex,
        non_proof: Option<(RefinementQueryKind, SolverStatus)>,
        certificate: Option<RefinementSmtCertificate>,
        cross_check: CrossCheckRun,
    ) -> Result<ProviderAnswer, super::TemporalSmtAnswerRefusal> {
        let group = match non_proof {
            None => ResultGroup::Unsat {
                certificate,
                cross_check,
            },
            Some((role, status)) if certificate.is_none() && status != SolverStatus::Unsat => {
                ResultGroup::NonProof {
                    role,
                    status,
                    cross_check,
                }
            }
            _ => return Err(super::TemporalSmtAnswerRefusal::Association),
        };
        self.refinement_result(index, group)
    }

    /// Keep the original encoder or certificate-assembly refusal for the selected item.
    pub fn refinement_smt_failure(
        &self,
        index: RequestIndex,
        failure: RefinementSmtFailure,
    ) -> Result<ProviderAnswer, super::TemporalSmtAnswerRefusal> {
        self.refinement_result(index, ResultGroup::Failure(failure))
    }

    fn refinement_result(
        &self,
        index: RequestIndex,
        group: ResultGroup,
    ) -> Result<ProviderAnswer, super::TemporalSmtAnswerRefusal> {
        let Some(ProviderTarget::Refinement(selected)) = self.targets().get(index.get()) else {
            return Err(super::TemporalSmtAnswerRefusal::Association);
        };
        if let ResultGroup::NonProof {
            role: RefinementQueryKind::Step { row },
            ..
        } = &group
        {
            if !selected
                .request
                .step_count()
                .is_ok_and(|count| usize::try_from(*row).is_ok_and(|row| row < count))
            {
                return Err(super::TemporalSmtAnswerRefusal::Association);
            }
        }
        let mut answer = ProviderAnswer::new(
            index,
            Capability::TemporalSatisfaction,
            ProviderVerdict::Unknown,
        )?;
        answer.refinement_smt = Some(Box::new(Contribution {
            binding: Arc::clone(&selected.projection.binding),
            group,
        }));
        Ok(answer)
    }

    pub(super) fn accepts_refinement_smt(
        &self,
        index: RequestIndex,
        answer: &ProviderAnswer,
    ) -> bool {
        match (
            self.targets().get(index.get()),
            answer.refinement_smt.as_deref(),
        ) {
            (Some(ProviderTarget::Refinement(selected)), Some(answer)) => {
                Arc::ptr_eq(&selected.projection.binding, &answer.binding)
            }
            (Some(ProviderTarget::Refinement(_)), None) | (_, Some(_)) => false,
            (_, None) => true,
        }
    }
}

#[implements("FR-950-AC-6")]
pub(crate) fn item<'a>(
    (package, item, backend): (&'a CheckedPackage, &'a ClaimItem, &BackendId),
    binding: &SubjectBinding<'a>,
    engines: &Engines,
    (limits, shared): (&AnalyzeLimits, Option<Shared<'a>>),
) -> Option<AnalyzeItem<'a>> {
    let Some(ItemForm::Temporal(form)) = &item.form else {
        return None;
    };
    let (_, facts) = package
        .checker_record()
        .refinement_emitting(item.claim.node())?;
    let initial = facts.step_simulations().first()?;
    if facts.requirement_occurrence() != Some(&item.claim)
        || form.item_kind != ItemKind::Refinement
        || !matches!(facts.abstract_side(), AbstractSide::Model)
        || !facts.abstract_fairness().is_empty()
        || !initial.record().hypotheses.is_empty()
        || form.protocol.is_some()
        || form.stutter_closure.is_some()
        || !form.proof_bounds.is_empty()
        || !form.fairness.is_empty()
        || !form.reductions.is_empty()
        || form.smt_encoding.is_some()
    {
        return None;
    }
    let concrete = subject(binding, binding.initial.clone(), form, limits);
    let abstract_ = subject(binding, form.abstract_initial.clone()?, form, limits);
    let projection = checked_projection(item, backend, binding, limits);
    let smt_run = projection.smt_run;
    let selection = RefinementSmtSelection {
        projection,
        request: RefinementQueryRequest::for_checked_package(
            package,
            item.claim.node().clone(),
            concrete,
            abstract_,
        ),
        certificate_limits: super::induction_check_limits(&limits.engines),
    };
    super::temporal::work(
        (package, item, backend),
        binding,
        engines,
        (limits, shared),
        smt_run,
        ProviderSelection::Refinement(Box::new(selection)),
    )
}

fn subject<'a>(
    binding: &SubjectBinding<'a>,
    initial: Vec<DocumentRef>,
    form: &TemporalItem,
    limits: &AnalyzeLimits,
) -> RefinementQuerySubject<'a> {
    let mut subject = RefinementQuerySubject::new(
        binding.packages,
        binding.snapshots,
        initial,
        binding
            .universes
            .iter()
            .map(|universe| {
                RefinementUniverse::new(universe.population.clone(), universe.keys.clone())
            })
            .collect(),
        form.max_candidates,
        limits.subject.emit,
    );
    subject.normalization = limits.subject.normalization;
    subject.observation = limits.subject.observation;
    subject
}

pub(super) fn finish(
    selected: &RefinementSmtSelection<'_>,
    answer: Option<Result<ProviderAnswer, Refusal>>,
    engine: &Engine,
    exec: &EvalContext<'_>,
) -> Result<EngineReport, AnalyzeRefusal> {
    let mut answer = match answer {
        Some(Ok(answer)) => answer,
        Some(Err(refusal)) => return Ok(EngineReport::Refused(refusal)),
        None => return Ok(EngineReport::Refused(fault())),
    };
    let Some(contribution) = answer.refinement_smt.take() else {
        let failure = match answer.verdict {
            ProviderVerdict::ToolFailed { cause } => cause,
            _ => ToolFailure::UnroutedItem,
        };
        return Ok(account_report(
            ProviderReport::Failed(failure),
            answer.accounting,
        ));
    };
    let index = selected.projection.item.request_index;
    let backend = engine.id().clone();
    let (record, cross_check) = match contribution.group {
        ResultGroup::Unsat {
            certificate,
            cross_check,
        } => {
            let mut checker =
                EvalContext::route_root_with_owner(exec.bounds(), exec.builder().clone());
            let record = settle_linked_refinement_proof(
                &selected.request.smt_request(),
                certificate.as_ref(),
                &selected.certificate_limits,
                (index, backend),
                &mut checker,
            );
            match record {
                Ok(record) => (record, cross_check),
                Err(refusal) => return settlement_refusal(refusal).map(EngineReport::Refused),
            }
        }
        ResultGroup::NonProof {
            role,
            status,
            cross_check,
        } => {
            let record = match (role, status) {
                (RefinementQueryKind::Step { .. }, SolverStatus::Sat) => {
                    TerminalRecord::inconclusive(
                        index,
                        backend,
                        InconclusiveCause::InductionNotClosed { depth: 1 },
                    )
                }
                (_, SolverStatus::Sat) => replay_parity_record(index, backend),
                (_, SolverStatus::MissingTool) => {
                    solver_unavailable_record(index, backend, "solver-unavailable")
                }
                (_, status) => scalar_smt_inconclusive_record(
                    index,
                    backend,
                    ScalarQueryInconclusiveCause::Solver(status),
                ),
            };
            (record, cross_check)
        }
        ResultGroup::Failure(failure) => {
            let refusal = match failure {
                RefinementSmtFailure::Encoding(refusal) => encoding_refusal(refusal),
                RefinementSmtFailure::Certificate(RefinementHandoffRefusal::Stopped(stop)) => {
                    crate::analyze::items::kernel_stop_refusal(stop)
                }
                RefinementSmtFailure::Certificate(RefinementHandoffRefusal::Incomplete(cause)) => {
                    Refusal::Incomplete(cause)
                }
                RefinementSmtFailure::Certificate(_) => fault(),
            };
            return Ok(account_engine_report(
                EngineReport::Refused(refusal),
                answer.accounting,
            ));
        }
    };
    let record = apply_cross_check(record, cross_check);
    Ok(account_report(
        admitted_owner_result(record, None),
        answer.accounting,
    ))
}

fn fault() -> Refusal {
    Refusal::Failed(
        InternalFault::new("external-provider", "refinement-smt-evidence").catalog_code(),
    )
}

fn settlement_refusal(error: StepCertificationError) -> Result<Refusal, AnalyzeRefusal> {
    match error {
        StepCertificationError::NativeConstruction(stop) => {
            Ok(crate::analyze::items::native_construction(stop))
        }
        StepCertificationError::StoppedCauseRetention { stop, .. } => {
            Ok(crate::analyze::items::kernel_stop_refusal(stop))
        }
        StepCertificationError::RejectedLocusAdmission {
            rejection, failure, ..
        } => Err(AnalyzeRefusal::CertificateRetention { rejection, failure }),
        StepCertificationError::Selection => Ok(unsupported("refinement-step-simulation")),
    }
}
