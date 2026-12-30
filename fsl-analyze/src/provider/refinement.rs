// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked refinement queries in the existing provider batch.

use super::temporal::{checked_projection, encoding_refusal, unsupported, TemporalProviderItem};
use super::{
    account_engine_report, account_report, admitted_smt_result, apply_cross_check,
    scalar_smt_inconclusive_record, solver_unavailable_record, AnalyzeItem, BackendId, Capability,
    CheckedPackage, Engine, EngineReport, EvalContext, InternalFault, ProviderAnswer,
    ProviderReport, ProviderRequest, ProviderSelection, ProviderTarget, ProviderVerdict, Refusal,
    RequestIndex, ScalarQueryInconclusiveCause, Shared, SubjectBinding, TerminalRecord,
    ToolFailure,
};
use crate::analyze::{AnalyzeLimits, AnalyzeRefusal, ClaimItem, Engines, ItemForm, TemporalItem};
use fsl_engine_kernel::model_check::refinement_kernel::subject::abstract_universes;
use fsl_replay::settle::model_check::step_records::{
    settle_linked_refinement_proof, RefinementSolverTrust,
};
use fsl_replay::{
    encode_refinement_query, CertificateCheckLimits, CrossCheckRun, InconclusiveCause,
    RefinementHandoffRefusal, RefinementQueryKind, RefinementQueryRequest, RefinementQuerySubject,
    RefinementSmtCertificate, RefinementUniverse, SmtEncodingRefusal, SolverStatus,
    StepCertificationError,
};
use fsl_route::request::ItemKind;
use fsl_semantics::check::AbstractSide;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;
use std::collections::BTreeSet;
use std::num::NonZeroU64;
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

    /// Encode an exact role of the selected refinement with the caller's owner.
    #[implements("FR-950-AC-6")]
    pub fn encode_query(
        &self,
        kind: RefinementQueryKind,
        exec: &mut EvalContext<'_>,
    ) -> Result<RefinementSmtQuery, SmtEncodingRefusal> {
        let bytes = encode_refinement_query(&self.request, kind, exec)?;
        Ok(RefinementSmtQuery {
            binding: Arc::clone(&self.projection.binding),
            kind,
            bytes,
        })
    }

    /// The caller's existing FR-314 checker and certificate assembly limits.
    pub fn certificate_limits(&self) -> &CertificateCheckLimits {
        &self.certificate_limits
    }

    pub(super) fn projection(&self) -> &TemporalProviderItem<'_> {
        &self.projection
    }
}

/// Canonical FR-315 query bytes bound to one checked item and one role.
pub struct RefinementSmtQuery {
    binding: Arc<()>,
    kind: RefinementQueryKind,
    bytes: Vec<u8>,
}

impl RefinementSmtQuery {
    /// The role of the canonical query.
    pub fn kind(&self) -> RefinementQueryKind {
        self.kind
    }

    /// The original bytes sent to the linked solver.
    pub fn query_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// The bounded process evidence for one selected refinement query.
pub trait RefinementSmtInvocationEvidence {
    /// The query encoded by the checked item's owner.
    fn query(&self) -> &RefinementSmtQuery;
    /// The opaque attempt identity from the shared process runner.
    fn attempt(&self) -> NonZeroU64;
    /// The bytes retained by that process attempt.
    fn query_bytes(&self) -> &[u8];
    /// The typed status of the attempt.
    fn status(&self) -> SolverStatus;
    /// Standard output retained after normal successful completion.
    fn stdout(&self) -> Option<&[u8]>;
    /// The proof bytes captured by that attempt, when supplied.
    fn proof(&self) -> Option<&[u8]>;
}

/// An original FSL refusal while preparing a refinement solver result.
#[derive(Debug)]
pub enum RefinementSmtFailure {
    /// The native encoder could not print one of the selected queries.
    Encoding(SmtEncodingRefusal),
    /// The existing certificate assembly owner refused its handoff.
    Certificate(RefinementHandoffRefusal),
    /// A stopped group with no complete process evidence.
    Solver {
        /// The stopped query, when a launch had selected it.
        role: Option<RefinementQueryKind>,
        /// Its typed nonconclusive process or caller status.
        status: SolverStatus,
        /// The existing independent comparison result.
        cross_check: CrossCheckRun,
    },
}

#[derive(Debug)]
pub(super) enum ResultGroup {
    Unsat {
        certificate: Option<RefinementSmtCertificate>,
        cross_check: CrossCheckRun,
    },
    NonProof {
        role: Option<RefinementQueryKind>,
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
        runs: &[&dyn RefinementSmtInvocationEvidence],
        certificate: Option<RefinementSmtCertificate>,
        cross_check: CrossCheckRun,
    ) -> Result<ProviderAnswer, super::TemporalSmtAnswerRefusal> {
        let Some(ProviderTarget::Refinement(selected)) = self.targets().get(index.get()) else {
            return Err(super::TemporalSmtAnswerRefusal::Association);
        };
        let step_count = selected
            .request
            .step_count()
            .map_err(|_| super::TemporalSmtAnswerRefusal::Association)?;
        let non_proof = authenticate_group(selected, step_count, runs, certificate.as_ref())?;
        let group = match non_proof {
            None => ResultGroup::Unsat {
                certificate,
                cross_check,
            },
            Some((role, status)) => ResultGroup::NonProof {
                role: Some(role),
                status,
                cross_check,
            },
        };
        self.refinement_result(index, group)
    }

    /// Keep the original encoder or certificate-assembly refusal for the selected item.
    pub fn refinement_smt_failure(
        &self,
        index: RequestIndex,
        failure: RefinementSmtFailure,
    ) -> Result<ProviderAnswer, super::TemporalSmtAnswerRefusal> {
        let group = match failure {
            RefinementSmtFailure::Solver {
                role,
                status,
                cross_check,
            } => {
                if matches!(status, SolverStatus::Sat | SolverStatus::Unsat) {
                    return Err(super::TemporalSmtAnswerRefusal::Association);
                }
                ResultGroup::NonProof {
                    role,
                    status,
                    cross_check,
                }
            }
            failure => ResultGroup::Failure(failure),
        };
        self.refinement_result(index, group)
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
            role: Some(RefinementQueryKind::Step { row }),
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

fn authenticate_group(
    selected: &RefinementSmtSelection<'_>,
    step_count: usize,
    runs: &[&dyn RefinementSmtInvocationEvidence],
    certificate: Option<&RefinementSmtCertificate>,
) -> Result<Option<(RefinementQueryKind, SolverStatus)>, super::TemporalSmtAnswerRefusal> {
    let refusal = super::TemporalSmtAnswerRefusal::Association;
    if step_count.checked_add(1) != Some(runs.len())
        || certificate.is_some_and(|certificate| certificate.steps.len() != step_count)
    {
        return Err(refusal);
    }
    let mut attempts = BTreeSet::new();
    let mut non_proof = None;
    for (position, run) in runs.iter().enumerate() {
        let kind = match position.checked_sub(1) {
            None => RefinementQueryKind::Initial,
            Some(row) => RefinementQueryKind::Step {
                row: u64::try_from(row)
                    .map_err(|_| super::TemporalSmtAnswerRefusal::Association)?,
            },
        };
        let query = run.query();
        let bytes = query.query_bytes();
        let status = run.status();
        if query.kind() != kind
            || !Arc::ptr_eq(&query.binding, &selected.projection.binding)
            || !attempts.insert(run.attempt())
            || run.query_bytes() != bytes
        {
            return Err(refusal);
        }
        if !super::completed_smt_response(status, run.stdout()) {
            return Err(refusal);
        }
        if status != SolverStatus::Unsat && non_proof.is_none() {
            non_proof = Some((kind, status));
        }
        if let Some(certificate) = certificate {
            let part = match position.checked_sub(1) {
                None => &certificate.base,
                Some(row) => &certificate.steps[row],
            };
            if status != SolverStatus::Unsat
                || part.query != bytes
                || run.proof() != Some(part.proof.as_slice())
            {
                return Err(refusal);
            }
        }
    }
    Ok(non_proof)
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
    let (refinement, facts) = package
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
    let concrete_universes = binding
        .universes
        .iter()
        .filter(|universe| universe.population.package == facts.concrete_model_selection().identity)
        .map(|universe| RefinementUniverse::new(universe.population.clone(), universe.keys.clone()))
        .collect();
    let refinement = fsl_replay::SourceRefinement::new(refinement, facts);
    let mapped_universes = abstract_universes(&refinement, &binding.universes)
        .ok()?
        .into_iter()
        .map(|universe| RefinementUniverse::new(universe.population, universe.keys))
        .collect();
    let concrete = subject(
        binding,
        binding.initial.clone(),
        concrete_universes,
        form,
        limits,
    );
    let abstract_ = subject(
        binding,
        form.abstract_initial.clone()?,
        mapped_universes,
        form,
        limits,
    );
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
    universes: Vec<RefinementUniverse>,
    form: &TemporalItem,
    limits: &AnalyzeLimits,
) -> RefinementQuerySubject<'a> {
    let mut subject = RefinementQuerySubject::new(
        binding.packages,
        binding.snapshots,
        initial,
        universes,
        form.max_candidates,
        limits.subject.emit,
    );
    subject.normalization = limits.subject.normalization;
    subject.observation = limits.subject.observation;
    subject
}

#[implements("FR-950-AC-6")]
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
    let (record, checker, cross_check) = match contribution.group {
        ResultGroup::Unsat {
            certificate,
            cross_check,
        } => {
            let mut checker =
                EvalContext::route_root_with_owner(exec.bounds(), exec.builder().clone());
            let trust = if engine.has_trusted_linked_smt_grant() {
                RefinementSolverTrust::HostTrusted
            } else {
                RefinementSolverTrust::RequiresCheckedProof
            };
            let record = settle_linked_refinement_proof(
                &selected.request.smt_request(),
                certificate.as_ref(),
                &selected.certificate_limits,
                (index, backend),
                trust,
                &mut checker,
            );
            match record {
                Ok((record, checker)) => (record, checker, cross_check),
                Err(refusal) => {
                    return Ok(account_engine_report(
                        EngineReport::Refused(settlement_refusal(refusal)?),
                        answer.accounting,
                    ));
                }
            }
        }
        ResultGroup::NonProof {
            role,
            status,
            cross_check,
        } => {
            let record = match (role, status) {
                (Some(RefinementQueryKind::Step { .. }), SolverStatus::Sat) => {
                    TerminalRecord::inconclusive(
                        index,
                        backend,
                        InconclusiveCause::InductionNotClosed { depth: 1 },
                    )
                }
                (_, SolverStatus::Sat) => TerminalRecord::inconclusive(
                    index,
                    backend,
                    InconclusiveCause::SolverInconclusive {
                        trace: None,
                        replay: None,
                    },
                ),
                (_, SolverStatus::MissingTool) => {
                    solver_unavailable_record(index, backend, "solver-unavailable")
                }
                (_, status) => scalar_smt_inconclusive_record(
                    index,
                    backend,
                    ScalarQueryInconclusiveCause::Solver(status),
                ),
            };
            (record, None, cross_check)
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
                RefinementSmtFailure::Solver { .. } => {
                    unreachable!("solver stops settle as non-proofs")
                }
            };
            return Ok(account_engine_report(
                EngineReport::Refused(refusal),
                answer.accounting,
            ));
        }
    };
    let record = apply_cross_check(record, cross_check);
    Ok(account_report(
        admitted_smt_result(record, checker),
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
