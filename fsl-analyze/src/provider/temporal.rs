// SPDX-License-Identifier: AGPL-3.0-or-later
//! A temporal formula on the existing checked FR-331 provider batch.

use super::{
    account_engine_report, account_report, admitted_owner_result, apply_cross_check,
    proof_bound_wire, replay_parity_record, scalar_smt_inconclusive_record,
    solver_unavailable_record, AnalyzeItem, BackendId, CandidateOutcome, Capability,
    CheckedPackage, Engine, EngineReport, EvalContext, ProviderAnswer, ProviderRequest,
    ProviderSelection, ProviderTarget, ProviderVerdict, ProviderWireError, ProviderWork, Refusal,
    Registry, RequestIndex, ScalarQueryInconclusiveCause, Shared, SubjectBinding, TerminalRecord,
    WorkPackage,
};
use crate::analyze::document::{DocumentSelection, SubjectSelection};
use crate::analyze::{AnalyzeLimits, AnalyzeRefusal, ClaimItem, ClauseSubject, Engines, ItemForm};
use crate::model_check::smt::{
    BoundSmtProofRequest, TemporalSmtEvidenceError, TemporalSmtOutcomeEvidence,
};
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Bounds, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::automaton::PolicyStateError;
use fsl_foundation::identity_text::WireLimits;
use fsl_package_base::wire_id::WireGraph;
use fsl_replay::outcome::accounting::AccountingError;
use fsl_replay::settle::TerminalRecordCrossCheck;
use fsl_replay::{
    CertificateRequest, CheckItem, CrossCheckRun, SmtEncodingRefusal, SmtProofBasis, SmtRunLimits,
    SolverStatus,
};
use fsl_route::request::ItemKind;
use ix_trace_rs::implements;
use serde_json::{json, Value};
use std::sync::Arc;

/// The existing temporal clause subject paired with its checked analyze item.
pub struct TemporalSmtSelection<'a> {
    selected: TemporalProviderItem<'a>,
    subject: ClauseSubject<'a>,
    basis: SmtProofBasis,
}

/// The native envelope projection shared by linked temporal-family targets.
pub(super) struct TemporalProviderItem<'a> {
    pub item: &'a ClaimItem,
    pub backend: BackendId,
    pub source: SubjectSelection,
    pub smt_run: SmtRunLimits,
    pub binding: Arc<()>,
}

impl TemporalSmtSelection<'_> {
    /// The occurrence selected by this provider request.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.selected.item.claim
    }

    /// The proof basis of the admitted formula and caller horizon.
    pub fn proof_basis(&self) -> SmtProofBasis {
        self.basis
    }

    /// Bind the established FR-314 request to this checked selection.
    /// A stopped or unavailable subject does not give a solver request.
    #[implements("FR-950-AC-6")]
    pub fn bind(
        &self,
        exec: &EvalContext<'_>,
    ) -> Result<Option<BoundSmtProofRequest<'_>>, PolicyStateError> {
        let model = self.subject.model_subject(exec)?;
        let Some(mut subject) = crate::analyze::checked_model_subject(&model, exec)? else {
            return Ok(None);
        };
        subject.binding.universe_selectors = self
            .selected
            .source
            .universes
            .iter()
            .map(DocumentSelection::reference)
            .collect();
        let Some(ItemForm::Temporal(temporal)) = &self.selected.item.form else {
            return Ok(None);
        };
        let request = CertificateRequest {
            subject,
            package_provision: Ok(None),
            temporal_clock_selections: self.subject.temporal_clock_selections(),
            item: CheckItem::Clause {
                claim: self.claim(),
            },
            smt_encoding: temporal.smt_encoding.unwrap_or_default(),
        };
        BoundSmtProofRequest::for_item(
            self.selected.item,
            self.selected.backend.clone(),
            request,
            Some((Arc::clone(&self.selected.binding), self.basis)),
            exec,
        )
    }

    pub(super) fn projection(&self) -> &TemporalProviderItem<'_> {
        &self.selected
    }

    fn accepts(&self, evidence: &TemporalSmtOutcomeEvidence) -> bool {
        evidence.belongs_to_provider_selection(&self.selected.binding)
            && evidence.request_index() == self.selected.item.request_index
            && evidence.claim() == self.claim()
            && evidence.backend() == &self.selected.backend
            && evidence.cross_check_runs().len() <= 1
    }
}

impl TemporalProviderItem<'_> {
    pub(super) fn wire(
        &self,
        graph: &WireGraph,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Value, ProviderWireError> {
        let Some(ItemForm::Temporal(temporal)) = &self.item.form else {
            return Err(ProviderWireError::Wire);
        };
        let text = WireLimits::new(bounds, storage);
        let proof_bounds = temporal
            .proof_bounds
            .iter()
            .map(|bound| proof_bound_wire(graph, bound, text))
            .collect::<Result<Vec<_>, _>>()?;
        let mut projection = self
            .item
            .request_item_wire(&self.source, bounds, storage)
            .map_err(|_| ProviderWireError::Wire)?;
        let mut member = projection
            .as_object_mut()
            .and_then(|item| item.remove("temporal"))
            .ok_or(ProviderWireError::Wire)?;
        member["subject"]["proof_bounds"] = Value::Array(proof_bounds);
        member["limits"]["max_solver_steps"] = self.smt_run.max_solver_steps.into();
        member["limits"]["max_solver_time"] = self.smt_run.max_solver_time.into();
        if let Some(encoding) = temporal.smt_encoding {
            member["smt_encoding"] = json!({
                "max_constants": encoding.max_constants,
                "max_applications": encoding.max_applications,
                "max_monitor_atoms": encoding.max_monitor_atoms,
                "max_monitor_states": encoding.max_monitor_states,
                "max_candidates": encoding.max_candidates,
                "max_script_bytes": encoding.max_script_bytes,
            });
        }
        Ok(member)
    }

    pub(super) fn projected_rows(&self) -> usize {
        match &self.item.form {
            Some(ItemForm::Temporal(temporal)) => temporal.proof_bounds.len() + 1,
            _ => 0,
        }
    }
}

/// An SMT result could not be joined to its original native provider target.
#[derive(Debug, thiserror::Error)]
pub enum TemporalSmtAnswerRefusal {
    /// The outcome came from a different item or selection.
    #[error("temporal solver outcome does not belong to this provider item")]
    Association,
    /// The provider-local result identity could not be represented.
    #[error(transparent)]
    Accounting(#[from] AccountingError),
}

/// An existing native refusal while binding or settling a temporal SMT query.
#[derive(Debug)]
pub enum TemporalSmtFailure {
    /// The owner could not bind an evaluable model subject.
    NoSubject,
    /// Native subject or identity preparation stopped or refused.
    Subject(PolicyStateError),
    /// FR-315 refused or stopped before printing a solver query.
    Encoding(SmtEncodingRefusal),
    /// FR-314 settlement stopped before admitting a result.
    Evidence(TemporalSmtEvidenceError),
}

#[derive(Debug)]
pub(super) enum Contribution {
    Outcome(TemporalSmtOutcomeEvidence),
    Failure {
        binding: Arc<()>,
        cause: TemporalSmtFailure,
    },
}

impl ProviderRequest<'_> {
    /// Join the existing FSL-checked SMT outcome to its provider-local item.
    #[implements("FR-950-AC-6")]
    pub fn temporal_smt_answer(
        &self,
        index: RequestIndex,
        evidence: TemporalSmtOutcomeEvidence,
    ) -> Result<ProviderAnswer, TemporalSmtAnswerRefusal> {
        if !matches!(self.targets().get(index.get()), Some(ProviderTarget::Temporal(selected)) if selected.accepts(&evidence))
        {
            return Err(TemporalSmtAnswerRefusal::Association);
        }
        let mut answer = ProviderAnswer::new(
            index,
            Capability::TemporalSatisfaction,
            ProviderVerdict::Unknown,
        )?;
        answer.temporal_smt = Some(Box::new(Contribution::Outcome(evidence)));
        Ok(answer)
    }

    /// Keep the native cause when an admitted item's subject or evidence
    /// cannot be materialized before its provider result.
    pub fn temporal_smt_failure(
        &self,
        index: RequestIndex,
        cause: TemporalSmtFailure,
    ) -> Result<ProviderAnswer, TemporalSmtAnswerRefusal> {
        let Some(ProviderTarget::Temporal(selected)) = self.targets().get(index.get()) else {
            return Err(TemporalSmtAnswerRefusal::Association);
        };
        let mut answer = ProviderAnswer::new(
            index,
            Capability::TemporalSatisfaction,
            ProviderVerdict::Unknown,
        )?;
        answer.temporal_smt = Some(Box::new(Contribution::Failure {
            binding: Arc::clone(&selected.selected.binding),
            cause,
        }));
        Ok(answer)
    }

    pub(super) fn accepts_temporal_smt(
        &self,
        index: RequestIndex,
        answer: &ProviderAnswer,
    ) -> bool {
        match (
            self.targets().get(index.get()),
            answer.temporal_smt.as_deref(),
        ) {
            (Some(ProviderTarget::Temporal(selected)), Some(Contribution::Outcome(evidence))) => {
                selected.accepts(evidence)
            }
            (
                Some(ProviderTarget::Temporal(selected)),
                Some(Contribution::Failure { binding, .. }),
            ) => Arc::ptr_eq(&selected.selected.binding, binding),
            (Some(ProviderTarget::Temporal(_)), None) | (_, Some(_)) => false,
            (_, None) => true,
        }
    }
}

pub(crate) fn item<'a>(
    package: &'a CheckedPackage,
    item: &'a ClaimItem,
    subject: ClauseSubject<'a>,
    backend: &BackendId,
    binding: &SubjectBinding<'a>,
    engines: &Engines,
    (limits, shared): (&AnalyzeLimits, Option<Shared<'a>>),
) -> Option<AnalyzeItem<'a>> {
    let Some(ItemForm::Temporal(form)) = &item.form else {
        return None;
    };
    if form.item_kind != ItemKind::Formula
        || form.abstract_subject.is_some()
        || form.protocol.is_some()
        || form.stutter_closure.is_some()
        || !form.fairness.is_empty()
        || !form.reductions.is_empty()
    {
        return None;
    }
    let clause = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| fsl_replay::node_occurrence(node) == item.claim)?
        .clause();
    let depth = form.max_depth.and_then(|depth| u64::try_from(depth).ok());
    let basis = match clause.profile() {
        TemporalProfile::EventPositionFalseExtension => {
            SmtProofBasis::BoundedComplete { depth: depth? }
        }
        TemporalProfile::InfiniteTrace => SmtProofBasis::Inductive {
            depth: depth.unwrap_or(1),
        },
        _ => return None,
    };
    let selected = checked_projection(item, backend, binding, limits);
    let selected = TemporalSmtSelection {
        selected,
        subject,
        basis,
    };
    work(
        (package, item, backend),
        binding,
        engines,
        (limits, shared),
        selected.selected.smt_run,
        ProviderSelection::Temporal(Box::new(selected)),
    )
}

pub(super) fn checked_projection<'a>(
    item: &'a ClaimItem,
    backend: &BackendId,
    binding: &SubjectBinding<'a>,
    limits: &AnalyzeLimits,
) -> TemporalProviderItem<'a> {
    let source = SubjectSelection {
        initial_states: binding.initial.iter().map(DocumentSelection::of).collect(),
        universes: binding
            .universe_selectors
            .iter()
            .map(DocumentSelection::of)
            .collect(),
        ..SubjectSelection::default()
    };
    let mut smt_run = limits.engines.smt_run_limits();
    if let Some(ItemForm::Temporal(form)) = &item.form {
        if let Some(steps) = form.smt_max_solver_steps {
            smt_run.max_solver_steps = steps.get();
        }
        if let Some(time) = form.smt_max_solver_time {
            smt_run.max_solver_time = time.get();
        }
    }
    TemporalProviderItem {
        item,
        backend: backend.clone(),
        source,
        smt_run,
        binding: Arc::new(()),
    }
}

pub(super) fn work<'a>(
    (package, item, backend): (&'a CheckedPackage, &'a ClaimItem, &BackendId),
    binding: &SubjectBinding<'a>,
    engines: &Engines,
    (limits, shared): (&AnalyzeLimits, Option<Shared<'a>>),
    smt_run: SmtRunLimits,
    selection: ProviderSelection<'a>,
) -> Option<AnalyzeItem<'a>> {
    let mut registry = Registry::new();
    for descriptor in engines.registrations() {
        registry.register(descriptor.clone()).ok()?;
    }
    let routed = fsl_route::request::items_from_requirements(
        package.checker_record().requirements(),
        &registry,
        item.backend.as_ref(),
    )
    .into_iter()
    .find(|routed| routed.kind() == item.kind && routed.occurrence() == &item.claim)
    .or_else(|| match &selection {
        ProviderSelection::Hyper(selected) => selected.routed(package, &registry),
        _ => None,
    })?
    .with_options(item.options.backend_options.clone());
    let CandidateOutcome::Candidates(candidates) = routed.candidates() else {
        return None;
    };
    if !candidates
        .candidates()
        .iter()
        .any(|candidate| candidate.id() == backend)
    {
        return None;
    }
    Some(AnalyzeItem::new_with_provider(
        item.request_index,
        crate::claim_family::claim_family(
            package,
            match &item.form {
                Some(ItemForm::Temporal(form)) => form.item_kind,
                _ => return None,
            },
            &item.claim,
        ),
        item.kind,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Checked(package),
            shared,
            packages: binding.packages,
            routed: Some(routed),
            emit: limits.subject.emit,
            read: limits.read,
            value_max_cases: None,
            smt_run,
            induction_check: Default::default(),
            selection,
        },
    ))
}

pub(super) fn finish(
    target: &TemporalSmtSelection<'_>,
    answer: Option<Result<ProviderAnswer, Refusal>>,
    engine: &Engine,
) -> Result<EngineReport, AnalyzeRefusal> {
    use super::{InternalFault, ProviderReport, ToolFailure};

    let mut answer = match answer {
        Some(Ok(answer)) => answer,
        Some(Err(refusal)) => return Ok(EngineReport::Refused(refusal)),
        None => {
            return Ok(EngineReport::Refused(Refusal::Failed(
                InternalFault::new("external-provider", "engine-holds-provider").catalog_code(),
            )))
        }
    };
    let Some(evidence) = answer.temporal_smt.take() else {
        let cause = match answer.verdict {
            ProviderVerdict::ToolFailed { cause } => cause,
            _ => ToolFailure::UnroutedItem,
        };
        return Ok(account_report(
            ProviderReport::Failed(cause),
            answer.accounting,
        ));
    };
    let evidence = match *evidence {
        Contribution::Outcome(evidence) => evidence,
        Contribution::Failure { cause, .. } => {
            let refusal = match cause {
                TemporalSmtFailure::NoSubject => unsupported("solver-subject"),
                TemporalSmtFailure::Subject(PolicyStateError::Stopped(stop))
                | TemporalSmtFailure::Evidence(TemporalSmtEvidenceError::Subject(
                    PolicyStateError::Stopped(stop),
                )) => crate::analyze::items::kernel_stop_refusal(stop),
                TemporalSmtFailure::Evidence(TemporalSmtEvidenceError::Identity(stop)) => {
                    crate::analyze::items::kernel_stop_refusal(stop)
                }
                TemporalSmtFailure::Evidence(TemporalSmtEvidenceError::Settlement(error)) => {
                    crate::analyze::items::model_settlement_refusal(error)?
                }
                TemporalSmtFailure::Subject(PolicyStateError::Instances(refusal))
                | TemporalSmtFailure::Evidence(TemporalSmtEvidenceError::Subject(
                    PolicyStateError::Instances(refusal),
                )) => {
                    use crate::analyze::items::{instance_stop, InstanceStop};
                    use fsl_eval::simulation::model::NoClaimInstances;
                    match instance_stop(NoClaimInstances::NotSimulated(refusal)) {
                        InstanceStop::Refused(refusal) => refusal,
                        InstanceStop::Inconclusive(cause) => {
                            let record = TerminalRecord::inconclusive(
                                target.selected.item.request_index,
                                engine.id().clone(),
                                cause,
                            );
                            return Ok(account_report(
                                admitted_owner_result(record, None),
                                answer.accounting,
                            ));
                        }
                    }
                }
                TemporalSmtFailure::Encoding(refusal) => encoding_refusal(refusal),
                _ => Refusal::Failed(
                    InternalFault::new("external-provider", "temporal-smt-evidence").catalog_code(),
                ),
            };
            return Ok(account_engine_report(
                EngineReport::Refused(refusal),
                answer.accounting,
            ));
        }
    };
    let index = evidence.request_index();
    let backend = engine.id().clone();
    let status = evidence.non_proof_status();
    let (proof, runs) = evidence.into_settlement_and_runs();
    let record = match (proof, status) {
        (Some(proof), _) => {
            match <TerminalRecord as TerminalRecordCrossCheck>::from_smt_settlement(
                index, backend, proof,
            ) {
                Ok(record) => record,
                Err(refusal) => refusal.record,
            }
        }
        (None, Some(SolverStatus::Sat)) => replay_parity_record(index, backend),
        (None, Some(SolverStatus::MissingTool)) => {
            solver_unavailable_record(index, backend, "solver-unavailable")
        }
        (None, Some(status)) => scalar_smt_inconclusive_record(
            index,
            backend,
            ScalarQueryInconclusiveCause::Solver(status),
        ),
        (None, None) => TerminalRecord::failed(index, backend),
    };
    let run = runs
        .into_iter()
        .next()
        .unwrap_or_else(|| CrossCheckRun::Absent {
            tool: "z3".to_owned(),
        });
    let record = apply_cross_check(record, run);
    Ok(account_report(
        admitted_owner_result(record, None),
        answer.accounting,
    ))
}

pub(super) fn unsupported(reason: &'static str) -> Refusal {
    Refusal::unsupported_with_detail(
        fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
        serde_json::Map::from_iter([
            ("kind".to_owned(), "temporal-satisfaction".into()),
            ("form".to_owned(), reason.into()),
        ]),
    )
}

pub(super) fn encoding_refusal(refusal: SmtEncodingRefusal) -> Refusal {
    use fsl_eval::smt::{Measure, Refusal as SmtRefusal};
    use fsl_replay::ModelCheckLimit;
    match refusal {
        SmtEncodingRefusal::Stopped(stop) => crate::analyze::items::kernel_stop_refusal(stop),
        SmtEncodingRefusal::Allocation { requested } => Refusal::Allocation {
            requested,
            location: None,
        },
        SmtEncodingRefusal::Fault(fault) => Refusal::Failed(fault.catalog_code()),
        SmtEncodingRefusal::Refused(
            SmtRefusal::SubjectAdmission(admission) | SmtRefusal::ConflictingIdentity(admission),
        ) => crate::analyze::items::admission(&admission),
        SmtEncodingRefusal::Refused(SmtRefusal::TooLarge { measure, limit, .. }) => {
            let setting = match measure {
                Measure::Constants => ModelCheckLimit::SmtEncodingMaxConstants,
                Measure::Applications => ModelCheckLimit::SmtEncodingMaxApplications,
                Measure::MonitorAtoms => ModelCheckLimit::SmtEncodingMaxMonitorAtoms,
                Measure::MonitorStates => ModelCheckLimit::SmtEncodingMaxMonitorStates,
                Measure::Candidates => ModelCheckLimit::SmtEncodingMaxCandidates,
                Measure::ScriptBytes => ModelCheckLimit::SmtEncodingMaxScriptBytes,
            };
            crate::analyze::items::kernel_stop_refusal(setting.stop_record(limit, None))
        }
        SmtEncodingRefusal::Refused(refusal) => unsupported(refusal.code()),
    }
}
