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
    BoundSmtProofRequest, PreparedLegacyTemporalQueries, TemporalSmtEvidenceError,
    TemporalSmtOutcomeEvidence,
};
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Bounds, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::automaton::PolicyStateError;
use fsl_foundation::{budget::OutputAdmission, identity_text::WireLimits};
use fsl_package_base::wire_id::WireGraph;
use fsl_replay::outcome::accounting::AccountingError;
use fsl_replay::settle::TerminalRecordCrossCheck;
use fsl_replay::{
    CertificateCheckLimits, CertificateRequest, CheckItem, CrossCheckRun, SmtEncodingRefusal,
    SmtMethod, SmtProofBasis, SmtQueryKind, SmtRunLimits, SolverStatus, TemporalCounterexample,
};
use fsl_route::request::ItemKind;
use ix_trace_rs::implements;
use serde_json::{json, Value};
use std::sync::Arc;

mod exact_model;
mod exact_proof;
pub use exact_model::{
    ExactTemporalModelAttempt, ExactTemporalModelFailure, ExactTemporalModelInvocation,
    ExactTemporalSolverObservation, ExactTemporalSolverResult,
};
pub use exact_proof::capture_exact_temporal_proof;

/// The existing temporal clause subject paired with its checked analyze item.
pub struct TemporalSmtSelection<'a> {
    selected: TemporalProviderItem<'a>,
    subject: ClauseSubject<'a>,
    basis: SmtProofBasis,
    certificate_limits: CertificateCheckLimits,
    trusted_linked_smt_grant: bool,
    exact_model_claimed: std::sync::atomic::AtomicBool,
}

/// The solver input prepared by FSL for one linked temporal item.
#[allow(clippy::large_enum_variant)] // Keep the ordinary legacy path allocation-free here.
pub enum PreparedLinkedTemporalQueries<'a> {
    /// The existing legacy query group and its bound contribution owner.
    Legacy(BoundSmtProofRequest<'a>, PreparedLegacyTemporalQueries),
    /// One authorized bounded exact model attempt.
    Exact(Box<ExactTemporalModelAttempt<'a>>),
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

    /// The caller's existing FR-314 certificate-check limits for this item.
    pub fn certificate_limits(&self) -> &CertificateCheckLimits {
        &self.certificate_limits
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

    fn prepare_legacy_temporal_queries(
        &self,
        bounds: &Bounds,
        storage: StorageBudget,
    ) -> Result<(BoundSmtProofRequest<'_>, PreparedLegacyTemporalQueries), TemporalSmtFailure> {
        let mut exec = EvalContext::route_root_with_owner(bounds, storage);
        let mut bound = self
            .bind(&exec)
            .map_err(TemporalSmtFailure::Subject)?
            .ok_or(TemporalSmtFailure::NoSubject)?;
        let prepared = bound
            .prepare_legacy_temporal_queries(&mut exec)
            .map_err(TemporalSmtFailure::Encoding)?;
        Ok((bound, prepared))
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
    /// The selected provider was registered without the application's grant.
    ExactModelRegistration,
    /// Native subject or identity preparation stopped or refused.
    Subject(PolicyStateError),
    /// FR-315 refused or stopped before printing a solver query.
    Encoding(SmtEncodingRefusal),
    /// The selected bounded exact fragment refused or stopped before printing.
    ExactEncoding(SmtEncodingRefusal),
    /// FR-314 settlement stopped before admitting a result.
    Evidence(TemporalSmtEvidenceError),
    /// A native model observation refused during recovery of an exact trace.
    ExactRecovery(Box<fsl_eval::smt::ExactModelFailure>),
    /// Native replay of a decoded SMT transition stopped or refused.
    NativeReplay(fsl_eval::simulation::ExpansionFailure),
}

#[derive(Debug)]
pub(super) enum Contribution {
    Outcome(TemporalSmtOutcomeEvidence),
    ExactOutcome(TemporalSmtOutcomeEvidence),
    Failure {
        binding: Arc<()>,
        cause: TemporalSmtFailure,
    },
    InductionNotClosed {
        binding: Arc<()>,
        cross_check: CrossCheckRun,
        legacy_prepared: bool,
    },
    Counterexample {
        binding: Arc<()>,
        candidate: Box<TemporalCounterexample>,
        method: SmtMethod,
        cross_check: CrossCheckRun,
        authorization: CounterexampleAuthorization,
    },
}

#[derive(Debug)]
pub(super) enum CounterexampleAuthorization {
    Legacy {
        prepared: bool,
    },
    ExactModel,
    #[cfg(feature = "test-support")]
    ExactQualification,
}

impl Contribution {
    fn needs_legacy_preparation(&self) -> bool {
        match self {
            Self::Outcome(evidence) => evidence.needs_legacy_temporal_preparation(),
            Self::InductionNotClosed {
                legacy_prepared, ..
            } => !legacy_prepared,
            Self::Counterexample {
                authorization: CounterexampleAuthorization::Legacy { prepared },
                ..
            } => !prepared,
            _ => false,
        }
    }
}

impl ProviderRequest<'_> {
    /// Prepare the canonical legacy queries and bound evidence owner for this
    /// request item under the caller's bounds, cancellation and storage.
    ///
    /// # Errors
    /// The index has no checked temporal selection, or binding or encoding
    /// refused or stopped under the original execution owner.
    #[implements("FR-950-AC-6")]
    pub fn prepare_legacy_temporal_queries(
        &self,
        index: RequestIndex,
    ) -> Result<(BoundSmtProofRequest<'_>, PreparedLegacyTemporalQueries), TemporalSmtFailure> {
        let Some(ProviderTarget::Temporal(selected)) = self.targets().get(index.get()) else {
            return Err(TemporalSmtFailure::NoSubject);
        };
        let caller = self.exec();
        selected.prepare_legacy_temporal_queries(caller.bounds(), caller.builder().clone())
    }

    /// Prepare the linked solver query under the caller's execution owner.
    /// The host grant admits the supported bounded exact fragment when
    /// legacy encoding refuses the selected exact family.
    ///
    /// # Errors
    /// The original binding or selected encoding refused or stopped.
    #[implements("FR-315-AC-68", "FR-950-AC-6")]
    pub fn prepare_linked_temporal_queries(
        &self,
        index: RequestIndex,
    ) -> Result<PreparedLinkedTemporalQueries<'_>, TemporalSmtFailure> {
        let Some(ProviderTarget::Temporal(selected)) = self.targets().get(index.get()) else {
            return Err(TemporalSmtFailure::NoSubject);
        };
        let caller = self.exec();
        let mut exec =
            EvalContext::route_root_with_owner(caller.bounds(), caller.builder().clone());
        let mut bound = selected
            .bind(&exec)
            .map_err(TemporalSmtFailure::Subject)?
            .ok_or(TemporalSmtFailure::NoSubject)?;
        let refusal = match bound.prepare_legacy_temporal_queries(&mut exec) {
            Ok(prepared) => return Ok(PreparedLinkedTemporalQueries::Legacy(bound, prepared)),
            Err(refusal) => refusal,
        };
        let SmtProofBasis::BoundedComplete { depth } = selected.basis else {
            return Err(TemporalSmtFailure::Encoding(refusal));
        };
        if !selected.trusted_linked_smt_grant
            || !exact_model::eligible_legacy_refusal(&refusal)
            || selected
                .exact_model_claimed
                .load(std::sync::atomic::Ordering::Relaxed)
        {
            return Err(TemporalSmtFailure::Encoding(refusal));
        }
        let invocation = selected
            .exact_model_invocation(bound, &mut exec)
            .map_err(|cause| match cause {
                TemporalSmtFailure::Encoding(refusal) => TemporalSmtFailure::ExactEncoding(refusal),
                original => original,
            })?;
        if !invocation.uses_exact_family(&refusal)
            || selected
                .exact_model_claimed
                .swap(true, std::sync::atomic::Ordering::Relaxed)
        {
            return Err(TemporalSmtFailure::Encoding(refusal));
        }
        Ok(PreparedLinkedTemporalQueries::Exact(Box::new(
            ExactTemporalModelAttempt::new(invocation, index, depth),
        )))
    }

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
        temporal_answer(index, Contribution::Outcome(evidence))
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
        temporal_answer(
            index,
            Contribution::Failure {
                binding: Arc::clone(&selected.selected.binding),
                cause,
            },
        )
    }

    /// Keep an authenticated SAT Step after an UNSAT Base at the original
    /// induction horizon. The step can be unreachable from the initial set.
    #[implements("FR-950-AC-6")]
    pub fn temporal_smt_induction_not_closed(
        &self,
        index: RequestIndex,
        bound: &BoundSmtProofRequest<'_>,
        cross_check: CrossCheckRun,
    ) -> Result<ProviderAnswer, TemporalSmtAnswerRefusal> {
        let Some(ProviderTarget::Temporal(selected)) = self.targets().get(index.get()) else {
            return Err(TemporalSmtAnswerRefusal::Association);
        };
        if !bound.belongs_to_provider_selection(&selected.selected.binding)
            || !matches!(selected.basis, SmtProofBasis::Inductive { .. })
        {
            return Err(TemporalSmtAnswerRefusal::Association);
        }
        temporal_answer(
            index,
            Contribution::InductionNotClosed {
                binding: Arc::clone(&selected.selected.binding),
                cross_check,
                legacy_prepared: bound.legacy_temporal_prepared(),
            },
        )
    }

    /// Attach a finite native trace extracted from a SAT query that reads
    /// the original initial states. FSL replays it before the item can refute.
    #[implements("FR-950-AC-6")]
    pub fn temporal_smt_counterexample(
        &self,
        index: RequestIndex,
        bound: &BoundSmtProofRequest<'_>,
        role: SmtQueryKind,
        candidate: Box<TemporalCounterexample>,
        cross_check: CrossCheckRun,
    ) -> Result<ProviderAnswer, TemporalSmtAnswerRefusal> {
        self.attach_temporal_smt_counterexample(
            index,
            bound,
            role,
            candidate,
            cross_check,
            CounterexampleAuthorization::Legacy {
                prepared: bound.legacy_temporal_prepared(),
            },
        )
    }

    fn attach_temporal_smt_counterexample(
        &self,
        index: RequestIndex,
        bound: &BoundSmtProofRequest<'_>,
        role: SmtQueryKind,
        candidate: Box<TemporalCounterexample>,
        cross_check: CrossCheckRun,
        authorization: CounterexampleAuthorization,
    ) -> Result<ProviderAnswer, TemporalSmtAnswerRefusal> {
        let Some(ProviderTarget::Temporal(selected)) = self.targets().get(index.get()) else {
            return Err(TemporalSmtAnswerRefusal::Association);
        };
        let method =
            match (selected.basis, role) {
                (
                    SmtProofBasis::BoundedComplete { depth },
                    SmtQueryKind::Unrolling { depth: role },
                ) if depth == role => SmtMethod::SmtUnrolling,
                (
                    SmtProofBasis::Inductive { depth },
                    SmtQueryKind::InductionBase { depth: role },
                ) if depth == role => SmtMethod::KInduction,
                _ => return Err(TemporalSmtAnswerRefusal::Association),
            };
        let steps = candidate
            .prefix
            .len()
            .checked_add(candidate.closure_stutters.len());
        if !bound.belongs_to_provider_selection(&selected.selected.binding)
            || candidate.lasso.is_some()
            || !steps
                .and_then(|steps| u64::try_from(steps).ok())
                .is_some_and(|steps| steps <= role.depth())
        {
            return Err(TemporalSmtAnswerRefusal::Association);
        }
        temporal_answer(
            index,
            Contribution::Counterexample {
                binding: Arc::clone(&selected.selected.binding),
                candidate,
                method,
                cross_check,
                authorization,
            },
        )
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
                Some(Contribution::ExactOutcome(evidence)),
            ) => selected.trusted_linked_smt_grant && selected.accepts(evidence),
            (
                Some(ProviderTarget::Temporal(selected)),
                Some(Contribution::Counterexample {
                    binding,
                    authorization: CounterexampleAuthorization::ExactModel,
                    ..
                }),
            ) => {
                selected.trusted_linked_smt_grant
                    && Arc::ptr_eq(&selected.selected.binding, binding)
            }
            (
                Some(ProviderTarget::Temporal(selected)),
                Some(
                    Contribution::Failure { binding, .. }
                    | Contribution::InductionNotClosed { binding, .. }
                    | Contribution::Counterexample { binding, .. },
                ),
            ) => Arc::ptr_eq(&selected.selected.binding, binding),
            (Some(ProviderTarget::Temporal(_)), None) | (_, Some(_)) => false,
            (_, None) => true,
        }
    }
}

fn temporal_answer(
    index: RequestIndex,
    contribution: Contribution,
) -> Result<ProviderAnswer, TemporalSmtAnswerRefusal> {
    let mut answer = ProviderAnswer::new(
        index,
        Capability::TemporalSatisfaction,
        ProviderVerdict::Unknown,
    )?;
    answer.temporal_smt = Some(Box::new(contribution));
    Ok(answer)
}

impl BoundSmtProofRequest<'_> {
    /// Decode the SAT model's initial state using the same FR-315 state
    /// constants. The result is a position-zero candidate for native replay.
    #[implements("FR-950-AC-6")]
    pub fn initial_model_counterexample(
        &self,
        model: &[u8],
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Box<TemporalCounterexample>>, TemporalSmtFailure> {
        use super::{
            model_definition, parse_scalar_value, read_smt_model, Value, SCALAR_MODEL_MAX_DIGITS,
        };
        use crate::model_check::smt::certificate_model_subject;
        use fsl_eval::simulation::model::{ModelSystem, NoClaimInstances};
        use fsl_eval::simulation::NotSimulated;

        let request = self.certificate_request();
        let (fsl_replay::SubjectPackage::Source { package, .. }, CheckItem::Clause { claim }) =
            (request.subject.package, request.item)
        else {
            return Ok(None);
        };
        let Some(clause) = package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.identity() == claim.node() && node.claim() == claim.origin())
        else {
            return Ok(None);
        };
        let stop = |stop| TemporalSmtFailure::Subject(PolicyStateError::from(stop));
        let Ok((entries, _parse_storage)) = read_smt_model(model, exec).map_err(stop)? else {
            return Ok(None);
        };
        let _model_storage = exec
            .builder()
            .reserve(filament_exact::length_amount(entries.len()).saturating_mul(128))
            .map_err(stop)?;
        let mut values = std::collections::BTreeMap::new();
        let mut end_markers = std::collections::BTreeMap::new();
        let mut has_post_copy = false;
        for entry in &entries {
            let Some((name, sort, value)) = model_definition(entry) else {
                return Ok(None);
            };
            let name = model_symbol(name);
            has_post_copy |= name.starts_with("s1.");
            if name == "h0" || name == "h1" {
                let Ok(value) =
                    parse_scalar_value(value, SCALAR_MODEL_MAX_DIGITS, exec).map_err(stop)?
                else {
                    return Ok(None);
                };
                let Value::Boolean(value) = value else {
                    return Ok(None);
                };
                if sort.is_some_and(|sort| sort != "Bool")
                    || end_markers.insert(name.to_owned(), value).is_some()
                {
                    return Ok(None);
                }
                continue;
            }
            if !name.starts_with("s0.") && !name.starts_with("s1.") {
                continue;
            }
            let Ok(value) =
                parse_scalar_value(value, SCALAR_MODEL_MAX_DIGITS, exec).map_err(stop)?
            else {
                return Ok(None);
            };
            if !matches!(
                (sort, &value),
                (None, _) | (Some("Int"), Value::Integer(_)) | (Some("Bool"), Value::Boolean(_))
            ) || values.insert(name.to_owned(), value).is_some()
            {
                return Ok(None);
            }
        }
        let subject = certificate_model_subject(&request.subject, exec)
            .map_err(TemporalSmtFailure::Subject)?;
        let system = ModelSystem::new(subject.simulation, exec).map_err(|cause| {
            TemporalSmtFailure::Encoding(
                fsl_eval::smt::Refusal::SubjectAdmission(Box::new(cause)).into(),
            )
        })?;
        let instances = match system.claim_instances(
            &clause.clause().over().1,
            exec.bounds(),
            exec.builder(),
        ) {
            Ok(instances) => instances,
            Err(NoClaimInstances::NotSimulated(NotSimulated::Stopped(stop))) => {
                return Err(TemporalSmtFailure::Subject(PolicyStateError::Stopped(stop)));
            }
            Err(cause) => {
                return Err(TemporalSmtFailure::Encoding(
                    fsl_eval::smt::Refusal::from(cause).into(),
                ))
            }
        };
        let [instance] = instances.as_slice() else {
            return Ok(None);
        };
        let witness = fsl_eval::smt::ScalarModelWitness::prepare(&system, exec)
            .map_err(TemporalSmtFailure::Encoding)?;
        let Some(initial_state) = witness
            .initial_index(|name| values.get(model_symbol(name)), exec)
            .map_err(TemporalSmtFailure::Encoding)?
        else {
            return Ok(None);
        };
        let prefix = match live_first_step(&end_markers, has_post_copy) {
            Some(false) => Vec::new(),
            Some(true) => {
                let Some(step) =
                    one_step_model_prefix(&system, &witness, initial_state, &values, exec)?
                else {
                    return Ok(None);
                };
                vec![step]
            }
            None => return Ok(None),
        };
        Ok(Some(Box::new(TemporalCounterexample {
            initial_state,
            prefix,
            over_binding: Some(instance.clone()),
            fairness: Vec::new(),
            kind: fsl_replay::CounterexampleKind::Formula,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        })))
    }
}

/// Recover a native step whose successor agrees with the scalar SMT model.
/// The operation arguments come from FR-315's checked operation tuple.
/// The post-state is the result of applying that operation to the native root.
fn one_step_model_prefix(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    witness: &fsl_eval::smt::ScalarModelWitness<'_>,
    initial_index: usize,
    values: &std::collections::BTreeMap<String, filament_exact::Value>,
    exec: &mut EvalContext<'_>,
) -> Result<Option<fsl_replay::ModelStep>, TemporalSmtFailure> {
    use fsl_eval::simulation::TransitionSystem as _;
    let Some(initial) = system
        .try_initial(exec)
        .map_err(TemporalSmtFailure::NativeReplay)?
        .into_iter()
        .nth(initial_index)
    else {
        return Ok(None);
    };
    for (receiver_index, object) in witness.objects().iter().enumerate() {
        for (operation_index, operation) in object.operations.iter().enumerate() {
            let mut candidates = Vec::new();
            candidates.try_reserve_exact(1).map_err(|_| {
                TemporalSmtFailure::NativeReplay(
                    fsl_eval::simulation::ExpansionFailure::Allocation {
                        requested_bytes: std::mem::size_of::<Vec<filament_exact::Value>>(),
                    },
                )
            })?;
            candidates.push(Vec::new());
            for (parameter_index, ((_, value_type), domain)) in operation
                .parameters
                .iter()
                .zip(&operation.domains)
                .enumerate()
            {
                let symbol = format!("s0.a{receiver_index}.o{operation_index}.p{parameter_index}");
                let choices = match domain {
                    fsl_eval::simulation::model::ParameterValues::Values(finite) => finite,
                    fsl_eval::simulation::model::ParameterValues::Unbounded
                    | fsl_eval::simulation::model::ParameterValues::TooMany(_) => {
                        let Some(value) = values.get(&symbol) else {
                            candidates.clear();
                            break;
                        };
                        let argument = match (value_type, value) {
                            (
                                filament_exact::ValueType::Boolean,
                                filament_exact::Value::Boolean(value),
                            ) => filament_exact::Value::Boolean(*value),
                            (
                                filament_exact::ValueType::Integer
                                | filament_exact::ValueType::Int(_),
                                filament_exact::Value::Integer(value),
                            ) => filament_exact::Value::Integer(
                                value.checked_copy(exec.bounds()).map_err(
                                    |stop| {
                                        TemporalSmtFailure::Subject(PolicyStateError::from(stop))
                                    },
                                )?,
                            ),
                            _ => {
                                candidates.clear();
                                break;
                            }
                        };
                        let mut singleton = Vec::new();
                        singleton.try_reserve_exact(1).map_err(|_| {
                            TemporalSmtFailure::NativeReplay(
                                fsl_eval::simulation::ExpansionFailure::Allocation {
                                    requested_bytes: std::mem::size_of::<filament_exact::Value>(),
                                },
                            )
                        })?;
                        singleton.push(argument);
                        // Keep the symbolic argument as a one-choice dimension.
                        let expanded = expand_parameter_choices(candidates, &singleton, exec)?;
                        candidates = expanded;
                        continue;
                    }
                };
                candidates = expand_parameter_choices(candidates, choices, exec)?;
                if candidates.is_empty() {
                    break;
                }
            }
            for arguments in candidates {
                let Ok(transition) = operation.transition(&object.reference, &arguments) else {
                    continue;
                };
                let cases = system
                    .operation_cases_for_transition(&initial, &transition, &|_| true, exec)
                    .map_err(TemporalSmtFailure::NativeReplay)?;
                let Some(cases) = cases else { continue };
                for applied in cases.steps {
                    if !witness
                        .matches_successor(
                            &applied.post,
                            |name| values.get(model_symbol(name)),
                            exec,
                        )
                        .map_err(TemporalSmtFailure::Encoding)?
                    {
                        continue;
                    }
                    let (_, post_state) = system
                        .state_key(&applied.post, system.identity_limits(), exec)
                        .map_err(|error| {
                            TemporalSmtFailure::Subject(PolicyStateError::from(
                                fsl_eval::simulation::model::ModelKeyError::from(error),
                            ))
                        })?;
                    return Ok(Some(fsl_replay::ModelStep {
                        transition: applied.transition,
                        post_state,
                        delay: None,
                    }));
                }
            }
        }
    }
    Ok(None)
}

/// Add one parameter's admissible choices to the current argument tuples.
/// The choices are either the encoder's small finite dimension or the one
/// solver value for a symbolic dimension. Every allocation failure retains
/// its requested byte count as a native expansion failure.
fn expand_parameter_choices(
    candidates: Vec<Vec<filament_exact::Value>>,
    choices: &[filament_exact::Value],
    exec: &mut EvalContext<'_>,
) -> Result<Vec<Vec<filament_exact::Value>>, TemporalSmtFailure> {
    use fsl_eval::simulation::ExpansionFailure;
    let count = candidates.len().saturating_mul(choices.len());
    let allocation = |requested_bytes| {
        TemporalSmtFailure::NativeReplay(ExpansionFailure::Allocation { requested_bytes })
    };
    let mut expanded = Vec::new();
    expanded.try_reserve_exact(count).map_err(|_| {
        allocation(count.saturating_mul(std::mem::size_of::<Vec<filament_exact::Value>>()))
    })?;
    for prefix in candidates {
        for value in choices {
            let argument_count = prefix.len().saturating_add(1);
            let mut arguments = Vec::new();
            arguments.try_reserve_exact(argument_count).map_err(|_| {
                allocation(
                    argument_count.saturating_mul(std::mem::size_of::<filament_exact::Value>()),
                )
            })?;
            for prior in &prefix {
                arguments.push(
                    filament_exact::Value::checked_copy(prior, exec.bounds(), exec.builder())
                        .map_err(|stop| {
                            TemporalSmtFailure::Subject(PolicyStateError::from(stop))
                        })?,
                );
            }
            arguments.push(
                filament_exact::Value::checked_copy(value, exec.bounds(), exec.builder())
                    .map_err(|stop| TemporalSmtFailure::Subject(PolicyStateError::from(stop)))?,
            );
            expanded.push(arguments);
        }
    }
    Ok(expanded)
}

/// Whether position zero has a live transition, using the query's explicit
/// end markers. A true h1 marks padding and must never decode s1 as a step.
fn live_first_step(
    markers: &std::collections::BTreeMap<String, bool>,
    has_post_copy: bool,
) -> Option<bool> {
    if markers.get("h0") == Some(&true) {
        return None;
    }
    match markers.get("h1") {
        Some(true) => Some(false),
        Some(false) => Some(true),
        None => Some(has_post_copy),
    }
}

#[cfg(test)]
mod linked_model_decode_tests {
    use super::live_first_step;
    use std::collections::BTreeMap;

    #[test]
    fn explicit_h1_end_marker_does_not_create_a_transition() {
        let markers = BTreeMap::from([("h0".to_owned(), false), ("h1".to_owned(), true)]);
        assert_eq!(live_first_step(&markers, true), Some(false));
    }

    #[test]
    fn explicit_live_h1_marker_allows_transition_recovery() {
        let markers = BTreeMap::from([("h0".to_owned(), false), ("h1".to_owned(), false)]);
        assert_eq!(live_first_step(&markers, true), Some(true));
    }

    #[test]
    fn missing_or_invalid_initial_end_marker_refuses_decode() {
        assert_eq!(
            live_first_step(&BTreeMap::from([("h0".to_owned(), true)]), true),
            None
        );
        assert_eq!(
            live_first_step(&BTreeMap::new(), false),
            Some(false),
            "legacy position-zero models remain decodable"
        );
        assert_eq!(live_first_step(&BTreeMap::new(), true), Some(true));
    }
}

fn model_symbol(name: &str) -> &str {
    name.strip_prefix('|')
        .and_then(|name| name.strip_suffix('|'))
        .unwrap_or(name)
}

pub(crate) fn item<'a>(
    package: &'a CheckedPackage,
    item: &'a ClaimItem,
    subject: ClauseSubject<'a>,
    engine: &Engine,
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
    let selected = checked_projection(item, engine.id(), binding, limits);
    let selected = TemporalSmtSelection {
        selected,
        subject,
        basis,
        certificate_limits: super::induction_check_limits(&limits.engines),
        trusted_linked_smt_grant: engine.has_trusted_linked_smt_grant(),
        exact_model_claimed: std::sync::atomic::AtomicBool::new(false),
    };
    work(
        (package, item, engine.id()),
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

#[implements("FR-950-AC-6")]
pub(super) fn finish(
    target: &TemporalSmtSelection<'_>,
    answer: Option<Result<ProviderAnswer, Refusal>>,
    engine: &Engine,
    exec: &EvalContext<'_>,
    output: &mut OutputAdmission,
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
    let mut evidence = *evidence;
    // Only the exact attempt carries completed, query-bound solver evidence.
    let bound_trusted_solver =
        target.trusted_linked_smt_grant && matches!(&evidence, Contribution::ExactOutcome(_));
    // Older linked providers encode outside the bound request. Recheck only
    // their positive contributions with the caller's bounds and storage.
    if evidence.needs_legacy_preparation() {
        if let Err(cause) =
            target.prepare_legacy_temporal_queries(exec.bounds(), exec.builder().clone())
        {
            evidence = Contribution::Failure {
                binding: Arc::clone(&target.selected.binding),
                cause,
            };
        }
    }
    let evidence = match evidence {
        Contribution::Outcome(evidence) | Contribution::ExactOutcome(evidence) => evidence,
        Contribution::Counterexample {
            candidate,
            method,
            cross_check,
            ..
        } => {
            let Some(ItemForm::Temporal(form)) = &target.selected.item.form else {
                return Ok(EngineReport::Refused(unsupported("temporal-form")));
            };
            let mut checker =
                EvalContext::route_root_with_owner(exec.bounds(), exec.builder().clone());
            let bound = match target.bind(&checker) {
                Ok(Some(bound)) => bound,
                Ok(None) => return Ok(EngineReport::Refused(unsupported("solver-subject"))),
                Err(PolicyStateError::Stopped(stop)) => {
                    return Ok(account_engine_report(
                        EngineReport::Refused(crate::analyze::items::kernel_stop_refusal(stop)),
                        answer.accounting,
                    ));
                }
                Err(_) => {
                    return Ok(account_engine_report(
                        EngineReport::Refused(Refusal::Failed(
                            InternalFault::new("external-provider", "temporal-smt-evidence")
                                .catalog_code(),
                        )),
                        answer.accounting,
                    ));
                }
            };
            let report = target.subject.settle_linked_counterexample(
                bound.certificate_request(),
                &form.limits,
                candidate,
                (engine.id().as_str(), method),
                output,
                &mut checker,
            )?;
            return Ok(report
                .with_smt_cross_check(cross_check)
                .with_accounting(Ok(answer.accounting)));
        }
        Contribution::InductionNotClosed { cross_check, .. } => {
            let index = target.selected.item.request_index;
            let backend = engine.id().clone();
            let record = match target.basis {
                SmtProofBasis::Inductive { depth } => TerminalRecord::inconclusive(
                    index,
                    backend,
                    fsl_replay::InconclusiveCause::InductionNotClosed { depth },
                ),
                _ => TerminalRecord::failed(index, backend),
            };
            let record = apply_cross_check(record, cross_check);
            return Ok(account_report(
                admitted_owner_result(record, None),
                answer.accounting,
            ));
        }
        Contribution::Failure { cause, .. } => {
            let refusal = match cause {
                TemporalSmtFailure::NoSubject => unsupported("solver-subject"),
                TemporalSmtFailure::ExactModelRegistration => {
                    unsupported("exact-model-registration")
                }
                TemporalSmtFailure::Subject(PolicyStateError::Stopped(stop))
                | TemporalSmtFailure::Evidence(TemporalSmtEvidenceError::Subject(
                    PolicyStateError::Stopped(stop),
                )) => crate::analyze::items::kernel_stop_refusal(stop),
                TemporalSmtFailure::NativeReplay(
                    fsl_eval::simulation::ExpansionFailure::Stopped(stop),
                ) => crate::analyze::items::kernel_stop_refusal(stop),
                TemporalSmtFailure::NativeReplay(
                    fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes },
                ) => Refusal::Allocation {
                    requested: requested_bytes,
                    location: None,
                },
                TemporalSmtFailure::NativeReplay(
                    fsl_eval::simulation::ExpansionFailure::Fault(code),
                ) => Refusal::Failed(code),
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
                TemporalSmtFailure::ExactEncoding(refusal) => exact_refusal(refusal),
                TemporalSmtFailure::ExactRecovery(refusal) => {
                    return exact_model::recovery_report(
                        *refusal,
                        target,
                        engine,
                        exec,
                        answer.accounting,
                    );
                }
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
    let checker = proof
        .as_ref()
        .and_then(fsl_replay::SmtProofSettlement::checker);
    let record = match (proof, status) {
        (Some(proof), _)
            if !bound_trusted_solver
                && checker.is_none()
                && matches!(proof.value(), fsl_replay::TerminalValue::Proved { .. }) =>
        {
            TerminalRecord::inconclusive(
                index,
                backend,
                fsl_replay::InconclusiveCause::SolverInconclusive {
                    trace: None,
                    replay: None,
                },
            )
        }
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
        super::admitted_smt_result(record, checker),
        answer.accounting,
    ))
}

pub(crate) fn unsupported(reason: &'static str) -> Refusal {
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
        SmtEncodingRefusal::Refused(SmtRefusal::ItemForm { form }) => unsupported(form),
        SmtEncodingRefusal::Refused(SmtRefusal::FieldSort {
            object,
            field,
            sort,
        }) if matches!(sort, "a Rational" | "a Decimal") => exact_encoding_refusal(
            "field-sort",
            json!({ "object": object, "field": field, "sort": sort }),
        ),
        SmtEncodingRefusal::Refused(SmtRefusal::ExactScalar {
            family,
            operation,
            locus,
        }) => exact_encoding_refusal(
            "out-of-fragment",
            json!({
                "operation": operation,
                "family": format!("{family:?}"),
                "clause": locus.clause,
                "node": locus.node,
                "component": locus.component,
            }),
        ),
        SmtEncodingRefusal::Refused(refusal) => unsupported(refusal.code()),
    }
}

fn exact_refusal(refusal: SmtEncodingRefusal) -> Refusal {
    use fsl_eval::smt::Refusal as SmtRefusal;
    if let SmtEncodingRefusal::Refused(SmtRefusal::OutOfFragment { form, locus }) = refusal {
        return exact_encoding_refusal(
            "out-of-fragment",
            json!({
                "operation": form,
                "clause": locus.clause,
                "node": locus.node,
                "component": locus.component,
            }),
        );
    }
    encoding_refusal(refusal)
}

fn exact_encoding_refusal(form: &'static str, locus: Value) -> Refusal {
    Refusal::unsupported_with_detail(
        fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
        serde_json::Map::from_iter([
            ("kind".to_owned(), "temporal-satisfaction".into()),
            ("form".to_owned(), form.into()),
            ("locus".to_owned(), locus),
        ]),
    )
}
