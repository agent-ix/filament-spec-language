// SPDX-License-Identifier: AGPL-3.0-or-later
//! Production settlement of an SMT temporal proof through FSL's FR-314 checker.

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::replay::SubjectIdentity;
pub use fsl_replay::SolverStatus;
use fsl_replay::{
    CertificateCheckLimits, CertificateRequest, CheckedSubject, CrossCheckRun, SmtProofOutcome,
    SmtProofSettlement, SubjectPackage,
};

use ix_trace_rs::implements;
use std::sync::Arc;

use crate::analyze::ClaimItem;
use crate::analyze::ItemForm;
use fsl_route::request::ItemKind;

#[derive(Debug)]
enum TemporalSmtEvidenceValue {
    Proof {
        basis: fsl_replay::SmtProofBasis,
        settlement: Box<SmtProofSettlement>,
    },
    NonProof(SolverStatus),
}

/// The request context that binds CG's solver run to one negotiated analyze
/// item. Construct this before invoking the solver and pass the same value to
/// [`temporal_smt_outcome_evidence`].
pub struct BoundSmtProofRequest<'a> {
    request_index: RequestIndex,
    backend: BackendId,
    claim: OccurrenceKey,
    subject: SubjectIdentity,
    temporal_clock_selections: Vec<fsl_package_base::TemporalClockSelection>,
    smt_encoding: fsl_replay::SmtEncodingLimits,
    certificate_request: CertificateRequest<'a>,
    provider_binding: Option<(Arc<()>, fsl_replay::SmtProofBasis)>,
    legacy_temporal_prepared: bool,
}

/// The canonical legacy query group prepared for one linked temporal item.
pub struct PreparedLegacyTemporalQueries(Vec<(fsl_replay::SmtQueryKind, Vec<u8>)>);

impl PreparedLegacyTemporalQueries {
    /// The requested roles and canonical solver input, in execution order.
    #[must_use]
    pub fn queries(&self) -> &[(fsl_replay::SmtQueryKind, Vec<u8>)] {
        &self.0
    }
}

impl<'a> BoundSmtProofRequest<'a> {
    /// Bind a certificate request to the exact temporal analyze item and
    /// backend that will own its result.
    ///
    /// Returns `None` when the item is not a temporal-satisfaction claim, its
    /// selected backend differs, or the request's checked clause is not the
    /// claim occurrence in the request subject's package.
    #[must_use]
    pub fn new(
        item: &ClaimItem,
        backend: BackendId,
        certificate_request: CertificateRequest<'a>,
        exec: &EvalContext<'_>,
    ) -> Result<Option<Self>, fsl_eval::automaton::PolicyStateError> {
        if item.backend.as_ref() != Some(&backend) {
            return Ok(None);
        }
        Self::for_item(item, backend, certificate_request, None, exec)
    }

    pub(crate) fn for_item(
        item: &ClaimItem,
        backend: BackendId,
        certificate_request: CertificateRequest<'a>,
        provider_binding: Option<(Arc<()>, fsl_replay::SmtProofBasis)>,
        exec: &EvalContext<'_>,
    ) -> Result<Option<Self>, fsl_eval::automaton::PolicyStateError> {
        if item.kind != filament_checked::model::capability::Capability::TemporalSatisfaction {
            return Ok(None);
        }
        let Some(ItemForm::Temporal(temporal)) = &item.form else {
            return Ok(None);
        };
        if temporal.item_kind != ItemKind::Formula {
            return Ok(None);
        }
        let fsl_replay::CheckItem::Clause { claim } = certificate_request.item else {
            return Ok(None);
        };
        let fsl_replay::SubjectPackage::Source { package, .. } =
            certificate_request.subject.package
        else {
            return Ok(None);
        };
        let claim_matches = *claim == item.claim
            && package
                .checked()
                .temporal_clauses()
                .iter()
                .any(|node| fsl_replay::node_occurrence(node) == item.claim);
        if !claim_matches {
            return Ok(None);
        }
        let request_index = item.request_index;
        let claim = item.claim.clone();
        let model_subject = certificate_model_subject(&certificate_request.subject, exec)?;
        let subject = SubjectIdentity::of(&model_subject, exec.bounds(), exec.builder())?;
        Ok(Some(Self {
            request_index,
            backend,
            claim,
            subject,
            temporal_clock_selections: certificate_request.temporal_clock_selections.to_vec(),
            smt_encoding: certificate_request.smt_encoding,
            certificate_request,
            provider_binding,
            legacy_temporal_prepared: false,
        }))
    }

    /// The exact request CG must use for its temporal SMT run.
    #[must_use]
    pub fn certificate_request(&self) -> &CertificateRequest<'a> {
        &self.certificate_request
    }

    /// Prepare every legacy FR-315 query of this linked request and authorize
    /// its proof and counterexample contribution. Use these bytes for the run.
    ///
    /// # Errors
    /// The request is unlinked, or a required query refused or stopped. A
    /// partial group supplies no authorization.
    #[implements("FR-950-AC-6")]
    pub(crate) fn prepare_legacy_temporal_queries(
        &mut self,
        exec: &mut EvalContext<'_>,
    ) -> Result<PreparedLegacyTemporalQueries, fsl_replay::SmtEncodingRefusal> {
        use fsl_replay::{SmtProofBasis, SmtQueryKind};

        self.legacy_temporal_prepared = false;
        let Some((_, basis)) = &self.provider_binding else {
            return Err(fsl_eval::smt::Refusal::ItemForm {
                form: "an unlinked temporal SMT request",
            }
            .into());
        };
        let roles = match *basis {
            SmtProofBasis::BoundedComplete { depth } => vec![SmtQueryKind::Unrolling { depth }],
            SmtProofBasis::Inductive { depth } => vec![
                SmtQueryKind::InductionBase { depth },
                SmtQueryKind::InductionStep { depth },
            ],
        };
        let request = self.certificate_request();
        let queries = roles
            .into_iter()
            .map(|role| {
                fsl_replay::encode_smt_query(
                    &request.subject,
                    request.item,
                    role,
                    &request.smt_encoding,
                    exec,
                )
                .map(|bytes| (role, bytes))
            })
            .collect::<Result<Vec<_>, _>>()?;
        self.legacy_temporal_prepared = true;
        Ok(PreparedLegacyTemporalQueries(queries))
    }

    pub(crate) fn legacy_temporal_prepared(&self) -> bool {
        self.legacy_temporal_prepared
    }

    pub(crate) fn belongs_to_provider_selection(&self, selection: &Arc<()>) -> bool {
        self.provider_binding
            .as_ref()
            .is_some_and(|(binding, _)| Arc::ptr_eq(binding, selection))
    }

    /// Retain the subject identity already admitted for this linked attempt.
    pub(crate) fn into_nonproof_evidence(
        self,
        status: SolverStatus,
        cross_check_runs: Vec<CrossCheckRun>,
    ) -> TemporalSmtOutcomeEvidence {
        TemporalSmtOutcomeEvidence {
            request_index: self.request_index,
            backend: self.backend,
            claim: self.claim,
            subject: self.subject,
            item_kind: ItemKind::Formula,
            temporal_clock_selections: self.temporal_clock_selections,
            smt_encoding: self.smt_encoding,
            value: TemporalSmtEvidenceValue::NonProof(status),
            cross_check_runs,
            provider_binding: self.provider_binding.map(|(binding, _)| binding),
            legacy_temporal_prepared: self.legacy_temporal_prepared,
        }
    }
}

/// The model subject a certificate request's `subject` stands for, as the
/// producer reads it to bind and join the request item (FR-336-AC-6, FSpec
/// FR-368): the model input of the package it names, with its binding,
/// limits and proof bounds. Producer code: the checker reads its own.
pub(crate) fn certificate_model_subject<'a>(
    subject: &CheckedSubject<'a>,
    exec: &EvalContext<'_>,
) -> Result<fsl_eval::model_subject::ModelSubject<'a>, fsl_eval::automaton::PolicyStateError> {
    let input = match subject.package {
        SubjectPackage::Source { package, read } => {
            let mut input = fsl_eval::simulation::model::ModelCheckInput::source(package);
            input.source_read = read;
            input
        }
        SubjectPackage::Package(owner) => owner.input(),
    };
    let mut proof_bounds = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut proof_bounds, subject.proof_bounds.len(), exec)?;
    for bound in &subject.proof_bounds {
        proof_bounds.push(bound.checked_copy(exec.bounds(), exec.builder())?);
    }
    Ok(fsl_eval::model_subject::ModelSubject {
        simulation: fsl_eval::simulation::model::ModelSimulationRequest {
            input,
            packages: subject.binding.packages,
            snapshots: subject.binding.snapshots,
            initial: subject.binding.initial.clone(),
            universes: subject.binding.universes.clone(),
            limits: subject.limits,
        },
        proof_bounds,
    })
}

/// One cvc5 temporal SMT outcome, bound to its request and optional FR-314
/// certificate settlement. The common writer applies its Z3 run exactly once.
#[derive(Debug)]
pub struct TemporalSmtOutcomeEvidence {
    request_index: RequestIndex,
    backend: BackendId,
    claim: OccurrenceKey,
    subject: SubjectIdentity,
    item_kind: ItemKind,
    temporal_clock_selections: Vec<fsl_package_base::TemporalClockSelection>,
    smt_encoding: fsl_replay::SmtEncodingLimits,
    value: TemporalSmtEvidenceValue,
    cross_check_runs: Vec<CrossCheckRun>,
    provider_binding: Option<Arc<()>>,
    legacy_temporal_prepared: bool,
}

/// A stop while copying the subject, or the later certificate settlement.
#[derive(Debug, thiserror::Error)]
pub enum TemporalSmtEvidenceError {
    /// The backend used a different proof basis from the linked selection.
    #[error("the temporal proof did not answer its selected basis")]
    BasisMismatch,
    /// Subject identity preparation stopped under the route's live context.
    #[error(transparent)]
    Subject(#[from] fsl_eval::automaton::PolicyStateError),
    /// Subject identity encoding stopped under the route's bounds or storage.
    #[error("subject identity encoding stopped: {0:?}")]
    Identity(filament_exact::Stop),
    /// Certificate settlement refused or stopped.
    #[error(transparent)]
    Settlement(#[from] fsl_replay::ModelCheckSettlementError),
}

impl TemporalSmtOutcomeEvidence {
    pub(crate) fn needs_legacy_temporal_preparation(&self) -> bool {
        !self.legacy_temporal_prepared && self.conclusive_proof_basis().is_some()
    }

    pub(crate) fn belongs_to_provider_selection(&self, binding: &Arc<()>) -> bool {
        self.provider_binding
            .as_ref()
            .is_some_and(|origin| Arc::ptr_eq(origin, binding))
    }

    pub(crate) fn request_index(&self) -> RequestIndex {
        self.request_index
    }

    pub(crate) fn backend(&self) -> &BackendId {
        &self.backend
    }

    pub(crate) fn claim(&self) -> &OccurrenceKey {
        &self.claim
    }

    pub(crate) fn subject(&self) -> &SubjectIdentity {
        &self.subject
    }

    pub(crate) fn item_kind(&self) -> ItemKind {
        self.item_kind
    }

    pub(crate) fn temporal_clock_selections(&self) -> &[fsl_package_base::TemporalClockSelection] {
        &self.temporal_clock_selections
    }

    pub(crate) fn smt_encoding(&self) -> &fsl_replay::SmtEncodingLimits {
        &self.smt_encoding
    }

    pub(crate) fn non_proof_status(&self) -> Option<SolverStatus> {
        match &self.value {
            TemporalSmtEvidenceValue::Proof { .. } => None,
            TemporalSmtEvidenceValue::NonProof(status) => Some(*status),
        }
    }

    pub(crate) fn conclusive_proof_basis(&self) -> Option<fsl_replay::SmtProofBasis> {
        match &self.value {
            TemporalSmtEvidenceValue::Proof { basis, settlement }
                if matches!(
                    settlement.value().native_value(),
                    fsl_replay::TerminalValue::Proved { .. }
                ) =>
            {
                Some(*basis)
            }
            _ => None,
        }
    }

    pub(crate) fn cross_check_runs(&self) -> &[CrossCheckRun] {
        &self.cross_check_runs
    }

    #[implements("FR-290-AC-16")]
    pub(crate) fn into_settlement_and_runs(
        self,
    ) -> (Option<SmtProofSettlement>, Vec<CrossCheckRun>) {
        let settlement = match self.value {
            TemporalSmtEvidenceValue::Proof { settlement, .. } => Some(*settlement),
            TemporalSmtEvidenceValue::NonProof(_) => None,
        };
        (settlement, self.cross_check_runs)
    }
}

/// Bind one cvc5 temporal SMT outcome to its negotiated request.
///
/// `outcome` is the raw cvc5 proof outcome or its observed non-proof status.
/// FSL checks and settles proof outcomes; it maps `Unknown` and
/// `StoppedAtMemoryLimit` to `SolverInconclusive`, and leaves other non-proof
/// results to the matching AnalyzeRun record. `cross_check_runs` contains
/// zero or one Z3 run for this request.
/// The FR-621 writer interprets no run as `cross-check-absent{z3}` and applies
/// FR-290-AC-16 once to the request's terminal record.
///
/// A checker identity is present only when FSL verified a supplied certificate.
/// `output_owner` is the originating request's cumulative output allowance.
///
/// # Errors
/// Preserves the original settlement failure or certificate rejection together
/// with the request-owned output admission refusal.
#[implements("FR-290-AC-16")]
pub fn temporal_smt_outcome_evidence(
    request: &BoundSmtProofRequest<'_>,
    outcome: Result<&SmtProofOutcome, SolverStatus>,
    cross_check_runs: Vec<CrossCheckRun>,
    limits: &CertificateCheckLimits,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalSmtOutcomeEvidence, TemporalSmtEvidenceError> {
    let value = match outcome {
        Ok(outcome) => {
            if request
                .provider_binding
                .as_ref()
                .is_some_and(|(_, basis)| outcome.basis != *basis)
            {
                return Err(TemporalSmtEvidenceError::BasisMismatch);
            }
            TemporalSmtEvidenceValue::Proof {
                basis: outcome.basis,
                settlement: Box::new(fsl_replay::settle_smt_proof_with_evidence(
                    &request.certificate_request,
                    outcome,
                    None,
                    limits,
                    output_owner,
                    exec,
                )?),
            }
        }
        Err(status) => TemporalSmtEvidenceValue::NonProof(status),
    };
    Ok(TemporalSmtOutcomeEvidence {
        request_index: request.request_index,
        backend: request.backend.clone(),
        claim: request.claim.clone(),
        subject: SubjectIdentity::of(
            &certificate_model_subject(&request.certificate_request.subject, exec)?,
            exec.bounds(),
            exec.builder(),
        )
        .map_err(TemporalSmtEvidenceError::Identity)?,
        item_kind: ItemKind::Formula,
        temporal_clock_selections: request.temporal_clock_selections.clone(),
        smt_encoding: request.smt_encoding,
        value,
        cross_check_runs,
        provider_binding: request
            .provider_binding
            .as_ref()
            .map(|(binding, _)| Arc::clone(binding)),
        legacy_temporal_prepared: request.legacy_temporal_prepared,
    })
}
