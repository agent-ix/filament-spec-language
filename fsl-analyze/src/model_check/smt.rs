// SPDX-License-Identifier: AGPL-3.0-or-later
//! Production settlement of an SMT temporal proof through FSL's FR-314 checker.

use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{BackendId, RequestIndex};
pub use fsl_replay::SolverStatus;
use fsl_replay::{
    CertificateCheckLimits, CertificateRequest, CheckedSubject, CrossCheckRun, SmtProofOutcome,
    SmtProofSettlement, SubjectIdentity, SubjectPackage,
};

use ix_trace_rs::implements;

use crate::analyze::ClaimItem;
use crate::analyze::ItemForm;
use fsl_route::request::ItemKind;

#[derive(Debug)]
enum TemporalSmtEvidenceValue {
    Proof(Box<SmtProofSettlement>),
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
    ) -> Option<Self> {
        if item.kind != filament_checked::model::capability::Capability::TemporalSatisfaction
            || item.backend.as_ref() != Some(&backend)
        {
            return None;
        }
        let Some(ItemForm::Temporal(temporal)) = &item.form else {
            return None;
        };
        if temporal.item_kind != ItemKind::Formula {
            return None;
        }
        let fsl_replay::CheckItem::Clause { claim } = certificate_request.item else {
            return None;
        };
        let fsl_replay::SubjectPackage::Source { package, .. } =
            certificate_request.subject.package
        else {
            return None;
        };
        let claim_matches = *claim == item.claim
            && package
                .graph()
                .temporal_clauses()
                .iter()
                .any(|node| fsl_replay::node_occurrence(node) == item.claim);
        if !claim_matches {
            return None;
        }
        let request_index = item.request_index;
        let claim = item.claim.clone();
        let subject = SubjectIdentity::of(&certificate_model_subject(&certificate_request.subject));
        Some(Self {
            request_index,
            backend,
            claim,
            subject,
            temporal_clock_selections: certificate_request.temporal_clock_selections.to_vec(),
            smt_encoding: certificate_request.smt_encoding,
            certificate_request,
        })
    }

    /// The exact request CG must use for its temporal SMT run.
    #[must_use]
    pub fn certificate_request(&self) -> &CertificateRequest<'a> {
        &self.certificate_request
    }
}

/// The model subject a certificate request's `subject` stands for, as the
/// producer reads it to bind and join the request item (FR-336-AC-6, FSpec
/// FR-368): the model input of the package it names, with its binding,
/// limits and proof bounds. Producer code: the checker reads its own.
pub(crate) fn certificate_model_subject<'a>(
    subject: &CheckedSubject<'a>,
) -> fsl_eval::model_subject::ModelSubject<'a> {
    let input = match subject.package {
        SubjectPackage::Source { package, read } => {
            let mut input = fsl_eval::simulation::model::ModelCheckInput::source(package);
            input.source_read = read;
            input
        }
        SubjectPackage::Package(owner) => owner.input(),
    };
    fsl_eval::model_subject::ModelSubject {
        simulation: fsl_eval::simulation::model::ModelSimulationRequest {
            input,
            packages: subject.binding.packages,
            normalization: subject.limits.normalization,
            snapshots: subject.binding.snapshots,
            initial: subject.binding.initial.clone(),
            universes: subject.binding.universes.clone(),
            observation: subject.limits.observation,
            expansion: subject.limits.expansion,
            meter: subject.limits.meter,
            emit: subject.limits.emit,
        },
        proof_bounds: subject.proof_bounds.clone(),
    }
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
}

impl TemporalSmtOutcomeEvidence {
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

    pub(crate) fn settlement(&self) -> Option<&SmtProofSettlement> {
        match &self.value {
            TemporalSmtEvidenceValue::Proof(settlement) => Some(&**settlement),
            TemporalSmtEvidenceValue::NonProof(_) => None,
        }
    }

    pub(crate) fn non_proof_status(&self) -> Option<SolverStatus> {
        match &self.value {
            TemporalSmtEvidenceValue::Proof(_) => None,
            TemporalSmtEvidenceValue::NonProof(status) => Some(*status),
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
            TemporalSmtEvidenceValue::Proof(settlement) => Some(*settlement),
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
#[must_use]
#[implements("FR-290-AC-16")]
pub fn temporal_smt_outcome_evidence(
    request: &BoundSmtProofRequest<'_>,
    outcome: Result<&SmtProofOutcome, SolverStatus>,
    cross_check_runs: Vec<CrossCheckRun>,
    limits: &CertificateCheckLimits,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &Cancel,
) -> Result<TemporalSmtOutcomeEvidence, fsl_replay::ModelCheckSettlementError> {
    let value = match outcome {
        Ok(outcome) => {
            TemporalSmtEvidenceValue::Proof(Box::new(fsl_replay::settle_smt_proof_with_evidence(
                &request.certificate_request,
                outcome,
                None,
                limits,
                output_owner,
                cancel,
            )?))
        }
        Err(status) => TemporalSmtEvidenceValue::NonProof(status),
    };
    Ok(TemporalSmtOutcomeEvidence {
        request_index: request.request_index,
        backend: request.backend.clone(),
        claim: request.claim.clone(),
        subject: request.subject.clone(),
        item_kind: ItemKind::Formula,
        temporal_clock_selections: request.temporal_clock_selections.clone(),
        smt_encoding: request.smt_encoding,
        value,
        cross_check_runs,
    })
}
