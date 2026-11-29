// SPDX-License-Identifier: AGPL-3.0-or-later
//! Production settlement of an SMT temporal proof through FSL's FR-314 checker.

use filament_exact::Cancel;
use fsl_foundation::{BackendId, RequestIndex, source::provenance::OccurrenceKey};
use fsl_replay::{
    CertificateCheckLimits, CertificateRequest, CrossCheckRun, ModelCheckItem, SmtProofOutcome,
    SmtProofSettlement, SubjectIdentity,
};

use ix_trace_rs::implements;

use crate::analyze::ClaimItem;
use crate::analyze::ItemForm;
use fsl_route::request::ItemKind;

/// Raw terminal status of a temporal SMT solver invocation.
///
/// This FSL-owned type carries Codegen's observed status across the handoff;
/// it does not itself assert a terminal result. FSL maps `Unknown` and
/// `StoppedAtMemoryLimit` to `SolverInconclusive`, and requires a matching
/// replayed AnalyzeRun record before accepting `Sat` as a refutation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SolverStatus {
    /// The solver answered `sat`; FSL must reproduce a refutation.
    Sat,
    /// The solver answered `unsat` for one query.
    Unsat,
    /// The solver could not decide the query.
    Unknown,
    /// The selected solver executable was unavailable.
    MissingTool,
    /// The generated SMT-LIB input exceeded its byte limit.
    StoppedAtInputLimit,
    /// The solver exceeded the configured process-memory limit.
    StoppedAtMemoryLimit,
    /// The solver exceeded its wall-clock limit.
    StoppedAtWallClockLimit,
    /// Captured solver output exceeded its byte limit.
    StoppedAtOutputLimit,
    /// The process output did not contain one well-formed result.
    MalformedResponse,
    /// The process failed independently of a reached resource limit.
    ProcessFailed,
    /// Caller cancellation stopped the query before a complete response.
    Cancelled,
}

#[derive(Clone, Debug, Eq, PartialEq)]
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
    temporal_clock_selections: Vec<fsl_package::TemporalClockSelection>,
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
        if item.kind != fsl_semantics::check::Capability::TemporalSatisfaction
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
        let ModelCheckItem::Clause { clause, .. } = certificate_request.item else {
            return None;
        };
        let package = certificate_request.subject.simulation.source_package()?;
        let claim_matches = package.graph().temporal_clauses().iter().any(|node| {
            node.identity() == *item.claim.node()
                && node.claim() == item.claim.origin()
                && node.clause() == clause
        });
        if !claim_matches {
            return None;
        }
        let request_index = item.request_index;
        let claim = item.claim.clone();
        let subject = SubjectIdentity::of(&certificate_request.subject);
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

/// One cvc5 temporal SMT outcome, bound to its request and optional FR-314
/// certificate settlement. The common writer applies its Z3 run exactly once.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalSmtOutcomeEvidence {
    request_index: RequestIndex,
    backend: BackendId,
    claim: OccurrenceKey,
    subject: SubjectIdentity,
    item_kind: ItemKind,
    temporal_clock_selections: Vec<fsl_package::TemporalClockSelection>,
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

    pub(crate) fn temporal_clock_selections(&self) -> &[fsl_package::TemporalClockSelection] {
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
#[must_use]
#[implements("FR-290-AC-16")]
pub fn temporal_smt_outcome_evidence(
    request: &BoundSmtProofRequest<'_>,
    outcome: Result<&SmtProofOutcome, SolverStatus>,
    cross_check_runs: Vec<CrossCheckRun>,
    limits: &CertificateCheckLimits,
    cancel: &Cancel,
) -> TemporalSmtOutcomeEvidence {
    let value = match outcome {
        Ok(outcome) => {
            TemporalSmtEvidenceValue::Proof(Box::new(fsl_replay::settle_smt_proof_with_evidence(
                &request.certificate_request,
                outcome,
                None,
                limits,
                cancel,
            )))
        }
        Err(status) => TemporalSmtEvidenceValue::NonProof(status),
    };
    TemporalSmtOutcomeEvidence {
        request_index: request.request_index,
        backend: request.backend.clone(),
        claim: request.claim.clone(),
        subject: request.subject.clone(),
        item_kind: ItemKind::Formula,
        temporal_clock_selections: request.temporal_clock_selections.clone(),
        smt_encoding: request.smt_encoding,
        value,
        cross_check_runs,
    }
}
