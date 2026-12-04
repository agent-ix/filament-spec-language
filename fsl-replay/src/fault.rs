// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of replay's internal faults.

use filament_semantic_value::catalog::InternalFault as FaultIdentity;
use fsl_eval::temporal::LetterStop;
use fsl_foundation::diagnostic::FaultEnvelope;

use crate::certificate::smt::{Halt as SmtHalt, SmtProofCheck};
use crate::execute::ReplayRefusal;
use crate::proof_result::{PluginResultRefusal, ValueFault};
use crate::refinement::StepVerdict;
use crate::result::CauseCodecError;
use crate::spine::clause::{model_trace::ModelRun, ClauseDisposition, ClauseRunUsage};
use crate::spine::RunRefusal;

/// Builds the FSL-owned stable fault identity used by replay submodules.
pub(crate) fn identity(stage: &'static str, invariant: &'static str) -> FaultIdentity {
    FaultIdentity::new(stage, invariant)
}

/// Retains a concrete failure at an FSL boundary while keeping its stable identity.
pub(crate) fn with_source<E>(
    stage: &'static str,
    invariant: &'static str,
    source: E,
) -> FaultEnvelope
where
    E: std::error::Error + Send + Sync + 'static,
{
    FaultEnvelope::with_source(identity(stage, invariant), source)
}

/// Builds a refinement handoff invariant fault in replay's shared fault path.
pub(crate) fn refinement_handoff_fault(invariant: &'static str) -> FaultEnvelope {
    FaultEnvelope::new(identity("refinement-smt-handoff", invariant))
}

/// Retains the concrete parser failure for a malformed refinement handoff.
pub(crate) fn malformed_refinement_handoff<E>(source: E) -> FaultEnvelope
where
    E: std::error::Error + Send + Sync + 'static,
{
    with_source("refinement-smt-handoff", "malformed-input", source)
}

/// Builds a temporal letter fault with its stage identity.
pub(crate) fn letter(stage: &'static str, invariant: &'static str) -> LetterStop {
    LetterStop::Fault(identity(stage, invariant))
}

/// Builds a boxed spine refusal with its stage identity.
pub(crate) fn run(stage: &'static str, invariant: &'static str) -> Box<RunRefusal> {
    Box::new(RunRefusal::Fault(identity(stage, invariant)))
}

/// Builds a contract-check fault.
pub(crate) fn contract(invariant: &'static str) -> FaultIdentity {
    identity("contract-check", invariant)
}

/// Builds a fault for a trace-subject temporal letter.
pub(crate) fn trace_subject(invariant: &'static str) -> LetterStop {
    letter("FR-330.trace-subject", invariant)
}

/// Builds a temporal spine refusal.
pub(crate) fn temporal_run(invariant: &'static str) -> Box<RunRefusal> {
    run("temporal", invariant)
}

/// Builds a call spine refusal.
pub(crate) fn call_run(invariant: &'static str) -> Box<RunRefusal> {
    run("call", invariant)
}

/// Builds the model-clause run for a replay invariant failure.
pub(crate) fn model_trace(invariant: &'static str) -> ModelRun {
    ModelRun {
        disposition: ClauseDisposition::EvaluateFault(identity("temporal", invariant)),
        usage: ClauseRunUsage::default(),
        decisive: None,
        counterexample: None,
    }
}

/// Builds a refinement-step fault.
pub(crate) fn refinement_step(invariant: &'static str) -> StepVerdict {
    StepVerdict::Fault(identity("refinement-step", invariant))
}

/// Builds an SMT proof-check fault.
pub(crate) fn smt_proof(invariant: &'static str) -> SmtHalt {
    SmtHalt::Check(SmtProofCheck::Fault(identity("smt-proof-check", invariant)))
}

/// Builds a malformed cause-codec refusal.
pub(crate) fn malformed_cause(detail: &'static str) -> CauseCodecError {
    CauseCodecError::Shape(detail)
}

/// Builds a malformed evidence-ledger refusal.
pub(crate) fn malformed_evidence_ledger(
    reason: impl Into<String>,
) -> crate::spine::clause::EvidenceLedgerReadError {
    crate::spine::clause::EvidenceLedgerReadError {
        reason: reason.into(),
    }
}

/// Builds a clause-state internal fault.
pub(crate) fn clause_state(invariant: &'static str) -> crate::spine::clause::ClauseRefusal {
    crate::spine::clause::ClauseRefusal::Fault(identity("clause-state", invariant))
}

/// Builds a malformed plugin-value refusal with its domain-specific class.
pub(crate) fn malformed_plugin_value(kind_ok: bool, pointer: String) -> PluginResultRefusal {
    PluginResultRefusal::Malformed {
        pointer,
        cause: if kind_ok {
            ValueFault::InvalidValue
        } else {
            ValueFault::WrongValueKind
        },
    }
}

/// Builds an exact probability-certificate malformed-member rejection.
pub(crate) fn malformed_probability_certificate(
    member: &'static str,
) -> crate::probability_certificate::ExactProbabilityCertificateCheck {
    use crate::probability_certificate::{
        ProbabilityCertificateLocus, ProbabilityCertificateRejection, ProbabilityCertificateRule,
    };

    crate::probability_certificate::ExactProbabilityCertificateCheck::Rejected(
        ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::Malformed,
            at: ProbabilityCertificateLocus::Member(member),
        },
    )
}

/// Builds the malformed probability-document refusal.
pub(crate) fn malformed_probability_document(
) -> crate::probability_certificate::ProbabilityDocumentError {
    crate::probability_certificate::ProbabilityDocumentError::Malformed
}

/// Builds a malformed probability-document member refusal.
pub(crate) fn malformed_probability_document_member(
    member: &'static str,
) -> crate::probability_certificate::ProbabilityDocumentError {
    crate::probability_certificate::ProbabilityDocumentError::MalformedMember(member)
}

/// Builds a malformed native-result refusal while retaining its parser source.
pub(crate) fn malformed_native_run<T>(
    error: serde_path_to_error::Error<serde_json::Error>,
    path: &str,
    parents: &[(T, &'static str)],
) -> crate::spine::NativeRunReadError {
    let suffix = error.path().to_string();
    let mut member = path.to_owned();
    for (_, segment) in parents {
        member.push_str(segment);
    }
    if suffix != "." {
        if !suffix.starts_with('[') {
            member.push('.');
        }
        member.push_str(&suffix);
    }
    crate::spine::NativeRunReadError::MalformedMember {
        member,
        source: error.into_inner(),
    }
}

/// Builds a source-free replay fault with the stable SV identity.
pub(crate) fn fault(invariant: &'static str) -> ReplayRefusal {
    ReplayRefusal::Fault(identity("replay", invariant))
}
