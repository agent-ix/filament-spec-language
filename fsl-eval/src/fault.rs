// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of evaluator fault identities and refusals.

use filament_semantic_value::catalog::InternalFault;

/// Builds one stable internal-fault identity.
pub(crate) fn identity(stage: &'static str, invariant: &'static str) -> InternalFault {
    InternalFault::new(stage, invariant)
}

/// Builds a call failure carrying the stable internal-fault identity.
pub(crate) fn call_failure(
    stage: &'static str,
    invariant: &'static str,
) -> filament_eval::CallFailure {
    filament_eval::CallFailure::Fault(identity(stage, invariant))
}

/// Builds a temporal letter fault.
pub(crate) fn letter_stop(
    stage: &'static str,
    invariant: &'static str,
) -> crate::temporal::LetterStop {
    crate::temporal::LetterStop::Fault(identity(stage, invariant))
}

/// Builds the temporal scan planner's stable fault.
pub(crate) fn temporal_plan(invariant: &'static str) -> InternalFault {
    identity("eval.temporal", invariant)
}

/// Builds an SMT-encoding refusal carrying the stable invariant name.
pub(crate) fn smt_refusal(invariant: &'static str) -> crate::smt::SmtEncodingRefusal {
    crate::smt::SmtEncodingRefusal::fault(invariant)
}

/// Builds a simulation atom stop carrying the stable internal-fault identity.
pub(crate) fn atom_stop(
    stage: &'static str,
    invariant: &'static str,
) -> crate::model_subject::AtomStop {
    crate::model_subject::AtomStop::Fault(identity(stage, invariant))
}

/// Builds a fault for temporal evidence evaluation.
pub(crate) fn temporal_evidence(invariant: &'static str) -> filament_eval::CallFailure {
    call_failure("temporal.evidence", invariant)
}

/// Builds an admission fault for model simulation.
pub(crate) fn admission_failure(
    invariant: &'static str,
) -> fsl_semantics::model::observation::AdmissionFailure {
    fsl_semantics::model::observation::AdmissionFailure::Fault(identity(
        "model-simulation",
        invariant,
    ))
}

/// Builds the stable malformed-record refusal for contract-state restoration.
pub(crate) fn malformed_contract_state() -> crate::simulation::model::ModelRestoreError {
    crate::simulation::model::ModelRestoreError::Malformed("contract state record")
}

/// Builds the parser's unchanged malformed-number outcome.
pub(crate) fn malformed_number() -> filament_semantic_value::stop::Stop {
    filament_semantic_value::stop::Stop::Undefined(filament_exact::Undefined::MalformedNumber)
}
