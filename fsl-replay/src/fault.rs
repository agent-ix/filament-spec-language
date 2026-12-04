// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of replay's internal faults.

use filament_semantic_value::catalog::InternalFault as FaultIdentity;
use fsl_eval::temporal::LetterStop;

use crate::certificate::smt::{Halt as SmtHalt, SmtProofCheck};
use crate::execute::ReplayRefusal;
use crate::refinement::StepVerdict;
use crate::result::CauseCodecError;
use crate::spine::clause::{model_trace::ModelRun, ClauseDisposition, ClauseRunUsage};
use crate::spine::RunRefusal;

/// Builds the FSL-owned stable fault identity used by replay submodules.
pub(crate) fn identity(stage: &'static str, invariant: &'static str) -> FaultIdentity {
    FaultIdentity::new(stage, invariant)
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

/// Builds a source-free replay fault with the stable SV identity.
pub(crate) fn fault(invariant: &'static str) -> ReplayRefusal {
    ReplayRefusal::Fault(identity("replay", invariant))
}
