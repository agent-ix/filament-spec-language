// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-357: the scalar-parity arms of the replay facade -- the claim, outcome
//! and result types both arms share, and the operator-level entry
//! `replay_operator_parity`. The function-level entry,
//! [`crate::execute::replay_value_parity`], is in `execute`.
//!
//! A scalar claim says the generated code agrees with FSL's exact
//! semantics: the generated outcome equals the exact one. It is a claim
//! about the lowering, never a property of a spec, so no arm settles
//! `Refuted`: that stays with a `Boolean` predicate that is false at its
//! bindings ([`crate::execute::replay`]).

use ix_trace_rs::implements;
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::Code;
use filament_exact::{Incomplete, Outcome, Refusal, Value};
pub use fsl_replay_base::proof_result::scalar_agreement::*;

#[implements("FR-357-AC-10")]
pub(crate) fn scalar_agreement(claim: ScalarClaim, outcome: ScalarOutcome) -> Result<ScalarAgreement, ScalarOutcome> {
    ScalarAgreement::compare(claim, outcome)
}


/// An operand outside the range it was drawn from, refused before any
/// evaluation (`invalid_runtime_input`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OperandRefusal {
    /// The operand's position: 0 for the first, 1 for the second.
    pub index: usize,
}

impl OperandRefusal {
    /// The catalog code of this refusal.
    pub fn code(&self) -> Code {
        Code::InvalidRuntimeInput
    }
}

/// A generated-artifact fault: the native run stopped before it produced
/// an outcome to compare.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GeneratedFault {
    /// The native run stopped at a limit.
    Incomplete,
    /// The native run failed.
    ExecutionFault,
}


/// An exact scalar evaluation: its outcome, or the limit it reached.
pub(crate) enum Evaluated {
    Outcome(ScalarOutcome),
    Incomplete(Box<Incomplete>),
}

/// The scalar outcome of a kernel outcome. A broken checked invariant is a
/// fault.
#[deny(clippy::wildcard_enum_match_arm)]
pub(crate) fn evaluated(outcome: Outcome<Value>) -> Result<Evaluated, InternalFault> {
    Ok(match outcome {
        Outcome::Completed(value) => Evaluated::Outcome(ScalarOutcome::Value(Box::new(value))),
        Outcome::Undefined(_) => Evaluated::Outcome(ScalarOutcome::Undefined),
        Outcome::Refused(refusal) => match refusal {
            Refusal::DecimalOutOfDomain { .. }
            | Refusal::DivisionOutOfDomain { .. }
            | Refusal::ModuloOutOfDomain { .. }
            | Refusal::TextLengthOutOfDomain { .. }
            | Refusal::IntegerOutOfDomain { .. }
            | Refusal::RationalOutOfDomain { .. }
            | Refusal::BoundedQuantityOutOfDomain { .. }
            | Refusal::IeeeRationalOutOfDomain { .. }
            | Refusal::CardinalityOutOfBound { .. } => {
                Evaluated::Outcome(ScalarOutcome::OutOfRange)
            }
            Refusal::InexactDecimal { .. }
            | Refusal::InexactConversion { .. }
            | Refusal::IeeeNotExact { .. }
            | Refusal::IeeeNanPayloadNotRepresentable { .. }
            | Refusal::ForeignReference { .. } => Evaluated::Outcome(ScalarOutcome::OtherRefusal),
            Refusal::CheckedInvariant { cause } => {
                return Err(InternalFault::from_kernel(
                    "replay",
                    "scalar-evaluation-keeps-its-checked-invariants",
                    cause,
                ))
            }
        },
        Outcome::Incomplete(incomplete) => Evaluated::Incomplete(Box::new(incomplete)),
    })
}


#[cfg(test)]
mod terminal_record_tests;
