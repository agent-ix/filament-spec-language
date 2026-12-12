// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a step check gave an edge it did not pass, as a certificate rejection
//! locus holds and writes it. `certificate::simulation` reads a step verdict
//! into a [`FailedStep`].

use filament_exact::LimitKind;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::temporal::UndefinedCause;
use ix_trace_rs::implements;
use serde::{Serialize, Serializer};

use crate::model_check::counterexample::{RefinementFailure, StepRejection};
use crate::model_check::counterexample::{UndefinedEvaluation, UndefinedLocus};
use crate::proof_result::refinement_values::Undetermined;
use crate::result::terminal_data::ModelCheckLimit;

/// The limit an incomplete evaluation ran out of.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IncompleteLimit {
    /// The evaluation meter's work units.
    EvaluationMeter,
    /// Another counter of the evaluation's scalar limits.
    Counter(LimitKind),
}

impl IncompleteLimit {
    /// The limit's FR-126 spelling; another counter keeps its member name.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::EvaluationMeter => ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::WorkUnits,
            }
            .as_str(),
            Self::Counter(kind) => kind.as_str(),
        }
    }
}

/// The evaluation outcome that left a read undetermined (FR-149 Outputs).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EvaluationOutcome {
    /// A row or contract was refused, or could not be decided.
    Refused,
    /// An evaluation ran out of a limit.
    Incomplete(IncompleteLimit),
}

/// What `check_step` gave an edge it did not pass: FR-149's locus
/// `verdict` for `StepFails`.
#[derive(Debug)]
pub enum FailedStep {
    /// The refinement does not hold at the edge.
    Fails(RefinementFailure),
    /// This concrete transition has no matching abstract transition.
    NoAbstractMatch {
        /// The concrete successor position.
        position: u64,
        /// The exact concrete transition left unmatched.
        transition: ModelTransition,
    },
    /// A mapping row or step-row argument evaluated undefined.
    Undefined(Box<UndefinedEvaluation>),
    /// The check could not decide.
    Undetermined(UndeterminedStep),
}

/// An `Undetermined` verdict with the evaluation outcome that caused it. The
/// checker derives the outcome from the cause, so the pair is always one it
/// can produce.
#[derive(Debug)]
pub struct UndeterminedStep {
    cause: Undetermined,
    evaluation: EvaluationOutcome,
}

impl UndeterminedStep {
    /// FR-141's cause.
    pub fn cause(&self) -> &Undetermined {
        &self.cause
    }

    /// The evaluation outcome that caused it.
    pub fn evaluation(&self) -> EvaluationOutcome {
        self.evaluation
    }
}

/// Internal operations on [`UndeterminedStep`] used by higher replay layers.
#[doc(hidden)]
pub trait UndeterminedStepExt: Sized {
    /// The step of `cause` with the `evaluation` its caller read from it.
    fn from_parts(cause: Undetermined, evaluation: EvaluationOutcome) -> Self;
}

impl UndeterminedStepExt for UndeterminedStep {
    fn from_parts(cause: Undetermined, evaluation: EvaluationOutcome) -> Self {
        Self { cause, evaluation }
    }
}

impl FailedStep {
    /// The verdict as the locus writes it (FR-149 "Wire form").
    #[implements("FR-149-AC-8")]
    fn wire(&self) -> Result<serde_json::Value, VerdictWireError> {
        use serde_json::json;
        let decimal = |value: u64| value.to_string();
        Ok(match self {
            Self::Fails(RefinementFailure::InitialNotAbstract { initial }) => {
                json!({"kind": "InitialNotAbstract", "initial": initial.to_string()})
            }
            Self::Fails(RefinementFailure::StutterChanged { position }) => {
                json!({"kind": "StutterChanged", "position": decimal(*position)})
            }
            Self::Fails(RefinementFailure::AbstractStepRejected {
                position,
                transition,
                cause,
            }) => json!({
                "kind": "AbstractStepRejected",
                "position": decimal(*position),
                "transition": transition_wire(transition)?,
                "cause": match cause {
                    StepRejection::Precondition { clause } => {
                        json!({"kind": "Precondition", "clause": clause})
                    }
                    StepRejection::Frame { code } => {
                        json!({"kind": "Frame", "code": code.to_string()})
                    }
                    StepRejection::Postcondition => json!({"kind": "Postcondition"}),
                },
            }),
            Self::Fails(RefinementFailure::NoAbstractMatch { .. }) => {
                return Err(VerdictWireError::UnmatchedStep);
            }
            Self::NoAbstractMatch {
                position,
                transition,
            } => json!({
                "kind": "NoAbstractMatch",
                "position": decimal(*position),
                "transition": transition_wire(transition)?,
            }),
            Self::Fails(RefinementFailure::AbstractClockGuard {
                position,
                operation,
            }) => json!({
                "kind": "AbstractClockGuard",
                "position": decimal(*position),
                "operation": operation,
            }),
            Self::Fails(RefinementFailure::AbstractTimeInvariant { position, model }) => json!({
                "kind": "AbstractTimeInvariant",
                "position": decimal(*position),
                "model": model,
            }),
            // `check_step` never returns this form; the engine writes it.
            Self::Fails(RefinementFailure::Undefined { position, .. }) => {
                json!({"kind": "Undefined", "position": decimal(*position)})
            }
            Self::Fails(RefinementFailure::UndefinedContract { position, .. }) => {
                json!({"kind": "UndefinedContract", "position": decimal(*position)})
            }
            // The liveness half has no certificate, so no step check writes
            // these.
            Self::Fails(
                RefinementFailure::Divergence { .. }
                | RefinementFailure::AbstractUnfair { .. }
                | RefinementFailure::HiddenUnfair { .. }
                | RefinementFailure::RefusalNotPermitted { .. }
                | RefinementFailure::TerminalSuccessMismatch { .. },
            ) => return Err(VerdictWireError::NotSafetyKind),
            Self::Undefined(evaluation) => json!({
                "kind": "UndefinedEvaluation",
                "where": {
                    "position": decimal(evaluation.site.position),
                    "state_key": crate::shared_wire::StateLocus::from(&evaluation.site.state_key),
                    "locus": locus_kind(&evaluation.site.locus)?,
                },
                "cause": undefined_cause_kind(&evaluation.cause),
            }),
            Self::Undetermined(UndeterminedStep { cause, evaluation }) => json!({
                "kind": "Undetermined",
                "cause": match cause {
                    Undetermined::Mapping(_) => "MappingUndetermined",
                    Undetermined::UndecidedSuccessor => "UndecidedSuccessor",
                    Undetermined::ProtocolAssumptionNotEstablished(_) => {
                        "ProtocolAssumptionNotEstablished"
                    }
                },
                "evaluation": match evaluation {
                    EvaluationOutcome::Refused => json!({"outcome": "refused"}),
                    EvaluationOutcome::Incomplete(limit) => {
                        json!({"outcome": "incomplete", "limit": limit.as_str()})
                    }
                },
            }),
        })
    }
}

/// Why a refinement verdict has no wire form.
#[derive(Debug, thiserror::Error)]
pub(crate) enum VerdictWireError {
    /// An unmatched abstract step carries no concrete transition.
    #[error("an unmatched abstract step must name its concrete transition")]
    UnmatchedStep,
    /// A step check failed with a kind other than a safety kind.
    #[error("a step check fails with a safety kind")]
    NotSafetyKind,
    /// A probabilistic locus in a refinement verdict.
    #[error("fraction-value belongs to probabilistic evidence")]
    FractionValueLocus,
    /// The transition identity does not spell.
    #[error("{0}")]
    Transition(crate::shared_wire::TaskSourceTransitionWireError),
}

impl Serialize for FailedStep {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.wire()
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}

/// FSpec FR-364's encoding of a transition identity, written as FR-120 writes
/// every transition.
#[implements("FR-120-AC-40")]
fn transition_wire(transition: &ModelTransition) -> Result<serde_json::Value, VerdictWireError> {
    crate::shared_wire::task_source_transition_wire(transition)
        .map_err(VerdictWireError::Transition)
}

/// The kind of expression an undefined evaluation names.
fn locus_kind(locus: &UndefinedLocus) -> Result<&'static str, VerdictWireError> {
    Ok(match locus {
        UndefinedLocus::FractionValue => {
            return Err(VerdictWireError::FractionValueLocus);
        }
        UndefinedLocus::Atom(_) => "atom",
        UndefinedLocus::Activation => "activation",
        UndefinedLocus::Capture(_) => "capture",
        UndefinedLocus::Contract(_) => "contract",
        UndefinedLocus::Terminal(_) => "terminal",
        UndefinedLocus::Constraint(_) => "constraint",
        UndefinedLocus::Invariant(_) => "invariant",
        UndefinedLocus::Protocol(_) => "protocol",
        UndefinedLocus::Mapping(_) => "mapping",
        UndefinedLocus::ClaimPredicate(_) => "claim-predicate",
    })
}

/// The kind of the undefined value's cause.
fn undefined_cause_kind(cause: &UndefinedCause) -> &'static str {
    match cause {
        UndefinedCause::Kernel(_) => "kernel",
        UndefinedCause::Family(_) => "family",
        UndefinedCause::InsufficientData(_) => "insufficient-data",
    }
}

#[cfg(test)]
mod written_verdict_tests {
    use super::{locus_kind, FailedStep, VerdictWireError};
    use crate::model_check::counterexample::UndefinedLocus;
    use filament_semantic_value::model_transition::ModelTransition;
    use ix_trace_rs::trace;

    /// FR-120-AC-40: a simulation certificate's verdict writes its transition's
    /// `operation` as every writer does.
    #[trace("TC-471", "FR-120-AC-40")]
    #[test]
    fn a_verdict_transition_writes_a_name_identity_as_the_name() {
        let object = r#"{"node":"ix://a/b/C/d","package":"a/b"}"#;
        for (identity, written) in [(r#""tick""#, "tick"), (object, "ix://a/b/C/d")] {
            let verdict = FailedStep::NoAbstractMatch {
                position: 0,
                transition: ModelTransition::new(
                    identity.to_owned(),
                    None,
                    Vec::new(),
                    filament_canonical::Limits::new(u64::MAX),
                )
                .expect("a canonical transition"),
            };
            let wire = serde_json::to_value(&verdict).expect("a verdict spells");
            assert_eq!(wire["transition"]["operation"], written, "{identity}");
        }
    }

    /// FR-149-AC-8: a probabilistic locus has no refinement wire form.
    #[trace("FR-149-AC-8")]
    #[test]
    fn a_fraction_value_locus_is_the_typed_wire_refusal() {
        assert!(matches!(
            locus_kind(&UndefinedLocus::FractionValue),
            Err(VerdictWireError::FractionValueLocus)
        ));
    }
}
