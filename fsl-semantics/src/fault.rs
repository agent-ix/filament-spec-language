// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared construction of semantic-core faults.

use filament_semantic_value::{catalog::InternalFault, location::ExpressionLocation};

use crate::check::type_form::{TypeFormError, TypeFormFault};
use crate::check::{AssemblyCause, AssemblyError, SourceObjectFault};
use crate::check::{CheckCause, KeyFault, SemanticCheckRefusal};
use fsl_forms::TypeForm;
use fsl_foundation::diagnostic::StageFailure;

/// Builds the shared in-memory fault identity for a stage and invariant.
pub(crate) fn internal(stage: &'static str, invariant: &'static str) -> InternalFault {
    InternalFault::new(stage, invariant)
}

/// Builds a located probabilistic-check fault.
pub(crate) fn probabilistic_model(
    location: ExpressionLocation,
    invariant: &'static str,
) -> SemanticCheckRefusal {
    semantic_key(&location, KeyFault::StageFault(internal("S3", invariant)))
}

/// Builds the synthetic protocol-clause fault row.
pub(crate) fn protocol_clause_graph(
    invariant: &'static str,
) -> Vec<(fsl_foundation::Span, SemanticCheckRefusal)> {
    vec![(
        fsl_foundation::Span { start: 0, end: 0 },
        SemanticCheckRefusal {
            location: ExpressionLocation::root(
                filament_semantic_value::location::ExpressionOwner::Expression,
            ),
            cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                internal("check.protocol", invariant),
            )))),
        },
    )]
}

/// Builds the source object's assembly error at its declaration span.
pub(crate) fn source_object(fault: SourceObjectFault, span: fsl_foundation::Span) -> AssemblyError {
    AssemblyError {
        cause: AssemblyCause::SourceObject(fault),
        span,
    }
}

/// Attaches a typed fault to its source type form.
pub(crate) fn type_form(form: &TypeForm, fault: TypeFormFault) -> TypeFormError {
    TypeFormError {
        fault,
        span: form.span,
    }
}

/// Builds the malformed type-form fault.
pub(crate) fn malformed_type_form(form: &TypeForm) -> TypeFormError {
    type_form(form, TypeFormFault::Malformed)
}

/// Builds a stage failure with the stable internal-fault identity.
pub(crate) fn stage_failure(
    stage: &'static str,
    invariant: &'static str,
) -> StageFailure<SemanticCheckRefusal> {
    StageFailure::Fault(internal(stage, invariant))
}

/// Builds the temporal-clause check stage fault.
pub(crate) fn temporal_clause(invariant: &'static str) -> StageFailure<SemanticCheckRefusal> {
    stage_failure("check.temporal", invariant)
}

/// Builds the hyper-clause check stage fault.
pub(crate) fn hyper_clause(invariant: &'static str) -> StageFailure<SemanticCheckRefusal> {
    stage_failure("check.hyper", invariant)
}

/// Builds the observation-admission fault.
pub(crate) fn observation_admission(
    invariant: &'static str,
) -> crate::model::observation::AdmissionFailure {
    crate::model::observation::AdmissionFailure::Fault(internal("observation-admission", invariant))
}

/// Builds a located S3 stage fault.
pub(crate) fn semantic_stage(
    location: &ExpressionLocation,
    invariant: &'static str,
) -> SemanticCheckRefusal {
    semantic_key(location, KeyFault::StageFault(internal("S3", invariant)))
}

/// Builds a located semantic-keying fault.
pub(crate) fn semantic_key(location: &ExpressionLocation, fault: KeyFault) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(CheckCause::InternalFault(Box::new(fault))),
    }
}

/// The state-model checker lost a checked result shape.
pub(crate) fn state_model(location: &ExpressionLocation) -> SemanticCheckRefusal {
    semantic_stage(location, "state-model-check-result-shape")
}

/// Builds a fault in clock-path normalization.
pub(crate) fn clock_path(invariant: &'static str) -> InternalFault {
    internal("clock-path-normalization", invariant)
}

/// Builds a fault in clock-declaration normalization.
pub(crate) fn clock_declaration(invariant: &'static str) -> InternalFault {
    internal("clock-declaration-normalization", invariant)
}
