// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-125 instancing of an `on each` claim: whether the subject has an
//! initial state and the claim an instance, read from the populations only.
//! The analyze route settles an empty instance set here before any product
//! is built; the producer's own settlement (`super::on_each`, test support)
//! reads the same instancing.

use filament_exact::Cancel;
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::{ExactProbabilityGraphError, ProbabilityDocumentError};
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::ClaimActivation;
use ix_trace_rs::implements;

use super::model_graph::poll;
use crate::model_check::{parameter_instances, ParameterRequest};

/// What an `on each` claim's instances are (FR-125 "Instancing").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OnEachInstances {
    /// The subject has an initial state and the claim has an instance.
    Some,
    /// The subject has no initial state.
    NoInitialState,
    /// The subject has an initial state and the claim no instance.
    NoInstance,
}

/// The object types `claim` ranges over, its `over` parameter then its
/// `on each` binder, as FR-125's ordering reads them (`parameter_instances`).
/// S3 admits only object types in both places.
pub(super) fn claim_parameters<'a, 'm>(
    system: &'a ModelSystem<'m>,
    claim: &'a CheckedProbabilisticClaim,
) -> Vec<ParameterRequest<'a, 'm>> {
    let over = claim
        .over()
        .as_ref()
        .map(|over| (over.name.as_str(), &over.value_type));
    let each = match &claim.activation() {
        ClaimActivation::Each {
            binder, value_type, ..
        } => Some((binder.as_str(), &**value_type)),
        _ => None,
    };
    over.into_iter()
        .chain(each)
        .filter_map(|(name, value_type)| match value_type {
            filament_exact::ValueType::Reference(object) => Some(ParameterRequest {
                name,
                object,
                system,
            }),
            _ => None,
        })
        .collect()
}

/// The producer's own FR-125 instancing reading of an `on each` claim, over
/// its `over` type and its activation type together. Only the populations
/// are read.
pub(super) fn instancing(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
) -> Result<OnEachInstances, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::NoClaimInstances;
    if !claim.activation().is_each() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    match parameter_instances(&[system], &claim_parameters(system, claim)) {
        Ok(_) => Ok(OnEachInstances::Some),
        Err(NoClaimInstances::NoInitialState) => Ok(OnEachInstances::NoInitialState),
        Err(NoClaimInstances::NoInstance) => Ok(OnEachInstances::NoInstance),
        Err(NoClaimInstances::NotSimulated(error)) => Err(not_simulated(error)),
    }
}

/// A population that does not expand, as the document refusal it settles.
pub(super) fn not_simulated(error: fsl_eval::simulation::NotSimulated) -> ProbabilityDocumentError {
    ProbabilityDocumentError::from(match error {
        fsl_eval::simulation::NotSimulated::RequiresBound(_) => {
            ExactProbabilityGraphError::RequiresBound
        }
        fsl_eval::simulation::NotSimulated::Extent(
            fsl_semantics::family::ClassifyFailure::Limit(_),
        ) => ExactProbabilityGraphError::ExtentLimit,
        fsl_eval::simulation::NotSimulated::ConflictingIdentity(_) => {
            ExactProbabilityGraphError::ConflictingIdentity
        }
        _ => ExactProbabilityGraphError::ExpansionRefused,
    })
}

/// What the `on each` claim's instances over `system` are: no initial state,
/// then no `over` instance or no object of the activation's type, settle
/// first (FR-125 "Instancing", FR-875 "Instances"). Only the populations are
/// read, so an empty instance set settles whatever the claim's form or
/// evidence kind.
///
/// # Errors
/// A claim whose activation is not `on each`, a population that has no
/// universe or does not expand, or the cancellation cause.
#[implements("FR-875-AC-1")]
pub(crate) fn on_each_has_instance(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    cancel: &Cancel,
) -> Result<OnEachInstances, ProbabilityDocumentError> {
    poll(cancel)?;
    instancing(system, claim)
}
