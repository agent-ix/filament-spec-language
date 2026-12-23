// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-125 instancing of an `on each` claim: whether the subject has an
//! initial state and the claim an instance, read from the populations only.
//! The analyze route settles an empty instance set here before any product
//! is built; the producer's own settlement (the exact adapter's `on_each`, test support)
//! reads the same instancing.

use filament_exact::{Bounds, Cancel, StorageBudget};
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;
use fsl_replay_base::proof_result::certificate_refusals::ExactProbabilityGraphError;
use ix_trace_rs::implements;

use crate::engine_kernel::instance_tuples::{parameter_instances, ParameterRequest};

/// What an `on each` claim's instances are (FR-125 "Instancing").
/// Kept separate under FR-1051; the checker derives its result independently.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OnEachInstances {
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
pub fn claim_parameters<'a, 'm>(
    system: &'a ModelSystem<'m>,
    claim: &'a filament_checked::model::probabilistic::CheckedProbabilisticClaim,
) -> Vec<ParameterRequest<'a, 'm>> {
    let over = claim.over().as_ref().map(|over| (over.0, over.1));
    let each = claim
        .activation()
        .binder()
        .zip(claim.activation().value_type());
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
pub fn instancing(
    system: &ModelSystem<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<OnEachInstances, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::NoClaimInstances;
    if !claim.activation().is_each() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    match parameter_instances(
        &[system],
        &claim_parameters(system, claim.claim()),
        bounds,
        storage,
    ) {
        Ok(_) => Ok(OnEachInstances::Some),
        Err(NoClaimInstances::NoInitialState) => Ok(OnEachInstances::NoInitialState),
        Err(NoClaimInstances::NoInstance) => Ok(OnEachInstances::NoInstance),
        Err(NoClaimInstances::NotSimulated(error)) => Err(not_simulated(error)),
    }
}

/// A population that does not expand, as the document refusal it settles.
pub fn not_simulated(error: fsl_eval::simulation::NotSimulated) -> ProbabilityDocumentError {
    if let fsl_eval::simulation::NotSimulated::Stopped(stop) = error {
        return ProbabilityDocumentError::Stopped(Box::new(stop));
    }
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
pub fn on_each_has_instance(
    system: &ModelSystem<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<OnEachInstances, ProbabilityDocumentError> {
    bounds
        .poll()
        .map_err(|stop| ProbabilityDocumentError::Kernel(Box::new(stop)))?;
    instancing(system, claim, bounds, storage)
}

/// Stop with the cancellation cause, if the run is cancelled.
pub fn poll(cancel: &Cancel) -> Result<(), ProbabilityDocumentError> {
    if let Some(cause) = cancel.tripped() {
        return Err(ProbabilityDocumentError::Cancelled(cause));
    }
    if cancel.poll() {
        if let Some(cause) = cancel.tripped() {
            return Err(ProbabilityDocumentError::Cancelled(cause));
        }
    }
    Ok(())
}
