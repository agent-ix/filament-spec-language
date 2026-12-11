// SPDX-License-Identifier: AGPL-3.0-or-later
//! Construct a typed witness for an object selected by a request.

use crate::witness::WitnessValue;
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{declared_type_universe_for, AdmissionFailure};

/// Why a reference witness could not be built.
#[derive(Debug, thiserror::Error)]
pub enum ObjectReferenceError {
    /// No selected model declares the object's type.
    #[error("no selected model declares the object type `{}`", .0.node)]
    UndeclaredType(DeclarationKey),
    /// The selected models did not re-resolve (FR-106).
    #[error("the object type could not be resolved: {0}")]
    Admission(AdmissionFailure),
}

/// The `Reference` witness of the environment object `key` of
/// `type_identity` (FR-070, FR-098): the universe the replay requires of a
/// `Reference<T>` argument, the object's effective type and its key,
/// resolved by the code the replay itself resolves an argument with.
/// `model_selections`, `packages` and `model_limits` are those the request
/// compiles under.
///
/// ```
/// use fsl_replay::{object_reference_witness, DeclarationKey, ObjectReferenceError, ModelNormalizationLimits};
///
/// let limits = ModelNormalizationLimits::default();
/// let node = DeclarationKey { package: "test/graph".to_owned(), node: "ix://test/graph/Node".to_owned() };
/// // No model is selected, so no model declares `Node`.
/// let refusal = object_reference_witness(
///     &[],
///     &fsl_semantics::model::intake::ModelPackageInput::new(),
///     limits,
///     &node,
///     "a",
/// );
/// assert!(matches!(refusal, Err(ObjectReferenceError::UndeclaredType(_))));
/// ```
///
/// # Errors
///
/// [`ObjectReferenceError::UndeclaredType`] when no selected model declares
/// `type_identity`; [`ObjectReferenceError::Admission`] when the models do
/// not re-resolve.
pub fn object_reference_witness(
    model_selections: &[DomainPackageRef],
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    type_identity: &DeclarationKey,
    key: &str,
) -> Result<WitnessValue, ObjectReferenceError> {
    let (object_type, universe) =
        declared_type_universe_for(model_selections, packages, model_limits, type_identity)
            .map_err(ObjectReferenceError::Admission)?
            .ok_or_else(|| ObjectReferenceError::UndeclaredType(type_identity.clone()))?;
    Ok(WitnessValue::Reference {
        universe,
        object_type,
        identity: key.as_bytes().to_vec(),
    })
}
