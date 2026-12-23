// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stored refusals for reading a checked plan synthesis.

use fsl_eval::simulation::ConflictingIdentity;

/// Why a checked synthesis cannot be judged as a plan.
#[derive(Debug, thiserror::Error)]
pub enum PlanReaderError {
    /// The package's native term or operation refused preparation.
    #[error(transparent)]
    PackageInput(Box<fsl_eval::simulation::model::PendingPackageForm>),
    /// The selected package plan has an unsupported admitted form.
    #[error("package planning of {0} is not supported")]
    PackageUnsupported(String),
    /// An original native model constructor stopped before a domain existed.
    #[error("native model construction stopped: {0:?}")]
    Native(fsl_eval::simulation::ExpansionFailure),
    /// An admitted source form whose plan adapter is not implemented yet.
    #[error("source planning of {form} is not yet implemented")]
    UnsupportedForm {
        /// The specific unsupported form.
        form: String,
        /// The authored expression that selects it.
        location: filament_semantic_value::location::ExpressionLocation,
    },
    /// A result type has no declared finite domain and its checked operation
    /// contract does not prove a finite candidate set.
    #[error(
        "native operation `{operation}` has no complete finite result domain for {result_type}"
    )]
    UnsupportedResultDomain {
        /// The operation whose declared result cannot be enumerated.
        operation: String,
        /// The declared result's FSL type spelling.
        result_type: String,
        /// The result-bearing contract predicate, or the nearest available
        /// source locus when the model result declaration has no source map.
        location: Box<filament_semantic_value::location::ExpressionLocation>,
        /// The selected plan declaration that owns the refusal.
        declaration: String,
        /// The exact selected profile identity.
        profile: String,
    },
    /// The declaration's grammar is not a model object type.
    #[error("the synthesis `{0}` is not a plan synthesis")]
    NotAPlan(String),
    /// The model has an operation the plan value's operation enum does not
    /// list.
    #[error("the model's operation `{0}` is not an operation of the plan value")]
    UnknownOperation(String),
    /// The subject's initial records give one universe key two types, so no
    /// policy has an instance set to monitor (FR-125 "Instancing").
    #[error("instance key {} has conflicting object identities", .0.key)]
    ConflictingIdentity(Box<ConflictingIdentity>),
}
