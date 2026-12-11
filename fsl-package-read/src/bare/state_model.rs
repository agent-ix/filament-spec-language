// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-104-AC-5, FR-336-AC-7: the native state models an analysis reads
//! population domains from. The checker establishes the domains and each
//! model stores them as it is built, so the evaluator only reads them.

use std::sync::Arc;

use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::relationship_extent::TypeEnvironmentOwner;
use fsl_semantics::model::intake::NormalizedModel;
use fsl_semantics::model::observation::{AdmissionFailure, ModelSelections};
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::implements;

/// Store the checker's population domains on a model just built.
#[implements("FR-104-AC-5", "FR-336-AC-7")]
pub(super) fn with_population_domains(mut model: StateModel) -> StateModel {
    fsl_semantics::check::retain_model_population_domains(&mut model);
    model
}

/// [`StateModel::from_prepared_models`] with the selected population domains
/// stored on the model.
///
/// # Errors
/// As [`StateModel::from_prepared_models`].
#[implements("FR-104-AC-5", "FR-336-AC-7")]
pub fn state_model_with_population_domains<'a>(
    selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    owners: &Arc<Vec<NormalizedModel>>,
) -> Result<StateModel, AdmissionFailure> {
    StateModel::from_prepared_models(selections, types, owners).map(with_population_domains)
}

/// [`state_model_with_population_domains`] over the immutable owner of the
/// type environment, as
/// [`StateModel::from_prepared_models_with_type_environment_owner`] builds it.
///
/// # Errors
/// As [`StateModel::from_prepared_models_with_type_environment_owner`].
#[implements("FR-104-AC-5", "FR-336-AC-7")]
pub fn state_model_with_population_domains_and_type_owner<'a>(
    selections: impl Into<ModelSelections<'a>>,
    owner: Arc<dyn TypeEnvironmentOwner>,
    owners: &Arc<Vec<NormalizedModel>>,
) -> Result<StateModel, AdmissionFailure> {
    StateModel::from_prepared_models_with_type_environment_owner(selections, owner, owners)
        .map(with_population_domains)
}
