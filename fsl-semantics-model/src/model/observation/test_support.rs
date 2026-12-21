// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-support admission adapters for observation fixtures.

use super::{model_views, ModelNormalizationLimits, ModelPackageInput, ModelSelections, ModelView};

/// An observation fixture's underlying admission was refused.
#[derive(Debug)]
pub struct ObservationFixtureRefusal;

/// Test-support wrapper used by the checker-owned observation regressions.
pub fn model_views_for_test<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    packages: &ModelPackageInput,
    limits: ModelNormalizationLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<ModelView>, ObservationFixtureRefusal> {
    model_views(model_selections, packages, limits, bounds, storage)
        .map_err(|_| ObservationFixtureRefusal)
}
