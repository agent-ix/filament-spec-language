// SPDX-License-Identifier: AGPL-3.0-or-later
//! Limit model shared by authored-clause exploration and carried-clause evaluation.

use filament_exact::ScalarLimits;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::ObservationLimits;

use super::ExplorationLimits;

/// Default successor-candidate ceiling for authored clause runs.
pub const DEFAULT_CLAUSE_MAX_CANDIDATES: u64 = 1_000_000;

/// Limits for one authored or carried clause run.
#[derive(Clone, Copy, Debug)]
pub struct ClauseLimits {
    /// State and transition ceilings for authored-clause exploration.
    pub limits: ExplorationLimits,
    /// Search horizon; `None` sets no horizon.
    pub max_depth: Option<usize>,
    /// Maximum candidates enumerated by one expansion.
    pub max_candidates: u64,
    /// Limits used to normalize the model package.
    pub model: ModelNormalizationLimits,
    /// Limits used to admit observations.
    pub observation: ObservationLimits,
    /// Evaluation meter limits.
    pub accounting: ScalarLimits,
    /// Maximum values retained for window aggregates.
    pub max_window_values: u64,
    /// Maximum positions covered by a progress ledger.
    pub covered_positions: u64,
}

impl Default for ClauseLimits {
    fn default() -> Self {
        Self {
            limits: ExplorationLimits::default(),
            max_depth: None,
            max_candidates: DEFAULT_CLAUSE_MAX_CANDIDATES,
            model: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            accounting: ScalarLimits::default(),
            max_window_values: fsl_foundation::Setting::MonitorMaxWindowValues
                .default_bound()
                .unwrap_or(1_048_576),
            covered_positions: super::super::temporal::DEFAULT_COVERED_POSITIONS,
        }
    }
}
