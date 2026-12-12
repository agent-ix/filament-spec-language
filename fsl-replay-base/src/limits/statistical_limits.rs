// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-owned statistical budgets (FR-191) and timed sampling settings
//! (FR-254), re-exported by `statistical` at their public paths.

use fsl_foundation::setting::{Setting, SettingLimits};

/// Caller-set settings for timed sampling (FR-254 Inputs).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TimedSampling {
    /// The exponent `q` of the `2^-q` uniform delay grid.
    pub q: u32,
    /// Maximum transitions allowed in one sample before its horizon.
    pub max_sample_steps: u64,
}

impl Default for TimedSampling {
    fn default() -> Self {
        Self {
            q: 64,
            max_sample_steps: 16_777_216,
        }
    }
}

/// EN-4's caller-set budgets (FR-191; ADR-024 ST-8), each an ADR-014 B-5
/// budget with a published default. None enters the obligation identity.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct StatisticalLimits {
    /// Counted samples, or closed cycles, per test.
    pub max_samples: u64,
    /// Samples drawn per test, counted or not; steps taken for the
    /// regenerative method.
    pub max_draws: u64,
    /// Steps in one regeneration cycle.
    pub max_cycle_steps: u64,
}

impl Default for StatisticalLimits {
    /// FR-191's published defaults: `max_samples` 2^24, `max_draws` 2^26,
    /// `max_cycle_steps` 2^24.
    fn default() -> Self {
        Self {
            max_samples: 1 << 24,
            max_draws: 1 << 26,
            max_cycle_steps: 1 << 24,
        }
    }
}

impl StatisticalLimits {
    /// The value this request sets for `limit`.
    pub const fn value(&self, limit: StatisticalLimit) -> u64 {
        match limit {
            StatisticalLimit::MaxSamples => self.max_samples,
            StatisticalLimit::MaxDraws => self.max_draws,
            StatisticalLimit::MaxCycleSteps => self.max_cycle_steps,
            StatisticalLimit::MaxSampleSteps { value } => value,
        }
    }
}

impl SettingLimits for StatisticalLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![
            (Setting::StatisticalMaxSamples, self.max_samples),
            (Setting::StatisticalMaxDraws, self.max_draws),
            (Setting::StatisticalMaxCycleSteps, self.max_cycle_steps),
        ]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let slot = match setting {
            Setting::StatisticalMaxSamples => &mut self.max_samples,
            Setting::StatisticalMaxDraws => &mut self.max_draws,
            Setting::StatisticalMaxCycleSteps => &mut self.max_cycle_steps,
            _ => return false,
        };
        *slot = bound;
        true
    }
}

/// One member of [`StatisticalLimits`] (FR-191).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum StatisticalLimit {
    /// [`StatisticalLimits::max_samples`].
    MaxSamples,
    /// [`StatisticalLimits::max_draws`].
    MaxDraws,
    /// [`StatisticalLimits::max_cycle_steps`].
    MaxCycleSteps,
    /// The per-trace timed sample budget published by FR-254.
    MaxSampleSteps {
        /// The caller-set per-trace timed sample budget.
        value: u64,
    },
}

impl StatisticalLimit {
    /// The budget's FR-331 `limit` spelling: the snake_case member name, as
    /// every [`ModelCheckLimit`](crate::ModelCheckLimit) spells its limit and
    /// as its setting's suffix ([`Self::setting`]).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MaxSamples => "max_samples",
            Self::MaxDraws => "max_draws",
            Self::MaxCycleSteps => "max_cycle_steps",
            Self::MaxSampleSteps { .. } => "max_sample_steps",
        }
    }

    /// The request setting that raises this limit, by FR-255's convention
    /// (`statistical.` and the member name; FSpec FR-408 owns the name).
    pub const fn setting(self) -> &'static str {
        match self {
            Self::MaxSamples => "statistical.max_samples",
            Self::MaxDraws => "statistical.max_draws",
            Self::MaxCycleSteps => "statistical.max_cycle_steps",
            Self::MaxSampleSteps { .. } => "statistical.max_sample_steps",
        }
    }
}
