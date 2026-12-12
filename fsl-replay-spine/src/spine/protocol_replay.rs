// SPDX-License-Identifier: AGPL-3.0-or-later
//! Published default allowances and fresh ledgers for protocol replay.

use fsl_foundation::budget::Budget;
use fsl_foundation::{Setting, SettingLimits};
use ix_trace_rs::implements;

use crate::refinement::protocol_system::vocabulary::ReplayTransitions;

/// At most one caller value, for `analysis.retained_bytes`.
struct RetainedCaller(Option<u64>);

impl SettingLimits for RetainedCaller {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        self.0
            .map(|bound| (Setting::AnalysisRetainedBytes, bound))
            .into_iter()
            .collect()
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        if setting == Setting::AnalysisRetainedBytes {
            self.0 = Some(bound);
            return true;
        }
        false
    }
}

/// Start a retained-byte ledger with the supplied bound or published default.
#[implements("FR-255-AC-47")]
#[doc(hidden)]
pub fn fresh_replay_retained(bound: Option<u64>) -> Budget {
    Budget::from_settings(
        &RetainedCaller(bound),
        crate::limits::spine_limits::default_accounting(0),
        &filament_exact::Cancel::new(),
    )
}

/// The published transition and retained-byte allowances, initially unused.
#[implements("FR-255-AC-47")]
#[doc(hidden)]
pub fn default_replay_transitions() -> ReplayTransitions {
    ReplayTransitions {
        max: std::cell::Cell::new(
            Setting::ModelCheckMaxTransitions
                .default_bound()
                .unwrap_or(0),
        ),
        consumed: std::cell::Cell::new(0),
        retained: std::cell::RefCell::new(fresh_replay_retained(None)),
    }
}
