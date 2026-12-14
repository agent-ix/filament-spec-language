// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one resolved EN-6 resource view, shared by callers and zone search.

use fsl_foundation::{Setting, SettingLimits};
use ix_trace_rs::implements;

/// FR-239's symbolic zone-search budgets.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ZoneCheckLimits {
    /// Stored symbolic states.
    pub max_symbolic_states: u64,
    /// Retained symbolic edges, real and covering.
    pub max_symbolic_transitions: u64,
    /// Claim-automaton states.
    pub max_automaton_states: u64,
    /// Bytes of stored zones.
    pub max_zone_bytes: u64,
}

impl Default for ZoneCheckLimits {
    #[implements("FR-239-AC-7", "FR-255-AC-61")]
    fn default() -> Self {
        let default = |setting: Setting| setting.default_bound().unwrap_or(0);
        Self {
            max_symbolic_states: default(Setting::ZoneCheckMaxSymbolicStates),
            max_symbolic_transitions: default(Setting::ZoneCheckMaxSymbolicTransitions),
            max_automaton_states: default(Setting::ZoneCheckMaxAutomatonStates),
            max_zone_bytes: default(Setting::ZoneCheckMaxZoneBytes),
        }
    }
}

impl ZoneCheckLimits {
    /// Apply the zone rows of `settings` to their published defaults.
    #[must_use]
    #[implements("FR-255-AC-61")]
    pub fn from_settings(settings: &dyn SettingLimits) -> Self {
        let mut limits = Self::default();
        for (setting, bound) in settings.bounds() {
            limits.set_bound(setting, bound);
        }
        limits
    }
}

impl SettingLimits for ZoneCheckLimits {
    #[implements("FR-255-AC-3", "FR-255-AC-61")]
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![
            (
                Setting::ZoneCheckMaxSymbolicStates,
                self.max_symbolic_states,
            ),
            (
                Setting::ZoneCheckMaxSymbolicTransitions,
                self.max_symbolic_transitions,
            ),
            (
                Setting::ZoneCheckMaxAutomatonStates,
                self.max_automaton_states,
            ),
            (Setting::ZoneCheckMaxZoneBytes, self.max_zone_bytes),
        ]
    }

    #[implements("FR-255-AC-3", "FR-255-AC-61")]
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let slot = match setting {
            Setting::ZoneCheckMaxSymbolicStates => &mut self.max_symbolic_states,
            Setting::ZoneCheckMaxSymbolicTransitions => &mut self.max_symbolic_transitions,
            Setting::ZoneCheckMaxAutomatonStates => &mut self.max_automaton_states,
            Setting::ZoneCheckMaxZoneBytes => &mut self.max_zone_bytes,
            _ => return false,
        };
        *slot = bound;
        true
    }
}

#[cfg(test)]
mod tests {
    use super::ZoneCheckLimits;
    use crate::limits::EngineLimits;
    use fsl_foundation::{Setting, SettingLimits};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-255-AC-61", "FR-239-AC-7")]
    fn zone_view_preserves_settings_across_caller_and_engine() {
        let mut caller = EngineLimits::default();
        assert_eq!(
            caller.zone_check,
            ZoneCheckLimits {
                max_symbolic_states: 1_048_576,
                max_symbolic_transitions: 16_777_216,
                max_automaton_states: 1_048_576,
                max_zone_bytes: 1_073_741_824,
            }
        );
        let rows = [
            (Setting::ZoneCheckMaxSymbolicStates, 13),
            (Setting::ZoneCheckMaxSymbolicTransitions, 29),
            (Setting::ZoneCheckMaxAutomatonStates, 31),
            (Setting::ZoneCheckMaxZoneBytes, 43),
        ];
        for (setting, bound) in rows {
            assert!(caller.set_bound(setting, bound));
        }
        assert!(caller.set_bound(Setting::ModelCheckMaxStates, 97));
        let engine: ZoneCheckLimits = caller.zone_check;
        assert_eq!(engine.bounds(), rows);
        assert_eq!(ZoneCheckLimits::from_settings(&caller), engine);
    }

    #[test]
    #[trace("FR-255-AC-3", "FR-255-AC-26")]
    fn zone_view_changes_only_its_named_dimension() {
        let original = ZoneCheckLimits::default();
        for (setting, _) in original.bounds() {
            let mut limits = original;
            assert!(limits.set_bound(setting, u64::MAX));
            for (other, bound) in limits.bounds() {
                let expected = if other == setting {
                    u64::MAX
                } else {
                    other.default_bound().unwrap()
                };
                assert_eq!(bound, expected, "the {other:?} dimension is independent");
            }
        }
        let mut limits = original;
        assert!(!limits.set_bound(Setting::ModelCheckMaxStates, 1));
        assert_eq!(limits, original);
    }
}
