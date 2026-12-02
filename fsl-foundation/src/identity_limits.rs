// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-259 Behavior 3 and FR-255: the setting of the byte limit every identity
//! is encoded under. The limit is SV's `IdentityLimits` (FR-400).

use crate::setting::{Setting, SettingLimits};
use alloc::{vec, vec::Vec};
use filament_semantic_value::identity_limits::IdentityLimits;

/// FR-255: the one mapping from each field to its setting.
impl SettingLimits for IdentityLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![(Setting::IdentityInputBytes, self.input_bytes)]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        match setting {
            Setting::IdentityInputBytes => self.input_bytes = bound,
            _ => return false,
        }
        true
    }
}
