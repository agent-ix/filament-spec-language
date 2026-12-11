// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-801 plan-search limit data shared by the planner and its certificate checker.

use fsl_foundation::setting::{Setting, SettingLimits};
use ix_trace_rs::implements;
use std::collections::BTreeMap;

/// One FSpec FR-801 planner limit member.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum PlanLimit {
    /// `max_states`: one per distinct search node admitted.
    MaxStates,
    /// `max_work`: steps applied, monitor updates, goal and objective
    /// evaluations and frontier comparisons.
    MaxWork,
    /// `max_certificate_entries`: one per certificate entry written.
    MaxCertificateEntries,
    /// `max_check_work`: one per entry read and one per successor
    /// re-derived by the certificate checker.
    MaxCheckWork,
    /// `max_state_key_bytes`: the byte length of one canonical state key.
    MaxStateKeyBytes,
}

impl PlanLimit {
    /// Every member, in FSpec FR-801's table order.
    pub const ALL: [Self; 5] = [
        Self::MaxStates,
        Self::MaxWork,
        Self::MaxCertificateEntries,
        Self::MaxCheckWork,
        Self::MaxStateKeyBytes,
    ];

    /// The bare member name a plan request's `limits` object uses.
    #[implements("FR-1011-AC-3")]
    pub const fn member(self) -> &'static str {
        match self {
            Self::MaxStates => "max_states",
            Self::MaxWork => "max_work",
            Self::MaxCertificateEntries => "max_certificate_entries",
            Self::MaxCheckWork => "max_check_work",
            Self::MaxStateKeyBytes => "max_state_key_bytes",
        }
    }

    /// The `plan_search.<member>` setting name (FSpec FR-461 Behavior 5).
    #[implements("FR-1011-AC-3")]
    pub const fn setting(self) -> &'static str {
        match self {
            Self::MaxStates => "plan_search.max_states",
            Self::MaxWork => "plan_search.max_work",
            Self::MaxCertificateEntries => "plan_search.max_certificate_entries",
            Self::MaxCheckWork => "plan_search.max_check_work",
            Self::MaxStateKeyBytes => "plan_search.max_state_key_bytes",
        }
    }

    /// The member named `member`, if it is one of FR-801's.
    #[implements("FR-1011-AC-3")]
    pub fn from_member(member: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|limit| limit.member() == member)
    }

    /// The member whose setting is `setting`, if it is one of FR-801's.
    #[implements("FR-1011-AC-3")]
    pub fn from_setting(setting: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|limit| limit.setting() == setting)
    }

    /// FSpec FR-801's published default for this member.
    #[implements("FR-1011-AC-3")]
    const fn default_value(self) -> u64 {
        match self {
            Self::MaxStates => 10_000_000,
            Self::MaxWork | Self::MaxCheckWork => 100_000_000,
            Self::MaxCertificateEntries => 16_777_216,
            Self::MaxStateKeyBytes => 1_048_576,
        }
    }
}

/// FSpec FR-801's planner limits, every member at least 1.
///
/// [`Default`] gives the published defaults; [`Self::set`] replaces one
/// member for one request and leaves the others at their values.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PlanSearchLimits {
    pub(crate) max_states: u64,
    pub(crate) max_work: u64,
    pub(crate) max_certificate_entries: u64,
    pub(crate) max_check_work: u64,
    pub(crate) max_state_key_bytes: u64,
}

impl Default for PlanSearchLimits {
    #[implements("FR-1011-AC-3")]
    fn default() -> Self {
        Self {
            max_states: PlanLimit::MaxStates.default_value(),
            max_work: PlanLimit::MaxWork.default_value(),
            max_certificate_entries: PlanLimit::MaxCertificateEntries.default_value(),
            max_check_work: PlanLimit::MaxCheckWork.default_value(),
            max_state_key_bytes: PlanLimit::MaxStateKeyBytes.default_value(),
        }
    }
}

impl PlanSearchLimits {
    /// Replace `limit` with `value`.
    #[implements("FR-1011-AC-1")]
    pub fn set(&mut self, limit: PlanLimit, value: std::num::NonZeroU64) {
        *self.slot(limit) = value.get();
    }

    /// The value in force for `limit`.
    #[implements("FR-1011-AC-1")]
    pub const fn get(&self, limit: PlanLimit) -> u64 {
        match limit {
            PlanLimit::MaxStates => self.max_states,
            PlanLimit::MaxWork => self.max_work,
            PlanLimit::MaxCertificateEntries => self.max_certificate_entries,
            PlanLimit::MaxCheckWork => self.max_check_work,
            PlanLimit::MaxStateKeyBytes => self.max_state_key_bytes,
        }
    }

    /// Every member in force by setting name, defaults filled (FSpec
    /// FR-805 `limits`).
    #[implements("FR-1011-AC-3")]
    pub fn by_setting(&self) -> BTreeMap<&'static str, u64> {
        PlanLimit::ALL
            .into_iter()
            .map(|limit| (limit.setting(), self.get(limit)))
            .collect()
    }

    fn slot(&mut self, limit: PlanLimit) -> &mut u64 {
        match limit {
            PlanLimit::MaxStates => &mut self.max_states,
            PlanLimit::MaxWork => &mut self.max_work,
            PlanLimit::MaxCertificateEntries => &mut self.max_certificate_entries,
            PlanLimit::MaxCheckWork => &mut self.max_check_work,
            PlanLimit::MaxStateKeyBytes => &mut self.max_state_key_bytes,
        }
    }
}

impl SettingLimits for PlanSearchLimits {
    #[implements("FR-1011-AC-3")]
    fn bounds(&self) -> Vec<(Setting, u64)> {
        PlanLimit::ALL
            .into_iter()
            .map(|limit| (setting_for(limit), self.get(limit)))
            .collect()
    }

    #[implements("FR-1011-AC-3")]
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let limit = match setting {
            Setting::PlanSearchMaxStates => PlanLimit::MaxStates,
            Setting::PlanSearchMaxWork => PlanLimit::MaxWork,
            Setting::PlanSearchMaxCertificateEntries => PlanLimit::MaxCertificateEntries,
            Setting::PlanSearchMaxCheckWork => PlanLimit::MaxCheckWork,
            Setting::PlanSearchMaxStateKeyBytes => PlanLimit::MaxStateKeyBytes,
            _ => return false,
        };
        *self.slot(limit) = bound;
        true
    }
}

#[implements("FR-1011-AC-3")]
fn setting_for(limit: PlanLimit) -> Setting {
    match limit {
        PlanLimit::MaxStates => Setting::PlanSearchMaxStates,
        PlanLimit::MaxWork => Setting::PlanSearchMaxWork,
        PlanLimit::MaxCertificateEntries => Setting::PlanSearchMaxCertificateEntries,
        PlanLimit::MaxCheckWork => Setting::PlanSearchMaxCheckWork,
        PlanLimit::MaxStateKeyBytes => Setting::PlanSearchMaxStateKeyBytes,
    }
}
