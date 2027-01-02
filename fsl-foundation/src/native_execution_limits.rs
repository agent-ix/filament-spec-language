// SPDX-License-Identifier: AGPL-3.0-or-later
//! Capacity bounds for resident resources in native EN-1 execution.

use alloc::{boxed::Box, vec::Vec};
use core::cell::Cell;
use ix_trace_rs::implements;

use crate::stop_record::{StopCause, StopRecord, StopUnit};
use crate::{Setting, SettingLimits};

/// The native consumer's independently configurable resident capacities.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeExecutionLimitsV1 {
    /// Candidate rows held at once.
    pub candidate_tile_rows: u64,
    /// Candidate tile bytes, including pinned parent bytes.
    pub candidate_tile_bytes: u64,
    /// Staged output slots held at once.
    pub staged_output_slots: u64,
    /// Bytes owned by staged output.
    pub staged_output_bytes: u64,
    /// Bytes owned by ordered merge records and continuation state.
    pub merge_workspace_bytes: u64,
    /// Outstanding parent and task descriptors.
    pub parent_task_descriptors: u64,
}

/// A resident resource owned by the native consumer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeExecutionLimit {
    /// Rows of a candidate tile.
    CandidateTileRows,
    /// Bytes of a candidate tile.
    CandidateTileBytes,
    /// Slots of staged output.
    StagedOutputSlots,
    /// Bytes of staged output.
    StagedOutputBytes,
    /// Bytes of merge workspace.
    MergeWorkspaceBytes,
    /// Outstanding parent and task descriptors.
    ParentTaskDescriptors,
}

impl NativeExecutionLimit {
    /// Identify the resident resource named by a typed stop.
    #[must_use]
    pub fn from_stop(stop: &StopRecord) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|resource| stop.setting == Some(resource.setting().name()))
    }

    /// Resources in the request's declaration order.
    pub const ALL: [Self; 6] = [
        Self::CandidateTileRows,
        Self::CandidateTileBytes,
        Self::StagedOutputSlots,
        Self::StagedOutputBytes,
        Self::MergeWorkspaceBytes,
        Self::ParentTaskDescriptors,
    ];

    /// The setting names in the request's declaration order.
    pub const SETTINGS: [Setting; 6] = [
        Self::CandidateTileRows.setting(),
        Self::CandidateTileBytes.setting(),
        Self::StagedOutputSlots.setting(),
        Self::StagedOutputBytes.setting(),
        Self::MergeWorkspaceBytes.setting(),
        Self::ParentTaskDescriptors.setting(),
    ];

    /// The caller setting that configures this resource.
    #[must_use]
    pub const fn setting(self) -> Setting {
        match self {
            Self::CandidateTileRows => Setting::ModelCheckNativeExecutionCandidateTileRows,
            Self::CandidateTileBytes => Setting::ModelCheckNativeExecutionCandidateTileBytes,
            Self::StagedOutputSlots => Setting::ModelCheckNativeExecutionStagedOutputSlots,
            Self::StagedOutputBytes => Setting::ModelCheckNativeExecutionStagedOutputBytes,
            Self::MergeWorkspaceBytes => Setting::ModelCheckNativeExecutionMergeWorkspaceBytes,
            Self::ParentTaskDescriptors => Setting::ModelCheckNativeExecutionParentTaskDescriptors,
        }
    }

    fn field(self, limits: &mut NativeExecutionLimitsV1) -> &mut u64 {
        match self {
            Self::CandidateTileRows => &mut limits.candidate_tile_rows,
            Self::CandidateTileBytes => &mut limits.candidate_tile_bytes,
            Self::StagedOutputSlots => &mut limits.staged_output_slots,
            Self::StagedOutputBytes => &mut limits.staged_output_bytes,
            Self::MergeWorkspaceBytes => &mut limits.merge_workspace_bytes,
            Self::ParentTaskDescriptors => &mut limits.parent_task_descriptors,
        }
    }
}

impl Default for NativeExecutionLimitsV1 {
    fn default() -> Self {
        let mut limits = Self {
            candidate_tile_rows: 0,
            candidate_tile_bytes: 0,
            staged_output_slots: 0,
            staged_output_bytes: 0,
            merge_workspace_bytes: 0,
            parent_task_descriptors: 0,
        };
        for resource in NativeExecutionLimit::ALL {
            *resource.field(&mut limits) = resource
                .setting()
                .default_bound()
                .expect("native resident settings have finite defaults");
        }
        limits
    }
}

impl NativeExecutionLimitsV1 {
    fn admit(
        mut self,
        resource: NativeExecutionLimit,
        needed: u128,
    ) -> Result<(), Box<StopRecord>> {
        let bound = *resource.field(&mut self);
        if needed <= u128::from(bound) {
            return Ok(());
        }
        let setting = resource.setting().name();
        let record = match resource {
            NativeExecutionLimit::CandidateTileRows
            | NativeExecutionLimit::StagedOutputSlots
            | NativeExecutionLimit::ParentTaskDescriptors => {
                StopRecord::search_limit(setting, bound, needed)
            }
            NativeExecutionLimit::CandidateTileBytes
            | NativeExecutionLimit::StagedOutputBytes
            | NativeExecutionLimit::MergeWorkspaceBytes => StopRecord::named_limit(
                StopCause::StorageLimit,
                setting,
                bound,
                needed,
                StopUnit::Bytes,
            )
            .expect("native byte limits have a registered setting"),
        };
        Err(Box::new(record))
    }
}

/// Capacity a producer or publication must keep resident at one time.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ResidentUsage {
    /// Candidate rows kept in the tile.
    pub candidate_tile_rows: u128,
    /// Candidate rows, pinned parents and candidate-local buffers in bytes.
    pub candidate_tile_bytes: u128,
    /// Staged successor or finding slots.
    pub staged_output_slots: u128,
    /// Staged successors, keys, findings and diagnostics in bytes.
    pub staged_output_bytes: u128,
    /// Ordered merge records and continuation storage in bytes.
    pub merge_workspace_bytes: u128,
    /// Parent and task descriptors retained at once.
    pub parent_task_descriptors: u128,
}

impl ResidentUsage {
    fn amounts(self) -> [u128; 6] {
        [
            self.candidate_tile_rows,
            self.candidate_tile_bytes,
            self.staged_output_slots,
            self.staged_output_bytes,
            self.merge_workspace_bytes,
            self.parent_task_descriptors,
        ]
    }
}

/// The shared resident capacity policy for one ordered search.
///
/// The coordinator owns the budget and reserves space for a tile, stage or
/// scratch owner before allocation. The coordinator can reserve a worker's
/// capacity before dispatch and retain its lease through retirement.
pub struct NativeExecutionBudget {
    limits: NativeExecutionLimitsV1,
    live: Cell<[u128; 6]>,
}

impl NativeExecutionBudget {
    /// Create an empty budget under the request's resident limits.
    #[must_use]
    pub fn new(limits: NativeExecutionLimitsV1) -> Self {
        Self {
            limits,
            live: Cell::new([0; 6]),
        }
    }

    /// Reserve additional resident capacity before an owner takes it.
    ///
    /// # Errors
    ///
    /// Returns the first exhausted resource in declaration order. All existing
    /// reservations retain their original capacity on refusal.
    #[implements("FR-1070-AC-14", "FR-255-AC-83")]
    pub fn reserve(&self, additional: ResidentUsage) -> Result<ResidentLease<'_>, Box<StopRecord>> {
        let mut lease = ResidentLease {
            budget: self,
            held: [0; 6],
        };
        lease.resize(additional)?;
        Ok(lease)
    }
}

/// A live reservation whose capacity returns to its search when dropped.
#[must_use = "the lease keeps capacity reserved until the owner releases it"]
pub struct ResidentLease<'a> {
    budget: &'a NativeExecutionBudget,
    held: [u128; 6],
}

impl ResidentLease<'_> {
    /// Additional capacity available beside all live reservations, including
    /// this owner's current storage. A producer uses this to size a bounded
    /// page. Only a successful resize grants custody.
    #[must_use]
    #[implements("FR-1070-AC-14")]
    pub fn available(&self) -> ResidentUsage {
        let live = self.budget.live.get();
        let limits = self.budget.limits;
        ResidentUsage {
            candidate_tile_rows: u128::from(limits.candidate_tile_rows) - live[0],
            candidate_tile_bytes: u128::from(limits.candidate_tile_bytes) - live[1],
            staged_output_slots: u128::from(limits.staged_output_slots) - live[2],
            staged_output_bytes: u128::from(limits.staged_output_bytes) - live[3],
            merge_workspace_bytes: u128::from(limits.merge_workspace_bytes) - live[4],
            parent_task_descriptors: u128::from(limits.parent_task_descriptors) - live[5],
        }
    }

    /// Replace this owner's reservation. Reserve growth before allocating and
    /// release capacity after discarding or transferring the corresponding data.
    ///
    /// # Errors
    ///
    /// Returns the first exhausted dimension, with this lease and the budget
    /// unchanged.
    pub fn resize(&mut self, usage: ResidentUsage) -> Result<(), Box<StopRecord>> {
        let next = usage.amounts();
        let mut live = self.budget.live.get();
        for (index, resource) in NativeExecutionLimit::ALL.into_iter().enumerate() {
            live[index] = (live[index] - self.held[index]).saturating_add(next[index]);
            self.budget.limits.admit(resource, live[index])?;
        }
        self.budget.live.set(live);
        self.held = next;
        Ok(())
    }
}

impl Drop for ResidentLease<'_> {
    fn drop(&mut self) {
        let mut live = self.budget.live.get();
        for (total, released) in live.iter_mut().zip(self.held) {
            *total -= released;
        }
        self.budget.live.set(live);
    }
}

impl SettingLimits for NativeExecutionLimitsV1 {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        let mut values = *self;
        NativeExecutionLimit::ALL
            .into_iter()
            .map(|resource| (resource.setting(), *resource.field(&mut values)))
            .collect()
    }

    #[implements("FR-255-AC-83")]
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let Some(resource) = NativeExecutionLimit::ALL
            .into_iter()
            .find(|resource| resource.setting() == setting)
        else {
            return false;
        };
        *resource.field(self) = bound;
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-1169", "FR-1070-AC-14")]
    fn native_resident_reservations_deny_in_declaration_order_and_release_on_drop() {
        let mut limits = NativeExecutionLimitsV1::default();
        for setting in NativeExecutionLimit::SETTINGS {
            assert!(limits.set_bound(setting, 0));
        }
        let demanded = ResidentUsage {
            candidate_tile_rows: 1,
            candidate_tile_bytes: 1,
            staged_output_slots: 1,
            staged_output_bytes: 1,
            merge_workspace_bytes: 1,
            parent_task_descriptors: 1,
        };
        let zero_budget = NativeExecutionBudget::new(limits);
        let _unused = zero_budget.reserve(ResidentUsage::default()).unwrap();
        for setting in NativeExecutionLimit::SETTINGS {
            let budget = NativeExecutionBudget::new(limits);
            let Err(stop) = budget.reserve(demanded) else {
                panic!("{setting} must stop with zero capacity");
            };
            assert_eq!(stop.setting, Some(setting.name()));
            assert!(limits.set_bound(setting, 1));
        }

        let budget = NativeExecutionBudget::new(limits);
        let mut lease = budget.reserve(demanded).unwrap();
        assert_eq!(lease.available(), ResidentUsage::default());
        let partial = ResidentUsage {
            staged_output_slots: 1,
            ..ResidentUsage::default()
        };
        lease.resize(partial).unwrap();
        let mut pinned = budget
            .reserve(ResidentUsage {
                candidate_tile_bytes: 1,
                ..ResidentUsage::default()
            })
            .unwrap();
        let stop = pinned.resize(demanded).unwrap_err();
        assert_eq!(pinned.available().staged_output_slots, 0);
        assert_eq!(
            stop.setting,
            Some(NativeExecutionLimit::StagedOutputSlots.setting().name())
        );
        assert_eq!(budget.live.get(), [0, 1, 1, 0, 0, 0]);
        drop(lease);
        assert_eq!(pinned.available().staged_output_slots, 1);
        pinned.resize(demanded).unwrap();
        drop(pinned);
        let _retired = budget.reserve(demanded).unwrap();
    }
}
