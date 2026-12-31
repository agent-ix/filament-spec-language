// SPDX-License-Identifier: AGPL-3.0-or-later
//! Capacity bounds for resident resources in native EN-1 execution.

use alloc::vec::Vec;
use ix_trace_rs::implements;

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
