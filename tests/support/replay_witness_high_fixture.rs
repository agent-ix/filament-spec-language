// SPDX-License-Identifier: AGPL-3.0-or-later
//! The high witness snapshot used by the Replay outcome control.

include!("replay_witness_core.rs");

#[derive(Clone, Copy, Debug)]
pub(crate) enum Snapshot {
    High,
}

impl Snapshot {
    pub(crate) fn identity(self) -> &'static str {
        match self {
            Self::High => HIGH_SNAPSHOT_IDENTITY,
        }
    }

    pub(crate) fn objects(self) -> Vec<serde_json::Value> {
        match self {
            Self::High => high_snapshot_objects(),
        }
    }
}
