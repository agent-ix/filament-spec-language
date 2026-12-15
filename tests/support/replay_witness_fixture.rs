// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Clause witness snapshot inputs.

include!("replay_witness_core.rs");

/// A snapshot of the `witness` fixture: `low` holds `root` (0) and `child`
/// (1, parent `root`); `high` holds `root` (0), `mid` (600, parent `root`)
/// and `leaf` (700, parent `mid`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum Snapshot {
    Low,
    High,
}

impl Snapshot {
    pub(crate) fn identity(self) -> &'static str {
        match self {
            Self::Low => "low",
            Self::High => HIGH_SNAPSHOT_IDENTITY,
        }
    }

    pub(crate) fn objects(self) -> Vec<serde_json::Value> {
        match self {
            Self::Low => vec![object("root", 0, None), object("child", 1, Some("root"))],
            Self::High => high_snapshot_objects(),
        }
    }
}
