// SPDX-License-Identifier: AGPL-3.0-or-later
//! The latest actual send outcome still readable by a native named receive.

use filament_checked::model::protocol::ProtocolNodeId;
use fsl_foundation::budget::DiagnosticBudget;
use ix_trace_rs::implements;

use super::admission::ProjectionStop;
use super::driver;
use super::producer::ProducerIndex;

/// One row per original start and authored send, updated only after an actual
/// native outcome. An absent row remains unvisited, never rejected by default.
pub(super) struct SendHistory {
    entries: Vec<(ProducerIndex, ProtocolNodeId, bool)>,
}

impl SendHistory {
    pub(super) fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn record(
        &mut self,
        start: ProducerIndex,
        node: ProtocolNodeId,
        produced: bool,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        for (held_start, held_node, held_produced) in &mut self.entries {
            driver::work(owner, 1)?;
            if *held_start == start && *held_node == node {
                *held_produced = produced;
                return Ok(());
            }
        }
        super::witness::reserve_one(&mut self.entries, owner, 256 + 8 + 8 + 1)?;
        self.entries.push((start, node, produced));
        Ok(())
    }

    pub(super) fn outcome(
        &self,
        start: ProducerIndex,
        node: ProtocolNodeId,
        owner: &DiagnosticBudget,
    ) -> Result<Option<bool>, ProjectionStop> {
        for (held_start, held_node, produced) in &self.entries {
            driver::work(owner, 1)?;
            if *held_start == start && *held_node == node {
                return Ok(Some(*produced));
            }
        }
        Ok(None)
    }

    pub(super) fn entries(&self) -> &[(ProducerIndex, ProtocolNodeId, bool)] {
        &self.entries
    }

    pub(super) fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        let mut entries = driver::reserve(self.entries.len(), 256 + 8 + 8 + 1, owner)?;
        entries.extend_from_slice(&self.entries);
        Ok(Self { entries })
    }

    /// A retired start cannot acquire a new thread or receive in that epoch.
    /// Keep rows for every actual live start, including its waiting ancestors.
    pub(super) fn retain_starts(
        &mut self,
        mut live: impl FnMut(ProducerIndex) -> Result<bool, ProjectionStop>,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        // Fund and resolve the whole plan before mutating native-history facts.
        let mut keep = driver::capacity(self.entries.len(), owner)?;
        for (start, _, _) in &self.entries {
            driver::work(owner, 1)?;
            let ready = live(*start)?;
            driver::push_ready(&mut keep, ready, 1, owner)?;
        }
        driver::work(owner, self.entries.len())?;
        let mut index = 0;
        self.entries.retain(|_| {
            let retained = keep[index];
            index += 1;
            retained
        });
        Ok(())
    }
}
