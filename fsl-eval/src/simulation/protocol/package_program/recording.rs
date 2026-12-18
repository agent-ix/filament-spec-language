// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only recording access to the original admitted package program.

use super::PackageProtocolProgram;
use crate::value::ProtocolSlot;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_contract_model::CheckedNodeId;
use filament_exact::NodeKey;
use ix_trace_rs::implements;

impl PackageProtocolProgram<'_> {
    /// The original admitted repeat maximum; unbounded and absent are distinct.
    #[implements("FR-895-AC-1", "FR-990-AC-12")]
    pub fn recording_repeat_maximum(&self, node: ProtocolNodeId) -> Option<Option<u64>> {
        self.loops.get(&node).map(|repeat| repeat.max)
    }

    /// The number of templates in their original admitted declaration order.
    pub fn recording_template_count(&self) -> usize {
        self.templates.len()
    }

    /// The original declaration identity of one compensation template.
    pub fn recording_template_identity(&self, index: usize) -> Option<&NodeKey> {
        self.templates.get(index)?.identity.as_ref()
    }

    /// The checked template name retained by the original executable program.
    pub fn recording_template_name(&self, index: usize) -> Option<&str> {
        self.templates
            .get(index)
            .map(|template| template.name.as_str())
    }

    /// The original package-local forward effect selected by a template.
    pub fn recording_template_effect(&self, index: usize) -> Option<ProtocolNodeId> {
        self.templates.get(index).map(|template| template.effect)
    }

    /// The authored attempt bound, including the initial attempt.
    pub fn recording_template_attempts(&self, index: usize) -> Option<u64> {
        self.templates.get(index).map(|template| template.attempts)
    }

    /// The original selected commit, with absence distinct from an unknown template.
    pub fn recording_template_commit(&self, index: usize) -> Option<Option<ProtocolNodeId>> {
        self.templates.get(index).map(|template| template.commit)
    }

    /// The FIFO expression and its original separate payload binder.
    pub fn recording_channel_key(
        &self,
        channel: &CheckedNodeId,
    ) -> Option<(&CheckedNodeId, &ProtocolSlot)> {
        let key = self
            .channels
            .iter()
            .find(|candidate| &candidate.node == channel)?
            .key
            .as_ref()?;
        Some((&key.binder, &key.slot))
    }

    /// Whether the protocol declares origin initialization captures.
    pub fn recording_has_origin_captures(&self) -> bool {
        !self.captures.is_empty()
    }

    /// Whether the original protocol uses per-trigger workflow activation.
    pub fn recording_on_each(&self) -> bool {
        self.activation.is_some()
    }
}
