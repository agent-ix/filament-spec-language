// SPDX-License-Identifier: AGPL-3.0-or-later
//! Per-thread producer bindings; native values remain in the owned producer arena.

use std::collections::BTreeMap;

use filament_checked::model::protocol::ProtocolNodeId;
use filament_exact::{Charge, ChargePoint, Integer};
use fsl_foundation::budget::DiagnosticBudget;

use super::admission::ProjectionStop;
use crate::simulation::model::ModelKeyError;

pub(super) use super::producer::ProducerIndex;

/// Availability belongs to the exact current local production occurrence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Binding {
    /// Actual native value/result and its retained producer context.
    Produced(ProducerIndex),
    /// This occurrence was rejected; an earlier loop occurrence is shadowed.
    Rejected,
    /// This required producer dependency has not been evaluated in this frame.
    Unvisited,
}

/// One thread's own environment, as in native Instance::entry. Fork copies
/// this map; lookup never searches another thread or an old sender frame.
pub(super) struct Bindings {
    entries: BTreeMap<ProtocolNodeId, Binding>,
}

impl Bindings {
    pub(super) fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }

    fn admit_lookup(
        &self,
        owner: &DiagnosticBudget,
        searches: usize,
    ) -> Result<(), ProjectionStop> {
        // A full linear key scan bounds each native tree search. Keys here
        // are the fixed native ProtocolNodeId, not recursive source identities.
        let comparisons = self
            .entries
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(searches))
            .ok_or_else(size_overflow)?;
        let comparisons = u64::try_from(comparisons).map_err(|_| size_overflow())?;
        owner
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(comparisons)))
            .map_err(ProjectionStop::Owned)
    }

    pub(super) fn get(
        &self,
        node: ProtocolNodeId,
        owner: &DiagnosticBudget,
    ) -> Result<Binding, ProjectionStop> {
        self.admit_lookup(owner, 1)?;
        Ok(self
            .entries
            .get(&node)
            .copied()
            .unwrap_or(Binding::Unvisited))
    }

    pub(super) fn bind(
        &mut self,
        node: ProtocolNodeId,
        value: Binding,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        self.admit_lookup(owner, 2)?;
        if !self.entries.contains_key(&node) {
            owner
                .retain(entry_bytes()?)
                .map_err(ProjectionStop::Owned)?;
        }
        self.entries.insert(node, value);
        Ok(())
    }

    pub(super) fn fork(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        let entries = u64::try_from(self.entries.len()).map_err(|_| size_overflow())?;
        owner
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(entries)))
            .map_err(ProjectionStop::Owned)?;
        let header = 256;
        let bytes = entries
            .checked_mul(entry_bytes()?)
            .and_then(|n| n.checked_add(header))
            .ok_or_else(size_overflow)?;
        owner.retain(bytes).map_err(ProjectionStop::Owned)?;
        Ok(Self {
            entries: self.entries.clone(),
        })
    }
}

fn entry_bytes() -> Result<u64, ProjectionStop> {
    // Fixed logical entry overhead, one native node index, one producer
    // reference and one availability tag. Allocator capacity is irrelevant.
    Ok(256 + 8 + 8 + 8)
}

fn size_overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}

impl Bindings {
    /// Borrow actual local entries without a second map or value clone.
    pub(super) fn entries<'a>(
        &'a self,
        owner: &DiagnosticBudget,
    ) -> Result<impl Iterator<Item = (ProtocolNodeId, Binding)> + 'a, ProjectionStop> {
        self.admit_lookup(owner, 1)?;
        Ok(self.entries.iter().map(|(node, binding)| (*node, *binding)))
    }

    /// Native reader-scope retirement. The first refusal is retained, and
    /// no unvisited entry is removed after that refusal. No charge is refunded.
    pub(super) fn retain_with<E, F>(
        &mut self,
        owner: &DiagnosticBudget,
        mut keep: F,
    ) -> Result<(), E>
    where
        E: From<ProjectionStop>,
        F: FnMut(ProtocolNodeId, Binding) -> Result<bool, E>,
    {
        self.admit_lookup(owner, 1)?;
        let mut stopped = None;
        self.entries.retain(|node, binding| {
            if stopped.is_some() {
                return true;
            }
            match keep(*node, *binding) {
                Ok(keep) => keep,
                Err(stop) => {
                    stopped = Some(stop);
                    true
                }
            }
        });
        match stopped {
            Some(stop) => Err(stop),
            None => Ok(()),
        }
    }
}
