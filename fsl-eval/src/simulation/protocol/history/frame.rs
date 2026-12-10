// SPDX-License-Identifier: AGPL-3.0-or-later
//! Slot order and availability from the actual native program and local frame.

use filament_checked::model::protocol::ProtocolNodeId;
use filament_exact::{Charge, ChargePoint, Integer};
use fsl_foundation::budget::DiagnosticBudget;

use super::admission::ProjectionStop;
use super::bindings::{Binding, Bindings, ProducerIndex};
use crate::simulation::model::ModelKeyError;
use crate::simulation::protocol::program::Program;
use crate::simulation::EncodingRefusal;

/// Values are resolved from producer indices only after this actual native
/// slot selection. A name, population membership or current sender binding
/// can never stand in for an index retained by the corresponding production.
pub(super) struct Frame<'a> {
    pub(super) over: ProducerIndex,
    pub(super) trigger: Option<Binding>,
    pub(super) captures: &'a [Binding],
    pub(super) local: &'a Bindings,
}

impl Frame<'_> {
    /// Native ProtocolSystem::frame order, with original producer availability
    /// retained instead of flattening both rejection and unvisited into None.
    pub(super) fn runtime_slots(
        &self,
        program: &Program<'_>,
        reader: ProtocolNodeId,
        owner: &DiagnosticBudget,
    ) -> Result<Vec<Binding>, ProjectionStop> {
        let mut frame = reserve_frame(program.slots.len(), owner)?;
        for (slot, node) in program.slots.iter().enumerate() {
            if slot == 0 && node.is_none() {
                frame.push(Binding::Produced(self.over));
                continue;
            }
            let comparisons = program
                .readers
                .get(slot)
                .map_or(0, |readers| readers.len())
                .checked_add(1)
                .ok_or_else(size_overflow)?;
            charge_work(owner, comparisons)?;
            if !program.reads(slot, reader) {
                frame.push(Binding::Unvisited);
                continue;
            }
            let binding = match node {
                None if Some(slot) == program.activation_slot => {
                    self.trigger.unwrap_or(Binding::Unvisited)
                }
                None => {
                    charge_work(owner, program.capture_slots.len())?;
                    program
                        .capture_of(slot)
                        .and_then(|index| self.captures.get(index).copied())
                        .unwrap_or(Binding::Unvisited)
                }
                Some(node) => self.local.get(*node, owner)?,
            };
            frame.push(binding);
        }
        Ok(frame)
    }

    /// Ordered captures receive only the actual start roots and earlier
    /// completed captures. Package selection can extend these slots as the
    /// native start implementation does, without manufacturing future values.
    pub(super) fn capture_prefix(
        &self,
        program: &Program<'_>,
        owner: &DiagnosticBudget,
    ) -> Result<Vec<Binding>, ProjectionStop> {
        let roots = 1usize
            .checked_add(usize::from(program.activation_slot.is_some()))
            .and_then(|n| n.checked_add(self.captures.len()))
            .ok_or_else(size_overflow)?;
        let mut frame = reserve_frame(roots, owner)?;
        charge_work(owner, roots)?;
        frame.push(Binding::Produced(self.over));
        if program.activation_slot.is_some() {
            frame.push(self.trigger.unwrap_or(Binding::Unvisited));
        }
        frame.extend_from_slice(self.captures);
        Ok(frame)
    }
}

fn reserve_frame(slots: usize, owner: &DiagnosticBudget) -> Result<Vec<Binding>, ProjectionStop> {
    let bytes = slots
        .checked_mul(16)
        .and_then(|n| n.checked_add(256))
        .ok_or_else(size_overflow)?;
    owner
        .retain(u64::try_from(bytes).map_err(|_| size_overflow())?)
        .map_err(ProjectionStop::Owned)?;
    let mut frame = Vec::new();
    frame.try_reserve_exact(slots).map_err(|_| {
        ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested: bytes,
        }))
    })?;
    Ok(frame)
}

fn charge_work(owner: &DiagnosticBudget, units: usize) -> Result<(), ProjectionStop> {
    owner
        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(
            u64::try_from(units).map_err(|_| size_overflow())?,
        )))
        .map_err(ProjectionStop::Owned)
}

fn size_overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}
