// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retained configuration indices for the joint diagnostic history relation.

use filament_exact::{Charge, ChargePoint, Integer};
use fsl_foundation::budget::DiagnosticBudget;

use super::admission::ProjectionStop;
use crate::simulation::model::ModelKeyError;
use fsl_foundation::diagnostic::EncodingRefusal;

/// An index into the relation's separately owned configuration arena.
/// This is not a native message, instance, producer or delivery ordinal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ConfigurationIndex(pub(super) usize);

/// The request owner funds every growth and every actual worklist advance.
/// Candidate/context-extension charges belong to the expansion's one native
/// CandidateCount; pushing here neither resets nor creates that counter.
pub(super) struct Frontier<'a> {
    owner: &'a DiagnosticBudget,
    pending: Vec<ConfigurationIndex>,
}

impl<'a> Frontier<'a> {
    pub(super) fn new(owner: &'a DiagnosticBudget) -> Self {
        Self {
            owner,
            pending: Vec::new(),
        }
    }

    pub(super) fn push(&mut self, index: ConfigurationIndex) -> Result<(), ProjectionStop> {
        // One logical index/reference, irrespective of allocator capacity.
        self.owner.retain(8).map_err(ProjectionStop::Owned)?;
        let bytes = self
            .pending
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(core::mem::size_of::<ConfigurationIndex>()))
            .ok_or_else(size_overflow)?;
        self.pending.try_reserve_exact(1).map_err(|_| {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested: bytes,
            }))
        })?;
        self.pending.push(index);
        Ok(())
    }

    pub(super) fn pop(&mut self) -> Result<Option<ConfigurationIndex>, ProjectionStop> {
        if self.pending.is_empty() {
            return Ok(None);
        }
        self.owner
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(1u64)))
            .map_err(ProjectionStop::Owned)?;
        Ok(self.pending.pop())
    }
}

fn size_overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}
