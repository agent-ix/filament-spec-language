// SPDX-License-Identifier: AGPL-3.0-or-later
//! Copies introduced by borrowing the original native projection request.

use super::{AssessedRootDraft, ProjectionRefusal};
use filament_exact::{Bounds, Needed, PhysicalStop, Stop, StorageLease};
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_foundation::identity_text::WireLimits;
use ix_trace_rs::implements;

pub(super) struct Copies<'a> {
    bounds: &'a Bounds,
    storage: StorageLease,
}

impl<'a> Copies<'a> {
    pub(super) fn new(wire: &WireLimits<'a>) -> Result<Self, ProjectionRefusal> {
        Ok(Self {
            bounds: wire.bounds,
            storage: wire
                .storage
                .reserve(0)
                .map_err(ProjectionRefusal::Retention)?,
        })
    }

    #[implements("FSpec-FR-331-AC-87")]
    pub(super) fn text(&mut self, value: &str) -> Result<String, ProjectionRefusal> {
        self.bounds.poll().map_err(ProjectionRefusal::Retention)?;
        let bytes = self
            .storage
            .bytes()
            .checked_add(filament_exact::length_amount(value.len()))
            .ok_or(ProjectionRefusal::Retention(Stop::Physical(
                PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                },
            )))?;
        self.storage
            .resize(bytes)
            .map_err(ProjectionRefusal::Retention)?;
        let mut copied = String::new();
        copied.try_reserve_exact(value.len()).map_err(|_| {
            ProjectionRefusal::Retention(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: value.len(),
            }))
        })?;
        copied.push_str(value);
        Ok(copied)
    }

    #[implements("FSpec-FR-331-AC-87")]
    pub(super) fn root(
        &mut self,
        value: &AssessedRootDraft,
    ) -> Result<AssessedRootDraft, ProjectionRefusal> {
        let observation = value
            .observation
            .as_ref()
            .map(|observation| {
                Ok::<_, ProjectionRefusal>(ObservationIdentity {
                    authority: self.text(&observation.authority)?,
                    identity: self.text(&observation.identity)?,
                })
            })
            .transpose()?;
        self.bounds.poll().map_err(ProjectionRefusal::Retention)?;
        Ok(AssessedRootDraft {
            observation,
            object: value.object.clone(),
        })
    }
}
