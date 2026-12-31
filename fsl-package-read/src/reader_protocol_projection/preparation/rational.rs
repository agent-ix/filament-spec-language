// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-226: the literal reader's Rational under the caller's bounds and live
//! storage owner.

use ix_trace_rs::implements;

use filament_exact::{Bounds, Integer, Rational, Stop, StorageBudget};

/// Normalize `numerator/denominator` under the caller's `bounds` and
/// `storage`. A zero denominator is the literal reader's no-projection
/// policy; a stop is returned unchanged.
#[implements("FR-226-AC-17", "FR-226-AC-18")]
pub(crate) fn construct(
    numerator: &Integer,
    denominator: &Integer,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Rational>, Stop> {
    bounds.poll()?;
    if denominator.is_zero() {
        return Ok(None);
    }
    let normalized = Rational::from_parts(numerator, denominator, bounds)?;
    let workspace_bytes = numerator
        .copy_footprint()
        .bytes
        .saturating_add(denominator.copy_footprint().bytes);
    let _reservation = (workspace_bytes != 0)
        .then(|| storage.reserve(u64::try_from(workspace_bytes).unwrap_or(u64::MAX)))
        .transpose()?;
    normalized.checked_copy(bounds, storage).map(Some)
}

impl crate::input_preparation::InputPreparation<'_> {
    #[implements("FR-940-AC-67", "FR-940-AC-76", "FR-226-AC-18")]
    pub(crate) fn rational(
        &mut self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<Option<Rational>, crate::input_preparation::InputPreparationFailure> {
        Ok(construct(
            numerator,
            denominator,
            self.bounds(),
            self.storage_owner(),
        )?)
    }
}
