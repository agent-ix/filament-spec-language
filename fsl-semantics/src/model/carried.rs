// SPDX-License-Identifier: AGPL-3.0-or-later
//! Values the checker carries from a package reader to a later reader of the
//! same package without naming their wire types.

use filament_contract_model::CheckedTemporalIntervalSource;

/// The authored source of one temporal interval, as the admitted package
/// carries it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CarriedIntervalSource(CheckedTemporalIntervalSource);

impl CarriedIntervalSource {
    /// The carried form of `source`.
    pub fn new(source: CheckedTemporalIntervalSource) -> Self {
        Self(source)
    }

    /// The interval's ordinal in the original source arena.
    pub fn source_ordinal(&self) -> u64 {
        self.0.source_ordinal
    }

    /// The start and end bytes of the written interval.
    pub fn region(&self) -> (u64, u64) {
        (self.0.region.start, self.0.region.end)
    }

    /// The package's own value.
    pub fn checked(&self) -> &CheckedTemporalIntervalSource {
        &self.0
    }
}
