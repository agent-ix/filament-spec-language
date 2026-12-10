// SPDX-License-Identifier: AGPL-3.0-or-later
//! Values the checker carries from a package reader to a later reader of the
//! same package without naming their wire types.

use filament_contract_model::{CheckedTemporalIntervalSource, ClockConfiguration};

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

/// What the check reads of a clock role's configuration (FR-640): its kind,
/// and the unit of the kinds a clause converts to.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClockFact {
    /// A semantic-event sequence.
    EventPosition,
    /// A fixed sample sequence.
    FixedSample,
    /// Timestamped events.
    TimestampedEvent {
        /// The timestamp unit's name.
        unit: String,
    },
    /// A role clock of a timed clause.
    Timed {
        /// The clock unit's name.
        unit: String,
    },
}

impl ClockFact {
    /// The `kind` tag of the configuration's wire form.
    pub(crate) fn kind(&self) -> &'static str {
        match self {
            Self::EventPosition => "event_position",
            Self::FixedSample => "fixed_sample",
            Self::TimestampedEvent { .. } => "timestamped_event",
            Self::Timed { .. } => "timed",
        }
    }
}

impl From<&ClockConfiguration> for ClockFact {
    fn from(configuration: &ClockConfiguration) -> Self {
        match configuration {
            ClockConfiguration::EventPosition { .. } => Self::EventPosition,
            ClockConfiguration::FixedSample { .. } => Self::FixedSample,
            ClockConfiguration::TimestampedEvent { timestamp_unit } => Self::TimestampedEvent {
                unit: timestamp_unit.to_string(),
            },
            ClockConfiguration::Timed { unit } => Self::Timed {
                unit: unit.to_string(),
            },
        }
    }
}
