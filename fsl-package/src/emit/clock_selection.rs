// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-640, FSpec FR-540: the refusal of a clock selection keyed by clock
//! name, and the clock kind each temporal profile reads.

use crate::base::ClockSelectionRefusal;
use filament_checked::model::temporal::TemporalProfile;
use filament_contract_model::ClockConfiguration;

/// The `kind` tag of `clock`'s `TemporalBinding` wire form.
pub fn clock_kind(clock: &ClockConfiguration) -> &'static str {
    match clock {
        ClockConfiguration::EventPosition { .. } => "event_position",
        ClockConfiguration::FixedSample { .. } => "fixed_sample",
        ClockConfiguration::TimestampedEvent { .. } => "timestamped_event",
        ClockConfiguration::Timed { .. } => "timed",
    }
}

/// The `kind` of the clock configuration `profile` reads over a trace
/// subject (FR-640 "Inputs"); `None` for infinite-trace, which reads the
/// trace's own positions.
pub const fn profile_clock_kind(profile: TemporalProfile) -> Option<&'static str> {
    match profile {
        TemporalProfile::EventPositionFalseExtension => Some("event_position"),
        TemporalProfile::FixedSampleFalseExtension => Some("fixed_sample"),
        TemporalProfile::TimestampedEventFiniteWindow => Some("timestamped_event"),
        TemporalProfile::Timed => Some("timed"),
        TemporalProfile::InfiniteTrace => None,
    }
}

/// Whether `clock` is a model binding name (FR-233), which no clock
/// selection configures.
pub fn is_model_binding_name(clock: &str) -> bool {
    matches!(clock, "model-steps" | "model-time")
}
