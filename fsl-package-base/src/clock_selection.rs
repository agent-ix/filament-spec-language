// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-640, FSpec FR-540: the refusal of a clock selection keyed by clock
//! name, and the clock kind each temporal profile reads.

use alloc::string::ToString;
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

fn canonical_clock_integer(value: &str) -> Option<i64> {
    let parsed = value.parse::<i64>().ok()?;
    (parsed.to_string() == value).then_some(parsed)
}

fn canonical_clock_number(
    number: &filament_contract_model::ClockExactNumber,
    positive: bool,
) -> bool {
    use filament_contract_model::ClockExactNumber;

    match number {
        ClockExactNumber::Integer { decimal } => {
            canonical_clock_integer(decimal).is_some_and(|value| !positive || value > 0)
        }
        ClockExactNumber::Rational {
            numerator,
            denominator,
        } => {
            let Some(numerator) = canonical_clock_integer(numerator) else {
                return false;
            };
            let Some(denominator) = canonical_clock_integer(denominator) else {
                return false;
            };
            if denominator <= 0 || (positive && numerator <= 0) {
                return false;
            }
            let mut left = numerator.unsigned_abs();
            let mut right = denominator as u64;
            while right != 0 {
                (left, right) = (right, left % right);
            }
            left == 1
        }
    }
}

/// The first member of `clock` that is empty, oversized, noncanonical or
/// outside its declared range (a non-positive `period`, a non-reduced
/// rational); `None` for a well-formed configuration.
pub fn clock_configuration_invalid_field(
    clock: &filament_contract_model::ClockConfiguration,
) -> Option<&'static str> {
    use filament_contract_model::ClockConfiguration;

    let valid_name =
        |value: &str| filament_semantic_value::selection::valid_selection_identity(value);
    match clock {
        ClockConfiguration::EventPosition { sequence_authority } => {
            (!valid_name(sequence_authority)).then_some("sequence_authority")
        }
        ClockConfiguration::FixedSample {
            epoch,
            period,
            unit,
        } => {
            if !canonical_clock_number(epoch, false) {
                Some("epoch")
            } else if !canonical_clock_number(period, true) {
                Some("period")
            } else if !valid_name(unit) {
                Some("unit")
            } else {
                None
            }
        }
        ClockConfiguration::TimestampedEvent { timestamp_unit } => {
            (!valid_name(timestamp_unit)).then_some("timestamp_unit")
        }
        ClockConfiguration::Timed { unit } => (!valid_name(unit)).then_some("unit"),
    }
}
