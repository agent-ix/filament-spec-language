// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed kernel stops and the occurrence admission shared by collection builders.

use filament_exact::{
    Bounds, LimitKind, Needed, NumericMembershipFailure, Outcome, Refusal, SemanticStop, Stop,
    Undefined,
};

/// Preserve the caller's bounded numeric-membership stop.
pub fn membership_stop(failure: NumericMembershipFailure) -> Stop {
    match failure {
        NumericMembershipFailure::UnsupportedSize {
            measured_bits,
            limit_bits,
            ..
        } => Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: limit_bits,
            needed: Needed::Exact(measured_bits),
        },
        NumericMembershipFailure::Cancelled(cause) => Stop::Cancelled { cause },
    }
}

/// The `Result` form of an [`Outcome`].
///
/// # Errors
///
/// The stop the operation ended with.
pub fn into_stop<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// A semantic refusal as a stop.
#[must_use]
pub const fn refused(refusal: Refusal) -> Stop {
    Stop::Semantic(SemanticStop::Refused(refusal))
}

/// An undefined result as a stop.
#[must_use]
pub const fn undefined(cause: Undefined) -> Stop {
    Stop::Semantic(SemanticStop::Undefined(cause))
}

/// Admit `count` occurrences against the value-occurrence bound before a loop
/// or allocation sized by it, observing cancellation first.
///
/// # Errors
///
/// The cancellation observed, or the value-limit stop naming the bound and the
/// exact count that did not fit.
pub fn admit_occurrences(bounds: &Bounds, count: u64) -> Result<(), Stop> {
    bounds.poll()?;
    let bound = bounds.limits().value_occurrences;
    if count > bound {
        return Err(Stop::ValueLimit {
            limit: LimitKind::ValueOccurrences,
            bound,
            needed: Needed::Exact(count),
        });
    }
    Ok(())
}
