// SPDX-License-Identifier: AGPL-3.0-or-later
//! The evaluator's stop vocabulary: the kernel's [`Stop`] in `Result` and
//! [`Outcome`] form, and the size checks a loop makes before it grows.
//!
//! An operation that cannot produce a value stops with one [`Stop`]: a value
//! limit, a cancellation, a semantic refusal or undefined result, or a
//! physical storage failure. A cancellation is never a verdict; it is carried
//! as its own `Stop::Cancelled` and never recovered through another stop.

use filament_exact::{Bounds, LimitKind, Needed, Outcome, Refusal, SemanticStop, Stop, Undefined};

/// The outcome of a `Result` that failed with a [`Stop`].
pub fn from_stop<T>(result: Result<T, Stop>) -> Outcome<T> {
    match result {
        Ok(value) => Outcome::Completed(value),
        Err(stop) => Outcome::Stopped(stop),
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

/// The refusal or undefined result a stop carries, when it is one.
#[must_use]
pub const fn semantic(stop: &Stop) -> Option<&SemanticStop> {
    match stop {
        Stop::Semantic(semantic) => Some(semantic),
        Stop::ValueLimit { .. } | Stop::Cancelled { .. } | Stop::Physical(_) => None,
    }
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
