// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared bounded kernel conversions for command request and outcome adapters.

use filament_exact::{Bounds, Identifier, Integer, Rational, Stop, StorageBudget};

/// Render an integer's canonical decimal text under the caller's route bounds.
pub(crate) fn integer_text(
    value: &Integer,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, Stop> {
    Ok(value.to_decimal_text(bounds, storage)?.as_str().to_owned())
}

/// Parse a canonical integer; malformed spelling is `Ok(None)`, kernel stops
/// retain their original cause.
pub(crate) fn integer(
    text: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Integer>, Stop> {
    match Integer::parse_canonical(text, bounds, storage) {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(filament_exact::SemanticStop::IntegerSpelling)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// Normalize a rational under the caller's route bounds and storage owner.
pub(crate) fn rational(
    numerator: &Integer,
    denominator: &Integer,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Rational, Stop> {
    Rational::from_parts(numerator, denominator, bounds, storage)
}

/// Construct an identifier under the caller's route bounds and storage owner.
pub(crate) fn identifier(
    text: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Identifier, Stop> {
    Identifier::construct(text.to_owned(), bounds, storage)
}
