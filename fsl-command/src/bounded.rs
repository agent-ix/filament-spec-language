// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared bounded kernel conversions for command request and outcome adapters.

use filament_exact::{Bounds, Identifier, Integer, Rational, Stop};

/// Render an integer's canonical decimal text under the caller's route bounds.
pub(crate) fn integer_text(value: &Integer, bounds: &Bounds) -> Result<String, Stop> {
    let mut output = Vec::new();
    value.write_canonical_decimal(&mut output, bounds)?;
    Ok(String::from_utf8(output).expect("canonical decimal output is UTF-8"))
}

/// Parse a canonical integer; malformed spelling is `Ok(None)`, kernel stops
/// retain their original cause.
pub(crate) fn integer(text: &str, bounds: &Bounds) -> Result<Option<Integer>, Stop> {
    match Integer::parse_canonical(text, bounds) {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(filament_exact::SemanticStop::IntegerSpelling)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// Normalize a rational under the caller's route bounds.
pub(crate) fn rational(
    numerator: &Integer,
    denominator: &Integer,
    bounds: &Bounds,
) -> Result<Rational, Stop> {
    Rational::from_parts(numerator, denominator, bounds)
}

/// Construct an identifier under the caller's route bounds and storage owner.
pub(crate) fn identifier(text: String, bounds: &Bounds) -> Result<Identifier, Stop> {
    Identifier::construct_unmetered(text, bounds)
}
