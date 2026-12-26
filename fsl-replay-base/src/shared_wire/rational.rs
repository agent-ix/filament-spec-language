// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked-package v2 `Rational` object `{numerator, denominator}`, which
//! every certificate form writes its exact numbers in (FSpec FR-331, FR-418,
//! FR-652).

use std::sync::OnceLock;

use filament_exact::{Bounds, Cancel, Integer, Rational, StorageBudget, StorageClass, ValueLimits};
use serde_json::{json, Value};

use super::{closed_object, member, WireDefect, WireDefectKind};

/// Integer magnitude bits a serde impl may build.
pub(crate) const SERDE_INTEGER_BITS: u64 = 1 << 20;
/// Decimal digits a serde impl may spell or read.
pub(crate) const SERDE_DECIMAL_DIGITS: u64 = 1 << 18;
/// Text, scalar, scale, unit-edge and occurrence counts a serde impl may build.
pub(crate) const SERDE_TEXT_LIMIT: u64 = 1 << 24;
/// Live bytes a serde impl may hold at once.
pub(crate) const SERDE_STORAGE_BYTES: u64 = 1 << 28;

/// The fixed finite context of serde impls and of the no-context wire helpers
/// that cannot take a reader's route context. It serves those only: every
/// route operation takes its caller's bounds and storage. Threading the
/// reader context through these impls is a follow-up.
#[doc(hidden)]
pub fn serde_context() -> &'static (Bounds, StorageBudget) {
    static CONTEXT: OnceLock<(Bounds, StorageBudget)> = OnceLock::new();
    CONTEXT.get_or_init(|| {
        let limits = ValueLimits {
            integer_bits: SERDE_INTEGER_BITS,
            decimal_digits: SERDE_DECIMAL_DIGITS,
            scale_expansion: SERDE_TEXT_LIMIT,
            text_input_bytes: SERDE_TEXT_LIMIT,
            text_scalars: SERDE_TEXT_LIMIT,
            normalized_scalars: SERDE_TEXT_LIMIT,
            unit_edges: SERDE_TEXT_LIMIT,
            value_occurrences: SERDE_TEXT_LIMIT,
        };
        (
            Bounds::new(limits, Cancel::new()),
            StorageBudget::new(StorageClass::Workspace, SERDE_STORAGE_BYTES),
        )
    })
}

/// The reduced rational `numerator / denominator` under the fixed serde
/// limits; `None` for a zero denominator.
///
/// # Errors
/// The kernel stop of any other bound the construction meets.
pub(crate) fn rational_of(
    numerator: &Integer,
    denominator: &Integer,
) -> Result<Option<Rational>, filament_exact::Stop> {
    let (bounds, storage) = serde_context();
    match Rational::from_parts(numerator, denominator, bounds, storage) {
        Ok(rational) => Ok(Some(rational)),
        Err(filament_exact::Stop::Semantic(_)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// The rational `value / 1` of a small constant; `None` only when the
/// constant exceeds the fixed serde limits.
pub(crate) fn whole_rational(value: &Integer) -> Option<Rational> {
    rational_of(value, &Integer::one()).ok().flatten()
}

/// The `Rational` object: two canonical integer strings, the denominator
/// positive.
#[derive(Debug)]
pub struct RationalObject;

impl RationalObject {
    /// The object's members.
    pub const MEMBERS: [&'static str; 2] = ["denominator", "numerator"];

    /// The written object, its parts spelled under the caller's bounds.
    ///
    /// # Errors
    /// The kernel stop when a part or its spelling exceeds a bound.
    pub fn value(
        rational: &Rational,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Value, filament_exact::Stop> {
        let denominator = rational.denominator().to_decimal_text(bounds, storage)?;
        let numerator = rational.numerator().to_decimal_text(bounds, storage)?;
        Ok(json!({
            "denominator": denominator.as_str(),
            "numerator": numerator.as_str(),
        }))
    }

    /// The rational `value` spells, which must be in lowest terms.
    ///
    /// # Errors
    /// The outer error is the kernel stop the read raised under the caller's
    /// bounds; the inner one is [`WireDefect`] as [`Self::read_unreduced`]
    /// gives it, and `Invalid` at the object for a rational not in lowest terms.
    pub fn read(
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<Rational, WireDefect>, filament_exact::Stop> {
        Ok(
            parts(value, bounds, storage)?.and_then(|(numerator, denominator, reduced)| {
                if reduced.numerator() == &numerator && reduced.denominator() == &denominator {
                    Ok(reduced)
                } else {
                    Err(WireDefect::new("", WireDefectKind::Invalid))
                }
            }),
        )
    }

    /// The rational `value` spells, normalised: FSpec FR-652's certificate
    /// numbers need not be written reduced.
    ///
    /// # Errors
    /// The kernel stop the read raised (outer), or [`WireDefect`] for anything
    /// but the two members, each a canonical integer string, with a positive
    /// denominator (inner).
    pub fn read_unreduced(
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<Rational, WireDefect>, filament_exact::Stop> {
        Ok(parts(value, bounds, storage)?.map(|(_, _, reduced)| reduced))
    }
}

/// The written numerator and denominator, and their reduced rational, read
/// under the caller's bounds.
fn parts(
    value: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<(Integer, Integer, Rational), WireDefect>, filament_exact::Stop> {
    let map = match closed_object(value, &RationalObject::MEMBERS, &[]) {
        Ok(map) => map,
        Err(defect) => return Ok(Err(defect)),
    };
    let spelling = fsl_foundation::identity_text::WireLimits::new(bounds, storage);
    let integer = |name: &str| -> Result<Result<Integer, WireDefect>, filament_exact::Stop> {
        let text = match member(map, name).map(Value::as_str) {
            Ok(Some(text)) => text,
            Ok(None) => {
                return Ok(Err(WireDefect::new(
                    format!("/{name}"),
                    WireDefectKind::WrongKind,
                )))
            }
            Err(defect) => return Ok(Err(defect)),
        };
        Ok(spelling
            .parse_integer(text)?
            .ok_or_else(|| WireDefect::new(format!("/{name}"), WireDefectKind::Invalid)))
    };
    let numerator = match integer("numerator")? {
        Ok(numerator) => numerator,
        Err(defect) => return Ok(Err(defect)),
    };
    let denominator = match integer("denominator")? {
        Ok(denominator) => denominator,
        Err(defect) => return Ok(Err(defect)),
    };
    if denominator.is_zero() || denominator.is_negative() {
        return Ok(Err(WireDefect::new("", WireDefectKind::Invalid)));
    }
    let reduced = Rational::from_parts(&numerator, &denominator, bounds, storage)?;
    Ok(Ok((numerator, denominator, reduced)))
}

#[cfg(test)]
mod tests {
    use filament_exact::{Integer, Rational};
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::RationalObject;
    use crate::shared_wire::{WireDefect, WireDefectKind};

    fn rational(numerator: i64, denominator: i64) -> Rational {
        super::rational_of(&Integer::from(numerator), &Integer::from(denominator))
            .expect("within the fixture bounds")
            .expect("nonzero")
    }

    // The checked-package v2 `Rational`: `numerator` an `IntegerString`,
    // `denominator` a `PositiveIntegerString`.
    // FR-290-AC-9 is withdrawn and no FSL criterion governs this object; the
    // owning requirement is FSpec FR-331 (and FR-418, FR-652), so only it is
    // tagged.
    #[trace("FSpec-FR-331")]
    #[test]
    fn a_rational_object_is_two_canonical_integer_strings() {
        let (bounds, storage) = super::serde_context();
        let written = json!({"numerator": "-3", "denominator": "2"});
        assert_eq!(
            RationalObject::value(&rational(-3, 2), bounds, storage).unwrap(),
            written
        );
        assert_eq!(
            RationalObject::read(&written, bounds, storage).unwrap(),
            Ok(rational(-3, 2))
        );
        let unreduced = json!({"numerator": "2", "denominator": "4"});
        assert_eq!(
            RationalObject::read_unreduced(&unreduced, bounds, storage).unwrap(),
            Ok(rational(1, 2))
        );
        let defect = |pointer: &str, kind| {
            Err(WireDefect {
                pointer: pointer.to_owned(),
                kind,
            })
        };
        assert_eq!(
            RationalObject::read(&unreduced, bounds, storage).unwrap(),
            defect("", WireDefectKind::Invalid)
        );
        for (value, expected) in [
            (json!("1/2"), defect("", WireDefectKind::WrongKind)),
            (
                json!({"numerator": "1"}),
                defect("/denominator", WireDefectKind::Missing),
            ),
            (
                json!({"numerator": "1", "denominator": "2", "unit": "s"}),
                defect("/unit", WireDefectKind::UnknownMember),
            ),
            (
                json!({"numerator": 1, "denominator": "2"}),
                defect("/numerator", WireDefectKind::WrongKind),
            ),
            (
                json!({"numerator": "01", "denominator": "2"}),
                defect("/numerator", WireDefectKind::Invalid),
            ),
            (
                json!({"numerator": "1", "denominator": "+2"}),
                defect("/denominator", WireDefectKind::Invalid),
            ),
            (
                json!({"numerator": "1", "denominator": "0"}),
                defect("", WireDefectKind::Invalid),
            ),
            (
                json!({"numerator": "1", "denominator": "-2"}),
                defect("", WireDefectKind::Invalid),
            ),
        ] {
            assert_eq!(
                RationalObject::read_unreduced(&value, bounds, storage).unwrap(),
                expected,
                "{value}"
            );
            assert_eq!(
                RationalObject::read(&value, bounds, storage).unwrap(),
                expected,
                "{value}"
            );
        }
    }
}
