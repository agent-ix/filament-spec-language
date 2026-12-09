// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical scalar spellings shared by keys, proofs and accounting.

use alloc::string::{String, ToString};
use filament_canonical::{Error, Sink, Writer};
use filament_exact::{
    Integer, IntegerDecimalBudget, IntegerDecimalBudgetError, IntegerDecimalError,
    IntegerParseError, IntegerReserveError, Rational, RationalReserveError, Reservation, UnitId,
};
use ix_trace_rs::implements;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// Read the existing exact `numerator[/denominator]` scalar spelling.
/// This preserves the legacy unmetered scalar owner policy.
#[implements("FSpec-FR-322-AC-265", "FR-895-AC-52")]
pub fn rational(text: &str) -> Option<Rational> {
    let (numerator, denominator) = rational_parts(text);
    Rational::new(
        numerator.parse::<Integer>().ok()?,
        denominator.parse::<Integer>().ok()?,
    )
    .ok()
}

/// Read the same spelling through the caller's original numeric reservation.
///
/// # Errors
/// Returns the actual reservation or allocator refusal; malformed scalar
/// spellings and zero denominators return `Ok(None)` without a value.
#[implements("FR-895-AC-52")]
pub fn rational_reserved(
    text: &str,
    reservation: &mut (impl Reservation + ?Sized),
) -> Result<Option<Rational>, IntegerReserveError> {
    let scan = u64::try_from(text.len()).map_err(|_| IntegerReserveError::Allocation {
        requested: usize::MAX,
    })?;
    reservation.mechanical_work(scan)?;
    let (numerator, denominator) = rational_parts(text);
    let mut integer = |text| match Integer::parse_reserved(text, reservation) {
        Ok(value) => Ok(Some(value)),
        Err(IntegerParseError::NonCanonical(_)) => Ok(None),
        Err(IntegerParseError::Reserve(error)) => Err(error),
    };
    let Some(numerator) = integer(numerator)? else {
        return Ok(None);
    };
    let Some(denominator) = integer(denominator)? else {
        return Ok(None);
    };
    match Rational::new_reserved(&numerator, &denominator, reservation) {
        Ok(value) => Ok(Some(value)),
        Err(RationalReserveError::ZeroDenominator(_)) => Ok(None),
        Err(RationalReserveError::Reserve(error)) => Err(error),
    }
}

#[implements("FSpec-FR-322-AC-265", "FR-895-AC-52")]
fn rational_parts(text: &str) -> (&str, &str) {
    text.split_once('/').unwrap_or((text, "1"))
}

/// A canonical unsigned 64-bit decimal string, including zero and `u64::MAX`.
///
/// JSON numbers, signs, leading zeroes and overflowing strings are refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct U64String(
    /// The exact native counter value.
    pub u64,
);

impl Serialize for U64String {
    #[implements("FSpec-FR-331-AC-78", "FSpec-FR-331-AC-79")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.0.to_string())
    }
}

impl<'de> Deserialize<'de> for U64String {
    #[implements("FSpec-FR-331-AC-78", "FSpec-FR-331-AC-79")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let text = String::deserialize(decoder)?;
        let value = text.parse::<u64>().map_err(serde::de::Error::custom)?;
        if value.to_string() != text {
            return Err(serde::de::Error::custom("expected a canonical u64 string"));
        }
        Ok(Self(value))
    }
}

/// Write the canonical decimal-string integer under a caller's admitted capacity.
///
/// # Errors
/// The caller's decimal budget, byte bound or allocation may refuse conversion.
#[implements("FR-120-AC-4", "FR-120-AC-16")]
pub fn integer<S: Sink + ?Sized>(
    value: &Integer,
    max_bytes: u64,
    budget: Option<&mut dyn IntegerDecimalBudget>,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    writer.string(&integer_text(value, max_bytes, budget)?)
}

/// Materialize canonical decimal text within the caller's admitted capacity.
///
/// # Errors
/// The same decimal budget, byte bound and allocation refusals as [`integer`].
#[implements("FR-120-AC-4", "FR-120-AC-16")]
pub fn integer_text(
    value: &Integer,
    max_bytes: u64,
    budget: Option<&mut dyn IntegerDecimalBudget>,
) -> Result<String, Error> {
    let limit = usize::try_from(max_bytes).unwrap_or(usize::MAX);
    match budget {
        Some(budget) => value.try_to_decimal_string_with_budget(limit, budget),
        None => value
            .try_to_decimal_string(limit)
            .map_err(IntegerDecimalBudgetError::Decimal),
    }
    .map_err(|error| match error {
        IntegerDecimalBudgetError::Denied => Error::ReservationDenied { requested: 0 },
        IntegerDecimalBudgetError::Decimal(IntegerDecimalError::Allocation { requested }) => {
            Error::Allocation { requested }
        }
        IntegerDecimalBudgetError::Decimal(IntegerDecimalError::ByteLimit { required, limit }) => {
            Error::Limit(filament_canonical::LimitExceeded {
                kind: filament_canonical::LimitKind::CanonicalBytes,
                bound: u64::try_from(limit).unwrap_or(u64::MAX),
                required: u64::try_from(required).unwrap_or(u64::MAX),
            })
        }
        IntegerDecimalBudgetError::Decimal(IntegerDecimalError::OutputSizeOverflow) => {
            Error::Allocation {
                requested: usize::MAX,
            }
        }
    })
}

/// Write a declared or compound unit; the caller owns integer charging and cancellation.
///
/// # Errors
/// Structural unit failure or any refusal of the canonical writer/integer callback.
#[implements("FR-120-AC-16")]
pub fn unit<S: Sink + ?Sized>(
    unit: Option<&UnitId>,
    writer: &mut Writer<'_, S>,
    mut integer: impl FnMut(&Integer, &mut Writer<'_, S>) -> Result<(), Error>,
) -> Result<(), Error> {
    let Some(unit) = unit else {
        return writer.null();
    };
    writer.begin_array()?;
    if let Some(node) = unit.declared_key() {
        writer.string("declared")?;
        crate::node_wire::encode_node_key(node, writer)?;
    } else {
        let terms = unit
            .compound_terms()
            .ok_or_else(|| Error::Serialize("unit has no structural descriptor".to_string()))?;
        writer.string("compound")?;
        writer.begin_array()?;
        for (node, exponent) in terms {
            writer.begin_object()?;
            writer.name("exponent")?;
            integer(exponent, writer)?;
            writer.name("unit")?;
            crate::node_wire::encode_node_key(node, writer)?;
            writer.end_object()?;
        }
        writer.end_array()?;
    }
    writer.end_array()
}

/// Exact FR-207 index spelling: safe JSON integers, otherwise canonical decimal strings.
pub mod runtime_index {
    use alloc::string::ToString;
    use core::fmt;
    use ix_trace_rs::implements;
    use serde::{Deserializer, Serializer};
    const MAX_SAFE: u64 = 9_007_199_254_740_991;
    #[implements("FSpec-FR-331-AC-87")]
    /// Write the exact index using the declared scalar spelling.
    pub fn serialize<S: Serializer>(value: &u64, serializer: S) -> Result<S::Ok, S::Error> {
        if *value <= MAX_SAFE {
            serializer.serialize_u64(*value)
        } else {
            serializer.serialize_str(&value.to_string())
        }
    }
    #[implements("FSpec-FR-331-AC-87")]
    /// Read only the canonical index spelling.
    pub fn deserialize<'de, D: Deserializer<'de>>(decoder: D) -> Result<u64, D::Error> {
        struct Index;
        impl<'de> serde::de::Visitor<'de> for Index {
            type Value = u64;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a safe integer or canonical high u64 string")
            }
            fn visit_u64<E: serde::de::Error>(self, value: u64) -> Result<u64, E> {
                if value <= MAX_SAFE {
                    Ok(value)
                } else {
                    Err(E::custom("unsafe numeric index"))
                }
            }
            fn visit_str<E: serde::de::Error>(self, text: &str) -> Result<u64, E> {
                let value = text.parse::<u64>().map_err(E::custom)?;
                if value > MAX_SAFE && value.to_string() == text {
                    Ok(value)
                } else {
                    Err(E::custom("noncanonical index string"))
                }
            }
        }
        decoder.deserialize_any(Index)
    }
}

/// Native-size counterpart of the shared safe-number/high-string index codec.
pub mod runtime_usize {
    use serde::{Deserializer, Serializer};
    /// Write the exact index using the declared scalar spelling.
    pub fn serialize<S: Serializer>(value: &usize, serializer: S) -> Result<S::Ok, S::Error> {
        let value = u64::try_from(*value).map_err(serde::ser::Error::custom)?;
        super::runtime_index::serialize(&value, serializer)
    }
    /// Read only the canonical index spelling.
    pub fn deserialize<'de, D: Deserializer<'de>>(decoder: D) -> Result<usize, D::Error> {
        usize::try_from(super::runtime_index::deserialize(decoder)?)
            .map_err(serde::de::Error::custom)
    }
}
/// Ordered semantic-location indices use the same exact scalar codec.
pub mod runtime_usize_list {
    use alloc::vec::Vec;
    use serde::ser::SerializeSeq;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    #[derive(Serialize, Deserialize)]
    struct Index(#[serde(with = "super::runtime_usize")] usize);
    /// Write the exact index using the declared scalar spelling.
    pub fn serialize<S: Serializer>(values: &[usize], serializer: S) -> Result<S::Ok, S::Error> {
        let mut list = serializer.serialize_seq(Some(values.len()))?;
        for &value in values {
            list.serialize_element(&Index(value))?;
        }
        list.end()
    }
    /// Read only the canonical index spelling.
    pub fn deserialize<'de, D: Deserializer<'de>>(decoder: D) -> Result<Vec<usize>, D::Error> {
        Vec::<Index>::deserialize(decoder).map(|values| values.into_iter().map(|v| v.0).collect())
    }
}

#[cfg(test)]
mod rational_spelling_tests {
    use super::{rational, rational_reserved};
    use filament_exact::{Integer, IntegerReserveError, Rational, Reservation, ReservationDenied};
    use ix_trace_rs::trace;

    #[derive(Default)]
    struct OriginalReservation {
        work: u64,
        reserves: usize,
        deny_work: bool,
        deny_storage: bool,
    }
    impl Reservation for OriginalReservation {
        fn reserve(&mut self, _: usize) -> Result<(), ReservationDenied> {
            self.reserves += 1;
            if self.deny_storage {
                Err(ReservationDenied)
            } else {
                Ok(())
            }
        }
        fn mechanical_work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.work += units;
            if self.deny_work {
                Err(ReservationDenied)
            } else {
                Ok(())
            }
        }
    }

    #[test]
    #[trace("FR-895-AC-52", "FSpec-FR-322-AC-265")]
    fn reserved_rational_retains_original_scalar_spelling_and_exact_signed_fraction() {
        for (text, numerator, denominator) in [
            ("0", 0_i64, 1_i64),
            ("1", 1, 1),
            ("-3/2", -3, 2),
            ("6/4", 3, 2),
            ("3/-2", -3, 2),
        ] {
            let expected =
                Rational::new(Integer::from(numerator), Integer::from(denominator)).unwrap();
            let mut original = OriginalReservation::default();
            assert_eq!(rational(text), Some(expected.clone()));
            assert_eq!(
                rational_reserved(text, &mut original).unwrap(),
                Some(expected)
            );
            assert!(original.work > 0);
        }
        for text in ["", "01", "-0", "1//2", "1/0", "1.5", "+1"] {
            assert!(rational(text).is_none(), "{text}");
            assert!(
                rational_reserved(text, &mut OriginalReservation::default())
                    .unwrap()
                    .is_none(),
                "{text}"
            );
        }
    }

    #[test]
    #[trace("FR-895-AC-58")]
    fn reserved_rational_stops_on_original_work_or_storage_before_numeric_allocation() {
        let mut work = OriginalReservation {
            deny_work: true,
            ..Default::default()
        };
        assert_eq!(
            rational_reserved("1/2", &mut work),
            Err(IntegerReserveError::Denied)
        );
        assert_eq!(work.reserves, 0);
        let mut storage = OriginalReservation {
            deny_storage: true,
            ..Default::default()
        };
        assert_eq!(
            rational_reserved("340282366920938463463374607431768211456/3", &mut storage),
            Err(IntegerReserveError::Denied)
        );
        assert_eq!(storage.reserves, 1);
        assert!(storage.work > 0);
    }
}
