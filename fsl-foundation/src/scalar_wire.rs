// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical scalar spellings shared by keys, proofs and accounting.

use alloc::string::{String, ToString};
use filament_canonical::{Error, Sink, Writer};
use filament_exact::{length_amount, LimitKind};
use filament_exact::{
    Bounds, Integer, Needed, Rational, SemanticStop, Stop, StorageBudget, UnitId,
};
use ix_trace_rs::implements;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// Read the exact `numerator[/denominator]` scalar spelling under the
/// caller's bounds and live storage.
///
/// # Errors
/// The kernel stop for a value limit, cancellation or storage refusal;
/// malformed scalar spellings and zero denominators return `Ok(None)`
/// without a value.
#[implements("FSpec-FR-322-AC-265", "FR-895-AC-52")]
pub fn rational(
    text: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Rational>, Stop> {
    let (numerator, denominator) = rational_parts(text);
    let integer = |text| match Integer::parse_canonical(text, bounds, storage) {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(SemanticStop::IntegerSpelling)) => Ok(None),
        Err(stop) => Err(stop),
    };
    let Some(numerator) = integer(numerator)? else {
        return Ok(None);
    };
    let Some(denominator) = integer(denominator)? else {
        return Ok(None);
    };
    if denominator.is_zero() {
        return Ok(None);
    }
    Rational::from_parts(&numerator, &denominator, bounds, storage).map(Some)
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

impl U64String {
    /// The one reading of canonical u64 text: ASCII digits, no sign and no
    /// leading zero. Every reader of a counter string uses this.
    #[implements("FSpec-FR-331-AC-78", "FSpec-FR-331-AC-79")]
    #[must_use]
    pub fn parse(text: &str) -> Option<u64> {
        text.parse::<u64>()
            .ok()
            .filter(|value| value.to_string() == text)
    }
}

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
        Self::parse(&text)
            .map(Self)
            .ok_or_else(|| serde::de::Error::custom("expected a canonical u64 string"))
    }
}

/// Why an integer could not be written as canonical decimal text.
#[derive(Debug)]
pub enum IntegerTextError {
    /// The canonical writer refused.
    Writer(Error),
    /// A value limit, cancellation or storage bound stopped the conversion.
    Stop(Stop),
}

impl From<Error> for IntegerTextError {
    fn from(error: Error) -> Self {
        Self::Writer(error)
    }
}

impl From<Stop> for IntegerTextError {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}

/// Write the canonical decimal-string integer under a caller's admitted capacity.
///
/// # Errors
/// The shared bounds, the byte bound or the live storage may refuse conversion.
#[implements("FR-120-AC-4", "FR-120-AC-16")]
pub fn integer<S: Sink + ?Sized>(
    value: &Integer,
    max_bytes: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
    writer: &mut Writer<'_, S>,
) -> Result<(), IntegerTextError> {
    writer.string(&integer_text(value, max_bytes, bounds, storage)?)?;
    Ok(())
}

/// Materialize canonical decimal text within the caller's admitted capacity.
///
/// # Errors
/// The same bound and storage refusals as [`integer`]; text past `max_bytes`
/// is a `text_input_bytes` value-limit stop naming `max_bytes`.
#[implements("FR-120-AC-4", "FR-120-AC-16")]
pub fn integer_text(
    value: &Integer,
    max_bytes: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, Stop> {
    let text = value.to_decimal_text(bounds, storage)?;
    let length = length_amount(text.as_str().len());
    if length > max_bytes {
        return Err(Stop::ValueLimit {
            limit: LimitKind::TextInputBytes,
            bound: max_bytes,
            needed: Needed::Exact(length),
        });
    }
    Ok(String::from(text.as_str()))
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
    use super::rational;
    use filament_exact::{
        Bounds, Cancel, Integer, LimitKind, Stop, StorageBudget, StorageClass, ValueLimits,
    };
    use ix_trace_rs::trace;

    fn context(integer_bits: u64) -> (Bounds, StorageBudget) {
        let bounds = Bounds::new(
            ValueLimits {
                integer_bits,
                decimal_digits: 64,
                scale_expansion: 64,
                text_input_bytes: 64,
                text_scalars: 64,
                normalized_scalars: 64,
                unit_edges: 64,
                value_occurrences: 64,
            },
            Cancel::new(),
        );
        (bounds, StorageBudget::new(StorageClass::Builder, 1 << 20))
    }

    #[test]
    #[trace("FR-895-AC-52", "FSpec-FR-322-AC-265")]
    fn rational_reads_the_exact_signed_fraction_and_refuses_malformed_spellings() {
        let (bounds, storage) = context(128);
        for (text, numerator, denominator) in [
            ("0", 0_i64, 1_i64),
            ("1", 1, 1),
            ("-3/2", -3, 2),
            ("6/4", 3, 2),
        ] {
            let value = rational(text, &bounds, &storage)
                .expect("within bounds")
                .expect("canonical spelling");
            assert_eq!(value.numerator(), &Integer::from(numerator), "{text}");
            assert_eq!(value.denominator(), &Integer::from(denominator), "{text}");
        }
        for text in ["", "01", "-0", "1//2", "1/0", "1.5", "+1"] {
            assert_eq!(rational(text, &bounds, &storage), Ok(None), "{text}");
        }
    }

    #[test]
    #[trace("FR-895-AC-58")]
    fn rational_stops_on_the_value_limit_before_numeric_allocation() {
        let (bounds, storage) = context(8);
        let stop = rational(
            "340282366920938463463374607431768211456/3",
            &bounds,
            &storage,
        )
        .expect_err("the numerator exceeds eight bits");
        assert!(matches!(
            stop,
            Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound: 8,
                ..
            }
        ));
        assert_eq!(storage.live(), 0);
    }
}
