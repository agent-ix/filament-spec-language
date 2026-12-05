// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical scalar spellings shared by keys, proofs and accounting.

use alloc::string::{String, ToString};
use filament_canonical::{Error, Sink, Writer};
use filament_exact::{
    Integer, IntegerDecimalBudget, IntegerDecimalBudgetError, IntegerDecimalError, UnitId,
};
use ix_trace_rs::implements;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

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
