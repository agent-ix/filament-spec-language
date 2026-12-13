// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded codec extensions for the shared wire value types.

use crate::reference_codec::ReferenceScopeExt as _;
use crate::shared_wire::{
    closed_object, member, DbmBound, RationalObject, StateLocus, WireDefect, WireDefectKind,
    INFINITY,
};
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine as _;
use filament_exact::{Integer, Rational};
use fsl_eval::simulation::StateKey;
use ix_trace_rs::implements;
use serde_json::Value;

/// Internal operations on [`StateLocus`] used by higher replay layers.
#[doc(hidden)]
pub trait StateLocusExt: Sized {
    fn value_with(
        key: &StateKey,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, crate::reference_codec::ReferenceCodecError>;
    fn read_with<E: From<crate::reference_codec::ReferenceCodecError>>(
        value: &Value,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
        shape: impl Fn(WireDefect) -> E,
    ) -> Result<Self, E>;
    /// Read the existing locus spelling with original pre-admission for its
    /// decode buffer and both StateKey-owned shared allocations.
    fn read_with_budget<E: From<fsl_eval::simulation::model::ModelKeyError>>(
        value: &Value,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
        work: &mut impl FnMut(usize) -> Result<(), E>,
        defect: &mut impl FnMut(Option<&str>, WireDefectKind) -> Result<E, E>,
    ) -> Result<Self, E>;
}

impl StateLocusExt for StateLocus {
    fn value_with(
        key: &StateKey,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, crate::reference_codec::ReferenceCodecError> {
        let size = base64::encoded_len(key.as_bytes().len(), false)
            .ok_or_else(|| resources.resource_overflow())?;
        resources.resource_work(key.as_bytes().len())?;
        let mut encoded = resources.resource_vec::<u8>(size)?;
        encoded.resize(size, 0);
        let written = URL_SAFE_NO_PAD
            .encode_slice(key.as_bytes(), &mut encoded)
            .expect("the base64 owner's encoded_len supplies the exact capacity");
        resources.resource_poll()?;
        encoded.truncate(written);
        let text = String::from_utf8(encoded).expect("the base64 owner emits only ASCII");
        let mut map = serde_json::Map::new();
        resources.resource_put(&mut map, "key", Value::String(text))?;
        Ok(Value::Object(map))
    }
    fn read_with<E: From<crate::reference_codec::ReferenceCodecError>>(
        value: &Value,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
        shape: impl Fn(WireDefect) -> E,
    ) -> Result<Self, E> {
        resources.resource_work(1)?;
        if let Some(map) = value.as_object() {
            for name in map.keys() {
                resources.resource_work(name.len())?;
            }
        }
        let map = closed_object(value, &Self::MEMBERS, &[]).map_err(&shape)?;
        resources.resource_member("key", |resources| {
            let text = member(map, "key")
                .map_err(&shape)?
                .as_str()
                .ok_or_else(|| shape(WireDefect::new("/key", WireDefectKind::WrongKind)))?;
            resources.resource_work(text.len())?;
            let size = base64::decoded_len_estimate(text.len());
            let mut decoded = resources.resource_vec::<u8>(size)?;
            decoded.resize(size, 0);
            let written = URL_SAFE_NO_PAD
                .decode_slice(text, &mut decoded)
                .map_err(|_| shape(WireDefect::new("/key", WireDefectKind::Invalid)))?;
            resources.resource_poll()?;
            decoded.truncate(written);
            Ok(Self {
                key: StateKey::from_canonical_bytes(decoded),
            })
        })
    }
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    fn read_with_budget<E: From<fsl_eval::simulation::model::ModelKeyError>>(
        value: &Value,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
        work: &mut impl FnMut(usize) -> Result<(), E>,
        defect: &mut impl FnMut(Option<&str>, WireDefectKind) -> Result<E, E>,
    ) -> Result<Self, E> {
        use fsl_eval::simulation::model::ModelKeyError;
        let map = crate::shared_wire::closed_object_with(value, &Self::MEMBERS, &[], work, defect)?;
        work(4)?;
        let Some(text) = map["key"].as_str() else {
            return Err(defect(Some("key"), WireDefectKind::WrongKind)?);
        };
        work(text.len())?;
        let size = base64::decoded_len_estimate(text.len());
        // Exact decoded length is bounded by this estimate; the base64 owner
        // still decides all spelling validity. Check the actual bytes below.
        let bytes = size
            .checked_mul(std::mem::size_of::<u8>())
            .ok_or_else(|| E::from(ModelKeyError::SizeOverflow))?;
        filament_exact::Reservation::reserve(budget, bytes)
            .map_err(|_| E::from(ModelKeyError::Denied))?;
        let mut decoded = Vec::new();
        decoded.try_reserve_exact(size).map_err(|_| {
            E::from(ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: bytes },
            ))
        })?;
        decoded.resize(size, 0);
        let written = match URL_SAFE_NO_PAD.decode_slice(text, &mut decoded) {
            Ok(written) => written,
            Err(_) => return Err(defect(Some("key"), WireDefectKind::Invalid)?),
        };
        work(1)?;
        if u64::try_from(written).map_or(true, |written| written > identity.input_bytes) {
            return Err(E::from(ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(
                    fsl_foundation::diagnostic::LimitExceeded::new(
                        fsl_foundation::Setting::IdentityInputBytes,
                        identity.input_bytes,
                        written as u128,
                    ),
                ),
            )));
        }
        decoded.truncate(written);
        fsl_eval::simulation::model::from_canonical_bytes_with_budget(decoded, budget, cancel)
            .map(Self::from)
            .map_err(E::from)
    }
}

/// Internal operations on [`RationalObject`] used by higher replay layers.
#[doc(hidden)]
pub trait RationalObjectExt: Sized {
    fn value_with(
        rational: &Rational,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, crate::reference_codec::ReferenceCodecError>;
    fn read_with<E: From<crate::reference_codec::ReferenceCodecError>>(
        value: &Value,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
        shape: impl Fn(WireDefect) -> E,
    ) -> Result<Rational, E>;
}

impl RationalObjectExt for RationalObject {
    fn value_with(
        rational: &Rational,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, crate::reference_codec::ReferenceCodecError> {
        let mut map = serde_json::Map::new();
        for (name, integer) in [
            ("denominator", rational.denominator()),
            ("numerator", rational.numerator()),
        ] {
            let text = resources.resource_member(name, |r| r.resource_decimal(integer))?;
            resources.resource_put(&mut map, name, Value::String(text))?;
        }
        Ok(Value::Object(map))
    }
    fn read_with<E: From<crate::reference_codec::ReferenceCodecError>>(
        value: &Value,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
        shape: impl Fn(WireDefect) -> E,
    ) -> Result<Rational, E> {
        resources.resource_work(1)?;
        if let Some(map) = value.as_object() {
            for name in map.keys() {
                let work = name
                    .len()
                    .checked_mul(Self::MEMBERS.len())
                    .ok_or_else(|| resources.resource_overflow())?;
                resources.resource_work(work)?;
            }
        }
        let map = closed_object(value, &Self::MEMBERS, &[]).map_err(&shape)?;
        let mut integer = |name: &str| {
            resources.resource_member(name, |resources| {
                let text = member(map, name).map_err(&shape)?.as_str().ok_or_else(|| {
                    shape(WireDefect::new(
                        format!("/{name}"),
                        WireDefectKind::WrongKind,
                    ))
                })?;
                resources.resource_integer(text)?.ok_or_else(|| {
                    shape(WireDefect::new(format!("/{name}"), WireDefectKind::Invalid))
                })
            })
        };
        let numerator = integer("numerator")?;
        let denominator = integer("denominator")?;
        resources.resource_work(1)?;
        if denominator.is_zero() || denominator.is_negative() {
            return Err(shape(WireDefect::new("", WireDefectKind::Invalid)));
        }
        if !resources.resource_coprime(&numerator, &denominator)? {
            return Err(shape(WireDefect::new("", WireDefectKind::Invalid)));
        }
        if denominator == Integer::one() {
            Ok(Rational::from_integer(numerator))
        } else {
            Err(resources.resource_rational_unavailable().into())
        }
    }
}

/// Internal operations on [`DbmBound`] used by higher replay layers.
#[doc(hidden)]
pub trait DbmBoundExt: Sized {
    fn value_with(
        bound: Option<(&Integer, bool)>,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, crate::reference_codec::ReferenceCodecError>;
    fn read_with<E: From<crate::reference_codec::ReferenceCodecError>>(
        value: &Value,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
        shape: impl Fn(WireDefect) -> E,
    ) -> Result<Self, E>;
}

impl DbmBoundExt for DbmBound {
    fn value_with(
        bound: Option<(&Integer, bool)>,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, crate::reference_codec::ReferenceCodecError> {
        resources.resource_work(1)?;
        let Some((bound, strict)) = bound else {
            return Ok(Value::String(resources.resource_text(INFINITY)?));
        };
        let mut map = serde_json::Map::new();
        let text = resources.resource_member("bound", |r| r.resource_decimal(bound))?;
        resources.resource_put(&mut map, "bound", Value::String(text))?;
        resources.resource_put(&mut map, "strict", Value::Bool(strict))?;
        Ok(Value::Object(map))
    }
    fn read_with<E: From<crate::reference_codec::ReferenceCodecError>>(
        value: &Value,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
        shape: impl Fn(WireDefect) -> E,
    ) -> Result<Self, E> {
        resources.resource_work(1)?;
        if let Some(text) = value.as_str() {
            resources.resource_work(text.len().max(INFINITY.len()))?;
            if text == INFINITY {
                return Ok(Self(None));
            }
        }
        if let Some(map) = value.as_object() {
            for name in map.keys() {
                let work = name
                    .len()
                    .checked_mul(Self::MEMBERS.len())
                    .ok_or_else(|| resources.resource_overflow())?;
                resources.resource_work(work)?;
            }
        }
        let map = closed_object(value, &Self::MEMBERS, &[]).map_err(&shape)?;
        let bound = resources.resource_member("bound", |resources| {
            let text = member(map, "bound")
                .map_err(&shape)?
                .as_str()
                .ok_or_else(|| shape(WireDefect::new("/bound", WireDefectKind::WrongKind)))?;
            resources
                .resource_integer(text)?
                .ok_or_else(|| shape(WireDefect::new("/bound", WireDefectKind::Invalid)))
        })?;
        resources.resource_work(1)?;
        let strict = member(map, "strict")
            .map_err(&shape)?
            .as_bool()
            .ok_or_else(|| shape(WireDefect::new("/strict", WireDefectKind::WrongKind)))?;
        Ok(Self(Some((bound, strict))))
    }
}
