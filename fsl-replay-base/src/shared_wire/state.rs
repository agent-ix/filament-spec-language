// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-331's State locus `{key}` and the one spelling of a state key.

use crate::reference_codec::ReferenceScopeExt as _;
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine as _;
use fsl_eval::simulation::StateKey;
use ix_trace_rs::implements;
use serde::de::{Deserialize, Deserializer, Error as _};
use serde::ser::{Serialize, SerializeStruct, Serializer};
use serde_json::Value;

use super::{closed_object, member, unique_object, WireDefect, WireDefectKind};

/// The wire spelling of a state key: the unpadded base64url of its canonical
/// octets (FSpec FR-181, FR-331).
pub fn state_key_text(key: &StateKey) -> String {
    URL_SAFE_NO_PAD.encode(key.as_bytes())
}

/// The state key `text` spells, `None` where `text` is not the canonical
/// unpadded base64url spelling of any octets.
pub fn state_key_from_text(text: &str) -> Option<StateKey> {
    URL_SAFE_NO_PAD
        .decode(text)
        .ok()
        .map(StateKey::from_canonical_bytes)
}

/// FSpec FR-331's State locus `{key}`. Reading it checks the spelling, not
/// membership in a model.
///
/// filament:canonical
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateLocus {
    key: StateKey,
}

impl StateLocus {


    /// The locus's members.
    pub const MEMBERS: [&'static str; 1] = ["key"];

    /// The state's key.
    pub fn key(&self) -> &StateKey {
        &self.key
    }

    /// The state's key, taken.
    pub fn into_key(self) -> StateKey {
        self.key
    }

    /// The written `key` member.
    pub fn key_text(&self) -> String {
        state_key_text(&self.key)
    }

    /// The locus `value` holds.
    ///
    /// # Errors
    /// [`WireDefect`] for anything but `{key}` with a canonical unpadded
    /// base64url `key`.
    pub fn read(value: &Value) -> Result<Self, WireDefect> {
        let map = closed_object(value, &Self::MEMBERS, &[])?;
        let text = member(map, "key")?
            .as_str()
            .ok_or_else(|| WireDefect::new("/key", WireDefectKind::WrongKind))?;
        state_key_from_text(text)
            .map(|key| Self { key })
            .ok_or_else(|| WireDefect::new("/key", WireDefectKind::Invalid))
    }
}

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
        let map = super::closed_object_with(value, &Self::MEMBERS, &[], work, defect)?;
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
                fsl_eval::simulation::EncodingRefusal::Allocation { requested: bytes },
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
                fsl_eval::simulation::EncodingRefusal::Limit(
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
            .map(|key| Self { key })
            .map_err(E::from)
    }
}

impl From<StateKey> for StateLocus {
    fn from(key: StateKey) -> Self {
        Self { key }
    }
}

impl From<&StateKey> for StateLocus {
    fn from(key: &StateKey) -> Self {
        Self { key: key.clone() }
    }
}

impl Serialize for StateLocus {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut object = serializer.serialize_struct("StateLocus", 1)?;
        object.serialize_field("key", &self.key_text())?;
        object.end()
    }
}

impl<'de> Deserialize<'de> for StateLocus {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        Self::read(&unique_object(decoder)?).map_err(D::Error::custom)
    }
}

#[cfg(test)]
mod tests {
    use fsl_eval::simulation::StateKey;
    use ix_trace_rs::implements;
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::StateLocus;
    use crate::shared_wire::{WireDefect, WireDefectKind};

    // FSpec FR-331: `[0,[]]` is the octets `5b 30 2c 5b 5d 5d`, whose unpadded
    // base64url is `WzAsW11d`.
    #[trace("FSpec-FR-331")]
    #[test]
    fn a_state_locus_is_the_key_object_both_ways() {
        let locus = StateLocus::from(StateKey::from_canonical_bytes(b"[0,[]]".to_vec()));
        let written = serde_json::to_value(&locus).expect("writes");
        assert_eq!(written, json!({"key": "WzAsW11d"}));
        assert_eq!(StateLocus::read(&written), Ok(locus.clone()));
        assert_eq!(
            serde_json::from_str::<StateLocus>(r#"{"key":"WzAsW11d"}"#).expect("reads"),
            locus
        );
    }

    #[trace("FR-290-AC-9")]
    #[test]
    fn a_state_locus_refuses_every_other_shape() {
        let defect = |pointer: &str, kind| {
            Err(WireDefect {
                pointer: pointer.to_owned(),
                kind,
            })
        };
        for (value, expected) in [
            (json!("WzAsW11d"), defect("", WireDefectKind::WrongKind)),
            (json!({}), defect("/key", WireDefectKind::Missing)),
            (
                json!({"key": "AA", "extra": 1}),
                defect("/extra", WireDefectKind::UnknownMember),
            ),
            (json!({"key": 1}), defect("/key", WireDefectKind::WrongKind)),
            // Padded, and with a non-zero unused trailing bit.
            (
                json!({"key": "AA=="}),
                defect("/key", WireDefectKind::Invalid),
            ),
            (
                json!({"key": "AB"}),
                defect("/key", WireDefectKind::Invalid),
            ),
        ] {
            assert_eq!(StateLocus::read(&value), expected, "{value}");
        }
        assert!(serde_json::from_str::<StateLocus>(r#"{"key":"AA","key":"AA"}"#).is_err());
    }
}
