// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101: the simulator state key, its typed canonical form and bytes.
//!
//! A `TransitionSystem` hands the engine a `quire_canonical::Encode` view of
//! a state (or a transition identity); this module is the one place that turns that view
//! into RFC 8785 JCS bytes. It never interprets the value beyond that: what the view
//! contains is the `TransitionSystem` implementer's concern (FSpec FR-181's
//! typed canonical form, in a real caller).

use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::Setting;
use quire_canonical::{Encode, Limits};
use std::sync::Arc;

use crate::simulation::model::encode::{Canonicalizer, Enc};

/// The limit the sampler's own draw preimage encodes under. A draw preimage
/// is five bounded decimal strings this crate builds itself, so it needs no
/// caller limit.
const DRAW_LIMITS: Limits = Limits::new(u64::MAX);

/// The full canonical state-key bytes a `TransitionSystem` implies for one
/// state, through `quire-canonical`. Two states are the same state to the
/// engine exactly when their full key bytes are equal (FR-101).
#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct StateKey(Arc<[u8]>);

impl StateKey {
    /// The wrapped canonical key bytes.
    pub fn as_bytes(&self) -> &[u8] {
        self.0.as_ref()
    }

    /// Construct a key from bytes already encoded as RFC 8785 JCS.
    pub fn from_canonical_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes.into())
    }

    /// Lowercase hexadecimal form of the complete canonical key bytes.
    pub fn hex(&self) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(self.0.len().saturating_mul(2));
        for byte in self.0.iter() {
            out.push(char::from(HEX[usize::from(byte >> 4)]));
            out.push(char::from(HEX[usize::from(byte & 0x0f)]));
        }
        out
    }
}

impl From<Vec<u8>> for StateKey {
    fn from(bytes: Vec<u8>) -> Self {
        Self::from_canonical_bytes(bytes)
    }
}

#[cfg(test)]
impl StateKey {
    fn shares_bytes_with(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

/// A `TransitionSystem::Key` or `TransitionId` was not encoded under
/// `quire-canonical`: it has no RFC 8785 encoding (FR-101-AC-11), or its
/// canonical bytes reached the caller's `identity.input_bytes` limit
/// (FR-259 B4). `TransitionSystem` is a public trait any downstream crate
/// implements, so both are caller defects the engine refuses, not internal
/// invariant breaks: unlike the sampler's own draw preimage (bounded decimal
/// strings this crate builds itself), a `Key` or `TransitionId` is
/// implementer-supplied.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum EncodingRefusal {
    /// No RFC 8785 encoding exists for the value: for example an integer
    /// outside the exact-double range, a non-finite float, a non-string map
    /// key, or events written out of order.
    #[error("no RFC 8785 encoding: {0}")]
    NoEncoding(String),
    /// The value's canonical bytes would exceed `identity.input_bytes`.
    #[error("{0}")]
    Limit(LimitExceeded),
    /// A heap reservation for the value's canonical bytes failed (FR-259
    /// Behavior 6): `resource_exhausted`/`allocation-failed`, with no limit
    /// and no setting, never a value with no encoding.
    #[error("resource_exhausted/allocation-failed: {requested} bytes")]
    Allocation {
        /// The size in bytes of the reservation that failed.
        requested: usize,
    },
}

impl EncodingRefusal {
    /// `error` from encoding under `identity`: the refusal of a caller that
    /// encodes keys itself, as EN-1's retained graph does.
    pub fn of(error: &quire_canonical::Error, identity: IdentityLimits) -> Self {
        match error {
            quire_canonical::Error::Limit(limit) => Self::Limit(LimitExceeded::new(
                Setting::IdentityInputBytes,
                identity.input_bytes,
                u128::from(limit.required),
            )),
            quire_canonical::Error::Allocation { requested } => Self::Allocation {
                requested: *requested,
            },
            other => Self::NoEncoding(other.to_string()),
        }
    }
}

/// `value`'s RFC 8785 canonical state-key bytes and full key identity.
///
/// # Errors
///
/// [`EncodingRefusal`] when `value` has no RFC 8785 encoding.
pub(crate) fn state_key(
    value: &impl Encode,
    identity: IdentityLimits,
) -> Result<(Vec<u8>, StateKey), EncodingRefusal> {
    let bytes = quire_canonical::to_vec(value, Limits::new(identity.input_bytes))
        .map_err(|error| EncodingRefusal::of(&error, identity))?;
    Ok((bytes.clone(), StateKey::from_canonical_bytes(bytes)))
}

/// `value`'s full RFC 8785 canonical state-key bytes.
pub(crate) fn canonical_state_key(
    value: &impl Encode,
    identity: IdentityLimits,
) -> Result<StateKey, EncodingRefusal> {
    quire_canonical::to_vec(value, Limits::new(identity.input_bytes))
        .map(StateKey::from_canonical_bytes)
        .map_err(|error| EncodingRefusal::of(&error, identity))
}

/// [`canonical_state_key`] of the typed canonical form `value`, written by
/// `canonical`.
pub(crate) fn canonical_state_key_of(
    canonical: &Canonicalizer,
    value: &Enc,
    identity: IdentityLimits,
) -> Result<StateKey, EncodingRefusal> {
    canonical
        .to_vec(value, Limits::new(identity.input_bytes))
        .map(StateKey::from_canonical_bytes)
        .map_err(|error| EncodingRefusal::of(&error, identity))
}

/// `value`'s RFC 8785 canonical bytes, used to order transition identities
/// (FR-101).
///
/// # Errors
///
/// [`EncodingRefusal`] when `value` has no RFC 8785 encoding.
pub(crate) fn canonical_bytes(
    value: &impl Encode,
    identity: IdentityLimits,
) -> Result<Vec<u8>, EncodingRefusal> {
    quire_canonical::to_vec(value, Limits::new(identity.input_bytes))
        .map_err(|error| EncodingRefusal::of(&error, identity))
}

/// The SHA-256 digest of `value`'s RFC 8785 bytes, with no domain label in
/// the preimage (the sampler draw digest, FR-101). `value` is always a
/// `DrawPreimage` this crate builds itself: five decimal strings of `u64`
/// values, at most 20 digits each, so its canonical form is under 200 bytes
/// and is encoded with no byte bound of its own. Unlike [`state_key`]
/// and [`canonical_bytes`], whose values an implementer supplies, an
/// encoding failure here is an internal invariant break.
pub(crate) fn plain_digest(value: &impl Encode) -> [u8; 32] {
    *quire_canonical::sha256(value, DRAW_LIMITS)
        .unwrap_or_else(|error| panic!("a sampler draw preimage encodes: {error}"))
        .as_bytes()
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;
    use quire_canonical::{Encode, Sink, Writer};

    use super::*;

    /// FR-126-AC-32: cloning a retained state key shares its canonical byte
    /// storage instead of copying a graph-sized key.
    #[test]
    #[trace("FR-126-AC-32")]
    fn cloned_state_keys_share_canonical_bytes() {
        let key = StateKey::from_canonical_bytes(vec![1, 2, 3]);
        let clone = key.clone();
        assert!(key.shares_bytes_with(&clone));
        assert_eq!(key.as_bytes(), clone.as_bytes());
    }

    /// A recursive list `[1, [2, [3, ...]]]` `depth` levels deep, written as
    /// events from a counter, never as a nested value.
    struct NestedList {
        depth: usize,
    }

    impl Encode for NestedList {
        fn encode_into<S: Sink + ?Sized>(
            &self,
            writer: &mut Writer<'_, S>,
        ) -> Result<(), quire_canonical::Error> {
            for level in 0..self.depth {
                writer.begin_array()?;
                writer.integer(i128::try_from(level).unwrap_or_default())?;
            }
            for _ in 0..self.depth {
                writer.end_array()?;
            }
            Ok(())
        }
    }

    fn on_stack<T: Send + 'static>(bytes: usize, run: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(bytes)
            .spawn(run)
            .unwrap()
            .join()
            .unwrap()
    }

    /// FR-259-AC-3: the state key of a 100,000-long recursive list value,
    /// minted on a 512 KiB stack, equals the one minted on an 8 MiB stack.
    #[trace("TC-729", "FR-259-AC-3")]
    #[test]
    fn a_state_key_of_a_100_000_long_recursive_list_needs_no_deep_stack() {
        let mint = || {
            canonical_state_key(&NestedList { depth: 100_000 }, IdentityLimits::default()).unwrap()
        };
        let small = on_stack(512 * 1024, mint);
        let large = on_stack(8 * 1024 * 1024, mint);
        assert_eq!(small, large);
        assert!(small.as_bytes().starts_with(b"[0,["));
    }

    /// FR-255-AC-1 for `identity.input_bytes`: a state key past the caller's
    /// bound refuses naming the setting, the bound and the length reached,
    /// and the same value encodes once the bound is raised through the
    /// limits' builder.
    #[trace("TC-720", "FR-255-AC-1")]
    #[trace("TC-721", "FR-255-AC-4")]
    #[test]
    fn a_state_key_past_identity_input_bytes_names_the_setting() {
        let value = NestedList { depth: 4 };
        let exact = quire_canonical::to_vec(&value, DRAW_LIMITS).unwrap().len();
        let bound = u64::try_from(exact - 1).unwrap();
        let tight = IdentityLimits::default().with_input_bytes(bound);
        let EncodingRefusal::Limit(limit) = state_key(&value, tight).unwrap_err() else {
            panic!("a limit refusal, not a missing encoding");
        };
        assert_eq!(limit.setting(), Setting::IdentityInputBytes);
        assert_eq!(limit.configured_bound(), bound);
        assert!(limit.actual() > u128::from(bound));
        assert!(state_key(&value, tight.with_input_bytes(bound + 1)).is_ok());
    }

    /// FR-259 Behavior 6: a failed reservation for a key's bytes refuses as
    /// `resource_exhausted`/`allocation-failed` carrying the size, never as
    /// a value with no encoding.
    #[test]
    fn a_failed_reservation_is_allocation_failed_not_no_encoding() {
        let refusal = EncodingRefusal::of(
            &quire_canonical::Error::Allocation { requested: 4096 },
            IdentityLimits::default(),
        );
        assert_eq!(refusal, EncodingRefusal::Allocation { requested: 4096 });
        let code = crate::simulation::NotSimulated::KeyEncoding(refusal)
            .catalog_code()
            .expect("an allocation failure has a catalog code");
        assert_eq!(code.code(), "resource_exhausted");
        assert_eq!(code.cause(), "allocation-failed");
    }
}
