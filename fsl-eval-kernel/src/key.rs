// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101: the simulator state key, its typed canonical form and bytes.
//!
//! A `TransitionSystem` hands the engine a `filament_canonical::Encode` view of
//! a state (or a transition identity); this module is the one place that turns that view
//! into RFC 8785 JCS bytes. It never interprets the value beyond that: what the view
//! contains is the `TransitionSystem` implementer's concern (FSpec FR-181's
//! typed canonical form, in a real caller).

use filament_canonical::{Encode, Limits};
use filament_exact::NotAStop;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::fs::File;
use std::hash::{Hash, Hasher};
use std::os::unix::fs::FileExt;
use std::sync::{Arc, OnceLock};
use std::{cmp::Ordering, io};

/// The limit the sampler's own draw preimage encodes under. A draw preimage
/// is five bounded decimal strings this crate builds itself, so it needs no
/// caller limit.
const DRAW_LIMITS: Limits = Limits::new(u64::MAX);

/// The full canonical state-key bytes a `TransitionSystem` implies for one
/// state, through `filament-canonical`. Two states are the same state to the
/// engine exactly when their full key bytes are equal (FR-101).
#[derive(Clone, Debug)]
pub struct StateKey(Arc<StateKeyStorage>);

#[derive(Debug)]
enum StateKeyStorage {
    Memory(Arc<[u8]>),
    MemoryOwned(Vec<u8>),
    FileRange {
        file: Arc<File>,
        offset: u64,
        len: usize,
        prefix: Vec<u8>,
        cached: OnceLock<Vec<u8>>,
    },
}

impl StateKeyStorage {
    fn memory(&self) -> Option<&[u8]> {
        match self {
            Self::Memory(bytes) => Some(bytes),
            Self::MemoryOwned(bytes) => Some(bytes),
            Self::FileRange { .. } => None,
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Memory(bytes) => bytes.len(),
            Self::MemoryOwned(bytes) => bytes.len(),
            Self::FileRange { len, .. } => *len,
        }
    }

    fn read_range(&self, offset: usize, bytes: &mut [u8]) -> io::Result<()> {
        match self {
            Self::Memory(_) | Self::MemoryOwned(_) => {
                let end = offset.checked_add(bytes.len()).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidInput, "state-key range overflow")
                })?;
                let source = self
                    .memory()
                    .and_then(|source| source.get(offset..end))
                    .ok_or_else(|| {
                        io::Error::new(io::ErrorKind::UnexpectedEof, "state-key range is short")
                    })?;
                bytes.copy_from_slice(source);
                Ok(())
            }
            Self::FileRange {
                file,
                offset: base,
                len,
                ..
            } => {
                let end = offset.checked_add(bytes.len()).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidInput, "state-key range overflow")
                })?;
                if end > *len {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "state-key range is short",
                    ));
                }
                let mut read = 0;
                while read < bytes.len() {
                    let at = base
                        .checked_add(u64::try_from(offset + read).map_err(|_| {
                            io::Error::new(io::ErrorKind::InvalidInput, "state-key offset overflow")
                        })?)
                        .ok_or_else(|| {
                            io::Error::new(io::ErrorKind::InvalidInput, "state-key offset overflow")
                        })?;
                    let count = file.read_at(&mut bytes[read..], at)?;
                    if count == 0 {
                        return Err(io::Error::new(
                            io::ErrorKind::UnexpectedEof,
                            "state-key file range is short",
                        ));
                    }
                    read += count;
                }
                Ok(())
            }
        }
    }

    fn prefix(&self) -> &[u8] {
        match self {
            Self::Memory(bytes) => &bytes[..bytes.len().min(64)],
            Self::MemoryOwned(bytes) => &bytes[..bytes.len().min(64)],
            Self::FileRange { prefix, .. } => prefix,
        }
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Self::Memory(bytes) => bytes,
            Self::MemoryOwned(bytes) => bytes,
            Self::FileRange { len, cached, .. } => cached
                .get_or_init(|| {
                    let mut bytes = vec![0; *len];
                    self.read_range(0, &mut bytes)
                        .expect("a verified state-key spool remains readable");
                    bytes
                })
                .as_slice(),
        }
    }
}

impl Default for StateKey {
    fn default() -> Self {
        Self::from_canonical_bytes(Vec::new())
    }
}

impl PartialEq for StateKey {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for StateKey {}

impl PartialOrd for StateKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for StateKey {
    fn cmp(&self, other: &Self) -> Ordering {
        if Arc::ptr_eq(&self.0, &other.0) {
            return Ordering::Equal;
        }
        if let (Some(left), Some(right)) = (self.0.memory(), other.0.memory()) {
            return left.cmp(right);
        }
        let prefix_order = self.0.prefix().cmp(other.0.prefix());
        if !prefix_order.is_eq() {
            return prefix_order;
        }
        let common = self.0.len().min(other.0.len());
        let mut left = [0; 4096];
        let mut right = [0; 4096];
        let mut offset = self.0.prefix().len().min(common);
        while offset < common {
            let count = (common - offset).min(left.len());
            self.0
                .read_range(offset, &mut left[..count])
                .expect("a verified state-key spool remains readable");
            other
                .0
                .read_range(offset, &mut right[..count])
                .expect("a verified state-key spool remains readable");
            let order = left[..count].cmp(&right[..count]);
            if !order.is_eq() {
                return order;
            }
            offset += count;
        }
        self.0.len().cmp(&other.0.len())
    }
}

impl Hash for StateKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut bytes = [0; 4096];
        let mut offset = 0;
        while offset < self.0.len() {
            let count = (self.0.len() - offset).min(bytes.len());
            self.0
                .read_range(offset, &mut bytes[..count])
                .expect("a verified state-key spool remains readable");
            state.write(&bytes[..count]);
            offset += count;
        }
        state.write_usize(self.0.len());
    }
}

impl StateKey {
    /// Logical canonical length, including for a file-backed key.
    pub fn byte_len(&self) -> usize {
        self.0.len()
    }

    /// The wrapped canonical key bytes.
    pub fn as_bytes(&self) -> &[u8] {
        self.0.bytes()
    }

    /// Construct a key from bytes already encoded as RFC 8785 JCS.
    pub fn from_canonical_bytes(bytes: Vec<u8>) -> Self {
        Self(Arc::new(StateKeyStorage::Memory(bytes.into())))
    }

    /// Take custody of an already allocated canonical key buffer without
    /// copying its bytes or changing its capacity.
    #[implements("FR-1070-AC-14")]
    pub fn from_owned_canonical_bytes(bytes: Vec<u8>) -> Self {
        Self(Arc::new(StateKeyStorage::MemoryOwned(bytes)))
    }

    /// Layout of the private allocation owned by a state key.
    #[implements("FR-120-AC-42")]
    pub fn storage_layout() -> std::alloc::Layout {
        std::alloc::Layout::new::<StateKeyStorage>()
    }

    /// Construct a key backed by a verified shared file range.
    #[implements("FR-126-AC-34")]
    pub fn from_file_range(file: Arc<File>, offset: u64, len: usize) -> io::Result<Self> {
        let end = offset
            .checked_add(u64::try_from(len).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidInput, "state-key length overflow")
            })?)
            .ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidInput, "state-key range overflow")
            })?;
        if end > file.metadata()?.len() {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "state-key range is short",
            ));
        }
        let prefix_len = len.min(64);
        let mut prefix = vec![0; prefix_len];
        let mut read = 0;
        while read < prefix_len {
            let at = offset
                .checked_add(u64::try_from(read).map_err(|_| {
                    io::Error::new(io::ErrorKind::InvalidInput, "state-key offset overflow")
                })?)
                .ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidInput, "state-key offset overflow")
                })?;
            let count = file.read_at(&mut prefix[read..], at)?;
            if count == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "state-key range is short",
                ));
            }
            read += count;
        }
        Ok(Self(Arc::new(StateKeyStorage::FileRange {
            file,
            offset,
            len,
            prefix,
            cached: OnceLock::new(),
        })))
    }

    /// Lowercase hexadecimal form of the complete canonical key bytes.
    pub fn hex(&self) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let bytes = self.as_bytes();
        let mut out = String::with_capacity(bytes.len().saturating_mul(2));
        for byte in bytes.iter() {
            out.push(char::from(HEX[usize::from(byte >> 4)]));
            out.push(char::from(HEX[usize::from(byte & 0x0f)]));
        }
        out
    }
}

/// State-key maps use the same ordered identity implementation as every
/// other full-key index. The tree keeps traversal ordered without collecting
/// or sorting the full index before the caller reads its first item.
pub type StateKeyMap<V> = IdentityMap<StateKey, V>;

/// A set of full canonical state identities.
#[derive(Debug, Default)]
pub struct StateKeySet {
    ordered: StateKeyMap<()>,
    #[cfg(any(test, feature = "test-support"))]
    hash_probe: Option<StateKeyHashProbe>,
}

#[cfg(any(test, feature = "test-support"))]
#[derive(Debug)]
struct StateKeyHashProbe {
    keys: Vec<StateKey>,
    index: super::state_key_index::StateKeyIndex<super::state_key_index::CallbackBuildHasher>,
}

impl StateKeySet {
    /// Use the test probe's hash for membership, preserving full canonical key
    /// equality and the set's ordinary canonical iteration order.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn with_hash(hash: fn(&[u8]) -> u64) -> Self {
        Self {
            ordered: StateKeyMap::default(),
            hash_probe: Some(StateKeyHashProbe {
                keys: Vec::new(),
                index: super::state_key_index::StateKeyIndex::with_hash(hash),
            }),
        }
    }

    /// Number of distinct canonical keys stored in the set.
    pub fn len(&self) -> usize {
        self.ordered.len()
    }

    /// Whether the set contains no canonical keys.
    pub fn is_empty(&self) -> bool {
        self.ordered.is_empty()
    }

    /// Keys in canonical state-key order.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &StateKey> + ExactSizeIterator + '_ {
        self.ordered.keys()
    }

    /// Return whether the full canonical key is present.
    pub fn contains(&self, key: &StateKey) -> bool {
        #[cfg(any(test, feature = "test-support"))]
        if let Some(probe) = &self.hash_probe {
            return probe
                .index
                .contains_key(key.as_bytes(), |at| probe.keys[at].as_bytes());
        }
        self.ordered.get(key).is_some()
    }

    /// Insert the key, returning whether it was newly present.
    pub fn insert(&mut self, key: StateKey) -> bool {
        #[cfg(any(test, feature = "test-support"))]
        let probe_inserted = if let Some(probe) = &mut self.hash_probe {
            let at = probe.keys.len();
            if self.ordered.insert(key.clone(), ()).is_some() {
                return false;
            }
            probe.keys.push(key.clone());
            let failed = probe
                .index
                .try_insert(probe.keys[at].as_bytes(), at, |at| {
                    probe.keys[at].as_bytes()
                })
                .is_err();
            Some(failed)
        } else {
            None
        };
        #[cfg(any(test, feature = "test-support"))]
        if let Some(failed) = probe_inserted {
            if failed {
                self.hash_probe = None;
            }
            return true;
        }
        self.ordered.insert(key, ()).is_none()
    }
}

/// An ordered index for immutable identities, including identities containing
/// lazy state-key caches. The tree is the single owner of equality and order.
#[derive(Debug)]
pub struct IdentityMap<K, V> {
    entries: BTreeMap<K, V>,
}

impl<K, V> Default for IdentityMap<K, V> {
    fn default() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }
}

impl<K: Ord, V> IdentityMap<K, V> {
    /// Return the value for `key`, if it exists.
    pub fn get(&self, key: &K) -> Option<&V> {
        self.entries.get(key)
    }

    /// Return whether `key` is present.
    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    /// Return the mutable value for `key`, if it exists.
    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        self.entries.get_mut(key)
    }

    /// Insert `value`, returning the previous value for an equal key.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.entries.insert(key, value)
    }

    /// Number of distinct keys.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the map contains no keys.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for IdentityMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        Self {
            entries: iter.into_iter().collect(),
        }
    }
}

impl<K: Ord, V> IdentityMap<K, V> {
    /// Consume the map in identity order without an intermediate allocation.
    pub fn into_values(self) -> impl DoubleEndedIterator<Item = V> + ExactSizeIterator {
        self.entries.into_values()
    }
}

impl<K: Ord, V> IdentityMap<K, V> {
    /// Entries in identity order, yielded without an eager scratch vector.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (&K, &V)> + ExactSizeIterator + '_ {
        self.entries.iter()
    }

    /// Keys in identity order.
    pub fn keys(&self) -> impl DoubleEndedIterator<Item = &K> + ExactSizeIterator + '_ {
        self.entries.keys()
    }

    /// Mutable entries in identity order.
    pub fn iter_mut(
        &mut self,
    ) -> impl DoubleEndedIterator<Item = (&K, &mut V)> + ExactSizeIterator + '_ {
        self.entries.iter_mut()
    }
}

/// A set of identities that may contain lazy state-key caches.
#[derive(Debug)]
pub struct IdentitySet<K>(IdentityMap<K, ()>);

impl<K> Default for IdentitySet<K> {
    fn default() -> Self {
        Self(IdentityMap::default())
    }
}

impl<K: Ord> IdentitySet<K> {
    /// Return whether `key` is present.
    pub fn contains(&self, key: &K) -> bool {
        self.0.get(key).is_some()
    }

    /// Insert `key`, returning whether it was newly present.
    pub fn insert(&mut self, key: K) -> bool {
        self.0.insert(key, ()).is_none()
    }

    /// Number of distinct keys.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether the set contains no keys.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl<K: Ord> IdentitySet<K> {
    /// Keys in identity order.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &K> + ExactSizeIterator + '_ {
        self.0.keys()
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

/// Why a state key was not built: the state has no admitted canonical
/// encoding, the kernel produced a portable stop, or a non-stop physical or
/// semantic kernel failure occurred.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum StateKeyError {
    /// The key has no RFC 8785 encoding under the caller's identity bound.
    #[error(transparent)]
    Encoding(#[from] EncodingRefusal),
    /// The kernel stopped encoding the state under a bound, cancellation or
    /// deadline; the canonical record retains the common stop fields.
    #[error("state key encoding stopped")]
    Stopped(StopRecord),
    /// A physical allocation or semantic kernel failure is not a portable
    /// stop and remains distinct from the canonical stop record.
    #[error("state key operation failed outside a stop: {0:?}")]
    NotAStop(NotAStop),
}

/// `value`'s RFC 8785 canonical state-key bytes and full key identity.
///
/// # Errors
///
/// [`EncodingRefusal`] when `value` has no RFC 8785 encoding.
pub fn state_key(
    value: &impl Encode,
    identity: IdentityLimits,
) -> Result<(Vec<u8>, StateKey), EncodingRefusal> {
    let bytes = filament_canonical::to_vec(value, Limits::new(identity.input_bytes))
        .map_err(|error| EncodingRefusal::of(&error, identity))?;
    Ok((bytes.clone(), StateKey::from_canonical_bytes(bytes)))
}

/// `value`'s full RFC 8785 canonical state-key bytes.
pub fn canonical_state_key(
    value: &impl Encode,
    identity: IdentityLimits,
) -> Result<StateKey, EncodingRefusal> {
    filament_canonical::to_vec(value, Limits::new(identity.input_bytes))
        .map(StateKey::from_canonical_bytes)
        .map_err(|error| EncodingRefusal::of(&error, identity))
}

/// `value`'s RFC 8785 canonical bytes, used to order transition identities
/// (FR-101).
///
/// # Errors
///
/// [`EncodingRefusal`] when `value` has no RFC 8785 encoding.
pub fn canonical_bytes(
    value: &impl Encode,
    identity: IdentityLimits,
) -> Result<Vec<u8>, EncodingRefusal> {
    filament_canonical::to_vec(value, Limits::new(identity.input_bytes))
        .map_err(|error| EncodingRefusal::of(&error, identity))
}

/// The SHA-256 digest of `value`'s RFC 8785 bytes, with no domain label in
/// the preimage (the sampler draw digest, FR-101). `value` is always a
/// `DrawPreimage` this crate builds itself: five decimal strings of `u64`
/// values, at most 20 digits each, so its canonical form is under 200 bytes
/// and is encoded with no byte bound of its own. Unlike [`state_key`]
/// and [`canonical_bytes`], whose values an implementer supplies, an
/// encoding failure here is an internal invariant break.
pub fn plain_digest(value: &impl Encode) -> [u8; 32] {
    *filament_canonical::sha256(value, DRAW_LIMITS)
        .unwrap_or_else(|error| panic!("a sampler draw preimage encodes: {error}"))
        .as_bytes()
}

#[cfg(test)]
mod tests {
    use filament_canonical::{Encode, Sink, Writer};
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;
    use std::io::Write;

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

    #[test]
    #[trace("FR-1070-AC-14", "FR-126-AC-32")]
    fn owned_state_key_reuses_its_canonical_buffer() {
        let bytes = b"{\"value\":1}".to_vec();
        let buffer = bytes.as_ptr();
        let owned = StateKey::from_owned_canonical_bytes(bytes);
        assert_eq!(owned.as_bytes().as_ptr(), buffer);
        let shared = StateKey::from_canonical_bytes(owned.as_bytes().to_vec());
        assert_eq!(owned, shared);
        let hash = |key: &StateKey| {
            let mut hasher = std::hash::DefaultHasher::new();
            key.hash(&mut hasher);
            hasher.finish()
        };
        assert_eq!(hash(&owned), hash(&shared));
    }

    /// FR-126-AC-34/35: an exact certificate key can compare and hash through
    /// its retained file range without materializing the canonical bytes.
    #[test]
    #[trace("FR-126-AC-34", "FR-126-AC-35", "TC-3245")]
    fn file_backed_state_keys_preserve_identity_without_materializing_full_bytes() {
        let mut file = tempfile::tempfile().expect("temporary key spool");
        file.write_all(b"prefix-key-suffix")
            .expect("write test key bytes");
        let backed = StateKey::from_file_range(Arc::new(file), 7, 3).expect("valid range");
        let memory = StateKey::from_canonical_bytes(b"key".to_vec());
        let StateKeyStorage::FileRange { cached, .. } = backed.0.as_ref() else {
            panic!("file-backed key retains its range");
        };

        assert_eq!(backed, memory);
        assert_eq!(backed.cmp(&memory), Ordering::Equal);
        assert_eq!(hash_key(&backed), hash_key(&memory));
        assert!(
            cached.get().is_none(),
            "comparison and hashing stream bytes"
        );
        assert_eq!(backed.as_bytes(), b"key");
        assert!(cached.get().is_some(), "byte access materializes on demand");
    }

    #[test]
    #[trace("FR-126-AC-34", "TC-3245")]
    fn file_backed_state_key_order_uses_prefix_then_exact_bytes() {
        let mut file = tempfile::tempfile().expect("temporary key spool");
        let mut lower = vec![b'x'; 64];
        lower.push(b'a');
        let mut upper = vec![b'x'; 64];
        upper.push(b'b');
        file.write_all(&lower)
            .and_then(|()| file.write_all(&upper))
            .expect("write ordered keys");
        let file = Arc::new(file);
        let lower_key = StateKey::from_file_range(Arc::clone(&file), 0, lower.len())
            .expect("valid lower key range");
        let upper_key = StateKey::from_file_range(file, lower.len() as u64, upper.len())
            .expect("valid upper key range");

        assert!(lower_key < upper_key);
    }

    fn hash_key(key: &StateKey) -> u64 {
        use std::hash::DefaultHasher;

        let mut hash = DefaultHasher::new();
        key.hash(&mut hash);
        hash.finish()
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
        ) -> Result<(), filament_canonical::Error> {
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
        let exact = filament_canonical::to_vec(&value, DRAW_LIMITS)
            .unwrap()
            .len();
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
}

#[cfg(test)]
mod identity_collection_tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::io::Write;

    #[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
    struct CollidingKey(u8);

    #[test]
    #[trace("FR-101-AC-1")]
    fn identity_map_handles_distinct_keys_replacement_length_and_order() {
        let mut map = IdentityMap::default();
        assert_eq!(map.insert(CollidingKey(3), "three"), None);
        assert_eq!(map.insert(CollidingKey(1), "one"), None);
        assert_eq!(map.insert(CollidingKey(2), "two"), None);
        assert_eq!(map.len(), 3);
        assert_eq!(map.get(&CollidingKey(2)), Some(&"two"));
        assert_eq!(map.insert(CollidingKey(2), "deux"), Some("two"));
        assert_eq!(map.len(), 3);
        assert_eq!(
            map.iter().map(|(key, _)| key.0).collect::<Vec<_>>(),
            [1, 2, 3]
        );
        assert_eq!(map.get(&CollidingKey(2)), Some(&"deux"));
    }

    #[test]
    #[trace("FR-126-AC-34", "FR-126-AC-35")]
    fn state_key_map_lookup_survives_lazy_file_key_materialization() {
        let mut file = tempfile::tempfile().expect("temporary key spool");
        file.write_all(b"prefix-key-suffix")
            .expect("write test key bytes");
        let key = StateKey::from_file_range(Arc::new(file), 7, 3).expect("valid range");
        let StateKeyStorage::FileRange { cached, .. } = key.0.as_ref() else {
            panic!("file-backed key retains its range");
        };
        let mut map = StateKeyMap::default();
        assert_eq!(map.insert(key.clone(), 7), None);
        assert_eq!(
            map.get(&StateKey::from_canonical_bytes(b"key".to_vec())),
            Some(&7)
        );
        assert!(cached.get().is_none(), "lookup streams the file range");
        assert_eq!(key.as_bytes(), b"key");
        assert!(
            cached.get().is_some(),
            "explicit byte access materializes lazily"
        );
        assert_eq!(map.get(&key), Some(&7));
        assert_eq!(map.len(), 1);
    }
}
