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
use ix_trace_rs::implements;
use quire_canonical::{Encode, Limits};
use std::collections::HashMap;
use std::fs::File;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::os::unix::fs::FileExt;
use std::sync::{Arc, OnceLock};
use std::{cmp::Ordering, io};

/// The limit the sampler's own draw preimage encodes under. A draw preimage
/// is five bounded decimal strings this crate builds itself, so it needs no
/// caller limit.
const DRAW_LIMITS: Limits = Limits::new(u64::MAX);

/// The full canonical state-key bytes a `TransitionSystem` implies for one
/// state, through `quire-canonical`. Two states are the same state to the
/// engine exactly when their full key bytes are equal (FR-101).
#[derive(Clone, Debug)]
pub struct StateKey(Arc<StateKeyStorage>);

#[derive(Debug)]
enum StateKeyStorage {
    Memory(Arc<[u8]>),
    FileRange {
        file: Arc<File>,
        offset: u64,
        len: usize,
        prefix: Vec<u8>,
        cached: OnceLock<Vec<u8>>,
    },
}

impl StateKeyStorage {
    fn len(&self) -> usize {
        match self {
            Self::Memory(bytes) => bytes.len(),
            Self::FileRange { len, .. } => *len,
        }
    }

    fn read_range(&self, offset: usize, bytes: &mut [u8]) -> io::Result<()> {
        match self {
            Self::Memory(source) => {
                let end = offset.checked_add(bytes.len()).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidInput, "state-key range overflow")
                })?;
                let source = source.get(offset..end).ok_or_else(|| {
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
            Self::FileRange { prefix, .. } => prefix,
        }
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Self::Memory(bytes) => bytes,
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
    /// The wrapped canonical key bytes.
    pub fn as_bytes(&self) -> &[u8] {
        self.0.bytes()
    }

    pub(crate) fn identity_hash(&self) -> u64 {
        let mut hasher = DefaultHasher::new();
        self.hash(&mut hasher);
        hasher.finish()
    }

    /// Construct a key from bytes already encoded as RFC 8785 JCS.
    pub fn from_canonical_bytes(bytes: Vec<u8>) -> Self {
        Self(Arc::new(StateKeyStorage::Memory(bytes.into())))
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

/// A collision-safe index for keys whose storage contains a lazy byte cache.
/// The hash is only an index; equality still compares the complete canonical
/// state key before an entry is reused.
/// A collision-safe map indexed by full canonical state identity.
///
/// A state key's storage may contain a lazily populated byte cache, so the
/// map indexes by a hash and confirms equality within each collision bucket.
#[derive(Debug)]
pub struct StateKeyMap<V> {
    buckets: HashMap<u64, Vec<(StateKey, V)>>,
    len: usize,
}

impl<V> Default for StateKeyMap<V> {
    fn default() -> Self {
        Self {
            buckets: HashMap::new(),
            len: 0,
        }
    }
}

impl<V> StateKeyMap<V> {
    /// Return the value associated with the full canonical key, if present.
    pub fn get(&self, key: &StateKey) -> Option<&V> {
        self.buckets
            .get(&key.identity_hash())?
            .iter()
            .find_map(|(candidate, value)| (candidate == key).then_some(value))
    }

    /// Return the mutable value associated with the full canonical key, if present.
    pub fn get_mut(&mut self, key: &StateKey) -> Option<&mut V> {
        self.buckets
            .get_mut(&key.identity_hash())?
            .iter_mut()
            .find_map(|(candidate, value)| (candidate == key).then_some(value))
    }

    /// Return whether `key` is present.
    pub fn contains_key(&self, key: &StateKey) -> bool {
        self.get(key).is_some()
    }

    /// Insert a value for the full canonical key, returning the replaced value.
    pub fn insert(&mut self, key: StateKey, value: V) -> Option<V> {
        let bucket = self.buckets.entry(key.identity_hash()).or_default();
        if let Some((_, existing)) = bucket.iter_mut().find(|(candidate, _)| candidate == &key) {
            return Some(std::mem::replace(existing, value));
        }
        bucket.push((key, value));
        self.len += 1;
        None
    }

    /// Number of distinct canonical keys stored in the map.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether the map contains no canonical keys.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Entries in canonical state-key order.
    pub fn iter(&self) -> Vec<(&StateKey, &V)> {
        let mut entries: Vec<_> = self.buckets.values().flatten().collect();
        entries.sort_by(|left, right| left.0.cmp(&right.0));
        entries
            .into_iter()
            .map(|(key, value)| (key, value))
            .collect()
    }

    /// Mutable entries in canonical state-key order.
    pub fn iter_mut(&mut self) -> Vec<(&StateKey, &mut V)> {
        let mut entries: Vec<_> = self
            .buckets
            .values_mut()
            .flatten()
            .map(|(key, value)| (&*key, value))
            .collect();
        entries.sort_by(|left, right| left.0.cmp(right.0));
        entries
    }

    /// Keys in canonical state-key order.
    pub fn keys(&self) -> Vec<&StateKey> {
        self.iter().into_iter().map(|(key, _)| key).collect()
    }
}

impl<V> FromIterator<(StateKey, V)> for StateKeyMap<V> {
    fn from_iter<T: IntoIterator<Item = (StateKey, V)>>(iter: T) -> Self {
        let mut map = Self::default();
        for (key, value) in iter {
            map.insert(key, value);
        }
        map
    }
}

/// A collision-safe set over canonical state identities.
/// A collision-safe set of full canonical state identities.
#[derive(Debug, Default)]
pub struct StateKeySet(StateKeyMap<()>);

impl StateKeySet {
    /// Number of distinct canonical keys stored in the set.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether the set contains no canonical keys.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Keys in canonical state-key order.
    pub fn iter(&self) -> Vec<&StateKey> {
        self.0.keys()
    }

    /// Return whether the full canonical key is present.
    pub fn contains(&self, key: &StateKey) -> bool {
        self.0.get(key).is_some()
    }

    /// Insert the key, returning whether it was newly present.
    pub fn insert(&mut self, key: StateKey) -> bool {
        self.0.insert(key, ()).is_none()
    }
}

/// A collision-safe index for immutable identities that may contain lazy
/// state-key caches. Identity equality is checked within each hash bucket.
#[derive(Debug)]
pub struct IdentityMap<K, V> {
    buckets: HashMap<u64, Vec<(K, V)>>,
    len: usize,
}

impl<K, V> Default for IdentityMap<K, V> {
    fn default() -> Self {
        Self {
            buckets: HashMap::new(),
            len: 0,
        }
    }
}

impl<K: Hash + Eq, V> IdentityMap<K, V> {
    /// Return the value for `key`, if it exists.
    pub fn get(&self, key: &K) -> Option<&V> {
        self.buckets
            .get(&identity_hash(key))?
            .iter()
            .find_map(|(candidate, value)| (candidate == key).then_some(value))
    }

    /// Return whether `key` is present.
    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    /// Return the mutable value for `key`, if it exists.
    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        self.buckets
            .get_mut(&identity_hash(key))?
            .iter_mut()
            .find_map(|(candidate, value)| (candidate == key).then_some(value))
    }

    /// Insert `value`, returning the previous value for an equal key.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        let bucket = self.buckets.entry(identity_hash(&key)).or_default();
        if let Some((_, existing)) = bucket.iter_mut().find(|(candidate, _)| candidate == &key) {
            return Some(std::mem::replace(existing, value));
        }
        bucket.push((key, value));
        self.len += 1;
        None
    }

    /// Number of distinct keys.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether the map contains no keys.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

impl<K: Hash + Eq + Ord, V> IdentityMap<K, V> {
    /// Entries in identity order.
    pub fn iter(&self) -> Vec<(&K, &V)> {
        let mut entries: Vec<_> = self.buckets.values().flatten().collect();
        entries.sort_by(|left, right| left.0.cmp(&right.0));
        entries
            .into_iter()
            .map(|(key, value)| (key, value))
            .collect()
    }

    /// Keys in identity order.
    pub fn keys(&self) -> Vec<&K> {
        self.iter().into_iter().map(|(key, _)| key).collect()
    }
}

fn identity_hash(value: &impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

/// A collision-safe set for identities that may contain lazy state-key caches.
#[derive(Debug)]
pub struct IdentitySet<K>(IdentityMap<K, ()>);

impl<K> Default for IdentitySet<K> {
    fn default() -> Self {
        Self(IdentityMap::default())
    }
}

impl<K: Hash + Eq> IdentitySet<K> {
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

impl<K: Hash + Eq + Ord> IdentitySet<K> {
    /// Keys in identity order.
    pub fn iter(&self) -> Vec<&K> {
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

#[cfg(test)]
mod identity_collection_tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::hash::{Hash, Hasher};
    use std::io::Write;

    #[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
    struct CollidingKey(u8);

    impl Hash for CollidingKey {
        fn hash<H: Hasher>(&self, state: &mut H) {
            0_u8.hash(state);
        }
    }

    #[test]
    #[trace("FR-101-AC-1")]
    fn identity_map_handles_collisions_replacement_length_and_order() {
        let mut map = IdentityMap::default();
        assert_eq!(map.insert(CollidingKey(3), "three"), None);
        assert_eq!(map.insert(CollidingKey(1), "one"), None);
        assert_eq!(map.insert(CollidingKey(2), "two"), None);
        assert_eq!(map.len(), 3);
        assert_eq!(map.get(&CollidingKey(2)), Some(&"two"));
        assert_eq!(map.insert(CollidingKey(2), "deux"), Some("two"));
        assert_eq!(map.len(), 3);
        assert_eq!(
            map.iter().iter().map(|(key, _)| key.0).collect::<Vec<_>>(),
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
