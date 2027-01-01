// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-013 O-07 and O-12: source provenance. The occurrence key
//! (`node id`, `role`, `ordinal`) is SV's
//! `filament_semantic_value::provenance::OccurrenceKey` (FR-400). This
//! module holds the source region (`RawSourceRef`, byte
//! start, byte end) and the package source map that keys the one by the
//! other -- exactly FR-322's `source_map` (`SourceMapEntry`: `node_id`,
//! `role`, `ordinal`, `regions`).
//!
//! The map is keyed by the admitted structural node identity. A kernel
//! [`filament_exact::Location`] resolves through the map by the same node and
//! occurrence, with no digest conversion ([`occurrence_key`]).
//!
//! Admission of the wire's own map (every occurrence mapped, every region
//! under a locked, current source, no overlap within one occurrence and
//! document) is IR's `checked_package` reader's job. This module holds the
//! admitted map and checks only what its own shape needs: a key maps once,
//! to at least one region.

use alloc::collections::btree_map::Entry;
use alloc::collections::BTreeMap;

use alloc::{boxed::Box, string::String, sync::Arc, vec::Vec};
use core::fmt;
use core::mem::replace;
use hashbrown::HashMap;
use ix_trace_rs::implements;

use filament_exact::{
    Bounds, Location, NodeKey, NodeKeyView, NodePathIter, Origin, PathSegmentView, PhysicalStop,
    Stop, StorageBudget,
};
use filament_semantic_value::provenance::OccurrenceKey;

use filament_semantic_value::node_table::{scoped, DebugTable, DebugWith, NodeKeyDebug};

/// Why a provenance value could not be formed. Each condition a caller must
/// tell apart is its own variant.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum InvalidProvenance {
    /// A [`RawSourceRef`]'s authority is empty (FSpec `Nonempty`).
    #[error("the source authority is empty")]
    EmptyAuthority,
    /// A [`RawSourceRef`]'s identity is empty (FSpec `Nonempty`).
    #[error("the source identity is empty")]
    EmptyIdentity,
    /// A [`SourceRegion`]'s end precedes its start.
    #[error("region end {end} precedes start {start}")]
    ReversedRegion {
        /// The offered start.
        start: u64,
        /// The offered end.
        end: u64,
    },
    /// A source-map entry names no region (FR-322: every occurrence maps to
    /// one or more regions).
    #[error("occurrence {key_text} names no source region", key_text = crate::identity_text::occurrence_for_message(.0))]
    NoRegion(OccurrenceKey),
    /// Two source-map entries name the same occurrence key.
    #[error("occurrence {key_text} is mapped twice", key_text = crate::identity_text::occurrence_for_message(.0))]
    DuplicateOccurrence(OccurrenceKey),
}

/// ADR-013 O-07 and FSpec `RawSourceRef`: names one source document by
/// its authority and identity.
///
/// filament:canonical
#[derive(Clone)]
pub struct RawSourceRef {
    labels: Arc<str>,
    /// A UTF-8 boundary in `labels`, captured before appending the identity.
    authority_end: usize,
}

impl RawSourceRef {
    fn parts(&self) -> (&str, &str) {
        self.labels.split_at(self.authority_end)
    }
}

impl fmt::Debug for RawSourceRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RawSourceRef")
            .field("authority", &self.authority())
            .field("identity", &self.identity())
            .finish()
    }
}

impl PartialEq for RawSourceRef {
    fn eq(&self, other: &Self) -> bool {
        self.parts() == other.parts()
    }
}

impl Eq for RawSourceRef {}

impl PartialOrd for RawSourceRef {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RawSourceRef {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.parts().cmp(&other.parts())
    }
}

impl core::hash::Hash for RawSourceRef {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        core::hash::Hash::hash(&self.parts(), state);
    }
}

/// FSpec FR-322 `RawSourceRef`, member for member: `authority` and
/// `identity`.
impl serde::Serialize for RawSourceRef {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        let mut record = serializer.serialize_struct("RawSourceRef", 2)?;
        record.serialize_field("authority", self.authority())?;
        record.serialize_field("identity", self.identity())?;
        record.end()
    }
}

impl RawSourceRef {
    /// Name a source document. Refuses an empty authority or identity.
    #[implements("NFR-160-AC-2")]
    pub fn new(
        authority: impl Into<String>,
        identity: impl Into<String>,
    ) -> Result<Self, InvalidProvenance> {
        let (mut authority, identity) = (authority.into(), identity.into());
        if authority.is_empty() {
            return Err(InvalidProvenance::EmptyAuthority);
        }
        if identity.is_empty() {
            return Err(InvalidProvenance::EmptyIdentity);
        }
        let authority_end = authority.len();
        authority.push_str(&identity);
        Ok(Self {
            labels: authority.into(),
            authority_end,
        })
    }

    /// The source's authority.
    pub fn authority(&self) -> &str {
        self.parts().0
    }

    /// The source's identity within that authority.
    pub fn identity(&self) -> &str {
        self.parts().1
    }
}

/// ADR-013 O-07/O-12: a half-open UTF-8 byte interval `[start, end)` under
/// one source document.
///
/// Equality, ordering and hashing are lexical over (`RawSourceRef` authority,
/// identity, start, end): two regions over the same document and offsets are
/// one region.
///
/// An empty region (`start == end`) is a point, which a diagnostic may
/// name. A v2 source-map entry's regions are non-empty; IR's reader
/// enforces that at admission.
#[derive(Clone, Debug)]
pub struct SourceRegion {
    source: RawSourceRef,
    start: u64,
    end: u64,
}

/// A source region whose document labels remain borrowed from admitted input.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SourceRegionRef<'a> {
    source: &'a RawSourceRef,
    start: u64,
    end: u64,
}

impl<'a> SourceRegionRef<'a> {
    /// Borrow the region, refusing reversed offsets without copying labels.
    #[implements("FR-107-AC-23")]
    pub fn new(source: &'a RawSourceRef, start: u64, end: u64) -> Option<Self> {
        (end >= start).then_some(Self { source, start, end })
    }

    /// The admitted document's original labels.
    pub fn source(self) -> &'a RawSourceRef {
        self.source
    }

    /// The inclusive start byte.
    pub fn start(self) -> u64 {
        self.start
    }

    /// The exclusive end byte.
    pub fn end(self) -> u64 {
        self.end
    }

    /// Copy the labels for existing callers that request an owned region.
    #[implements("FR-001-AC-9")]
    pub fn to_owned_region(self) -> SourceRegion {
        SourceRegion {
            source: self.source.clone(),
            start: self.start,
            end: self.end,
        }
    }
}

impl SourceRegion {
    /// The region `[start, end)` of `source`. Refuses `end < start`.
    pub fn new(source: RawSourceRef, start: u64, end: u64) -> Result<Self, InvalidProvenance> {
        if end < start {
            return Err(InvalidProvenance::ReversedRegion { start, end });
        }
        Ok(Self { source, start, end })
    }

    /// The source document.
    pub fn source(&self) -> &RawSourceRef {
        &self.source
    }

    /// The inclusive start byte.
    pub fn start(&self) -> u64 {
        self.start
    }

    /// The exclusive end byte.
    pub fn end(&self) -> u64 {
        self.end
    }

    /// The lexical key a region's equality compares.
    fn key(&self) -> (&str, &str, u64, u64) {
        (
            self.source.authority(),
            self.source.identity(),
            self.start,
            self.end,
        )
    }
}

impl PartialEq for SourceRegion {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}

impl Eq for SourceRegion {}

impl core::hash::Hash for SourceRegion {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

impl PartialOrd for SourceRegion {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SourceRegion {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.key().cmp(&other.key())
    }
}

/// A checked location's admitted structural node and occurrence.
pub fn occurrence_key(location: &Location) -> OccurrenceKey {
    OccurrenceKey::new(location.node().clone(), location.occurrence().clone())
}

/// Why a location did not resolve through a [`PackageSourceMap`]
/// (ADR-013 O-12: a tag naming no node in the package refuses at replay).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum UnresolvedOccurrence {
    /// The package maps no occurrence of the tag's node.
    #[error("the package names no node {node_0}", node_0 = crate::identity_text::node_for_message(&.0))]
    UnknownNode(NodeKey),
    /// The package maps the tag's node, but not at the tag's role and
    /// ordinal.
    #[error("the package maps no occurrence {key_text}", key_text = crate::identity_text::occurrence_for_message(.0))]
    UnknownOccurrence(OccurrenceKey),
}

/// ADR-013 O-12: one package's source map, keyed by the O-07 occurrence
/// key, each key mapping to its ordered, non-empty regions.
///
/// Entries are grouped by node under a hash of the node's key, so building
/// and looking up the map never orders two node keys: ordering keys that
/// share a deep chain of nested operands costs that chain's depth.
#[derive(Clone, Default, Eq, PartialEq)]
pub struct PackageSourceMap {
    entries: HashMap<NodeKey, NodeOccurrences>,
}

/// Debug writes each entry as (node, role, ordinal) with its regions. With
/// `std`, one node table writes each nested identity once, so the output is
/// linear in the package rather than repeating every nested operand per key.
/// Formatted as a part of a larger [`scoped`] value, the map joins that
/// value's table; without `std`, each entry writes its complete key.
impl DebugWith for PackageSourceMap {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, table: &DebugTable) -> fmt::Result {
        struct Entries<'a>(&'a PackageSourceMap, &'a DebugTable);
        impl fmt::Debug for Entries<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                let mut map = f.debug_map();
                let mut nodes: Vec<_> = self.0.entries.iter().collect();
                nodes.sort_unstable_by_key(|(key, _)| *key);
                for (_, occurrences) in nodes {
                    for (key, regions) in occurrences.values() {
                        let at = (
                            NodeKeyDebug(key.node(), self.1),
                            key.origin().role(),
                            key.origin().ordinal(),
                        );
                        map.entry(&at, regions);
                    }
                }
                map.finish()
            }
        }
        f.debug_struct("PackageSourceMap")
            .field("entries", &Entries(self, table))
            .finish()
    }
}

impl fmt::Debug for PackageSourceMap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        scoped(f, self)
    }
}
/// One mapped occurrence: its full key and its regions.
type Mapped = (OccurrenceKey, Box<[SourceRegion]>);

/// One node's mapped occurrences, in (role, ordinal) order. Most nodes have
/// one, which is held inline: an ordered tree allocates room for eleven.
#[derive(Clone, Eq, PartialEq)]
enum NodeOccurrences {
    One(Mapped),
    Many(BTreeMap<Origin, Mapped>),
}

impl NodeOccurrences {
    /// Add `mapped`, or give it back when its origin is already mapped.
    #[implements("FR-095-AC-3", "NFR-141-AC-29")]
    fn insert(&mut self, mapped: Mapped) -> Result<(), Mapped> {
        match self {
            Self::One(first) if first.0.origin() == mapped.0.origin() => Err(mapped),
            Self::One(_) => {
                let first = match replace(self, Self::Many(BTreeMap::new())) {
                    Self::One(first) => first,
                    Self::Many(_) => return Err(mapped),
                };
                *self = Self::Many(BTreeMap::from(
                    [first, mapped].map(|mapped| (mapped.0.origin().clone(), mapped)),
                ));
                Ok(())
            }
            Self::Many(tree) => match tree.entry(mapped.0.origin().clone()) {
                Entry::Occupied(_) => Err(mapped),
                Entry::Vacant(vacant) => {
                    vacant.insert(mapped);
                    Ok(())
                }
            },
        }
    }

    fn get(&self, origin: &Origin) -> Option<&Mapped> {
        match self {
            Self::One(mapped) => (mapped.0.origin() == origin).then_some(mapped),
            Self::Many(tree) => tree.get(origin),
        }
    }

    /// Every mapped occurrence, in (role, ordinal) order.
    fn values(&self) -> impl Iterator<Item = &Mapped> {
        let (one, many) = match self {
            Self::One(mapped) => (Some(mapped), None),
            Self::Many(tree) => (None, Some(tree.values())),
        };
        one.into_iter().chain(many.into_iter().flatten())
    }
}

impl PackageSourceMap {
    /// The map of `entries`, each an occurrence key and its regions in
    /// wire order. Refuses an entry with no region and a key mapped twice.
    pub fn from_entries(
        entries: impl IntoIterator<Item = (OccurrenceKey, Vec<SourceRegion>)>,
    ) -> Result<Self, InvalidProvenance> {
        let mut map: HashMap<NodeKey, NodeOccurrences> = HashMap::new();
        for (key, regions) in entries {
            if regions.is_empty() {
                return Err(InvalidProvenance::NoRegion(key));
            }
            let node = key.node().clone();
            let mapped = (key, regions.into_boxed_slice());
            match map.entry(node) {
                hashbrown::hash_map::Entry::Occupied(mut occupied) => occupied
                    .get_mut()
                    .insert(mapped)
                    .map_err(|(key, _)| InvalidProvenance::DuplicateOccurrence(key))?,
                hashbrown::hash_map::Entry::Vacant(vacant) => {
                    vacant.insert(NodeOccurrences::One(mapped));
                }
            }
        }
        Ok(Self { entries: map })
    }

    /// ADR-013 C-14: the regions of one occurrence, in wire order, or
    /// `None` when the package maps no such occurrence.
    pub fn regions(&self, key: &OccurrenceKey) -> Option<&[SourceRegion]> {
        self.entries
            .get(key.node())?
            .get(key.origin())
            .map(|(_, regions)| &**regions)
    }

    /// ADR-013 O-07: every occurrence of `node`, in (role, ordinal) order,
    /// each with its regions.
    pub fn occurrences(
        &self,
        node: &NodeKey,
    ) -> impl Iterator<Item = (&OccurrenceKey, &[SourceRegion])> {
        self.entries
            .get(node)
            .into_iter()
            .flat_map(NodeOccurrences::values)
            .map(|(key, regions)| (key, &**regions))
    }

    /// Look up one occurrence through a borrowed structural node view.
    ///
    /// This is the allocation-bounded counterpart to [`Self::regions`]. The
    /// structural key is compared iteratively, and the traversal stack is
    /// charged to `storage` before it grows.
    #[implements("FR-095-AC-3")]
    pub fn regions_by_view(
        &self,
        node: NodeKeyView<'_>,
        origin: &Origin,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<&[SourceRegion]>, Stop> {
        for (candidate, occurrences) in &self.entries {
            bounds.poll()?;
            if node_key_view_eq(candidate.view(), node, bounds, storage)? {
                return Ok(occurrences
                    .get(origin)
                    .map(|(_, regions)| &**regions));
            }
        }
        Ok(None)
    }

    /// ADR-013 O-12: the regions a checked location tag names. Refuses a
    /// tag whose node the package does not map, and one whose node it maps
    /// at no such role and ordinal.
    pub fn resolve(&self, location: &Location) -> Result<&[SourceRegion], UnresolvedOccurrence> {
        let key = occurrence_key(location);
        if let Some(regions) = self.regions(&key) {
            return Ok(regions);
        }
        if self.occurrences(key.node()).next().is_none() {
            Err(UnresolvedOccurrence::UnknownNode(key.node().clone()))
        } else {
            Err(UnresolvedOccurrence::UnknownOccurrence(key))
        }
    }
}

struct NodeViewFrame<'a> {
    left: NodePathIter<'a>,
    right: NodePathIter<'a>,
}

fn node_key_view_eq(
    left: NodeKeyView<'_>,
    right: NodeKeyView<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    if left.package() != right.package() || left.ordinal() != right.ordinal() {
        return Ok(false);
    }

    let mut frames = Vec::<NodeViewFrame<'_>>::new();
    let mut lease = storage.reserve(0)?;
    push_node_view_frame(&mut frames, &mut lease, left, right)?;
    while let Some(frame) = frames.last_mut() {
        bounds.poll()?;
        match (frame.left.next(), frame.right.next()) {
            (None, None) => {
                frames.pop();
            }
            (Some(PathSegmentView::Text(left)), Some(PathSegmentView::Text(right)))
                if left == right => {}
            (Some(PathSegmentView::Node(left)), Some(PathSegmentView::Node(right))) => {
                if left.package() != right.package() || left.ordinal() != right.ordinal() {
                    return Ok(false);
                }
                push_node_view_frame(&mut frames, &mut lease, left, right)?;
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn push_node_view_frame<'a>(
    frames: &mut Vec<NodeViewFrame<'a>>,
    lease: &mut filament_exact::StorageLease,
    left: NodeKeyView<'a>,
    right: NodeKeyView<'a>,
) -> Result<(), Stop> {
    let requested = frames
        .len()
        .checked_add(1)
        .and_then(|len| len.checked_mul(core::mem::size_of::<NodeViewFrame<'a>>()))
        .ok_or(Stop::Physical(PhysicalStop::Capacity {
            requested: filament_exact::Needed::Unrepresentable,
        }))?;
    lease.resize(filament_exact::length_amount(requested))?;
    frames.try_reserve_exact(1).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: requested,
        })
    })?;
    frames.push(NodeViewFrame {
        left: left.path(),
        right: right.path(),
    });
    Ok(())
}

#[cfg(test)]
mod tests {
    use alloc::string::ToString;
    use alloc::{vec, vec::Vec};
    use filament_exact::PathSegment;
    use ix_trace_rs::trace;

    use super::*;

    fn source(authority: &str) -> RawSourceRef {
        RawSourceRef::new(authority, "unit").unwrap()
    }

    fn region(authority: &str, start: u64, end: u64) -> SourceRegion {
        SourceRegion::new(source(authority), start, end).unwrap()
    }

    fn node(value: u8) -> NodeKey {
        crate::test_context::node_key("test", vec![PathSegment::Text(value.to_string())], 0)
            .expect("test node has a valid structural identity")
    }

    fn key(node: u8, role: &str, ordinal: u64) -> OccurrenceKey {
        OccurrenceKey::new(self::node(node), crate::test_context::origin(role, ordinal))
    }

    /// A region's equality is lexical over (authority, identity, start,
    /// end): each of the four compared members separates two regions.
    #[trace("TC-420", "FR-095-AC-2")]
    #[test]
    fn region_equality_is_over_source_start_and_end() {
        let base = region("a", 4, 9);
        assert_eq!(base, region("a", 4, 9));
        assert_eq!(base.cmp(&region("a", 4, 9)), core::cmp::Ordering::Equal);
        assert_ne!(base, region("b", 4, 9));
        assert_ne!(
            base,
            SourceRegion::new(RawSourceRef::new("a", "other").unwrap(), 4, 9).unwrap()
        );
        assert_ne!(base, region("a", 5, 9));
        assert_ne!(base, region("a", 4, 8));
    }

    /// A `RawSourceRef` is FSpec's: non-empty authority and identity
    /// members. A region's end never precedes its start; an empty region is a
    /// point.
    #[trace("TC-420", "FR-095-AC-1")]
    #[test]
    fn raw_source_refs_and_regions_refuse_malformed_members() {
        assert_eq!(
            RawSourceRef::new("", "u"),
            Err(InvalidProvenance::EmptyAuthority)
        );
        assert_eq!(
            RawSourceRef::new("a", ""),
            Err(InvalidProvenance::EmptyIdentity)
        );
        assert_eq!(
            SourceRegion::new(source("a"), 5, 4).unwrap_err(),
            InvalidProvenance::ReversedRegion { start: 5, end: 4 }
        );
        let point = SourceRegion::new(source("a"), 5, 5).unwrap();
        assert_eq!((point.start(), point.end()), (5, 5));
    }

    /// O-07 key equality is lexical over (node id, role, ordinal): each
    /// member alone separates two keys.
    #[trace("TC-420", "FR-095-AC-1")]
    #[test]
    fn occurrence_keys_compare_over_node_role_and_ordinal() {
        assert_eq!(key(1, "expression", 0), key(1, "expression", 0));
        assert_ne!(key(1, "expression", 0), key(2, "expression", 0));
        let same_path_other_package =
            crate::test_context::node_key("other", vec![PathSegment::Text("1".into())], 0).unwrap();
        assert_ne!(
            key(1, "expression", 0),
            OccurrenceKey::new(
                same_path_other_package,
                crate::test_context::origin("expression", 0)
            )
        );
        let same_path_other_ordinal =
            crate::test_context::node_key("test", vec![PathSegment::Text("1".into())], 1).unwrap();
        assert_ne!(
            key(1, "expression", 0),
            OccurrenceKey::new(
                same_path_other_ordinal,
                crate::test_context::origin("expression", 0)
            )
        );
        assert_ne!(key(1, "expression", 0), key(1, "type", 0));
        assert_ne!(key(1, "expression", 0), key(1, "expression", 1));
    }

    fn map() -> PackageSourceMap {
        PackageSourceMap::from_entries([
            (key(1, "declaration", 0), vec![region("a", 0, 4)]),
            (
                key(1, "expression", 0),
                vec![region("a", 10, 12), region("a", 20, 22)],
            ),
            (key(1, "expression", 1), vec![region("a", 30, 31)]),
            (key(2, "type", 0), vec![region("a", 40, 41)]),
        ])
        .unwrap()
    }

    /// C-14 and O-07: an occurrence key maps to its regions in wire order;
    /// a node's occurrences are exactly its own keys, in (role, ordinal)
    /// order.
    #[trace("TC-421", "FR-095-AC-3")]
    #[test]
    fn keys_map_to_their_regions_and_nodes_to_their_occurrences() {
        let map = map();
        assert_eq!(
            map.regions(&key(1, "expression", 0)),
            Some(&[region("a", 10, 12), region("a", 20, 22)][..])
        );
        assert_eq!(
            map.regions(&key(1, "expression", 1)),
            Some(&[region("a", 30, 31)][..])
        );
        assert_eq!(map.regions(&key(1, "expression", 2)), None);
        let node_one: Vec<_> = map
            .occurrences(&node(1))
            .map(|(key, _)| key.clone())
            .collect();
        assert_eq!(
            node_one,
            [
                key(1, "declaration", 0),
                key(1, "expression", 0),
                key(1, "expression", 1)
            ]
        );
        assert_eq!(map.occurrences(&node(3)).count(), 0);
    }

    /// O-12: a location tag resolves through the map by its node id and
    /// occurrence; a tag naming no node of the package, or an occurrence
    /// the package does not map, refuses with its own cause.
    #[trace("TC-421", "FR-095-AC-4")]
    #[test]
    fn a_location_resolves_or_refuses_by_cause() {
        let map = map();
        let location = |node: u8, role: &str, ordinal| {
            crate::test_context::location(
                self::node(node),
                crate::test_context::origin(role, ordinal),
            )
        };
        assert_eq!(
            map.resolve(&location(2, "type", 0)),
            Ok(&[region("a", 40, 41)][..])
        );
        assert_eq!(
            map.resolve(&location(3, "type", 0)),
            Err(UnresolvedOccurrence::UnknownNode(node(3)))
        );
        assert_eq!(
            map.resolve(&location(2, "type", 1)),
            Err(UnresolvedOccurrence::UnknownOccurrence(key(2, "type", 1)))
        );
    }

    /// The map's own shape: every key maps once, to at least one region.
    #[trace("TC-421", "FR-095-AC-3")]
    #[test]
    fn the_map_refuses_an_empty_or_repeated_entry() {
        assert_eq!(
            PackageSourceMap::from_entries([(key(1, "type", 0), Vec::new())]),
            Err(InvalidProvenance::NoRegion(key(1, "type", 0)))
        );
        assert_eq!(
            PackageSourceMap::from_entries([
                (key(1, "type", 0), vec![region("a", 0, 1)]),
                (key(1, "type", 0), vec![region("a", 2, 3)]),
            ]),
            Err(InvalidProvenance::DuplicateOccurrence(key(1, "type", 0)))
        );
        // A node that already holds two occurrences refuses a repeat too.
        assert_eq!(
            PackageSourceMap::from_entries([
                (key(1, "type", 0), vec![region("a", 0, 1)]),
                (key(1, "type", 1), vec![region("a", 1, 2)]),
                (key(1, "type", 1), vec![region("a", 2, 3)]),
            ]),
            Err(InvalidProvenance::DuplicateOccurrence(key(1, "type", 1)))
        );
    }

    /// Counts complete debug output without retaining its bytes.
    struct ByteCount(usize);

    impl fmt::Write for ByteCount {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            self.0 += text.len();
            Ok(())
        }
    }

    /// A source map of `depth` occurrences whose nodes nest one in the next
    /// (a sum's operand chain), and the byte count of its debug output.
    fn chain_debug(depth: u64) -> (PackageSourceMap, usize) {
        let mut node =
            crate::test_context::node_key("pkg", vec![PathSegment::Text("leaf".into())], 0)
                .unwrap();
        let mut entries = Vec::new();
        for level in 0..depth {
            entries.push((
                OccurrenceKey::new(node.clone(), crate::test_context::origin("operand", level)),
                vec![region("a", level, level + 1)],
            ));
            node = crate::test_context::node_key(
                "pkg",
                vec![PathSegment::Text("add".into()), PathSegment::Node(node)],
                level,
            )
            .unwrap();
        }
        let map = PackageSourceMap::from_entries(entries).unwrap();
        let mut count = ByteCount(0);
        fmt::Write::write_fmt(&mut count, format_args!("{map:?}")).unwrap();
        (map, count.0)
    }

    /// Complete key output preserves every nested node at depth, along with
    /// each key's role, ordinal and source region.
    #[cfg(not(feature = "std"))]
    #[test]
    fn the_map_debug_writes_complete_nested_keys_and_regions() {
        let (map, _) = chain_debug(3);
        let region = |at: u64| {
            alloc::format!(
                "[SourceRegion {{ source: RawSourceRef {{ authority: \"a\", identity: \"unit\" }}, \
                 start: {at}, end: {} }}]",
                at + 1
            )
        };
        assert_eq!(
            alloc::format!("{map:?}"),
            alloc::format!(
                "PackageSourceMap {{ entries: {{\
                 (NodeKey(pkg:[\"add\",NodeKey(pkg:[\"add\",NodeKey(pkg:[\"leaf\",]:0),]:0),]:1), Role(\"operand\"), 2): {}, \
                 (NodeKey(pkg:[\"add\",NodeKey(pkg:[\"leaf\",]:0),]:0), Role(\"operand\"), 1): {}, \
                 (NodeKey(pkg:[\"leaf\",]:0), Role(\"operand\"), 0): {}}} }}",
                region(2), region(1), region(0)
            )
        );
    }

    /// One local table writes each nested identity once and preserves every
    /// entry's role, ordinal and source region.
    #[cfg(feature = "std")]
    #[test]
    fn the_map_debug_names_each_node_once_and_each_entry() {
        let (map, _) = chain_debug(3);
        let region = |at: u64| {
            alloc::format!(
                "[SourceRegion {{ source: RawSourceRef {{ authority: \"a\", identity: \"unit\" }}, \
                 start: {at}, end: {} }}]",
                at + 1
            )
        };
        assert_eq!(
            alloc::format!("{map:?}"),
            alloc::format!(
                "WithNodes {{ value: PackageSourceMap {{ entries: {{\
                 (#2, Role(\"operand\"), 2): {}, \
                 (#1, Role(\"operand\"), 1): {}, \
                 (#0, Role(\"operand\"), 0): {}}} }}, \
                 nodes: {{#0: pkg:[\"leaf\",]:0, #1: pkg:[\"add\",#0,]:0, \
                 #2: pkg:[\"add\",#1,]:1}} }}",
                region(2),
                region(1),
                region(0)
            )
        );
    }

    /// Two maps formatted under one `scoped` call share its table, so a node
    /// both hold is written once; with no `std` each map writes complete keys.
    #[test]
    fn maps_under_one_scope_share_one_table() {
        let (first, _) = chain_debug(3);
        let (second, _) = chain_debug(3);
        struct Both<'a>(&'a PackageSourceMap, &'a PackageSourceMap);
        impl fmt::Debug for Both<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                filament_semantic_value::node_table::scoped(f, &(self.0, self.1))
            }
        }
        let text = alloc::format!("{:?}", Both(&first, &second));
        let expected_leaves = if cfg!(feature = "std") { 1 } else { 6 };
        assert_eq!(text.matches("\"leaf\"").count(), expected_leaves, "{text}");
        assert_eq!(text.matches("PackageSourceMap {").count(), 2, "{text}");
    }

    /// A source map's std debug representation stays linear in nested depth.
    #[cfg(feature = "std")]
    #[test]
    fn the_map_debug_output_grows_linearly_with_depth() {
        let (_, small) = chain_debug(500);
        let (_, middle) = chain_debug(1_000);
        let (_, large) = chain_debug(2_000);
        assert!(middle < small * 5 / 2, "500 -> 1k: {small} -> {middle}");
        assert!(large < middle * 5 / 2, "1k -> 2k: {middle} -> {large}");
        assert!(large < 2_000 * 200, "{large} bytes for 2000 entries");
    }

    /// The output retains every nested operand, including repeated subtrees.
    #[cfg(not(feature = "std"))]
    #[test]
    fn the_map_debug_preserves_every_nested_node_at_depth() {
        for depth in [500_u64, 1_000, 2_000] {
            let (map, _) = chain_debug(depth);
            let text = alloc::format!("{map:?}");
            let depth = usize::try_from(depth).unwrap();
            // Each entry writes its node and every operand nested in it.
            assert_eq!(
                text.matches("NodeKey(pkg:").count(),
                depth * (depth + 1) / 2
            );
            assert_eq!(text.matches("\"leaf\"").count(), depth);
            assert_eq!(text.matches("Role(\"operand\")").count(), depth);
            assert_eq!(text.matches("SourceRegion {").count(), depth);
        }
    }

    /// Debug order is independent of hash-map insertion and allocation order.
    /// Provenance: QSL-1358, QSL-381; component determinism regression.
    #[test]
    fn map_debug_is_independent_of_entry_insertion_order() {
        let (first, _) = chain_debug(20);
        let entries: Vec<_> = first
            .entries
            .values()
            .flat_map(|occurrences| {
                occurrences
                    .values()
                    .map(|(key, regions)| (key.clone(), regions.to_vec()))
            })
            .collect();
        let second = PackageSourceMap::from_entries(entries.into_iter().rev()).unwrap();
        assert_eq!(alloc::format!("{first:?}"), alloc::format!("{second:?}"));
    }
}
