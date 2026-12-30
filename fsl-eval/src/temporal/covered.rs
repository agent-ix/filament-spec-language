// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-502, FR-820: the covered positions of one ledger binding, as one
//! persistent set shared by every ledger that holds it.
//!
//! A monitor carries one ledger forward and reports it after every step.
//! Each report keeps the covered set as it was at that step, so a set held
//! by value would make every step cost the whole prefix. [`CoveredList`] is a
//! persistent set: a clone is a view of the set at that moment, O(1) to
//! take, and an insertion copies only the path to the new position (expected
//! O(log n)) and leaves every earlier view unchanged. Monitors can remove
//! the oldest covered position without changing earlier views. The set lists its positions in identity-then-stamp order, the
//! order the ledger's wire form writes, and two sets are equal when they
//! hold the same positions.
//!
//! The set stores and orders positions by identity then stamp, and
//! membership is by identity (`get_by_identity`, FR-502): the ledger adds a
//! position only when its identity is not held. A record sample's content
//! fingerprint (FR-993) is integrity data the set holds beside its key,
//! never part of membership or order.
//!
//! The set is a treap whose priorities are a hash of each position's key, so its
//! shape depends only on the positions it holds and not on the order they
//! arrived in.

use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::Arc;

use filament_walk::drop_children;
use ix_trace_rs::implements;

use super::ledger::ObservedPosition;
use super::OrderKey;

type Link = Option<Arc<Node>>;

struct Node {
    position: ObservedPosition,
    ordinal: u64,
    order_key: Option<Arc<OrderKey>>,
    priority: u64,
    left: Link,
    right: Link,
    oldest: u64,
}

impl Drop for Node {
    /// A long path of nodes no other view shares drops from a heap stack;
    /// a shared subtree only loses this reference.
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |node, out| {
            for link in [node.left.take(), node.right.take()] {
                if let Some(Ok(child)) = link.map(Arc::try_unwrap) {
                    out.push(child);
                }
            }
        });
    }
}

/// The covered positions of one ledger binding (FR-502): a persistent
/// set whose clones share structure (FR-820).
#[derive(Clone, Default)]
pub struct CoveredList {
    root: Link,
    len: usize,
}

/// The key the set orders and finds a position by.
fn key(position: &ObservedPosition) -> (&str, u64) {
    (position.identity.as_str(), position.stamp)
}

fn priority_of(position: &ObservedPosition) -> u64 {
    let mut hasher = DefaultHasher::new();
    key(position).hash(&mut hasher);
    hasher.finish()
}

/// Copy a position while reporting string-buffer reservation failures.
#[implements("FR-643-AC-29")]
fn try_clone_position(position: &ObservedPosition) -> Result<ObservedPosition, usize> {
    let mut identity = String::new();
    identity
        .try_reserve_exact(position.identity.len())
        .map_err(|_| position.identity.len())?;
    identity.push_str(&position.identity);
    let fingerprint = if let Some(value) = &position.fingerprint {
        let mut copy = String::new();
        copy.try_reserve_exact(value.len())
            .map_err(|_| value.len())?;
        copy.push_str(value);
        Some(copy)
    } else {
        None
    };
    Ok(ObservedPosition {
        identity,
        stamp: position.stamp,
        fingerprint,
    })
}

fn node(
    position: ObservedPosition,
    (ordinal, order_key): (u64, Option<Arc<OrderKey>>),
    priority: u64,
    left: Link,
    right: Link,
) -> Arc<Node> {
    let oldest = left
        .iter()
        .chain(right.iter())
        .fold(ordinal, |oldest, child| oldest.min(child.oldest));
    Arc::new(Node {
        position,
        ordinal,
        order_key,
        priority,
        left,
        right,
        oldest,
    })
}

/// Which link of a node a walk down the treap followed.
#[derive(Clone, Copy)]
enum Side {
    Left,
    Right,
}

/// A copy of `held` with the link on `side` replaced by `link` and the
/// other link shared.
fn relinked(held: &Node, side: Side, link: Link) -> Arc<Node> {
    match side {
        Side::Left => node(
            held.position.clone(),
            (held.ordinal, held.order_key.clone()),
            held.priority,
            link,
            held.right.clone(),
        ),
        Side::Right => node(
            held.position.clone(),
            (held.ordinal, held.order_key.clone()),
            held.priority,
            held.left.clone(),
            link,
        ),
    }
}

/// Fallible counterpart used while publishing a bounded monitor view.
#[implements("FR-643-AC-29")]
fn try_relinked(held: &Node, side: Side, link: Link) -> Result<Arc<Node>, usize> {
    let position = try_clone_position(&held.position)?;
    Ok(match side {
        Side::Left => node(
            position,
            (held.ordinal, held.order_key.clone()),
            held.priority,
            link,
            held.right.clone(),
        ),
        Side::Right => node(
            position,
            (held.ordinal, held.order_key.clone()),
            held.priority,
            held.left.clone(),
            link,
        ),
    })
}

/// The positions of `link` keyed below `at` and above it; `at`'s key is not
/// held. The walk down records the path, and the copies are built on the way
/// back up, deepest first, on a heap stack.
fn split(mut link: Option<&Arc<Node>>, at: &ObservedPosition) -> (Link, Link) {
    let mut path = Vec::new();
    while let Some(held) = link {
        if key(&held.position) < key(at) {
            path.push((held, Side::Right));
            link = held.right.as_ref();
        } else {
            path.push((held, Side::Left));
            link = held.left.as_ref();
        }
    }
    let (mut below, mut above) = (None, None);
    while let Some((held, side)) = path.pop() {
        match side {
            // `held` sorts below `at`: it keeps its left subtree and takes
            // the lower part of its right one.
            Side::Right => below = Some(relinked(held, Side::Right, below)),
            // `held` sorts above `at`: it keeps its right subtree and takes
            // the upper part of its left one.
            Side::Left => above = Some(relinked(held, Side::Left, above)),
        }
    }
    (below, above)
}

#[implements("FR-643-AC-29")]
fn try_split(
    mut link: Option<&Arc<Node>>,
    at: &ObservedPosition,
    reserve: &mut impl FnMut(&mut Vec<(&Arc<Node>, Side)>, usize) -> Result<(), usize>,
) -> Result<(Link, Link), usize> {
    let mut depth = 0usize;
    let mut scan = link;
    while let Some(held) = scan {
        depth = depth.saturating_add(1);
        scan = if key(&held.position) < key(at) {
            held.right.as_ref()
        } else {
            held.left.as_ref()
        };
    }
    let mut path = Vec::new();
    reserve(&mut path, depth)?;
    while let Some(held) = link {
        if key(&held.position) < key(at) {
            path.push((held, Side::Right));
            link = held.right.as_ref();
        } else {
            path.push((held, Side::Left));
            link = held.left.as_ref();
        }
    }
    let (mut below, mut above) = (None, None);
    while let Some((held, side)) = path.pop() {
        match side {
            Side::Right => below = Some(try_relinked(held, Side::Right, below)?),
            Side::Left => above = Some(try_relinked(held, Side::Left, above)?),
        }
    }
    Ok((below, above))
}

/// `link` with `position`, which it does not hold, copying only the path to
/// it. The path is recorded on the way down and copied on the way up.
fn insert(
    mut link: Option<&Arc<Node>>,
    position: ObservedPosition,
    order: (u64, Option<Arc<OrderKey>>),
    priority: u64,
) -> Arc<Node> {
    let mut path = Vec::new();
    let mut inserted = loop {
        match link {
            None => break node(position, order, priority, None, None),
            Some(held) if priority > held.priority => {
                let (left, right) = split(Some(held), &position);
                break node(position, order, priority, left, right);
            }
            Some(held) if key(&position) < key(&held.position) => {
                path.push((held, Side::Left));
                link = held.left.as_ref();
            }
            Some(held) => {
                path.push((held, Side::Right));
                link = held.right.as_ref();
            }
        }
    };
    while let Some((held, side)) = path.pop() {
        inserted = relinked(held, side, Some(inserted));
    }
    inserted
}

#[implements("FR-643-AC-29")]
fn try_insert(
    mut link: Option<&Arc<Node>>,
    position: ObservedPosition,
    order: (u64, Option<Arc<OrderKey>>),
    priority: u64,
    reserve: &mut impl FnMut(&mut Vec<(&Arc<Node>, Side)>, usize) -> Result<(), usize>,
) -> Result<Arc<Node>, usize> {
    let mut depth = 0usize;
    let mut scan = link;
    while let Some(held) = scan {
        if priority > held.priority {
            break;
        }
        depth = depth.saturating_add(1);
        scan = if key(&position) < key(&held.position) {
            held.left.as_ref()
        } else {
            held.right.as_ref()
        };
    }
    let mut path = Vec::new();
    reserve(&mut path, depth)?;
    let mut inserted = loop {
        match link {
            None => break node(position, order, priority, None, None),
            Some(held) if priority > held.priority => {
                let (left, right) = try_split(Some(held), &position, reserve)?;
                break node(position, order, priority, left, right);
            }
            Some(held) if key(&position) < key(&held.position) => {
                path.push((held, Side::Left));
                link = held.left.as_ref();
            }
            Some(held) => {
                path.push((held, Side::Right));
                link = held.right.as_ref();
            }
        }
    };
    while let Some((held, side)) = path.pop() {
        inserted = try_relinked(held, side, Some(inserted))?;
    }
    Ok(inserted)
}

/// Join two arms after removing the node that used to separate their keys.
fn merge(mut left: Link, mut right: Link) -> Link {
    let mut path = Vec::new();
    while let (Some(l), Some(r)) = (&left, &right) {
        if l.priority > r.priority {
            path.push((Arc::clone(l), Side::Right));
            left = l.right.clone();
        } else {
            path.push((Arc::clone(r), Side::Left));
            right = r.left.clone();
        }
    }
    let mut joined = left.or(right);
    while let Some((held, side)) = path.pop() {
        joined = Some(relinked(&held, side, joined));
    }
    joined
}

/// Fallible counterpart to `merge` used by monitor-window eviction.
#[implements("FR-643-AC-29")]
fn try_merge(mut left: Link, mut right: Link) -> Result<Link, usize> {
    let mut depth = 0usize;
    let (mut scan_left, mut scan_right) = (left.as_ref(), right.as_ref());
    while let (Some(l), Some(r)) = (scan_left, scan_right) {
        depth = depth.saturating_add(1);
        if l.priority > r.priority {
            scan_left = l.right.as_ref();
        } else {
            scan_right = r.left.as_ref();
        }
    }
    let mut path = Vec::new();
    path.try_reserve_exact(depth)
        .map_err(|_| depth.saturating_mul(std::mem::size_of::<(Arc<Node>, Side)>()))?;
    while let (Some(l), Some(r)) = (&left, &right) {
        if l.priority > r.priority {
            path.push((Arc::clone(l), Side::Right));
            left = l.right.clone();
        } else {
            path.push((Arc::clone(r), Side::Left));
            right = r.left.clone();
        }
    }
    let mut joined = left.or(right);
    while let Some((held, side)) = path.pop() {
        joined = Some(try_relinked(&held, side, joined)?);
    }
    Ok(joined)
}

impl CoveredList {
    /// Remove the member with the oldest absolute position, preserving shared earlier views.
    pub(crate) fn pop_oldest(&mut self) -> Option<(u64, ObservedPosition)> {
        let mut current = self.root.as_ref()?;
        let oldest = current.oldest;
        let mut path = Vec::new();
        loop {
            if let Some(left) = current.left.as_ref().filter(|child| child.oldest == oldest) {
                path.push((current, Side::Left));
                current = left;
            } else if current.ordinal == oldest {
                break;
            } else {
                path.push((current, Side::Right));
                current = current.right.as_ref()?;
            }
        }
        let position = current.position.clone();
        let mut rest = merge(current.left.clone(), current.right.clone());
        while let Some((held, side)) = path.pop() {
            rest = Some(relinked(held, side, rest));
        }
        self.root = rest;
        self.len -= 1;
        Some((oldest, position))
    }

    /// Fallible counterpart used when publishing a monitor retention window.
    #[implements("FR-643-AC-29")]
    pub(crate) fn try_pop_oldest(&mut self) -> Result<Option<(u64, ObservedPosition)>, usize> {
        self.try_pop_oldest_with_reserve(|path, depth| {
            path.try_reserve_exact(depth)
                .map_err(|_| depth.saturating_mul(std::mem::size_of::<(&Node, Side)>()))
        })
    }

    #[implements("FR-643-AC-29")]
    fn try_pop_oldest_with_reserve(
        &mut self,
        reserve: impl FnOnce(&mut Vec<(&Node, Side)>, usize) -> Result<(), usize>,
    ) -> Result<Option<(u64, ObservedPosition)>, usize> {
        let Some(root) = self.root.as_ref() else {
            return Ok(None);
        };
        let oldest = root.oldest;
        let mut depth = 0usize;
        let mut scan = Some(root);
        while let Some(current) = scan {
            if let Some(left) = current.left.as_ref().filter(|child| child.oldest == oldest) {
                depth = depth.saturating_add(1);
                scan = Some(left);
            } else if current.ordinal == oldest {
                break;
            } else {
                depth = depth.saturating_add(1);
                scan = current.right.as_ref();
            }
        }
        let mut path = Vec::new();
        reserve(&mut path, depth)?;
        let Some(mut current) = self.root.as_ref() else {
            return Ok(None);
        };
        loop {
            if let Some(left) = current.left.as_ref().filter(|child| child.oldest == oldest) {
                path.push((current, Side::Left));
                current = left;
            } else if current.ordinal == oldest {
                break;
            } else {
                path.push((current, Side::Right));
                let Some(right) = current.right.as_ref() else {
                    return Ok(None);
                };
                current = right;
            }
        }
        let position = try_clone_position(&current.position)?;
        let mut rest = try_merge(current.left.clone(), current.right.clone())?;
        while let Some((held, side)) = path.pop() {
            rest = Some(try_relinked(held, side, rest)?);
        }
        self.root = rest;
        self.len -= 1;
        Ok(Some((oldest, position)))
    }

    /// A set with no position.
    pub fn new() -> Self {
        Self::default()
    }

    /// How many positions the set holds.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether the set holds no position.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Whether the set holds a position keyed as `position` is.
    pub fn contains(&self, position: &ObservedPosition) -> bool {
        self.get(position).is_some()
    }

    /// The held position keyed as `position` is (its identity and stamp),
    /// with the fingerprint it was covered with.
    pub fn get(&self, position: &ObservedPosition) -> Option<&ObservedPosition> {
        let mut link = self.root.as_ref();
        while let Some(held) = link {
            link = match key(position).cmp(&key(&held.position)) {
                std::cmp::Ordering::Less => held.left.as_ref(),
                std::cmp::Ordering::Greater => held.right.as_ref(),
                std::cmp::Ordering::Equal => return Some(&held.position),
            };
        }
        None
    }

    /// The held position with `identity`, at whatever stamp it was covered
    /// (the least stamp when more than one is held): FR-502's "membership
    /// uses the identity only".
    pub fn get_by_identity(&self, identity: &str) -> Option<&ObservedPosition> {
        let mut link = self.root.as_ref();
        let mut found = None;
        while let Some(held) = link {
            link = match identity.cmp(held.position.identity.as_str()) {
                std::cmp::Ordering::Less => held.left.as_ref(),
                std::cmp::Ordering::Greater => held.right.as_ref(),
                std::cmp::Ordering::Equal => {
                    found = Some(&held.position);
                    held.left.as_ref()
                }
            };
        }
        found
    }

    /// Add `position`; returns whether its key was not held already. Every other
    /// view of the set is unchanged.
    pub fn insert(&mut self, position: ObservedPosition) -> bool {
        let ordinal = position.stamp;
        self.insert_at(position, ordinal, None)
    }

    /// Add a position at its absolute index in an incrementally carried trace.
    pub(crate) fn insert_at(
        &mut self,
        position: ObservedPosition,
        ordinal: u64,
        order_key: Option<OrderKey>,
    ) -> bool {
        if self.contains(&position) {
            return false;
        }
        let priority = priority_of(&position);
        self.root = Some(insert(
            self.root.as_ref(),
            position,
            (ordinal, order_key.map(Arc::new)),
            priority,
        ));
        self.len = self.len.saturating_add(1);
        true
    }

    /// Fallible insertion used while publishing a bounded monitor window.
    #[implements("FR-643-AC-29")]
    pub(crate) fn try_insert_at(
        &mut self,
        position: &ObservedPosition,
        ordinal: u64,
        order_key: Option<Arc<OrderKey>>,
    ) -> Result<bool, usize> {
        self.try_insert_at_with_reserve(position, ordinal, order_key, |path, depth| {
            path.try_reserve_exact(depth)
                .map_err(|_| depth.saturating_mul(std::mem::size_of::<(&Arc<Node>, Side)>()))
        })
    }

    #[implements("FR-643-AC-29")]
    fn try_insert_at_with_reserve(
        &mut self,
        position: &ObservedPosition,
        ordinal: u64,
        order_key: Option<Arc<OrderKey>>,
        mut reserve: impl FnMut(&mut Vec<(&Arc<Node>, Side)>, usize) -> Result<(), usize>,
    ) -> Result<bool, usize> {
        if self.contains(position) {
            return Ok(false);
        }
        let priority = priority_of(position);
        let owned = try_clone_position(position)?;
        self.root = Some(try_insert(
            self.root.as_ref(),
            owned,
            (ordinal, order_key),
            priority,
            &mut reserve,
        )?);
        self.len += 1;
        Ok(true)
    }

    /// Whether `self` and `other` are one version of one set: the same
    /// shared structure, so neither holds a position the other lacks.
    pub fn shares(&self, other: &Self) -> bool {
        self.len == other.len
            && match (&self.root, &other.root) {
                (Some(left), Some(right)) => Arc::ptr_eq(left, right),
                (None, None) => true,
                (Some(_), None) | (None, Some(_)) => false,
            }
    }

    /// The positions, in identity-then-stamp order.
    pub fn iter(&self) -> Iter<'_> {
        let mut iter = Iter { stack: Vec::new() };
        iter.descend(self.root.as_ref());
        iter
    }

    pub(crate) fn with_order(
        &self,
    ) -> impl Iterator<Item = (&ObservedPosition, u64, Option<&OrderKey>)> {
        let mut iter = self.iter();
        std::iter::from_fn(move || {
            iter.next_node()
                .map(|node| (&node.position, node.ordinal, node.order_key.as_deref()))
        })
    }
}

/// The positions of a [`CoveredList`], in identity-then-stamp order.
pub struct Iter<'a> {
    stack: Vec<&'a Node>,
}

impl<'a> Iter<'a> {
    fn descend(&mut self, mut link: Option<&'a Arc<Node>>) {
        while let Some(held) = link {
            self.stack.push(held);
            link = held.left.as_ref();
        }
    }

    fn next_node(&mut self) -> Option<&'a Node> {
        let held = self.stack.pop()?;
        self.descend(held.right.as_ref());
        Some(held)
    }
}

impl<'a> Iterator for Iter<'a> {
    type Item = &'a ObservedPosition;

    fn next(&mut self) -> Option<Self::Item> {
        self.next_node().map(|held| &held.position)
    }
}

impl<'a> IntoIterator for &'a CoveredList {
    type Item = &'a ObservedPosition;
    type IntoIter = Iter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl PartialEq for CoveredList {
    fn eq(&self, other: &Self) -> bool {
        self.shares(other) || (self.len == other.len && self.iter().eq(other.iter()))
    }
}

impl Eq for CoveredList {}

impl std::fmt::Debug for CoveredList {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

impl Extend<ObservedPosition> for CoveredList {
    fn extend<I: IntoIterator<Item = ObservedPosition>>(&mut self, positions: I) {
        for position in positions {
            self.insert(position);
        }
    }
}

impl FromIterator<ObservedPosition> for CoveredList {
    fn from_iter<I: IntoIterator<Item = ObservedPosition>>(positions: I) -> Self {
        let mut list = Self::new();
        list.extend(positions);
        list
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use ix_trace_rs::trace;

    use super::*;

    fn at(identity: &str, stamp: u64) -> ObservedPosition {
        ObservedPosition {
            identity: identity.to_owned(),
            stamp,
            fingerprint: None,
        }
    }

    #[trace("FR-643-AC-29")]
    #[test]
    fn monitor_eviction_reservation_failure_keeps_the_published_root() {
        let mut list: CoveredList = [at("a", 0), at("b", 1), at("c", 2)].into_iter().collect();
        let before = list.clone();
        let result = list.try_pop_oldest_with_reserve(|path, _| {
            path.try_reserve_exact(usize::MAX).map_err(|_| usize::MAX)
        });
        assert_eq!(result, Err(usize::MAX));
        assert!(list.shares(&before), "failed eviction keeps the old root");
        assert_eq!(list.len(), 3);
    }

    #[trace("FR-643-AC-29")]
    #[test]
    fn monitor_publication_insert_reservation_failure_keeps_the_prior_root() {
        let mut list: CoveredList = [at("a", 0), at("c", 2)].into_iter().collect();
        let before = list.clone();
        let result = list.try_insert_at_with_reserve(&at("b", 1), 1, None, |path, _| {
            path.try_reserve_exact(usize::MAX).map_err(|_| usize::MAX)
        });
        assert_eq!(result, Err(usize::MAX));
        assert!(list.shares(&before), "failed insertion keeps the old root");
        assert_eq!(list.len(), 2);
    }

    #[trace("FR-502-AC-7", "FR-820-AC-1")]
    #[test]
    fn the_set_lists_its_positions_as_a_sorted_set_does_and_earlier_views_stay() {
        let mut list = CoveredList::new();
        let mut set = BTreeSet::new();
        let mut views = Vec::new();
        for n in 0..300u64 {
            let position = at(&format!("p{}", (n * 7919) % 211), n % 13);
            assert_eq!(list.insert(position.clone()), set.insert(position.clone()));
            assert!(list.contains(&position));
            assert!(!list.insert(position));
            views.push((list.clone(), set.clone()));
        }
        for (view, expected) in &views {
            assert_eq!(view.len(), expected.len());
            assert!(view.iter().eq(expected.iter()));
            assert_eq!(format!("{view:?}"), format!("{expected:?}"));
        }
        assert!(!list.contains(&at("absent", 0)));
        let rebuilt: CoveredList = set.iter().rev().cloned().collect();
        assert_eq!(rebuilt, list);
        assert!(!rebuilt.shares(&list));
        assert!(list.clone().shares(&list));
    }

    const DEPTH: usize = 100_000;

    fn on_small_stack(run: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(run)
            .expect("the thread starts")
            .join()
            .expect("no overflow on a 512 KiB stack");
    }

    /// A treap whose shape is one right spine of `DEPTH` nodes: keys ascend
    /// down the spine and priorities fall, so it is a valid treap. Built
    /// from `Node` directly, deepest first, with no recursion.
    fn right_spine() -> CoveredList {
        let mut root = None;
        for index in (0..DEPTH).rev() {
            let priority = u64::try_from(DEPTH - index).expect("fits") + 1;
            root = Some(node(
                at(&format!("p{index:06}"), 0),
                (0, None),
                priority,
                None,
                root,
            ));
        }
        CoveredList { root, len: DEPTH }
    }

    /// TC-902: inserting at the bottom of a 100,000-deep path and splitting
    /// along it copy the path from a heap stack on a 512 KiB stack, and the
    /// copies and the original drop there too.
    #[trace("FR-820-AC-1", "TC-902")]
    #[test]
    fn deep_insert_and_split_run_on_a_small_stack() {
        on_small_stack(|| {
            let list = right_spine();
            let last = at("q", 0);
            let deeper = insert(list.root.as_ref(), last.clone(), (last.stamp, None), 0);
            let grown = CoveredList {
                root: Some(deeper),
                len: DEPTH + 1,
            };
            assert!(grown.contains(&last));
            assert!(!list.contains(&last));
            assert_eq!(grown.iter().count(), DEPTH + 1);
            assert_eq!(grown.iter().last(), Some(&last));

            let (below, above) = split(list.root.as_ref(), &at("p050000", 0));
            let below = CoveredList {
                root: below,
                len: 50_000,
            };
            let above = CoveredList {
                root: above,
                len: 50_000,
            };
            assert_eq!(below.iter().count(), 50_000);
            assert_eq!(above.iter().count(), 50_000);
            assert!(below
                .iter()
                .all(|position| position.identity.as_str() < "p050000"));
            assert!(above
                .iter()
                .all(|position| position.identity.as_str() >= "p050000"));
            drop((list, grown, below, above));
        });
    }

    /// TC-902, FR-356-AC-8: a 1,000,000-node path drops from a heap stack on
    /// a 512 KiB stack, and a subtree another view still holds survives the
    /// drop of the view that shared it.
    #[trace("FR-356-AC-8", "TC-902")]
    #[test]
    fn deep_path_drops_on_a_small_stack_and_shared_subtrees_survive() {
        on_small_stack(|| {
            let mut root = None;
            for index in 0..1_000_000_u64 {
                root = Some(node(at("p", index), (index, None), index, root, None));
            }
            let shared = root.as_ref().and_then(|top| top.left.clone());
            drop(root);
            let shared = shared.expect("the path has a second node");
            assert_eq!(shared.position.stamp, 999_998);
            drop(shared);
        });
    }

    /// The recursive [`split`] body replaced, kept as its oracle.
    fn split_recursive(link: Option<&Arc<Node>>, at: &ObservedPosition) -> (Link, Link) {
        let Some(held) = link else {
            return (None, None);
        };
        if key(&held.position) < key(at) {
            let (below, above) = split_recursive(held.right.as_ref(), at);
            let kept = node(
                held.position.clone(),
                (held.ordinal, held.order_key.clone()),
                held.priority,
                held.left.clone(),
                below,
            );
            (Some(kept), above)
        } else {
            let (below, above) = split_recursive(held.left.as_ref(), at);
            let kept = node(
                held.position.clone(),
                (held.ordinal, held.order_key.clone()),
                held.priority,
                above,
                held.right.clone(),
            );
            (below, Some(kept))
        }
    }

    /// The recursive [`insert`] body replaced, kept as its oracle.
    fn insert_recursive(
        link: Option<&Arc<Node>>,
        position: ObservedPosition,
        priority: u64,
    ) -> Arc<Node> {
        let order = (position.stamp, None);
        match link {
            None => node(position, order, priority, None, None),
            Some(held) if priority > held.priority => {
                let (left, right) = split_recursive(Some(held), &position);
                node(position, order, priority, left, right)
            }
            Some(held) if key(&position) < key(&held.position) => node(
                held.position.clone(),
                (held.ordinal, held.order_key.clone()),
                held.priority,
                Some(insert_recursive(held.left.as_ref(), position, priority)),
                held.right.clone(),
            ),
            Some(held) => node(
                held.position.clone(),
                (held.ordinal, held.order_key.clone()),
                held.priority,
                held.left.clone(),
                Some(insert_recursive(held.right.as_ref(), position, priority)),
            ),
        }
    }

    /// A small treap's whole shape, keys and priorities as text.
    fn shape(link: Option<&Arc<Node>>) -> String {
        match link {
            None => "-".to_owned(),
            Some(held) => format!(
                "({} {}:{}/{} {})",
                shape(held.left.as_ref()),
                held.position.identity,
                held.position.stamp,
                held.priority,
                shape(held.right.as_ref())
            ),
        }
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % bound
        }
    }

    /// Inserting and splitting on the heap stack build the same treaps as
    /// the recursive bodies: the same shape, keys and priorities after each
    /// insert of a random sequence (priorities hashed, as the set draws
    /// them, or random), and the same two halves when it is split at a
    /// random key, held or not.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn insert_and_split_match_the_recursive_bodies() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut splits = 0;
        for round in 0..400 {
            let (mut walked, mut expected): (Link, Link) = (None, None);
            let mut held = BTreeSet::new();
            for _ in 0..1 + rng.below(40) {
                let position = at(&format!("p{}", rng.below(30)), rng.below(3));
                if !held.insert((position.identity.clone(), position.stamp)) {
                    continue;
                }
                let priority = if round % 2 == 0 {
                    priority_of(&position)
                } else {
                    rng.below(50)
                };
                walked = Some(insert(
                    walked.as_ref(),
                    position.clone(),
                    (position.stamp, None),
                    priority,
                ));
                expected = Some(insert_recursive(expected.as_ref(), position, priority));
                assert_eq!(shape(walked.as_ref()), shape(expected.as_ref()));
            }
            for _ in 0..4 {
                let cut = at(&format!("p{}", rng.below(32)), rng.below(4));
                if held.contains(&(cut.identity.clone(), cut.stamp)) {
                    continue;
                }
                let (below, above) = split(walked.as_ref(), &cut);
                let (oracle_below, oracle_above) = split_recursive(expected.as_ref(), &cut);
                assert_eq!(shape(below.as_ref()), shape(oracle_below.as_ref()));
                assert_eq!(shape(above.as_ref()), shape(oracle_above.as_ref()));
                splits += 1;
            }
        }
        assert!(splits > 500, "the generator splits: {splits}");
    }
}
