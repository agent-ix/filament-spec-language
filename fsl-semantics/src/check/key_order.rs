// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sorting by [`NodeKey`] order in time independent of how deep keys nest.
//!
//! `NodeKey`'s order is the lexicographic order of its token stream:
//! package, then each path segment (a text, or a nested key's own stream,
//! with text before a nested key and a shorter path first), then the
//! ordinal. A comparison walks two streams until they differ, so two keys
//! that share a deep chain of nested operands cost that chain's depth, and
//! a comparison sort of `n` keys in a chain `d` deep costs `n·d·log n`
//! (QSL-381: depth is unbounded).
//!
//! [`sorted_by_key`] instead ranks every distinct key reachable from the
//! input once, children before parents. A key's place among ranked keys is
//! decided by its own package, texts and ordinal and by its children's
//! ranks, so ranking one key costs its own width times a logarithmic rank
//! comparison, never its depth. The order it produces is exactly
//! `NodeKey::cmp`'s.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

use filament_exact::{NodeKey, PathSegmentView};
use filament_contract_model::NativeJoinChargeKind;
use ix_trace_rs::implements;

use super::{SourceUseBudget, SourceUseLocus, SourceUseRefusal};

/// The existing structural-key ranking under one caller-owned use allowance.
/// Classes are invocation-local indices; they are not structural identities.
pub struct SourceUseKeyOrder {
    ranking: Ranking,
}

impl Default for SourceUseKeyOrder {
    fn default() -> Self { Self::new() }
}

impl SourceUseKeyOrder {
    /// Start an empty ranking without allocating storage.
    pub fn new() -> Self { Self { ranking: Ranking::new() } }

    /// Rank this key's direct shape and each previously unseen shared child.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    pub fn class<B: SourceUseBudget>(
        &mut self, key: &NodeKey, budget: &mut B, locus: SourceUseLocus,
    ) -> Result<usize, SourceUseRefusal<B::Error>> {
        self.ranking.class_using(key, &mut Payment { budget: Some(budget), locus })
    }

    /// The current structural-order rank of a class returned by `class`.
    /// Adding a new class can change ranks, so obtain final ranks after setup.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    pub fn rank<B: SourceUseBudget>(
        &self, class: usize, budget: &mut B, locus: SourceUseLocus,
    ) -> Result<usize, SourceUseRefusal<B::Error>> {
        if class >= self.ranking.representative.len() {
            return Err(SourceUseRefusal::Inconsistent(locus));
        }
        self.ranking.rank_using(class, &mut Payment { budget: Some(budget), locus })
    }
}

struct Unmetered;
impl SourceUseBudget for Unmetered {
    type Error = std::convert::Infallible;
    fn charge(&mut self, _: NativeJoinChargeKind, _: u128, _: SourceUseLocus) -> Result<(), Self::Error> { Ok(()) }
}

struct Payment<'a, B: SourceUseBudget> {
    budget: Option<&'a mut B>,
    locus: SourceUseLocus,
}

impl<B: SourceUseBudget> Payment<'_, B> {
    #[implements("FR-531-AC-68")]
    fn charge(&mut self, kind: NativeJoinChargeKind, amount: u128) -> Result<(), SourceUseRefusal<B::Error>> {
        if let Some(budget) = &mut self.budget {
            budget.charge(kind, amount, self.locus).map_err(SourceUseRefusal::Budget)?;
        }
        Ok(())
    }

    #[implements("FR-531-AC-68")]
    fn work(&mut self, amount: u128) -> Result<(), SourceUseRefusal<B::Error>> {
        self.charge(NativeJoinChargeKind::Work, amount)
    }

    #[implements("FR-531-AC-68")]
    fn reserve<T>(&mut self, values: &mut Vec<T>) -> Result<(), SourceUseRefusal<B::Error>> {
        if values.capacity() == 0 { self.charge(NativeJoinChargeKind::Storage, 1)?; }
        self.charge(NativeJoinChargeKind::Storage, 1)?;
        if self.budget.is_some() && values.len() == values.capacity() {
            let required = values.len().checked_add(1).ok_or(SourceUseRefusal::SizeOverflow(self.locus))?;
            let capacity = values.capacity().checked_mul(2).unwrap_or(required).max(required).max(4);
            let requested = capacity.checked_mul(std::mem::size_of::<T>()).ok_or(SourceUseRefusal::SizeOverflow(self.locus))?;
            values.try_reserve_exact(capacity - values.len()).map_err(|_| SourceUseRefusal::Allocation { requested: requested as u128, locus: self.locus })?;
        }
        Ok(())
    }

    #[implements("FR-531-AC-68")]
    fn compare_text(&mut self, left: &str, right: &str) -> Result<Ordering, SourceUseRefusal<B::Error>> {
        if self.budget.is_none() { return Ok(left.cmp(right)); }
        // Pay the actual compared byte prefix, including the first differing
        // byte; equal prefixes do not cause another scan of the full strings.
        for (left, right) in left.bytes().zip(right.bytes()) {
            self.work(1)?;
            let order = left.cmp(&right);
            if !order.is_eq() { return Ok(order); }
        }
        self.work(1)?;
        Ok(left.len().cmp(&right.len()))
    }
}


/// `items` ascending by `key` in `NodeKey` order; items with equal keys keep
/// their relative order.
pub(crate) fn sorted_by_key<T>(items: Vec<T>, key: impl Fn(&T) -> &NodeKey) -> Vec<T> {
    if items.len() < 2 {
        return items;
    }
    let mut ranking = Ranking::new();
    let classes: Vec<usize> = items.iter().map(|item| ranking.class(key(item))).collect();
    let positions = ranking.positions();
    let mut keyed: Vec<(usize, T)> = classes
        .into_iter()
        .map(|class| positions[class])
        .zip(items)
        .collect();
    keyed.sort_by_key(|(position, _)| *position);
    keyed.into_iter().map(|(_, item)| item).collect()
}

/// Whether every key of `subset` equals some key of `superset`, in time
/// independent of how deep the keys nest: both are ranked once, equal keys
/// sharing a class, so no comparison of two keys walks a shared chain
/// (FR-356-AC-5).
pub fn node_keys_within<'a>(
    subset: impl IntoIterator<Item = &'a NodeKey>,
    superset: impl IntoIterator<Item = &'a NodeKey>,
) -> bool {
    let mut ranking = Ranking::new();
    let mut present =
        std::collections::HashSet::with_hasher(BuildHasherDefault::<IdentityHasher>::default());
    present.extend(superset.into_iter().map(|key| ranking.class(key)));
    subset
        .into_iter()
        .all(|key| present.contains(&ranking.class(key)))
}

/// No tree link.
const NIL: usize = usize::MAX;

/// One distinct key reached: the key, and the shape id of each nested key in
/// path order.
struct Shape {
    key: NodeKey,
    children: Vec<usize>,
}

/// The distinct keys reached so far, each in an equality class, and the
/// classes in a treap ordered by `NodeKey` order. A class's in-order
/// position is its rank; two classes are ordered by walking each to the root.
struct Ranking {
    /// Each key allocation reached, by [`identity`], and its shape.
    ids: HashMap<usize, usize, BuildHasherDefault<IdentityHasher>>,
    shapes: Vec<Shape>,
    /// Each shape's class.
    class_of: Vec<usize>,
    /// Each class's representative shape.
    representative: Vec<usize>,
    left: Vec<usize>,
    right: Vec<usize>,
    parent: Vec<usize>,
    size: Vec<usize>,
    priority: Vec<u64>,
    root: usize,
}

/// One key being reached: its nested keys, and how many are done.
struct Frame {
    key: NodeKey,
    children: Vec<NodeKey>,
    next: usize,
    /// The shape of each nested key already done, in path order.
    built: Vec<usize>,
}

/// What tells one key allocation from another: the address of its package
/// name, which clones of a key share and distinct allocations do not. A key
/// never has an empty package name (`NodeKey` refuses one), so the name is
/// always a heap allocation of its own.
fn identity(key: &NodeKey) -> usize {
    key.package().as_ptr() as usize
}

/// A deterministic hasher for the internal allocation and class indices in
/// this module. These integer keys are process-local bookkeeping; neither
/// map's iteration order contributes to checked output.
#[derive(Default)]
struct IdentityHasher(u64);

impl Hasher for IdentityHasher {
    fn finish(&self) -> u64 {
        mix(self.0)
    }

    fn write(&mut self, bytes: &[u8]) {
        // The keys in these maps are usize values, whose standard Hash
        // implementation uses write_usize. Keep a deterministic fallback for
        // completeness if another internal key type is introduced later.
        self.0 = bytes.iter().fold(0xcbf2_9ce4_8422_2325, |state, byte| {
            (state ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3)
        });
    }

    fn write_usize(&mut self, value: usize) {
        self.0 = u64::try_from(value).unwrap_or(u64::MAX);
    }
}

impl Ranking {
    fn new() -> Self {
        Self {
            ids: HashMap::with_hasher(BuildHasherDefault::default()),
            shapes: Vec::new(),
            class_of: Vec::new(),
            representative: Vec::new(),
            left: Vec::new(),
            right: Vec::new(),
            parent: Vec::new(),
            size: Vec::new(),
            priority: Vec::new(),
            root: NIL,
        }
    }

    /// The shape already built for this very key allocation, if any. Keys
    /// are told apart by allocation, never by comparing them: two equal
    /// keys built apart get two shapes that [`Self::insert`] then puts in
    /// one class by their children's classes, so no step walks a chain.
    fn built(&self, key: &NodeKey) -> Option<usize> {
        self.ids.get(&identity(key)).copied()
    }

    /// The class of `key`, retaining the existing unmetered helper contract.
    fn class(&mut self, key: &NodeKey) -> usize {
        self.class_using(key, &mut Payment::<Unmetered> { budget: None, locus: SourceUseLocus::Root(0) })
            .expect("unmetered key ranking has no admission refusal")
    }

    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn class_using<B: SourceUseBudget>(
        &mut self, key: &NodeKey, payment: &mut Payment<'_, B>,
    ) -> Result<usize, SourceUseRefusal<B::Error>> {
        payment.work(1)?;
        if let Some(id) = self.built(key) { return Ok(self.class_of[id]); }
        let mut stack = Vec::new();
        let first = Frame::new_using(key.clone(), payment)?;
        payment.reserve(&mut stack)?;
        stack.push(first);
        loop {
            payment.work(1)?;
            let Some(frame) = stack.last_mut() else { return Err(SourceUseRefusal::Inconsistent(payment.locus)); };
            if let Some(child) = frame.children.get(frame.next) {
                frame.next += 1;
                payment.work(1)?;
                match self.built(child) {
                    Some(id) => { payment.reserve(&mut frame.built)?; frame.built.push(id); }
                    None => {
                        let child = Frame::new_using(child.clone(), payment)?;
                        payment.reserve(&mut stack)?;
                        stack.push(child);
                    }
                }
                continue;
            }
            let Some(frame) = stack.pop() else { return Err(SourceUseRefusal::Inconsistent(payment.locus)); };
            let id = self.shapes.len();
            payment.reserve(&mut self.shapes)?;
            self.shapes.push(Shape { key: frame.key.clone(), children: frame.built });
            if self.ids.capacity() == 0 { payment.charge(NativeJoinChargeKind::Storage, 1)?; }
            payment.charge(NativeJoinChargeKind::Storage, 1)?;
            if payment.budget.is_some() {
                self.ids.try_reserve(1).map_err(|source| SourceUseRefusal::EntryAllocation { additional: 1, source, locus: payment.locus })?;
            }
            payment.work(1)?;
            self.ids.insert(identity(&frame.key), id);
            let class = self.insert_using(id, payment)?;
            payment.reserve(&mut self.class_of)?;
            self.class_of.push(class);
            match stack.last_mut() {
                Some(parent) => { payment.reserve(&mut parent.built)?; parent.built.push(id); }
                None => return Ok(class),
            }
        }
    }

    /// Place shape `id`, whose children are all placed, in the treap: the
    /// class of an equal key already there, or a new class.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn insert_using<B: SourceUseBudget>(&mut self, id: usize, payment: &mut Payment<'_, B>) -> Result<usize, SourceUseRefusal<B::Error>> {
        let mut parent = NIL;
        let mut went_left = false;
        let mut current = self.root;
        while current != NIL {
            payment.work(1)?;
            match self.compare_using(id, self.representative[current], payment)? {
                Ordering::Equal => return Ok(current),
                Ordering::Less => {
                    parent = current;
                    went_left = true;
                    current = self.left[current];
                }
                Ordering::Greater => {
                    parent = current;
                    went_left = false;
                    current = self.right[current];
                }
            }
        }
        let class = self.representative.len();
        payment.reserve(&mut self.representative)?;
        self.representative.push(id);
        payment.reserve(&mut self.left)?;
        self.left.push(NIL);
        payment.reserve(&mut self.right)?;
        self.right.push(NIL);
        payment.reserve(&mut self.parent)?;
        self.parent.push(parent);
        payment.reserve(&mut self.size)?;
        self.size.push(1);
        payment.reserve(&mut self.priority)?;
        self.priority.push(mix(class as u64));
        if parent == NIL {
            self.root = class;
        } else if went_left {
            self.left[parent] = class;
        } else {
            self.right[parent] = class;
        }
        let mut above = parent;
        while above != NIL {
            payment.work(1)?;
            self.size[above] += 1;
            above = self.parent[above];
        }
        while self.parent[class] != NIL && self.priority[class] > self.priority[self.parent[class]]
        {
            payment.work(1)?;
            self.rotate_up(class);
        }
        Ok(class)
    }

    /// Rotate `node` above its parent, keeping in-order and subtree sizes.
    fn rotate_up(&mut self, node: usize) {
        let parent = self.parent[node];
        let grandparent = self.parent[parent];
        if self.left[parent] == node {
            let moved = self.right[node];
            self.left[parent] = moved;
            if moved != NIL {
                self.parent[moved] = parent;
            }
            self.right[node] = parent;
        } else {
            let moved = self.left[node];
            self.right[parent] = moved;
            if moved != NIL {
                self.parent[moved] = parent;
            }
            self.left[node] = parent;
        }
        self.parent[parent] = node;
        self.parent[node] = grandparent;
        if grandparent == NIL {
            self.root = node;
        } else if self.left[grandparent] == parent {
            self.left[grandparent] = node;
        } else {
            self.right[grandparent] = node;
        }
        self.size[parent] = self.subtree(self.left[parent]) + self.subtree(self.right[parent]) + 1;
        self.size[node] = self.subtree(self.left[node]) + self.subtree(self.right[node]) + 1;
    }

    fn subtree(&self, node: usize) -> usize {
        if node == NIL {
            0
        } else {
            self.size[node]
        }
    }

    /// The in-order position of class `node`.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn rank_using<B: SourceUseBudget>(&self, mut node: usize, payment: &mut Payment<'_, B>) -> Result<usize, SourceUseRefusal<B::Error>> {
        payment.work(1)?;
        let mut rank = self.subtree(self.left[node]);
        while self.parent[node] != NIL {
            payment.work(1)?;
            let parent = self.parent[node];
            if self.right[parent] == node {
                rank += self.subtree(self.left[parent]) + 1;
            }
            node = parent;
        }
        Ok(rank)
    }

    /// Shape `id` against shape `other` in `NodeKey` order, both of whose
    /// children are placed: nested keys compare by their classes' ranks.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn compare_using<B: SourceUseBudget>(&self, id: usize, other: usize, payment: &mut Payment<'_, B>) -> Result<Ordering, SourceUseRefusal<B::Error>> {
        let (left, right) = (&self.shapes[id], &self.shapes[other]);
        let (left_view, right_view) = (left.key.view(), right.key.view());
        let order = payment.compare_text(left_view.package(), right_view.package())?;
        if !order.is_eq() {
            return Ok(order);
        }
        let mut left_children = left.children.iter();
        let mut right_children = right.children.iter();
        let mut left_path = left_view.path();
        let mut right_path = right_view.path();
        loop {
            payment.work(1)?;
            let order = match (left_path.next(), right_path.next()) {
                (None, None) => break,
                (None, Some(_)) => Ordering::Less,
                (Some(_), None) => Ordering::Greater,
                (Some(PathSegmentView::Text(a)), Some(PathSegmentView::Text(b))) => payment.compare_text(a, b)?,
                (Some(PathSegmentView::Text(_)), Some(PathSegmentView::Node(_))) => Ordering::Less,
                (Some(PathSegmentView::Node(_)), Some(PathSegmentView::Text(_))) => {
                    Ordering::Greater
                }
                (Some(PathSegmentView::Node(_)), Some(PathSegmentView::Node(_))) => {
                    match (left_children.next(), right_children.next()) {
                        (Some(&a), Some(&b)) => self.compare_classes_using(a, b, payment)?,
                        _ => Ordering::Equal,
                    }
                }
            };
            if !order.is_eq() {
                return Ok(order);
            }
        }
        payment.work(1)?;
        Ok(left_view.ordinal().cmp(&right_view.ordinal()))
    }

    /// Placed shapes `a` and `b` by their classes' ranks.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn compare_classes_using<B: SourceUseBudget>(&self, a: usize, b: usize, payment: &mut Payment<'_, B>) -> Result<Ordering, SourceUseRefusal<B::Error>> {
        let (a, b) = (self.class_of[a], self.class_of[b]);
        if a == b {
            Ok(Ordering::Equal)
        } else {
            Ok(self.rank_using(a, payment)?.cmp(&self.rank_using(b, payment)?))
        }
    }

    /// Every class's rank, by an in-order walk.
    fn positions(&self) -> Vec<usize> {
        let mut positions = vec![0; self.representative.len()];
        let mut stack = Vec::new();
        let mut current = self.root;
        let mut next = 0;
        while current != NIL || !stack.is_empty() {
            while current != NIL {
                stack.push(current);
                current = self.left[current];
            }
            let Some(node) = stack.pop() else {
                break;
            };
            positions[node] = next;
            next += 1;
            current = self.right[node];
        }
        positions
    }
}

impl Frame {
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn new_using<B: SourceUseBudget>(key: NodeKey, payment: &mut Payment<'_, B>) -> Result<Self, SourceUseRefusal<B::Error>> {
        let mut children = Vec::new();
        for segment in key.view().path() {
            payment.work(1)?;
            match segment {
                PathSegmentView::Node(child) => {
                    payment.reserve(&mut children)?;
                    children.push(child.clone());
                }
                PathSegmentView::Text(_) => {}
            }
        }
        Ok(Self { key, children, next: 0, built: Vec::new() })
    }
}

/// A treap priority: SplitMix64 of the class index, deterministic and
/// spread so the treap's expected depth is logarithmic.
fn mix(value: u64) -> u64 {
    let mut z = value.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;
    use filament_exact::PathSegment;
    use ix_trace_rs::trace;

    #[trace("FR-531-AC-67", "FR-531-AC-68")]
    #[test]
    fn paid_key_ranking_preserves_native_order_and_exact_work_and_storage() {
        #[derive(Clone)]
        struct Allowance { limits: [u128; 2], spent: [u128; 2] }
        impl SourceUseBudget for Allowance {
            type Error = (NativeJoinChargeKind, u128, u128, SourceUseLocus);
            fn charge(&mut self, kind: NativeJoinChargeKind, amount: u128, locus: SourceUseLocus) -> Result<(), Self::Error> {
                let at = match kind { NativeJoinChargeKind::Work => 0, NativeJoinChargeKind::Storage => 1 };
                let attempted = self.spent[at] + amount;
                if attempted > self.limits[at] { return Err((kind, self.limits[at], attempted, locus)); }
                self.spent[at] = attempted;
                Ok(())
            }
        }
        let shared = chain(200, "shared");
        let apart = chain(200, "shared");
        let keys = [
            NodeKey::new("p", vec![text("first"), PathSegment::Node(shared.clone())], 0).unwrap(),
            NodeKey::new("p", vec![text("first"), PathSegment::Node(apart)], 0).unwrap(),
            NodeKey::new("p", vec![text("first"), PathSegment::Node(shared)], 1).unwrap(),
            NodeKey::new("p", vec![text("last")], 0).unwrap(),
        ];
        let run = |budget: &mut Allowance| {
            let mut ranking = SourceUseKeyOrder::new();
            let classes = keys.iter().map(|key| ranking.class(key, budget, SourceUseLocus::Root(3))).collect::<Result<Vec<_>, _>>()?;
            classes.into_iter().map(|class| ranking.rank(class, budget, SourceUseLocus::Root(3))).collect::<Result<Vec<_>, _>>()
        };
        let mut measured = Allowance { limits: [u128::MAX; 2], spent: [0; 2] };
        let ranks = run(&mut measured).expect("paid native ranking");
        for (left, a) in keys.iter().enumerate() {
            for (right, b) in keys.iter().enumerate() {
                assert_eq!(ranks[left].cmp(&ranks[right]), a.cmp(b));
            }
        }
        assert_eq!(ranks[0], ranks[1], "independent equal shared chains coalesce");
        assert!(measured.spent.iter().all(|spent| *spent > 1));
        let exact = Allowance { limits: measured.spent, spent: [0; 2] };
        assert_eq!(run(&mut exact.clone()).expect("exact allowances"), ranks);
        for at in 0..2 {
            let mut short = exact.clone();
            short.limits[at] -= 1;
            let error = run(&mut short).expect_err("first unpaid rank charge");
            let SourceUseRefusal::Budget((kind, bound, attempted, locus)) = error else { panic!("native allowance denial: {error:?}") };
            assert_eq!(kind, if at == 0 { NativeJoinChargeKind::Work } else { NativeJoinChargeKind::Storage });
            assert_eq!(bound, exact.limits[at] - 1);
            assert!(attempted > bound);
            assert_eq!(locus, SourceUseLocus::Root(3));
        }
    }

    /// A chain of `depth` nested keys, built apart on every call.
    fn chain(depth: usize, package: &str) -> NodeKey {
        let mut key = NodeKey::new(package, vec![text("leaf")], 0).unwrap();
        for _ in 0..depth {
            key = NodeKey::new(package, vec![PathSegment::Node(key)], 0).unwrap();
        }
        key
    }

    /// FR-356-AC-5: equal chains built apart are one class, and a chain of another
    /// package or depth is not in the set.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn keys_built_apart_are_within_when_equal_and_not_when_package_or_depth_differs() {
        let (one, two) = (chain(1_000, "p"), chain(1_000, "p"));
        let other = chain(1_000, "q");
        assert!(node_keys_within([&one], [&two]));
        assert!(!node_keys_within([&one, &other], [&two]));
        assert!(node_keys_within([&two], [&two, &other]));
        assert!(!node_keys_within([&chain(999, "p")], [&two]));
    }

    /// FR-356-AC-5: the memo is by allocation, so clones of one key share a
    /// class and a node shared by many parents is ranked once and orders
    /// the parents by its class.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn clones_and_a_shared_child_keep_one_class_and_the_node_key_order() {
        let shared = chain(50, "p");
        let parent =
            |ordinal| NodeKey::new("p", vec![PathSegment::Node(shared.clone())], ordinal).unwrap();
        let parents: Vec<NodeKey> = [3, 1, 2].into_iter().map(parent).collect();
        let mut ranking = Ranking::new();
        let child = ranking.class(&shared);
        assert_eq!(
            ranking.class(&shared.clone()),
            child,
            "a clone is its key's class"
        );
        let classes: Vec<usize> = parents.iter().map(|key| ranking.class(key)).collect();
        assert_eq!(ranking.class(&parents[0].clone()), classes[0]);
        assert_eq!(
            ranking.class(&shared),
            child,
            "the shared child is ranked once"
        );
        let sorted = sorted_by_key(parents.clone(), |key| key);
        let mut expected = parents;
        expected.sort();
        assert_eq!(sorted, expected);
    }

    fn text(value: &str) -> PathSegment {
        PathSegment::Text(value.to_owned())
    }

    /// A small deterministic generator: keys over two packages, short texts,
    /// two ordinals and nested earlier keys, so equal, prefix and nested
    /// orderings all occur.
    fn keys(count: usize) -> Vec<NodeKey> {
        let mut state = 0x1234_5678_u64;
        let mut next = move |bound: usize| {
            state = mix(state);
            usize::try_from(state % bound as u64).unwrap()
        };
        let mut keys: Vec<NodeKey> = Vec::new();
        for _ in 0..count {
            let width = 1 + next(3);
            let mut path = Vec::new();
            for _ in 0..width {
                if !keys.is_empty() && next(2) == 0 {
                    let pick = next(keys.len());
                    path.push(PathSegment::Node(keys[pick].clone()));
                } else {
                    path.push(text(["a", "b", "ab", ""][next(4)]));
                }
            }
            let package = ["p", "q"][next(2)];
            keys.push(NodeKey::new(package, path, next(2) as u64).unwrap());
        }
        keys
    }

    /// The ranking orders keys exactly as `NodeKey::cmp` does, equal keys
    /// built apart included.
    #[trace("NFR-141-AC-14")]
    #[test]
    fn ranks_agree_with_node_key_order() {
        let mut input = keys(400);
        // Rebuild some keys independently so equal keys need not share storage.
        let rebuilt: Vec<NodeKey> = input
            .iter()
            .step_by(7)
            .map(|key| key.try_clone().unwrap())
            .collect();
        input.extend(rebuilt);
        input.reverse();
        let mut expected = input.clone();
        expected.sort();
        let actual = sorted_by_key(input, |key| key);
        assert_eq!(actual, expected);
        for pair in actual.windows(2) {
            assert!(pair[0] <= pair[1]);
        }
    }

    /// Equal keys keep their input order.
    #[test]
    fn sorting_is_stable() {
        let a = NodeKey::new("p", vec![text("a")], 0).unwrap();
        let b = NodeKey::new("p", vec![text("b")], 0).unwrap();
        let items = vec![
            (b.clone(), 0),
            (a.clone(), 1),
            (b.clone(), 2),
            (a.try_clone().unwrap(), 3),
        ];
        let order: Vec<i32> = sorted_by_key(items, |(key, _)| key)
            .into_iter()
            .map(|(_, index)| index)
            .collect();
        assert_eq!(order, vec![1, 3, 0, 2]);
    }

    /// A chain 50,000 keys deep sorts as `NodeKey::cmp` orders it, from
    /// either end.
    #[test]
    fn a_deep_chain_sorts_by_rank() {
        let mut chain = vec![NodeKey::new("p", vec![text("leaf")], 0).unwrap()];
        for _ in 0..50_000 {
            let inner = chain.last().cloned().unwrap();
            chain.push(
                NodeKey::new("p", vec![text("option"), PathSegment::Node(inner)], 0).unwrap(),
            );
        }
        let positions: Vec<usize> = (0..chain.len()).collect();
        let reversed: Vec<(NodeKey, usize)> = chain.iter().cloned().zip(positions).rev().collect();
        let sorted = sorted_by_key(reversed, |(key, _)| key);
        // `leaf` sorts before `option`, so each wrapper follows its operand.
        assert!(sorted.iter().map(|(_, at)| *at).eq(0..chain.len()));
        assert!(chain[0] < chain[1] && chain[1] < chain[2]);
    }
}
