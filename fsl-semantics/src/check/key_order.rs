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
//! input once in Exact's batch [`NodeRankTable`], children before parents,
//! so ranking one key costs its own width times a logarithmic rank
//! comparison, never its depth. The order it produces is exactly
//! `NodeKey::cmp`'s.

use std::alloc::Layout;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::convert::Infallible;
use std::hash::{BuildHasher, BuildHasherDefault, Hash, Hasher};

use filament_contract_model::NativeJoinChargeKind;
use filament_exact::{
    NodeKey, NodeKeyView, NodeRankTable, PathSegmentView, RankError, RankRequest,
};
use ix_trace_rs::implements;

use super::{SourceUseBudget, SourceUseLocus, SourceUseRefusal};

/// The existing structural-key ranking under one caller-owned use allowance.
/// Classes are invocation-local indices; they are not structural identities.
/// A failed operation fuses the owner; recovery requires a new owner and allowance.
pub struct SourceUseKeyOrder<'k> {
    ranking: Ranking<'k>,
    failed: Option<SourceUseLocus>,
}

impl Default for SourceUseKeyOrder<'_> {
    #[implements("FR-531-AC-68")]
    fn default() -> Self {
        Self::new()
    }
}

impl<'k> SourceUseKeyOrder<'k> {
    /// Start an empty ranking without allocating storage.
    #[implements("FR-531-AC-68")]
    pub fn new() -> Self {
        Self {
            ranking: Ranking::new(),
            failed: None,
        }
    }

    /// Rank this key's direct shape and each previously unseen shared child.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    pub fn class<B: SourceUseBudget>(
        &mut self,
        key: &'k NodeKey,
        budget: &mut B,
        locus: SourceUseLocus,
    ) -> Result<usize, SourceUseRefusal<B::Error>> {
        if let Some(first) = self.failed {
            return Err(SourceUseRefusal::Inconsistent(first));
        }
        self.failed = Some(locus);
        let result = self
            .ranking
            .class_using(key.view(), &mut Payment { budget, locus });
        if result.is_ok() {
            self.failed = None;
        }
        result
    }

    /// The current structural-order rank of a class returned by `class`.
    /// Adding a new class can change ranks, so obtain final ranks after setup.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    pub fn rank<B: SourceUseBudget>(
        &mut self,
        class: usize,
        budget: &mut B,
        locus: SourceUseLocus,
    ) -> Result<usize, SourceUseRefusal<B::Error>> {
        if let Some(first) = self.failed {
            return Err(SourceUseRefusal::Inconsistent(first));
        }
        if class >= self.ranking.representative.len() {
            self.failed = Some(locus);
            return Err(SourceUseRefusal::Inconsistent(locus));
        }
        self.failed = Some(locus);
        let result = self
            .ranking
            .rank_using(class, &mut Payment { budget, locus });
        if result.is_ok() {
            self.failed = None;
        }
        result
    }
}

/// Compare UTF-8 source text under the same byte-prefix work schedule used
/// by structural-key ranking, paying before each inspected byte pair.
#[implements("FR-531-AC-68")]
pub fn source_use_text_order<B: SourceUseBudget>(
    left: &str,
    right: &str,
    budget: &mut B,
    locus: SourceUseLocus,
) -> Result<Ordering, SourceUseRefusal<B::Error>> {
    Payment { budget, locus }.compare_text(left, right)
}

struct Payment<'a, B: SourceUseBudget> {
    budget: &'a mut B,
    locus: SourceUseLocus,
}

impl<B: SourceUseBudget> Payment<'_, B> {
    #[implements("FR-531-AC-68")]
    fn charge(
        &mut self,
        kind: NativeJoinChargeKind,
        amount: u128,
    ) -> Result<(), SourceUseRefusal<B::Error>> {
        self.budget
            .charge(kind, amount, self.locus)
            .map_err(SourceUseRefusal::Budget)
    }

    #[implements("FR-531-AC-68")]
    fn work(&mut self, amount: u128) -> Result<(), SourceUseRefusal<B::Error>> {
        self.charge(NativeJoinChargeKind::Work, amount)
    }

    #[implements("FR-531-AC-68")]
    fn reserve<T>(&mut self, values: &mut Vec<T>) -> Result<(), SourceUseRefusal<B::Error>> {
        if values.capacity() == 0 {
            self.charge(NativeJoinChargeKind::Storage, 1)?;
        }
        self.charge(NativeJoinChargeKind::Storage, 1)?;
        if values.len() == values.capacity() {
            let required = values
                .len()
                .checked_add(1)
                .ok_or(SourceUseRefusal::SizeOverflow(self.locus))?;
            let capacity = values
                .capacity()
                .checked_mul(2)
                .unwrap_or(required)
                .max(required)
                .max(4);
            let requested = capacity
                .checked_mul(std::mem::size_of::<T>())
                .ok_or(SourceUseRefusal::SizeOverflow(self.locus))?;
            if !values.is_empty() {
                self.work(values.len() as u128)?;
            }
            values
                .try_reserve_exact(capacity - values.len())
                .map_err(|_| SourceUseRefusal::Allocation {
                    requested: requested as u128,
                    locus: self.locus,
                })?;
        }
        Ok(())
    }

    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn reserve_entry<K: Eq + Hash, V, S: BuildHasher>(
        &mut self,
        entries: &mut HashMap<K, V, S>,
    ) -> Result<(), SourceUseRefusal<B::Error>> {
        if entries.capacity() == 0 {
            self.charge(NativeJoinChargeKind::Storage, 1)?;
        }
        self.charge(NativeJoinChargeKind::Storage, 1)?;
        entries
            .len()
            .checked_add(1)
            .and_then(|len| len.checked_mul(std::mem::size_of::<(K, V)>()))
            .ok_or(SourceUseRefusal::SizeOverflow(self.locus))?;
        if entries.len() == entries.capacity() && !entries.is_empty() {
            self.work(entries.len() as u128)?;
        }
        entries
            .try_reserve(1)
            .map_err(|source| SourceUseRefusal::EntryAllocation {
                additional: 1,
                source,
                locus: self.locus,
            })
    }

    #[implements("FR-531-AC-68")]
    fn compare_text(
        &mut self,
        left: &str,
        right: &str,
    ) -> Result<Ordering, SourceUseRefusal<B::Error>> {
        // Pay the actual compared byte prefix, including the first differing
        // byte; equal prefixes do not cause another scan of the full strings.
        for index in 0..left.len().min(right.len()) {
            self.work(1)?;
            let order = left.as_bytes()[index].cmp(&right.as_bytes()[index]);
            if !order.is_eq() {
                return Ok(order);
            }
        }
        self.work(1)?;
        Ok(left.len().cmp(&right.len()))
    }
}

/// `items` ascending by `key` in `NodeKey` order; items with equal keys keep
/// their relative order.
#[implements("FR-356-AC-5")]
pub(crate) fn sorted_by_key<T>(items: Vec<T>, key: impl Fn(&T) -> &NodeKey) -> Vec<T> {
    if items.len() < 2 {
        return items;
    }
    let (ranks, _) = batch_ranks(items.iter().map(&key));
    let mut keyed: Vec<(usize, T)> = ranks.into_iter().zip(items).collect();
    keyed.sort_by_key(|(rank, _)| *rank);
    keyed.into_iter().map(|(_, item)| item).collect()
}

/// Whether every key of `subset` equals some key of `superset`, in time
/// independent of how deep the keys nest: both are ranked in one batch table,
/// equal keys sharing a rank, so no comparison of two keys walks a shared
/// chain (FR-356-AC-5).
#[implements("FR-356-AC-5")]
pub fn node_keys_within<'a>(
    subset: impl IntoIterator<Item = &'a NodeKey>,
    superset: impl IntoIterator<Item = &'a NodeKey>,
) -> bool {
    let subset: Vec<&NodeKey> = subset.into_iter().collect();
    let superset: Vec<&NodeKey> = superset.into_iter().collect();
    let (ranks, distinct) = batch_ranks(subset.iter().chain(&superset).copied());
    let (wanted, held) = ranks.split_at(subset.len());
    let mut present = vec![false; distinct];
    for &rank in held {
        present[rank] = true;
    }
    wanted.iter().all(|&rank| present[rank])
}

/// The dense rank of each of `keys` in `NodeKey` order, in input order; equal
/// keys, built apart or shared, have one rank. Also the number of distinct
/// ranks, which bounds every rank. If Exact's u32 node-index capacity is
/// exceeded, the original usize-based `Ranking` handles the batch instead.
///
/// Both paths admit every logical reservation. A physical allocation failure
/// remains the same abort as the infallible vectors and maps these helpers
/// replace, so callers such as `FromIterator` and iterator getters stay
/// infallible.
#[implements("FR-356-AC-5")]
fn batch_ranks<'k>(keys: impl Iterator<Item = &'k NodeKey> + Clone) -> (Vec<usize>, usize) {
    let mut admit = |_: RankRequest| Ok::<(), Infallible>(());
    let built = NodeRankTable::build(keys.clone(), keys.size_hint().0, &mut admit);
    batch_ranks_from_build(keys, built)
}

/// Use Exact's dense ranks when representable; keep the original usize-based
/// ranking for inputs beyond Exact's u32 node-index limit.
#[implements("FR-356-AC-5")]
fn batch_ranks_from_build<'k>(
    keys: impl Iterator<Item = &'k NodeKey> + Clone,
    built: Result<NodeRankTable<'k, NodeKey>, RankError<Infallible>>,
) -> (Vec<usize>, usize) {
    match built {
        Ok(table) => {
            let ranks = keys
                .map(|key| {
                    // Every input of `build` is recorded under its sharing address,
                    // even when an equal key already held the entry, so the lookup
                    // finds it.
                    table
                        .rank_index(key)
                        .expect("every key the table was built from has a rank")
                })
                .collect();
            (ranks, table.len())
        }
        Err(RankError::Capacity { .. }) => fallback_ranks(keys),
        Err(RankError::Allocation { requested }) => storage_allocation_failed(requested as u128),
        Err(RankError::Policy(never)) => match never {},
    }
}

#[implements("FR-356-AC-5")]
fn fallback_ranks<'k>(keys: impl Iterator<Item = &'k NodeKey> + Clone) -> (Vec<usize>, usize) {
    let mut ranking = SourceUseKeyOrder::new();
    let mut budget = UnmeteredBudget;
    let locus = SourceUseLocus::Root(0);
    let classes: Vec<usize> = keys
        .clone()
        .map(|key| {
            ranking
                .class(key, &mut budget, locus)
                .unwrap_or_else(|error| unmetered_ranking_failed(error))
        })
        .collect();
    let ranks = classes
        .into_iter()
        .map(|class| {
            ranking
                .rank(class, &mut budget, locus)
                .unwrap_or_else(|error| unmetered_ranking_failed(error))
        })
        .collect();
    (ranks, ranking.ranking.representative.len())
}

struct UnmeteredBudget;

impl SourceUseBudget for UnmeteredBudget {
    type Error = Infallible;

    fn charge(
        &mut self,
        _: NativeJoinChargeKind,
        _: u128,
        _: SourceUseLocus,
    ) -> Result<(), Self::Error> {
        Ok(())
    }
}

fn unmetered_ranking_failed(error: SourceUseRefusal<Infallible>) -> ! {
    match error {
        SourceUseRefusal::Budget(never) => match never {},
        SourceUseRefusal::Allocation { requested, .. } => storage_allocation_failed(requested),
        SourceUseRefusal::EntryAllocation { .. } => {
            std::alloc::handle_alloc_error(Layout::new::<u8>())
        }
        SourceUseRefusal::MissingRoot
        | SourceUseRefusal::Inconsistent(_)
        | SourceUseRefusal::SizeOverflow(_) => {
            panic!("the usize key-order fallback could not rank a valid key")
        }
    }
}

fn storage_allocation_failed(requested: u128) -> ! {
    let requested = usize::try_from(requested).unwrap_or(usize::MAX);
    let size = requested.min(isize::MAX as usize);
    std::alloc::handle_alloc_error(
        Layout::from_size_align(size, 1).unwrap_or_else(|_| Layout::new::<u8>()),
    )
}

/// No tree link.
const NIL: usize = usize::MAX;

/// One distinct key reached: the key, and the shape id of each nested key in
/// path order.
struct Shape<'k> {
    key: NodeKeyView<'k>,
    children: Vec<usize>,
    package: usize,
    texts: Vec<usize>,
}

/// Native equality facts for borrowed direct text, retained by this ranking only.
#[derive(Clone, Copy)]
struct TextFact<'k> {
    value: &'k str,
    parent: usize,
    size: usize,
}

/// The distinct keys reached so far, each in an equality class, and the
/// classes in a treap ordered by `NodeKey` order. A class's in-order
/// position is its rank; two classes are ordered by walking each to the root.
struct Ranking<'k> {
    /// Each key allocation reached, by [`identity`], and its shape.
    ids: HashMap<usize, usize, BuildHasherDefault<IdentityHasher>>,
    shapes: Vec<Shape<'k>>,
    texts: Vec<TextFact<'k>>,
    /// Established relative native order, which survives insertion and rotation.
    relative_order: HashMap<(usize, usize), Ordering>,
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
struct Frame<'k> {
    key: NodeKeyView<'k>,
    children: Vec<NodeKeyView<'k>>,
    next: usize,
    /// The shape of each nested key already done, in path order.
    built: Vec<usize>,
}

/// What tells one key allocation from another: the address of its package
/// name, which clones of a key share and distinct allocations do not. A key
/// never has an empty package name (`NodeKey` refuses one), so the name is
/// always a heap allocation of its own.
fn identity(key: NodeKeyView<'_>) -> usize {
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

impl<'k> Ranking<'k> {
    #[implements("FR-531-AC-68")]
    fn new() -> Self {
        Self {
            ids: HashMap::with_hasher(BuildHasherDefault::default()),
            shapes: Vec::new(),
            texts: Vec::new(),
            relative_order: HashMap::new(),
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
    /// keys built apart get two shapes that [`Self::insert_using`] then puts in
    /// one class by their children's classes, so no step walks a chain.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn built_using<B: SourceUseBudget>(
        &self,
        key: NodeKeyView<'k>,
        payment: &mut Payment<'_, B>,
    ) -> Result<Option<usize>, SourceUseRefusal<B::Error>> {
        // A fixed-width bookkeeping lookup, as in the source path interner.
        // Semantic identity is decided separately by the paid shape comparison.
        payment.work(1)?;
        Ok(self.ids.get(&identity(key)).copied())
    }

    /// Retain a new allocation memo entry. Growth moves the existing entries;
    /// pointer bucket layout is not part of the logical source-work schedule.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn remember_using<B: SourceUseBudget>(
        &mut self,
        key: NodeKeyView<'k>,
        shape: usize,
        payment: &mut Payment<'_, B>,
    ) -> Result<(), SourceUseRefusal<B::Error>> {
        payment.work(1)?;
        payment.reserve_entry(&mut self.ids)?;
        self.ids.insert(identity(key), shape);
        Ok(())
    }

    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn class_using<B: SourceUseBudget>(
        &mut self,
        key: NodeKeyView<'k>,
        payment: &mut Payment<'_, B>,
    ) -> Result<usize, SourceUseRefusal<B::Error>> {
        payment.work(1)?;
        if let Some(id) = self.built_using(key, payment)? {
            return Ok(self.class_of[id]);
        }
        let mut stack = Vec::new();
        let first = Frame::new_using(key, payment)?;
        payment.reserve(&mut stack)?;
        stack.push(first);
        loop {
            payment.work(1)?;
            let Some(frame) = stack.last_mut() else {
                return Err(SourceUseRefusal::Inconsistent(payment.locus));
            };
            if let Some(child) = frame.children.get(frame.next) {
                frame.next += 1;
                payment.work(1)?;
                match self.built_using(*child, payment)? {
                    Some(id) => {
                        payment.reserve(&mut frame.built)?;
                        frame.built.push(id);
                    }
                    None => {
                        let child = Frame::new_using(*child, payment)?;
                        payment.reserve(&mut stack)?;
                        stack.push(child);
                    }
                }
                continue;
            }
            let Some(frame) = stack.pop() else {
                return Err(SourceUseRefusal::Inconsistent(payment.locus));
            };
            let id = self.shapes.len();
            let package = self.text_using(frame.key.package(), payment)?;
            let mut texts = Vec::new();
            for part in frame.key.path() {
                payment.work(1)?;
                if let PathSegmentView::Text(value) = part {
                    let text = self.text_using(value, payment)?;
                    payment.reserve(&mut texts)?;
                    texts.push(text);
                }
            }
            payment.reserve(&mut self.shapes)?;
            self.shapes.push(Shape {
                key: frame.key,
                children: frame.built,
                package,
                texts,
            });
            self.remember_using(frame.key, id, payment)?;
            let class = self.insert_using(id, payment)?;
            payment.reserve(&mut self.class_of)?;
            self.class_of.push(class);
            match stack.last_mut() {
                Some(parent) => {
                    payment.reserve(&mut parent.built)?;
                    parent.built.push(id);
                }
                None => return Ok(class),
            }
        }
    }

    /// Place shape `id`, whose children are all placed, in the treap: the
    /// class of an equal key already there, or a new class.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn insert_using<B: SourceUseBudget>(
        &mut self,
        id: usize,
        payment: &mut Payment<'_, B>,
    ) -> Result<usize, SourceUseRefusal<B::Error>> {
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
        loop {
            payment.work(1)?;
            let parent = self.parent[class];
            if parent == NIL || self.priority[class] <= self.priority[parent] {
                break;
            }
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
    fn rank_using<B: SourceUseBudget>(
        &self,
        mut node: usize,
        payment: &mut Payment<'_, B>,
    ) -> Result<usize, SourceUseRefusal<B::Error>> {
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
    fn compare_using<B: SourceUseBudget>(
        &mut self,
        id: usize,
        other: usize,
        payment: &mut Payment<'_, B>,
    ) -> Result<Ordering, SourceUseRefusal<B::Error>> {
        let (left_view, right_view) = (self.shapes[id].key, self.shapes[other].key);
        let order =
            self.compare_text_using(self.shapes[id].package, self.shapes[other].package, payment)?;
        if !order.is_eq() {
            return Ok(order);
        }
        let mut child = 0;
        let mut text = 0;
        let mut left_path = left_view.path();
        let mut right_path = right_view.path();
        loop {
            payment.work(1)?;
            let order = match (left_path.next(), right_path.next()) {
                (None, None) => break,
                (None, Some(_)) => Ordering::Less,
                (Some(_), None) => Ordering::Greater,
                (Some(PathSegmentView::Text(_)), Some(PathSegmentView::Text(_))) => {
                    let order = self.compare_text_using(
                        self.shapes[id].texts[text],
                        self.shapes[other].texts[text],
                        payment,
                    )?;
                    text += 1;
                    order
                }
                (Some(PathSegmentView::Text(_)), Some(PathSegmentView::Node(_))) => Ordering::Less,
                (Some(PathSegmentView::Node(_)), Some(PathSegmentView::Text(_))) => {
                    Ordering::Greater
                }
                (Some(PathSegmentView::Node(_)), Some(PathSegmentView::Node(_))) => {
                    let order = match (
                        self.shapes[id].children.get(child),
                        self.shapes[other].children.get(child),
                    ) {
                        (Some(&a), Some(&b)) => self.compare_classes_using(a, b, payment)?,
                        _ => return Err(SourceUseRefusal::Inconsistent(payment.locus)),
                    };
                    child += 1;
                    order
                }
            };
            if !order.is_eq() {
                return Ok(order);
            }
        }
        payment.work(1)?;
        Ok(left_view.ordinal().cmp(&right_view.ordinal()))
    }

    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn text_using<B: SourceUseBudget>(
        &mut self,
        value: &'k str,
        payment: &mut Payment<'_, B>,
    ) -> Result<usize, SourceUseRefusal<B::Error>> {
        payment.work(1)?;
        let parent = self.texts.len();
        payment.reserve(&mut self.texts)?;
        self.texts.push(TextFact {
            value,
            parent,
            size: 1,
        });
        Ok(parent)
    }

    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn text_representative_using<B: SourceUseBudget>(
        &self,
        mut text: usize,
        payment: &mut Payment<'_, B>,
    ) -> Result<(usize, TextFact<'k>), SourceUseRefusal<B::Error>> {
        loop {
            // This paid fixed-size descriptor copy includes its value, parent
            // and size; the returned snapshot needs no further field reads.
            payment.work(1)?;
            let fact = self.texts[text];
            if fact.parent == text {
                return Ok((text, fact));
            }
            text = fact.parent;
        }
    }

    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn compare_text_using<B: SourceUseBudget>(
        &mut self,
        left: usize,
        right: usize,
        payment: &mut Payment<'_, B>,
    ) -> Result<Ordering, SourceUseRefusal<B::Error>> {
        let (left, a) = self.text_representative_using(left, payment)?;
        let (right, b) = self.text_representative_using(right, payment)?;
        if left == right {
            return Ok(Ordering::Equal);
        }
        let order = payment.compare_text(a.value, b.value)?;
        if order.is_eq() {
            let size = a
                .size
                .checked_add(b.size)
                .ok_or(SourceUseRefusal::SizeOverflow(payment.locus))?;
            let (parent, child) = if a.size >= b.size {
                (left, right)
            } else {
                (right, left)
            };
            // Only an admitted native Equal permits these two retained writes.
            // Union by size bounds future paid parent walks without compression.
            payment.work(2)?;
            self.texts[child].parent = parent;
            self.texts[parent].size = size;
        }
        Ok(order)
    }

    /// Placed shapes `a` and `b` by their classes' ranks.
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn compare_classes_using<B: SourceUseBudget>(
        &mut self,
        a: usize,
        b: usize,
        payment: &mut Payment<'_, B>,
    ) -> Result<Ordering, SourceUseRefusal<B::Error>> {
        let (a, b) = (self.class_of[a], self.class_of[b]);
        if a == b {
            return Ok(Ordering::Equal);
        }
        // Class-index order only addresses a symmetric fact. It never decides
        // semantic order; a miss keeps both original native rank walks.
        payment.work(1)?;
        let (pair, reverse) = if a < b {
            ((a, b), false)
        } else {
            ((b, a), true)
        };
        if let Some(order) = self.relative_order.get(&pair).copied() {
            return Ok(if reverse { order.reverse() } else { order });
        }
        let order = self
            .rank_using(a, payment)?
            .cmp(&self.rank_using(b, payment)?);
        payment.work(1)?;
        payment.reserve_entry(&mut self.relative_order)?;
        self.relative_order
            .insert(pair, if reverse { order.reverse() } else { order });
        Ok(order)
    }
}

impl<'k> Frame<'k> {
    #[implements("FR-531-AC-67", "FR-531-AC-68")]
    fn new_using<B: SourceUseBudget>(
        key: NodeKeyView<'k>,
        payment: &mut Payment<'_, B>,
    ) -> Result<Self, SourceUseRefusal<B::Error>> {
        let mut children = Vec::new();
        for segment in key.path() {
            payment.work(1)?;
            match segment {
                PathSegmentView::Node(child) => {
                    payment.reserve(&mut children)?;
                    children.push(child);
                }
                PathSegmentView::Text(_) => {}
            }
        }
        Ok(Self {
            key,
            children,
            next: 0,
            built: Vec::new(),
        })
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

    #[derive(Clone)]
    struct Allowance {
        limits: [u128; 2],
        spent: [u128; 2],
    }
    impl SourceUseBudget for Allowance {
        type Error = (NativeJoinChargeKind, u128, u128, SourceUseLocus);
        fn charge(
            &mut self,
            kind: NativeJoinChargeKind,
            amount: u128,
            locus: SourceUseLocus,
        ) -> Result<(), Self::Error> {
            let at = match kind {
                NativeJoinChargeKind::Work => 0,
                NativeJoinChargeKind::Storage => 1,
            };
            let attempted = self.spent[at] + amount;
            if attempted > self.limits[at] {
                return Err((kind, self.limits[at], attempted, locus));
            }
            self.spent[at] = attempted;
            Ok(())
        }
    }

    #[trace("FR-531-AC-67", "FR-531-AC-68")]
    #[test]
    fn paid_key_ranking_preserves_native_order_and_exact_work_and_storage() {
        let shared = chain(200, "shared");
        let apart = chain(200, "shared");
        let keys = [
            NodeKey::new(
                "p",
                vec![text("first"), PathSegment::Node(shared.clone())],
                0,
            )
            .unwrap(),
            NodeKey::new("p", vec![text("first"), PathSegment::Node(apart)], 0).unwrap(),
            NodeKey::new("p", vec![text("first"), PathSegment::Node(shared)], 1).unwrap(),
            NodeKey::new("p", vec![text("last")], 0).unwrap(),
        ];
        let run = |budget: &mut Allowance| {
            let mut ranking = SourceUseKeyOrder::new();
            let classes = keys
                .iter()
                .map(|key| ranking.class(key, budget, SourceUseLocus::Root(3)))
                .collect::<Result<Vec<_>, _>>()?;
            classes
                .into_iter()
                .map(|class| ranking.rank(class, budget, SourceUseLocus::Root(3)))
                .collect::<Result<Vec<_>, _>>()
        };
        let mut measured = Allowance {
            limits: [u128::MAX; 2],
            spent: [0; 2],
        };
        let ranks = run(&mut measured).expect("paid native ranking");
        for (left, a) in keys.iter().enumerate() {
            for (right, b) in keys.iter().enumerate() {
                assert_eq!(ranks[left].cmp(&ranks[right]), a.cmp(b));
            }
        }
        assert_eq!(
            ranks[0], ranks[1],
            "independent equal shared chains coalesce"
        );
        assert!(measured.spent.iter().all(|spent| *spent > 1));
        let exact = Allowance {
            limits: measured.spent,
            spent: [0; 2],
        };
        assert_eq!(run(&mut exact.clone()).expect("exact allowances"), ranks);
        for at in 0..2 {
            let mut short = exact.clone();
            short.limits[at] -= 1;
            let error = run(&mut short).expect_err("first unpaid rank charge");
            let SourceUseRefusal::Budget((kind, bound, attempted, locus)) = error else {
                panic!("native allowance denial: {error:?}")
            };
            assert_eq!(
                kind,
                if at == 0 {
                    NativeJoinChargeKind::Work
                } else {
                    NativeJoinChargeKind::Storage
                }
            );
            assert_eq!(bound, exact.limits[at] - 1);
            assert!(attempted > bound);
            assert_eq!(locus, SourceUseLocus::Root(3));
        }
    }

    #[trace("FR-531-AC-67", "FR-531-AC-68")]
    #[test]
    fn paid_relative_order_survives_rank_changes_and_denies_unpaid_retention() {
        fn prepared<'a>(
            left: &'a NodeKey,
            right: &'a NodeKey,
            budget: &mut Allowance,
            locus: SourceUseLocus,
        ) -> (Ranking<'a>, usize, usize) {
            let mut ranking = Ranking::new();
            let mut payment = Payment { budget, locus };
            // Reverse native order so class-index order cannot satisfy the oracle.
            for key in [right, left] {
                ranking
                    .class_using(key.view(), &mut payment)
                    .expect("paid key class");
            }
            let a = ranking
                .built_using(left.view(), &mut payment)
                .expect("paid shape lookup")
                .expect("retained left shape");
            let b = ranking
                .built_using(right.view(), &mut payment)
                .expect("paid shape lookup")
                .expect("retained right shape");
            (ranking, a, b)
        }
        let left = chain(64, "m");
        let right = chain(64, "z");
        let before_both = NodeKey::new("a", vec![text("first")], 0).unwrap();
        let locus = SourceUseLocus::CanonicalNode(9);
        let unlimited = || Allowance {
            limits: [u128::MAX; 2],
            spent: [0; 2],
        };
        let mut budget = unlimited();
        let (mut ranking, a, b) = prepared(&left, &right, &mut budget, locus);
        let pair = (ranking.class_of[b], ranking.class_of[a]);
        assert!(pair.0 < pair.1);
        assert!(!ranking.relative_order.contains_key(&pair));
        let start = budget.spent;
        let order = ranking
            .compare_classes_using(
                a,
                b,
                &mut Payment {
                    budget: &mut budget,
                    locus,
                },
            )
            .expect("original native rank comparison");
        assert_eq!(order, left.cmp(&right));
        let cold = [budget.spent[0] - start[0], budget.spent[1] - start[1]];
        assert!(cold.iter().all(|cost| *cost > 0));
        let old_rank = ranking
            .rank_using(
                ranking.class_of[a],
                &mut Payment {
                    budget: &mut budget,
                    locus,
                },
            )
            .expect("old native rank");
        ranking
            .class_using(
                before_both.view(),
                &mut Payment {
                    budget: &mut budget,
                    locus,
                },
            )
            .expect("insert before both existing classes");
        let new_rank = ranking
            .rank_using(
                ranking.class_of[a],
                &mut Payment {
                    budget: &mut budget,
                    locus,
                },
            )
            .expect("new native rank");
        assert!(new_rank > old_rank, "actual numeric ranks changed");
        for (a, b, expected) in [(a, b, order), (b, a, order.reverse())] {
            let before = budget.spent;
            let actual = ranking
                .compare_classes_using(
                    a,
                    b,
                    &mut Payment {
                        budget: &mut budget,
                        locus,
                    },
                )
                .expect("warm relative native order");
            assert_eq!(actual, expected);
            assert!(budget.spent[0] - before[0] < cold[0]);
            assert_eq!(budget.spent[1], before[1], "no new fact on a hit");
        }
        for at in 0..2 {
            let mut short = unlimited();
            let (mut ranking, a, b) = prepared(&left, &right, &mut short, locus);
            short.limits[at] = short.spent[at] + cold[at] - 1;
            let error = ranking
                .compare_classes_using(
                    a,
                    b,
                    &mut Payment {
                        budget: &mut short,
                        locus,
                    },
                )
                .expect_err("first unpaid comparison fact retention");
            let SourceUseRefusal::Budget((kind, bound, attempted, denied_locus)) = error else {
                panic!("native allowance denial: {error:?}")
            };
            assert_eq!(
                kind,
                if at == 0 {
                    NativeJoinChargeKind::Work
                } else {
                    NativeJoinChargeKind::Storage
                }
            );
            assert_eq!(bound, short.limits[at]);
            assert!(attempted > bound);
            assert_eq!(denied_locus, locus);
            assert!(
                !ranking.relative_order.contains_key(&pair),
                "no unpaid fact retained"
            );
        }
    }

    #[trace("FR-531-AC-67", "FR-531-AC-68")]
    #[test]
    fn paid_text_equality_reuses_distinct_descriptors_and_keeps_unequal_prefix_work() {
        let left = "shared-direct-text-".repeat(256);
        let right = left.clone();
        let unequal = format!("{left}z");
        let locus = SourceUseLocus::CanonicalNode(5);
        let mut budget = Allowance {
            limits: [u128::MAX; 2],
            spent: [0; 2],
        };
        let mut ranking = Ranking::new();
        let mut retain = |value| {
            ranking
                .text_using(
                    value,
                    &mut Payment {
                        budget: &mut budget,
                        locus,
                    },
                )
                .expect("paid original text descriptor")
        };
        let a = retain(left.as_str());
        let b = retain(right.as_str());
        let c = retain(unequal.as_str());
        assert_ne!(a, b, "independently retained descriptors, no key-memo hit");
        let mut compare = |a, b| {
            let before = budget.spent[0];
            let order = ranking
                .compare_text_using(
                    a,
                    b,
                    &mut Payment {
                        budget: &mut budget,
                        locus,
                    },
                )
                .expect("original paid comparison");
            (order, budget.spent[0] - before)
        };
        let (first, cold_work) = compare(a, b);
        assert_eq!(first, left.cmp(&right));
        let mut warm_work = 0;
        for (a, b) in [(a, b), (b, a)].into_iter().cycle().take(32) {
            let (order, work) = compare(a, b);
            assert_eq!(order, Ordering::Equal);
            warm_work += work;
        }
        assert!(
            warm_work < cold_work,
            "proved equality avoids repeated long byte scans"
        );
        for _ in 0..2 {
            let (order, work) = compare(b, c);
            assert_eq!(order, right.cmp(&unequal));
            assert!(
                work > left.len() as u128,
                "unequal texts still inspect their native prefix"
            );
        }
    }

    #[trace("FR-531-AC-67", "FR-531-AC-68")]
    #[test]
    fn paid_key_ranking_spend_is_independent_of_fresh_allocation_addresses() {
        let make = || {
            let shared = chain(200, "shared");
            [
                NodeKey::new(
                    "p",
                    vec![text("left"), PathSegment::Node(shared.clone())],
                    0,
                )
                .unwrap(),
                NodeKey::new("p", vec![text("right"), PathSegment::Node(shared)], 0).unwrap(),
            ]
        };
        let measure = |keys: &[NodeKey]| {
            let mut budget = Allowance {
                limits: [u128::MAX; 2],
                spent: [0; 2],
            };
            let mut order = SourceUseKeyOrder::new();
            let classes = keys
                .iter()
                .map(|key| {
                    order
                        .class(key, &mut budget, SourceUseLocus::Root(0))
                        .expect("native key class")
                })
                .collect::<Vec<_>>();
            for class in classes {
                order
                    .rank(class, &mut budget, SourceUseLocus::Root(0))
                    .expect("native structural rank");
            }
            budget.spent
        };
        let original = make();
        let expected = measure(&original);
        for _ in 0..8 {
            let fresh = make();
            assert_eq!(
                measure(&fresh),
                expected,
                "same native values and sharing use the same logical allowance"
            );
        }
    }

    #[trace("FR-531-AC-67", "FR-531-AC-68")]
    #[test]
    fn failed_paid_key_ranking_fuses_before_partial_state_can_be_reused() {
        let key = chain(20, "shared");
        let locus = SourceUseLocus::CanonicalNode(7);
        let mut measured = Allowance {
            limits: [u128::MAX; 2],
            spent: [0; 2],
        };
        SourceUseKeyOrder::new()
            .class(&key, &mut measured, locus)
            .expect("complete ranking");
        for at in 0..2 {
            let mut denied = Allowance {
                limits: [u128::MAX; 2],
                spent: [0; 2],
            };
            denied.limits[at] = measured.spent[at] / 2;
            let mut order = SourceUseKeyOrder::new();
            assert!(matches!(
                order.class(&key, &mut denied, locus),
                Err(SourceUseRefusal::Budget(_))
            ));
            assert!(
                denied.spent[at] > 0,
                "denial follows a real admitted prefix"
            );
            let mut fresh = Allowance {
                limits: [u128::MAX; 2],
                spent: [0; 2],
            };
            let other = SourceUseLocus::Root(0);
            assert!(
                matches!(order.class(&key, &mut fresh, other), Err(SourceUseRefusal::Inconsistent(first)) if first == locus)
            );
            assert!(
                matches!(order.rank(0, &mut fresh, other), Err(SourceUseRefusal::Inconsistent(first)) if first == locus)
            );
            assert_eq!(
                fresh.spent, [0; 2],
                "a fused owner performs no further work"
            );
            let mut restarted = SourceUseKeyOrder::new();
            let class = restarted
                .class(&key, &mut fresh, locus)
                .expect("new owner and allowance");
            restarted
                .rank(class, &mut fresh, locus)
                .expect("complete fresh rank");
        }
    }

    #[trace("FR-531-AC-68")]
    #[test]
    fn paid_source_text_comparison_charges_only_the_inspected_prefix() {
        let locus = SourceUseLocus::SourceMap(4);
        for (left, right, work) in [
            ("zaaaa", "aaaaa", 1_u128),
            ("ab", "ac", 2),
            ("same", "same", 5),
            ("ab", "abc", 3),
        ] {
            let mut exact = Allowance {
                limits: [work, 0],
                spent: [0; 2],
            };
            assert_eq!(
                source_use_text_order(left, right, &mut exact, locus)
                    .expect("exact text allowance"),
                left.cmp(right)
            );
            assert_eq!(exact.spent, [work, 0]);
            let mut short = Allowance {
                limits: [work - 1, 0],
                spent: [0; 2],
            };
            assert!(
                matches!(source_use_text_order(left, right, &mut short, locus), Err(SourceUseRefusal::Budget((NativeJoinChargeKind::Work, bound, actual, first))) if bound == work - 1 && actual == work && first == locus)
            );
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
        let shared_clone = shared.clone();
        let parent_clone = parents[0].clone();
        let (ranks, _) = batch_ranks(
            [
                &shared,
                &shared_clone,
                &parents[0],
                &parents[1],
                &parents[2],
                &parent_clone,
            ]
            .into_iter(),
        );
        assert_eq!(ranks[0], ranks[1], "a clone has its key's rank");
        assert_eq!(ranks[2], ranks[5], "a parent's clone has its rank");
        let mut distinct = ranks.clone();
        distinct.sort_unstable();
        distinct.dedup();
        assert_eq!(distinct.len(), 4, "shared child once, three parents");
        let sorted = sorted_by_key(parents.clone(), |key| key);
        let mut expected = parents;
        expected.sort();
        assert_eq!(sorted, expected);
    }

    /// FR-356-AC-5: an Exact node-index capacity refusal keeps the original
    /// usize-based ordering for a bounded set of keys.
    #[trace("FR-356-AC-5")]
    #[test]
    fn exact_rank_capacity_uses_usize_fallback() {
        let leaf = |package: &str, name: &str, ordinal| {
            NodeKey::new(package, vec![text(name)], ordinal).unwrap()
        };
        let nested = chain(32, "p");
        let keys = [
            leaf("q", "a", 0),
            leaf("p", "a", 1),
            NodeKey::new("p", vec![PathSegment::Node(nested.clone())], 0).unwrap(),
            leaf("p", "a", 0),
            leaf("p", "a", 0),
            nested,
        ];
        let capacity = RankError::Capacity {
            requested: u32::MAX as usize,
        };

        let (ranks, distinct) =
            batch_ranks_from_build(keys.iter(), Err::<NodeRankTable<'_, NodeKey>, _>(capacity));

        for (left, a) in keys.iter().enumerate() {
            for (right, b) in keys.iter().enumerate() {
                assert_eq!(ranks[left].cmp(&ranks[right]), a.cmp(b));
            }
        }
        assert!(ranks.iter().all(|&rank| rank < distinct));
        assert_eq!(
            ranks[3], ranks[4],
            "equal independently built keys share a rank"
        );
    }

    /// Shared-prefix, nested and duplicate-owner shapes sort to the order the
    /// token stream defines: package, then segments (text before a nested
    /// key, a shorter path first), then ordinal; equal keys keep input order.
    #[trace("NFR-141-AC-14")]
    #[test]
    fn shape_table_sorts_in_token_stream_order() {
        let leaf = |package: &str, name: &str, ordinal| {
            NodeKey::new(package, vec![text(name)], ordinal).unwrap()
        };
        let inner = leaf("p", "a", 0);
        let wrap = |name: &str, ordinal| {
            NodeKey::new(
                "p",
                vec![text(name), PathSegment::Node(inner.clone())],
                ordinal,
            )
            .unwrap()
        };
        let nested_only = NodeKey::new("p", vec![PathSegment::Node(inner.clone())], 0).unwrap();
        // (key, owner): owner 1 and 4 hold equal keys built apart.
        let table = [
            (nested_only.clone(), 0),
            (wrap("a", 1), 1),
            (leaf("q", "a", 0), 2),
            (leaf("p", "ab", 0), 3),
            (wrap("a", 1).try_clone().unwrap(), 4),
            (leaf("p", "a", 1), 5),
            (inner.clone(), 6),
            (leaf("p", "", 0), 7),
            (wrap("a", 0), 8),
            (leaf("p", "a", 0), 9),
        ];
        let owners: Vec<i32> = sorted_by_key(table.to_vec(), |(key, _)| key)
            .into_iter()
            .map(|(_, owner)| owner)
            .collect();
        // "" (empty text), "a"#0 (6, 9 equal, input order), "a"#1, "a"+node#0,
        // "a"+node#1 (1, 4 equal), "ab", node-only, package q.
        assert_eq!(owners, vec![7, 6, 9, 5, 8, 1, 4, 3, 0, 2]);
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
