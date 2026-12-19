// SPDX-License-Identifier: AGPL-3.0-or-later
//! The compact row store an effective view keeps its declarations in
//! (FR-081; FSpec FR-150).
//!
//! The view holds one row for every effective declaration and one stored fact
//! for every derivation fact, computed by normalization, hidden declarations
//! included. A row holds a handle to its original key, never a copy of it:
//! its identity is the pair `{owner effective type, original}`, the owner
//! being the type its segment belongs to, and its position is that identity's
//! rank. The store builds every row's effective identity once, when it is
//! built; reading one shares it.
//!
//! The order is the view's own: segment 0 holds every type in ascending key
//! order, and segment `1 + t` holds the members of type `t` in ascending key
//! order. `EffectiveId` orders by chain length and then by original keys, and
//! every member's owner is a type, so this is ascending effective identity.

use std::sync::Arc;

use crate::model::index::DeclIdx;
use crate::model::key::{
    effective_id_of, EffectiveId, Fact, RULE_INHERIT, RULE_QUALIFY, RULE_REDEFINE, RULE_SUBSET,
};
use filament_checked::key::DeclarationKey;
use filament_exact::{Bounds, Stop, StorageBudget};

/// One stored derivation fact. Its ordinal is its position among its row's
/// facts, and its inputs are read back from its handles.
#[derive(Clone, Copy, Debug)]
pub(crate) enum StoredFact {
    /// `qualify`: the row's own original.
    Qualify,
    /// `inherit`: the row at `position` of the direct parent type at index
    /// `parent`'s segment -- for a type, the parent type's own row.
    Inherit { parent: usize, position: usize },
    /// `redefine`: its two inputs.
    Redefine {
        redefining: DeclIdx,
        target: DeclIdx,
    },
    /// `subset`: its two inputs.
    Subset {
        subsetting: DeclIdx,
        target: DeclIdx,
    },
}

impl StoredFact {
    /// A phase-4 fact's inputs, then its rule: `redefine` before `subset`,
    /// as their identity bytes order (`model-complete.md` phase 4).
    pub(crate) fn phase4_order(self) -> Option<(DeclIdx, DeclIdx, u8)> {
        match self {
            Self::Redefine { redefining, target } => Some((redefining, target, 0)),
            Self::Subset { subsetting, target } => Some((subsetting, target, 1)),
            Self::Qualify | Self::Inherit { .. } => None,
        }
    }
}

/// One effective declaration: its original, and where its facts end in its
/// segment's facts (they start where the previous row's end).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Row {
    pub(crate) original: DeclIdx,
    pub(crate) facts_end: usize,
}

/// The rows of the types, or of one type's members, ascending by original.
#[derive(Clone, Debug, Default)]
pub(crate) struct Segment {
    rows: Box<[Row]>,
    facts: Box<[StoredFact]>,
    /// One bit per row: set when no name resolves to it.
    hidden: Box<[u64]>,
}

const WORD_BITS: usize = u64::BITS as usize;

impl Segment {
    /// A segment of `rows` over `facts`, every row visible.
    pub(crate) fn new(rows: &[Row], facts: &[StoredFact]) -> Self {
        Self {
            rows: rows.into(),
            facts: facts.into(),
            hidden: vec![0; rows.len().div_ceil(WORD_BITS)].into_boxed_slice(),
        }
    }

    pub(crate) fn rows(&self) -> &[Row] {
        &self.rows
    }

    /// The position of the row whose original is `original`.
    pub(crate) fn position(&self, original: DeclIdx) -> Option<usize> {
        self.rows
            .binary_search_by_key(&original, |row| row.original)
            .ok()
    }

    /// Marks the row of `original`, if there is one, as one no name resolves
    /// to.
    pub(crate) fn hide(&mut self, original: DeclIdx) {
        if let Some(position) = self.position(original) {
            self.hidden[position / WORD_BITS] |= 1 << (position % WORD_BITS);
        }
    }

    fn visible(&self, position: usize) -> bool {
        self.hidden
            .get(position / WORD_BITS)
            .is_some_and(|word| word & (1 << (position % WORD_BITS)) == 0)
    }

    fn facts_of(&self, position: usize) -> &[StoredFact] {
        let start = position
            .checked_sub(1)
            .map_or(0, |previous| self.rows[previous].facts_end);
        &self.facts[start..self.rows[position].facts_end]
    }

    /// Appends each of `added`, ascending by original, after the facts its row
    /// already holds, in their order. A fact whose original has no row is
    /// dropped.
    pub(crate) fn append_facts(&mut self, added: &[(DeclIdx, StoredFact)]) {
        if added.is_empty() {
            return;
        }
        let mut facts = Vec::with_capacity(self.facts.len() + added.len());
        let mut start = 0;
        let mut next = 0;
        for row in &mut self.rows {
            facts.extend_from_slice(&self.facts[start..row.facts_end]);
            start = row.facts_end;
            while added.get(next).is_some_and(|(of, _)| *of < row.original) {
                next += 1;
            }
            while let Some(&(_, fact)) = added.get(next).filter(|(of, _)| *of == row.original) {
                facts.push(fact);
                next += 1;
            }
            row.facts_end = facts.len();
        }
        self.facts = facts.into_boxed_slice();
    }
}

/// Every effective declaration of one view. Its handles stay private: they
/// index the key table of the normalization that wrote them, which a later
/// re-index of the view's package does not share.
pub(crate) struct RowStore {
    /// The key table the rows' handles index.
    keys: Arc<[DeclarationKey]>,
    /// The types, then each type's members.
    segments: Vec<Segment>,
    /// The effective identity of each row, segment by segment, built once
    /// when the store is built; reading one shares its storage.
    identities: Vec<Box<[EffectiveId]>>,
    /// Each segment's first position in the view, then the length.
    starts: Vec<usize>,
}

impl RowStore {
    /// The store of the types segment `types` and `members`, the member
    /// segment of each type in the types segment's order. Every row's
    /// effective identity is built here, retained against `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when an identity exceeds a limit, its storage
    /// cannot be reserved or the work is cancelled.
    pub(crate) fn new(
        keys: Arc<[DeclarationKey]>,
        types: Segment,
        members: Vec<Segment>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let mut segments = Vec::with_capacity(members.len() + 1);
        segments.push(types);
        segments.extend(members);
        let identify = |segment: &Segment, owner: Option<&EffectiveId>| {
            let mut held = Vec::with_capacity(segment.rows.len());
            for row in segment.rows.iter() {
                held.push(effective_id_of(
                    owner,
                    row.original.key_in(&keys),
                    bounds,
                    storage,
                )?);
            }
            Ok::<_, Stop>(held.into_boxed_slice())
        };
        let mut identities = Vec::with_capacity(segments.len());
        identities.push(identify(&segments[0], None)?);
        // Segment `1 + t` holds the members of type `t`.
        for (segment, members) in segments.iter().enumerate().skip(1) {
            let held = identify(members, Some(&identities[0][segment - 1]))?;
            identities.push(held);
        }
        let mut starts = Vec::with_capacity(segments.len() + 1);
        let mut total = 0;
        starts.push(total);
        for segment in &segments {
            total += segment.rows.len();
            starts.push(total);
        }
        Ok(Self {
            keys,
            segments,
            identities,
            starts,
        })
    }

    pub(crate) fn len(&self) -> usize {
        self.starts.last().copied().unwrap_or(0)
    }

    pub(crate) fn type_count(&self) -> usize {
        self.segments.first().map_or(0, |types| types.rows.len())
    }

    /// The segment and the position within it of view position `at`.
    pub(crate) fn locate(&self, at: usize) -> Option<(usize, usize)> {
        if at >= self.len() {
            return None;
        }
        // The last segment starting at or before `at`: any empty one
        // sharing that start sorts before it.
        let segment = self.starts.partition_point(|&start| start <= at) - 1;
        Some((segment, at - self.starts[segment]))
    }

    /// The segment and position of view position `at`, given that the
    /// segment is `from` or a later one.
    pub(crate) fn locate_from(&self, from: usize, at: usize) -> Option<(usize, usize)> {
        let mut segment = from;
        while *self.starts.get(segment + 1)? <= at {
            segment += 1;
        }
        Some((segment, at - self.starts[segment]))
    }

    pub(crate) fn original(&self, segment: usize, position: usize) -> &DeclarationKey {
        self.segments[segment].rows[position]
            .original
            .key_in(&self.keys)
    }

    pub(crate) fn visible(&self, segment: usize, position: usize) -> bool {
        self.segments[segment].visible(position)
    }

    /// Whether the type at `type_index` is the effective type `owner`, read
    /// without building an identity. A view's types are all roots.
    pub(crate) fn type_is(&self, type_index: usize, owner: &EffectiveId) -> bool {
        let [only] = owner.owner_chain() else {
            return false;
        };
        let original = self.original(0, type_index);
        only.package() == original.package && only.node() == original.node
    }

    /// The segment holding the members of the effective type `owner`, if the
    /// view has that type.
    pub(crate) fn member_segment(&self, owner: &EffectiveId) -> Option<usize> {
        (0..self.type_count())
            .find(|&index| self.type_is(index, owner))
            .map(|index| index + 1)
    }

    /// How many rows `segment` holds.
    pub(crate) fn segment_len(&self, segment: usize) -> usize {
        self.segments.get(segment).map_or(0, |held| held.rows.len())
    }

    /// The owning type's identity of a row of `segment`; `None` for a type.
    pub(crate) fn owner(&self, segment: usize) -> Option<EffectiveId> {
        segment
            .checked_sub(1)
            .map(|owner| self.identities[0][owner].clone())
    }

    /// The effective identity of the row at `position` of `segment`.
    pub(crate) fn effective_id(&self, segment: usize, position: usize) -> EffectiveId {
        self.identities[segment][position].clone()
    }

    pub(crate) fn derivation(&self, segment: usize, position: usize) -> Vec<Fact> {
        let original = self.original(segment, position);
        self.segments[segment]
            .facts_of(position)
            .iter()
            .enumerate()
            .map(|(ordinal, fact)| self.fact(segment, original, ordinal, *fact))
            .collect()
    }

    fn fact(
        &self,
        segment: usize,
        original: &DeclarationKey,
        ordinal: usize,
        fact: StoredFact,
    ) -> Fact {
        let (rule, inputs, parent) = match fact {
            StoredFact::Qualify => (RULE_QUALIFY, vec![original.clone()], None),
            StoredFact::Inherit { parent, position } => {
                // A type links the parent type's row; a member links the
                // parent type's member row, and names the parent type first.
                let linked = if segment == 0 { 0 } else { 1 + parent };
                let inputs = if segment == 0 {
                    vec![self.original(linked, position).clone()]
                } else {
                    vec![
                        self.original(0, parent).clone(),
                        self.original(linked, position).clone(),
                    ]
                };
                (
                    RULE_INHERIT,
                    inputs,
                    Some(self.effective_id(linked, position)),
                )
            }
            StoredFact::Redefine { redefining, target } => (
                RULE_REDEFINE,
                vec![
                    redefining.key_in(&self.keys).clone(),
                    target.key_in(&self.keys).clone(),
                ],
                None,
            ),
            StoredFact::Subset { subsetting, target } => (
                RULE_SUBSET,
                vec![
                    subsetting.key_in(&self.keys).clone(),
                    target.key_in(&self.keys).clone(),
                ],
                None,
            ),
        };
        Fact {
            ordinal,
            rule,
            inputs,
            parent,
        }
    }
}
