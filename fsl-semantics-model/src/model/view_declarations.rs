// SPDX-License-Identifier: AGPL-3.0-or-later
//! The borrowed read API over an effective view's declarations (FR-081).
//!
//! [`ViewEntry`] is the one owned declaration value, shared by the
//! checked-package writer and the strict reader. A reader of a view reads
//! [`Declarations`], and each item as a [`DeclarationRef`]: the original key,
//! the type flag, the visibility and the owner are borrowed or shared, and
//! the identity and the derivation are built as owned values, under the
//! caller's bounds and storage, when asked for. Comparing, printing and the
//! link reader read them in place and build nothing.
//!
//! [`Declarations`] reads either a view's compact rows or a list of owned
//! entries, such as the one the strict reader rebuilds from a package.

use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use crate::model::key::{
    effective_id_of, EffectiveDeclarationPreimage, EffectiveId, Fact, RuleRef,
};
use crate::model::normalize::ViewEntry;
use crate::model::view_rows::RowStore;
use filament_checked::key::DeclarationKey;
use filament_exact::{Bounds, Stop, StorageBudget};

/// An effective identity read in place: one a declaration holds, or a
/// view row's `{owner, original}` pair, which is the identity whose owner
/// chain is the owner's followed by the original. Two are equal, hash and
/// order as the [`EffectiveId`]s they stand for.
#[derive(Clone, Copy)]
pub(crate) enum IdRef<'v> {
    Held(&'v EffectiveId),
    Row {
        owner: Option<&'v EffectiveId>,
        original: &'v DeclarationKey,
    },
}

impl<'v> IdRef<'v> {
    /// The owner chain's length.
    fn depth(self) -> usize {
        match self {
            Self::Held(id) => id.owner_chain().len(),
            Self::Row { owner, .. } => owner.map_or(0, |owner| owner.owner_chain().len()) + 1,
        }
    }

    /// The owner chain's `(package, node)` keys, the root type first.
    fn parts(self) -> impl Iterator<Item = (&'v str, &'v str)> + Clone {
        let (chain, last) = match self {
            Self::Held(id) => (id.owner_chain(), None),
            Self::Row { owner, original } => (
                owner.map_or(&[][..], |owner| owner.owner_chain()),
                Some(original),
            ),
        };
        chain
            .iter()
            .map(|key| (key.package(), key.node()))
            .chain(last.map(|key| (key.package.as_str(), key.node.as_str())))
    }

    /// The owned identity.
    ///
    /// # Errors
    ///
    /// As [`effective_id_of`], for a row's pair.
    pub(crate) fn to_owned(
        self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<EffectiveId, Stop> {
        match self {
            Self::Held(id) => Ok(id.clone()),
            Self::Row { owner, original } => effective_id_of(owner, original, bounds, storage),
        }
    }
}

impl PartialEq for IdRef<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.depth() == other.depth() && self.parts().eq(other.parts())
    }
}

impl Eq for IdRef<'_> {}

impl Ord for IdRef<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.depth()
            .cmp(&other.depth())
            .then_with(|| self.parts().cmp(other.parts()))
    }
}

impl PartialOrd for IdRef<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for IdRef<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.depth().hash(state);
        for part in self.parts() {
            part.hash(state);
        }
    }
}

impl std::fmt::Debug for IdRef<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("EffectiveId")?;
        f.debug_list().entries(self.parts()).finish()
    }
}

/// The producer keys a fact consumed, read in place.
#[derive(Clone, Copy)]
pub(crate) enum Inputs<'v> {
    Keys(&'v [DeclarationKey]),
    One(&'v DeclarationKey),
    Two(&'v DeclarationKey, &'v DeclarationKey),
}

impl<'v> Inputs<'v> {
    pub(crate) fn iter(self) -> impl Iterator<Item = &'v DeclarationKey> {
        let (keys, first, second) = match self {
            Self::Keys(keys) => (keys, None, None),
            Self::One(only) => (&[][..], Some(only), None),
            Self::Two(first, second) => (&[][..], Some(first), Some(second)),
        };
        keys.iter().chain(first).chain(second)
    }

    pub(crate) fn first(self) -> Option<&'v DeclarationKey> {
        self.iter().next()
    }

    /// The one input, when there is exactly one.
    pub(crate) fn single(self) -> Option<&'v DeclarationKey> {
        match self {
            Self::One(only) | Self::Keys([only]) => Some(only),
            Self::Keys(_) | Self::Two(..) => None,
        }
    }

    /// The two inputs, when there are exactly two.
    pub(crate) fn pair(self) -> Option<(&'v DeclarationKey, &'v DeclarationKey)> {
        match self {
            Self::Two(first, second) | Self::Keys([first, second]) => Some((first, second)),
            Self::Keys(_) | Self::One(_) => None,
        }
    }

    pub(crate) fn to_vec(self) -> Vec<DeclarationKey> {
        self.iter().cloned().collect()
    }
}

impl PartialEq for Inputs<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}

impl std::fmt::Debug for Inputs<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

/// One derivation fact read in place: the borrowed form of [`Fact`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FactRef<'v> {
    pub(crate) ordinal: usize,
    pub(crate) rule: &'v RuleRef,
    pub(crate) inputs: Inputs<'v>,
    pub(crate) parent: Option<IdRef<'v>>,
}

impl<'v> FactRef<'v> {
    /// Its zero-based position in the declaration's derivation.
    pub fn ordinal(&self) -> usize {
        self.ordinal
    }

    /// The rule that derived it.
    pub fn rule(&self) -> &'v RuleRef {
        self.rule
    }

    /// The producer keys it consumed, in order.
    pub fn inputs(&self) -> impl Iterator<Item = &'v DeclarationKey> {
        self.inputs.iter()
    }

    /// The owner chain of the effective declaration an `inherit` fact links
    /// to, as `(package, node)` keys with the root type first; `None` for
    /// every other rule. Read in place, so it allocates nothing.
    pub fn parent_chain(&self) -> Option<impl Iterator<Item = (&'v str, &'v str)> + Clone> {
        self.parent.map(IdRef::parts)
    }

    fn of(fact: &'v Fact) -> Self {
        Self {
            ordinal: fact.ordinal,
            rule: &fact.rule,
            inputs: Inputs::Keys(&fact.inputs),
            parent: fact.parent.as_ref().map(IdRef::Held),
        }
    }

    fn to_owned(self, bounds: &Bounds, storage: &StorageBudget) -> Result<Fact, Stop> {
        Ok(Fact {
            ordinal: self.ordinal,
            rule: self.rule.clone(),
            inputs: self.inputs.to_vec(),
            parent: self
                .parent
                .map(|parent| parent.to_owned(bounds, storage))
                .transpose()?,
        })
    }
}

/// A borrowed list of effective declarations, in the order it holds them: an
/// effective view's own are ascending by effective identity.
#[derive(Clone, Copy)]
pub struct Declarations<'v>(Backing<'v>);

#[derive(Clone, Copy)]
enum Backing<'v> {
    Rows(&'v RowStore),
    Entries(&'v [ViewEntry]),
}

/// One borrowed effective declaration of a [`Declarations`].
#[derive(Clone, Copy)]
pub struct DeclarationRef<'v>(Item<'v>);

#[derive(Clone, Copy)]
enum Item<'v> {
    Row {
        store: &'v RowStore,
        segment: usize,
        position: usize,
    },
    Entry(&'v ViewEntry),
}

/// The declarations of a [`Declarations`], in its order.
#[derive(Clone)]
pub struct DeclarationIter<'v> {
    declarations: Declarations<'v>,
    at: usize,
    /// The row segment holding `at`, or an earlier one.
    segment: usize,
}

/// The declarations of one owning effective type, in the list's order.
#[derive(Clone)]
pub struct MemberIter<'a, 'v> {
    declarations: Declarations<'v>,
    owner: &'a EffectiveId,
    /// The row segment holding the members; `None` when scanning entries, or
    /// when the view has no such type.
    segment: Option<usize>,
    at: usize,
    end: usize,
}

impl<'v> Iterator for MemberIter<'_, 'v> {
    type Item = DeclarationRef<'v>;

    fn next(&mut self) -> Option<Self::Item> {
        while self.at < self.end {
            let at = self.at;
            self.at += 1;
            match (self.declarations.0, self.segment) {
                (Backing::Rows(store), Some(segment)) => {
                    return Some(DeclarationRef::row(store, segment, at));
                }
                (Backing::Entries(entries), _) => {
                    let declaration = DeclarationRef(Item::Entry(entries.get(at)?));
                    if declaration.has_owner(Some(self.owner)) {
                        return Some(declaration);
                    }
                }
                (Backing::Rows(_), None) => return None,
            }
        }
        None
    }
}

/// What a view keeps its declarations in.
#[derive(Clone)]
pub(crate) enum StoredDeclarations {
    /// The rows normalization wrote, shared by every copy of the view.
    Rows(Arc<RowStore>),
    /// Hand-built entries, for a view no normalization produces.
    #[cfg(all(test, not(feature = "test-heavy")))]
    Entries(Vec<ViewEntry>),
}

impl StoredDeclarations {
    pub(crate) fn view(&self) -> Declarations<'_> {
        match self {
            Self::Rows(store) => Declarations(Backing::Rows(store)),
            #[cfg(all(test, not(feature = "test-heavy")))]
            Self::Entries(entries) => Declarations::from(entries),
        }
    }
}

impl PartialEq for StoredDeclarations {
    fn eq(&self, other: &Self) -> bool {
        self.view() == other.view()
    }
}

impl Eq for StoredDeclarations {}

impl std::fmt::Debug for StoredDeclarations {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.view().fmt(f)
    }
}

impl<'v> Declarations<'v> {
    /// How many declarations there are.
    pub fn len(&self) -> usize {
        match self.0 {
            Backing::Rows(store) => store.len(),
            Backing::Entries(entries) => entries.len(),
        }
    }

    /// Whether there is no declaration.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The declaration at `position`, if there is one.
    pub fn get(&self, position: usize) -> Option<DeclarationRef<'v>> {
        match self.0 {
            Backing::Rows(store) => store
                .locate(position)
                .map(|(segment, position)| DeclarationRef::row(store, segment, position)),
            Backing::Entries(entries) => entries
                .get(position)
                .map(|entry| DeclarationRef(Item::Entry(entry))),
        }
    }

    /// Every declaration, in order.
    pub fn iter(&self) -> DeclarationIter<'v> {
        DeclarationIter {
            declarations: *self,
            at: 0,
            segment: 0,
        }
    }

    /// Every effective type: the declarations with no owner effective type,
    /// in order. A view's rows hold them first, so reading them does not
    /// visit a member.
    pub fn types(&self) -> impl Iterator<Item = DeclarationRef<'v>> {
        let leading = match self.0 {
            Backing::Rows(store) => store.type_count(),
            Backing::Entries(entries) => entries.len(),
        };
        self.iter().take(leading).filter(DeclarationRef::is_type)
    }

    /// The declarations whose owning effective type is `owner`, in this
    /// list's order. A view's rows read only the owner's own segment; a list of
    /// entries reads each entry. Neither builds an identity.
    pub fn members_of<'a>(&self, owner: &'a EffectiveId) -> MemberIter<'a, 'v> {
        let (segment, end) = match self.0 {
            Backing::Rows(store) => match store.member_segment(owner) {
                Some(segment) => (Some(segment), store.segment_len(segment)),
                None => (None, 0),
            },
            Backing::Entries(entries) => (None, entries.len()),
        };
        MemberIter {
            declarations: *self,
            owner,
            segment,
            at: 0,
            end,
        }
    }

    /// Every declaration as an owned value, in order.
    ///
    /// # Errors
    ///
    /// As [`DeclarationRef::to_entry`].
    pub fn to_vec(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Vec<ViewEntry>, Stop> {
        self.iter()
            .map(|declaration| declaration.to_entry(bounds, storage))
            .collect()
    }
}

impl<'v> DeclarationRef<'v> {
    fn row(store: &'v RowStore, segment: usize, position: usize) -> Self {
        Self(Item::Row {
            store,
            segment,
            position,
        })
    }

    /// Whether this is an effective type: it has no owner effective type.
    pub fn is_type(&self) -> bool {
        match self.0 {
            Item::Row { segment, .. } => segment == 0,
            Item::Entry(entry) => entry.preimage.owner_effective_type.is_none(),
        }
    }

    /// The original producer declaration it derives from.
    pub fn original(&self) -> &'v DeclarationKey {
        match self.0 {
            Item::Row {
                store,
                segment,
                position,
            } => store.original(segment, position),
            Item::Entry(entry) => &entry.preimage.original,
        }
    }

    /// Whether it is the declaration its `(owner, original)` key resolves to.
    pub fn visible(&self) -> bool {
        match self.0 {
            Item::Row {
                store,
                segment,
                position,
            } => store.visible(segment, position),
            Item::Entry(entry) => entry.visible,
        }
    }

    /// Whether its owning effective type is `owner`: `None` for an effective
    /// type. Reads the same value as [`Self::owner_effective_type`] without
    /// building it.
    pub fn has_owner(&self, owner: Option<&EffectiveId>) -> bool {
        self.owner() == owner
    }

    /// Its effective identity, built under the caller's `bounds` and
    /// `storage`: a view row holds only its type's, so a member's is built
    /// here.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the identity exceeds a limit, its storage
    /// cannot be reserved or the work is cancelled.
    pub fn effective_id(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<EffectiveId, Stop> {
        self.id_ref().to_owned(bounds, storage)
    }

    /// Its effective identity, read in place.
    pub(crate) fn id_ref(&self) -> IdRef<'v> {
        match self.0 {
            Item::Row {
                store,
                segment,
                position,
            } => store.id_ref(segment, position),
            Item::Entry(entry) => IdRef::Held(&entry.effective_id),
        }
    }

    /// The owning effective type's identity, borrowed; `None` for an
    /// effective type.
    pub(crate) fn owner(&self) -> Option<&'v EffectiveId> {
        match self.0 {
            Item::Row { store, segment, .. } => store.owner(segment),
            Item::Entry(entry) => entry.preimage.owner_effective_type.as_ref(),
        }
    }

    /// The owning effective type's identity; `None` for an effective type.
    pub fn owner_effective_type(&self) -> Option<EffectiveId> {
        self.owner().cloned()
    }

    /// Its ordered derivation facts, read in place: no identity is built, so
    /// nothing can stop.
    pub fn facts(&self) -> impl Iterator<Item = FactRef<'v>> {
        let (rows, entries) = match self.0 {
            Item::Row {
                store,
                segment,
                position,
            } => (Some(store.facts(segment, position)), None),
            Item::Entry(entry) => (
                None,
                Some(entry.preimage.derivation.iter().map(FactRef::of)),
            ),
        };
        rows.into_iter()
            .flatten()
            .chain(entries.into_iter().flatten())
    }

    /// Its ordered derivation facts, each `inherit` fact's parent identity
    /// built under the caller's `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// As [`Self::effective_id`], for a parent identity.
    pub fn derivation(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Vec<Fact>, Stop> {
        self.facts()
            .map(|fact| fact.to_owned(bounds, storage))
            .collect()
    }

    /// The owned value of this declaration.
    ///
    /// # Errors
    ///
    /// As [`Self::effective_id`] and [`Self::derivation`].
    pub fn to_entry(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<ViewEntry, Stop> {
        match self.0 {
            Item::Row { .. } => Ok(ViewEntry {
                effective_id: self.effective_id(bounds, storage)?,
                preimage: EffectiveDeclarationPreimage {
                    owner_effective_type: self.owner_effective_type(),
                    original: self.original().clone(),
                    derivation: self.derivation(bounds, storage)?,
                },
                visible: self.visible(),
            }),
            Item::Entry(entry) => Ok(entry.clone()),
        }
    }
}

/// [`DeclarationRef`]'s facts, printed in place.
struct FactsDebug<'v>(DeclarationRef<'v>);

impl std::fmt::Debug for FactsDebug<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.0.facts()).finish()
    }
}

impl<'v> From<&'v [ViewEntry]> for Declarations<'v> {
    fn from(entries: &'v [ViewEntry]) -> Self {
        Self(Backing::Entries(entries))
    }
}

impl<'v> From<&'v Vec<ViewEntry>> for Declarations<'v> {
    fn from(entries: &'v Vec<ViewEntry>) -> Self {
        Self::from(entries.as_slice())
    }
}

impl<'v> Iterator for DeclarationIter<'v> {
    type Item = DeclarationRef<'v>;

    fn next(&mut self) -> Option<Self::Item> {
        let declaration = match self.declarations.0 {
            Backing::Rows(store) => {
                let (segment, position) = store.locate_from(self.segment, self.at)?;
                self.segment = segment;
                DeclarationRef::row(store, segment, position)
            }
            Backing::Entries(_) => self.declarations.get(self.at)?,
        };
        self.at += 1;
        Some(declaration)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.declarations.len().saturating_sub(self.at);
        (left, Some(left))
    }
}

impl ExactSizeIterator for DeclarationIter<'_> {}

impl<'v> IntoIterator for Declarations<'v> {
    type Item = DeclarationRef<'v>;
    type IntoIter = DeclarationIter<'v>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Two lists are equal when they hold equal declarations in the same order,
/// however each holds them.
impl PartialEq for Declarations<'_> {
    fn eq(&self, other: &Self) -> bool {
        if let (Backing::Rows(left), Backing::Rows(right)) = (self.0, other.0) {
            if std::ptr::eq(left, right) {
                return true;
            }
        }
        self.len() == other.len()
            && self
                .iter()
                .zip(other.iter())
                .all(|(left, right)| left == right)
    }
}

impl Eq for Declarations<'_> {}

/// Equal as their owned values are, read in place.
impl PartialEq for DeclarationRef<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.id_ref() == other.id_ref()
            && self.owner() == other.owner()
            && self.original() == other.original()
            && self.visible() == other.visible()
            && self.facts().eq(other.facts())
    }
}

impl Eq for DeclarationRef<'_> {}

impl std::fmt::Debug for Declarations<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl std::fmt::Debug for DeclarationRef<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DeclarationRef")
            .field("effective_id", &self.id_ref())
            .field("owner_effective_type", &self.owner())
            .field("original", self.original())
            .field("derivation", &FactsDebug(*self))
            .field("visible", &self.visible())
            .finish()
    }
}
