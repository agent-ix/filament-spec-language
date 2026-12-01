// SPDX-License-Identifier: AGPL-3.0-or-later
//! The borrowed read API over an effective view's declarations (FR-081).
//!
//! [`ViewEntry`] is the one owned declaration value, shared by the
//! checked-package writer and the strict reader. A reader of a view reads
//! [`Declarations`], and each item as a [`DeclarationRef`]: the original key,
//! the type flag and the visibility are borrowed or copied, and the identity,
//! the owner and the derivation are built as owned values when asked for.
//!
//! [`Declarations`] reads either a view's compact rows or a list of owned
//! entries, such as the one the strict reader rebuilds from a package.

use std::sync::Arc;

use crate::model::key::{EffectiveDeclarationPreimage, EffectiveId, Fact};
use crate::model::normalize::ViewEntry;
use crate::model::view_rows::RowStore;
use filament_checked::key::DeclarationKey;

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

    /// Every declaration as an owned value, in order.
    pub fn to_vec(&self) -> Vec<ViewEntry> {
        self.iter()
            .map(|declaration| declaration.to_entry())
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

    /// Its effective identity.
    pub fn effective_id(&self) -> EffectiveId {
        match self.0 {
            Item::Row {
                store,
                segment,
                position,
            } => store.effective_id(segment, position),
            Item::Entry(entry) => entry.effective_id.clone(),
        }
    }

    /// The owning effective type's identity; `None` for an effective type.
    pub fn owner_effective_type(&self) -> Option<EffectiveId> {
        match self.0 {
            Item::Row { store, segment, .. } => store.owner(segment),
            Item::Entry(entry) => entry.preimage.owner_effective_type.clone(),
        }
    }

    /// Its ordered derivation facts.
    pub fn derivation(&self) -> Vec<Fact> {
        match self.0 {
            Item::Row {
                store,
                segment,
                position,
            } => store.derivation(segment, position),
            Item::Entry(entry) => entry.preimage.derivation.clone(),
        }
    }

    /// The owned value of this declaration.
    pub fn to_entry(&self) -> ViewEntry {
        match self.0 {
            Item::Row { .. } => ViewEntry {
                effective_id: self.effective_id(),
                preimage: EffectiveDeclarationPreimage {
                    owner_effective_type: self.owner_effective_type(),
                    original: self.original().clone(),
                    derivation: self.derivation(),
                },
                visible: self.visible(),
            },
            Item::Entry(entry) => entry.clone(),
        }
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

impl PartialEq for DeclarationRef<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.to_entry() == other.to_entry()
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
        self.to_entry().fmt(f)
    }
}
