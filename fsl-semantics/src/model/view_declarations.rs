// SPDX-License-Identifier: AGPL-3.0-or-later
//! The borrowed read API over an effective view's declarations (FR-081).
//!
//! [`ViewEntry`] is the one owned declaration value, shared by the
//! checked-package writer and the strict reader. A reader of a view reads
//! [`Declarations`], and each item as a [`DeclarationRef`]: the original key,
//! the type flag and the visibility are borrowed or copied, and the identity,
//! the owner and the derivation are built as owned values when asked for.

use crate::model::key::{EffectiveId, Fact};
use crate::model::normalize::ViewEntry;
use filament_checked::key::DeclarationKey;

/// A borrowed list of effective declarations, in the order it holds them: an
/// effective view's own are ascending by effective identity.
#[derive(Clone, Copy)]
pub struct Declarations<'v> {
    entries: &'v [ViewEntry],
}

/// One borrowed effective declaration of a [`Declarations`].
#[derive(Clone, Copy)]
pub struct DeclarationRef<'v> {
    entry: &'v ViewEntry,
}

/// The declarations of a [`Declarations`], in its order.
#[derive(Clone)]
pub struct DeclarationIter<'v> {
    declarations: Declarations<'v>,
    at: usize,
}

impl<'v> Declarations<'v> {
    /// How many declarations there are.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether there is no declaration.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The declaration at `position`, if there is one.
    pub fn get(&self, position: usize) -> Option<DeclarationRef<'v>> {
        self.entries
            .get(position)
            .map(|entry| DeclarationRef { entry })
    }

    /// Every declaration, in order.
    pub fn iter(&self) -> DeclarationIter<'v> {
        DeclarationIter {
            declarations: *self,
            at: 0,
        }
    }

    /// Every effective type: the declarations with no owner effective type,
    /// in order.
    pub fn types(&self) -> impl Iterator<Item = DeclarationRef<'v>> {
        self.iter().filter(DeclarationRef::is_type)
    }

    /// Every declaration as an owned value, in order.
    pub fn to_vec(&self) -> Vec<ViewEntry> {
        self.iter().map(|declaration| declaration.to_entry()).collect()
    }
}

impl<'v> DeclarationRef<'v> {
    /// Whether this is an effective type: it has no owner effective type.
    pub fn is_type(&self) -> bool {
        self.entry.preimage.owner_effective_type.is_none()
    }

    /// The original producer declaration it derives from.
    pub fn original(&self) -> &'v DeclarationKey {
        &self.entry.preimage.original
    }

    /// Whether it is the declaration its `(owner, original)` key resolves to.
    pub fn visible(&self) -> bool {
        self.entry.visible
    }

    /// Its effective identity.
    pub fn effective_id(&self) -> EffectiveId {
        self.entry.effective_id.clone()
    }

    /// The owning effective type's identity; `None` for an effective type.
    pub fn owner_effective_type(&self) -> Option<EffectiveId> {
        self.entry.preimage.owner_effective_type.clone()
    }

    /// Its ordered derivation facts.
    pub fn derivation(&self) -> Vec<Fact> {
        self.entry.preimage.derivation.clone()
    }

    /// The owned value of this declaration.
    pub fn to_entry(&self) -> ViewEntry {
        self.entry.clone()
    }
}

impl<'v> From<&'v [ViewEntry]> for Declarations<'v> {
    fn from(entries: &'v [ViewEntry]) -> Self {
        Self { entries }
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
        let declaration = self.declarations.get(self.at)?;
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
        self.entry == other.entry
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
