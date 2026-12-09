// SPDX-License-Identifier: AGPL-3.0-or-later
//! Neutral, Value-based package inputs for FSL model admission.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::ModelPackageDocument;

/// A package identity a [`ModelPackageInput`] already holds.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{0}")]
pub struct DuplicatePackageIdentity(pub String);

/// Identity-keyed package documents passed to FSL model admission.
///
/// This container does not claim that an upstream producer validated the
/// documents. FSL performs its own identity, shape, limit and semantic checks.
#[derive(Clone, Debug, Default)]
pub struct ModelPackageInput {
    documents: BTreeMap<String, (Arc<ModelPackageDocument>, u64)>,
    parse_count: usize,
}

impl ModelPackageInput {
    /// Creates an empty neutral package input.
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds a neutral package document under its declared identity.
    ///
    /// Returns the duplicate identity when a document is already present.
    pub fn insert(
        &mut self,
        identity: String,
        document: ModelPackageDocument,
        source_bytes: u64,
    ) -> Result<(), DuplicatePackageIdentity> {
        if self.documents.contains_key(&identity) {
            return Err(DuplicatePackageIdentity(identity));
        }
        self.documents
            .insert(identity, (Arc::new(document), source_bytes));
        self.parse_count += 1;
        Ok(())
    }

    /// Adds an already shared neutral document.
    pub fn insert_shared(
        &mut self,
        identity: String,
        document: Arc<ModelPackageDocument>,
        source_bytes: u64,
    ) -> Result<(), DuplicatePackageIdentity> {
        if self.documents.contains_key(&identity) {
            return Err(DuplicatePackageIdentity(identity));
        }
        self.documents.insert(identity, (document, source_bytes));
        self.parse_count += 1;
        Ok(())
    }

    /// Looks up a package document by the selected identity.
    pub fn get(&self, identity: &str) -> Option<&Arc<ModelPackageDocument>> {
        self.documents.get(identity).map(|(document, _)| document)
    }

    /// Source byte count used for FSL's caller-selected intake limit.
    pub fn source_bytes(&self, identity: &str) -> Option<u64> {
        self.documents
            .get(identity)
            .map(|(_, source_bytes)| *source_bytes)
    }

    /// Number of package documents inserted into this input.
    pub fn parse_count(&self) -> usize {
        self.parse_count
    }

    /// Iterates over documents in identity order.
    pub fn iter(&self) -> impl Iterator<Item = (&String, &Arc<ModelPackageDocument>)> {
        self.documents
            .iter()
            .map(|(identity, (document, _))| (identity, document))
    }

    /// Iterates over package identities in identity order.
    pub fn keys(&self) -> impl Iterator<Item = &String> {
        self.documents.keys()
    }

    /// Iterates over package documents in identity order.
    pub fn values(&self) -> impl Iterator<Item = &Arc<ModelPackageDocument>> {
        self.documents.values().map(|(document, _)| document)
    }

    /// Appends another neutral input, rejecting duplicate package identities.
    pub fn append(&mut self, other: Self) -> Result<(), DuplicatePackageIdentity> {
        if let Some(identity) = other
            .documents
            .keys()
            .find(|identity| self.documents.contains_key(*identity))
        {
            return Err(DuplicatePackageIdentity(identity.clone()));
        }
        self.parse_count += other.parse_count;
        self.documents.extend(other.documents);
        Ok(())
    }
}

impl PartialEq for ModelPackageInput {
    fn eq(&self, other: &Self) -> bool {
        self.documents.len() == other.documents.len()
            && self
                .documents
                .iter()
                .all(|(identity, (document, byte_count))| {
                    other
                        .documents
                        .get(identity)
                        .is_some_and(|(other_document, other_count)| {
                            byte_count == other_count && document.tree() == other_document.tree()
                        })
                })
    }
}

impl Eq for ModelPackageInput {}

impl<'a> IntoIterator for &'a ModelPackageInput {
    type Item = (&'a String, &'a Arc<ModelPackageDocument>);
    type IntoIter = Box<dyn Iterator<Item = Self::Item> + 'a>;

    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter())
    }
}
