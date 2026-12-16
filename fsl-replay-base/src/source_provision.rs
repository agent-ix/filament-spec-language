// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source bytes and admitted clock rows shared by native replay adapters.

use std::collections::BTreeMap;

use fsl_foundation::source::provenance::RawSourceRef;

/// Source bytes keyed only by the package's declared source labels.
#[derive(Clone, Default, Eq, PartialEq)]
pub struct SourceProvision {
    entries: BTreeMap<(String, String), Vec<u8>>,
    temporal_selections: Vec<fsl_package_base::TemporalClockSelection>,
}

impl std::fmt::Debug for SourceProvision {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map()
            .entries(
                self.entries
                    .iter()
                    .map(|(source, bytes)| (source, bytes.len())),
            )
            .finish()
    }
}

impl SourceProvision {
    /// Retain the actual clock selections admitted with these source units.
    #[must_use]
    pub fn with_temporal_selections(
        mut self,
        selections: Vec<fsl_package_base::TemporalClockSelection>,
    ) -> Self {
        self.temporal_selections = selections;
        self
    }

    /// The clock selections of the checked acquisition, without inferred defaults.
    pub fn temporal_selections(&self) -> &[fsl_package_base::TemporalClockSelection] {
        &self.temporal_selections
    }

    /// Provide the bytes under their declared source label.
    pub fn insert(&mut self, source: &RawSourceRef, bytes: Vec<u8>) {
        self.entries.insert(
            (source.authority().to_owned(), source.identity().to_owned()),
            bytes,
        );
    }

    /// A provision containing one source unit.
    pub fn single(source: &RawSourceRef, bytes: &[u8]) -> Self {
        let mut provision = Self::default();
        provision.insert(source, bytes.to_vec());
        provision
    }

    /// Read bytes by the package's source label, never by a path.
    pub fn get(&self, source: &RawSourceRef) -> Option<&[u8]> {
        self.entries
            .get(&(source.authority().to_owned(), source.identity().to_owned()))
            .map(Vec::as_slice)
    }

    /// Every entry as `(authority, identity, bytes)`, in label order.
    pub fn entries(&self) -> impl Iterator<Item = (&str, &str, &[u8])> + '_ {
        self.entries.iter().map(|((authority, identity), bytes)| {
            (authority.as_str(), identity.as_str(), bytes.as_slice())
        })
    }

    /// Retain the source entries for the native replay request at its demand point.
    pub fn wire_entries(&self) -> Vec<(String, String, Vec<u8>)> {
        self.entries
            .iter()
            .map(|((authority, identity), bytes)| {
                (authority.clone(), identity.clone(), bytes.clone())
            })
            .collect()
    }
}
