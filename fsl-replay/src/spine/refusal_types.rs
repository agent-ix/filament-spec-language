// SPDX-License-Identifier: AGPL-3.0-or-later
//! Paired assembly refusal details.

use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::{NonEmptyVec, PairedItem};
use fsl_semantics::check::{AssemblyError, AssemblyRefusal};

/// Assembly errors together with the region for each error.
///
/// Keeping each error and its location in one value prevents those lists
/// from drifting apart.
#[derive(Clone, Eq, PartialEq)]
pub struct LocatedAssemblyRefusal {
    pairs: NonEmptyVec<PairedItem<AssemblyError, Option<SourceRegion>>>,
    // Private compatibility projection for CompileRefusal's established
    // Debug wire; the paired values remain authoritative.
    regions: Vec<Option<SourceRegion>>,
}

impl std::fmt::Debug for LocatedAssemblyRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AssemblyRefusal")
            .field(
                "errors",
                &self.pairs.iter().map(PairedItem::first).collect::<Vec<_>>(),
            )
            .finish()
    }
}

impl LocatedAssemblyRefusal {
    /// Pairs every assembly error with the location selected for it.
    pub fn new(
        refusal: AssemblyRefusal,
        mut locate: impl FnMut(&AssemblyError) -> Option<SourceRegion>,
    ) -> Self {
        let pairs = refusal
            .into_errors()
            .into_iter()
            .map(|error| {
                let region = locate(&error);
                PairedItem::new(error, region)
            })
            .collect::<Vec<_>>();
        let regions = pairs.iter().map(|pair| pair.second().clone()).collect();
        Self {
            pairs: NonEmptyVec::try_from_vec(pairs)
                .expect("assembly refusals contain at least one error"),
            regions,
        }
    }

    /// Returns every error and its associated region.
    pub fn pairs(&self) -> &NonEmptyVec<PairedItem<AssemblyError, Option<SourceRegion>>> {
        &self.pairs
    }

    /// Iterates over assembly errors, in source order.
    pub fn errors(&self) -> impl ExactSizeIterator<Item = &AssemblyError> {
        self.pairs.iter().map(PairedItem::first)
    }

    /// Iterates over the paired error and region values.
    pub fn iter(&self) -> core::slice::Iter<'_, PairedItem<AssemblyError, Option<SourceRegion>>> {
        self.pairs.iter()
    }

    /// Returns the established Debug wire's region projection.
    pub(crate) fn regions(&self) -> &Vec<Option<SourceRegion>> {
        &self.regions
    }
}
