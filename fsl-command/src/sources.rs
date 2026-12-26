// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted source values retained by command outcomes (FR-865).

use fsl_foundation::Source;
use std::sync::Arc;

/// Source text and paths admitted while producing a command outcome.
#[derive(Clone, Default)]
pub struct Sources {
    sources: Vec<Source>,
    source_map: Option<Arc<fsl_foundation::source::provenance::PackageSourceMap>>,
    counterexample_operations: fsl_inspect::CounterexampleOperations,
}

impl std::fmt::Debug for Sources {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Sources")
            .field("source_count", &self.sources.len())
            .field("has_source_map", &self.source_map.is_some())
            .finish()
    }
}

impl Sources {
    /// Retain admitted sources in intake order.
    pub fn from_sources(sources: impl IntoIterator<Item = Source>) -> Self {
        Self {
            sources: sources.into_iter().collect(),
            source_map: None,
            counterexample_operations: fsl_inspect::CounterexampleOperations::default(),
        }
    }

    pub(crate) fn with_counterexample_operations(
        mut self,
        package: &fsl_package::CheckedPackage,
    ) -> Self {
        self.counterexample_operations =
            fsl_inspect::CounterexampleOperations::from_checked_package(package);
        self
    }

    pub(crate) fn counterexample_operations(&self) -> fsl_inspect::CounterexampleOperations {
        self.counterexample_operations.clone()
    }

    pub(crate) fn with_source_map(
        mut self,
        source_map: Option<Arc<fsl_foundation::source::provenance::PackageSourceMap>>,
    ) -> Self {
        self.source_map = source_map;
        self
    }

    /// The retained package source map, when source intake produced one.
    pub(crate) fn source_map_shared(
        &self,
    ) -> Option<Arc<fsl_foundation::source::provenance::PackageSourceMap>> {
        self.source_map.as_ref().map(Arc::clone)
    }

    /// Admitted source values, including their paths and source text.
    pub fn as_slice(&self) -> &[Source] {
        &self.sources
    }

    /// Number of admitted sources.
    pub fn len(&self) -> usize {
        self.sources.len()
    }

    /// Whether the outcome admitted no source values.
    pub fn is_empty(&self) -> bool {
        self.sources.is_empty()
    }
}
