// SPDX-License-Identifier: AGPL-3.0-or-later
//! The dependency evidence owned by the original source acquisition.

use filament_exact::Bounds;
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

use super::EmittedUnit;

impl<C> EmittedUnit<C> {
    /// The original source units read for this selected library.
    #[implements("FR-640-AC-17", "FSpec-FR-840-AC-6")]
    pub fn library_sources(
        &self,
        library: &LibraryName,
    ) -> Option<&[fsl_foundation::source::Source]> {
        let range = self.library_source_ranges.get(library)?.clone();
        self.sources.get(self.library_source_start..)?.get(range)
    }

    /// Share the actual checked package used by this emission for a library in
    /// its admitted import closure.
    #[implements("FR-640-AC-17", "FSpec-FR-840-AC-6")]
    pub fn admitted_dependency(
        &self,
        library: &LibraryName,
    ) -> Option<std::sync::Arc<filament_contract_model::CheckedPackageV2>> {
        self.library_admissions.shared_package(library)
    }

    /// Supply the exact packages selected by this emission's import lock.
    /// Each package is shared from the source acquisition's completed I2 read.
    #[implements("FR-640-AC-17", "FSpec-FR-840-AC-6")]
    pub fn supply_admitted_dependencies(
        &self,
        evidence: &mut filament_contract_model::CheckedPackageEvidence,
        bounds: &Bounds,
    ) -> Result<(), EmittedDependencyRefusal> {
        bounds.poll().map_err(EmittedDependencyRefusal::Stopped)?;
        for selection in &self.package().identity().lock.dependency_selections {
            bounds.poll().map_err(EmittedDependencyRefusal::Stopped)?;
            let missing = || EmittedDependencyRefusal::Missing(selection.identity.clone());
            let identity = LibraryName::new(selection.identity.as_ref()).map_err(|_| missing())?;
            let package = self.admitted_dependency(&identity).ok_or_else(missing)?;
            evidence
                .insert_dependency_package(selection.identity.clone(), package)
                .map_err(|cause| EmittedDependencyRefusal::Evidence {
                    identity: selection.identity.clone(),
                    cause,
                })?;
        }
        Ok(())
    }
}

/// Why the original source acquisition could not supply a selected import.
#[derive(Debug, thiserror::Error)]
pub enum EmittedDependencyRefusal {
    /// The caller's effective limits stopped the supply.
    #[error("admitted dependency supply stopped: {0:?}")]
    Stopped(filament_exact::Stop),
    /// A selection has no authenticated package in the original acquisition.
    #[error("the original compilation retained no admitted package for {0}")]
    Missing(Box<str>),
    /// The reader evidence already holds a different package at this identity.
    #[error("conflicting admitted package for {identity}: {cause}")]
    Evidence {
        /// The dependency's original lock identity.
        identity: Box<str>,
        /// The reader's keyed evidence conflict.
        #[source]
        cause: filament_contract_model::CheckedPackageEvidenceInsertionError,
    },
}
