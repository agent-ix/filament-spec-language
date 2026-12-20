// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain dependency-emission data supplied to a package reader.

use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use filament_contract_model::CheckedPackageEvidence;
use fsl_semantics::library::LibraryName;

use crate::Emission;

/// Emissions supplied for dependencies of one package read.
#[derive(Default)]
pub struct ClosureProvision {
    emissions: BTreeMap<LibraryName, Arc<Emission>>,
    root_evidence: CheckedPackageEvidence,
}

impl ClosureProvision {
    /// Supplies dependency emissions keyed by their declared library name.
    pub fn new(
        emissions: BTreeMap<LibraryName, Arc<Emission>>,
        root_evidence: CheckedPackageEvidence,
    ) -> Self {
        Self {
            emissions,
            root_evidence,
        }
    }

    /// The provided dependency emissions.
    pub fn emissions(&self) -> &BTreeMap<LibraryName, Arc<Emission>> {
        &self.emissions
    }

    /// Evidence retained from the checked root emission for admission inputs
    /// not recoverable from package bytes, such as selected extension
    /// definitions. The reader still derives wire rows from bytes and supplies
    /// domain and dependency evidence from its current inputs.
    pub fn root_evidence(&self) -> &CheckedPackageEvidence {
        &self.root_evidence
    }
}
