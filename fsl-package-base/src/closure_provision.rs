// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain dependency-emission data supplied to a package reader.

use alloc::collections::BTreeMap;
use fsl_semantics::library::LibraryName;

use crate::Emission;

/// Emissions supplied for dependencies of one package read.
#[derive(Clone, Default)]
pub struct ClosureProvision {
    emissions: BTreeMap<LibraryName, Emission>,
}

impl ClosureProvision {
    /// Supplies dependency emissions keyed by their declared library name.
    pub fn new(emissions: BTreeMap<LibraryName, Emission>) -> Self {
        Self { emissions }
    }

    /// The provided dependency emissions.
    pub fn emissions(&self) -> &BTreeMap<LibraryName, Emission> {
        &self.emissions
    }
}
