// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-043 plain-data evidence supplied to a package reader.

use alloc::collections::BTreeMap;
use fsl_semantics::library::LibraryName;

use crate::AnalysisEmission;
use crate::Emission;

/// Emissions supplied for the dependencies of one package read.
///
/// This is data only. A checker decides which package identity it expects and
/// passes these bytes to the package reader; it does not trust derived facts
/// carried by an emission.
#[derive(Clone, Default)]
pub struct ClosureProvision {
    emissions: BTreeMap<LibraryName, Emission>,
}

impl ClosureProvision {
    /// Supplies the already emitted dependency closure to a package reader.
    pub fn new(emissions: BTreeMap<LibraryName, Emission>) -> Self {
        Self { emissions }
    }

    /// The provided dependency emissions, keyed by their declared library name.
    pub fn emissions(&self) -> &BTreeMap<LibraryName, Emission> {
        &self.emissions
    }
}

/// Producer-supplied emission and dependency evidence needed for an
/// independent package read. The checker binds complete bytes to its own
/// checked package by the emitted package name and artifact identity before
/// the reader admits them.
#[derive(Clone)]
pub struct PackageProvision {
    /// The producer's complete, graph-only or refused emission result.
    pub emission: AnalysisEmission,
    /// The dependency emissions supplied for a complete read.
    pub closure: ClosureProvision,
}

impl PackageProvision {
    /// Bundles a package emission with its dependency closure for checker-side
    /// binding and strict reading.
    pub fn new(emission: AnalysisEmission, closure: ClosureProvision) -> Self {
        Self { emission, closure }
    }
}
