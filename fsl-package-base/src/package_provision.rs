// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-043 plain-data evidence supplied to a package reader.

use crate::AnalysisEmission;
use crate::ClosureProvision;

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
