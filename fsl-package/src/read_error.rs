// SPDX-License-Identifier: AGPL-3.0-or-later
//! Refusal records shared by checked-package reading and package emission.

use std::collections::BTreeMap;

use filament_contract_model::{CheckedPackageHostAllocationFailed, CheckedPackageRefusal};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, InternalFault};
use fsl_foundation::diagnostic::Locus;
use fsl_foundation::source::provenance::InvalidProvenance;
use fsl_semantics::library::{LibraryName, LibraryRefusal};

/// ADR-013 O-22: IR refused the artifact's contract version.
/// `unknown_wire`/`unsupported-wire`, naming the version IR read and the one
/// this reader admits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnsupportedWire {
    /// The `contract_version` IR read.
    pub actual: Box<str>,
}

impl CatalogCoded for UnsupportedWire {
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("unknown_wire", "unsupported-wire")
    }

    /// The catalog row's payload: the actual selected wire and the expected
    /// one (FR-096).
    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(BTreeMap::from([
            ("actual", self.actual.to_string()),
            (
                "expected",
                filament_contract_model::CHECKED_PACKAGE_V2.to_owned(),
            ),
        ]))
    }
}

/// Why an admitted wire's `source_map` did not convert into a
/// [`PackageSourceMap`](fsl_foundation::source::provenance::PackageSourceMap).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum SourceMapDefect {
    /// An admitted source-map node id could not become a structural key.
    #[error("source-map node id is not a structural key")]
    NodeId,
    /// A region, its source reference or the map itself refused.
    #[error(transparent)]
    Provenance(#[from] InvalidProvenance),
}

/// Why the reader could not admit the offered bytes (ADR-011 §4). Distinct
/// from a [`fsl_foundation::diagnostic::LimitExceeded`]: a refusal names a defect in the input, never a
/// resource ceiling (FR-322-AC-9).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum V2ReadRefusal {
    /// IR refused the contract version (ADR-013 O-22), located at the
    /// artifact's `/contract_version`.
    #[error("unsupported contract version {:?}", wire.actual)]
    UnsupportedVersion {
        /// The version IR read.
        wire: UnsupportedWire,
        /// `Locus::Artifact` at IR's pointer, `/contract_version`.
        locus: Box<Locus>,
    },
    /// Strict checked-package admission refused the wire.
    #[error("checked-package/v2 wire refused ({refusal:?})")]
    Envelope {
        /// Shared reader refusal.
        refusal: Box<CheckedPackageRefusal>,
        /// `Locus::Artifact` at IR's pointer; `None` when IR refused the
        /// bytes at no value (malformed JSON, non-canonical bytes).
        locus: Option<Box<Locus>>,
    },
    /// `library` refused the structural import view derived from an admitted
    /// package's declaration names and node identities.
    #[error(transparent)]
    Structural(Box<LibraryRefusal>),
    /// The admitted wire claims a different name from the source manifest.
    #[error("checked package name {actual:?} differs from selected library {expected}")]
    IdentityMismatch {
        /// The library identity requested by the import.
        expected: LibraryName,
        /// The name carried by the admitted wire.
        actual: Box<str>,
        /// The FR-001 artifact locus of the package name that disagreed.
        locus: Box<Locus>,
    },
    /// An admitted wire's `source_map` did not convert into the package
    /// source map (ADR-013 O-12).
    #[error("source map conversion failed: {0}")]
    SourceMap(#[from] SourceMapDefect),
    /// A broken invariant between IR's reader and this one (ADR-013 T-4).
    #[error("internal fault: {} broke {}", .0.stage(), .0.invariant())]
    Fault(InternalFault),
    /// The host refused storage the strict reader had already admitted.
    #[error(
        "host allocation failed during {:?}: requested {} bytes after {} bytes were admitted",
        .0.stage,
        .0.requested,
        .0.consumed
    )]
    HostAllocationFailed(CheckedPackageHostAllocationFailed),
}
