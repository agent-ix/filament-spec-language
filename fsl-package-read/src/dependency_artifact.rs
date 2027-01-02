// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retained authenticated dependency artifacts and their own witnesses (FR-850).

use crate::package_admission::{admit_checked_package_with_catalog, PackageAdmissionRefusal};
use crate::source_read::AdmittedPackageRead;
use crate::{ReadEqualityRows, ReadIdentityRows};
use filament_contract_model::{AdmissionBinding, CheckedPackageEvidence, CheckedPackageV2};
use filament_exact::{Bounds, Stop, StorageBudget, StorageLease};
use fsl_package_base::{Emission, V2ReadLimits};
use fsl_semantics::library::{bundle::DefinitionCatalog, LibraryName};
use ix_trace_rs::implements;
use std::sync::Arc;

/// One dependency package and the exact bytes used by its strict read.
pub struct AdmittedDependencyPackage {
    package: Arc<CheckedPackageV2>,
    bytes: Arc<[u8]>,
}

impl AdmittedDependencyPackage {
    /// Admit a dependency with the invocation's evidence, bounds and storage.
    ///
    /// # Errors
    /// Preserves the original strict-reader refusal and its resource limits.
    #[implements("FR-1051-AC-43")]
    pub fn read(
        bytes: Vec<u8>,
        evidence: &CheckedPackageEvidence,
        catalog: &DefinitionCatalog,
        limits: V2ReadLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, PackageAdmissionRefusal> {
        let package =
            admit_checked_package_with_catalog(&bytes, evidence, catalog, limits, bounds, storage)?;
        Ok(Self {
            package: Arc::new(package),
            bytes: bytes.into(),
        })
    }

    /// Borrow the package admitted by this read.
    pub fn package(&self) -> &CheckedPackageV2 {
        &self.package
    }

    /// Retain a source read's own admitted dependency and original emission.
    #[implements("FR-1051-AC-43")]
    pub fn from_source_read<'read>(
        read: &'read AdmittedPackageRead<'_>,
        identity: &LibraryName,
    ) -> Option<(Self, &'read Emission)> {
        let (package, emission) = read.dependency_read(identity)?;
        Some(Self::from_read_emission(package, emission))
    }

    /// Borrow the original emission of a library admitted during import checking.
    #[implements("FR-1051-AC-43", "FSpec-FR-840-AC-6")]
    pub fn from_import_read<'read>(
        imports: &'read crate::AdmittedPackages,
        identity: &LibraryName,
        bounds: &Bounds,
        retained: &mut StorageLease,
    ) -> Result<Option<(Self, &'read Emission)>, Stop> {
        bounds.poll()?;
        let Some((package, emission)) = imports.import_read(identity) else {
            return Ok(None);
        };
        let bytes = emission.package().bytes().len();
        let arc_header = std::mem::size_of::<[usize; 2]>();
        retained.resize(
            retained.bytes().saturating_add(
                u64::try_from(bytes.saturating_add(arc_header)).unwrap_or(u64::MAX),
            ),
        )?;
        Ok(Some(Self::from_read_emission(package, emission)))
    }

    fn from_read_emission(
        package: Arc<CheckedPackageV2>,
        emission: &Emission,
    ) -> (Self, &Emission) {
        (
            Self {
                package,
                bytes: emission.package().bytes().into(),
            },
            emission,
        )
    }
}

/// One admitted library, shared by all import paths through the closure.
#[derive(Clone, Debug)]
pub struct DependencyArtifact {
    /// Selected library identity.
    pub identity: String,
    /// The package admitted with its direct dependencies.
    pub package: Arc<CheckedPackageV2>,
    /// Exact original package bytes, retained for replay.
    pub bytes: Arc<[u8]>,
    /// Original identity witness bytes.
    pub identity_bytes: Arc<[u8]>,
    /// Original equality witness bytes, including an empty witness.
    pub equality_bytes: Arc<[u8]>,
    /// Identity rows joined against this library.
    pub identities: ReadIdentityRows,
    /// Equality rows joined against this library.
    pub equality: ReadEqualityRows,
    admission: Option<(AdmissionBinding, Arc<[u8]>)>,
}

impl DependencyArtifact {
    /// Associate the dependency's witnesses with the original read.
    #[implements("FR-1051-AC-43")]
    pub fn from_admission(
        read: AdmittedDependencyPackage,
        identities: (Arc<[u8]>, ReadIdentityRows),
        equality: (Arc<[u8]>, ReadEqualityRows),
    ) -> Self {
        let admission = (read.package.admission_binding(), Arc::clone(&read.bytes));
        let mut artifact = Self::from_transport(
            read.package.name().to_owned(),
            read.package,
            read.bytes,
            identities,
            equality,
        );
        artifact.admission = Some(admission);
        artifact
    }

    /// Hold separately supplied parts for handoff transport and re-admission.
    pub fn from_transport(
        identity: String,
        package: Arc<CheckedPackageV2>,
        bytes: Arc<[u8]>,
        (identity_bytes, identities): (Arc<[u8]>, ReadIdentityRows),
        (equality_bytes, equality): (Arc<[u8]>, ReadEqualityRows),
    ) -> Self {
        Self {
            identity,
            package,
            bytes,
            identity_bytes,
            equality_bytes,
            identities,
            equality,
            admission: None,
        }
    }

    #[implements("FR-1051-AC-43")]
    pub(crate) fn admitted_bytes(&self) -> Option<&[u8]> {
        let (binding, bytes) = self.admission.as_ref()?;
        (self.package.retains(binding) && Arc::ptr_eq(bytes, &self.bytes)).then_some(bytes.as_ref())
    }
}
