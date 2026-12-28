// SPDX-License-Identifier: AGPL-3.0-or-later
//! The witness rows and dependency artifacts a checked source package's own
//! emission produced, held beside its strict read-back so the program route
//! reaches the same [`BarePackage`] the package route reads (FR-940).

use crate::{
    AdmittedPackageRead, BarePackage, BareSupply, DependencyArtifact, DependencyJoinRefusal,
    IdentityFileRefusal, NativeJoinFailure, NativeRowError, ReadEqualityRows, ReadIdentityRows,
};
use filament_contract_model::{CheckedPackageV2, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, StorageBudget};
use fsl_package_read::equality_file::EqualityFileRefusal;
use fsl_package_read::{dependency_artifact::AdmittedDependencyPackage, AdmittedPackages};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;
use std::sync::Arc;

/// Why the source acquisition's witnesses could not be supplied.
#[derive(Debug, thiserror::Error)]
pub enum SourceSupplyRefusal {
    /// A native work or storage denial, or a row refusal, with its original
    /// typed cause and the first unpaid charge.
    #[error(transparent)]
    Native(#[from] NativeJoinFailure),
    /// The acquisition retained no emission or admission for a library its
    /// lock selects, or a witness did not serialize: an internal fault.
    #[error("the source acquisition retained no complete witness: {0}")]
    Incomplete(&'static str),
}

/// The owner-held inputs of a [`BarePackage`] over a source package's
/// admitted read: each library's artifact with its own witnesses, and the
/// root's identity and equality rows from its own emission.
#[derive(Debug)]
pub struct SourceSupply {
    dependencies: Vec<DependencyArtifact>,
    identities: ReadIdentityRows,
    equality: ReadEqualityRows,
    identity_bytes: Vec<u8>,
}

fn rows(
    emission: &fsl_package_base::Emission,
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ReadIdentityRows, ReadEqualityRows), SourceSupplyRefusal> {
    let identities = crate::read::source_read::identity_rows(
        emission, package, bounds, storage,
    ).map_err(
        |refusal| match refusal {
            IdentityFileRefusal::Stopped(stop) => SourceSupplyRefusal::Native(
                fsl_package_base::NativeJoinFailure::Rows(NativeRowError::stopped(
                    stop,
                    NativeJoinLocus {
                        source: NativeJoinLocusSource::Package,
                        form: "identity-file-admission",
                    },
                )),
            ),
            IdentityFileRefusal::Native(native) => SourceSupplyRefusal::Native(
                fsl_package_base::NativeJoinFailure::from(*native),
            ),
            IdentityFileRefusal::Rows(rows) => SourceSupplyRefusal::Native(
                fsl_package_base::NativeJoinFailure::Rows(rows),
            ),
            _ => SourceSupplyRefusal::Incomplete("the emission's identity rows join its package"),
        },
    )?;
    let equality = crate::read::source_read::equality_witness(
        emission, package, bounds, storage,
    )
        .map_err(|rows| {
            SourceSupplyRefusal::Native(
                fsl_package_base::NativeJoinFailure::Rows(rows),
            )
        })?;
    Ok((identities, equality))
}

/// A refused identity-row write: the caller's stop and the row refusals keep
/// their cause, any other refusal is an internal fault.
fn identity_bytes_refusal(
    refusal: IdentityFileRefusal,
    fault: &'static str,
) -> SourceSupplyRefusal {
    match refusal {
        IdentityFileRefusal::Stopped(stop) => SourceSupplyRefusal::Native(
            fsl_package_base::NativeJoinFailure::Rows(NativeRowError::stopped(
                stop,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::Package,
                    form: "identity-file-write",
                },
            )),
        ),
        IdentityFileRefusal::Rows(rows) => SourceSupplyRefusal::Native(
            fsl_package_base::NativeJoinFailure::Rows(rows),
        ),
        _ => SourceSupplyRefusal::Incomplete(fault),
    }
}

/// A refused equality-row write: the caller's stop keeps its cause, any
/// other refusal is an internal fault.
fn equality_bytes_refusal(
    refusal: EqualityFileRefusal,
    fault: &'static str,
) -> SourceSupplyRefusal {
    match refusal {
        EqualityFileRefusal::Stopped(stop) => SourceSupplyRefusal::Native(
            fsl_package_base::NativeJoinFailure::Rows(NativeRowError::stopped(
                stop,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::Package,
                    form: "equality-file",
                },
            )),
        ),
        _ => SourceSupplyRefusal::Incomplete(fault),
    }
}

/// The witnesses from this read's emission and its library emissions, built
/// under the caller's value bounds and storage owner.
///
/// # Errors
///
/// [`SourceSupplyRefusal::Native`] for a stop or row refusal, and
/// [`SourceSupplyRefusal::Incomplete`] if a selected library's emission or
/// admission is missing.
#[implements("FR-1051-AC-43")]
pub fn source_supply(
    read: &AdmittedPackageRead<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<SourceSupply, SourceSupplyRefusal> {
    supply_from_read(
        read.source(),
        read.admitted(),
        read.emission(),
        bounds,
        storage,
        |selected| AdmittedDependencyPackage::from_source_read(read, selected),
    )
}

fn supply_from_read<'read>(
    root: &fsl_package_base::CheckedPackage,
    package: &CheckedPackageV2,
    emission: &fsl_package_base::Emission,
    bounds: &Bounds,
    storage: &StorageBudget,
    dependency: impl Fn(
        &LibraryName,
    ) -> Option<(AdmittedDependencyPackage, &'read fsl_package_base::Emission)>,
) -> Result<SourceSupply, SourceSupplyRefusal> {
    let mut dependencies = Vec::new();
    for selected in root.dependency_selections().keys() {
        let Some((dependency, emission)) = dependency(selected) else {
            return Err(SourceSupplyRefusal::Incomplete(
                "a selected library's emission and admission",
            ));
        };
        let package = dependency.package();
        let (identities, equality) = rows(emission, package, bounds, storage)?;
        let serialize = "a library witness serializes";
        let identity_bytes: Arc<[u8]> = identities
            .to_bytes(package, bounds, storage)
            .map_err(|refusal| identity_bytes_refusal(refusal, serialize))?
            .into();
        let equality_bytes: Arc<[u8]> = equality
            .to_bytes(package, bounds, storage)
            .map_err(|refusal| equality_bytes_refusal(refusal, serialize))?
            .into();
        dependencies.push(DependencyArtifact::from_admission(
            dependency,
            (identity_bytes, identities),
            (equality_bytes, equality),
        ));
    }
    let (identities, equality) = rows(emission, package, bounds, storage)?;
    let identity_bytes = identities
        .to_bytes(package, bounds, storage)
        .map_err(|refusal| identity_bytes_refusal(refusal, "the root witness serializes"))?;
    Ok(SourceSupply {
        dependencies,
        identities,
        equality,
        identity_bytes,
    })
}

impl SourceSupply {
    /// Lend the same source supply using the original checked package's import reads.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn with_import_reads<T>(
        root: &fsl_package_base::CheckedPackage,
        package: &CheckedPackageV2,
        emission: &fsl_package_base::Emission,
        imports: &AdmittedPackages,
        (bounds, storage): (&Bounds, &StorageBudget),
        read: impl for<'reader> FnOnce(BarePackage<'reader>) -> T,
    ) -> Result<T, SourceSupplyRefusal> {
        let supply = supply_from_read(root, package, emission, bounds, storage, |selected| {
            AdmittedDependencyPackage::from_import_read(imports, selected)
        })?;
        let reader = supply
            .join(package, bounds, storage)
            .map_err(|failure| match failure {
                DependencyJoinRefusal::Native(failure) => SourceSupplyRefusal::Native(failure),
                DependencyJoinRefusal::Name { .. } => {
                    SourceSupplyRefusal::Incomplete("unique import names")
                }
            })?;
        Ok(read(reader))
    }

    /// The retained library artifacts, each with its own witnesses.
    pub fn dependencies(&self) -> &[DependencyArtifact] {
        &self.dependencies
    }

    /// The root's serialized identity rows, which replay reads.
    pub fn identity_bytes(&self) -> &[u8] {
        &self.identity_bytes
    }

    /// The root's serialized equality rows over `read`'s admitted package,
    /// which replay reads; serialized on request, since a call settles
    /// without them.
    ///
    /// # Errors
    ///
    /// [`SourceSupplyRefusal::Native`] if caller bounds or storage
    /// stop the write; [`SourceSupplyRefusal::Incomplete`] when the rows do
    /// not serialize.
    pub fn equality_bytes(
        &self,
        read: &AdmittedPackageRead<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<u8>, SourceSupplyRefusal> {
        self.equality
            .to_bytes(read.admitted(), bounds, storage)
            .map_err(|refusal| {
                equality_bytes_refusal(refusal, "the root witness serializes")
            })
    }

    /// The bare package over `read`'s admitted package with this supply
    /// joined under the caller's bounds and storage.
    ///
    /// # Errors
    ///
    /// The original native join refusal, or a refused artifact name.
    pub fn bare<'p>(
        &'p self,
        read: &'p AdmittedPackageRead<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BarePackage<'p>, DependencyJoinRefusal> {
        self.join(read.admitted(), bounds, storage)
    }

    fn join<'p>(
        &'p self,
        package: &'p CheckedPackageV2,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BarePackage<'p>, DependencyJoinRefusal> {
        BarePackage::new(package)
            .with_dependency_artifacts(&self.dependencies, bounds, storage)?
            .with_supply(
                BareSupply {
                    identities: &self.identities,
                    equality: Some(&self.equality),
                },
                bounds,
                storage,
            )
            .map_err(fsl_package_base::DependencyJoinRefusal::from)
    }
}
