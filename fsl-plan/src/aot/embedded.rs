// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admit the exact embedded package, plan and witness files of generated Rust.

use filament_exact::{Origin, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::identity_text::WireLimits;
use fsl_package::contract_model::{CheckedPackageEvidence, NativeJoinLocus, NativeJoinLocusSource};
use fsl_package::input_preparation::InputPreparation;
use fsl_package::{
    AnalysisView, BarePackage, BareSelectionFailure, BareSupply, CanonicalPackageRead,
    DependencyArtifact, DependencyJoinRefusal, EqualityFileRefusal, IdentityFileRefusal,
    PackageAdmissionRefusal, ReadEqualityRows, ReadIdentityRows, V2ReadLimits,
};
use fsl_semantics::library::bundle::DefinitionCatalog;
use ix_trace_rs::implements;

use super::framing::Binding;
use super::{
    with_reader_runtime, ContentDigest, Projection, ProjectionError, ReaderInput, RuntimePlan,
};

/// The generated function's embedded crate members and compile-time identities.
pub struct EmbeddedFunction<'a> {
    /// The selected checked pure function's name.
    pub name: &'a str,
    /// The admitted E5 package bytes.
    pub package: &'a [u8],
    /// The canonical frozen plan bytes.
    pub plan: &'a [u8],
    /// The package-keyed identity witness bytes supplied by its reader or producer.
    pub identities: &'a [u8],
    /// The package-keyed checked equality witness when the package requires one.
    pub equality: Option<&'a [u8]>,
    /// The package identity fixed when compiling the generated Rust.
    pub package_digest: ContentDigest,
    /// The plan identity fixed when compiling the generated Rust.
    pub plan_digest: ContentDigest,
}

/// The reader authority for opening this crate's package and admitted closure.
pub struct EmbeddedAuthorities<'a> {
    /// The caller-selected package evidence.
    pub evidence: &'a CheckedPackageEvidence,
    /// The caller-selected extension definitions.
    pub extensions: &'a DefinitionCatalog,
    /// Admitted dependency members and their exact sidecar authorities.
    pub dependencies: &'a [DependencyArtifact],
    /// Existing strict E5 reader limits.
    pub read_limits: V2ReadLimits,
    /// The maximum canonical plan frame in the crate.
    pub plan_bytes: usize,
}

/// A strict package, witness or plan refusal before generated code can run.
#[derive(Debug, thiserror::Error)]
pub enum EmbeddedReadError {
    /// One embedded input exceeded its configured read bound.
    #[error("AOT embedded {file} exceeds its {bound}-byte read bound")]
    ByteLimit {
        /// The embedded artifact member.
        file: &'static str,
        /// The configured byte ceiling.
        bound: usize,
    },
    /// The exact package and admitted closure failed strict admission.
    #[error("AOT package admission refused: {0:?}")]
    Package(Box<PackageAdmissionRefusal>),
    /// The package's exact identity witness did not join.
    #[error("AOT identity witness refused: {0:?}")]
    Identity(Box<IdentityFileRefusal>),
    /// The package's exact equality witness did not join.
    #[error("AOT equality witness refused: {0:?}")]
    Equality(Box<EqualityFileRefusal>),
    /// The package or dependency witnesses could not be retained by the owner.
    #[error("AOT package witness join refused: {0:?}")]
    Dependency(Box<DependencyJoinRefusal>),
    /// The package reader could not recover the required checked world.
    #[error("AOT package declarations refused: {0:?}")]
    World(Box<BareSelectionFailure>),
    /// The checked function, plan, value or request identity did not match.
    #[error(transparent)]
    Plan(#[from] ProjectionError),
}

/// Open a generated Rust crate's embedded function with its original
/// package-only authority and pass it the correlated child binding.
#[implements("FR-1059-AC-6", "FR-1059-AC-9")]
pub fn with_embedded_function<T>(
    input: EmbeddedFunction<'_>,
    authority: EmbeddedAuthorities<'_>,
    limits: WireLimits<'_>,
    run: impl FnOnce(&RuntimePlan<'_>, &Binding) -> T,
) -> Result<T, EmbeddedReadError> {
    for (file, length, bound) in [
        (
            "package.qpkg",
            input.package.len(),
            authority.read_limits.artifact_bytes,
        ),
        ("plan.json", input.plan.len(), authority.plan_bytes),
    ] {
        if length > bound {
            return Err(EmbeddedReadError::ByteLimit { file, bound });
        }
    }
    if ContentDigest::package(input.package) != input.package_digest
        || ContentDigest::plan(input.plan) != input.plan_digest
    {
        return Err(ProjectionError::Binding.into());
    }
    let read = CanonicalPackageRead::admit(
        input.package,
        authority.evidence,
        authority.extensions,
        authority.read_limits,
        limits.bounds,
        limits.storage,
    )
    .map_err(|failure| EmbeddedReadError::Package(Box::new(failure)))?;
    let package = read.admitted();
    let identities =
        ReadIdentityRows::read(input.identities, package, limits.bounds, limits.storage)
            .map_err(|failure| EmbeddedReadError::Identity(Box::new(failure)))?;
    let equality = input
        .equality
        .map(|bytes| ReadEqualityRows::read(bytes, package, limits.bounds, limits.storage))
        .transpose()
        .map_err(|failure| EmbeddedReadError::Equality(Box::new(failure)))?;
    let bare = BarePackage::new(package)
        .with_dependency_artifacts(authority.dependencies, limits.bounds, limits.storage)
        .and_then(|bare| {
            bare.with_supply(
                BareSupply {
                    identities: &identities,
                    equality: equality.as_ref(),
                },
                limits.bounds,
                limits.storage,
            )
            .map_err(DependencyJoinRefusal::from)
        })
        .map_err(|failure| EmbeddedReadError::Dependency(Box::new(failure)))?;
    let function = bare
        .value_function(input.name)
        .ok_or(ProjectionError::Binding)?;
    let key = bare
        .node_key(&function.node, limits.bounds, limits.storage)
        .map_err(ProjectionError::from)?
        .ok_or(ProjectionError::Binding)?;
    let role = Role::construct(
        function.declaration.role.as_wire().to_owned(),
        limits.bounds,
        limits.storage,
    )
    .map_err(ProjectionError::from)?;
    let origin = Origin::construct(
        role,
        function.declaration.ordinal,
        limits.bounds,
        limits.storage,
    )
    .map_err(ProjectionError::from)?;
    let occurrence = OccurrenceKey::new(key, origin);
    let projection = Projection::read(
        input.plan,
        authority.plan_bytes,
        input.package_digest,
        input.plan_digest,
        &[&occurrence],
        &limits,
    )?;
    let binding = Binding::new(
        input.package_digest,
        input.plan_digest,
        &occurrence,
        &limits,
    )
    .map_err(ProjectionError::from)?;
    let world = bare
        .world_with_source_objects(limits.bounds, limits.storage)
        .map_err(|failure| EmbeddedReadError::World(Box::new(failure)))?;
    let mut prepare = InputPreparation::new(
        limits.bounds,
        limits.storage,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "aot-embedded-function",
        },
    );
    Ok(with_reader_runtime(
        &projection,
        ReaderInput::new(read.binding(), &bare, &world, &function, &occurrence)?,
        &mut prepare,
        limits,
        |runtime| run(runtime, &binding),
    )?)
}
