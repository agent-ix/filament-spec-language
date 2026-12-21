// SPDX-License-Identifier: AGPL-3.0-or-later
//! The kernel wrappers of [`super::kernel_core`] that only the model and
//! temporal binaries call.

use super::kernel_core::{bounds, built, storage};
use filament_exact::{
    EffectiveId, Identifier, NodeKey, ObjectId, ObjectReference, OriginalDeclarationKey, Stop,
    UniverseId,
};
use filament_semantic_value::declaration::{
    Admission, CompositeDeclaration, ObjectTypeDeclaration, TypeEnvironment, TypeEnvironmentLimits,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::{DomainPackage, DomainPackageRecord};
use fsl_semantics::model::intake::ModelPackageDocument;
use fsl_semantics::model::normalize::{ModelRefusal, NormalizeOutcome};

pub(crate) fn identifier(text: impl Into<String>) -> Result<Identifier, Stop> {
    Identifier::construct(text.into(), &bounds(), &storage())
}

pub(crate) fn normalize(
    domain_package: &DomainPackage,
    limits: ModelNormalizationLimits,
) -> NormalizeOutcome {
    fsl_semantics::model::normalize::normalize(domain_package, limits, &bounds(), &storage())
}

pub(crate) fn read_records(
    package_identity: &str,
    document: &ModelPackageDocument,
) -> Result<Vec<DomainPackageRecord>, Vec<ModelRefusal>> {
    built(fsl_semantics::model::intake::read_records(
        package_identity,
        document,
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn original_key(
    package: impl Into<String>,
    node: impl Into<String>,
) -> OriginalDeclarationKey {
    built(OriginalDeclarationKey::construct(
        package.into(),
        node.into(),
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn effective_id(
    owner: Option<&EffectiveId>,
    original: OriginalDeclarationKey,
) -> EffectiveId {
    built(EffectiveId::construct(
        owner,
        original,
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn universe_id(root_type: NodeKey) -> UniverseId {
    built(UniverseId::construct(root_type, &bounds(), &storage()))
}

pub(crate) fn object_id(identity: impl Into<String>) -> Result<ObjectId, Stop> {
    ObjectId::construct(identity.into(), &bounds(), &storage())
}

pub(crate) fn object_reference(
    universe: UniverseId,
    object_type: EffectiveId,
    object: ObjectId,
) -> ObjectReference {
    built(ObjectReference::construct(
        universe,
        object_type,
        object,
        &bounds(),
        &storage(),
    ))
}

pub(crate) fn type_environment(
    composites: impl IntoIterator<Item = CompositeDeclaration>,
    object_types: impl IntoIterator<Item = ObjectTypeDeclaration>,
) -> Admission<TypeEnvironment> {
    TypeEnvironment::bounded(
        composites,
        object_types,
        TypeEnvironmentLimits::default(),
        &bounds(),
        &storage(),
    )
}
