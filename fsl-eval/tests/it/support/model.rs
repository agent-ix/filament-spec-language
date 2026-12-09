// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-094: an admitted domain package declaring one object type, so `check`
//! can key a `Reference<T>` over that type's model node.

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::EffectiveId;
use fsl_semantics::check::AdmittedModel;
use fsl_semantics::model::domain_package::{DomainPackage, DomainPackageRecord, ObjectTypeRecord};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;

/// The domain package `package` declaring the object type `label`, under
/// the effective identity `object`.
pub(crate) fn object_model(package: &str, label: &str, object: EffectiveId) -> AdmittedModel {
    let declaration = DeclarationKey::fixture(label);
    let domain_package = DomainPackage::new(
        DomainPackageRef::fixture(package),
        vec![DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: declaration.clone(),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        })],
    );
    AdmittedModel::fixture(&domain_package, [(object, declaration)])
}
