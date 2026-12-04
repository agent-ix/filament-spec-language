// SPDX-License-Identifier: AGPL-3.0-or-later
//! The borrowed owner lookups of an effective view's declarations (FR-081)
//! take no heap: they read the view's rows and the identity they are given.

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, FieldMemberRecord, Multiplicity, ObjectTypeRecord,
    ValueTypeRef,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::key::effective_id_of;
use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};
use ix_trace_rs::trace;

fn key(name: &str) -> DeclarationKey {
    DeclarationKey::fixture(format!("model.{name}"))
}

fn package() -> DomainPackage {
    let mut records = Vec::new();
    for (name, field) in [("A", "A.f"), ("B", "B.f")] {
        records.push(DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key(name),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        }));
        records.push(DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: key(field),
            owner: key(name),
            value_type: ValueTypeRef::Package(key(name)),
            multiplicity: Multiplicity {
                lower: 0,
                upper: Some(1),
                ordered: false,
                unique: true,
            },
            presence: filament_exact::Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
        }));
    }
    DomainPackage::new(DomainPackageRef::fixture("test/orders"), records)
}

/// Reading a type's members and checking owners allocates nothing, and finds
/// the members the identity names and none for a foreign owner.
#[trace("FR-081-AC-3")]
#[test]
fn borrowed_owner_lookups_take_no_heap_and_reject_foreign_owners() {
    let NormalizeOutcome::Completed(view) =
        normalize(&package(), ModelNormalizationLimits::UNLIMITED)
    else {
        panic!("the package normalizes");
    };
    let declarations = view.declarations();
    let owner = effective_id_of(None, &key("B"));
    let foreign = effective_id_of(None, &key("Foreign"));

    let mut members = 0;
    let mut owned = 0;
    let mut foreign_members = 0;
    let heap = allocation_counter::measure(|| {
        members = declarations.members_of(&owner).count();
        owned = declarations
            .iter()
            .filter(|entry| entry.has_owner(Some(&owner)))
            .count();
        foreign_members = declarations.members_of(&foreign).count()
            + declarations
                .iter()
                .filter(|entry| entry.has_owner(Some(&foreign)))
                .count();
    });
    assert_eq!(heap.count_total, 0);
    assert_eq!(members, 1);
    assert_eq!(owned, 1);
    assert_eq!(foreign_members, 0);
}
