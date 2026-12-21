// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public effective-declaration identity and derivation mutations.

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::{EffectiveId, OriginalDeclarationKey, Presence};
use fsl_replay_base::test_support::FixtureContext;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, FieldMemberRecord, Multiplicity, ObjectTypeRecord,
    ValueTypeRef,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::key::{
    DerivationDefect, EffectiveDeclarationPreimage, Fact, RULE_QUALIFY,
};
use fsl_semantics::model::normalize::{normalize, EffectiveView, NormalizeOutcome, ViewEntry};
use fsl_semantics::model::refusal::ModelRefusalCause;
use ix_trace_rs::trace;

const MULTIPLICITY_0_1: Multiplicity = Multiplicity {
    lower: 0,
    upper: Some(1),
    ordered: false,
    unique: true,
};

fn declaration_key(node: impl Into<String>) -> DeclarationKey {
    DeclarationKey {
        package: "test/orders".to_owned(),
        node: node.into(),
    }
}

fn object_type(identity: &str, supertypes: Vec<&str>) -> DomainPackageRecord {
    DomainPackageRecord::ObjectType(ObjectTypeRecord {
        key: declaration_key(identity),
        interface_features: None,
        abstract_type: false,
        supertypes: supertypes.into_iter().map(declaration_key).collect(),
    })
}

fn field_member(identity: &str, owner: &str, value_type: &str) -> DomainPackageRecord {
    DomainPackageRecord::FieldMember(FieldMemberRecord {
        key: declaration_key(identity),
        owner: declaration_key(owner),
        value_type: ValueTypeRef::Package(declaration_key(value_type)),
        multiplicity: MULTIPLICITY_0_1,
        presence: Presence::Required,
        subsets: Vec::new(),
        redefines: None,
        position: 0,
    })
}

fn diamond_fixture() -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("tc195-f2"),
        vec![
            object_type("ix://test/orders/A", vec![]),
            object_type("ix://test/orders/B", vec!["ix://test/orders/A"]),
            object_type("ix://test/orders/C", vec!["ix://test/orders/A"]),
            object_type(
                "ix://test/orders/D",
                vec!["ix://test/orders/B", "ix://test/orders/C"],
            ),
            field_member(
                "ix://test/orders/A/x",
                "ix://test/orders/A",
                "ix://test/orders/A",
            ),
        ],
    )
}

fn complete(package: &DomainPackage, fixture: &FixtureContext) -> EffectiveView {
    match normalize(
        package,
        ModelNormalizationLimits::UNLIMITED,
        fixture.bounds(),
        fixture.storage(),
    ) {
        NormalizeOutcome::Completed(view) => view,
        other => panic!("expected admitted effective view, got {other:?}"),
    }
}

fn declaration<'a>(
    entries: &'a [ViewEntry],
    original: &str,
    owner: Option<&EffectiveId>,
) -> &'a EffectiveDeclarationPreimage {
    &entries
        .iter()
        .find(|entry| {
            entry.preimage.original.node == original
                && entry.preimage.owner_effective_type.as_ref() == owner
        })
        .unwrap_or_else(|| panic!("missing effective declaration {original} with owner {owner:?}"))
        .preimage
}

#[trace("FR-400-AC-10", "FR-400-AC-17")]
#[test]
fn effective_declaration_identity_is_structural_and_derivation_refusals_are_typed() {
    let fixture = FixtureContext::new();
    let (bounds, storage) = (fixture.bounds(), fixture.storage());
    let view = complete(&diamond_fixture(), &fixture);
    let entries = view
        .declarations()
        .to_vec(bounds, storage)
        .expect("the effective declaration traversal completes");
    let identity = |preimage: &EffectiveDeclarationPreimage| {
        preimage
            .identity(bounds, storage)
            .expect("the effective declaration identity is admitted")
    };
    let expected_identity = |owner: Option<&EffectiveId>, original: &str| {
        let original = OriginalDeclarationKey::construct(
            "test/orders".to_owned(),
            original.to_owned(),
            bounds,
            storage,
        )
        .expect("the expected original declaration key is admitted");
        EffectiveId::construct(owner, original, bounds, storage)
            .expect("the expected effective identity is admitted")
    };
    let a = declaration(&entries, "ix://test/orders/A", None);
    let b = declaration(&entries, "ix://test/orders/B", None);
    let c = declaration(&entries, "ix://test/orders/C", None);
    let d = declaration(&entries, "ix://test/orders/D", None);
    let type_entries = [
        (a, "ix://test/orders/A"),
        (b, "ix://test/orders/B"),
        (c, "ix://test/orders/C"),
        (d, "ix://test/orders/D"),
    ];
    for (entry, original) in type_entries {
        assert_eq!(
            identity(entry),
            expected_identity(None, original),
            "type identity {original} is the structural declaration key"
        );
        assert_eq!(
            fsl_semantics::model::key::EffectiveDeclarationPreimage::validate_derivation_detail(
                entry
            ),
            Ok(())
        );
    }
    let member_entries = [
        (a, "ix://test/orders/A"),
        (b, "ix://test/orders/B"),
        (c, "ix://test/orders/C"),
        (d, "ix://test/orders/D"),
    ]
    .map(|(owner, owner_key)| {
        let owner = identity(owner);
        (
            declaration(&entries, "ix://test/orders/A/x", Some(&owner)),
            owner,
            owner_key,
        )
    });
    for (member, owner, owner_key) in member_entries {
        assert_eq!(
            identity(member),
            expected_identity(Some(&owner), "ix://test/orders/A/x"),
            "member identity under {owner_key} includes that effective owner"
        );
        assert_eq!(
            fsl_semantics::model::key::EffectiveDeclarationPreimage::validate_derivation_detail(
                member
            ),
            Ok(())
        );
    }
    let d_x = declaration(&entries, "ix://test/orders/A/x", Some(&identity(d)));

    let mut unsorted = d_x.clone();
    unsorted.derivation.swap(0, 1);
    let DerivationDefect { cause, .. } = unsorted
        .validate_derivation_detail()
        .expect_err("swapped ordinals refuse");
    assert!(matches!(
        cause.as_ref(),
        ModelRefusalCause::UnsortedDerivation {
            position: 0,
            ordinal: 1,
            ..
        }
    ));

    let repeated = Fact {
        ordinal: 0,
        rule: RULE_QUALIFY,
        inputs: vec![unsorted.original.clone()],
        parent: None,
    };
    let duplicate = EffectiveDeclarationPreimage {
        owner_effective_type: None,
        original: unsorted.original.clone(),
        derivation: vec![
            repeated.clone(),
            Fact {
                ordinal: 1,
                ..repeated
            },
        ],
    };
    let DerivationDefect { cause, .. } = duplicate
        .validate_derivation_detail()
        .expect_err("same rule and inputs refuse");
    assert!(matches!(
        cause.as_ref(),
        ModelRefusalCause::DuplicatePath {
            earlier: 0,
            later: 1,
            ..
        }
    ));
}

/// The duplicate-path example is constructed in this consumer crate, so the
/// validator call also exercises its public cross-crate API.
#[trace("FR-400-AC-16")]
#[test]
fn exact_qualify_duplicate_path_is_rejected_from_another_crate() {
    let original = declaration_key("ix://test/orders/A/x");
    let inputs = vec![original.clone()];
    let preimage = EffectiveDeclarationPreimage {
        owner_effective_type: None,
        original: original.clone(),
        derivation: vec![
            Fact {
                ordinal: 0,
                rule: RULE_QUALIFY,
                inputs: inputs.clone(),
                parent: None,
            },
            Fact {
                ordinal: 1,
                rule: RULE_QUALIFY,
                inputs,
                parent: None,
            },
        ],
    };

    let DerivationDefect { cause, .. } = preimage
        .validate_derivation_detail()
        .expect_err("duplicate qualify path is refused");
    assert_eq!(
        cause.as_ref(),
        &ModelRefusalCause::DuplicatePath {
            original,
            earlier: 0,
            later: 1,
        }
    );
}
