// SPDX-License-Identifier: AGPL-3.0-or-later
//! The effective view's read API over small random supertype graphs with
//! redefinitions and subsettings (FR-081, FSpec FR-150), checked against
//! expectations derived from the generated shape alone.

use std::collections::BTreeSet;

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use fsl_proptest_policy as prop;
use fsl_semantics::model::accounting::{ModelNormalizationLimits, NormalizationLimitKind};
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, FieldMemberRecord, Multiplicity, ObjectTypeRecord,
    ValueTypeRef,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture;
use fsl_semantics::model::key::{
    effective_id_of, EffectiveId, RULE_INHERIT, RULE_QUALIFY, RULE_REDEFINE, RULE_SUBSET,
};
use fsl_semantics::model::links::Links;
use fsl_semantics::model::normalize::NormalizeOutcome;
use fsl_semantics::model::view_declarations::{DeclarationRef, Declarations};
use ix_trace_rs::trace;
use proptest::prelude::*;
use proptest::test_runner::TestCaseError;

/// One generated type, which declares one field. `parents` are earlier types;
/// `redefines` and `subsets` pick, from the fields of the type's proper
/// ancestors, the one its field redefines or subsets.
#[derive(Clone, Debug)]
struct Shape {
    parents: BTreeSet<usize>,
    redefines: Option<proptest::sample::Index>,
    subsets: Option<proptest::sample::Index>,
}

fn shapes() -> impl Strategy<Value = Vec<Shape>> {
    (1_usize..7).prop_flat_map(|count| {
        (0..count)
            .map(|at| {
                (
                    proptest::collection::btree_set(0..at.max(1), 0..=at.min(2)),
                    proptest::option::of(any::<proptest::sample::Index>()),
                    proptest::option::of(any::<proptest::sample::Index>()),
                )
                    .prop_map(|(parents, redefines, subsets)| Shape {
                        parents,
                        redefines,
                        subsets,
                    })
            })
            .collect::<Vec<_>>()
    })
}

/// The generated model: each type's proper ancestors and its field's choices.
struct Model {
    parents: Vec<BTreeSet<usize>>,
    ancestors: Vec<BTreeSet<usize>>,
    redefines: Vec<Option<usize>>,
    subsets: Vec<Option<usize>>,
}

fn type_key(at: usize) -> DeclarationKey {
    DeclarationKey::fixture(format!("model.T{at}"))
}

/// Type `at`'s one field. It is named for its type, so field keys ascend with
/// type indices.
fn field_key(at: usize) -> DeclarationKey {
    DeclarationKey::fixture(format!("model.T{at}.f"))
}

impl Model {
    fn new(shapes: &[Shape]) -> Self {
        let mut parents: Vec<BTreeSet<usize>> = Vec::new();
        let mut ancestors: Vec<BTreeSet<usize>> = Vec::new();
        let mut redefines = Vec::new();
        let mut subsets = Vec::new();
        for (at, shape) in shapes.iter().enumerate() {
            let direct: BTreeSet<usize> = shape
                .parents
                .iter()
                .copied()
                .filter(|&parent| parent < at)
                .collect();
            let mut above = direct.clone();
            for &parent in &direct {
                above.extend(ancestors[parent].iter().copied());
            }
            let choices: Vec<usize> = above.iter().copied().collect();
            let pick = |choice: &Option<proptest::sample::Index>| {
                choice
                    .as_ref()
                    .filter(|_| !choices.is_empty())
                    .map(|index| choices[index.index(choices.len())])
            };
            redefines.push(pick(&shape.redefines));
            subsets.push(pick(&shape.subsets));
            parents.push(direct);
            ancestors.push(above);
        }
        Self {
            parents,
            ancestors,
            redefines,
            subsets,
        }
    }

    fn package(&self) -> DomainPackage {
        let mut records = Vec::new();
        for (at, parents) in self.parents.iter().enumerate() {
            records.push(DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: type_key(at),
                interface_features: None,
                abstract_type: false,
                supertypes: parents.iter().map(|&parent| type_key(parent)).collect(),
            }));
            records.push(DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: field_key(at),
                owner: type_key(at),
                value_type: ValueTypeRef::Package(type_key(at)),
                multiplicity: Multiplicity {
                    lower: 0,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
                presence: filament_exact::Presence::Required,
                subsets: self.subsets[at].map(field_key).into_iter().collect(),
                redefines: self.redefines[at].map(field_key),
                position: 0,
            }));
        }
        DomainPackage::new(DomainPackageRef::fixture("test/orders"), records)
    }

    /// The type itself and its ancestors: the owners of the members it has.
    fn owners(&self, at: usize) -> BTreeSet<usize> {
        let mut owners = self.ancestors[at].clone();
        owners.insert(at);
        owners
    }

    /// The fields that redefine `target` and reach type `at`.
    fn redefiners(&self, at: usize, target: usize) -> Vec<usize> {
        self.owners(at)
            .into_iter()
            .filter(|&owner| self.redefines[owner] == Some(target))
            .collect()
    }

    /// FSpec FR-150 phase 4: at type `at`, a redefined field is hidden, and so
    /// is a redefiner of a target some more derived redefiner wins.
    fn visible(&self, at: usize, member: usize) -> bool {
        if !self.redefiners(at, member).is_empty() {
            return false;
        }
        self.redefines[member].is_none_or(|target| {
            self.redefiners(at, target)
                .iter()
                .all(|&other| other == member || self.ancestors[member].contains(&other))
        })
    }

    /// The `(rule, inputs)` of every phase-4 fact of member `member` of type
    /// `at`: ascending by inputs, `redefine` before `subset`.
    fn phase_four(&self, at: usize, member: usize) -> Vec<(&'static str, Vec<DeclarationKey>)> {
        let mut facts = Vec::new();
        for owner in self.owners(at) {
            if let Some(target) = self.redefines[owner] {
                if owner == member || target == member {
                    facts.push((vec![field_key(owner), field_key(target)], 0, RULE_REDEFINE));
                }
            }
            if let Some(target) = self.subsets[owner] {
                if owner == member {
                    facts.push((vec![field_key(owner), field_key(target)], 1, RULE_SUBSET));
                }
            }
        }
        facts.sort_by(|left, right| (&left.0, left.1).cmp(&(&right.0, right.1)));
        facts
            .into_iter()
            .map(|(inputs, _, rule)| (rule.identity, inputs))
            .collect()
    }
}

fn type_id(at: usize) -> EffectiveId {
    effective_id_of(
        None,
        &type_key(at),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("the roomy test limits stop nothing")
}

fn check(shapes: &[Shape]) -> Result<bool, TestCaseError> {
    let model = Model::new(shapes);
    let (outcome, meter) =
        crate::kernel::normalize_with_meter(&model.package(), ModelNormalizationLimits::UNLIMITED);
    let view = match outcome {
        NormalizeOutcome::Completed(view) => view,
        // Two redefiners of one target that neither dominates the other.
        NormalizeOutcome::Refused(_) => return Ok(false),
        NormalizeOutcome::Incomplete(stop) => {
            return Err(TestCaseError::fail(format!("unlimited: {stop:?}")))
        }
        NormalizeOutcome::Stopped(stop) => {
            return Err(TestCaseError::fail(format!(
                "the roomy test limits stopped: {stop:?}"
            )))
        }
    };
    let declarations = view.declarations();
    let owned = declarations
        .to_vec(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the roomy test limits stop nothing");

    prop_assert_eq!(
        declarations.len() as u64,
        meter.consumed(NormalizationLimitKind::EffectiveDeclarations)
    );
    let facts: usize = owned
        .iter()
        .map(|entry| entry.preimage.derivation.len())
        .sum();
    prop_assert_eq!(
        facts as u64,
        meter.consumed(NormalizationLimitKind::DerivationFacts)
    );
    for pair in owned.windows(2) {
        prop_assert!(pair[0].effective_id < pair[1].effective_id);
    }
    prop_assert!(view
        .validate_order(&crate::kernel::bounds(), &crate::kernel::storage())
        .is_ok());
    for (position, entry) in owned.iter().enumerate() {
        prop_assert_eq!(
            &entry.effective_id,
            &crate::kernel::built(
                entry
                    .preimage
                    .identity(&crate::kernel::bounds(), &crate::kernel::storage())
            )
        );
        prop_assert!(entry.preimage.validate_derivation_detail().is_ok());
        let got = declarations.get(position).map(|found| {
            found
                .to_entry(&crate::kernel::bounds(), &crate::kernel::storage())
                .expect("the roomy test limits stop nothing")
        });
        prop_assert_eq!(got.as_ref(), Some(entry));
    }
    prop_assert!(declarations.get(owned.len()).is_none());

    // The rows and the owned entries read the same.
    prop_assert!(declarations == Declarations::from(&owned));
    prop_assert!(Declarations::from(&owned[1..]) != declarations);
    prop_assert!(Links::new(declarations).is_ok());
    prop_assert!(Links::new(&owned).is_ok());
    let types: Vec<DeclarationRef<'_>> = declarations.types().collect();
    let filtered: Vec<DeclarationRef<'_>> = declarations
        .iter()
        .filter(DeclarationRef::is_type)
        .collect();
    prop_assert!(types == filtered);
    prop_assert_eq!(types.len(), model.parents.len());

    // An owner the view does not hold, or a member identity, owns nothing.
    let foreign = crate::kernel::built(effective_id_of(
        None,
        &DeclarationKey::fixture("model.Foreign"),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ));
    let member = crate::kernel::built(effective_id_of(
        Some(&type_id(0)),
        &field_key(0),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ));
    for owner in [&foreign, &member] {
        prop_assert_eq!(declarations.members_of(owner).count(), 0);
        prop_assert_eq!(Declarations::from(&owned).members_of(owner).count(), 0);
        prop_assert!(declarations
            .iter()
            .all(|entry| !entry.has_owner(Some(owner))));
    }

    // Every row, against the generated shape.
    for (at, parents) in model.parents.iter().enumerate() {
        let declared = &types[at];
        prop_assert_eq!(declared.original(), &type_key(at));
        prop_assert!(declared.visible());
        let rules: Vec<_> = declared
            .derivation(&crate::kernel::bounds(), &crate::kernel::storage())
            .expect("the roomy test limits stop nothing")
            .into_iter()
            .map(|fact| (fact.rule, fact.inputs, fact.parent))
            .collect();
        let mut expected = vec![(RULE_QUALIFY, vec![type_key(at)], None)];
        expected.extend(
            parents
                .iter()
                .map(|&parent| (RULE_INHERIT, vec![type_key(parent)], Some(type_id(parent)))),
        );
        prop_assert_eq!(rules, expected);

        let members: Vec<_> = declarations
            .iter()
            .filter(|entry| entry.owner_effective_type() == Some(type_id(at)))
            .collect();
        // The borrowed lookups read the same members as the value scan, over
        // the rows, the entries in order and the entries in reverse.
        let id = type_id(at);
        prop_assert!(declarations.members_of(&id).eq(members.iter().copied()));
        prop_assert!(Declarations::from(&owned)
            .members_of(&id)
            .eq(members.iter().copied()));
        let reversed: Vec<_> = owned.iter().rev().cloned().collect();
        let reversed_members: Vec<_> = Declarations::from(&reversed)
            .iter()
            .filter(|entry| entry.owner_effective_type() == Some(id.clone()))
            .collect();
        prop_assert!(Declarations::from(&reversed)
            .members_of(&id)
            .eq(reversed_members.iter().copied()));
        for entry in declarations.iter() {
            prop_assert_eq!(
                entry.has_owner(Some(&id)),
                entry.owner_effective_type() == Some(id.clone())
            );
            prop_assert_eq!(
                entry.has_owner(None),
                entry.owner_effective_type().is_none()
            );
        }
        for entry in Declarations::from(&owned).iter() {
            prop_assert_eq!(
                entry.has_owner(Some(&id)),
                entry.owner_effective_type() == Some(id.clone())
            );
            prop_assert_eq!(
                entry.has_owner(None),
                entry.owner_effective_type().is_none()
            );
        }
        let originals: Vec<_> = members
            .iter()
            .map(|entry| entry.original().clone())
            .collect();
        let inherited: Vec<_> = model.owners(at).into_iter().map(field_key).collect();
        prop_assert_eq!(originals, inherited);
        for (entry, member) in members.iter().zip(model.owners(at)) {
            prop_assert_eq!(entry.visible(), model.visible(at, member));
            let mut expected = Vec::new();
            if member == at {
                expected.push((RULE_QUALIFY.identity, vec![field_key(member)], None));
            }
            for &parent in parents {
                if model.owners(parent).contains(&member) {
                    expected.push((
                        RULE_INHERIT.identity,
                        vec![type_key(parent), field_key(member)],
                        Some(crate::kernel::built(effective_id_of(
                            Some(&type_id(parent)),
                            &field_key(member),
                            &crate::kernel::bounds(),
                            &crate::kernel::storage(),
                        ))),
                    ));
                }
            }
            expected.extend(
                model
                    .phase_four(at, member)
                    .into_iter()
                    .map(|(rule, inputs)| (rule, inputs, None)),
            );
            let found: Vec<_> = entry
                .derivation(&crate::kernel::bounds(), &crate::kernel::storage())
                .expect("the roomy test limits stop nothing")
                .into_iter()
                .map(|fact| (fact.rule.identity, fact.inputs, fact.parent))
                .collect();
            prop_assert_eq!(found, expected);
        }
    }
    Ok(true)
}

/// Every effective declaration, hidden ones included, with its facts: read
/// from the view, from its owned entries and against the generated shape.
#[trace("FR-081-AC-3", "FSpec-TC-195")]
#[test]
fn every_effective_declaration_of_a_random_model_reads_back_with_its_facts() {
    let completed = std::cell::Cell::new(0_u32);
    prop::run(
        "every_effective_declaration_of_a_random_model_reads_back_with_its_facts",
        prop::config(256),
        &shapes(),
        |shapes| {
            if check(&shapes)? {
                completed.set(completed.get() + 1);
            }
            Ok(())
        },
    )
    .unwrap();
    assert!(completed.get() > 100, "{} completed", completed.get());
}
