// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1040 step 9 (FR-107-AC-17): a selection on the result of a relationship
//! navigation is located at the referenced object's declared identity with the
//! `member` step alone, and the navigation records no entry.
//!
//! The model is the TC-1033 `orders` shape: `Pump` and `Tank` joined by the
//! one-to-one `home`/`pump` relationship, with `Tank.level` an `Int[0, 100]`.

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::{EffectiveId, FieldValue, Integer, Presence, Value};
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::object_closure::ObjectClosure;
use filament_semantic_value::relationship_extent::{
    NavigationRelationship, PopulationEntry, PopulationEnumerator, RelationshipEnd as ExtentEnd,
    RelationshipExtent,
};
use filament_semantic_value::value_path::{
    ObservationIdentity, RuntimeValuePath, ValuePathStep, ValuePathSubject,
};
use fsl_eval::execution::{
    CallLimits, EntrySelection, Interpreter, PrepareLimits, SuppliedBackend,
};
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, FieldMemberRecord, Multiplicity, ObjectTypeRecord,
    RelationshipDirection, RelationshipEnd, RelationshipRecord, ScalarTypeRecord,
    ScalarValueDomain, ValueTypeRef,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    AdmittedObservations, DocumentRef, Observation, PopulationEnumerationFailure,
    RelationshipExtents, SelfKind,
};
use ix_trace_rs::trace;

fn key(node: &str) -> DeclarationKey {
    DeclarationKey::fixture(format!("ix://test/orders/{node}"))
}

fn housing() -> DeclarationKey {
    key("relationship/Pump-housing-Tank")
}

fn one() -> Multiplicity {
    Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    }
}

fn object_type(name: &str) -> DomainPackageRecord {
    DomainPackageRecord::ObjectType(ObjectTypeRecord {
        key: key(name),
        interface_features: None,
        abstract_type: false,
        supertypes: Vec::new(),
    })
}

fn orders_package() -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let end = |object: &str, role: &str| RelationshipEnd {
        type_identity: key(object),
        role: Some(role.to_owned()),
        multiplicity: Some(one()),
    };
    let records = vec![
        object_type("Pump"),
        object_type("Tank"),
        DomainPackageRecord::ScalarType(ScalarTypeRecord {
            key: key("Level"),
            domain: ScalarValueDomain::Integer {
                lower: 0,
                upper: 100,
            },
        }),
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: key("Tank/level"),
            owner: key("Tank"),
            value_type: ValueTypeRef::Package(key("Level")),
            multiplicity: one(),
            presence: Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
        }),
        DomainPackageRecord::Relationship(RelationshipRecord::test_support(
            housing(),
            None,
            end("Pump", "home"),
            end("Tank", "pump"),
            RelationshipDirection::Undirected,
            false,
        )),
    ];
    let package = DomainPackage::new(DomainPackageRef::fixture("bundle.orders"), records);
    let identity = package.model_selection.identity.clone();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = {identity:?};\n\
         invariant TankLevel using v on M::Pump at current {{ self.home.level < 50 }}\n"
    );
    let selected = SelectedModels::fixture(
        "M",
        fsl_foundation::Span { start: 0, end: 1 },
        package,
        ModelNormalizationLimits::UNLIMITED,
        &crate::support::kernel::bounds(),
        &crate::support::kernel::storage(),
    )
    .expect("the model admits");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "tc-1040"),
        "unit.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = crate::support::kernel::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        selected,
        vec![],
    )
    .expect("the model assembles");
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the orders model checks"),
    )
}

struct Rows(std::vec::IntoIter<PopulationEntry<DeclarationKey>>);

impl PopulationEnumerator<DeclarationKey> for Rows {
    type Error = PopulationEnumerationFailure;

    fn next_row(
        &mut self,
    ) -> Result<Option<PopulationEntry<DeclarationKey>>, PopulationEnumerationFailure> {
        Ok(self.0.next())
    }
}

/// TC-1040 step 9: `self.home.level < 50` over the current snapshot `N`,
/// `self` `p1`, housed by `t1` at level 10.
#[trace("TC-1040", "FR-107-AC-17", "FR-294-AC-1")]
#[test]
fn a_selection_on_a_navigation_is_located_at_the_referenced_object() {
    let package = orders_package();
    let types = package.checked().scope().types();
    let id = |name: &str| -> EffectiveId {
        types
            .object_types()
            .find(|declared| declared.name() == format!("M::{name}"))
            .unwrap_or_else(|| panic!("M::{name} is declared"))
            .key()
    };
    let at = |name: &str, object: &str| {
        crate::support::kernel::object_reference(
            crate::support::ids::universe_id([9]),
            id(name),
            crate::support::kernel::object_id(object).unwrap(),
        )
    };
    let (p1, t1) = (at("Pump", "p1"), at("Tank", "t1"));
    let navigation = vec![NavigationRelationship {
        key: housing(),
        source: ExtentEnd {
            object_type: id("Pump"),
            unique: true,
            ordered: false,
            multi_valued: false,
        },
        target: ExtentEnd {
            object_type: id("Tank"),
            unique: true,
            ordered: false,
            multi_valued: false,
        },
    }];
    let rows = vec![PopulationEntry::try_new(
        key("Q"),
        [id("Pump"), id("Tank")],
        true,
        &crate::support::kernel::bounds(),
        &crate::support::kernel::storage(),
    )
    .unwrap()];
    let extents = RelationshipExtents::admit(
        types,
        navigation,
        vec![RelationshipExtent {
            relationship: housing(),
            complete: true,
            instances: vec![
                filament_semantic_value::relationship_extent::RelationshipInstance {
                    source: p1.clone(),
                    target: t1.clone(),
                    positions: Default::default(),
                },
            ],
        }],
        &mut Rows(rows.into_iter()),
        1,
        &crate::support::kernel::bounds(),
        &crate::support::kernel::storage(),
    )
    .expect("the extents admit");
    let closure = ObjectClosure::new(
        types,
        [
            (p1.clone(), vec![]),
            (
                t1.clone(),
                vec![(
                    "level",
                    FieldValue::Present(Value::Integer(Integer::from(10_i64))),
                )],
            ),
        ],
        &[],
        &crate::support::kernel::bounds(),
        &crate::support::kernel::storage(),
    )
    .expect("the objects close");
    let current = Observation {
        identity: DocumentRef {
            authority: "test".to_owned(),
            identity: "N".to_owned(),
        },
        environment: ObjectEnvironment::new(closure).with_extents(extents),
        populations: BTreeMap::new(),
        out_of_range: Vec::new(),
    };
    let observations = AdmittedObservations {
        usage: Default::default(),
        clause: package
            .checked()
            .state_clause("TankLevel")
            .expect("the clause is declared")
            .identity()
            .clone(),
        current: Some(current),
        pre: None,
        post: None,
        self_object: p1,
        self_population: None,
        value_origins: Default::default(),
        invocation: None,
        self_kind: SelfKind::Object,
        receiver_pre: None,
        receiver_post: None,
        parameters: Vec::new(),
        result: None,
        created: Vec::new(),
        deleted: Vec::new(),
    };
    let bounds = crate::support::route::bounds();
    let name = QualifiedName::unqualified("TankLevel", &bounds, &crate::support::kernel::storage())
        .expect("the clause name is admitted");
    let prepared = Interpreter
        .prepare_entries(
            &package,
            &[EntrySelection::clause(name.clone())],
            &PrepareLimits::default(),
            bounds.cancel(),
        )
        .expect("the interpreter prepares the clause");
    let evaluation = prepared
        .evaluate_clause(
            &name,
            &observations,
            &CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            &mut crate::support::route::root(&bounds),
            bounds.cancel(),
        )
        .expect("the clause evaluates");
    let receiver = evaluation
        .receiver_path()
        .expect("the receiver is reported");
    assert!(receiver.steps.is_empty());
    assert!(matches!(
        &receiver.subject,
        ValuePathSubject::Object(reference) if reference == &observations.self_object
    ));
    assert!(matches!(
        evaluation.evaluation.outcome,
        filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
            Value::Boolean(true)
        ))
    ));
    let reads: Vec<_> = evaluation.reads().iter().map(|read| &read.path).collect();
    assert_eq!(
        reads.len(),
        1,
        "one entry, self.home.level; self.home records none"
    );
    let actual = reads[0].as_ref().expect("the member read retains its path");
    let expected = RuntimeValuePath {
        observation: ObservationIdentity {
            authority: "test".to_owned(),
            identity: "N".to_owned(),
        },
        subject: ValuePathSubject::Object(t1),
        steps: vec![ValuePathStep::Member("level".to_owned())],
    };
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    assert!(
        fsl_foundation::runtime_value_path::runtime_value_path_equal(
            actual,
            &expected,
            &crate::support::kernel::bounds(),
            &crate::support::kernel::storage(),
            &mut owner,
        )
        .expect("fixture path comparison is funded")
    );
}
