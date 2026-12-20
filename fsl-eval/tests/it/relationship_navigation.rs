// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1034 / TC-1041 (FR-364): `r.role` over a relationship end
//! evaluated through the checked-expression entry against an observation's
//! relationship extents and population manifest, with `resolve` deciding
//! each missing target as present, dangling or undecidable.
//!
//! Plan (QSL-795): the checker already types `r.role` to a `Navigate` node,
//! but the evaluator refused it as `unknown_required_feature`. The evaluator
//! must instead charge `model.navigate`, read the extent (`complete`,
//! `targets`, `sources`), decide each target with `resolve` before charging
//! its `collection.visit` (so a missing target decides before the count
//! bound), and then bound, retain and return the multiplicity-determined
//! value. One test per TC-1034 row; each asserts the typed outcome, the
//! charged points in order, and the work and result units.

use crate::support::route;
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_eval::Evaluation;
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{
    BoundViolation, CollectionKind, CollectionType, EffectiveId, ObjectReference, Outcome, Refusal,
    SemanticStop, Stop, Value, ValueType,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::object_closure::ObjectClosure;
use filament_semantic_value::relationship_extent::{
    NavigationRelationship, PopulationEntry, PopulationEnumerator, RelationshipEnd,
    RelationshipExtent,
};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_forms::Expression;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, Multiplicity, ObjectTypeRecord, RelationshipDirection,
    RelationshipEnd as DeclaredEnd, RelationshipRecord,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{PopulationEnumerationFailure, RelationshipExtents};
use ix_trace_rs::trace;

fn key(node: &str) -> DeclarationKey {
    DeclarationKey::fixture(format!("ix://test/orders/{node}"))
}

fn composition() -> DeclarationKey {
    key("relationship/Sys-composition-Pump")
}

fn housing() -> DeclarationKey {
    key("relationship/Pump-housing-Tank")
}

fn holds() -> DeclarationKey {
    key("relationship/Sys-holds-Part")
}

/// The destination multiplicities of the two relationships: the variants of
/// fixture **orders** (`min`, `optional`, `bag`).
#[derive(Clone, Copy)]
struct Shape {
    /// The composition's Pump end: `{0,3}` by default.
    parts: (u64, u64),
    /// Whether the composition's two ends are `unique`.
    parts_unique: bool,
    /// The housing's Tank end: `{1,1}` by default.
    home: (u64, u64),
    /// Whether the housing's two ends are `unique`.
    home_unique: bool,
}

impl Shape {
    const BASE: Self = Self {
        parts: (0, 3),
        parts_unique: true,
        home: (1, 1),
        home_unique: true,
    };
}

fn mult(bounds: (u64, u64), unique: bool) -> Option<Multiplicity> {
    Some(Multiplicity {
        lower: bounds.0,
        upper: Some(bounds.1),
        ordered: false,
        unique,
    })
}

fn object_type(name: &str, supertypes: &[&str]) -> DomainPackageRecord {
    DomainPackageRecord::ObjectType(ObjectTypeRecord {
        key: key(name),
        interface_features: None,
        abstract_type: false,
        supertypes: supertypes.iter().copied().map(key).collect(),
    })
}

fn declared_end(
    object: &str,
    role: Option<&str>,
    multiplicity: Option<Multiplicity>,
) -> DeclaredEnd {
    DeclaredEnd {
        type_identity: key(object),
        role: role.map(str::to_owned),
        multiplicity,
    }
}

/// Fixture **orders**: `Sys` holds Pumps (`parts`), a Pump sits in a Tank
/// (`home`; `pump` from the Tank), `Part` is the supertype of Pump and Tank.
fn orders_package(shape: Shape) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let relationship =
        |relationship_key: DeclarationKey, source: DeclaredEnd, target: DeclaredEnd| {
            DomainPackageRecord::Relationship(RelationshipRecord::test_support(
                relationship_key,
                None,
                source,
                target,
                RelationshipDirection::Undirected,
                false,
            ))
        };
    let records = vec![
        object_type("Sys", &[]),
        object_type("Part", &[]),
        object_type("Pump", &["Part"]),
        object_type("Tank", &["Part"]),
        object_type("Valve", &[]),
        relationship(
            composition(),
            declared_end("Sys", Some("parts"), mult((0, 99), shape.parts_unique)),
            declared_end("Pump", None, mult(shape.parts, shape.parts_unique)),
        ),
        relationship(
            housing(),
            declared_end("Pump", Some("home"), mult((1, 1), shape.home_unique)),
            declared_end("Tank", Some("pump"), mult(shape.home, shape.home_unique)),
        ),
        relationship(
            holds(),
            declared_end("Sys", Some("holds"), mult((0, 99), true)),
            declared_end("Part", None, mult((0, 3), true)),
        ),
    ];
    let package = DomainPackage::new(DomainPackageRef::fixture("bundle.orders"), records);
    let identity = package.model_selection.identity.clone();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = {identity:?};\n\
         function Unit using v(): Boolean pure {{ true }}\n"
    );
    let selected = SelectedModels::fixture(
        "M",
        fsl_foundation::Span { start: 0, end: 1 },
        package,
        ModelNormalizationLimits::UNLIMITED,
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the model admits");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "tc-1034"),
        "unit.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        selected,
        vec![],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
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

/// The enumerator the model layer passes: the rows in order.
struct Rows(std::vec::IntoIter<PopulationEntry<DeclarationKey>>);

impl PopulationEnumerator<DeclarationKey> for Rows {
    type Error = PopulationEnumerationFailure;

    fn next_row(
        &mut self,
    ) -> Result<Option<PopulationEntry<DeclarationKey>>, PopulationEnumerationFailure> {
        Ok(self.0.next())
    }
}

type Link = (ObjectReference, ObjectReference);

/// One scenario: a checked orders package and the observation it navigates.
struct Orders {
    package: CheckedPackage,
    shape: Shape,
}

impl Orders {
    fn new(shape: Shape) -> Self {
        Self {
            package: orders_package(shape),
            shape,
        }
    }

    fn id(&self, name: &str) -> EffectiveId {
        self.package
            .checked()
            .scope()
            .types()
            .object_types()
            .find(|declared| declared.name() == format!("M::{name}"))
            .unwrap_or_else(|| panic!("M::{name} is declared"))
            .key()
    }

    fn at(&self, type_name: &str, object: &str) -> ObjectReference {
        crate::object_reference(
            crate::support::ids::universe_id([9]),
            self.id(type_name),
            crate::object_id(object),
        )
    }

    fn row(
        &self,
        population: &str,
        covered: &[&str],
        complete: bool,
    ) -> PopulationEntry<DeclarationKey> {
        PopulationEntry::try_new(
            key(population),
            covered.iter().map(|name| self.id(name)),
            complete,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("a nonempty population row")
    }

    /// The population `Q` holding every type, complete.
    fn q(&self) -> PopulationEntry<DeclarationKey> {
        self.row("Q", &["Sys", "Pump", "Tank"], true)
    }

    fn extent(
        relationship: DeclarationKey,
        complete: bool,
        instances: Vec<Link>,
    ) -> RelationshipExtent<DeclarationKey> {
        RelationshipExtent {
            relationship,
            complete,
            instances: instances
                .into_iter()
                .map(|(source, target)| {
                    filament_semantic_value::relationship_extent::RelationshipInstance {
                        source,
                        target,
                        positions: Default::default(),
                    }
                })
                .collect(),
        }
    }

    /// The model-layer observation: `held` objects (no fields), `extents`
    /// admitted without a closure check, and the populations `rows`.
    fn observe(
        &self,
        held: &[ObjectReference],
        extents: Vec<RelationshipExtent<DeclarationKey>>,
        rows: Vec<PopulationEntry<DeclarationKey>>,
    ) -> ObjectEnvironment {
        let types = self.package.checked().scope().types();
        let navigation = vec![
            NavigationRelationship {
                key: composition(),
                source: RelationshipEnd {
                    object_type: self.id("Sys"),
                    unique: self.shape.parts_unique,
                    ordered: false,
                    multi_valued: false,
                },
                target: RelationshipEnd {
                    object_type: self.id("Pump"),
                    unique: self.shape.parts_unique,
                    ordered: false,
                    multi_valued: false,
                },
            },
            NavigationRelationship {
                key: housing(),
                source: RelationshipEnd {
                    object_type: self.id("Pump"),
                    unique: self.shape.home_unique,
                    ordered: false,
                    multi_valued: false,
                },
                target: RelationshipEnd {
                    object_type: self.id("Tank"),
                    unique: self.shape.home_unique,
                    ordered: false,
                    multi_valued: false,
                },
            },
            NavigationRelationship {
                key: holds(),
                source: RelationshipEnd {
                    object_type: self.id("Sys"),
                    unique: true,
                    ordered: false,
                    multi_valued: false,
                },
                target: RelationshipEnd {
                    object_type: self.id("Part"),
                    unique: true,
                    ordered: false,
                    multi_valued: false,
                },
            },
        ];
        let limit = rows.len();
        let extents = RelationshipExtents::admit(
            types,
            navigation,
            extents,
            &mut Rows(rows.into_iter()),
            limit,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the extents admit");
        let closure = ObjectClosure::new(
            types,
            held.iter().cloned().map(|object| (object, vec![])),
            &[],
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("a closure of fieldless objects");
        ObjectEnvironment::new(closure).with_extents(extents)
    }

    /// The default observation: `s1`, `p1` to `p3` and `t1` held.
    fn held(&self) -> Vec<ObjectReference> {
        vec![
            self.at("Sys", "s1"),
            self.at("Sys", "s2"),
            self.at("Pump", "p1"),
            self.at("Pump", "p2"),
            self.at("Pump", "p3"),
            self.at("Tank", "t1"),
        ]
    }

    /// `receiver.role`, checked and evaluated under `limits`.
    fn navigate(
        &self,
        role: &str,
        receiver: &ObjectReference,
        objects: &ObjectEnvironment,
        bounds: &filament_exact::Bounds,
    ) -> Evaluation {
        self.try_navigate(role, receiver, objects, bounds)
            .expect("the evaluation does not fault")
    }

    fn try_navigate(
        &self,
        role: &str,
        receiver: &ObjectReference,
        objects: &ObjectEnvironment,
        bounds: &filament_exact::Bounds,
    ) -> Result<Evaluation, filament_eval::CallFailure> {
        let checked = self
            .package
            .checker_record()
            .check_expression(
                vec![(
                    "r".to_owned(),
                    ValueType::Reference(receiver.object_type().clone()),
                )],
                &Expression::field(Expression::name("r".to_owned()), role),
                None,
                CheckMode::Kernel,
                CheckingLimits::default(),
            )
            .unwrap_or_else(|refusal| panic!("r.{role} checks: {refusal:?}"));
        let mut ctx = route::root(bounds);
        self.package.evaluate(
            &checked,
            vec![Value::Reference(receiver.clone())],
            objects,
            &mut ctx,
        )
    }

    fn set_of_pumps(&self, bounds: (u64, u64), kind: CollectionKind, pumps: &[&str]) -> Shown {
        let element = ValueType::Reference(self.id("Pump"));
        let bound = filament_exact::CardinalityBound::new(bounds.0, bounds.1).expect("a bound");
        Shown(crate::admitted(
            CollectionType::new(kind, element, Some(bound)),
            pumps
                .iter()
                .map(|pump| Value::Reference(self.at("Pump", pump)))
                .collect(),
        ))
    }

    fn option_of_tank(&self, tank: Option<&str>) -> Shown {
        Shown(crate::admitted_option(
            ValueType::Reference(self.id("Tank")),
            tank.map(|tank| Value::Reference(self.at("Tank", tank))),
        ))
    }
}

/// A value compared by what it holds: `Value` has no equality and its `Debug`
/// names only its kind. Collections agree on their type and their elements in
/// order, options on their payload type and payload.
struct Shown(Value);

impl PartialEq for Shown {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Value::Collection(left), Value::Collection(right)) => {
                left.collection_type() == right.collection_type()
                    && crate::support::kernel::same_values(left.elements(), right.elements())
            }
            (Value::Option(left), Value::Option(right)) => {
                left.payload_type() == right.payload_type()
                    && match (left.payload(), right.payload()) {
                        (Some(left), Some(right)) => {
                            crate::support::kernel::same_value(left, right)
                        }
                        (left, right) => left.is_none() && right.is_none(),
                    }
            }
            (left, right) => crate::support::kernel::same_value(left, right),
        }
    }
}

impl std::fmt::Debug for Shown {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&crate::support::kernel::value_text(&self.0))
    }
}

fn completed(evaluation: Evaluation) -> Shown {
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => Shown(value),
        other => panic!("expected a completed value, got {other:?}"),
    }
}

/// A family refusal: its catalog code, cause and fields.
fn refusal(
    evaluation: Evaluation,
) -> (
    String,
    String,
    std::collections::BTreeMap<&'static str, String>,
) {
    match evaluation.outcome {
        FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) => {
            let code = cause.catalog_code();
            (
                code.code().to_owned(),
                code.cause().to_owned(),
                cause.catalog_fields().unwrap_or_default(),
            )
        }
        other => panic!("expected a family refusal, got {other:?}"),
    }
}

/// A kernel cardinality refusal: violation, collection kind, bound, count.
fn cardinality(evaluation: Evaluation) -> (BoundViolation, CollectionKind, (u64, u64), u64) {
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::CardinalityOutOfBound {
                violation,
                kind,
                bound,
                count,
            },
        )))) => (violation, kind, (bound.minimum(), bound.maximum()), count),
        other => panic!("expected a cardinality refusal, got {other:?}"),
    }
}

fn composition_links(orders: &Orders, pumps: &[&str]) -> Vec<Link> {
    pumps
        .iter()
        .map(|pump| (orders.at("Sys", "s1"), orders.at("Pump", pump)))
        .collect()
}

/// TC-1034 row 1: the set in reference-key order, and a cancelled handle stops
/// the navigation with its cause.
#[trace("TC-1034", "FR-364-AC-5", "FSpec-TC-197", "FSpec-FR-152-AC-7")]
#[test]
fn a_multi_valued_end_returns_the_set_and_stops_when_cancelled() {
    let orders = Orders::new(Shape::BASE);
    let objects = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            composition(),
            true,
            composition_links(&orders, &["p2", "p1"]),
        )],
        vec![orders.q()],
    );
    let s1 = orders.at("Sys", "s1");
    let expected = orders.set_of_pumps((0, 3), CollectionKind::Set, &["p1", "p2"]);

    let evaluation = orders.navigate("parts", &s1, &objects, &route::bounds());
    assert_eq!(completed(evaluation), expected);

    let cancelled = route::cancelled(filament_exact::CancelCause::Deadline);
    // Cancelled before admission: the call's cancellation, and no navigation.
    let result = orders.try_navigate("parts", &s1, &objects, &cancelled);
    assert!(
        matches!(
            result,
            Err(filament_eval::CallFailure::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        ),
        "a cancelled handle stops the navigation: {result:?}"
    );
}

/// TC-1034 row 3: above the maximum, after the bound and no retain.
#[trace("TC-1034", "FR-364-AC-6")]
#[test]
fn a_count_above_the_upper_bound_refuses_after_the_bound_charge_with_no_retain() {
    let orders = Orders::new(Shape::BASE);
    let mut held = orders.held();
    held.push(orders.at("Pump", "p4"));
    let objects = orders.observe(
        &held,
        vec![Orders::extent(
            composition(),
            true,
            composition_links(&orders, &["p1", "p2", "p3", "p4"]),
        )],
        vec![orders.q()],
    );
    let evaluation = orders.navigate("parts", &orders.at("Sys", "s1"), &objects, &route::bounds());
    assert_eq!(
        cardinality(evaluation),
        (BoundViolation::AboveMaximum, CollectionKind::Set, (0, 3), 4)
    );
}

/// TC-1034 row 4 (model-layer extent): the dangling `p4` refuses before the
/// bound, so no cardinality refusal, after three visits.
#[trace("TC-1034", "FR-364-AC-8")]
#[test]
fn a_dangling_target_refuses_before_the_count_bound_after_the_visits_before_it() {
    let orders = Orders::new(Shape::BASE);
    let objects = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            composition(),
            true,
            composition_links(&orders, &["p1", "p2", "p3", "p4"]),
        )],
        vec![orders.q()],
    );
    let evaluation = orders.navigate("parts", &orders.at("Sys", "s1"), &objects, &route::bounds());
    let (code, cause, fields) = refusal(evaluation);
    assert_eq!(
        (code.as_str(), cause.as_str()),
        ("dangling_reference", "absent-target-in-complete-population")
    );
    assert_eq!(
        fields,
        std::collections::BTreeMap::from([
            ("reference", "p4".to_owned()),
            (
                "relationship",
                "ix://test/orders/relationship/Sys-composition-Pump".to_owned()
            ),
        ])
    );
}

/// TC-1034 row 5: a single-valued end is the reference after one navigate.
#[trace("TC-1034", "FR-364-AC-7", "FSpec-TC-197", "FSpec-FR-152-AC-7")]
#[test]
fn a_single_valued_end_returns_its_reference_after_model_navigate_alone() {
    let orders = Orders::new(Shape::BASE);
    let objects = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            housing(),
            true,
            vec![
                (orders.at("Pump", "p1"), orders.at("Tank", "t1")),
                (orders.at("Pump", "p2"), orders.at("Tank", "t1")),
            ],
        )],
        vec![orders.q()],
    );
    for pump in ["p1", "p2"] {
        let evaluation =
            orders.navigate("home", &orders.at("Pump", pump), &objects, &route::bounds());
        assert_eq!(
            completed(evaluation),
            Shown(Value::Reference(orders.at("Tank", "t1")))
        );
    }
}

/// TC-1034 row 6: the traversal from the target end reads `sources`; two
/// sources through `[1,1]` is above the maximum after one navigate.
#[trace("TC-1034", "FR-364-AC-6", "FR-364-AC-7")]
#[test]
fn a_traversal_from_the_target_end_reads_the_sources_of_the_extent() {
    let orders = Orders::new(Shape::BASE);
    let t1 = orders.at("Tank", "t1");
    let both = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            housing(),
            true,
            vec![
                (orders.at("Pump", "p1"), t1.clone()),
                (orders.at("Pump", "p2"), t1.clone()),
            ],
        )],
        vec![orders.q()],
    );
    let evaluation = orders.navigate("pump", &t1, &both, &route::bounds());
    assert_eq!(
        cardinality(evaluation),
        (BoundViolation::AboveMaximum, CollectionKind::Set, (1, 1), 2)
    );

    let one = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            housing(),
            true,
            vec![(orders.at("Pump", "p1"), t1.clone())],
        )],
        vec![orders.q()],
    );
    let evaluation = orders.navigate("pump", &t1, &one, &route::bounds());
    assert_eq!(
        completed(evaluation),
        Shown(Value::Reference(orders.at("Pump", "p1")))
    );
}

/// TC-1034 row 7: below the minimum, single-valued and multi-valued.
#[trace("TC-1034", "FR-364-AC-6", "FSpec-TC-197", "FSpec-FR-152-AC-10")]
#[test]
fn a_count_below_the_lower_bound_refuses_below_minimum_at_the_same_point() {
    let orders = Orders::new(Shape::BASE);
    // `p3` has no housing instance: an empty complete extent.
    let objects = orders.observe(
        &orders.held(),
        vec![Orders::extent(housing(), true, vec![])],
        vec![orders.q()],
    );
    let evaluation = orders.navigate("home", &orders.at("Pump", "p3"), &objects, &route::bounds());
    assert_eq!(
        cardinality(evaluation),
        (BoundViolation::BelowMinimum, CollectionKind::Set, (1, 1), 0)
    );

    let min = Orders::new(Shape {
        parts: (2, 3),
        ..Shape::BASE
    });
    let objects = min.observe(
        &min.held(),
        vec![Orders::extent(
            composition(),
            true,
            composition_links(&min, &["p1"]),
        )],
        vec![min.q()],
    );
    let evaluation = min.navigate("parts", &min.at("Sys", "s1"), &objects, &route::bounds());
    assert_eq!(
        cardinality(evaluation),
        (BoundViolation::BelowMinimum, CollectionKind::Set, (2, 3), 1)
    );
}

/// TC-1034 row 8: an optional end is `none` for no instance, the present
/// option for one.
#[trace("TC-1034", "FR-364-AC-7", "FSpec-TC-197", "FSpec-FR-152-AC-7")]
#[test]
fn an_optional_end_is_none_for_no_instance_and_the_present_option_for_one() {
    let orders = Orders::new(Shape {
        home: (0, 1),
        ..Shape::BASE
    });
    let objects = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            housing(),
            true,
            vec![(orders.at("Pump", "p1"), orders.at("Tank", "t1"))],
        )],
        vec![orders.q()],
    );
    let evaluation = orders.navigate("home", &orders.at("Pump", "p3"), &objects, &route::bounds());
    assert_eq!(completed(evaluation), orders.option_of_tank(None));

    let evaluation = orders.navigate("home", &orders.at("Pump", "p1"), &objects, &route::bounds());
    assert_eq!(completed(evaluation), orders.option_of_tank(Some("t1")));
}

/// TC-1034 row 9: an incomplete and an unlisted extent are incomplete after
/// one navigate; a complete empty extent is the empty collection and `none`.
#[trace("TC-1034", "FR-364-AC-9", "FSpec-TC-197", "FSpec-FR-152-AC-10")]
#[test]
fn an_incomplete_or_unlisted_extent_is_incomplete_scope_and_an_empty_one_is_empty() {
    let orders = Orders::new(Shape::BASE);
    let s1 = orders.at("Sys", "s1");
    let expected_fields = std::collections::BTreeMap::from([
        ("receiver", "s1".to_owned()),
        (
            "relationship",
            "ix://test/orders/relationship/Sys-composition-Pump".to_owned(),
        ),
    ]);

    let incomplete = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            composition(),
            false,
            composition_links(&orders, &["p1"]),
        )],
        vec![orders.q()],
    );
    let unlisted = orders.observe(&orders.held(), vec![], vec![orders.q()]);
    for objects in [&incomplete, &unlisted] {
        let evaluation = orders.navigate("parts", &s1, objects, &route::bounds());
        let (code, cause, fields) = refusal(evaluation);
        assert_eq!(
            (code.as_str(), cause.as_str()),
            ("incomplete_population", "incomplete-scope")
        );
        assert_eq!(fields, expected_fields);
    }

    let empty = orders.observe(
        &orders.held(),
        vec![Orders::extent(composition(), true, vec![])],
        vec![orders.q()],
    );
    let evaluation = orders.navigate("parts", &orders.at("Sys", "s2"), &empty, &route::bounds());
    assert_eq!(
        completed(evaluation),
        orders.set_of_pumps((0, 3), CollectionKind::Set, &[])
    );

    let optional = Orders::new(Shape {
        home: (0, 1),
        ..Shape::BASE
    });
    let empty = optional.observe(
        &optional.held(),
        vec![Orders::extent(housing(), true, vec![])],
        vec![optional.q()],
    );
    let evaluation =
        optional.navigate("home", &optional.at("Pump", "p3"), &empty, &route::bounds());
    assert_eq!(completed(evaluation), optional.option_of_tank(None));
}

/// TC-1034 row 10 / TC-1041 variant **spare**: a missing target a declared
/// population covering Pump does not hold complete is undecidable, so the
/// outcome is incomplete, not dangling, and never the cardinality refusal
/// the count (4 above 3) would give.
#[trace("TC-1034", "FR-364-AC-8", "FR-364-AC-12")]
#[test]
fn an_undecidable_target_is_incomplete_scope_before_the_count_bound() {
    let orders = Orders::new(Shape::BASE);
    let objects = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            composition(),
            true,
            composition_links(&orders, &["p1", "p2", "p3", "p9"]),
        )],
        vec![orders.q(), orders.row("Spare", &["Pump"], false)],
    );
    let evaluation = orders.navigate("parts", &orders.at("Sys", "s1"), &objects, &route::bounds());
    let (code, cause, fields) = refusal(evaluation);
    assert_eq!(
        (code.as_str(), cause.as_str()),
        ("incomplete_population", "incomplete-scope")
    );
    assert_eq!(
        fields,
        std::collections::BTreeMap::from([
            ("reference", "p9".to_owned()),
            (
                "relationship",
                "ix://test/orders/relationship/Sys-composition-Pump".to_owned()
            ),
        ])
    );
}

/// TC-1034 row 11: a non-unique end holding a target twice is the bag with
/// that target twice.
#[trace("TC-1034", "FR-364-AC-5", "FSpec-TC-197", "FSpec-FR-152-AC-7")]
#[test]
fn a_non_unique_end_returns_the_bag_with_a_repeated_target_twice() {
    let orders = Orders::new(Shape {
        parts_unique: false,
        ..Shape::BASE
    });
    let objects = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            composition(),
            true,
            composition_links(&orders, &["p1", "p1"]),
        )],
        vec![orders.q()],
    );
    let evaluation = orders.navigate("parts", &orders.at("Sys", "s1"), &objects, &route::bounds());
    assert_eq!(
        completed(evaluation),
        orders.set_of_pumps((0, 3), CollectionKind::Bag, &["p1", "p1"])
    );
}

/// TC-1034 row 13: a non-unique single-valued end refuses with the `Bag`
/// kind, counting a repeated instance once per instance, for `[1,1]` and
/// `[0,1]`, after one `model.navigate` and no other charge.
#[trace("TC-1034", "FR-364-AC-6")]
#[test]
fn a_non_unique_single_valued_end_refuses_with_the_bag_kind_counting_each_instance() {
    for bound in [(1, 1), (0, 1)] {
        let orders = Orders::new(Shape {
            home: bound,
            home_unique: false,
            ..Shape::BASE
        });
        let objects = orders.observe(
            &orders.held(),
            vec![Orders::extent(
                housing(),
                true,
                vec![
                    (orders.at("Pump", "p1"), orders.at("Tank", "t1")),
                    (orders.at("Pump", "p1"), orders.at("Tank", "t1")),
                ],
            )],
            vec![orders.q()],
        );
        let evaluation =
            orders.navigate("home", &orders.at("Pump", "p1"), &objects, &route::bounds());
        assert_eq!(
            cardinality(evaluation),
            (BoundViolation::AboveMaximum, CollectionKind::Bag, bound, 2)
        );
    }
}

/// TC-1034 row 12: two evaluations of one navigation give equal results and
/// charges, and leave the observation equal to a clone taken before.
#[trace("TC-1034", "FR-364-AC-4")]
#[test]
fn navigating_twice_gives_equal_results_and_leaves_the_observation_unchanged() {
    let orders = Orders::new(Shape::BASE);
    let objects = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            composition(),
            true,
            composition_links(&orders, &["p1", "p2"]),
        )],
        vec![orders.q()],
    );
    let before = objects.clone();
    let s1 = orders.at("Sys", "s1");
    let first = orders.navigate("parts", &s1, &objects, &route::bounds());
    let second = orders.navigate("parts", &s1, &objects, &route::bounds());
    assert_eq!(completed(first), completed(second));
    let types = orders.package.checked().scope().types();
    let extents = |environment: &ObjectEnvironment| {
        let held = environment.extents().expect("extents");
        (
            held.state(&composition()),
            held.targets(&composition(), &s1)
                .cloned()
                .collect::<Vec<_>>(),
            held.manifest(
                types,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("a manifest")
            .rows()
            .count(),
        )
    };
    assert_eq!(extents(&objects), extents(&before));
}

/// TC-1034 row 4 through a single-valued end: a dangling target refuses
/// `dangling_reference` after `model.navigate` alone, never a cardinality
/// refusal.
#[trace("TC-1034", "FR-364-AC-8")]
#[test]
fn a_dangling_target_through_a_single_valued_end_refuses_after_model_navigate_alone() {
    let orders = Orders::new(Shape::BASE);
    let objects = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            housing(),
            true,
            vec![(orders.at("Pump", "p1"), orders.at("Tank", "t9"))],
        )],
        vec![orders.q()],
    );
    let evaluation = orders.navigate("home", &orders.at("Pump", "p1"), &objects, &route::bounds());
    let (code, cause, fields) = refusal(evaluation);
    assert_eq!(
        (code.as_str(), cause.as_str()),
        ("dangling_reference", "absent-target-in-complete-population")
    );
    assert_eq!(fields["reference"], "t9");
}

/// TC-1041 row 15 (variants **spare** and **spare-tank**): of `p9` (Pump)
/// and `t9` (Tank) missing from one extent, the first in reference-key order
/// decides: undecidable gives `incomplete-scope`, dangling gives
/// `dangling_reference`, after `model.navigate` alone. Across the two
/// variants, which type is undecidable swaps, so both outcomes occur.
#[trace("TC-1041", "FR-364-AC-12")]
#[test]
fn the_first_missing_target_in_key_order_decides_between_dangling_and_undecidable() {
    let orders = Orders::new(Shape::BASE);
    let s1 = orders.at("Sys", "s1");
    let (p9, t9) = (orders.at("Pump", "p9"), orders.at("Tank", "t9"));
    let first = if p9 < t9 { &p9 } else { &t9 };
    let mut outcomes = Vec::new();
    for undecidable_type in ["Pump", "Tank"] {
        let objects = orders.observe(
            &orders.held(),
            vec![Orders::extent(
                holds(),
                true,
                vec![(s1.clone(), p9.clone()), (s1.clone(), t9.clone())],
            )],
            vec![orders.q(), orders.row("Spare", &[undecidable_type], false)],
        );
        let evaluation = orders.navigate("holds", &s1, &objects, &route::bounds());
        let (code, cause, fields) = refusal(evaluation);
        let first_is_undecidable = first.object_type() == &orders.id(undecidable_type);
        let expected = if first_is_undecidable {
            ("incomplete_population", "incomplete-scope")
        } else {
            ("dangling_reference", "absent-target-in-complete-population")
        };
        assert_eq!((code.as_str(), cause.as_str()), expected);
        assert_eq!(
            fields["reference"],
            first.object().as_str(),
            "the first missing target is the one retained"
        );
        outcomes.push(code);
    }
    assert_ne!(
        outcomes[0], outcomes[1],
        "both results occur across variants"
    );
}

/// A reference to `object` of `type_name` in `universe` (the fixture's one
/// universe is 9).
fn in_universe(orders: &Orders, universe: u8, type_name: &str, object: &str) -> ObjectReference {
    crate::object_reference(
        crate::support::ids::universe_id([universe]),
        orders.id(type_name),
        crate::object_id(object),
    )
}

/// FR-364 "The read contract" (reference equality is the whole reference
/// key, never the object identity alone): the extent links `s1` to `p1` of
/// universe 7, while the observation holds only `p1` of universe 9, the same
/// object identity text. Navigation follows the whole key, so the held `p1`
/// is not substituted: the target is dangling. A receiver `s1` of universe 7
/// is a different receiver from `s1` of universe 9 and has no link.
#[trace("TC-1034", "FR-364-AC-3", "FSpec-TC-188", "FSpec-FR-143-AC-11")]
#[test]
fn navigation_follows_the_whole_reference_key_never_the_object_identity_alone() {
    let orders = Orders::new(Shape::BASE);
    let s1 = orders.at("Sys", "s1");
    let foreign_p1 = in_universe(&orders, 7, "Pump", "p1");
    let objects = orders.observe(
        &orders.held(),
        vec![Orders::extent(
            composition(),
            true,
            vec![(s1.clone(), foreign_p1)],
        )],
        vec![orders.q()],
    );
    let evaluation = orders.navigate("parts", &s1, &objects, &route::bounds());
    let (code, cause, fields) = refusal(evaluation);
    assert_eq!(
        (code.as_str(), cause.as_str()),
        ("dangling_reference", "absent-target-in-complete-population")
    );
    assert_eq!(fields["reference"], "p1");

    let other_s1 = in_universe(&orders, 7, "Sys", "s1");
    let mut held = orders.held();
    held.push(other_s1.clone());
    let objects = orders.observe(
        &held,
        vec![Orders::extent(
            composition(),
            true,
            vec![(s1.clone(), orders.at("Pump", "p1"))],
        )],
        vec![orders.q()],
    );
    let evaluation = orders.navigate("parts", &other_s1, &objects, &route::bounds());
    assert_eq!(
        completed(evaluation),
        orders.set_of_pumps((0, 3), CollectionKind::Set, &[])
    );
}

/// FR-364 "One bundle binds the manifest, the observation and the type
/// environment": a missing target is classified by this observation's own
/// closure and manifest alone. `p4` is held by another observation, which
/// never makes it present here: it is dangling when this manifest closes
/// every covering population, and undecidable when one is incomplete.
#[trace("TC-1041", "FR-364-AC-11")]
#[test]
fn a_target_held_only_by_another_observation_is_never_found() {
    let orders = Orders::new(Shape::BASE);
    let s1 = orders.at("Sys", "s1");
    let p4 = orders.at("Pump", "p4");
    let link = vec![Orders::extent(
        composition(),
        true,
        vec![(s1.clone(), p4.clone())],
    )];
    let mut other_held = orders.held();
    other_held.push(p4);
    let _other = orders.observe(&other_held, vec![], vec![orders.q()]);

    let closed = orders.observe(&orders.held(), link.clone(), vec![orders.q()]);
    let evaluation = orders.navigate("parts", &s1, &closed, &route::bounds());
    let (code, cause, fields) = refusal(evaluation);
    assert_eq!(
        (code.as_str(), cause.as_str()),
        ("dangling_reference", "absent-target-in-complete-population")
    );
    assert_eq!(fields["reference"], "p4");

    let open = orders.observe(
        &orders.held(),
        link,
        vec![orders.q(), orders.row("Spare", &["Pump"], false)],
    );
    let evaluation = orders.navigate("parts", &s1, &open, &route::bounds());
    let (code, cause, _) = refusal(evaluation);
    assert_eq!(
        (code.as_str(), cause.as_str()),
        ("incomplete_population", "incomplete-scope")
    );
}
