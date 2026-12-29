// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-560: clause entries are translated when their checked expressions lie
//! in coverage; clauses with outside constructs are listed unsupported.

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;
use filament_checked::node::{NodeKind, Visit};
use filament_eval::ExecutionBackendChoice;
use filament_eval::{FamilyOutcome, FamilyResult, UnsupportedCause, UntranslatableConstruct};
use filament_exact::{
    Cancel, EffectiveId, FieldValue, Integer, NodeKey, ObjectId, ObjectReference, Outcome,
    PathSegment, Presence, SemanticStop, Stop, UniverseId, Value,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::object_closure::ObjectClosure;
use filament_semantic_value::relationship_extent::{
    NavigationRelationship, PopulationEntry, PopulationEnumerator, RelationshipEnd as ExtentEnd,
    RelationshipExtent, RelationshipInstance,
};
use fsl_eval::execution::{
    EntrySelection, ExecutionBackend, Interpreter, PrepareLimits, PreparedEntries,
};
use fsl_eval::value::S6aRewardEvaluator;
use fsl_eval::value::{
    evaluate_clause_with_session_limits, CheckedPackageEvaluation, ComparisonReport,
};
use fsl_jit::Jit;
use fsl_package::CheckedPackage;
use fsl_qualification::{
    run_parity_with_reference, ParityClauseCase, ParityInputs, ParityLimits, SourceFile,
};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, Extent, FieldMemberRecord, Multiplicity, ObjectTypeRecord,
    OperationMemberRecord, OperationParameterRecord, PopulationRecord, RelationshipDirection,
    RelationshipEnd, RelationshipRecord, ScalarTypeRecord, ScalarValueDomain, ValueTypeRef,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    AdmittedObservations, DocumentRef, Observation, PopulationEnumerationFailure,
    RelationshipExtents, SelfKind,
};
use ix_trace_rs::trace;
use std::sync::Arc;

fn key(node: &str) -> DeclarationKey {
    DeclarationKey::fixture(format!("ix://test/orders/{node}"))
}

fn housing() -> DeclarationKey {
    key("relationship/Pump-housing-Tank")
}

struct ExtentRows(std::vec::IntoIter<PopulationEntry<DeclarationKey>>);

impl PopulationEnumerator<DeclarationKey> for ExtentRows {
    type Error = PopulationEnumerationFailure;

    fn next_row(
        &mut self,
    ) -> Result<Option<PopulationEntry<DeclarationKey>>, PopulationEnumerationFailure> {
        Ok(self.0.next())
    }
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
    orders_package_with_clause("self.home.level < 50")
}

fn orders_package_with_clause(clause_body: &str) -> CheckedPackage {
    orders_package_with_clause_source(clause_body).0
}

fn orders_package_with_clause_source(clause_body: &str) -> (CheckedPackage, Vec<u8>) {
    orders_package_with_population_clause_source(clause_body, &["Pump"])
}

fn orders_package_with_population_clause_source(
    clause_body: &str,
    population_members: &[&str],
) -> (CheckedPackage, Vec<u8>) {
    orders_package_with_population_bound(clause_body, population_members, 1)
}

fn orders_package_with_population_bound(
    clause_body: &str,
    population_members: &[&str],
    population_bound: usize,
) -> (CheckedPackage, Vec<u8>) {
    orders_package_with_population_bound_and_functions(
        clause_body,
        population_members,
        population_bound,
        "",
    )
}

fn orders_package_with_population_bound_and_functions(
    clause_body: &str,
    population_members: &[&str],
    population_bound: usize,
    functions: &str,
) -> (CheckedPackage, Vec<u8>) {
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
                upper: 1_000,
            },
        }),
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: key("Pump/level"),
            owner: key("Pump"),
            value_type: ValueTypeRef::Package(key("Level")),
            multiplicity: one(),
            presence: Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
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
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: key("Tank/levels"),
            owner: key("Tank"),
            value_type: ValueTypeRef::Resolved(
                filament_exact::StorageBox::admitted(
                    filament_exact::ValueType::collection(
                        filament_exact::CollectionType::new(
                            filament_exact::CollectionKind::Sequence,
                            filament_exact::ValueType::Integer,
                            Some(filament_exact::CardinalityBound::new(0, 4).unwrap()),
                        ),
                        &crate::common::fixture_bounds(),
                        crate::common::fixture_storage(),
                    )
                    .unwrap(),
                    &crate::common::fixture_bounds(),
                    crate::common::fixture_storage(),
                )
                .unwrap(),
            ),
            multiplicity: one(),
            presence: Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 1,
        }),
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: key("Pump/levels"),
            owner: key("Pump"),
            value_type: ValueTypeRef::Resolved(
                filament_exact::StorageBox::admitted(
                    filament_exact::ValueType::collection(
                        filament_exact::CollectionType::new(
                            filament_exact::CollectionKind::Sequence,
                            filament_exact::ValueType::Integer,
                            Some(filament_exact::CardinalityBound::new(0, 4).unwrap()),
                        ),
                        &crate::common::fixture_bounds(),
                        crate::common::fixture_storage(),
                    )
                    .unwrap(),
                    &crate::common::fixture_bounds(),
                    crate::common::fixture_storage(),
                )
                .unwrap(),
            ),
            multiplicity: one(),
            presence: Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 1,
        }),
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: key("Pump/parent"),
            owner: key("Pump"),
            value_type: ValueTypeRef::Package(key("Pump")),
            multiplicity: one(),
            presence: Presence::Optional,
            subsets: Vec::new(),
            redefines: None,
            position: 2,
        }),
        DomainPackageRecord::Relationship(RelationshipRecord::test_support(
            housing(),
            None,
            end("Pump", "home"),
            end("Tank", "pump"),
            RelationshipDirection::Undirected,
            false,
        )),
        DomainPackageRecord::Population(PopulationRecord {
            key: key("pumps"),
            member_types: population_members
                .iter()
                .map(|member| key(member))
                .collect(),
            extent: Extent::Closed,
            symmetric: false,
        }),
    ];
    let package = DomainPackage::new(DomainPackageRef::fixture("bundle.orders"), records);
    let identity = package.model_selection.identity.clone();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"quire.value.complete/v1\";\n\
         model M = {identity:?};\n\
         {functions}\
         bound B on M::pumps [{population_bound}]\n\
         invariant TankLevel using v on M::Pump at current {{ {clause_body} }}\n"
    );
    let selected = SelectedModels::fixture(
        "M",
        fsl_foundation::Span { start: 0, end: 1 },
        package,
        ModelNormalizationLimits::UNLIMITED,
        crate::common::fixture_bounds(),
        crate::common::fixture_storage(),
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
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        selected,
        vec![],
        crate::common::fixture_bounds(),
        crate::common::fixture_storage(),
    )
    .expect("the model assembles");
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &S6aRewardEvaluator,
            )
            .expect("the orders model checks"),
    );
    (package, unit.into_bytes())
}

fn navigation_observations(package: &CheckedPackage) -> AdmittedObservations {
    navigation_observations_with_levels(package, &[0, 1, 2, 3], 0, 10, true)
}

fn navigation_observations_with_levels(
    package: &CheckedPackage,
    level_values: &[i64],
    receiver_level: i64,
    level: i64,
    with_home: bool,
) -> AdmittedObservations {
    navigation_observations_with_levels_and_parent(
        package,
        level_values,
        receiver_level,
        level,
        with_home,
        false,
    )
}

fn navigation_observations_with_levels_and_parent(
    package: &CheckedPackage,
    level_values: &[i64],
    receiver_level: i64,
    level: i64,
    with_home: bool,
    with_parent: bool,
) -> AdmittedObservations {
    let bounds = crate::common::bounds(crate::common::ROOMY);
    let graph = package.checker_record();
    let clause = graph
        .checked()
        .state_clause("TankLevel")
        .expect("the navigation clause is checked");
    let types = graph.scope().types();
    let object_type = |name: &str| {
        types
            .object_types()
            .find(|declared| declared.name() == format!("M::{name}"))
            .unwrap_or_else(|| panic!("M::{name} is declared"))
            .key()
    };
    let pump_type = object_type("Pump").clone();
    let tank_type = object_type("Tank").clone();
    let (pump, tank, parent, levels, pump_levels) = crate::common::with_ctx(&bounds, None, |ctx| {
        let root = NodeKey::construct(
            "test".to_owned(),
            vec![PathSegment::Text("navigation".to_owned())],
            9,
            ctx.bounds(),
            ctx.builder(),
        )?;
        let universe = UniverseId::construct(root, ctx.bounds(), ctx.builder())?;
        let reference = |object_type: &EffectiveId, name: &str| {
            ObjectReference::construct(
                universe.clone(),
                object_type.clone(),
                ObjectId::construct(name.to_owned(), ctx.bounds(), ctx.builder())?,
                ctx.bounds(),
                ctx.builder(),
            )
        };
        let levels = match filament_exact::form(
            &filament_exact::CollectionType::new(
                filament_exact::CollectionKind::Sequence,
                filament_exact::ValueType::Integer,
                Some(filament_exact::CardinalityBound::new(0, 4).unwrap()),
            ),
            level_values
                .iter()
                .copied()
                .map(|value| Value::Integer(Integer::from(value)))
                .collect(),
            ctx.bounds(),
            ctx.builder(),
        ) {
            Outcome::Completed(levels) => levels,
            outcome => panic!("the stored levels are admitted: {outcome:?}"),
        };
        let pump_levels = match filament_exact::form(
            &filament_exact::CollectionType::new(
                filament_exact::CollectionKind::Sequence,
                filament_exact::ValueType::Integer,
                Some(filament_exact::CardinalityBound::new(0, 4).unwrap()),
            ),
            level_values
                .iter()
                .copied()
                .map(|value| Value::Integer(Integer::from(value)))
                .collect(),
            ctx.bounds(),
            ctx.builder(),
        ) {
            Outcome::Completed(levels) => levels,
            outcome => panic!("the context levels are admitted: {outcome:?}"),
        };
        Ok::<_, filament_exact::Stop>((
            reference(&pump_type, "pump")?,
            reference(&tank_type, "tank")?,
            reference(&pump_type, "parent")?,
            levels,
            pump_levels,
        ))
    })
    .expect("navigation references are admitted");
    let navigation = vec![NavigationRelationship {
        key: housing(),
        source: ExtentEnd {
            object_type: pump_type.clone(),
            unique: true,
            ordered: false,
            multi_valued: false,
        },
        target: ExtentEnd {
            object_type: tank_type.clone(),
            unique: true,
            ordered: false,
            multi_valued: false,
        },
    }];
    let rows = vec![PopulationEntry::try_new(
        key("pumps"),
        [pump_type, tank_type],
        true,
        &bounds,
        crate::common::fixture_storage(),
    )
    .expect("the population row is admitted")];
    let extents = RelationshipExtents::admit(
        types,
        navigation,
        [RelationshipExtent {
            relationship: housing(),
            complete: true,
            instances: if with_home {
                vec![RelationshipInstance {
                    source: pump.clone(),
                    target: tank.clone(),
                    positions: Default::default(),
                }]
            } else {
                Vec::new()
            },
        }],
        &mut ExtentRows(rows.into_iter()),
        1,
        &bounds,
        crate::common::fixture_storage(),
    )
    .expect("relationship extents are admitted");
    let parent_levels = with_parent.then(|| {
        levels
            .checked_copy(&bounds, crate::common::fixture_storage())
            .expect("parent levels copy within the fixture budget")
    });
    let mut objects = vec![
        (
            pump.clone(),
            vec![
                (
                    "level",
                    FieldValue::Present(Value::Integer(Integer::from(receiver_level))),
                ),
                ("levels", FieldValue::Present(pump_levels)),
                (
                    "parent",
                    if with_parent {
                        FieldValue::Present(Value::Reference(parent.clone()))
                    } else {
                        FieldValue::Absent
                    },
                ),
            ],
        ),
        (
            tank.clone(),
            vec![
                (
                    "level",
                    FieldValue::Present(Value::Integer(Integer::from(level))),
                ),
                ("levels", FieldValue::Present(levels)),
            ],
        ),
    ];
    if with_parent {
        objects.push((
            parent.clone(),
            vec![
                (
                    "level",
                    FieldValue::Present(Value::Integer(Integer::from(0))),
                ),
                (
                    "levels",
                    FieldValue::Present(parent_levels.expect("parent levels were copied")),
                ),
                ("parent", FieldValue::Absent),
            ],
        ));
    }
    let closure = ObjectClosure::new(
        types,
        objects,
        &[],
        &bounds,
        crate::common::fixture_storage(),
    )
    .expect("the navigation objects are admitted");
    let clause_identity = fsl_foundation::node_wire::node_key_from_view(
        clause.identity().view(),
        &bounds,
        crate::common::fixture_storage(),
    )
    .expect("the clause identity is admitted");
    AdmittedObservations {
        usage: Default::default(),
        clause: clause_identity,
        current: Some(Observation {
            identity: DocumentRef {
                authority: "test".to_owned(),
                identity: "navigation".to_owned(),
            },
            environment: ObjectEnvironment::new(closure).with_extents(extents),
            populations: Default::default(),
            out_of_range: Vec::new(),
        }),
        pre: None,
        post: None,
        self_object: pump,
        self_population: None,
        invocation: None,
        self_kind: SelfKind::Object,
        receiver_pre: None,
        receiver_post: None,
        parameters: Vec::new(),
        value_origins: Default::default(),
        result: None,
        created: Vec::new(),
        deleted: Vec::new(),
    }
}

fn reach_package() -> (CheckedPackage, Vec<u8>) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let records = vec![
        object_type("Node"),
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: key("Node/next"),
            owner: key("Node"),
            value_type: ValueTypeRef::Package(key("Node")),
            multiplicity: one(),
            presence: Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
        }),
        DomainPackageRecord::Population(PopulationRecord {
            key: key("nodes"),
            member_types: vec![key("Node")],
            extent: Extent::Closed,
            symmetric: false,
        }),
        DomainPackageRecord::OperationMember(OperationMemberRecord {
            key: key("Node/reroute"),
            owner: key("Node"),
            parameters: vec![OperationParameterRecord {
                key: key("Node/reroute/target"),
                value_type: ValueTypeRef::Package(key("Node")),
                presence: filament_exact::Presence::Required,
                multiplicity: one(),
            }],
            result: None,
            effect: OperationEffect::default(),
            requires: Vec::new(),
            ensures: Vec::new(),
            has_body: false,
            redefines: None,
        }),
        DomainPackageRecord::Relationship(RelationshipRecord::test_support(
            key("relationship/Node-links"),
            None,
            RelationshipEnd {
                type_identity: key("Node"),
                role: Some("outgoing".to_owned()),
                multiplicity: Some(one()),
            },
            RelationshipEnd {
                type_identity: key("Node"),
                role: Some("incoming".to_owned()),
                multiplicity: Some(one()),
            },
            RelationshipDirection::Bidirectional,
            false,
        )),
    ];
    let model = DomainPackage::new(DomainPackageRef::fixture("bundle.reaches"), records);
    let identity = model.model_selection.identity.clone();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"quire.value.complete/v1\";\n\
         model M = {identity:?};\n\
         bound B on M::nodes [2]\n\
         function seqHighFailure using v(): Integer pure {{ 1 + 3 }}\n\
         invariant Reach using v on M::Node at current {{ reaches(self, self, next) }}\n\
         invariant ReachEnd using v on M::Node at current {{ reaches(self, self, outgoing) }}\n\
         invariant Seq using v on M::Node at current {{ size(seq(i in 0 .. 2: i)) = 3 }}\n\
         invariant SeqHighLimit using v on M::Node at current {{ size(seq(i in 0 .. 4: i)) = 0 }}\n\
         invariant SeqLowBeforeHigh using v on M::Node at current {{ size(seq(i in 4 .. seqHighFailure(): i)) = 0 }}\n\
         pre PreReach using v on M::Node::reroute {{ reaches(self, target, next) }}\n"
    )
    .into_bytes();
    let selected = SelectedModels::fixture(
        "M",
        fsl_foundation::Span { start: 0, end: 1 },
        model,
        ModelNormalizationLimits::UNLIMITED,
        crate::common::fixture_bounds(),
        crate::common::fixture_storage(),
    )
    .expect("the reachability model admits");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "qsl-1947-reaches"),
        "unit.native",
        &source,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the reachability unit");
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        selected,
        vec![],
        crate::common::fixture_bounds(),
        crate::common::fixture_storage(),
    )
    .expect("the reachability model assembles");
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &S6aRewardEvaluator,
            )
            .expect("the reachability clause checks"),
    );
    (package, source)
}

fn reach_observations(package: &CheckedPackage, cycle: bool) -> AdmittedObservations {
    let bounds = crate::common::bounds(crate::common::ROOMY);
    let graph = package.checker_record();
    let checked = graph.checked();
    let clause = checked
        .state_clause("Reach")
        .expect("the reachability clause is checked");
    let node_type = clause
        .context()
        .checked_copy(&bounds, crate::common::fixture_storage())
        .expect("the node type is admitted");
    let (first, second) = crate::common::with_ctx(&bounds, None, |ctx| {
        let root = NodeKey::construct(
            "test".to_owned(),
            vec![PathSegment::Text("reach".to_owned())],
            9,
            ctx.bounds(),
            ctx.builder(),
        )?;
        let universe = UniverseId::construct(root, ctx.bounds(), ctx.builder())?;
        let reference = |name: &str| {
            ObjectReference::construct(
                universe.clone(),
                node_type.clone(),
                ObjectId::construct(name.to_owned(), ctx.bounds(), ctx.builder())?,
                ctx.bounds(),
                ctx.builder(),
            )
        };
        Ok::<_, filament_exact::Stop>((reference("first")?, reference("second")?))
    })
    .expect("the object references are admitted");
    let second_target = if cycle { first.clone() } else { second.clone() };
    let types = graph.scope().types();
    let closure = ObjectClosure::new(
        types,
        [
            (
                first.clone(),
                vec![(
                    "next",
                    FieldValue::Present(Value::Reference(second.clone())),
                )],
            ),
            (
                second.clone(),
                vec![("next", FieldValue::Present(Value::Reference(second_target)))],
            ),
        ],
        &[],
        &bounds,
        crate::common::fixture_storage(),
    )
    .expect("the object graph is admitted");
    let clause_identity = fsl_foundation::node_wire::node_key_from_view(
        clause.identity().view(),
        &bounds,
        crate::common::fixture_storage(),
    )
    .expect("the clause identity is admitted");
    AdmittedObservations {
        usage: Default::default(),
        clause: clause_identity,
        current: Some(Observation {
            identity: DocumentRef {
                authority: "test".to_owned(),
                identity: if cycle { "cycle" } else { "chain" }.to_owned(),
            },
            environment: ObjectEnvironment::new(closure).with_population_sizes(
                [(
                    fsl_semantics::model::key::PopulationKey::from_declaration(&key("nodes")),
                    2,
                )]
                .into(),
            ),
            populations: Default::default(),
            out_of_range: Vec::new(),
        }),
        pre: None,
        post: None,
        self_object: first,
        self_population: None,
        invocation: None,
        self_kind: SelfKind::Object,
        receiver_pre: None,
        receiver_post: None,
        parameters: Vec::new(),
        value_origins: Default::default(),
        result: None,
        created: Vec::new(),
        deleted: Vec::new(),
    }
}

#[trace("FR-560-AC-7", "TC-1381")]
#[test]
fn a_covered_state_clause_is_compiled_and_matches_the_interpreter_evaluation() {
    compare_clause("true");
}

#[trace("FR-560-AC-7")]
#[test]
fn jit_returns_a_clause_report_from_its_single_execution() {
    let (package, _) = reach_package();
    let name = crate::common::name("Reach");
    let input = reach_observations(&package, true);
    let bounds = crate::common::bounds(crate::common::ROOMY);
    let prepared = Jit
        .prepare(
            &package,
            &[EntrySelection::clause(name.clone())],
            &PrepareLimits::default(),
            bounds.cancel(),
        )
        .expect("the JIT prepares the clause for projected evaluation");
    assert!(prepared.unsupported().is_empty());

    let prepared: &dyn PreparedEntries = &prepared;
    crate::common::with_ctx(&bounds, None, |ctx| {
        let actual = prepared
            .evaluate_clause(
                &name,
                &input,
                &fsl_eval::execution::CallLimits {
                    session: filament_eval::SessionLimits::default(),
                },
                ctx,
                bounds.cancel(),
            )
            .expect("the clause report returns");
        assert!(matches!(
            actual.evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
        ));
        assert!(actual.receiver_path().is_some());
    });
}

#[trace("FR-1054-AC-2")]
#[test]
fn four_workers_share_one_prepared_jit_with_independent_bindings_and_dispatches() {
    const WORKERS: usize = 4;

    fn assert_send_sync<T: Send + Sync>(_: &T) {}

    let (package, _) = reach_package();
    let clause = crate::common::name("Reach");
    let selection = [EntrySelection::clause(clause.clone())];
    let limits = PrepareLimits::default();
    let cancel = Cancel::new();
    let prepared = Jit
        .prepare(&package, &selection, &limits, &cancel)
        .expect("the JIT prepares the reachability clause");
    assert_send_sync(&prepared);
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );

    let interpreter = Interpreter
        .prepare(&package, &selection, &limits, &cancel)
        .expect("the interpreter prepares the reachability clause");
    let inputs = [false, true].map(|cycle| reach_observations(&package, cycle));
    let evaluate = |backend: &dyn PreparedEntries, input: &AdmittedObservations| {
        let bounds = crate::common::bounds(crate::common::ROOMY);
        crate::common::with_ctx(&bounds, None, |ctx| {
            let evaluation = backend
                .evaluate(
                    &clause,
                    input,
                    &fsl_eval::execution::CallLimits {
                        session: filament_eval::SessionLimits::default(),
                    },
                    ctx,
                    bounds.cancel(),
                )
                .expect("the prepared clause evaluates");
            assert!(evaluation.stop.is_none());
            assert!(evaluation.losses.is_empty());
            let FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) =
                evaluation.outcome
            else {
                panic!("expected a Boolean outcome, got {:?}", evaluation.outcome);
            };
            let dispatches = ctx.begin_dispatch().expect("the context is active") - 1;
            assert!(dispatches > 0);
            (value, dispatches)
        })
    };
    let expected = inputs
        .each_ref()
        .map(|input| evaluate(&interpreter, input).0);
    let serial = inputs.each_ref().map(|input| evaluate(&prepared, input));
    assert_eq!(expected, [false, true]);
    assert_eq!(serial.map(|(value, _)| value), expected);

    let start = std::sync::Barrier::new(WORKERS);
    std::thread::scope(|scope| {
        let (prepared, evaluate, inputs, start) = (&prepared, &evaluate, &inputs, &start);
        for worker in 0..WORKERS {
            scope.spawn(move || {
                start.wait();
                for offset in 0..inputs.len() {
                    let index = (worker + offset) % inputs.len();
                    assert_eq!(
                        evaluate(prepared, &inputs[index]),
                        serial[index],
                        "worker {worker}, fixture {index}"
                    );
                }
            });
        }
    });
}

#[trace("TC-1381", "FR-560-AC-1", "FR-560-AC-5")]
#[test]
fn reaches_and_seq_match_the_interpreter_on_cycles_and_a_sequence() {
    let (package, source) = reach_package();
    let package = Arc::new(package);
    let cases = [("cycle", true), ("chain", false)];
    let mut observations = Vec::new();
    for (id, expected) in cases {
        let input = reach_observations(&package, expected);
        let evaluation =
            crate::common::with_ctx(&crate::common::bounds(crate::common::ROOMY), None, |ctx| {
                package.evaluate_clause(&crate::common::name("Reach"), &input, ctx)
            })
            .expect("the interpreter evaluates the reaches clause");
        assert!(matches!(
            evaluation.evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value)))
                if value == expected
        ));
        observations.push((id, input));
    }

    let corpus = tempfile::tempdir().expect("a parity corpus directory");
    std::fs::write(corpus.path().join("complete-v1.json"), br#"{"vectors":[]}"#)
        .expect("the empty corpus writes");
    let mut inputs = ParityInputs::new(corpus.path());
    inputs.count = 0;
    for (id, observations) in observations {
        inputs.clauses.push(ParityClauseCase {
            id: id.to_owned(),
            source: source.clone(),
            source_files: vec![SourceFile {
                path: "unit.native".to_owned(),
                bytes: source.clone(),
            }],
            package: Arc::clone(&package),
            clause: "Reach".to_owned(),
            observations: Arc::new(observations),
        });
    }
    let mut sequence_observations = reach_observations(&package, true);
    let sequence_clause = package
        .checker_record()
        .checked()
        .state_clause("Seq")
        .expect("the sequence clause is checked");
    sequence_observations.clause = fsl_foundation::node_wire::node_key_from_view(
        sequence_clause.identity().view(),
        &crate::common::bounds(crate::common::ROOMY),
        crate::common::fixture_storage(),
    )
    .expect("the sequence clause identity is admitted");
    inputs.clauses.push(ParityClauseCase {
        id: "seq-in-invariant".to_owned(),
        source: source.clone(),
        source_files: vec![SourceFile {
            path: "unit.native".to_owned(),
            bytes: source.clone(),
        }],
        package: Arc::clone(&package),
        clause: "Seq".to_owned(),
        observations: Arc::new(sequence_observations),
    });
    let jit = Jit;
    let backends = [(
        ExecutionBackendChoice::Jit,
        &jit as &dyn fsl_eval::execution::SuppliedBackend,
        Some(fsl_jit::coverage()),
    )];
    let report = run_parity_with_reference(
        &Interpreter,
        &backends,
        &inputs,
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("the reaches parity cases run");
    assert_eq!(report.exit_code(), 0, "{:#?}", report.backends[0].findings);
    assert_eq!(report.backends[0].compared, 3);
    assert!(report.backends[0].unsupported.is_empty());
    assert!(report.backends[0].findings.is_empty());
}

#[trace("FR-560-AC-5", "FR-295-AC-2", "TC-780")]
#[test]
fn seq_checks_bounds_at_the_source_child_in_order() {
    let (package, _) = reach_package();
    let package = Arc::new(package);
    let prepared = Jit
        .prepare(
            &package,
            &[
                EntrySelection::clause(crate::common::name("SeqHighLimit")),
                EntrySelection::clause(crate::common::name("SeqLowBeforeHigh")),
            ],
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("the sequence clauses prepare");
    let mut limits = crate::common::ROOMY;
    limits.integer_bits = 2;
    let bounds = crate::common::bounds(limits);

    for (clause_name, offending_bound) in [("SeqHighLimit", "high"), ("SeqLowBeforeHigh", "low")] {
        let mut input = reach_observations(&package, true);
        let clause = package
            .checker_record()
            .checked()
            .state_clause(clause_name)
            .expect("the sequence clause is checked");
        input.clause = fsl_foundation::node_wire::node_key_from_view(
            clause.identity().view(),
            &bounds,
            crate::common::fixture_storage(),
        )
        .expect("the sequence clause identity is admitted");

        let mut pending = vec![clause.body().root()];
        let (seq_location, low_kind, low_location, high_kind, high_location) = loop {
            let node = pending.pop().expect("the clause contains seq");
            if let NodeKind::Seq { low, high, .. } = node.kind() {
                let low_node = node.at(*low);
                let high_node = node.at(*high);
                break (
                    node.location().clone(),
                    format!("{:?}", low_node.kind()),
                    low_node.location().clone(),
                    format!("{:?}", high_node.kind()),
                    high_node.location().clone(),
                );
            }
            pending.extend(node.children());
        };
        let expected_location = match offending_bound {
            "low" => low_location.clone(),
            _ => high_location.clone(),
        };
        let expected = crate::common::with_ctx(&bounds, None, |ctx| {
            package.evaluate_clause(&crate::common::name(clause_name), &input, ctx)
        })
        .expect("the interpreter returns the bounded sequence stop");
        let actual = crate::common::with_ctx(&bounds, None, |ctx| {
            prepared.evaluate(
                &crate::common::name(clause_name),
                &input,
                &fsl_eval::execution::CallLimits {
                    session: filament_eval::SessionLimits::default(),
                },
                ctx,
                bounds.cancel(),
            )
        })
        .expect("the JIT returns the bounded sequence stop");
        let (
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
                limit: expected_limit,
                bound: expected_bound,
                needed: expected_needed,
            })),
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
                limit: actual_limit,
                bound: actual_bound,
                needed: actual_needed,
            })),
        ) = (&expected.evaluation.outcome, &actual.outcome)
        else {
            panic!(
                "both backends return the same deterministic integer-bit limit: interpreter {:?}, JIT {:?}",
                expected.evaluation.outcome, actual.outcome
            );
        };
        assert_eq!(expected_limit, actual_limit);
        assert_eq!(expected_bound, actual_bound);
        assert_eq!(expected_needed, actual_needed);
        assert_eq!(
            actual.location,
            expected.evaluation.location,
            "{clause_name}: Seq location {seq_location:?}; low kind/location {low_kind}/{low_location:?}; high kind/location {high_kind}/{high_location:?}; interpreter outcome/location {:?}/{:?}; JIT outcome/location {:?}/{:?}",
            expected.evaluation.outcome,
            expected.evaluation.location,
            actual.outcome,
            actual.location,
        );
        assert_eq!(actual.location.as_ref(), Some(&expected_location));
    }
}

#[trace("FR-560-AC-5", "FR-107-AC-3", "TC-466")]
#[test]
fn pre_reaches_uses_pre_environment_and_preserves_population_bound_refusal() {
    let (package, _) = reach_package();
    let package = Arc::new(package);
    let selection = EntrySelection::clause(crate::common::name("PreReach"));
    let prepared = Jit
        .prepare(
            &package,
            std::slice::from_ref(&selection),
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("the field-edge precondition prepares");
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );

    let bounds = crate::common::bounds(crate::common::ROOMY);
    for (cycle, expected) in [(false, false), (true, true)] {
        let mut input = reach_observations(&package, cycle);
        let pre = input
            .current
            .take()
            .expect("the fixture has its pre snapshot");
        input.pre = Some(pre);
        input.clause = crate::common::with_ctx(&bounds, None, |ctx| {
            let clause = package
                .checker_record()
                .checked()
                .state_clause("PreReach")
                .expect("the precondition is checked");
            fsl_foundation::node_wire::node_key_from_view(
                clause.identity().view(),
                ctx.bounds(),
                ctx.builder(),
            )
        })
        .expect("the precondition identity is admitted");
        input.parameters = vec![(
            "target".to_owned(),
            Value::Reference(input.self_object.clone()),
        )];

        let expected_evaluation = crate::common::with_ctx(&bounds, None, |ctx| {
            package.evaluate_clause(&crate::common::name("PreReach"), &input, ctx)
        })
        .expect("the interpreter evaluates the precondition");
        assert!(matches!(
            expected_evaluation.evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) if value == expected
        ));
        let actual = crate::common::with_ctx(&bounds, None, |ctx| {
            prepared.evaluate(
                &crate::common::name("PreReach"),
                &input,
                &fsl_eval::execution::CallLimits {
                    session: filament_eval::SessionLimits::default(),
                },
                ctx,
                bounds.cancel(),
            )
        })
        .expect("the JIT evaluates the precondition");
        assert!(matches!(
            actual.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) if value == expected
        ));
    }

    let mut over_bound = reach_observations(&package, true);
    let pre = over_bound
        .current
        .take()
        .expect("the fixture has its pre snapshot");
    let population = fsl_semantics::model::key::PopulationKey::from_declaration(&key("nodes"));
    over_bound.pre = Some(Observation {
        environment: pre
            .environment
            .with_population_sizes([(population, 3)].into()),
        ..pre
    });
    over_bound.clause = crate::common::with_ctx(&bounds, None, |ctx| {
        let clause = package
            .checker_record()
            .checked()
            .state_clause("PreReach")
            .expect("the precondition is checked");
        fsl_foundation::node_wire::node_key_from_view(
            clause.identity().view(),
            ctx.bounds(),
            ctx.builder(),
        )
    })
    .expect("the precondition identity is admitted");
    over_bound.parameters = vec![(
        "target".to_owned(),
        Value::Reference(over_bound.self_object.clone()),
    )];
    let expected = crate::common::with_ctx(&bounds, None, |ctx| {
        package.evaluate_clause(&crate::common::name("PreReach"), &over_bound, ctx)
    })
    .expect("the interpreter returns the authored bound refusal");
    let actual = crate::common::with_ctx(&bounds, None, |ctx| {
        prepared.evaluate(
            &crate::common::name("PreReach"),
            &over_bound,
            &fsl_eval::execution::CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            ctx,
            bounds.cancel(),
        )
    })
    .expect("the JIT preserves the authored bound refusal");
    match (&expected.evaluation.outcome, &actual.outcome) {
        (
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                expected,
            )))),
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                actual,
            )))),
        ) => {
            assert_eq!(actual, expected);
        }
        (expected, actual) => panic!("expected matching refusal, got {expected:?} and {actual:?}"),
    }
    assert_eq!(actual.peak_live_occurrences, 0);

    // Authored population preflight precedes root-frame admission. Even when
    // no live occurrences are available, the interpreter and JIT report the
    // population refusal, and neither counts a root frame as live.
    let no_live_occurrences = filament_eval::SessionLimits {
        live_occurrences: 0,
        ..filament_eval::SessionLimits::default()
    };
    let expected_zero_live = crate::common::with_ctx(&bounds, None, |ctx| {
        evaluate_clause_with_session_limits(
            &package,
            &crate::common::name("PreReach"),
            &over_bound,
            no_live_occurrences,
            ctx,
        )
    })
    .expect("the interpreter reports the population refusal before root admission");
    let actual_zero_live = crate::common::with_ctx(&bounds, None, |ctx| {
        prepared.evaluate(
            &crate::common::name("PreReach"),
            &over_bound,
            &fsl_eval::execution::CallLimits {
                session: no_live_occurrences,
            },
            ctx,
            bounds.cancel(),
        )
    })
    .expect("the JIT reports the population refusal before root admission");
    match (
        &actual_zero_live.outcome,
        &expected_zero_live.evaluation.outcome,
    ) {
        (
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                actual,
            )))),
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                expected,
            )))),
        ) => assert_eq!(actual, expected),
        (actual, expected) => {
            panic!("expected matching population refusal, got {actual:?} and {expected:?}")
        }
    }
    assert_eq!(actual_zero_live.peak_live_occurrences, 0);
    assert_eq!(
        actual_zero_live.peak_live_occurrences,
        expected_zero_live.evaluation.peak_live_occurrences
    );

    // Clause argument binding has precedence over the authored population
    // bound preflight. With no value occurrences admitted, copying `target`
    // fails at parameter 1 before either evaluator can report the population
    // refusal.
    let zero_value_occurrences = filament_exact::ValueLimits {
        value_occurrences: 0,
        ..crate::common::ROOMY
    };
    let binding_bounds = crate::common::bounds(zero_value_occurrences);
    let expected = crate::common::with_ctx(&binding_bounds, None, |ctx| {
        package.evaluate_clause(&crate::common::name("PreReach"), &over_bound, ctx)
    });
    assert!(matches!(
        expected,
        Err(filament_eval::CallFailure::Storage { parameter: 1, .. })
    ));
    let actual = crate::common::with_ctx(&binding_bounds, None, |ctx| {
        prepared.evaluate(
            &crate::common::name("PreReach"),
            &over_bound,
            &fsl_eval::execution::CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            ctx,
            binding_bounds.cancel(),
        )
    });
    assert!(
        matches!(
            actual,
            Err(filament_eval::CallFailure::Storage { parameter: 1, .. })
        ),
        "JIT binding failure: {actual:?}"
    );
}

#[trace("FR-560-AC-1", "FR-560-AC-5", "TC-1381")]
#[test]
fn relationship_end_reaches_is_reported_as_an_unlisted_operation() {
    let (package, _) = reach_package();
    let selection = EntrySelection::clause(crate::common::name("ReachEnd"));
    let prepared = Jit
        .prepare(
            &package,
            std::slice::from_ref(&selection),
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("an unsupported relationship-end entry prepares as a listing");
    assert_eq!(prepared.unsupported().len(), 1);
    assert_eq!(prepared.unsupported()[0].0, selection);
    let UnsupportedCause::Untranslatable { construct, .. } = &prepared.unsupported()[0].1.cause
    else {
        panic!("relationship-end reaches is an unsupported operation");
    };
    assert!(matches!(construct, UntranslatableConstruct::Operation(_)));
    let observations = reach_observations(&package, true);
    let bounds = crate::common::bounds(crate::common::ROOMY);
    let actual = crate::common::with_ctx(&bounds, None, |ctx| {
        prepared.evaluate_clause(
            &crate::common::name("ReachEnd"),
            &observations,
            &fsl_eval::execution::CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            ctx,
            bounds.cancel(),
        )
    });
    assert!(
        matches!(
            &actual,
            Err(filament_eval::CallFailure::Unsupported(reason))
                if reason == &prepared.unsupported()[0].1
        ),
        "the prepared clause call preserves its typed unsupported entry: {actual:?}"
    );
    assert!(fsl_jit::coverage().operations.iter().any(|operation| {
        operation.operator == fsl_eval::execution::CoverageOperator::Other("reaches".to_owned())
    }));
    assert!(!fsl_jit::coverage().operations.iter().any(|operation| {
        operation.operator
            == fsl_eval::execution::CoverageOperator::Other("reaches-relationship-end".to_owned())
    }));
}

#[trace("FR-560-AC-7", "TC-1381")]
#[test]
fn jit_complete_single_member_population_count() {
    compare_clause("count(pump in M::pumps where true) = 1");
}

#[trace("FR-563-AC-23", "FR-046-AC-6")]
#[test]
fn jit_named_all_instances_retains_population_completeness_refusal() {
    compare_population_clause("size(allInstances<M::Pump>(M::pumps)) = 1", false);
}

#[trace("FR-1077-AC-1")]
#[test]
fn jit_population_column_preserves_count_and_incomplete_outcome() {
    for (rows, complete) in [(0, true), (4097, true), (4097, false)] {
        compare_population_rows(
            &format!("size(allInstances<M::Pump>(M::pumps)) = {rows}"),
            complete,
            rows,
        );
    }
}

fn compare_clause(body: &str) {
    compare_population_clause(body, true);
}

fn same_runtime_path(
    left: &filament_semantic_value::value_path::RuntimeValuePath,
    right: &filament_semantic_value::value_path::RuntimeValuePath,
) -> bool {
    let bounds = crate::common::bounds(crate::common::ROOMY);
    let mut output = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 1_000_000,
        },
    );
    matches!(
        fsl_foundation::runtime_value_path::runtime_value_path_equal(
            left,
            right,
            &bounds,
            crate::common::fixture_storage(),
            &mut output,
        ),
        Ok(true)
    )
}

fn comparison_matches(
    actual: &ComparisonReport,
    expected: &ComparisonReport,
    actual_result: bool,
) -> bool {
    actual.comparison == expected.comparison
        && crate::common::same_value(&actual.operands[0], &expected.operands[0])
        && crate::common::same_value(&actual.operands[1], &expected.operands[1])
        && actual_result == expected.result
}

fn stop_matches(
    actual: &fsl_eval::value::StopReport,
    expected: &fsl_eval::value::StopReport,
) -> bool {
    actual.quantifier == expected.quantifier
        && actual.index == expected.index
        && crate::common::same_value(&actual.element, &expected.element)
        && same_runtime_path(&actual.value_path, &expected.value_path)
}

fn derive_clause_basis(
    package: &CheckedPackage,
    clause: &fsl_foundation::QualifiedName,
    evaluation: &mut fsl_eval::value::ClauseEvaluation,
) -> (
    fsl_replay_base::proof_result::SettlementBasis,
    Option<fsl_replay_base::result::SeparatingWitnessRecord>,
) {
    let graph = package.checker_record();
    let checked = graph
        .checked()
        .state_clause(&clause.render_double_colon())
        .expect("the settled clause is checked");
    let bounds = crate::common::bounds(crate::common::ROOMY);
    fsl_replay_engine::model_check::derivation::derive_separating_witness(
        graph,
        checked,
        evaluation,
        &bounds,
        crate::common::fixture_storage(),
    )
    .expect("the clause report has a complete decision path")
    .expect("the clause report completed a Boolean")
    .into_parts()
}

fn assert_witness_records_match(
    actual: &fsl_replay_base::result::SeparatingWitnessRecord,
    expected: &fsl_replay_base::result::SeparatingWitnessRecord,
) {
    assert_eq!(actual.quantifier, expected.quantifier);
    assert_eq!(actual.deciding_comparison, expected.deciding_comparison);
    assert_eq!(actual.decision_path, expected.decision_path);
    assert_eq!(actual.index, expected.index);
    assert_eq!(
        actual.trace_position.is_some(),
        expected.trace_position.is_some()
    );
    assert!(
        same_runtime_path(&actual.value_path, &expected.value_path),
        "witness paths differ: JIT {:?}, interpreter {:?}",
        actual.value_path,
        expected.value_path
    );
    match (&actual.deciding_element, &expected.deciding_element) {
        (
            fsl_replay_base::result::DecidingElement::Value(actual),
            fsl_replay_base::result::DecidingElement::Value(expected),
        ) => {
            assert!(crate::common::same_value(actual, expected));
        }
        (
            fsl_replay_base::result::DecidingElement::Protocol(actual),
            fsl_replay_base::result::DecidingElement::Protocol(expected),
        ) => {
            assert_eq!(actual, expected);
        }
        pair => panic!("deciding element variants differ: {pair:?}"),
    }
    match (&actual.operands, &expected.operands) {
        (Some(actual), Some(expected)) => {
            assert!(crate::common::same_value(&actual[0], &expected[0]));
            assert!(crate::common::same_value(&actual[1], &expected[1]));
        }
        (None, None) => {}
        _ => panic!("comparison operand presence differs"),
    }
}

#[trace("FR-560-AC-7", "FR-265-AC-1", "FR-265-AC-2", "FR-265-AC-3")]
#[test]
fn jit_named_clause_settlement_bases_and_witnesses_match_interpreter() {
    let cases = [
        (
            "AllBelow",
            "let ys = ints(sequence[0, self.home.level, self.home.level]) in forall(n in ints(ys): n < 500)",
            fsl_replay_base::proof_result::SettlementBasis::DecisiveCounterexample,
        ),
        (
            "SomeAtLeast",
            "exists(n in ints(sequence[0, self.home.level, self.home.level]): n >= 500)",
            fsl_replay_base::proof_result::SettlementBasis::DecisiveWitness,
        ),
    ];
    for (name, body, decisive_basis) in cases {
        let package = orders_package_with_population_bound_and_functions(
            body,
            &["Pump", "Tank"],
            2,
            "function ints using v(xs: Sequence<Integer>[0, 4]): Sequence<Integer>[0, 4] pure { xs }\n",
        )
        .0;
        let clause = crate::common::name("TankLevel");
        let prepared = Jit
            .prepare(
                &package,
                &[EntrySelection::clause(clause.clone())],
                &PrepareLimits::default(),
                &Cancel::new(),
            )
            .expect("the named settlement fixture prepares");
        assert!(prepared.unsupported().is_empty(), "{name}");
        for (home_level, expected_basis, expected_result) in [
            (600, decisive_basis, name == "SomeAtLeast"),
            (
                400,
                fsl_replay_base::proof_result::SettlementBasis::ClosedScope,
                name == "AllBelow",
            ),
        ] {
            let observations =
                navigation_observations_with_levels(&package, &[0, 1], 0, home_level, true);
            let bounds = crate::common::bounds(crate::common::ROOMY);
            let mut expected = crate::common::with_ctx(&bounds, None, |ctx| {
                package.evaluate_clause(&clause, &observations, ctx)
            })
            .expect("the interpreter returns the complete clause report");
            let mut actual = crate::common::with_ctx(&bounds, None, |ctx| {
                prepared.evaluate_clause(
                    &clause,
                    &observations,
                    &fsl_eval::execution::CallLimits {
                        session: filament_eval::SessionLimits::default(),
                    },
                    ctx,
                    bounds.cancel(),
                )
            })
            .expect("the JIT returns the complete clause report");
            assert_eq!(actual.completed_boolean(), Some(expected_result), "{name}");
            assert_eq!(actual.completed_boolean(), expected.completed_boolean());
            let actual_derived = derive_clause_basis(&package, &clause, &mut actual);
            let expected_derived = derive_clause_basis(&package, &clause, &mut expected);
            assert_eq!(actual_derived.0, expected_basis, "{name} fixture basis");
            assert_eq!(actual_derived.0, expected_derived.0, "{name} basis parity");
            match (&actual_derived.1, &expected_derived.1) {
                (Some(actual), Some(expected)) => {
                    assert_witness_records_match(actual, expected);
                    assert!(actual.quantifier.is_some(), "{name} quantifier occurrence");
                    assert_eq!(actual.index, Some(1), "{name} source index");
                    assert!(actual.deciding_comparison.is_none(), "{name} stop basis");
                }
                (None, None) => assert_eq!(
                    expected_basis,
                    fsl_replay_base::proof_result::SettlementBasis::ClosedScope
                ),
                _ => panic!("{name} witness presence differs"),
            }
        }
    }

    let comparison =
        orders_package_with_population_bound("self.home.level = self.level", &["Pump", "Tank"], 2)
            .0;
    let clause = crate::common::name("TankLevel");
    let prepared = Jit
        .prepare(
            &comparison,
            &[EntrySelection::clause(clause.clone())],
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("the comparison fixture prepares");
    let observations = navigation_observations_with_levels(&comparison, &[0, 600], 0, 600, true);
    let bounds = crate::common::bounds(crate::common::ROOMY);
    let mut expected = crate::common::with_ctx(&bounds, None, |ctx| {
        comparison.evaluate_clause(&clause, &observations, ctx)
    })
    .expect("the interpreter returns the comparison report");
    let mut actual = crate::common::with_ctx(&bounds, None, |ctx| {
        prepared.evaluate_clause(
            &clause,
            &observations,
            &fsl_eval::execution::CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            ctx,
            bounds.cancel(),
        )
    })
    .expect("the JIT returns the comparison report");
    let actual_derived = derive_clause_basis(&comparison, &clause, &mut actual);
    let expected_derived = derive_clause_basis(&comparison, &clause, &mut expected);
    assert_eq!(
        actual_derived.0,
        fsl_replay_base::proof_result::SettlementBasis::DecisiveCounterexample
    );
    assert_eq!(actual_derived.0, expected_derived.0);
    let (Some(actual), Some(expected)) = (&actual_derived.1, &expected_derived.1) else {
        panic!("the authored equality derives a comparison witness")
    };
    assert_witness_records_match(actual, expected);
    assert!(actual.quantifier.is_none());
    assert!(actual.index.is_none());
    assert!(actual.deciding_comparison.is_some());
    let operands = actual.operands.as_ref().expect("the equality operands");
    assert!(crate::common::same_value(
        &operands[0],
        &Value::Integer(Integer::from(600_i64))
    ));
    assert!(crate::common::same_value(
        &operands[1],
        &Value::Integer(Integer::from(0_i64))
    ));
}

fn compare_population_clause(body: &str, complete: bool) {
    compare_population_rows(body, complete, 1);
}

fn compare_population_rows(body: &str, complete: bool, rows: usize) {
    let (package, source) = orders_package_with_population_bound(body, &["Pump"], rows.max(1));
    let package = Arc::new(package);
    let clause = package
        .checked()
        .state_clause("TankLevel")
        .expect("the invariant is checked");
    let selection = EntrySelection::clause(crate::common::name("TankLevel"));
    let prepared = Jit
        .prepare(
            &package,
            std::slice::from_ref(&selection),
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .unwrap_or_else(|failure| panic!("the JIT prepares: {failure:?}"));
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );

    let bounds = crate::common::bounds(crate::common::ROOMY);
    let (mut observations, members) = crate::common::with_ctx(&bounds, None, |ctx| {
        let root = NodeKey::construct(
            "test".to_owned(),
            vec![PathSegment::Text("root".to_owned())],
            9,
            ctx.bounds(),
            ctx.builder(),
        )?;
        let universe = UniverseId::construct(root, ctx.bounds(), ctx.builder())?;
        let object_type = clause.context().checked_copy(ctx.bounds(), ctx.builder())?;
        let make_reference = |position: usize| {
            let object =
                ObjectId::construct(format!("p{position:06}"), ctx.bounds(), ctx.builder())?;
            ObjectReference::construct(
                universe.clone(),
                object_type.clone(),
                object,
                ctx.bounds(),
                ctx.builder(),
            )
        };
        let clause_identity = fsl_foundation::node_wire::node_key_from_view(
            clause.identity().view(),
            ctx.bounds(),
            ctx.builder(),
        )?;
        let self_object = make_reference(0)?;
        let members = (0..rows)
            .map(make_reference)
            .collect::<Result<Vec<_>, _>>()?;
        Ok::<_, filament_exact::Stop>((
            AdmittedObservations {
                usage: Default::default(),
                clause: clause_identity,
                current: Some(Observation {
                    identity: DocumentRef {
                        authority: "test".to_owned(),
                        identity: "current".to_owned(),
                    },
                    environment: ObjectEnvironment::default(),
                    populations: Default::default(),
                    out_of_range: Vec::new(),
                }),
                pre: None,
                post: None,
                self_object,
                self_population: None,
                invocation: None,
                self_kind: SelfKind::Object,
                receiver_pre: None,
                receiver_post: None,
                parameters: Vec::new(),
                value_origins: Default::default(),
                result: None,
                created: Vec::new(),
                deleted: Vec::new(),
            },
            members,
        ))
    })
    .unwrap_or_else(|stop| panic!("bounded observation fixture: {stop:?}"));
    let population = fsl_semantics::model::key::PopulationKey::from_declaration(&key("pumps"));
    let current = observations.current.as_mut().unwrap();
    current.populations.insert(population.clone(), complete);
    current.environment = ObjectEnvironment::default()
        .with_population_sizes([(population.clone(), u64::try_from(rows).unwrap())].into())
        .with_population_completeness(current.populations.clone())
        .with_population_members([(population, members)].into());
    let expected = crate::common::with_ctx(&bounds, None, |ctx| {
        package.evaluate_clause(&crate::common::name("TankLevel"), &observations, ctx)
    })
    .expect("the interpreter evaluates the clause");
    let actual = crate::common::with_ctx(&bounds, None, |ctx| {
        prepared.evaluate_clause(
            &crate::common::name("TankLevel"),
            &observations,
            &fsl_eval::execution::CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            ctx,
            bounds.cancel(),
        )
    })
    .expect("the JIT evaluates the clause");
    match (&actual.evaluation.outcome, &expected.evaluation.outcome) {
        (
            FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(actual)),
            FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(expected)),
        ) if !complete => {
            assert_eq!(actual.catalog_code(), expected.catalog_code());
            assert_eq!(actual.catalog_code().cause(), "incomplete-scope");
            assert_eq!(actual.catalog_fields(), expected.catalog_fields());
        }
        (actual, expected) => assert!(matches!(
            (actual, expected),
            (
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(actual))),
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(expected)))
            ) if *actual && actual == expected
        )),
    }
    assert_eq!(actual.evaluation.location, expected.evaluation.location);
    assert_eq!(actual.evaluation.losses, expected.evaluation.losses);

    let corpus = tempfile::tempdir().expect("a corpus directory");
    std::fs::write(corpus.path().join("complete-v1.json"), br#"{"vectors":[]}"#)
        .expect("the empty corpus writes");
    let mut inputs = ParityInputs::new(corpus.path());
    inputs.count = 0;
    inputs.clauses.push(ParityClauseCase {
        id: "covered-state-clause".to_owned(),
        source: source.clone(),
        source_files: vec![SourceFile {
            path: "orders.native".to_owned(),
            bytes: source,
        }],
        package: Arc::clone(&package),
        clause: "TankLevel".to_owned(),
        observations: Arc::new(observations),
    });
    let jit = Jit;
    let backends = [(
        ExecutionBackendChoice::Jit,
        &jit as &dyn fsl_eval::execution::SuppliedBackend,
        Some(fsl_jit::coverage()),
    )];
    let report = run_parity_with_reference(
        &Interpreter,
        &backends,
        &inputs,
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("the clause parity case runs");
    assert_eq!(report.exit_code(), 0, "{:#?}", report.backends[0].findings);
    assert_eq!(report.backends[0].compared, 1);
    assert!(report.backends[0].unsupported.is_empty());
    assert!(report.backends[0].findings.is_empty());
}

#[trace("TC-1381", "FR-560-AC-1", "FR-560-AC-3")]
#[test]
fn population_only_query_is_listed_unsupported_during_prepare() {
    let (package, _) = orders_package_with_population_clause_source(
        "only(pump in M::pumps: 1) = 1",
        &["Pump", "Tank"],
    );
    let selection = EntrySelection::clause(crate::common::name("TankLevel"));
    let graph = package.checker_record();
    let clause = graph
        .checked()
        .state_clause("TankLevel")
        .expect("the clause checks");
    let mut pending = vec![clause.body().root()];
    let only = loop {
        let node = pending.pop().expect("the only query is in the clause");
        if matches!(
            node.kind(),
            NodeKind::Query {
                visit: Visit::Only,
                ..
            }
        ) {
            break node;
        }
        pending.extend(node.children());
    };
    let expected_key = graph
        .checked()
        .node_key(only)
        .expect("the only query has a node key")
        .clone();
    let expected_location = only.location().clone();

    let prepared = Jit
        .prepare(
            &package,
            std::slice::from_ref(&selection),
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .unwrap_or_else(|failure| panic!("the JIT prepares: {failure:?}"));

    assert_eq!(prepared.unsupported().len(), 1);
    let (listed, entry) = &prepared.unsupported()[0];
    assert_eq!(*listed, selection);
    assert!(!fsl_jit::coverage().operations.iter().any(|operation| {
        operation.operator == fsl_eval::execution::CoverageOperator::Other("query-only".to_owned())
    }));
    let UnsupportedCause::Untranslatable {
        construct,
        location,
    } = &entry.cause
    else {
        panic!("expected Untranslatable, got {:?}", entry.cause);
    };
    assert_eq!(*construct, UntranslatableConstruct::Operation(expected_key));
    assert_eq!(
        *location,
        filament_eval::UntranslatableLocation::Expression(expected_location)
    );
}

#[trace("TC-1381", "FR-560-AC-5")]
#[test]
fn a_selected_state_clause_with_navigation_and_attribute_reads_matches_the_interpreter() {
    let package = orders_package_with_population_bound(
        "if self.home.pump.home.level < 50 then self.home.pump.home.level < 60 else self.home.pump.home.level > 60",
        &["Pump", "Tank"],
        2,
    )
    .0;
    let observations = navigation_observations(&package);
    let selection = EntrySelection::clause(crate::common::name("TankLevel"));
    let prepared = Jit
        .prepare(
            &package,
            std::slice::from_ref(&selection),
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .unwrap_or_else(|failure| panic!("the JIT prepares: {failure:?}"));
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );
    let bounds = crate::common::bounds(crate::common::ROOMY);
    let expected = crate::common::with_ctx(&bounds, None, |ctx| {
        package.evaluate_clause(&crate::common::name("TankLevel"), &observations, ctx)
    })
    .expect("the interpreter evaluates the navigation clause");
    let actual = crate::common::with_ctx(&bounds, None, |ctx| {
        prepared.evaluate_clause(
            &crate::common::name("TankLevel"),
            &observations,
            &fsl_eval::execution::CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            ctx,
            bounds.cancel(),
        )
    })
    .expect("the JIT evaluates the navigation clause and retains its report");
    assert!(matches!(
        (&actual.evaluation.outcome, &expected.evaluation.outcome),
        (
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true))),
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
        )
    ));
    assert_eq!(actual.evaluation.location, expected.evaluation.location);
    assert_eq!(actual.evaluation.losses, expected.evaluation.losses);
    match (actual.receiver_path(), expected.receiver_path()) {
        (Some(actual), Some(expected)) => assert!(same_runtime_path(actual, expected)),
        (None, None) => {}
        _ => panic!("the JIT and interpreter receiver paths differ"),
    }
    assert_eq!(actual.reads().len(), expected.reads().len());
    for (actual, expected) in actual.reads().iter().zip(expected.reads()) {
        assert_eq!(actual.location, expected.location);
        match (&actual.path, &expected.path) {
            (Some(actual), Some(expected)) => assert!(same_runtime_path(actual, expected)),
            (None, None) => {}
            _ => panic!("the JIT and interpreter read paths differ"),
        }
    }
    let root = package
        .checked()
        .state_clause("TankLevel")
        .expect("TankLevel is checked")
        .body()
        .root();
    assert_eq!(
        actual.decision(root.location()),
        expected.decision(root.location()),
        "the JIT preserves the If's deciding value"
    );
    assert!(actual.decision(root.location()).is_some());
    let mut pending = vec![root];
    let mut comparisons = 0;
    let mut mutation_control_checked = false;
    while let Some(node) = pending.pop() {
        if let Some(actual_comparison) = actual.comparison(node.location()) {
            let expected_comparison = expected
                .comparison(node.location())
                .expect("interpreter reports the same checked comparison");
            assert!(comparison_matches(
                actual_comparison,
                expected_comparison,
                actual_comparison.result
            ));
            if !mutation_control_checked {
                assert!(
                    !comparison_matches(
                        actual_comparison,
                        expected_comparison,
                        !actual_comparison.result
                    ),
                    "a deliberate comparison-detail mutation must fail parity"
                );
                mutation_control_checked = true;
            }
            comparisons += 1;
        }
        pending.extend(node.children());
    }
    assert!(
        comparisons >= 2,
        "both the condition and selected body compare"
    );
    assert!(mutation_control_checked);
}

#[trace("FR-560-AC-7", "FR-265-AC-1")]
#[test]
fn jit_quantifier_stop_report_matches_interpreter_index_value_and_path() {
    let package = orders_package_with_population_bound(
        "let values = seq(i in 0 .. 3: i) in forall(x in values: x < 1 and self.home.level > 0)",
        &["Pump", "Tank"],
        2,
    )
    .0;
    let observations = navigation_observations(&package);
    let clause_name = crate::common::name("TankLevel");
    let selection = EntrySelection::clause(clause_name.clone());
    let prepared = Jit
        .prepare(
            &package,
            std::slice::from_ref(&selection),
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("the JIT prepares the quantified clause");
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );
    let bounds = crate::common::bounds(crate::common::ROOMY);
    let expected = crate::common::with_ctx(&bounds, None, |ctx| {
        package.evaluate_clause(&clause_name, &observations, ctx)
    })
    .expect("the interpreter evaluates the quantifier");
    let actual = crate::common::with_ctx(&bounds, None, |ctx| {
        prepared.evaluate_clause(
            &clause_name,
            &observations,
            &fsl_eval::execution::CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            ctx,
            bounds.cancel(),
        )
    })
    .expect("the JIT returns its same-run quantifier report");
    let mut pending = vec![package
        .checked()
        .state_clause("TankLevel")
        .expect("the invariant is checked")
        .body()
        .root()];
    let mut query_location = None;
    while let Some(node) = pending.pop() {
        if matches!(node.kind(), NodeKind::Query { .. }) {
            query_location = Some(node.location().clone());
            break;
        }
        pending.extend(node.children());
    }
    let location = query_location.expect("the body contains forall");
    let actual_stop = actual.stop(&location).expect("JIT reports the stop");
    let expected_stop = expected
        .stop(&location)
        .expect("interpreter reports the stop");
    assert_eq!(actual_stop.quantifier, expected_stop.quantifier);
    assert_eq!(actual_stop.index, expected_stop.index);
    assert_eq!(actual_stop.index, 1);
    assert!(crate::common::same_value(
        &actual_stop.element,
        &expected_stop.element
    ));
    assert!(
        same_runtime_path(&actual_stop.value_path, &expected_stop.value_path),
        "JIT path {:?}, interpreter path {:?}",
        actual_stop.value_path,
        expected_stop.value_path
    );
    assert_eq!(actual.reads().len(), expected.reads().len());
    for (actual, expected) in actual.reads().iter().zip(expected.reads()) {
        assert_eq!(actual.location, expected.location);
        match (&actual.path, &expected.path) {
            (Some(actual), Some(expected)) => assert!(same_runtime_path(actual, expected)),
            (None, None) => {}
            _ => panic!("query-body read paths differ"),
        }
    }
}

#[trace("FR-560-AC-7", "FR-265-AC-1")]
#[test]
fn jit_filtered_and_mapped_quantifier_witnesses_preserve_source_indices_and_projection() {
    for (name, domain, expected_index, context_receiver, context_invocation) in [
        (
            "AllBelow",
            "forall(n in filter(m in ints(sequence[0, 1, 2, 3]): m > 0): n < 2)",
            2,
            false,
            false,
        ),
        (
            "SomeAtLeast",
            "exists(n in map(m in ints(sequence[0, 1, 2]): m + 1): n >= 3)",
            2,
            false,
            false,
        ),
        (
            "MappedSet",
            "forall(n in map(m in nums(set[0, 1, 2]): 3 - m): n < 1)",
            2,
            false,
            false,
        ),
        (
            "StoredFiltered",
            "forall(n in filter(m in self.home.levels: m > 0): n < 2)",
            2,
            false,
            false,
        ),
        (
            "ContextStoredFiltered",
            "forall(n in filter(m in self.levels: m > 0): n < 2)",
            2,
            true,
            true,
        ),
        (
            "ContextStoredFilteredWithoutInvocation",
            "forall(n in filter(m in self.levels: m > 0): n < 2)",
            2,
            true,
            false,
        ),
    ] {
        let functions = "function ints using v(xs: Sequence<Integer>[0, 4]): Sequence<Integer>[0, 4] pure { xs }\n\
                         function nums using v(xs: Set<Integer>[0, 3]): Set<Integer>[0, 3] pure { xs }\n";
        let package = orders_package_with_population_bound_and_functions(
            domain,
            &["Pump", "Tank"],
            2,
            functions,
        )
        .0;
        let mut observations = navigation_observations(&package);
        if context_receiver {
            observations.self_kind = SelfKind::Context;
            if context_invocation {
                observations.invocation = Some(DocumentRef {
                    authority: "test".to_owned(),
                    identity: "selected-context-invocation".to_owned(),
                });
            }
        }
        let clause_name = crate::common::name("TankLevel");
        let selection = EntrySelection::clause(clause_name.clone());
        let prepared = Jit
            .prepare(
                &package,
                std::slice::from_ref(&selection),
                &PrepareLimits::default(),
                &Cancel::new(),
            )
            .expect("the JIT prepares the witness clause");
        assert!(
            prepared.unsupported().is_empty(),
            "{name}: {:?}",
            prepared.unsupported()
        );
        let bounds = crate::common::bounds(crate::common::ROOMY);
        let mut expected = crate::common::with_ctx(&bounds, None, |ctx| {
            package.evaluate_clause(&clause_name, &observations, ctx)
        })
        .expect("the interpreter evaluates the witness clause");
        let mut actual = crate::common::with_ctx(&bounds, None, |ctx| {
            prepared.evaluate_clause(
                &clause_name,
                &observations,
                &fsl_eval::execution::CallLimits {
                    session: filament_eval::SessionLimits::default(),
                },
                ctx,
                bounds.cancel(),
            )
        })
        .expect("the JIT returns the witness report");
        let scalar = crate::common::with_ctx(&bounds, None, |ctx| {
            prepared.evaluate(
                &clause_name,
                &observations,
                &fsl_eval::execution::CallLimits {
                    session: filament_eval::SessionLimits::default(),
                },
                ctx,
                bounds.cancel(),
            )
        })
        .expect("ordinary evaluate projects from the same prepared JIT entry");
        assert_eq!(
            scalar.location, actual.evaluation.location,
            "{name} projection location"
        );
        assert_eq!(
            scalar.losses, actual.evaluation.losses,
            "{name} projection losses"
        );
        match (&scalar.outcome, &actual.evaluation.outcome) {
            (
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(left))),
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(right))),
            ) => assert_eq!(left, right, "{name} projection value"),
            pair => panic!("{name} projection outcomes differ: {pair:?}"),
        }
        let root = package
            .checked()
            .state_clause("TankLevel")
            .expect("the witness clause is checked")
            .body()
            .root();
        if name == "ContextStoredFilteredWithoutInvocation" {
            assert!(
                actual.reads().iter().any(|read| read.path.is_none()),
                "an invocation-less context receiver read has no fabricated path"
            );
        }
        let location = root.location();
        let actual_stop = actual
            .stop(location)
            .unwrap_or_else(|| panic!("{name} JIT reports its witness"));
        let expected_stop = expected
            .stop(location)
            .unwrap_or_else(|| panic!("{name} interpreter reports its witness"));
        assert_eq!(
            actual_stop.quantifier, expected_stop.quantifier,
            "{name} quantifier occurrence"
        );
        assert_eq!(
            actual_stop.index, expected_stop.index,
            "{name} source index"
        );
        assert_eq!(
            actual_stop.index, expected_index,
            "{name} expected source index"
        );
        assert!(crate::common::same_value(
            &actual_stop.element,
            &expected_stop.element
        ));
        assert!(
            same_runtime_path(&actual_stop.value_path, &expected_stop.value_path),
            "{name} JIT path {:?}, interpreter path {:?}",
            actual_stop.value_path,
            expected_stop.value_path
        );
        assert!(
            stop_matches(actual_stop, expected_stop),
            "{name} complete stop detail matches the interpreter"
        );
        let mut mutated = crate::common::with_ctx(&bounds, None, |ctx| {
            prepared.evaluate_clause(
                &clause_name,
                &observations,
                &fsl_eval::execution::CallLimits {
                    session: filament_eval::SessionLimits::default(),
                },
                ctx,
                bounds.cancel(),
            )
        })
        .expect("a fresh JIT report is available for the mutation control");
        let mut mutated = mutated
            .take_stop(location)
            .expect("the mutation control has a quantifier detail");
        mutated.index += 1;
        assert!(
            !stop_matches(&mutated, expected_stop),
            "{name} deliberate source-index detail mutation must fail parity"
        );
        assert_eq!(
            actual.reads().len(),
            expected.reads().len(),
            "{name} read count"
        );
        for (actual, expected) in actual.reads().iter().zip(expected.reads()) {
            assert_eq!(actual.location, expected.location, "{name} read location");
            match (&actual.path, &expected.path) {
                (Some(actual), Some(expected)) => assert!(same_runtime_path(actual, expected)),
                (None, None) => {}
                _ => panic!("{name} query-body read paths differ"),
            }
        }
        let actual_basis = derive_clause_basis(&package, &clause_name, &mut actual);
        let expected_basis = derive_clause_basis(&package, &clause_name, &mut expected);
        let expected_kind = match name {
            "SomeAtLeast" => fsl_replay_base::proof_result::SettlementBasis::DecisiveWitness,
            _ => fsl_replay_base::proof_result::SettlementBasis::DecisiveCounterexample,
        };
        assert_eq!(actual_basis.0, expected_kind, "{name} settlement basis");
        assert_eq!(actual_basis.0, expected_basis.0, "{name} basis parity");
        match (&actual_basis.1, &expected_basis.1) {
            (Some(actual), Some(expected)) => assert_witness_records_match(actual, expected),
            (None, None) => panic!("{name} must retain the decisive settlement witness"),
            _ => panic!("{name} witness presence differs"),
        }
    }
}

#[trace("FR-560-AC-7", "FR-265-AC-1")]
#[test]
fn jit_reference_binder_paths_match_the_interpreter() {
    let package = orders_package_with_population_bound(
        "forall(c in seq(i in 0 .. 1: self.home): c.level < 1000)",
        &["Pump", "Tank"],
        2,
    )
    .0;
    let observations = navigation_observations(&package);
    let clause = crate::common::name("TankLevel");
    let prepared = Jit
        .prepare(
            &package,
            &[EntrySelection::clause(clause.clone())],
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("the report clause prepares");
    let bounds = crate::common::bounds(crate::common::ROOMY);
    let expected = crate::common::with_ctx(&bounds, None, |ctx| {
        package.evaluate_clause(&clause, &observations, ctx)
    })
    .expect("the interpreter returns its clause report");
    let actual = crate::common::with_ctx(&bounds, None, |ctx| {
        prepared.evaluate_clause(
            &clause,
            &observations,
            &fsl_eval::execution::CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            ctx,
            bounds.cancel(),
        )
    })
    .expect("the JIT returns its clause report");
    match (&actual.evaluation.outcome, &expected.evaluation.outcome) {
        (
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(actual))),
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(expected))),
        ) => assert_eq!(actual, expected, "outcome"),
        (actual, expected) => panic!("outcome differs: {actual:?} != {expected:?}"),
    }
    assert_eq!(actual.reads().len(), expected.reads().len());
    for (actual, expected) in actual.reads().iter().zip(expected.reads()) {
        assert_eq!(actual.location, expected.location, "read location");
        match (&actual.path, &expected.path) {
            (Some(actual), Some(expected)) => {
                assert!(same_runtime_path(actual, expected), "read path")
            }
            (None, None) => {}
            _ => panic!("read path presence differs"),
        }
    }
    assert!(
        actual.reads().iter().all(|read| read.path.is_some()),
        "each reference binder member read has its indexed source path"
    );
}

#[trace("FR-560-AC-7", "FR-265-AC-1")]
#[test]
fn jit_built_reference_collection_binder_paths_match_the_interpreter() {
    let package = orders_package_with_population_bound(
        "let refs: Sequence<M::Tank>[2, 2] = sequence[self.home, self.home] in forall(c in refs: c.level < 1)",
        &["Pump", "Tank"],
        2,
    )
    .0;
    let observations = navigation_observations_with_levels(&package, &[2, 4], 10, 10, true);
    let clause = crate::common::name("TankLevel");
    let prepared = Jit
        .prepare(
            &package,
            &[EntrySelection::clause(clause.clone())],
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("the report clause prepares");
    let bounds = crate::common::bounds(crate::common::ROOMY);
    let mut expected = crate::common::with_ctx(&bounds, None, |ctx| {
        package.evaluate_clause(&clause, &observations, ctx)
    })
    .expect("the interpreter returns its clause report");
    let mut actual = crate::common::with_ctx(&bounds, None, |ctx| {
        prepared.evaluate_clause(
            &clause,
            &observations,
            &fsl_eval::execution::CallLimits {
                session: filament_eval::SessionLimits::default(),
            },
            ctx,
            bounds.cancel(),
        )
    })
    .expect("the JIT returns its clause report");
    assert_eq!(actual.completed_boolean(), expected.completed_boolean());
    assert_eq!(actual.reads().len(), expected.reads().len());
    assert!(
        actual.reads().iter().any(|read| {
            read.path.as_ref().is_some_and(|path| {
                matches!(&path.subject, fsl_eval::value::ValuePathSubject::Built(_))
                    && path
                        .steps
                        .iter()
                        .any(|step| matches!(step, fsl_eval::value::ValuePathStep::Index(0)))
            })
        }),
        "the quantified reference read retains its built index path"
    );
    for (actual, expected) in actual.reads().iter().zip(expected.reads()) {
        assert_eq!(actual.location, expected.location, "read location");
        match (&actual.path, &expected.path) {
            (Some(actual), Some(expected)) => assert!(same_runtime_path(actual, expected)),
            (None, None) => {}
            _ => panic!("stored collection binder read path presence differs"),
        }
    }
    let (actual_basis, actual_witness) = derive_clause_basis(&package, &clause, &mut actual);
    let (expected_basis, expected_witness) = derive_clause_basis(&package, &clause, &mut expected);
    assert_eq!(actual_basis, expected_basis);
    let (Some(actual_witness), Some(expected_witness)) = (actual_witness, expected_witness) else {
        panic!("the failing quantified reference retains its witness");
    };
    assert_witness_records_match(&actual_witness, &expected_witness);
    assert_eq!(actual_witness.index, Some(0));
    assert!(matches!(
        actual_witness.deciding_element,
        fsl_replay_base::result::DecidingElement::Value(Value::Reference(_))
    ));
    assert!(matches!(
        &actual_witness.value_path.subject,
        fsl_eval::value::ValuePathSubject::Built(_)
    ));
    assert!(actual_witness
        .value_path
        .steps
        .iter()
        .any(|step| matches!(step, fsl_eval::value::ValuePathStep::Index(0))));
}

#[trace("FR-560-AC-7", "FR-265-AC-3")]
#[test]
fn jit_reference_guarded_all_and_missing_parent_match_the_interpreter() {
    let package = orders_package_with_population_bound(
        "present(self.parent) implies (let refs: Sequence<M::Pump>[2, 2] = sequence[value(self.parent), self] in forall(c in refs: c.level < 5))",
        &["Pump", "Tank"],
        2,
    )
    .0;
    let clause = crate::common::name("TankLevel");
    let prepared = Jit
        .prepare(
            &package,
            &[EntrySelection::clause(clause.clone())],
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("the report clause prepares");
    let limits = fsl_eval::execution::CallLimits {
        session: filament_eval::SessionLimits::default(),
    };
    for (with_home, expected_index) in [(true, Some(1)), (false, None)] {
        let observations = navigation_observations_with_levels_and_parent(
            &package,
            &[0, 1, 2, 3],
            10,
            10,
            with_home,
            with_home,
        );
        let bounds = crate::common::bounds(crate::common::ROOMY);
        let mut expected = crate::common::with_ctx(&bounds, None, |ctx| {
            package.evaluate_clause(&clause, &observations, ctx)
        })
        .expect("the interpreter returns its complete report");
        let mut actual = crate::common::with_ctx(&bounds, None, |ctx| {
            prepared.evaluate_clause(&clause, &observations, &limits, ctx, bounds.cancel())
        })
        .expect("the JIT returns its complete report");
        assert_eq!(actual.completed_boolean(), expected.completed_boolean());
        assert_eq!(actual.reads().len(), expected.reads().len());
        for (actual, expected) in actual.reads().iter().zip(expected.reads()) {
            assert_eq!(actual.location, expected.location);
            match (&actual.path, &expected.path) {
                (Some(actual), Some(expected)) => assert!(same_runtime_path(actual, expected)),
                (None, None) => {}
                _ => panic!("reference GuardedAll read paths differ"),
            }
        }
        let (actual_basis, actual_witness) = derive_clause_basis(&package, &clause, &mut actual);
        let (expected_basis, expected_witness) =
            derive_clause_basis(&package, &clause, &mut expected);
        assert_eq!(actual_basis, expected_basis);
        match (actual_witness, expected_witness, expected_index) {
            (Some(actual), Some(expected), Some(index)) => {
                assert_witness_records_match(&actual, &expected);
                assert_eq!(actual.index, Some(index));
                assert!(matches!(
                    actual.deciding_element,
                    fsl_replay_base::result::DecidingElement::Value(Value::Reference(_))
                ));
            }
            (None, None, None) => {
                assert_eq!(
                    actual_basis,
                    fsl_replay_base::proof_result::SettlementBasis::ClosedScope
                );
            }
            _ => panic!("reference GuardedAll witness presence differs"),
        }
    }
}

#[trace("FR-560-AC-7", "FR-265-AC-1")]
#[test]
fn jit_guarded_all_and_matches_parent_reports_preserve_decisions_and_receiver_paths() {
    for (name, body) in [
        (
            "GuardedAll",
            "check_level(self.level) implies forall(x in seq(i in 0 .. 3: i): x < 1)",
        ),
        (
            "GuardedAllAbsent",
            "check_level(self.level) implies forall(x in seq(i in 0 .. 3: i): x < 1)",
        ),
        (
            "MatchesParent",
            "self.home.level > 0 implies self.home.level = self.level",
        ),
    ] {
        let functions = if name.starts_with("GuardedAll") {
            "function check_level using v(n: Int[0, 1000]): Boolean pure { n > 0 }\n"
        } else {
            ""
        };
        let package = orders_package_with_population_bound_and_functions(
            body,
            &["Pump", "Tank"],
            2,
            functions,
        )
        .0;
        let receiver_level = if name == "GuardedAll" { 10 } else { 0 };
        let home_level = if name == "MatchesParent" { 600 } else { 10 };
        let observations = navigation_observations_with_levels(
            &package,
            &[0, 1, 2, 3],
            receiver_level,
            home_level,
            true,
        );
        let clause_name = crate::common::name("TankLevel");
        let prepared = Jit
            .prepare(
                &package,
                &[EntrySelection::clause(clause_name.clone())],
                &PrepareLimits::default(),
                &Cancel::new(),
            )
            .expect("the named clause prepares");
        assert!(
            prepared.unsupported().is_empty(),
            "{name}: {:?}",
            prepared.unsupported()
        );
        let limits = fsl_eval::execution::CallLimits {
            session: filament_eval::SessionLimits::default(),
        };
        let bounds = crate::common::bounds(crate::common::ROOMY);
        let mut expected = crate::common::with_ctx(&bounds, None, |ctx| {
            package.evaluate_clause(&clause_name, &observations, ctx)
        })
        .expect("the interpreter returns the complete report");
        let mut actual = crate::common::with_ctx(&bounds, None, |ctx| {
            prepared.evaluate_clause(&clause_name, &observations, &limits, ctx, bounds.cancel())
        })
        .expect("the JIT returns the complete report");
        assert_eq!(
            actual.evaluation.location, expected.evaluation.location,
            "{name} location"
        );
        assert_eq!(
            actual.evaluation.losses, expected.evaluation.losses,
            "{name} losses"
        );
        assert_eq!(
            actual.completed_boolean(),
            expected.completed_boolean(),
            "{name} completed result"
        );
        match (actual.receiver_path(), expected.receiver_path()) {
            (Some(actual), Some(expected)) => assert!(same_runtime_path(actual, expected)),
            (None, None) => {}
            _ => panic!("{name} receiver paths differ"),
        }
        assert_eq!(actual.reads().len(), expected.reads().len(), "{name} reads");
        for (actual, expected) in actual.reads().iter().zip(expected.reads()) {
            assert_eq!(actual.location, expected.location, "{name} read location");
            match (&actual.path, &expected.path) {
                (Some(actual), Some(expected)) => assert!(same_runtime_path(actual, expected)),
                (None, None) => {}
                _ => panic!("{name} read paths differ"),
            }
        }
        let root = package
            .checked()
            .state_clause("TankLevel")
            .unwrap()
            .body()
            .root();
        assert_eq!(
            actual.decision(root.location()),
            expected.decision(root.location()),
            "{name} decision"
        );
        if name.starts_with("GuardedAll") {
            let mut pending = vec![root];
            let query = loop {
                let node = pending
                    .pop()
                    .expect("GuardedAll contains its quantified query");
                if matches!(node.kind(), NodeKind::Query { .. }) {
                    break node;
                }
                pending.extend(node.children());
            };
            if name == "GuardedAll" {
                let actual_stop = actual
                    .stop(query.location())
                    .expect("the present guard enters the quantified body");
                let expected_stop = expected
                    .stop(query.location())
                    .expect("the interpreter enters the quantified body");
                assert_eq!(actual_stop.quantifier, expected_stop.quantifier);
                assert_eq!(actual_stop.index, expected_stop.index);
                assert_eq!(actual_stop.index, 1);
                assert!(same_runtime_path(
                    &actual_stop.value_path,
                    &expected_stop.value_path
                ));
            } else {
                assert!(
                    actual.stop(query.location()).is_none(),
                    "absent guard does not enter the quantified body"
                );
                assert!(
                    expected.stop(query.location()).is_none(),
                    "interpreter skips the quantified body"
                );
                assert_eq!(actual.completed_boolean(), Some(true));
            }
        } else {
            let mut pending = vec![root];
            let mut compared = false;
            while let Some(node) = pending.pop() {
                if let Some(actual_comparison) = actual.comparison(node.location()) {
                    let expected_comparison = expected
                        .comparison(node.location())
                        .expect("matching comparison");
                    assert!(comparison_matches(
                        actual_comparison,
                        expected_comparison,
                        actual_comparison.result
                    ));
                    assert!(
                        !comparison_matches(
                            actual_comparison,
                            expected_comparison,
                            !actual_comparison.result
                        ),
                        "detail mutation must fail"
                    );
                    compared = true;
                }
                pending.extend(node.children());
            }
            assert!(compared, "MatchesParent has a decisive comparison report");
        }
        let actual_basis = derive_clause_basis(&package, &clause_name, &mut actual);
        let expected_basis = derive_clause_basis(&package, &clause_name, &mut expected);
        assert_eq!(actual_basis.0, expected_basis.0, "{name} settlement basis");
        let expected_kind = if name == "GuardedAllAbsent" {
            fsl_replay_base::proof_result::SettlementBasis::ClosedScope
        } else {
            fsl_replay_base::proof_result::SettlementBasis::DecisiveCounterexample
        };
        assert_eq!(actual_basis.0, expected_kind, "{name} expected settlement");
        match (&actual_basis.1, &expected_basis.1) {
            (Some(actual), Some(expected)) => {
                assert_witness_records_match(actual, expected);
                if name == "GuardedAll" {
                    assert!(actual.quantifier.is_some());
                    assert_eq!(actual.index, Some(1));
                    assert!(actual.deciding_comparison.is_none());
                } else if name == "MatchesParent" {
                    assert!(actual.quantifier.is_none());
                    assert!(actual.index.is_none());
                    assert!(actual.deciding_comparison.is_some());
                    assert_eq!(actual.operands.as_ref().map(|values| values.len()), Some(2));
                    let operands = actual.operands.as_ref().expect("the equality operands");
                    assert!(crate::common::same_value(
                        &operands[0],
                        &crate::common::int(600)
                    ));
                    assert!(crate::common::same_value(
                        &operands[1],
                        &crate::common::int(0)
                    ));
                }
            }
            (None, None) if name == "GuardedAllAbsent" => {}
            _ => panic!("{name} settlement witness presence differs"),
        }
    }
}

#[trace("FR-560-AC-7")]
#[test]
fn jit_clause_stop_inside_called_function_preserves_call_site() {
    let package = orders_package_with_population_bound_and_functions(
        "fail(4) = 0",
        &["Pump"],
        1,
        "function fail using v(n: Int[0, 4]): Integer pure decreases(n) { if n = 0 then 0 else fail(n - 1) }\n",
    )
    .0;
    let observations = navigation_observations(&package);
    let clause = crate::common::name("TankLevel");
    let prepared = Jit
        .prepare(
            &package,
            &[EntrySelection::clause(clause.clone())],
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("the JIT prepares the clause and called function");
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );
    let session = filament_eval::SessionLimits {
        live_occurrences: 4,
        ..filament_eval::SessionLimits::default()
    };
    let bounds = crate::common::bounds(crate::common::ROOMY);
    let expected = crate::common::with_ctx(&bounds, None, |ctx| {
        evaluate_clause_with_session_limits(&package, &clause, &observations, session, ctx)
    })
    .expect("the interpreter returns the stopped clause evaluation");
    let actual = crate::common::with_ctx(&bounds, None, |ctx| {
        prepared.evaluate_clause(
            &clause,
            &observations,
            &fsl_eval::execution::CallLimits { session },
            ctx,
            bounds.cancel(),
        )
    })
    .expect("the JIT returns the stopped clause evaluation");
    assert_eq!(actual.stopped_call(), expected.stopped_call());
    assert!(
        actual.stopped_call().is_some(),
        "the stop is inside fail(): JIT {:?}, interpreter {:?}",
        actual.evaluation.outcome,
        expected.evaluation.outcome
    );
}

#[trace("TC-1381", "FR-560-AC-5")]
#[test]
fn option_boolean_and_bounded_integer_reads_match_the_interpreter() {
    compare_population_clause(
        "let option = Some(true) in present(option) and value(option) = true",
        true,
    );
    compare_population_clause(
        "let option = Some(2) in present(option) and value(option) = 2",
        true,
    );
}

#[trace("FR-560-AC-7")]
#[test]
#[ignore = "51-pair release measurement for QSL-5064 clause report reuse"]
fn qsl_5064_prepared_clause_report_reuse_measurement() {
    use std::time::{Duration, Instant};

    fn median(mut samples: Vec<Duration>) -> Duration {
        samples.sort_unstable();
        samples[samples.len() / 2]
    }

    let package = orders_package_with_population_bound(
        "self.home.level < 50 and self.home.level >= 0",
        &["Pump", "Tank"],
        2,
    )
    .0;
    let observations = navigation_observations(&package);
    let clause = crate::common::name("TankLevel");
    let selected = EntrySelection::clause(clause.clone());
    let preparation_start = Instant::now();
    let prepared = Jit
        .prepare(
            &package,
            std::slice::from_ref(&selected),
            &PrepareLimits::default(),
            &Cancel::new(),
        )
        .expect("JIT clause preparation succeeds");
    let preparation = preparation_start.elapsed();
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );

    let interpret = || {
        let bounds = crate::common::bounds(crate::common::ROOMY);
        crate::common::with_ctx(&bounds, None, |ctx| {
            package.evaluate_clause(&clause, &observations, ctx)
        })
        .expect("interpreter clause call succeeds")
    };
    let jit = || {
        let bounds = crate::common::bounds(crate::common::ROOMY);
        crate::common::with_ctx(&bounds, None, |ctx| {
            prepared.evaluate_clause(
                &clause,
                &observations,
                &fsl_eval::execution::CallLimits {
                    session: filament_eval::SessionLimits::default(),
                },
                ctx,
                bounds.cancel(),
            )
        })
        .expect("JIT clause call succeeds")
    };
    let jit_with_storage = || {
        let bounds = crate::common::bounds(crate::common::ROOMY);
        crate::common::with_ctx(&bounds, None, |ctx| {
            let before = ctx.builder().live();
            let report = prepared.evaluate_clause(
                &clause,
                &observations,
                &fsl_eval::execution::CallLimits {
                    session: filament_eval::SessionLimits::default(),
                },
                ctx,
                bounds.cancel(),
            )?;
            let retained = ctx.builder().live().saturating_sub(before);
            Ok::<_, filament_eval::CallFailure>((report, retained))
        })
        .expect("JIT clause report call succeeds")
    };
    let assert_same_report =
        |actual: &fsl_eval::value::ClauseEvaluation,
         expected: &fsl_eval::value::ClauseEvaluation| {
            assert_eq!(actual.completed_boolean(), expected.completed_boolean());
            assert!(actual.completed_boolean().is_some(), "both calls complete");
            match (actual.receiver_path(), expected.receiver_path()) {
                (Some(actual), Some(expected)) => assert!(same_runtime_path(actual, expected)),
                (None, None) => {}
                _ => panic!("JIT and interpreter receiver paths differ"),
            }
            assert_eq!(actual.reads().len(), expected.reads().len());
            for (actual, expected) in actual.reads().iter().zip(expected.reads()) {
                assert_eq!(actual.location, expected.location);
                match (&actual.path, &expected.path) {
                    (Some(actual), Some(expected)) => assert!(same_runtime_path(actual, expected)),
                    (None, None) => {}
                    _ => panic!("JIT and interpreter read paths differ"),
                }
            }
            let root = package
                .checked()
                .state_clause("TankLevel")
                .expect("the clause is checked")
                .body()
                .root();
            assert_eq!(
                actual.decision(root.location()),
                expected.decision(root.location())
            );
            let mut pending = vec![root];
            while let Some(node) = pending.pop() {
                match (
                    actual.comparison(node.location()),
                    expected.comparison(node.location()),
                ) {
                    (Some(actual), Some(expected)) => {
                        assert!(comparison_matches(actual, expected, actual.result));
                    }
                    (None, None) => {}
                    _ => panic!("comparison presence differs at {:?}", node.location()),
                }
                pending.extend(node.children());
            }
        };

    let started = Instant::now();
    let interpreter_first = interpret();
    let interpreter_first_time = started.elapsed();
    let started = Instant::now();
    let (jit_first, jit_call_storage_delta) = jit_with_storage();
    let jit_first_time = started.elapsed();
    assert_same_report(&jit_first, &interpreter_first);

    let mut interpreter_samples = Vec::with_capacity(51);
    let mut jit_samples = Vec::with_capacity(51);
    for pair in 0..51 {
        let (interpreter_time, jit_time) = if pair % 2 == 0 {
            let started = Instant::now();
            let expected = interpret();
            let interpreter_time = started.elapsed();
            let started = Instant::now();
            let actual = jit();
            let jit_time = started.elapsed();
            assert_same_report(&actual, &expected);
            (interpreter_time, jit_time)
        } else {
            let started = Instant::now();
            let actual = jit();
            let jit_time = started.elapsed();
            let started = Instant::now();
            let expected = interpret();
            let interpreter_time = started.elapsed();
            assert_same_report(&actual, &expected);
            (interpreter_time, jit_time)
        };
        interpreter_samples.push(interpreter_time);
        jit_samples.push(jit_time);
    }
    let interpreter_median = median(interpreter_samples);
    let jit_median = median(jit_samples);
    let saved = interpreter_median.saturating_sub(jit_median);
    let first_cost = (preparation + jit_first_time).saturating_sub(interpreter_first_time);
    let additional = if first_cost.is_zero() {
        Some(0)
    } else if saved.is_zero() {
        None
    } else {
        Some(first_cost.as_nanos().div_ceil(saved.as_nanos()))
    };
    let total = additional.map(|calls| calls.saturating_add(1));
    eprintln!(
        "QSL-5064 clause report: prepare={preparation:?}, generated_code_bytes={}, executable_allocation_request_bytes={}, page_rounded_code_estimate_bytes={}, retained_clause_metadata_entries={}, retained_clause_metadata_shallow_bytes={}, retained_operand_records={}, retained_operand_shallow_bytes={}, call_storage_delta={jit_call_storage_delta}, interpreter_first={interpreter_first_time:?}, jit_first={jit_first_time:?}, interpreter_median={interpreter_median:?}, jit_median={jit_median:?}, total_calls_to_payback={total:?}, unsupported_entries={}",
        prepared.generated_code_bytes(),
        prepared.executable_allocation_request_bytes(),
        prepared.generated_code_bytes().div_ceil(4096) * 4096,
        prepared.retained_clause_metadata_entries(),
        prepared.retained_clause_metadata_shallow_bytes(),
        prepared.retained_operand_records(),
        prepared.retained_operand_shallow_bytes(),
        prepared.unsupported().len()
    );
}
