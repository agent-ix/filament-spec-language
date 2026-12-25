// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the model operations on the two sides of the same strict read.

use super::*;
use filament_checked::key::DeclarationKey;
use filament_checked::node::{EndSide, NodeKind};
use filament_contract_model::CheckedTerm;
use filament_eval::FamilyOutcome;
use filament_exact::{
    EffectiveId, FieldValue, ObjectId, ObjectReference, Outcome, SemanticStop, Stop, UniverseId,
    Value as Scalar,
};
use filament_semantic_value::object_closure::ObjectClosure;
use filament_semantic_value::relationship_extent::{
    NavigationRelationship, PopulationEntry, PopulationEnumerator, RelationshipEnd,
    RelationshipExtent, RelationshipInstance,
};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::{AnalysisView, BarePackage, BareSupply, CheckedPackage};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    AdmissionUsage, AdmittedObservations, DocumentRef, Observation, PopulationEnumerationFailure,
    RelationshipExtents, SelfKind,
};

fn with_model(
    name: &str,
    source: impl FnOnce(&str) -> String,
    run: impl FnOnce(&CheckedPackage, &BarePackage<'_>),
) {
    let case = CASES.iter().find(|case| case.name == name).unwrap();
    let source = source(case.source);
    with_domain(case, &source, &pool_with(case.documents), run);
}

fn with_domain(
    case: &Case,
    source: &str,
    inputs: &ModelPackageInput,
    run: impl FnOnce(&CheckedPackage, &BarePackage<'_>),
) {
    with_checked_emission(
        case.name,
        source,
        inputs,
        case.supplies,
        |checked, emission, admitted| {
            let bounds = fsl_replay_base::test_support::fixture_bounds();
            let storage = fsl_replay_base::test_support::fixture_storage();
            let identities = fsl_package::identity_rows(emission, admitted, bounds, storage)
                .expect("emitted identity rows fit fixture bounds");
            let equality = fsl_package::equality_witness(emission, admitted, bounds, storage)
                .expect("emitted equality rows fit fixture bounds");
            let bare = BarePackage::new(admitted)
                .with_supply(
                    BareSupply {
                        identities: &identities,
                        equality: Some(&equality),
                    },
                    bounds,
                    storage,
                )
                .unwrap();
            run(checked, &bare);
            Ok(())
        },
    )
    .unwrap();
}

fn owner(package: &CheckedPackage, name: &str) -> EffectiveId {
    package
        .checked()
        .scope()
        .types()
        .object_types()
        .find(|ty| ty.name() == name)
        .expect("declared model type")
        .key()
}

fn reference(package: &CheckedPackage, clause: &str, name: &str, key: &str) -> ObjectReference {
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let storage = fsl_replay_base::test_support::fixture_storage();
    let universe = UniverseId::construct(
        package
            .checked()
            .state_clause(clause)
            .unwrap()
            .identity()
            .clone(),
        bounds,
        storage,
    )
    .expect("the clause universe fits fixture bounds");
    let object = ObjectId::construct(key.to_owned(), bounds, storage)
        .expect("the object identifier fits fixture bounds");
    ObjectReference::construct(universe, owner(package, name), object, bounds, storage)
        .expect("the object reference fits fixture bounds")
}

fn observations(
    checked: &CheckedPackage,
    name: &str,
    object: &ObjectReference,
    environment: &ObjectEnvironment,
) -> AdmittedObservations {
    AdmittedObservations {
        usage: AdmissionUsage::default(),
        clause: checked
            .checked()
            .state_clause(name)
            .unwrap()
            .identity()
            .clone(),
        current: Some(Observation {
            identity: DocumentRef {
                authority: "catalog".into(),
                identity: "current".into(),
            },
            environment: environment.clone(),
            populations: BTreeMap::new(),
            out_of_range: Vec::new(),
        }),
        self_object: object.clone(),
        self_kind: SelfKind::Object,
        self_population: None,
        pre: None,
        post: None,
        receiver_pre: None,
        receiver_post: None,
        value_origins: Default::default(),
        invocation: None,
        parameters: Vec::new(),
        result: None,
        created: Vec::new(),
        deleted: Vec::new(),
    }
}

fn decide(
    checked: &CheckedPackage,
    bare: &BarePackage<'_>,
    name: &str,
    object: &ObjectReference,
    environment: &ObjectEnvironment,
    expected: bool,
) {
    let facts = observations(checked, name, object, environment);
    let clause = QualifiedName::unqualified(name, fixture_bounds(), fixture_storage()).unwrap();
    let source = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        checked.evaluate_clause(&clause, &facts, ctx).unwrap()
    });
    let package = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        bare.evaluate_clause(&clause, &facts, ctx).unwrap()
    });
    for answer in [source, package] {
        assert!(
            matches!(answer.evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Scalar::Boolean(value))) if value == expected),
            "{name}: {:?}",
            answer.evaluation.outcome
        );
    }
}

fn model_key(path: &str) -> DeclarationKey {
    DeclarationKey {
        package: "catalog/relationships".into(),
        node: format!("ix://catalog/relationships/{path}"),
    }
}

mod bounds;

struct Orders(Option<PopulationEntry<DeclarationKey>>);

impl PopulationEnumerator<DeclarationKey> for Orders {
    type Error = PopulationEnumerationFailure;
    fn next_row(&mut self) -> Result<Option<PopulationEntry<DeclarationKey>>, Self::Error> {
        Ok(self.0.take())
    }
}

fn with_orders(
    declarations: &str,
    run: impl FnOnce(
        &CheckedPackage,
        &BarePackage<'_>,
        &ObjectReference,
        &ObjectReference,
        &ObjectEnvironment,
    ),
) {
    with_model(
        "relationship-navigation",
        |source| {
            format!(
                "{source}
{declarations}
invariant Next using v on M::Order at current {{ present(self.outgoing) }}
invariant Previous using v on M::Order at current {{ present(self.incoming) }}
invariant Litter using v on M::Order at current {{ size(self.litter) = 0 }}
invariant Trail using v on M::Order at current {{ reaches(self, self, trail) }}"
            )
        },
        |checked, bare| {
            let types = checked.checked().scope().types();
            let a = reference(checked, "NoLoop", "M::Order", "a");
            let b = reference(checked, "NoLoop", "M::Order", "b");
            let closure = ObjectClosure::new(
                types,
                [
                    (
                        a.clone(),
                        vec![("trail", FieldValue::Present(Scalar::Reference(a.clone())))],
                    ),
                    (b.clone(), vec![]),
                ],
                &[],
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .unwrap();
            let end = RelationshipEnd {
                object_type: owner(checked, "M::Order"),
                unique: true,
                ordered: false,
                multi_valued: false,
            };
            let mut populations = Orders(Some(
                PopulationEntry::try_new(
                    model_key("orders"),
                    [end.object_type.clone()],
                    true,
                    fixture_bounds(),
                    fixture_storage(),
                )
                .unwrap(),
            ));
            let links = [
                ("relationship/Order-link-Order", &a),
                ("relationship/Order-next-Order", &b),
            ];
            let navigation = links.map(|(key, _)| NavigationRelationship {
                key: model_key(key),
                source: end.clone(),
                target: end.clone(),
            });
            let extents = links.map(|(key, source)| RelationshipExtent {
                relationship: model_key(key),
                complete: true,
                instances: vec![RelationshipInstance {
                    source: source.clone(),
                    target: b.clone(),
                    positions: Default::default(),
                }],
            });
            let extents = RelationshipExtents::admit(
                types,
                navigation,
                extents,
                &mut populations,
                1,
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap();
            let environment = ObjectEnvironment::new(closure).with_extents(extents);
            run(checked, bare, &a, &b, &environment);
        },
    );
}

#[test]
#[trace("FR-940-AC-86", "FR-390-AC-11")]
fn relationship_direction_and_field_cycles_use_different_edges() {
    with_orders("", |checked, bare, a, b, environment| {
        for (name, side, unique) in [
            ("Next", EndSide::Source, true),
            ("Previous", EndSide::Target, true),
            ("Litter", EndSide::Source, false),
        ] {
            let key = checked.checked().state_clause(name).unwrap().identity();
            let clause = bare
                .project_state_clause(key, name, fixture_bounds(), fixture_storage())
                .unwrap();
            let projection = clause.projection();
            assert!(
                (0..projection.nodes.len()).any(|index| matches!(
                    projection.kind(index),
                    Some(NodeKind::Navigate { near, unique: flag, .. })
                        if *near == side && *flag == unique
                )),
                "{name} near end and destination uniqueness"
            );
        }
        let key = checked.checked().state_clause("NoLoop").unwrap().identity();
        let clause = bare
            .project_state_clause(key, "NoLoop", fixture_bounds(), fixture_storage())
            .unwrap();
        let projection = clause.projection();
        assert!((0..projection.nodes.len()).any(|index| matches!(
            projection.kind(index),
            Some(NodeKind::ReachesEnd { near: EndSide::Source, role, .. }) if role == "next"
        )));
        assert!((0..projection.nodes.len()).all(|i| projection.population_bound(i).is_none()));
        for (object, first) in [(a, true), (b, false)] {
            for (clause, answer) in [
                ("Next", first),
                ("Previous", !first),
                ("Trail", first),
                ("NoLoop", first),
            ] {
                decide(checked, bare, clause, object, environment, answer);
            }
        }
    });
}

#[test]
#[trace("FR-380-AC-7", "FR-940-AC-86", "TC-1054")]
fn bounded_walks_refuse_before_the_first_charge_even_if_skipped() {
    with_orders(
        "bound OrdersBound on M::orders [2]
invariant SkipEnd using v on M::Order at current { true or reaches(self, self, next) }
invariant SkipField using v on M::Order at current { true or reaches(self, self, trail) }",
        |checked, bare, a, _, environment| {
            let orders = model_key("orders");
            let observed = |count| {
                environment.clone().with_population_sizes(BTreeMap::from([(
                    fsl_semantics::model::key::PopulationKey::from_declaration(&orders),
                    count,
                )]))
            };
            for name in ["NoLoop", "Trail", "SkipEnd", "SkipField"] {
                let key = checked.checked().state_clause(name).unwrap().identity();
                let term = bare
                    .project_state_clause(key, name, fixture_bounds(), fixture_storage())
                    .unwrap();
                let projection = term.projection();
                assert_eq!(
                    (0..projection.nodes.len())
                        .filter_map(|i| projection.population_bound(i))
                        .collect::<Vec<_>>(),
                    [(&orders, 2)],
                    "{name}"
                );
                decide(checked, bare, name, a, &observed(2), true);
                let funded = |facts: &AdmittedObservations| {
                    fsl_eval::simulation::test_route::with_ctx(|ctx| {
                        let bounds = ctx.bounds().clone();
                        let storage = ctx.builder().clone();
                        fsl_eval::value::evaluate_funded_state_clause(
                            bare,
                            name,
                            facts,
                            (&bounds, &storage),
                            ctx,
                        )
                        .unwrap()
                        .1
                    })
                };
                let at_limit = funded(&observations(checked, name, a, &observed(2)));
                assert!(
                    matches!(
                        at_limit.outcome,
                        FamilyOutcome::Evaluated(Outcome::Completed(Scalar::Boolean(true)))
                    ),
                    "{name}: {:?}",
                    at_limit.outcome
                );
                for (instant, expected) in [("current", 3), ("pre", 4), ("post", 5)] {
                    let mut facts = observations(
                        checked,
                        name,
                        a,
                        &observed(if instant == "current" { 3 } else { 2 }),
                    );
                    let mut other = facts.current.clone().unwrap();
                    other.environment = observed(if instant == "post" { 2 } else { 4 });
                    facts.pre = Some(other.clone());
                    other.environment = observed(5);
                    facts.post = Some(other);
                    let clause =
                        QualifiedName::unqualified(name, fixture_bounds(), fixture_storage())
                            .unwrap();
                    let source = fsl_eval::simulation::test_route::with_ctx(|ctx| {
                        checked.evaluate_clause(&clause, &facts, ctx).unwrap()
                    });
                    let package = fsl_eval::simulation::test_route::with_ctx(|ctx| {
                        bare.evaluate_clause(&clause, &facts, ctx).unwrap()
                    });
                    for answer in [source.evaluation, package.evaluation, funded(&facts)] {
                        let FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                            SemanticStop::Refused(refusal),
                        ))) = answer.outcome
                        else {
                            panic!("{name} {instant}: {:?}", answer.outcome);
                        };
                        assert_eq!(
                            refusal,
                            filament_exact::Refusal::CardinalityOutOfBound {
                                violation: filament_exact::BoundViolation::AboveMaximum,
                                kind: filament_exact::CollectionKind::Set,
                                bound: filament_exact::CardinalityBound::new(0, 2).unwrap(),
                                count: expected,
                            },
                            "{name} {instant}"
                        );
                    }
                }
            }
        },
    );
}

#[test]
#[trace("FR-940-AC-86", "FR-390-AC-11")]
fn upcast_keeps_the_let_bound_child_reference() {
    with_model("reference-upcast", str::to_owned, |checked, bare| {
        let key = checked.checked().state_clause("Invoke").unwrap().identity();
        let clause = bare
            .project_state_clause(key, "Invoke", fixture_bounds(), fixture_storage())
            .unwrap();
        let projection = clause.projection();
        let Some(NodeKind::Let { slot, body, .. }) = projection.kind(projection.root()) else {
            panic!("the child is bound before dispatch");
        };
        let Some(NodeKind::Dispatch { arguments, .. }) = projection.kind(*body) else {
            panic!("the receiver dispatches accept");
        };
        let [argument] = arguments.as_slice() else {
            panic!("accept has one argument")
        };
        assert!(matches!(projection.kind(*argument), Some(NodeKind::Local(read)) if read == slot));
        assert_eq!(
            projection.value_type(*argument),
            Some(&filament_exact::ValueType::Reference(owner(
                checked,
                "M::Widget"
            )))
        );
        let widget = reference(checked, "Invoke", "M::Widget", "base");
        let child = reference(checked, "Invoke", "M::Gadget", "child");
        let other = reference(checked, "Invoke", "M::Rock", "other");
        let fields = || {
            vec![
                (
                    "child",
                    FieldValue::Present(Scalar::Reference(child.clone())),
                ),
                (
                    "same",
                    FieldValue::Present(Scalar::Reference(widget.clone())),
                ),
                (
                    "other",
                    FieldValue::Present(Scalar::Reference(other.clone())),
                ),
            ]
        };
        let closure = ObjectClosure::new(
            checked.checked().scope().types(),
            [
                (widget.clone(), fields()),
                (child.clone(), fields()),
                (other.clone(), vec![]),
            ],
            &[],
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .unwrap();
        let environment = ObjectEnvironment::new(closure);
        decide(checked, bare, "Invoke", &widget, &environment, true);
        // A foreign model's literal body needs no body-location row.
        decide(checked, bare, "Invoke", &child, &environment, true);
    });
}

#[test]
#[trace("FR-390-AC-41")]
fn missing_dispatch_table_refuses_by_name_instead_of_using_the_declared_body() {
    let case = CASES
        .iter()
        .find(|case| case.name == "reference-upcast")
        .unwrap();
    let inputs = pool_with(case.documents);
    with_checked_emission(case.name, case.source, &inputs, case.supplies, |checked, emission, _| {
        let mut wire: Value = serde_json::from_slice(emission.package().bytes()).unwrap();
        let tables = wire["checked_term_data"]["dispatch_tables"].as_array_mut().unwrap();
        assert!(!tables.is_empty());
        tables.clear();
        // The selected function names are those of the tables' candidate
        // bodies, so a package without the tables carries none.
        wire["checked_term_data"]
            .as_object_mut()
            .unwrap()
            .remove("selected_function_names");
        let mut evidence = emission.evidence().clone();
        for (identity, document) in &inputs {
            evidence.insert_domain_package_document(identity.as_str(), document.to_json_bytes().into_boxed_slice()).unwrap();
        }
        let limits = V2ReadLimits::bounded(16_777_216);
        let bytes = serde_json::to_vec(&wire).unwrap();
        let CheckedPackageDispatchResult::AdmittedV2(admitted) = read_checked_package(&bytes, limits.for_ir(), &evidence) else {
            panic!("an absent row is distinct from an ill-formed table")
        };
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        let storage = fsl_replay_base::test_support::fixture_storage();
        let identities = fsl_package::identity_rows(emission, &admitted, bounds, storage)
            .expect("the emitted identity rows fit fixture bounds");
        let bare = BarePackage::new(&admitted).with_supply(BareSupply {
            identities: &identities,
            equality: None,
        }, bounds, storage).unwrap();
        let clause = checked.checked().state_clause("Invoke").unwrap().identity();
        let refusal = bare.project_state_clause(clause, "Invoke", bounds, storage).err().unwrap();
        assert!(matches!(&refusal, fsl_package::BareSelectionFailure::Unsupported(view)
            if matches!(view.reason(), fsl_package::UnsupportedReason::MissingOperationProjection { operation }
                if operation == "filament.op.model.dispatch_call")), "{refusal:?}");
        Ok(())
    }).unwrap();
}

#[test]
#[trace("FR-390-AC-41")]
fn history_projects_the_exact_member_of_an_executable_refinement() {
    with_model("refinement-rows", str::to_owned, |checked, bare| {
        let package = bare.package();
        let (declaration, term) = package
            .resolved_graph()
            .nodes
            .iter()
            .find_map(|node| {
                let CheckedTerm::Refinement { histories, .. } = package.term(&node.node_id)? else {
                    return None;
                };
                Some((&node.node_id, &histories[0].updates[0].expression))
            })
            .unwrap();
        let CheckedTerm::Reference { target } = term else {
            panic!("history expression reference")
        };
        let source = package
            .source_map()
            .iter()
            .find(|row| row.node_id == *target)
            .unwrap();
        let bounds = fixture_bounds();
        let storage = fixture_storage();
        let world = bare.world(bounds, storage).unwrap();
        let projection = bare
            .project_refinement_row(term, &source.regions[0], &world, bounds, storage)
            .unwrap();
        let Some(NodeKind::History {
            object_type, field, ..
        }) = projection.kind(projection.root())
        else {
            panic!("history access must remain a history node")
        };
        assert_eq!(object_type, &owner(checked, "M::ConfigVersion"));
        assert_eq!(field, "last");
        let view = bare.refinement(declaration).unwrap();
        assert_eq!(view.node(), declaration);
        assert_eq!(view.histories().len(), 1);
    });
}
