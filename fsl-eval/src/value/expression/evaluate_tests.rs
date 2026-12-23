// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod tests {
    use super::super::s6a::ReferenceEvaluation;
    use super::super::QualifiedName;
    use super::*;
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use filament_checked::node::CheckedLiteral;
    use filament_semantic_value::catalog::Category;
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_forms::{Expression, FunctionDeclaration, TypeForm};
    use fsl_semantics::check::PackageDeclarations;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::dispatch::GeneralizationClosure;
    use fsl_semantics::model::domain_package::{
        DomainPackage, DomainPackageRecord, Extent, ObjectTypeRecord, PopulationRecord,
    };
    use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
    use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};
    use fsl_semantics::model::population::{
        admit_binding, AdmissionOutcome, AdmissionSteps, PopulationAdmissionLimits,
        PopulationDocument, PopulationMember,
    };
    use ix_trace_rs::trace;

    use crate::value::expression::native_allocation_tests::{
        fixture_collection, fixture_collection_type, fixture_copy, fixture_option,
        fixture_reference, test_bounds, test_context,
    };

    #[trace("FR-107-AC-23")]
    #[test]
    fn observed_unlocated_body_refuses_attribution_without_changing_native_evaluation() {
        use super::super::ConsequentObservationLimits;
        use filament_checked::CheckedBody;
        let package = fsl_package::CheckedPackage::link(
            {
                let mut declarations = PackageDeclarations::new(
                    fsl_semantics::check::fixture_source(),
                    "fixture".to_owned(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                );
                declarations.types =
                    crate::value::expression::native_allocation_tests::type_environment(
                        [crate::test_ids::declared_type()],
                        [],
                    )
                    .unwrap();
                declarations
            }
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .unwrap(),
        );
        let body = CheckedBody::from_nodes(vec![
            (
                NodeKind::Literal(CheckedLiteral(Value::Boolean(true))),
                ValueType::Boolean,
            ),
            (
                NodeKind::Literal(CheckedLiteral(Value::Boolean(true))),
                ValueType::Boolean,
            ),
            (
                NodeKind::Connective(
                    Connective::Implies,
                    ConnectiveOrigin::Authored,
                    CheckedBody::id_at(0),
                    CheckedBody::id_at(1),
                ),
                ValueType::Boolean,
            ),
        ]);
        let evaluator_body = &body;
        let run = |limits: Option<ConsequentObservationLimits>| {
            let objects = ObjectEnvironment::default();
            let bounds = test_bounds();
            let mut ctx = test_context(&bounds);
            let mut trail = Trail::new(
                super::super::s6a::separation::ObservationIdentity {
                    authority: "test".to_owned(),
                    identity: "current".to_owned(),
                },
                None,
            );
            trail.consequents = limits.map(ConsequentObservation::new);
            let (evaluation, trail) = Machine::new(
                package.checked().scope(),
                package.checked(),
                Some(package.clock_declaration_table()),
                &objects,
                &mut ctx,
                &[],
            )
            .with_trail(trail)
            .run_traced(evaluator_body.root(), 0, Vec::new())
            .unwrap();
            (evaluation, trail)
        };
        let (ordinary, ordinary_trail) = run(None);
        let (observed, observed_trail) = run(Some(ConsequentObservationLimits {
            retained_bytes: 10_000,
        }));
        for evaluation in [ordinary, observed] {
            assert!(matches!(
                evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
            ));
        }
        assert_eq!(ordinary_trail.decision(body.root().location()), Some(true));
        assert_eq!(observed_trail.decision(body.root().location()), Some(true));
        assert_eq!(
            observed_trail.consequents.as_ref().unwrap().events(),
            Err(ConsequentObservationRefusal::Attribution)
        );
    }

    // `TypeForm`'s span carries no identity (ADR-011 §2.2 row E2).
    const SPAN: fsl_foundation::Span = fsl_foundation::Span { start: 0, end: 0 };

    #[trace("FSpec-TC-235", "FSpec-FR-208-AC-11", "FSpec-FR-207-AC-8")]
    #[test]
    fn context_pre_reads_remap_the_receiver_and_emit_invocation_field_paths() {
        use super::super::s6a::separation::{
            InvocationBinding, ObservationIdentity, RuntimeValuePath, ValuePathStep,
            ValuePathSubject,
        };
        use filament_semantic_value::declaration::{FieldDeclaration, ObjectTypeDeclaration};
        use std::collections::BTreeMap;
        let context_type = crate::test_ids::effective_id([12]);
        let collection_type =
            filament_exact::CollectionType::new(CollectionKind::Sequence, ValueType::Integer, None);
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.types =
                crate::value::expression::native_allocation_tests::type_environment(
                    [crate::test_ids::declared_type()],
                    [ObjectTypeDeclaration::new(
                        context_type.clone(),
                        "Context",
                        vec![FieldDeclaration::new(
                            "items",
                            fixture_collection_type(&collection_type),
                            filament_exact::Presence::Required,
                        )],
                    )],
                )
                .unwrap();
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .unwrap();
        let package = fsl_package::CheckedPackage::link(graph);
        let field = || Expression::field(Expression::deref(Expression::name("self")), "items");
        let checked = package
            .checker_record()
            .check_clause_expression(
                vec![(
                    "self".to_owned(),
                    ValueType::Reference(context_type.clone()),
                )],
                &Expression::binary(fsl_forms::BinaryOperator::Equal, field(), field()),
                None,
                fsl_forms::ClauseKind::Postcondition,
                CheckMode::Kernel,
                CheckingLimits::default(),
            )
            .unwrap();
        let NodeKind::Equality(_, _, left, _) = checked.term().body().root().kind() else {
            panic!("checked equality");
        };
        let reads = BTreeMap::from([(
            checked.term().body().root().at(*left).location().clone(),
            filament_checked::model::observation::Observation::Pre,
        )]);
        let evaluator_checked = &checked;
        let reference = |universe| {
            fixture_reference(
                crate::test_ids::universe_id([universe]),
                context_type.clone(),
                "i1",
            )
        };
        let pre_receiver = reference(1).clone();
        let receiver = reference(2);
        let pre_items =
            fixture_collection(&collection_type, vec![Value::Integer(Integer::from(0_i64))]);
        let post_items =
            fixture_collection(&collection_type, vec![Value::Integer(Integer::from(1_i64))]);
        let objects = |reference, items: Value| {
            ObjectEnvironment::new(
                crate::value::expression::native_allocation_tests::fixture_closure(
                    package.checked().scope().types(),
                    [(reference, vec![("items", FieldValue::Present(items))])],
                    &[],
                )
                .unwrap(),
            )
        };
        let pre = objects(pre_receiver.clone(), fixture_copy(&pre_items));
        let post = objects(receiver.clone(), fixture_copy(&post_items));
        let identity = |name: &str| ObservationIdentity {
            authority: "test".to_owned(),
            identity: name.to_owned(),
        };
        for context in [true, false] {
            let mut trail = Trail::new(identity("q1"), Some(identity("p1")));
            trail.receiver = Some(receiver.clone());
            trail.receiver_pre = Some(pre_receiver.clone());
            trail.receiver_invocation = context.then(|| identity("i1"));
            let bounds = test_bounds();
            let mut ctx = test_context(&bounds);
            let (result, trail) = Machine::with_pre(
                package.checked().scope(),
                package.checked(),
                Some(package.clock_declaration_table()),
                &post,
                PreObservation {
                    pre_objects: Some(&pre),
                    reads: Some(&reads),
                },
                &mut ctx,
                &[],
            )
            .with_trail(trail)
            .run_traced(
                evaluator_checked.term().body().root(),
                checked.term().slots(),
                vec![Value::Reference(receiver.clone())],
            )
            .unwrap();
            assert!(matches!(
                result.outcome,
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false)))
            ));
            for (observation, object, value) in [
                ("p1", &pre_receiver, &pre_items),
                ("q1", &receiver, &post_items),
            ] {
                let subject = if context {
                    ValuePathSubject::Invocation {
                        invocation: InvocationIdentity::Observation(identity("i1")),
                        binding: InvocationBinding::Receiver,
                    }
                } else {
                    ValuePathSubject::Object(object.clone())
                };
                let step = if context {
                    ValuePathStep::Field("items".to_owned())
                } else {
                    ValuePathStep::Member("items".to_owned())
                };
                let actual = trail
                    .provenance(value)
                    .unwrap()
                    .path(0, ctx.bounds(), ctx.builder())
                    .expect("the fixture path is formed");
                let expected = RuntimeValuePath {
                    observation: identity(observation),
                    subject,
                    steps: vec![step],
                };
                let mut owner = fsl_foundation::budget::OutputAdmission::new(
                    fsl_foundation::budget::OutputAdmissionLimits {
                        projected_nodes: 1_000_000,
                    },
                );
                assert!(
                    fsl_foundation::runtime_value_path::runtime_value_path_equal(
                        &actual,
                        &expected,
                        ctx.bounds(),
                        ctx.builder(),
                        &mut owner
                    )
                    .expect("the complete fixture path comparison admits")
                );
            }
        }
    }

    /// The shared minimal one-type (`model.A`), one-population
    /// (`model.pop.p1`) domain package [`population_binding`] and
    /// [`population_function_package`] both normalize below (PR #334 review
    /// round 2, finding N5) -- deliberately not `tests/it/
    /// model_reference_queries.rs`'s richer `fixture_f1` (generalization,
    /// two object types), which that file's own `allInstances`/`lookup`
    /// source-form coverage needs and these evaluator-internal tests do
    /// not. `reference` distinguishes the two callers' own
    /// `DomainPackageRef::fixture` identities.
    fn domain_package(reference: &str) -> DomainPackage {
        DomainPackage::new(
            DomainPackageRef::fixture(reference),
            vec![
                DomainPackageRecord::ObjectType(ObjectTypeRecord {
                    key: DeclarationKey::fixture("model.A"),
                    interface_features: None,
                    abstract_type: false,
                    supertypes: Vec::new(),
                }),
                DomainPackageRecord::Population(PopulationRecord {
                    key: DeclarationKey::fixture("model.pop.p1"),
                    member_types: vec![DeclarationKey::fixture("model.A")],
                    extent: Extent::Closed,
                    symmetric: false,
                }),
            ],
        )
    }

    /// One admitted binding over [`domain_package`], for
    /// [`Machine::resolve_population`]'s own fault tests below.
    pub(super) fn population_binding(declared_maximum: Option<u64>) -> PopulationBinding {
        let domain_package = domain_package("bundle.qsl174-ac10");
        let (model_bounds, model_storage) = crate::test_support::context();
        let view = match normalize(
            &domain_package,
            ModelNormalizationLimits::UNLIMITED,
            &model_bounds,
            &model_storage,
        ) {
            NormalizeOutcome::Completed(view) => view,
            other => panic!("expected a completed effective view, got {other:?}"),
        };
        let document = PopulationDocument {
            model_identity: "test/orders".to_owned(),
            members: vec![PopulationMember {
                object: "a1".to_owned(),
                type_identity: DeclarationKey::fixture("model.A"),
                field_values: Vec::new(),
            }],
        };
        let mut admission = AdmissionSteps::new(PopulationAdmissionLimits::UNLIMITED);
        match admit_binding(
            &view,
            &document,
            &DeclarationKey::fixture("model.pop.p1"),
            GeneralizationClosure::Closed,
            declared_maximum,
            &mut admission,
            &model_bounds,
            &model_storage,
        ) {
            AdmissionOutcome::Admitted(binding) => binding,
            other => panic!("expected an admitted binding, got {other:?}"),
        }
    }

    /// A checked package declaring one `Value` function,
    /// `F(p: Population<M::A>[3]): Integer = size(allInstances<M::A>(p))`,
    /// over [`domain_package`] -- TC-391's own fixture. Returns the linked
    /// package and `F`'s checked identity, so a test can call
    /// [`fsl_semantics::check::ValueFunctionFamily::evaluate`] directly -- the S6a
    /// seam itself, bypassing `CheckedPackage::call`'s admission.
    pub(super) fn population_function_package(
    ) -> (fsl_package::CheckedPackage, filament_exact::NodeKey) {
        let domain_package = domain_package("bundle.qsl174-ac10-seam");
        let (model_bounds, model_storage) = crate::test_support::context();
        let view = match normalize(
            &domain_package,
            ModelNormalizationLimits::UNLIMITED,
            &model_bounds,
            &model_storage,
        ) {
            NormalizeOutcome::Completed(view) => view,
            other => panic!("expected a completed effective view, got {other:?}"),
        };
        let a = view
            .type_identities()
            .get(&DeclarationKey::fixture("model.A"))
            .cloned()
            .expect("model.A has a type-level effective declaration");
        let types = crate::value::expression::native_allocation_tests::type_environment(
            [],
            [
                filament_semantic_value::declaration::ObjectTypeDeclaration::new(
                    a,
                    "M::A",
                    Vec::new(),
                ),
            ],
        )
        .expect("one object type admits cleanly");
        let model = fsl_semantics::check::AdmittedModel::new(
            &domain_package,
            &view,
            &model_bounds,
            &model_storage,
        )
        .expect("the view is the domain package's own");
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.types = types;
            declarations.models = vec![model];
            declarations.functions = vec![FunctionDeclaration::new(
                "F",
                vec![(
                    "p".to_owned(),
                    TypeForm::new(fsl_forms::TypeFormHead::Population, SPAN)
                        .with_arguments(vec![TypeForm::name("M::A", SPAN)])
                        .with_bounds(vec!["3".to_owned()]),
                )],
                TypeForm::builtin(fsl_forms::BuiltinType::Integer, SPAN),
                None,
                Expression::size(
                    Expression::all_instances(
                        TypeForm::name("M::A", SPAN),
                        Expression::name("p".to_owned()),
                    ),
                    None,
                ),
            )];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("F(p: Population<M::A>[3]): Integer = size(allInstances<M::A>(p)) checks cleanly");
        let identity = graph
            .function_identity("F")
            .expect("F is declared in this package");
        (fsl_package::CheckedPackage::link(graph), identity)
    }

    /// TC-391 (FR-090-AC-10): a `Value::Population` argument whose id names
    /// no recorded binding, passed directly to the S6a seam
    /// (`ValueFunctionFamily::evaluate`) rather than through
    /// `CheckedPackage::call` -- the condition `call`'s own `validate`
    /// already refuses at admission (`InputRefusal::WrongValueKind`,
    /// TC-294/FR-089-AC-4) -- raises `Err(InternalFault)`
    /// naming stage `"S6a"` and this fault's own literal invariant
    /// identifier, never a panic and never `Ok(Evaluation { outcome:
    /// Outcome::Refused(_), .. })`.
    #[trace("FR-090-AC-10", "TC-391")]
    #[test]
    fn evaluate_bypassing_admission_with_an_unresolved_population_id_is_an_internal_fault() {
        let (package, identity) = population_function_package();
        let objects = ObjectEnvironment::default();
        let unresolved_id =
            crate::value::expression::native_allocation_tests::fixture_population_id(
                crate::test_ids::node_key([7]),
            );
        let mut env = crate::value::expression::family::EvaluationEnv::new(
            &package,
            &objects,
            vec![Value::Population(unresolved_id)],
        );
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let fault =
            fsl_semantics::check::ValueFunctionFamily::evaluate(&identity, &mut env, &mut ctx)
                .expect_err("an unresolved population id must fault, never evaluate");
        assert_eq!(fault.stage(), "S6a");
        assert_eq!(fault.category(), Category::InternalFailure);
        assert_eq!(
            fault.invariant(),
            "population-argument-unresolved-past-admission"
        );
    }

    /// TC-391 (FR-090-AC-10): the companion case, a `Value::Population`
    /// argument that resolves but whose binding's declared maximum (2)
    /// differs from `F`'s declared `Population<3>` -- also
    /// `Err(InternalFault)` from the S6a seam directly, with its own
    /// distinct literal invariant identifier.
    #[trace("FR-090-AC-10", "TC-391")]
    #[test]
    fn evaluate_bypassing_admission_with_a_population_maximum_mismatch_is_an_internal_fault() {
        let (package, identity) = population_function_package();
        let binding = population_binding(Some(2));
        let id = binding.population_id();
        let objects = ObjectEnvironment::default()
            .with_population(binding)
            .unwrap();
        let mut env = crate::value::expression::family::EvaluationEnv::new(
            &package,
            &objects,
            vec![Value::Population(id)],
        );
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let fault =
            fsl_semantics::check::ValueFunctionFamily::evaluate(&identity, &mut env, &mut ctx)
                .expect_err("a mismatched declared maximum must fault, never evaluate");
        assert_eq!(fault.stage(), "S6a");
        assert_eq!(fault.category(), Category::InternalFailure);
        assert_eq!(
            fault.invariant(),
            "population-argument-maximum-mismatch-past-admission"
        );
    }

    /// FR-883: `allInstances<T>(p)` follows the normal population evaluation
    /// path while a protocol clause is being evaluated. `reads: Some(_)`
    /// supplies the protocol evaluation context used by `Machine`.
    #[trace("TC-467")]
    #[test]
    fn all_instances_under_a_protocol_clause_evaluates() {
        let (package, _identity) = population_function_package();
        let graph = package.checked();
        let expression = package
            .checker_record()
            .check_expression(
                vec![("p".to_owned(), ValueType::Population(Some(3)))],
                &Expression::all_instances(
                    TypeForm::name("M::A", SPAN),
                    Expression::name("p".to_owned()),
                ),
                None,
                CheckMode::Linked,
                CheckingLimits::default(),
            )
            .expect("allInstances<M::A>(p) checks as a standalone expression");
        let binding = population_binding(Some(3));
        let population_id = binding.population_id();
        let objects = ObjectEnvironment::default()
            .with_population(binding)
            .expect("the admitted population binds cleanly")
            .with_population_completeness(std::collections::BTreeMap::from([(
                fsl_semantics::model::key::PopulationKey::decode("model.pop.p1".to_owned()),
                true,
            )]));
        let reads: std::collections::BTreeMap<
            Location,
            filament_checked::model::observation::Observation,
        > = std::collections::BTreeMap::new();
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let arguments = vec![Value::Population(population_id)];
        let evaluator_expression = &expression;
        let evaluation = Machine::with_pre(
            graph.scope(),
            graph,
            None,
            &objects,
            PreObservation {
                pre_objects: None,
                reads: Some(&reads),
            },
            &mut ctx,
            graph.dispatch_tables(),
        )
        .run(
            evaluator_expression.term().body().root(),
            expression.term().slots(),
            arguments,
        )
        .expect("population evaluation completes without an internal fault");
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Collection(values))) => {
                assert_eq!(values.elements().len(), 1);
            }
            other => panic!("expected one population member, got {other:?}"),
        }
    }

    /// FR-883-AC-2 (TC-2507): an absent `lookup` key under a protocol clause
    /// returns the ordinary absent-key result.
    #[trace("TC-2507", "FR-883-AC-2")]
    #[test]
    fn lookup_under_a_protocol_clause_evaluates() {
        use filament_semantic_value::absence::AbsenceMode;

        let (package, _identity) = population_function_package();
        let graph = package.checked();
        let (model_bounds, model_storage) = crate::test_support::context();
        let a = match normalize(
            &domain_package("bundle.qsl174-ac10-seam"),
            ModelNormalizationLimits::UNLIMITED,
            &model_bounds,
            &model_storage,
        ) {
            NormalizeOutcome::Completed(view) => view
                .type_identities()
                .get(&DeclarationKey::fixture("model.A"))
                .cloned()
                .expect("model.A has a type-level effective declaration"),
            other => panic!("expected a completed effective view, got {other:?}"),
        };
        let expression = package
            .checker_record()
            .check_expression(
                vec![
                    ("p".to_owned(), ValueType::Population(Some(3))),
                    ("r".to_owned(), ValueType::Reference(a.clone())),
                ],
                &Expression::lookup(
                    TypeForm::name("M::A", SPAN),
                    Expression::name("p".to_owned()),
                    Expression::name("r".to_owned()),
                    AbsenceMode::Refused,
                ),
                None,
                CheckMode::Linked,
                CheckingLimits::default(),
            )
            .expect("lookup<M::A>(p, r) absent Refused checks as a standalone expression");
        let binding = population_binding(Some(3));
        let population_id = binding.population_id();
        let universe = binding.universe().clone();
        let objects = ObjectEnvironment::default()
            .with_population(binding)
            .expect("the admitted population binds cleanly");
        let reads: std::collections::BTreeMap<
            Location,
            filament_checked::model::observation::Observation,
        > = std::collections::BTreeMap::new();
        let present_arguments = vec![
            Value::Population(population_id.clone()),
            Value::Reference(fixture_reference(universe.clone(), a.clone(), "a1")),
        ];
        let evaluator_expression = &expression;
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let present = Machine::with_pre(
            graph.scope(),
            graph,
            None,
            &objects,
            PreObservation {
                pre_objects: None,
                reads: Some(&reads),
            },
            &mut ctx,
            graph.dispatch_tables(),
        )
        .run(
            evaluator_expression.term().body().root(),
            expression.term().slots(),
            present_arguments,
        )
        .expect("a present lookup completes under the protocol context");
        match present.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Reference(reference))) => {
                assert_eq!(reference.object().as_str(), "a1");
            }
            other => panic!("expected the present population member, got {other:?}"),
        }

        let missing_arguments = vec![
            Value::Population(population_id.clone()),
            Value::Reference(fixture_reference(universe.clone(), a.clone(), "root")),
        ];
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let missing = Machine::with_pre(
            graph.scope(),
            graph,
            None,
            &objects,
            PreObservation {
                pre_objects: None,
                reads: Some(&reads),
            },
            &mut ctx,
            graph.dispatch_tables(),
        )
        .run(
            evaluator_expression.term().body().root(),
            expression.term().slots(),
            missing_arguments,
        )
        .expect("the absent lookup returns its family result, never an `Err`");
        match missing.outcome {
            FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) => {
                assert_eq!(cause.catalog_code().cause(), "absent-key");
            }
            other => panic!("expected the ordinary absent-key result, got {other:?}"),
        }

        let undefined_expression = package
            .checker_record()
            .check_expression(
                vec![
                    ("p".to_owned(), ValueType::Population(Some(3))),
                    ("r".to_owned(), ValueType::Reference(a.clone())),
                ],
                &Expression::lookup(
                    TypeForm::name("M::A", SPAN),
                    Expression::name("p".to_owned()),
                    Expression::name("r".to_owned()),
                    AbsenceMode::Undefined,
                ),
                None,
                CheckMode::Linked,
                CheckingLimits::default(),
            )
            .expect("lookup<M::A>(p, r) absent Undefined checks under the protocol context");
        let undefined_arguments = vec![
            Value::Population(population_id),
            Value::Reference(fixture_reference(universe, a, "root")),
        ];
        let evaluator_undefined_expression = &undefined_expression;
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let undefined = Machine::with_pre(
            graph.scope(),
            graph,
            None,
            &objects,
            PreObservation {
                pre_objects: None,
                reads: Some(&reads),
            },
            &mut ctx,
            graph.dispatch_tables(),
        )
        .run(
            evaluator_undefined_expression.term().body().root(),
            undefined_expression.term().slots(),
            undefined_arguments,
        )
        .expect("the absent lookup returns its family result, never an `Err`");
        match undefined.outcome {
            FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => {
                assert_eq!(cause.undefined_record().reason.as_str(), "absent-key");
            }
            other => panic!("expected the ordinary absent-key undefined result, got {other:?}"),
        }
    }

    /// SR-750 FND-013 (FR-107-evaluate-state-clauses-at-s6a.md:102-105): a
    /// `pre` read reached with no pre observation refuses `wrong_snapshot`/
    /// `wrong-anchor`, never silently falling back to `objects`
    /// (`self.objects`). Admission makes this unreachable for a
    /// well-formed selection (a `reads` entry marking a location `Pre`
    /// always comes with an attached `pre_objects`); this test bypasses
    /// admission the same way the two tests above do, to exercise the
    /// guard itself.
    #[trace("TC-467")]
    #[test]
    fn a_pre_read_with_no_pre_observation_refuses_wrong_anchor() {
        let a_with_field = fsl_semantics::model::domain_package::DomainPackage::new(
            filament_checked::model::domain_package::DomainPackageRef::fixture(
                "bundle.qsl278-fnd013",
            ),
            vec![
                fsl_semantics::model::domain_package::DomainPackageRecord::ObjectType(
                    fsl_semantics::model::domain_package::ObjectTypeRecord {
                        key: DeclarationKey::fixture("model.A"),
                        interface_features: None,
                        abstract_type: false,
                        supertypes: Vec::new(),
                    },
                ),
            ],
        );
        let (model_bounds, model_storage) = crate::test_support::context();
        let view = match normalize(
            &a_with_field,
            ModelNormalizationLimits::UNLIMITED,
            &model_bounds,
            &model_storage,
        ) {
            NormalizeOutcome::Completed(view) => view,
            other => panic!("expected a completed effective view, got {other:?}"),
        };
        let a = view
            .type_identities()
            .get(&DeclarationKey::fixture("model.A"))
            .cloned()
            .expect("model.A has a type-level effective declaration");
        let types = crate::value::expression::native_allocation_tests::type_environment(
            [],
            [
                filament_semantic_value::declaration::ObjectTypeDeclaration::new(
                    a.clone(),
                    "M::A",
                    vec![filament_semantic_value::declaration::FieldDeclaration::new(
                        "x",
                        filament_exact::ValueType::Integer,
                        filament_exact::Presence::Required,
                    )],
                ),
            ],
        )
        .expect("one object type with one field admits cleanly");
        let model = fsl_semantics::check::AdmittedModel::new(
            &a_with_field,
            &view,
            &model_bounds,
            &model_storage,
        )
        .expect("the view is the domain package's own");
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.types = types;
            declarations.models = vec![model];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("one type with one field checks cleanly");

        let expression = graph
            .check_expression(
                vec![("r".to_owned(), ValueType::Reference(a.clone()))],
                &Expression::field(
                    Expression::deref(Expression::name("r".to_owned())),
                    "x".to_owned(),
                ),
                None,
                CheckMode::Linked,
                CheckingLimits::default(),
            )
            .expect("deref(r).x checks as a standalone expression");
        // `reads` marks the Attribute node's own location `Pre`, but
        // `pre_objects` (below) is `None` -- exactly the caller-input
        // defect `objects_for` must now refuse rather than silently read
        // `objects` (the post/current environment) for.
        let reads: std::collections::BTreeMap<
            Location,
            filament_checked::model::observation::Observation,
        > = std::collections::BTreeMap::from([(
            expression.term().body().root().location().clone(),
            filament_checked::model::observation::Observation::Pre,
        )]);
        let objects = ObjectEnvironment::default();
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let arguments = vec![Value::Reference(fixture_reference(
            crate::test_ids::universe_id([9]),
            a,
            "a1",
        ))];
        let evaluator_expression = &expression;
        let evaluation = Machine::with_pre(
            graph.checked().scope(),
            graph.checked(),
            None,
            &objects,
            PreObservation {
                pre_objects: None,
                reads: Some(&reads),
            },
            &mut ctx,
            graph.checked().dispatch_tables(),
        )
        .run(
            evaluator_expression.term().body().root(),
            expression.term().slots(),
            arguments,
        )
        .expect("a family-owned refusal is `Ok(FamilyEvaluated)`, never an `Err`");
        match evaluation.outcome {
            FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) => {
                let code = cause.catalog_code();
                assert_eq!(code.code(), "wrong_snapshot");
                assert_eq!(code.cause(), "wrong-anchor");
            }
            other => panic!("expected FamilyEvaluated(Refused(_)), got {other:?}"),
        }
    }

    /// A protocol-clause `deref(r).x` over a stored object reads the object's
    /// field: with every read observed `Current`, `objects_for` reads the
    /// environment itself and no pre-observation is needed.
    #[trace("TC-467")]
    #[test]
    fn a_protocol_clause_deref_reads_the_field_of_a_stored_object() {
        let a_with_field = fsl_semantics::model::domain_package::DomainPackage::new(
            filament_checked::model::domain_package::DomainPackageRef::fixture(
                "bundle.qsl278-fnd008",
            ),
            vec![
                fsl_semantics::model::domain_package::DomainPackageRecord::ObjectType(
                    fsl_semantics::model::domain_package::ObjectTypeRecord {
                        key: DeclarationKey::fixture("model.A"),
                        interface_features: None,
                        abstract_type: false,
                        supertypes: Vec::new(),
                    },
                ),
            ],
        );
        let (model_bounds, model_storage) = crate::test_support::context();
        let view = match normalize(
            &a_with_field,
            ModelNormalizationLimits::UNLIMITED,
            &model_bounds,
            &model_storage,
        ) {
            NormalizeOutcome::Completed(view) => view,
            other => panic!("expected a completed effective view, got {other:?}"),
        };
        let a = view
            .type_identities()
            .get(&DeclarationKey::fixture("model.A"))
            .cloned()
            .expect("model.A has a type-level effective declaration");
        let types = crate::value::expression::native_allocation_tests::type_environment(
            [],
            [
                filament_semantic_value::declaration::ObjectTypeDeclaration::new(
                    a.clone(),
                    "M::A",
                    vec![filament_semantic_value::declaration::FieldDeclaration::new(
                        "x",
                        filament_exact::ValueType::Integer,
                        filament_exact::Presence::Required,
                    )],
                ),
            ],
        )
        .expect("one object type with one field admits cleanly");
        let model = fsl_semantics::check::AdmittedModel::new(
            &a_with_field,
            &view,
            &model_bounds,
            &model_storage,
        )
        .expect("the view is the domain package's own");
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.types = types;
            declarations.models = vec![model];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("one type with one field checks cleanly");

        let expression = graph
            .check_expression(
                vec![("r".to_owned(), ValueType::Reference(a.clone()))],
                &Expression::field(
                    Expression::deref(Expression::name("r".to_owned())),
                    "x".to_owned(),
                ),
                None,
                CheckMode::Linked,
                CheckingLimits::default(),
            )
            .expect("deref(r).x checks as a standalone expression");
        // Marking this location `Current` (never `Pre`) makes `reads.is_some()`
        // true (`is_protocol_clause`) while `objects_for` reads `objects`
        // itself, no `pre_objects` needed.
        let reads: std::collections::BTreeMap<
            Location,
            filament_checked::model::observation::Observation,
        > = std::collections::BTreeMap::from([(
            expression.term().body().root().location().clone(),
            filament_checked::model::observation::Observation::Current,
        )]);
        let reference = fixture_reference(crate::test_ids::universe_id([9]), a, "a1");
        let objects = ObjectEnvironment::new(
            crate::value::expression::native_allocation_tests::fixture_closure(
                graph.scope().types(),
                [(
                    reference.clone(),
                    vec![(
                        "x",
                        filament_exact::FieldValue::Present(Value::Integer(7_i64.into())),
                    )],
                )],
                &[],
            )
            .expect("one object with its one required field admits cleanly"),
        );
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let arguments = vec![Value::Reference(reference)];
        let evaluator_expression = &expression;
        let evaluation = Machine::with_pre(
            graph.checked().scope(),
            graph.checked(),
            None,
            &objects,
            PreObservation {
                pre_objects: None,
                reads: Some(&reads),
            },
            &mut ctx,
            graph.checked().dispatch_tables(),
        )
        .run(
            evaluator_expression.term().body().root(),
            expression.term().slots(),
            arguments,
        )
        .expect("deref(r).x over an admitted object completes");
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) => {
                assert_eq!(value, filament_exact::Integer::from(7_i64));
            }
            other => panic!("expected Evaluated(Completed(Integer(_))), got {other:?}"),
        }
    }

    /// FR-265 (FSpec FR-207's field and option-value selections): on the
    /// claim's own level, a record read from a stored object locates its
    /// field `items` at the record's path plus a `Field` step, and the
    /// payload of a present optional value stored there at that path plus
    /// an `OptionValue` step. A domain package declares no record-typed
    /// member, so no admitted snapshot stores a record; this drives
    /// `note_field` and `note_unwrapped` directly.
    #[trace("TC-740", "FR-265-AC-7")]
    #[test]
    fn a_stored_record_locates_its_field_and_an_option_its_payload() {
        use super::super::s6a::separation::{
            ObservationIdentity, RuntimeValuePath, ValuePathStep, ValuePathSubject,
        };
        use filament_semantic_value::declaration::{
            CompositeDeclaration, FieldDeclaration as DeclaredField,
        };
        let items_type =
            filament_exact::CollectionType::new(CollectionKind::Sequence, ValueType::Integer, None);
        let point = crate::test_ids::node_key([4]);
        let record = CompositeDeclaration::new(
            point.clone(),
            "Holder",
            CompositeShape::Record(vec![DeclaredField::new(
                "items",
                fixture_collection_type(&items_type),
                filament_exact::Presence::Required,
            )]),
        );
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.types =
                crate::value::expression::native_allocation_tests::type_environment([record], [])
                    .expect("one record admits");
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("the record checks");
        let package = fsl_package::CheckedPackage::link(graph);
        let objects = ObjectEnvironment::default();
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let observation = ObservationIdentity {
            authority: "test".to_owned(),
            identity: "current".to_owned(),
        };
        let mut machine = CheckedMachine::new(
            package.checked().scope(),
            package.checked(),
            Some(package.clock_declaration_table()),
            &objects,
            &mut ctx,
            &[],
        )
        .with_trail(Trail::new(observation.clone(), None));
        assert!(machine.enter_frame(0, Vec::new(), false, false).is_ok());

        let items = fixture_collection(&items_type, vec![Value::Integer(Integer::from(1_i64))]);
        let (fixture_bounds, fixture_storage) = crate::test_support::context();
        let stored = match filament_exact::from_admitted_slots(
            point,
            vec![FieldValue::Present(fixture_copy(&items))].into(),
            &fixture_bounds,
            &fixture_storage,
        ) {
            Outcome::Completed(stored) => stored,
            other => panic!("the fixture record forms: {other:?}"),
        };
        let Value::Composite(holder) = &stored else {
            panic!("a record value");
        };
        let object = fixture_reference(
            crate::test_ids::universe_id([1]),
            crate::test_ids::effective_id([2]),
            "o",
        );
        let trail = machine.trail.as_mut().unwrap();
        trail.record(
            &stored,
            Provenance::member(observation.clone(), object.clone(), "holder".to_owned()),
        );
        machine.note_field(holder, 0, &items).unwrap();
        let path = |steps: Vec<ValuePathStep>| RuntimeValuePath {
            observation: observation.clone(),
            subject: ValuePathSubject::Object(object.clone()),
            steps,
        };
        let trail = machine.trail.as_ref().unwrap();
        let actual = trail
            .provenance(&items)
            .expect("the fixture provenance is present")
            .path(0, &fixture_bounds, &fixture_storage)
            .expect("the fixture path is formed");
        let expected = path(vec![
            ValuePathStep::Member("holder".to_owned()),
            ValuePathStep::Field("items".to_owned()),
        ]);
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: 1_000_000,
            },
        );
        assert!(
            fsl_foundation::runtime_value_path::runtime_value_path_equal(
                &actual,
                &expected,
                machine.ctx.bounds(),
                machine.ctx.builder(),
                &mut owner
            )
            .expect("the complete fixture path comparison admits")
        );

        let option = fixture_option(fixture_collection_type(&items_type), fixture_copy(&items));
        let Value::Option(maybe) = &option else {
            panic!("an optional value");
        };
        let trail = machine.trail.as_mut().unwrap();
        trail.record(
            &option,
            Provenance::member(observation.clone(), object.clone(), "maybe".to_owned()),
        );
        let payload = fixture_copy(maybe.payload().unwrap());
        machine
            .note_unwrapped(maybe, &payload)
            .unwrap_or_else(|_| panic!("the unwrapped payload provenance is recorded"));
        let trail = machine.trail.as_ref().unwrap();
        let actual = trail
            .provenance(&payload)
            .expect("the fixture provenance is present")
            .path(0, &fixture_bounds, &fixture_storage)
            .expect("the fixture path is formed");
        let expected = path(vec![
            ValuePathStep::Member("maybe".to_owned()),
            ValuePathStep::OptionValue,
        ]);
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: 1_000_000,
            },
        );
        assert!(
            fsl_foundation::runtime_value_path::runtime_value_path_equal(
                &actual,
                &expected,
                machine.ctx.bounds(),
                machine.ctx.builder(),
                &mut owner
            )
            .expect("the complete fixture path comparison admits")
        );
    }
    /// FR-106 check 6.5: only a witnessed optional slot skips the checked
    /// construction; the same out-of-range integer in an unwitnessed slot,
    /// and a value of the wrong kind in any slot, is a broken invariant.
    #[trace("TC-465", "FR-106-AC-12")]
    #[test]
    fn project_relaxes_only_a_witnessed_optional_slot() {
        let range = ValueType::Int(
            crate::value::expression::native_allocation_tests::fixture_interval(0, 1000),
        );
        let optional = crate::test_support::built({
            let (bounds, storage) = crate::test_support::context();
            ValueType::option(range, &bounds, &storage)
        });
        let bounds = test_bounds();
        let ctx = test_context(&bounds);
        let outside = FieldValue::Present(Value::Integer(Integer::from(-1_i64)));
        assert!(CheckedMachine::project(
            &TypeEnvironment::default(),
            &outside,
            true,
            &optional,
            true,
            &ctx,
        )
        .is_ok());
        assert!(CheckedMachine::project(
            &TypeEnvironment::default(),
            &outside,
            true,
            &optional,
            false,
            &ctx,
        )
        .is_err());
        let wrong_kind = FieldValue::Present(Value::Boolean(true));
        assert!(CheckedMachine::project(
            &TypeEnvironment::default(),
            &wrong_kind,
            true,
            &optional,
            false,
            &ctx,
        )
        .is_err());
    }
    /// FR-106 check 6.5: an equality compares an out-of-type integer by
    /// value only when the operand reads a witnessed slot. Two integers
    /// outside `Int[0, 1000]` that no witnessed slot produced (here, passed
    /// in as arguments that bypass admission) still fault, whether or not
    /// an equal value was witnessed elsewhere.
    #[trace("TC-465", "FR-106-AC-12")]
    #[test]
    fn an_unwitnessed_out_of_type_operand_equal_to_a_witnessed_value_still_faults() {
        let (package, _identity) = population_function_package();
        let graph = package.checked();
        let range = ValueType::Int(
            crate::value::expression::native_allocation_tests::fixture_interval(0, 1000),
        );
        let expression = package
            .checker_record()
            .check_expression(
                vec![
                    ("x".to_owned(), crate::test_support::copy_type(&range)),
                    ("y".to_owned(), range),
                ],
                &Expression::binary(
                    fsl_forms::BinaryOperator::Equal,
                    Expression::name("x".to_owned()),
                    Expression::name("y".to_owned()),
                ),
                None,
                CheckMode::Linked,
                CheckingLimits::default(),
            )
            .expect("x = y checks as a standalone expression");
        let objects = ObjectEnvironment::default();
        let reads: std::collections::BTreeMap<
            Location,
            filament_checked::model::observation::Observation,
        > = std::collections::BTreeMap::new();
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let outside = || Value::Integer(Integer::from(-1_i64));
        let evaluator_expression = &expression;
        let fault = Machine::with_pre(
            graph.scope(),
            graph,
            None,
            &objects,
            PreObservation {
                pre_objects: None,
                reads: Some(&reads),
            },
            &mut ctx,
            graph.dispatch_tables(),
        )
        .run(
            evaluator_expression.term().body().root(),
            expression.term().slots(),
            vec![outside(), outside()],
        )
        .expect_err("operands outside their type with no witnessed read fault");
        assert_eq!(fault.invariant(), "checked-program-invariant");
        assert_eq!(
            fault.kernel_cause(),
            Some(filament_exact::CheckedInvariantCause::EqualityOperandSourceNotAdmitted)
        );
    }
    /// FR-265 records a decision for each authored `and`; the connectives a
    /// float ordering lowers to carry none, so a claim's trail holds exactly
    /// the authored decision.
    #[trace("TC-1091", "FR-397-AC-12")]
    #[test]
    fn a_float_ordering_records_no_decision_but_an_authored_connective_does() {
        use filament_exact::{FloatType, IeeeValue, IeeeWidth};
        use fsl_forms::BinaryOperator;
        use fsl_semantics::value::{admit_ieee_profile, DefinitionRole};
        let package = fsl_package::CheckedPackage::link(
            {
                let mut declarations = PackageDeclarations::new(
                    fsl_semantics::check::fixture_source(),
                    "fixture".to_owned(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                );
                declarations.types =
                    crate::value::expression::native_allocation_tests::type_environment(
                        [crate::test_ids::declared_type()],
                        [],
                    )
                    .unwrap();
                declarations.ieee_profile = Some(
                    admit_ieee_profile(&[DefinitionRole::IeeeProfile.reference()], &[]).unwrap(),
                );
                declarations
            }
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .unwrap(),
        );
        let double = ValueType::Float(FloatType::exact(IeeeWidth::Binary64));
        let ordering =
            |operator| Expression::binary(operator, Expression::name("f"), Expression::name("g"));
        let run = |expression: &Expression| {
            let checked = package
                .checker_record()
                .check_clause_expression(
                    vec![
                        ("f".to_owned(), crate::test_support::copy_type(&double)),
                        ("g".to_owned(), crate::test_support::copy_type(&double)),
                    ],
                    expression,
                    None,
                    fsl_forms::ClauseKind::Invariant,
                    CheckMode::Kernel,
                    CheckingLimits::default(),
                )
                .unwrap();
            let evaluator_checked = &checked;
            let objects = ObjectEnvironment::default();
            let bounds = test_bounds();
            let mut ctx = test_context(&bounds);
            let trail = Trail::new(
                super::super::s6a::separation::ObservationIdentity {
                    authority: "test".to_owned(),
                    identity: "current".to_owned(),
                },
                None,
            );
            let (evaluation, trail) = Machine::new(
                package.checked().scope(),
                package.checked(),
                Some(package.clock_declaration_table()),
                &objects,
                &mut ctx,
                &[],
            )
            .with_trail(trail)
            .run_traced(
                evaluator_checked.term().body().root(),
                checked.term().slots(),
                vec![
                    Value::Float(IeeeValue::binary64(0x3ff0_0000_0000_0000)),
                    Value::Float(IeeeValue::binary64(0x4000_0000_0000_0000)),
                ],
            )
            .unwrap();
            assert!(matches!(
                evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
            ));
            let mut nodes = vec![checked.term().body().root()];
            let mut decisions = Vec::new();
            while let Some(node) = nodes.pop() {
                let children: Vec<_> = match node.kind() {
                    NodeKind::Connective(_, _, left, right) => vec![*left, *right],
                    NodeKind::Not(operand) => vec![*operand],
                    _ => Vec::new(),
                };
                if matches!(node.kind(), NodeKind::Connective(..)) {
                    decisions.push(trail.decision(node.location()));
                }
                nodes.extend(children.into_iter().map(|child| node.at(child)));
            }
            decisions
        };
        // 1.0 < 2.0 and 1.0 <= 2.0: no connective carries a decision.
        for operator in [BinaryOperator::Less, BinaryOperator::LessOrEqual] {
            let decisions = run(&ordering(operator));
            assert!(!decisions.is_empty(), "the ordering lowers to connectives");
            assert!(decisions.iter().all(Option::is_none), "{decisions:?}");
        }
        // An authored `and` over two orderings records exactly its own
        // decision, the value of its left operand.
        let authored = Expression::binary(
            BinaryOperator::And,
            ordering(BinaryOperator::Less),
            ordering(BinaryOperator::Less),
        );
        let decisions = run(&authored);
        assert_eq!(decisions.iter().flatten().count(), 1, "{decisions:?}");
        assert!(decisions.contains(&Some(true)));
    }
    /// Whether a connective records a decision is read from its origin, not
    /// from where it sits. Every node of this body has one location, so an
    /// authored connective shares its left operand's.
    #[trace("TC-1091", "FR-397-AC-12", "FR-265-AC-10")]
    #[test]
    fn a_connective_records_a_decision_by_its_origin_not_its_location() {
        use filament_checked::CheckedBody;
        let package = fsl_package::CheckedPackage::link(
            {
                let mut declarations = PackageDeclarations::new(
                    fsl_semantics::check::fixture_source(),
                    "fixture".to_owned(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                );
                declarations.types =
                    crate::value::expression::native_allocation_tests::type_environment(
                        [crate::test_ids::declared_type()],
                        [],
                    )
                    .unwrap();
                declarations
            }
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .unwrap(),
        );
        let decision = |origin| {
            let literal = || {
                (
                    NodeKind::Literal(CheckedLiteral(Value::Boolean(true))),
                    ValueType::Boolean,
                )
            };
            let body = CheckedBody::from_nodes(vec![
                literal(),
                literal(),
                (
                    NodeKind::Connective(
                        Connective::And,
                        origin,
                        CheckedBody::id_at(0),
                        CheckedBody::id_at(1),
                    ),
                    ValueType::Boolean,
                ),
            ]);
            let evaluator_body = &body;
            assert_eq!(
                body.root().at(CheckedBody::id_at(0)).location(),
                body.root().location()
            );
            let objects = ObjectEnvironment::default();
            let bounds = test_bounds();
            let mut ctx = test_context(&bounds);
            let trail = Trail::new(
                super::super::s6a::separation::ObservationIdentity {
                    authority: "test".to_owned(),
                    identity: "current".to_owned(),
                },
                None,
            );
            let (_, trail) = Machine::new(
                package.checked().scope(),
                package.checked(),
                Some(package.clock_declaration_table()),
                &objects,
                &mut ctx,
                &[],
            )
            .with_trail(trail)
            .run_traced(evaluator_body.root(), 0, Vec::new())
            .unwrap();
            trail.decision(body.root().location())
        };
        assert_eq!(decision(ConnectiveOrigin::Authored), Some(true));
        assert_eq!(decision(ConnectiveOrigin::Synthesized), None);
    }

    /// FR-047-AC-6: an absent optional edge slot and an empty edge sequence
    /// have no outgoing edge, a sequence edge gives one edge per element in
    /// order, and no other edge shape or an absent required edge is admitted.
    #[trace("TC-130", "FR-047-AC-6")]
    #[test]
    fn absent_optional_and_empty_sequence_edges_have_no_outgoing_edge() {
        use crate::test_ids::{effective_id, universe_id};
        use filament_exact::{CollectionKind, CollectionType, FieldValue, Presence};

        let target = effective_id("Node");
        let reference =
            |object: &str| fixture_reference(universe_id("graph"), target.clone(), object);
        let edge_type = ValueType::Reference(target.clone());
        let sequence = |elements: &[&str]| {
            FieldValue::Present(fixture_collection(
                &CollectionType::new(
                    CollectionKind::Sequence,
                    crate::test_support::copy_type(&edge_type),
                    None,
                ),
                elements
                    .iter()
                    .map(|object| Value::Reference(reference(object)))
                    .collect(),
            ))
        };
        let targets = |field: &FieldDeclaration, slot: &FieldValue| {
            CheckedMachine::slot_edge_targets(field, slot).ok()
        };

        let optional = FieldDeclaration::new(
            "next",
            crate::test_support::copy_type(&edge_type),
            Presence::Optional,
        );
        assert_eq!(targets(&optional, &FieldValue::Absent), Some(Vec::new()));
        assert_eq!(targets(&optional, &FieldValue::Null), Some(Vec::new()));
        assert_eq!(
            targets(
                &optional,
                &FieldValue::Present(Value::Reference(reference("b")))
            ),
            Some(vec![reference("b")])
        );

        let required = FieldDeclaration::new(
            "parent",
            crate::test_support::copy_type(&edge_type),
            Presence::Required,
        );
        assert_eq!(targets(&required, &FieldValue::Absent), None);

        let kids = FieldDeclaration::new(
            "kids",
            fixture_collection_type(&CollectionType::new(
                CollectionKind::Sequence,
                crate::test_support::copy_type(&edge_type),
                None,
            )),
            Presence::Required,
        );
        assert_eq!(targets(&kids, &sequence(&[])), Some(Vec::new()));
        assert_eq!(
            targets(&kids, &sequence(&["b", "a"])),
            Some(vec![reference("b"), reference("a")]),
            "one edge per element, in order"
        );

        let set = FieldDeclaration::new(
            "tags",
            fixture_collection_type(&CollectionType::new(
                CollectionKind::Set,
                crate::test_support::copy_type(&edge_type),
                None,
            )),
            Presence::Required,
        );
        assert_eq!(targets(&set, &sequence(&["a"])), None);
    }

    /// The checked package of `d(n: Int[0, 1000000]): Integer = if n > 0
    /// then 1 + d(n - 1) else 0`, decreasing in `n`: a recursion deep enough
    /// that only cancellation ends it before it completes.
    fn deep_recursion_package() -> fsl_package::CheckedPackage {
        use fsl_forms::BinaryOperator;
        let n = || Expression::name("n".to_owned());
        let literal = |value: i64| Expression::integer(value);
        let range = TypeForm::builtin(fsl_forms::BuiltinType::Int, SPAN)
            .with_bounds(vec!["0".to_owned(), "1000000".to_owned()]);
        let body = Expression::if_then_else(
            Expression::binary(BinaryOperator::Greater, n(), literal(0)),
            Expression::binary(
                BinaryOperator::Add,
                literal(1),
                Expression::call(
                    "d".to_owned(),
                    vec![Expression::binary(
                        BinaryOperator::Subtract,
                        n(),
                        literal(1),
                    )],
                ),
            ),
            literal(0),
        );
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![FunctionDeclaration::new(
                "d",
                vec![("n".to_owned(), range)],
                TypeForm::builtin(fsl_forms::BuiltinType::Integer, SPAN),
                Some(n()),
                body,
            )];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("the decreasing recursion checks cleanly");
        fsl_package::CheckedPackage::link(graph)
    }

    /// A deadline observed while a checked recursion runs stops it with a
    /// location, a call stack and the dispatch it stopped at, and a fresh
    /// context asked to stop at that dispatch reports the same location, the
    /// same call stack and the same step. This is the one test that asserts an
    /// exact step count: both runs are one build on one context shape.
    #[trace("FR-286-AC-5", "FR-620-AC-6")]
    #[test]
    fn a_deadline_stop_of_a_recursion_replays_at_its_recorded_step() {
        use crate::context::EvalContext;
        use crate::value::expression::native_allocation_tests::{test_limits, TEST_SETTINGS};
        use crate::value::expression::CheckedPackageEvaluation as _;
        use core::num::NonZeroU64;
        use filament_eval::{FamilyOutcome, StopAtStep};
        use filament_exact::{Bounds, Cancel, CancelCause, Outcome, Stop};
        use std::time::Duration;

        let package = deep_recursion_package();
        let objects = ObjectEnvironment::default();
        let depth = || vec![Value::Integer(Integer::from(1_000_000_i64))];
        let stop_of = |evaluation: &filament_eval::Evaluation| match &evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled { cause })) => *cause,
            other => panic!("the recursion stops on cancellation, got {other:?}"),
        };

        let cancel = Cancel::new();
        let bounds = Bounds::new(*test_bounds().limits(), cancel.clone());
        let (started, running) = std::sync::mpsc::channel();
        let tripper = std::thread::spawn({
            let cancel = cancel.clone();
            move || {
                running.recv().expect("the evaluation announces its start");
                std::thread::sleep(Duration::from_millis(20));
                cancel.cancel(CancelCause::Deadline);
            }
        });
        let mut live = EvalContext::route_root(&bounds, test_limits(), TEST_SETTINGS);
        let name = QualifiedName::unqualified("d", live.bounds(), live.builder())
            .expect("a function name is an identifier");
        started.send(()).expect("the tripping thread is waiting");
        let stopped = package
            .call(&name, depth(), &objects, &mut live)
            .expect("the call runs");
        tripper.join().expect("the tripping thread finishes");
        assert_eq!(stop_of(&stopped), CancelCause::Deadline);
        let recorded = stopped
            .stop
            .as_deref()
            .expect("a stopped evaluation carries its stop record");
        // The evaluation carries the expression location; its stop record names
        // the call stack and step (FR-286-AC-5), not a checked occurrence.
        assert!(stopped.location.is_some(), "the stop is located");
        assert!(!recorded.call_stack.is_empty(), "the stop has a call stack");
        assert!(
            recorded.steps.is_some_and(|steps| steps >= 1),
            "the stop is numbered"
        );

        let fresh = test_bounds();
        let step = NonZeroU64::new(recorded.steps.expect("a diagnostic step is present"))
            .expect("dispatches are numbered from 1");
        let mut replay =
            EvalContext::route_root(&fresh, test_limits(), TEST_SETTINGS).stopping_at(StopAtStep {
                step,
                cause: CancelCause::Deadline,
            });
        let name = QualifiedName::unqualified("d", replay.bounds(), replay.builder())
            .expect("a function name is an identifier");
        let replayed = package
            .call(&name, depth(), &objects, &mut replay)
            .expect("the replayed call runs");
        assert_eq!(stop_of(&replayed), CancelCause::Deadline);
        let reproduced = replayed
            .stop
            .as_deref()
            .expect("the replayed evaluation carries its stop record");
        assert_eq!(replayed.location, stopped.location);
        assert_eq!(reproduced.call_stack, recorded.call_stack);
        assert_eq!(reproduced.steps, recorded.steps);
        assert_eq!(reproduced, recorded);
    }
}
