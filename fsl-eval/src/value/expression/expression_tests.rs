// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod tests {
    use super::*;
    use filament_eval::{EvalOutcome, FamilyOutcome};
    use filament_exact::Integer;
    use fsl_foundation::stop_record::{StopCause, StopRecord};
    use filament_semantic_value::catalog::Category;
    use filament_semantic_value::checking::CheckMode;
    use filament_semantic_value::checking::CheckingLimits;
    use fsl_forms::{Expression, FunctionDeclaration, TypeForm};
    use fsl_semantics::check::PackageDeclarations;
    use ix_trace_rs::trace;

    use super::native_allocation_tests::{test_bounds, test_context};

    /// FR-285-AC-3 (TC-769 step 3): `CallFailure::Input` exits 20 and
    /// `CallFailure::Fault` 30.
    #[trace("TC-769", "FR-285-AC-3")]
    #[test]
    fn tc_769_call_failures_exit_by_their_category() {
        let input = CallFailure::Input(InputRefusal::WrongValueKind { parameter: 0 });
        assert_eq!(input.category().exit_code(), 20);
        let fault = CallFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
            "S6a", "x",
        ));
        assert_eq!(fault.category().exit_code(), 30);
    }

    /// A membership query that reserved no storage is incomplete (exit 22),
    /// not a refused argument (exit 20) and not a fault.
    #[test]
    fn storage_failure_is_incomplete_not_a_refused_argument() {
        use filament_exact::{Needed, PhysicalStop, Stop, StorageClass};
        let stop = Stop::Physical(PhysicalStop::WorkspaceLimit {
            class: StorageClass::Builder,
            bound: 8,
            requested: Needed::Exact(16),
        });
        let record = filament_exact::StopRecord::from_kernel(stop, "storage.builder_bytes")
            .expect("a workspace limit has a canonical stop record");
        let stopped = CallFailure::Stopped(Box::new(record));
        assert_eq!(stopped.category(), Category::Incomplete);
        assert_eq!(stopped.category().exit_code(), 22);

        for stop in [
            Stop::Physical(PhysicalStop::Allocation { requested_bytes: 8 }),
            Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Exact(8),
            }),
        ] {
            let storage = CallFailure::Storage { parameter: 1, stop };
            assert_eq!(storage.category(), Category::Incomplete);
            assert_eq!(storage.category().exit_code(), 22);
        }
    }

    /// Each admission refusal maps to its catalog code: a missing name to
    /// `missing_declaration`, a wrong argument or role mapping to
    /// `invalid_runtime_input`, a dangling reference to `dangling_reference`.
    /// The enum's spelling equals the leaf's own `InputRefusal::code` string
    /// for every variant, so a backend reading the string agrees with FSL.
    #[test]
    fn input_refusal_code_maps_each_refusal_to_its_catalog_code() {
        use fsl_foundation::diagnostic::Code;
        let cases = [
            (
                InputRefusal::UnknownFunction("f".to_owned()),
                Code::MissingDeclaration,
            ),
            (
                InputRefusal::UnknownClause("c".to_owned()),
                Code::MissingDeclaration,
            ),
            (
                InputRefusal::Arity {
                    declared: 1,
                    supplied: 2,
                },
                Code::InvalidRuntimeInput,
            ),
            (
                InputRefusal::WrongValueKind { parameter: 0 },
                Code::InvalidRuntimeInput,
            ),
            (
                InputRefusal::DanglingReference { parameter: 0 },
                Code::DanglingReference,
            ),
            (
                InputRefusal::ObservationsMismatch,
                Code::InvalidRuntimeInput,
            ),
        ];
        for (refusal, code) in cases {
            assert_eq!(input_refusal_code(&refusal), code, "{refusal:?}");
            assert_eq!(code.as_str(), refusal.code(), "{refusal:?}");
        }
    }

    /// TC-384's own fixture: `id(x: Integer[0,10]): Integer[0,10] = x`.
    fn identity_function() -> FunctionDeclaration {
        let bound = || {
            TypeForm::builtin(
                fsl_forms::BuiltinType::Int,
                fsl_foundation::Span { start: 0, end: 0 },
            )
            .with_bounds(vec!["0".to_owned(), "10".to_owned()])
        };
        FunctionDeclaration::new(
            "id",
            vec![("x".to_owned(), bound())],
            bound(),
            None,
            Expression::name("x".to_owned()),
        )
    }

    /// TC-384 (FR-090-AC-3): the two S6a invariant breaks -- a consumed
    /// evaluation environment, and a checked identity the package does not
    /// resolve -- return `Err(InternalFault)` from the S6a seam itself
    /// (`ValueFunctionFamily::evaluate`), name stage `"S6a"`, carry category
    /// `Category::InternalFailure`, and never share one invariant
    /// identifier. Asserts `evaluate`'s own result directly, not
    /// `CheckedPackage::call`'s wrapping: the fault this test is about is
    /// produced entirely inside the seam, not by `call`'s own match arm.
    /// `EvaluationEnv`'s one real (non-test) constructor is `CheckedPackage::
    /// call`, which always builds a fresh one and calls `evaluate` exactly
    /// once, so reaching the consumed-environment and unknown-identity
    /// conditions here bypasses `call` the same way `family.rs`'s own
    /// `evaluate_faults_on_a_second_call_on_the_same_env` does.
    ///
    /// Previously: the consumed-environment case ended `CheckedPackage::
    /// call` in `unreachable!()`, and the unknown-identity case was folded
    /// into `InputRefusal::UnknownFunction` -- a purely internal invariant
    /// reported as an ordinary "no such function" input refusal to a caller
    /// who supplied nothing wrong. Neither survives this change.
    #[trace("FR-090-AC-3", "TC-384")]
    #[test]
    fn s6a_invariant_breaks_are_internal_faults_not_panics() {
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![identity_function()];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("id(x: Integer[0,10]): Integer[0,10] = x checks cleanly");
        let identity = graph
            .function_identity("id")
            .expect("id is declared in this package");
        let package = fsl_package::CheckedPackage::link(graph);
        let objects = ObjectEnvironment::default();

        // Steps 2-3: one evaluation environment, carrying the arguments
        // [3], consumed by a first, real S6a call.
        let mut env = family::EvaluationEnv::new(
            &package,
            &objects,
            vec![Value::Integer(Integer::from(3_i64))],
        );
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let first =
            fsl_semantics::check::ValueFunctionFamily::evaluate(&identity, &mut env, &mut ctx)
                .expect("the first call, with real arguments still present, evaluates cleanly");
        assert!(
            matches!(
                &first,
                EvalOutcome::Kernel(filament_exact::Outcome::Completed(Value::Integer(value)))
                    if *value == Integer::from(3_i64)
            ),
            "expected EvalOutcome::Kernel(Outcome::Completed(Integer(3))), got {first:?}",
        );

        // Step 4: a second S6a call on that same, now-consumed environment.
        let consumed_fault =
            fsl_semantics::check::ValueFunctionFamily::evaluate(&identity, &mut env, &mut ctx)
                .expect_err(
                    "a second call on the same env, arguments already consumed, must fault",
                );
        assert_eq!(consumed_fault.stage(), "S6a");
        assert_eq!(consumed_fault.category(), Category::InternalFailure);
        assert_eq!(
            consumed_fault.invariant(),
            "evaluation-environment-arguments-already-consumed"
        );

        // Step 5: a fresh environment, called with a NodeKey naming no
        // function in this package.
        let unknown_identity = crate::test_ids::node_key([0xAB]);
        let mut fresh_env = family::EvaluationEnv::new(&package, &objects, Vec::new());
        let unknown_fault = fsl_semantics::check::ValueFunctionFamily::evaluate(
            &unknown_identity,
            &mut fresh_env,
            &mut ctx,
        )
        .expect_err("an identity this package never declared must fault");
        assert_eq!(unknown_fault.stage(), "S6a");
        assert_eq!(unknown_fault.category(), Category::InternalFailure);
        assert_eq!(
            unknown_fault.invariant(),
            "checked-identity-not-resolved-by-package"
        );

        assert_ne!(
            consumed_fault.invariant(),
            unknown_fault.invariant(),
            "the two invariant identifiers must differ"
        );
    }

    /// TC-385 step 1: an exhaustive `match` with no `_` arm over the S6a
    /// family kind, one arm per `ReferenceEvaluation` family and no
    /// `Relation` arm. A new `S6aFamilyKind` variant fails this to compile
    /// (`E0004`), and a `Relation` variant cannot be added without an arm
    /// here naming it.
    fn s6a_family_name(family: S6aFamilyKind) -> &'static str {
        match family {
            S6aFamilyKind::Value => "Value",
            S6aFamilyKind::ProtocolClause => "ProtocolClause",
        }
    }

    /// TC-428 (FR-096-AC-15): `not x` over `x: Boolean`, called through the S6a
    /// seam with an Integer argument that admission would have refused, breaks
    /// the checked-program invariant. The kernel `CheckedInvariant` stop is an
    /// `Err(InternalFault)` naming `S6a`/`checked-program-invariant`, never an
    /// `Ok` evaluation carrying a refusal.
    #[trace("FR-096-AC-15", "TC-428")]
    #[test]
    fn checked_invariant_is_an_internal_fault_at_s6a() {
        let boolean = || {
            TypeForm::builtin(
                fsl_forms::BuiltinType::Boolean,
                fsl_foundation::Span { start: 0, end: 0 },
            )
        };
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![FunctionDeclaration::new(
                "flip",
                vec![("x".to_owned(), boolean())],
                boolean(),
                None,
                Expression::logical_not(Expression::name("x".to_owned())),
            )];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("flip(x: Boolean): Boolean = not x checks cleanly");
        let flip = graph.function_identity("flip").expect("flip is declared");
        let package = fsl_package::CheckedPackage::link(graph);
        let objects = ObjectEnvironment::default();
        let mut env = family::EvaluationEnv::new(
            &package,
            &objects,
            vec![Value::Integer(Integer::from(3_i64))],
        );
        let bounds = test_bounds();
        let mut ctx = test_context(&bounds);
        let fault = fsl_semantics::check::ValueFunctionFamily::evaluate(&flip, &mut env, &mut ctx)
            .expect_err("a checked-program invariant break is an internal fault");
        assert_eq!(fault.stage(), "S6a");
        assert_eq!(fault.category(), Category::InternalFailure);
        assert_eq!(fault.invariant(), "boolean-value-expected");
        assert_eq!(fault.kernel_cause(), None);
        assert_eq!(
            fault.catalog_code(),
            filament_semantic_value::catalog::CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken"
            ),
            "FR-096-AC-15 names the code runtime_invariant"
        );
        let expression = package
            .checker_record()
            .check_expression(
                vec![("x".to_owned(), ValueType::Boolean)],
                &Expression::logical_not(Expression::name("x".to_owned())),
                None,
                CheckMode::Linked,
                CheckingLimits::default(),
            )
            .unwrap();
        for call in [false, true] {
            for argument in [Value::Integer(Integer::from(3_i64)), Value::Boolean(true)] {
                let invalid = matches!(argument, Value::Integer(_));
                let mut ctx = test_context(&bounds);
                let result = if call {
                    let name =
                        QualifiedName::unqualified("flip", ctx.bounds(), ctx.builder()).unwrap();
                    package.call(&name, vec![argument], &objects, &mut ctx)
                } else {
                    package.evaluate(&expression, vec![argument], &objects, &mut ctx)
                };
                if invalid {
                    assert!(matches!(
                        result,
                        Err(CallFailure::Input(InputRefusal::WrongValueKind {
                            parameter: 0
                        }))
                    ));
                } else {
                    assert!(matches!(
                        result.unwrap().outcome,
                        FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                            Value::Boolean(false)
                        ))
                    ));
                }
            }
        }
    }

    /// An exhaustive match over all public `FamilyOutcome` arms.
    fn outcome_arm(outcome: &FamilyOutcome<Value>) -> &'static str {
        match outcome {
            FamilyOutcome::Evaluated(_) => "Evaluated",
            FamilyOutcome::FamilyEvaluated(_) => "FamilyEvaluated",
            FamilyOutcome::Stopped(_) => "Stopped",
        }
    }

    /// TC-385 (FR-090-AC-4): the S6a family kind has no `Relation` variant
    /// and the seam's family parameter has that type; `FamilyOutcome` has
    /// exactly two arms. Each S6a family kind, passed to the seam with a
    /// package that declares no item of that family, returns
    /// `Err(InternalFault)` naming S6a for the unresolved identity, not a
    /// panic. A declared identity passed through the same seam returns
    /// `FamilyOutcome::Evaluated`; `fsl-eval/tests/it/model_reference_queries.rs`'s
    /// TC-385 test takes the `FamilyEvaluated` arm through the seam.
    ///
    /// Also backs FR-062-AC-6's first sentence: that sentence is
    /// FR-090-AC-4 verbatim ("The Relation family has no evaluation hook,
    /// and S6a's input type admits no Relation node..."), so the test that
    /// demonstrates one demonstrates the other.
    #[trace("FR-090-AC-4", "TC-385", "FR-062-AC-6", "TC-160")]
    #[test]
    fn s6a_family_kind_admits_no_relation_and_family_outcome_has_two_arms() {
        let empty = fsl_package::CheckedPackage::link(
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
            .expect("an empty package checks cleanly"),
        );
        let objects = ObjectEnvironment::default();
        let undeclared = crate::test_ids::node_key([0xAB]);
        let bounds = test_bounds();
        for kind in S6aFamilyKind::ALL {
            let name = s6a_family_name(kind);
            let mut ctx = test_context(&bounds);
            let fault = match kind {
                S6aFamilyKind::Value => {
                    let mut env = family::EvaluationEnv::new(&empty, &objects, Vec::new());
                    evaluate_declaration(
                        kind,
                        &undeclared,
                        EvaluationTarget::Value(&mut env),
                        &mut ctx,
                    )
                }
                S6aFamilyKind::ProtocolClause => {
                    let mut env = s6a::protocol_clause::ProtocolClauseEnv::new(
                        &empty,
                        None,
                        &objects,
                        None,
                        Vec::new(),
                        s6a::separation::Trail::new(
                            ObservationIdentity {
                                authority: String::new(),
                                identity: String::new(),
                            },
                            None,
                        ),
                        filament_eval::SessionLimits::default(),
                    );
                    evaluate_declaration(
                        kind,
                        &undeclared,
                        EvaluationTarget::ProtocolClause(&mut env),
                        &mut ctx,
                    )
                }
            }
            .expect_err("a package that declares no item of the family resolves no identity");
            assert_eq!(fault.stage(), "S6a", "{name}");
            assert_eq!(fault.category(), Category::InternalFailure, "{name}");
            assert_eq!(
                fault.invariant(),
                "checked-identity-not-resolved-by-package",
                "{name}"
            );
        }

        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![identity_function()];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("id(x: Integer[0,10]): Integer[0,10] = x checks cleanly");
        let identity = graph
            .function_identity("id")
            .expect("id is declared in this package");
        let package = fsl_package::CheckedPackage::link(graph);
        let mut env = family::EvaluationEnv::new(
            &package,
            &objects,
            vec![Value::Integer(Integer::from(3_i64))],
        );
        let mut ctx = test_context(&bounds);
        let evaluation = evaluate_declaration(
            S6aFamilyKind::Value,
            &identity,
            EvaluationTarget::Value(&mut env),
            &mut ctx,
        )
        .expect("a declared identity evaluates");
        assert_eq!(outcome_arm(&evaluation.outcome), "Evaluated");
        let stopped = FamilyOutcome::<Value>::Stopped(StopRecord {
            cause: StopCause::Cancelled,
            setting: None,
            bound: None,
            needed: None,
            location: None,
            call_stack: Vec::new(),
            position: None,
            steps: None,
        });
        assert_eq!(outcome_arm(&stopped), "Stopped");
        assert!(
            matches!(
                &evaluation.outcome,
                FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(Value::Integer(value)))
                    if *value == Integer::from(3_i64)
            ),
            "{:?}",
            evaluation.outcome
        );
    }
}
