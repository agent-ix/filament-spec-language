// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use crate::check::test_exact::origin;
    use ix_trace_rs::trace;

    use super::*;

    /// Population metadata added by the canonical vocabulary integration
    /// joins the same table as other retained collections without dropping
    /// either declaration, any key segment, or either mapped entry.
    /// Provenance: QSL-1358, QSL-381; retained-field integration regression.
    #[test]
    fn protocol_population_types_debug_joins_the_shared_node_table() {
        use filament_exact::{NodeKey, PathSegment};
        let mut graph = depth_forms::declarations(depth_forms::Form::Add, 2)
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap();
        let leaf = crate::check::test_exact::node_key_of(
            "population_scope",
            vec![PathSegment::Text("population_leaf".into())],
            0,
        )
        .unwrap();
        let mut root = leaf.clone();
        for ordinal in 0..1_000 {
            root = crate::check::test_exact::node_key_of(
                "population_scope",
                vec![
                    PathSegment::Text("population_operand".into()),
                    PathSegment::Node(root),
                ],
                ordinal,
            )
            .unwrap();
        }
        let first = filament_checked::key::DeclarationKey::fixture("first_population");
        let second = filament_checked::key::DeclarationKey::fixture("second_population");
        graph.checked = std::sync::Arc::new(graph_with_population_types(
            std::collections::BTreeMap::from([
                (root.clone(), (first.clone(), Vec::new())),
                (leaf.clone(), (second.clone(), Vec::new())),
            ]),
        ));
        graph.model_roots.extend([root, leaf]);
        let text = format!("{graph:?}");
        let field = text
            .split("protocol_population_types: ")
            .nth(1)
            .unwrap()
            .split(", state_clauses: ")
            .next()
            .unwrap();
        assert!(
            field.starts_with("{#"),
            "population keys use table references: {field}"
        );
        assert!(field.contains(&format!("{first:?}")));
        assert!(field.contains(&format!("{second:?}")));
        assert!(
            !field.contains("NodeKey("),
            "no nested identity is repeated in the map: {field}"
        );
        assert_eq!(text.matches("population_scope:[").count(), 1_001);
        assert_eq!(text.matches("\"population_leaf\"").count(), 1);
    }

    /// A checked graph that holds `protocol_population_types` and nothing
    /// else.
    fn graph_with_population_types(
        protocol_population_types: filament_checked::PopulationTypes,
    ) -> filament_checked::CheckedGraph {
        use filament_checked::construct;
        construct::checked_graph(
            construct::graph_identity(),
            construct::CheckedGraphParts {
                package_name: "population_scope".to_owned(),
                scope: Default::default(),
                functions: Default::default(),
                dispatch_tables: Vec::new(),
                occurrences: construct::occurrence_map(Vec::new()),
                model_correspondence: construct::model_correspondence(),
                type_nodes: Default::default(),
                semantic_graph: construct::semantic_graph_projection(Vec::new()),
                node_keys: construct::node_key_table(Vec::new()),
                effective_limits: CheckingLimits::default(),
                model_selections: Vec::new(),
                protocol_population_types,
                state_clauses: Vec::new(),
                operation_clauses: Vec::new(),
                type_invariants: Vec::new(),
                terminals: Vec::new(),
                timed_models: Vec::new(),
                refinements: Vec::new(),
                protocols: Vec::new(),
                protocol_node_keys: Default::default(),
                temporal_clauses: Vec::new(),
                hyper_clauses: Vec::new(),
                step_relations: Vec::new(),
                state_graph_claims: Vec::new(),
                probabilistic: Default::default(),
                task_sets: Default::default(),
                operation_frames: Vec::new(),
                population_domains: Default::default(),
                population_bounds: Vec::new(),
                population_keys: Default::default(),
                declaration_keys: Default::default(),
                time_sources: Vec::new(),
                time_units: construct::time_unit_table(
                    false,
                    Default::default(),
                    Default::default(),
                ),
                model_packages: Default::default(),
                model_objects: Default::default(),
                model_owners: Default::default(),
                owner_types: Default::default(),
                object_types: Default::default(),
                object_nodes: Default::default(),
                claim_populations: Default::default(),
            },
        )
    }

    /// QSL-821: `type_admission` keeps the reached ceiling, so the
    /// refinement classifier can name it; a failure that is no ceiling keeps
    /// none.
    #[test]
    fn a_type_admission_ceiling_keeps_its_limit() {
        use filament_semantic_value::declaration::{
            DeclarationCause, EnvironmentError, EnvironmentFailure, EnvironmentLimit,
            EnvironmentLimitKind, InvalidDeclaration,
        };
        let ceiling = EnvironmentLimit::new(EnvironmentLimitKind::AncestorSteps, 5, 6);
        let expected = Some(Box::new(fsl_foundation::diagnostic::LimitExceeded::new(
            fsl_foundation::Setting::EnvironmentAncestorSteps,
            5,
            6,
        )));

        let CheckCause::TypeAdmission { code, limit, .. } =
            type_admission(EnvironmentError::Failure(EnvironmentFailure::Limit(ceiling)))
        else {
            panic!("expected a type admission cause");
        };
        assert_eq!(code, fsl_foundation::Code::StageLimitExceeded);
        assert_eq!(limit, expected);

        let refused = EnvironmentFailure::Refused(InvalidDeclaration {
            declaration: "Duplicate".to_owned(),
            cause: DeclarationCause::DuplicateKey,
        });
        let CheckCause::TypeAdmission { limit, .. } =
            type_admission(EnvironmentError::Failure(refused))
        else {
            panic!("expected a type admission cause");
        };
        assert_eq!(limit, None);
    }

    /// Shallow shared-owner control: moving original refusal payloads preserves
    /// their identity and order, and an escaped owner prevents later mutation.
    #[trace("FR-356-AC-14")]
    #[test]
    fn retained_refusal_sources_move_once_and_reject_mutation_after_sharing() {
        let graph = declarations(vec![FunctionDeclaration::new(
            "retained",
            Vec::new(),
            fsl_forms::TypeForm::builtin(
                fsl_forms::BuiltinType::Boolean,
                fsl_foundation::Span { start: 0, end: 0 },
            ),
            None,
            Expression::boolean(true),
        )])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("the actual checked graph");
        let refusals = ["first", "second"].map(|name| SemanticCheckRefusal {
            location: filament_semantic_value::location::ExpressionLocation::at(
                filament_semantic_value::location::ExpressionOwner::Expression,
                &[],
            ),
            cause: Box::new(CheckCause::MissingName(name.to_owned())),
        });
        let original_first = refusals[0].cause.as_ref() as *const CheckCause;
        let original_second = refusals[1].cause.as_ref() as *const CheckCause;
        let graph = graph.with_unit_refusals(Vec::from(refusals), None);
        let graph = graph
            .try_map_unit_refusals(|mut refusals| {
                refusals.reverse();
                (refusals, None)
            })
            .expect("the fresh graph moves its original payloads");
        assert!(std::ptr::eq(
            graph.unit_refusals()[0].cause.as_ref(),
            original_second
        ));
        assert!(std::ptr::eq(
            graph.unit_refusals()[1].cause.as_ref(),
            original_first
        ));

        let retained: Vec<_> = graph.retained_unit_refusals().collect();
        let called = std::cell::Cell::new(false);
        let graph = graph
            .try_map_unit_refusals(|_| {
                called.set(true);
                (Vec::new(), None)
            })
            .expect_err("an escaped source rejects mutation");
        assert!(
            !called.get(),
            "the rejected transform never receives the causes"
        );
        assert_eq!(graph.checked().package_name(), "test-package");
        assert_eq!(graph.unit_refusals().len(), 2);
        assert!(std::ptr::eq(
            graph.unit_refusals()[0].cause.as_ref(),
            original_second
        ));
        drop(graph);
        assert!(std::ptr::eq(retained[0].cause.as_ref(), original_second));
        assert!(std::ptr::eq(retained[1].cause.as_ref(), original_first));
        assert!(
            matches!(retained[0].cause.as_ref(), CheckCause::MissingName(name) if name == "second")
        );
        assert!(
            matches!(retained[1].cause.as_ref(), CheckCause::MissingName(name) if name == "first")
        );
    }

    fn declarations(functions: Vec<FunctionDeclaration>) -> PackageDeclarations {
        PackageDeclarations {
            functions,
            ..PackageDeclarations::new(
                family::fixtures::fixture_source(),
                "test-package",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        }
    }

    /// PR #300 review finding 1: a real composite declaration in
    /// `PackageDeclarations.types` becomes a real `CheckedTypeNode`,
    /// convertible through C-26, not only in `identity`'s own
    /// hand-constructed unit tests.
    ///
    /// FR-092-AC-12: the checked type node's id is the record's FR-092 node
    /// key, the key of its semantic-graph node, not the handle the caller
    /// passed to `CompositeDeclaration::new`.
    #[trace("TC-259", "FR-088-AC-7")]
    #[test]
    fn composite_declaration_becomes_a_real_checked_type_node() {
        use filament_exact::{NodeKey, Presence};
        use filament_semantic_value::declaration::FieldDeclaration;
        use filament_semantic_value::declaration::{
            CompositeDeclaration, CompositeShape, TypeEnvironment,
        };

        let field = FieldDeclaration::new("flag", ValueType::Boolean, Presence::Required);
        let key = crate::check::test_exact::node_key_of(
            "test-package".to_owned(),
            vec![filament_exact::PathSegment::Text(
                "Flagged-handle".to_owned(),
            )],
            0,
        )
        .unwrap();
        let composite =
            CompositeDeclaration::new(key.clone(), "Flagged", CompositeShape::Record(vec![field]));
        let types = crate::check::test_exact::type_environment([composite], []);
        let graph = PackageDeclarations {
            types,
            ..PackageDeclarations::new(
                family::fixtures::fixture_source(),
                "test-package",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("one record declaration checks cleanly");

        let nodes: Vec<&CheckedTypeNode> = graph.checked().checked_type_nodes().collect();
        assert_eq!(nodes.len(), 1, "exactly the one declared composite");
        let node = nodes[0].node();
        assert_ne!(node, key, "the caller's handle is not a node id");
        let declared = graph
            .semantic_graph()
            .node(node.clone())
            .expect("the checked type node's id is a graph node's key");
        assert_eq!(
            declared.declaration().map(|name| name[0].as_str()),
            Some("Flagged")
        );
        assert_eq!(graph.checked().checked_type_node(&node), Some(nodes[0]));
        assert!(graph.checked().checked_type_node(&key.clone()).is_none());
        assert_eq!(
            to_kernel_value_type(nodes[0], crate::check::test_exact::bounds(), crate::check::test_exact::storage())
                .expect("within the fixture limits"),
            filament_exact::ValueType::Composite(key)
        );
    }

    /// PR #300 review round 2 (HIGH-2): a package-qualified declared name
    /// (`"P::R"`, the FR-143 R-03 fixture convention, `tests/it/
    /// composite_values.rs`) gets a real checked type node -- the prior
    /// code silently dropped any composite whose declared name was not
    /// itself a single valid `Identifier` (no refusal, no diagnostic,
    /// `check()` still returning `Ok`, review round 2's own probe: "0
    /// checked type nodes, check returns Ok, no refusal or diagnostic").
    /// The node id is the record's FR-092 key (FR-092-AC-12), whose
    /// `declaration` carries the qualified name's segments.
    #[trace("TC-252", "FR-088-AC-9")]
    #[test]
    fn composite_type_node_for_a_qualified_declared_name() {
        use filament_exact::{NodeKey, Presence};
        use filament_semantic_value::declaration::FieldDeclaration;
        use filament_semantic_value::declaration::{
            CompositeDeclaration, CompositeShape, TypeEnvironment,
        };

        let field = FieldDeclaration::new("flag", ValueType::Boolean, Presence::Required);
        let key = crate::check::test_exact::node_key_of(
            "test-package".to_owned(),
            vec![filament_exact::PathSegment::Text("P::R-handle".to_owned())],
            0,
        )
        .unwrap();
        let composite =
            CompositeDeclaration::new(key.clone(), "P::R", CompositeShape::Record(vec![field]));
        let types = crate::check::test_exact::type_environment([composite], []);
        let graph = PackageDeclarations {
            types,
            ..PackageDeclarations::new(
                family::fixtures::fixture_source(),
                "test-package",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("a package-qualified declared name checks cleanly");

        let nodes: Vec<&CheckedTypeNode> = graph.checked().checked_type_nodes().collect();
        assert_eq!(
            nodes.len(),
            1,
            "a package-qualified declared name must still get a checked type node"
        );
        assert_ne!(nodes[0].node(), key);
        let declared = graph
            .semantic_graph()
            .node(nodes[0].node())
            .expect("the checked type node's id is a graph node's key");
        let name: Vec<&str> = declared
            .declaration()
            .unwrap_or_default()
            .iter()
            .map(|segment| segment.as_str())
            .collect();
        assert_eq!(name, ["P", "R"]);
    }

    /// PR #300 review round 2 (HIGH-1, L10): the enum/Sum companion to
    /// `composite_declaration_becomes_a_real_checked_type_node` above --
    /// round 1's own review named this as a real gap ("no real-`check()`
    /// test for the enum/Sum path"). A real `AdmittedEnumDeclaration`, admitted the
    /// same way `fsl-eval/tests/it/collection_algebra.rs`'s own fixtures build one,
    /// becomes a real `CheckedTypeNode::Sum` whose own node id is exactly
    /// `AdmittedEnumDeclaration::key()` -- the same identity `Typer::type_named`
    /// and every `EnumValue::declaration()` already resolve a reference
    /// against (FR-088-AC-7 step 4) -- and whose `VariantId`s are minted
    /// from that same key, never a second, parallel one (FR-088-AC-10).
    #[trace("TC-259", "FR-088-AC-7")]
    #[trace("TC-1339", "FR-534-AC-1")]
    #[test]
    fn enum_declaration_becomes_a_real_checked_type_node() {
        use crate::value::enumeration::{
            AdmittedEnumDeclaration, EnumDeclarationPreimage, EnumMemberPreimage,
        };
        use crate::value::semantic_node::{NodeOwner, OwnerSelection, OwnerSubject};
        use filament_exact::{NodeKey, PathSegment};
        use serde_json::json;

        let exec = crate::check::stage_exec::StageExec::roomy();
        let (bounds, storage) = (exec.bounds(), exec.storage());
        let owners = OwnerSelection::new([NodeOwner::Definition(OwnerSubject::new(
            "agent-ix",
            "example-model",
            "example-model",
        ))]);
        let declaration_json = json!({
            "version": "filament.enum-declaration-node/v1",
            "owner": {"kind": "definition", "authority": "agent-ix", "identity": "example-model", "package_name": "example-model"},
            "qualified_declaration": ["Example", "Status"],
            "ordered": false,
            "members": ["Active", "Closed"],
        });
        let declaration_preimage =
            EnumDeclarationPreimage::from_json(declaration_json, bounds, storage).unwrap();
        let declaration_key = NodeKey::construct(
            "example-model".to_owned(),
            vec![
                PathSegment::Text("Example".to_owned()),
                PathSegment::Text("Status".to_owned()),
            ],
            0,
            bounds,
            storage,
        )
        .unwrap();
        let declaration = AdmittedEnumDeclaration::admit(
            declaration_preimage,
            declaration_key.clone(),
            &owners,
            bounds,
            storage,
        )
        .unwrap();

        let members = ["Active", "Closed"]
            .into_iter()
            .map(|case| {
                let member_preimage =
                    EnumMemberPreimage::new(declaration.key(), case, bounds, storage).unwrap();
                let member_key = NodeKey::construct(
                    "example-model".to_owned(),
                    vec![
                        PathSegment::Text("Example".to_owned()),
                        PathSegment::Text("Status".to_owned()),
                        PathSegment::Text(case.to_owned()),
                    ],
                    0,
                    bounds,
                    storage,
                )
                .unwrap();
                declaration
                    .admit_member(&member_preimage, member_key, bounds, storage)
                    .unwrap()
            })
            .collect();

        let enums = vec![
            EnumBinding::new("Status".to_owned(), declaration, members, bounds, storage).unwrap(),
        ];
        let graph = PackageDeclarations {
            enums,
            ..PackageDeclarations::new(
                family::fixtures::fixture_source(),
                "test-package",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("one enum declaration checks cleanly");

        let mut checked_nodes = 0;
        let typer = Typer::new(
            &graph.scope,
            &graph.functions.signatures,
            CheckingLimits::default(),
            &mut checked_nodes,
            fsl_forms::ClauseKind::Body,
        );
        let declared = ValueType::Enum(graph.scope.enums()[0].shape());
        assert!(typer
            .check_declared_type(
                &declared,
                &filament_semantic_value::location::ExpressionLocation::at(
                    filament_semantic_value::location::ExpressionOwner::Expression,
                    &[1, 3]
                )
            )
            .is_ok());

        let nodes: Vec<&CheckedTypeNode> = graph.checked().checked_type_nodes().collect();
        assert_eq!(nodes.len(), 1, "exactly the one declared enum");
        assert_eq!(
            nodes[0].node(),
            declaration_key,
            "the checked type node's id must be the declaration's own existing key"
        );
        assert_eq!(
            graph.checked().checked_type_node(&declaration_key.clone()),
            Some(nodes[0])
        );

        let filament_exact::ValueType::Enum(ref shape) = to_kernel_value_type(nodes[0], crate::check::test_exact::bounds(), crate::check::test_exact::storage())
            .expect("within the fixture limits")
        else {
            panic!("the sum form must convert to ValueType::Enum");
        };
        for case in ["Active", "Closed"] {
            let variant = crate::value::enumeration::mint_variant_id(
                declaration_key.clone(),
                case,
                crate::check::test_exact::bounds(),
                crate::check::test_exact::storage(),
            )
            .unwrap();
            assert!(shape.variants().any(|held| held == &variant));
        }
    }

    /// PR #300 review finding 7: TC-249's own identity/occurrence-key
    /// mechanism, demonstrated through a real `check()` run rather than
    /// only a hand-built `DeclarationOccurrences` (`identity`'s own unit test keeps
    /// that mechanism coverage; this is the real-checker, adverse
    /// companion FR-088-AC-3 also names). This crate has no `claim`/
    /// `temporal`/`protocol` clause syntax yet (FR-088-CON-1 scopes clause
    /// identity to the identity/occurrence-key mechanism only, not the
    /// syntax that would produce one), so the closest real,
    /// checker-produced case of "one identity, two distinct occurrences"
    /// is two calls to the same function with the same arguments: the
    /// FR-093 call node's key hashes the callee's key and the arguments
    /// alone, never a resolved index or the caller's own identity, so both
    /// call sites share one node -- the same
    /// "structurally identical content shares one id" premise ADR-013 O-04
    /// states for clause identity -- while `check`'s own `DeclarationOccurrences`
    /// still gives each call site its own (role, ordinal), exactly O-07's
    /// shape.
    #[trace("TC-249", "FR-088-AC-3")]
    #[test]
    fn call_occurrences_of_the_same_callee_share_an_identity_and_disambiguate_by_occurrence_key() {
        fn literal_function(name: &str, body: Expression) -> FunctionDeclaration {
            FunctionDeclaration::new(
                name,
                Vec::new(),
                fsl_forms::TypeForm::builtin(
                    fsl_forms::BuiltinType::Boolean,
                    fsl_foundation::Span { start: 0, end: 0 },
                ),
                None,
                body,
            )
        }
        let call_helper = || Expression::call("helper".to_owned(), Vec::new());
        let graph = declarations(vec![
            literal_function("helper", Expression::boolean(true)),
            literal_function("caller_one", call_helper()),
            literal_function("caller_two", call_helper()),
        ])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("two callers of one no-argument function check cleanly");

        // Steps 2-3: both call sites mint the same identity, but distinct
        // occurrence keys.
        let call_identity = graph
            .semantic_graph()
            .nodes()
            .find(|node| node.semantic_form() == "call")
            .map(SemanticNode::key)
            .expect("the call node was lowered");
        assert_eq!(
            graph
                .semantic_graph()
                .nodes()
                .filter(|node| node.semantic_form() == "call")
                .count(),
            1,
            "both call sites lower to one node"
        );
        let first = origin("expression", 0);
        let second = origin("expression", 1);
        let first_location = graph
            .checked()
            .occurrences()
            .resolve(&call_identity.clone(), &first)
            .expect("the first call site was recorded")
            .clone();
        let second_location = graph
            .checked()
            .occurrences()
            .resolve(&call_identity.clone(), &second)
            .expect("the second call site was recorded")
            .clone();

        // Step 4: (identity, occurrence key) disambiguates what identity
        // alone cannot; a third, never-recorded ordinal resolves to
        // nothing rather than aliasing an existing occurrence.
        assert_ne!(
            first_location, second_location,
            "two distinct source occurrences must not collapse to one location"
        );
        let third = origin("expression", 2);
        assert_eq!(
            graph
                .checked()
                .occurrences()
                .resolve(&call_identity.clone(), &third),
            None
        );

        // Step 5 (adverse, R-05): renaming both callers changes their
        // *diagnostic* location text (each `Location` names its own
        // enclosing function, exactly as a diagnostic pointer should), but
        // leaves the shared call *identity* and both *occurrence keys*
        // (role, ordinal) unchanged -- display/diagnostic text is never
        // load-bearing for identity or the occurrence key that
        // disambiguates it, only for where a human-readable message points.
        let renamed = declarations(vec![
            literal_function("helper", Expression::boolean(true)),
            literal_function("renamed_caller_one", call_helper()),
            literal_function("renamed_caller_two", call_helper()),
        ])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("renaming the callers changes no checking outcome");
        assert!(
            renamed
                .checked()
                .occurrences()
                .resolve(&call_identity.clone(), &first)
                .is_some(),
            "the same call identity and first occurrence key still resolve after renaming"
        );
        assert!(
            renamed
                .checked()
                .occurrences()
                .resolve(&call_identity.clone(), &second)
                .is_some(),
            "the same call identity and second occurrence key still resolve after renaming"
        );
        assert_ne!(
            renamed
                .checked()
                .occurrences()
                .resolve(&call_identity, &first),
            Some(&first_location),
            "the diagnostic location's own embedded function name is expected to change"
        );
    }

    /// ADR-013 O-07 (FR-322): every node of a checked package's semantic
    /// graph has at least one source occurrence. A function with a
    /// parameter, a call and a conditional lowers type, parameter,
    /// expression and function nodes, and each is recorded.
    #[trace("TC-420", "FR-095-AC-1")]
    #[test]
    fn every_lowered_node_has_a_source_occurrence() {
        let boolean = || {
            fsl_forms::TypeForm::builtin(
                fsl_forms::BuiltinType::Boolean,
                fsl_foundation::Span { start: 0, end: 0 },
            )
        };
        let graph = declarations(vec![
            FunctionDeclaration::new(
                "helper",
                vec![("flag".to_owned(), boolean())],
                boolean(),
                None,
                Expression::name("flag".to_owned()),
            ),
            FunctionDeclaration::new(
                "caller",
                Vec::new(),
                boolean(),
                None,
                Expression::if_then_else(
                    Expression::boolean(true),
                    Expression::call("helper".to_owned(), vec![Expression::boolean(false)]),
                    Expression::boolean(false),
                ),
            ),
        ])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("a caller of a one-parameter function checks");
        let mut nodes = 0;
        for node in graph.semantic_graph().nodes() {
            nodes += 1;
            assert!(
                graph.occurrences.has(node.key()),
                "node {} ({}) has no source occurrence",
                crate::check::test_exact::key_text(&node.key()),
                node.semantic_form()
            );
        }
        assert!(nodes >= 5, "only {nodes} nodes lowered");
    }

    /// A resolved-signature entry keyed past `functions` stands in for no
    /// declaration, and is refused rather than ignored.
    #[test]
    fn an_out_of_range_resolved_signature_is_refused() {
        let mut resolved_signatures = check::ResolvedSignatures::default();
        resolved_signatures.insert(0, (Vec::new(), ValueType::Boolean));
        let refusals = PackageDeclarations {
            resolved_signatures,
            ..PackageDeclarations::new(
                family::fixtures::fixture_source(),
                "test-package",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("index 0 names no function");
        assert!(matches!(
            refusals.as_slice(),
            [SemanticCheckRefusal { cause, .. }] if matches!(
                cause.as_ref(),
                CheckCause::InvalidDispatchDeclaration(box_detail) if matches!(
                    **box_detail,
                InvalidDispatchDeclaration::ResolvedSignatureOutOfRange { index: 0 }
                )
            )
        ));
    }
}

/// FR-401-AC-3: `WrongSnapshotCause` lives in `filament-semantic-value`, and
/// `check` leaves no name for it.
///
/// ```compile_fail,E0432
/// use fsl_semantics_check::check::WrongSnapshotCause;
/// ```
///
/// A positive control: the surviving `CheckCause` still imports cleanly, so
/// the failure above is the removed name, not a broken module path.
///
/// ```
/// use fsl_semantics_check::check::CheckCause;
/// fn _use(_: Option<CheckCause>) {}
/// ```
#[cfg(doctest)]
use ix_trace_rs::trace;

#[cfg(doctest)]
#[trace("FR-401-AC-3")]
struct Fr401Ac3Doctests;
