// SPDX-License-Identifier: AGPL-3.0-or-later
//! Integration tests for check-owned clock declaration publication.

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use crate::check::{test_support::ZeroRewardEvaluator, PackageDeclarations};
    use crate::model::intake::SelectedModels;
    use crate::check::SourceCheckedGraph;
    use filament_checked::key::DeclarationKey;
    use filament_exact::{Identifier, NodeKey};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_semantics_model::model::clock_reference::identity::DeclarationScope;
    use fsl_semantics_model::model::clock_reference::normalization::*;
    use fsl_semantics_value::value::identity::SourceOwner;
    use ix_trace_rs::trace;

    fn source_graph() -> SourceCheckedGraph {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let text = "language \"ix:native\" edition \"1-draft\";
            profile t = \"filament.temporal.complete/v1\";
            dimension Time; unit ms : Time = rational(1, 1);
            record W { c: Clock; }
            object O { w: W; d: Clock; }
            time O dense unit ms;";
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "clock-table"),
            "clocks.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("source clock fixture parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let forms = fsl_forms::build_unit(&parsed).expect("source clock forms");
        let mut declarations = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "clock-table-test".to_owned(),
            forms,
            SelectedModels::fixture_entries(Vec::new()),
            Vec::new(),
        )
        .expect("source clock declarations");
        let pending = declarations
            .link_dispatch(crate::model::accounting::ModelNormalizationLimits::default())
            .expect("source dispatch links");
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &ZeroRewardEvaluator,
            )
            .map_err(|refusals| pending.report(refusals))
            .expect("source clocks check and publish their table")
    }

    #[trace("FR-1040-AC-9", "TC-3084")]
    #[test]
    fn checked_source_publishes_full_original_member_chains() {
        let graph = source_graph();
        let table = graph.clock_declaration_table();
        assert_eq!(table.entries().count(), 2);
        let nested = table
            .entries()
            .find(|(_, origin)| origin.0.len() == 2)
            .expect("nested record clock retains two original fields");
        let names: Vec<_> = nested
            .1
             .0
            .iter()
            .map(|member| match member {
                OriginalClockMemberOrigin::Source { qualified_name, .. } => qualified_name
                    .iter()
                    .map(Identifier::as_str)
                    .collect::<Vec<_>>(),
                other => panic!("source provenance was lost: {other:?}"),
            })
            .collect();
        assert_eq!(names, [vec!["O", "w"], vec!["W", "c"]]);
        let alias_view = ClockDeclarationTable::from_entries(
            table
                .entries()
                .chain(table.entries())
                .map(|(template, origin)| (template.clone(), origin.clone())),
        )
        .expect("repeated authenticated aliases are one view");
        assert_eq!(alias_view.entries().count(), 2);
        let shared = table.clone();
        assert!(table.shares_storage_for_test(&shared));
    }

    #[trace("FR-1040-AC-9", "TC-3084")]
    #[test]
    fn collision_names_both_checked_origins_and_returns_no_table() {
        let graph = source_graph();
        let entries: Vec<_> = graph.clock_declaration_table().entries().collect();
        let (template, first) = entries[0];
        let (_, second) = entries[1];
        assert_ne!(first, second, "fixture has distinct original declarations");
        let error = ClockDeclarationTable::from_entries([
            (template.clone(), first.clone()),
            (template.clone(), second.clone()),
        ])
        .expect_err("distinct original chains cannot share a normalized identity");
        assert_eq!(&error.first, first);
        assert_eq!(&error.second, second);
        let cause = crate::check::CheckCause::DuplicateClockDeclaration(Box::new(error));
        assert_eq!(
            cause.code(),
            fsl_foundation::diagnostic::Code::ConflictingDeclaration
        );
        assert_eq!(cause.cause(), Some("duplicate-declaration"));
        let mut other = template.clone();
        let DeclarationScope::Source { identity, .. } = &mut other.scope else {
            panic!("source fixture");
        };
        *identity = "independent-unit".to_owned();
        let distinct = ClockDeclarationTable::from_entries([
            (template.clone(), first.clone()),
            (other, second.clone()),
        ])
        .expect("identical paths in different authenticated scopes coexist");
        assert_eq!(distinct.entries().count(), 2);
    }

    #[trace("FR-1040-AC-9", "TC-3084")]
    #[test]
    fn complete_ownership_ambiguity_retains_both_original_source_units() {
        let facts: Vec<_> = ["first", "second"]
            .into_iter()
            .map(|authority| SourceDeclarationFact {
                owner: SourceOwner::new(authority, "shared-identity").expect("source owner"),
                node: NodeKey::new(
                    "checked",
                    vec![filament_exact::PathSegment::Text(authority.to_owned())],
                    0,
                )
                .expect("transient typed join key"),
                name: vec![Identifier::new("W").expect("qualified declaration")],
                original: None,
            })
            .collect();
        let declarations = SourceDeclarations::from_facts(facts).expect("two authenticated units");
        assert_eq!(
            declarations
                .row_scope("W")
                .expect("no global short-name lookup"),
            None
        );
        let error = declarations
            .row_scope("ix://shared-identity/W")
            .expect_err("one full rendering cannot select either authenticated source unit");
        let ClockDeclarationResolutionError::Ambiguous(ambiguity) = error else {
            panic!("ownership ambiguity must retain its typed refusal");
        };
        let authorities: Vec<_> = [&ambiguity.first, &ambiguity.second]
            .into_iter()
            .map(|origin| match origin {
                OriginalClockMemberOrigin::Source { owner, .. } => owner.authority(),
                other => panic!("source provenance was lost: {other:?}"),
            })
            .collect();
        assert_eq!(authorities, ["first", "second"]);
        let cause = crate::check::CheckCause::AmbiguousClockDeclaration(ambiguity);
        assert_eq!(
            cause.code(),
            fsl_foundation::diagnostic::Code::AmbiguousDeclaration
        );
        assert_eq!(cause.cause(), Some("ambiguous-name"));
    }
    #[trace("FR-226-AC-9", "FR-226-AC-13")]
    #[test]
    fn borrowed_catalog_scope_query_preserves_actual_source_and_model_provenance() {
        struct Owner<'a> {
            owner: &'a fsl_foundation::budget::DiagnosticBudget,
            first: Option<fsl_foundation::budget::BudgetStop>,
        }
        impl<'a> Owner<'a> {
            fn new(owner: &'a fsl_foundation::budget::DiagnosticBudget) -> Self {
                Self { owner, first: None }
            }
            fn admit(
                &mut self,
                result: Result<(), fsl_foundation::budget::BudgetStop>,
            ) -> Result<(), filament_exact::ReservationDenied> {
                if self.first.is_some() {
                    return Err(filament_exact::ReservationDenied);
                }
                result.map_err(|original| {
                    self.first = Some(original);
                    filament_exact::ReservationDenied
                })
            }
        }
        impl filament_exact::Reservation for Owner<'_> {
            fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
                self.admit(self.owner.retain(u64::try_from(bytes).unwrap()))
            }
        }
        impl filament_exact::IntegerDecimalBudget for Owner<'_> {
            fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
                if self.first.is_some() {
                    return Err(filament_exact::ReservationDenied);
                }
                self.admit(
                    self.owner.charge(
                        filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                            .work(filament_exact::Integer::from(units)),
                    ),
                )
            }
        }
        let graph = source_graph();
        let source = graph.clock_declaration_table().source_declarations();
        assert!(!source.declarations_for_test().is_empty());
        let request = filament_exact::Cancel::new();
        let limits = filament_exact::ScalarLimits {
            integer_bits: 1024,
            decimal_digits: 1024,
            scale_expansion: 1024,
            text_input_bytes: 1_000_000,
            text_scalars: 1_000_000,
            normalized_scalars: 1_000_000,
            unit_edges: 1024,
            value_occurrences: 1_000_000,
            work_units: 1_000_000,
            result_units: 1_000_000,
            projection_bytes: 1_000_000,
        };
        for (key, scope) in source.declarations_for_test() {
            let owner = fsl_foundation::budget::DiagnosticBudget::new(0, limits, &request);
            let actual = source
                .catalog_scope_parts_with(&key.package, &key.node, &mut Owner::new(&owner))
                .unwrap();
            assert_eq!(actual, source.catalog_scope(key));
            assert_eq!(actual, Some(scope));
            assert!(matches!(scope, DeclarationScope::Source { .. }));
            assert_eq!(
                owner.usage().retained_bytes,
                0,
                "borrowed query materializes no descriptor/key/scope copy"
            );
            assert!(owner.usage().work_units > 0);
        }
        let node = NodeKey::new(
            "fixture",
            vec![filament_exact::PathSegment::Text("model".to_owned())],
            0,
        )
        .unwrap();
        let key = DeclarationKey {
            package: "selected/model".to_owned(),
            node: "ix://selected/model/Cell".to_owned(),
        };
        let model = SourceDeclarations::default().with_model_declarations([(node, key.clone())]);
        let owner = fsl_foundation::budget::DiagnosticBudget::new(0, limits, &request);
        let expected = model.catalog_scope(&key);
        assert!(matches!(expected, Some(DeclarationScope::Model { .. })));
        assert_eq!(
            model
                .catalog_scope_parts_with(&key.package, &key.node, &mut Owner::new(&owner))
                .unwrap(),
            expected
        );
        assert!(model
            .catalog_scope_parts_with("unselected/model", &key.node, &mut Owner::new(&owner))
            .unwrap()
            .is_none());
        assert_eq!(owner.usage().retained_bytes, 0);
        let stopped = fsl_foundation::budget::DiagnosticBudget::new(
            0,
            filament_exact::ScalarLimits {
                work_units: 0,
                ..limits
            },
            &request,
        );
        let mut caller = Owner::new(&stopped);
        assert!(matches!(
            model.catalog_scope_parts_with(&key.package, &key.node, &mut caller),
            Err(crate::model::object_environment::ReferenceOriginProjectionError::Denied)
        ));
        assert!(
            matches!(&caller.first, Some(fsl_foundation::budget::BudgetStop::Accounting(original)) if original.limit_kind == filament_exact::LimitKind::WorkUnits && original.limit == 0 && original.consumed == 0)
        );
        stopped.cancel(filament_exact::CancelCause::Requested);
        assert!(model
            .catalog_scope_parts_with(&key.package, &key.node, &mut caller)
            .is_err());
        assert!(
            matches!(&caller.first, Some(fsl_foundation::budget::BudgetStop::Accounting(original)) if original.limit_kind == filament_exact::LimitKind::WorkUnits)
        );
        assert_eq!(stopped.usage().work_units, 0);
        assert_eq!(stopped.usage().retained_bytes, 0);
    }
    #[trace("FR-1040-AC-9", "FR-226-AC-9", "FR-226-AC-13")]
    #[test]
    fn checked_type_scope_query_preserves_original_policy_without_declared_key_copies() {
        use crate::model::clock_reference::{
            is_declared_owner_scope, is_declared_owner_scope_with_budget, DeclaredClockPlaces,
        };
        use crate::model::footprint::FootprintBudget;
        use filament_exact::{
            EffectiveId, Integer, IntegerDecimalBudget, NodeKeyConstructionError, ObjectReference,
            Reservation, ReservationDenied, ScalarLimits, UnitId, Value, ValueType,
        };
        use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticPreparationBudget};
        struct Owner<'a> {
            owner: &'a DiagnosticBudget,
            first: Option<BudgetStop>,
        }
        impl Owner<'_> {
            fn admitted(
                &mut self,
                result: Result<(), BudgetStop>,
            ) -> Result<(), ReservationDenied> {
                if self.first.is_some() {
                    return Err(ReservationDenied);
                }
                result.map_err(|original| {
                    self.first = Some(original);
                    ReservationDenied
                })
            }
        }
        impl Reservation for Owner<'_> {
            fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
                self.admitted(self.owner.retain(u64::try_from(bytes).unwrap()))
            }
        }
        impl IntegerDecimalBudget for Owner<'_> {
            fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
                if self.first.is_some() {
                    return Err(ReservationDenied);
                }
                self.admitted(
                    self.owner.charge(
                        filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                            .work(Integer::from(units)),
                    ),
                )
            }
        }
        impl DiagnosticPreparationBudget for Owner<'_> {
            fn construct_type_input(
                &mut self,
                _: &mut dyn FnMut(
                    &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
                ) -> Result<
                    filament_exact::ValueType,
                    filament_exact::ReservationDenied,
                >,
            ) -> Result<filament_exact::ValueType, filament_exact::ReservationDenied> {
                unreachable!("this fixture never invokes an original fresh descriptor factory")
            }
            fn retain_value_input(&mut self, _: &Value) -> Result<(), ReservationDenied> {
                unreachable!("borrowed type scope query copies no Value")
            }
            fn retain_reference_input(
                &mut self,
                _: &ObjectReference,
            ) -> Result<(), ReservationDenied> {
                unreachable!("borrowed type scope query copies no reference")
            }
            fn retain_enum_members_input(
                &mut self,
                _: &filament_semantic_value::enumeration::EnumMemberIndex,
            ) -> Result<(), filament_exact::ReservationDenied> {
                unreachable!("this exact native component does not copy an equality enum index")
            }

            fn retain_type_input(&mut self, _: &ValueType) -> Result<(), ReservationDenied> {
                unreachable!("borrowed type scope query copies no descriptor")
            }
            fn retain_node_input(&mut self, _: &NodeKey) -> Result<(), ReservationDenied> {
                unreachable!("borrowed type scope query copies no node")
            }
            fn retain_effective_input(&mut self, _: &EffectiveId) -> Result<(), ReservationDenied> {
                unreachable!("actual key_ref is borrowed")
            }
            fn retain_unit_input(&mut self, _: &UnitId) -> Result<(), ReservationDenied> {
                unreachable!("no unit in borrowed type scope lookup")
            }
            fn construct_node_input(
                &mut self,
                _: &mut dyn FnMut(
                    &mut dyn FnMut(usize) -> Result<(), ReservationDenied>,
                )
                    -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>>,
            ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>> {
                unreachable!("no new node in borrowed type scope lookup")
            }
            fn permit_allocation(&mut self, _: usize) -> Result<(), ReservationDenied> {
                unreachable!("borrowed type/catalog query needs no local physical allocation")
            }
        }
        impl FootprintBudget for Owner<'_> {
            fn admit_node_comparisons(
                &mut self,
                _: &NodeKey,
                _: &NodeKey,
                _: usize,
            ) -> Result<(), ReservationDenied> {
                unreachable!("declaring TYPE scope query does not use runtime universe/key fields")
            }
        }
        let graph = source_graph();
        let table = graph.clock_declaration_table();
        let (node, place) = table
            .run_places()
            .next()
            .expect("actual checked source Clock template");
        // TYPE-scope API evidence only: the checked type/template are real;
        // these inert runtime fields are ordinary native fixture data. This
        // tests no population membership, Clock DATA producer or raw admission.
        let reference = ObjectReference::new(
            filament_exact::UniverseId::new(node.clone()),
            place.owner.clone(),
            filament_exact::ObjectId::new("scope-fixture").unwrap(),
        );
        let mut foreign = place.template.scope.clone();
        let DeclarationScope::Source { authority, .. } = &mut foreign else {
            panic!("actual source scope");
        };
        *authority = "another-source".to_owned();
        let request = filament_exact::Cancel::new();
        let _polls = request.count_charges();
        let limits = ScalarLimits {
            integer_bits: 1024,
            decimal_digits: 1024,
            scale_expansion: 1024,
            text_input_bytes: 1_000_000,
            text_scalars: 1_000_000,
            normalized_scalars: 1_000_000,
            unit_edges: 1024,
            value_occurrences: 1_000_000,
            work_units: 1_000_000,
            result_units: 1_000_000,
            projection_bytes: 1_000_000,
        };
        for (scope, expected) in [(&place.template.scope, true), (&foreign, false)] {
            assert_eq!(
                is_declared_owner_scope(scope, &reference, table, graph.scope().types()),
                expected
            );
            let owner = DiagnosticBudget::new(0, limits, &request);
            let mut caller = Owner {
                owner: &owner,
                first: None,
            };
            assert_eq!(
                is_declared_owner_scope_with_budget(
                    scope,
                    &reference,
                    table,
                    graph.scope().types(),
                    &mut caller,
                )
                .unwrap(),
                expected
            );
            assert_eq!(owner.usage().retained_bytes, 0);
            assert!(caller.first.is_none());
        }
        let declared = DeclaredClockPlaces::with_declaration_table(table);
        let owner = DiagnosticBudget::new(0, limits, &request);
        let mut caller = Owner {
            owner: &owner,
            first: None,
        };
        assert!(!declared.contains(&reference, &reference, graph.scope().types()));
        assert!(
            !declared
                .contains_with_budget(&reference, &reference, graph.scope().types(), &mut caller)
                .unwrap(),
            "original non-Clock target short-circuits before place decode/universe comparison"
        );
        let owner = DiagnosticBudget::new(
            0,
            ScalarLimits {
                work_units: 0,
                ..limits
            },
            &request,
        );
        let mut caller = Owner {
            owner: &owner,
            first: None,
        };
        assert!(matches!(
            is_declared_owner_scope_with_budget(
                &place.template.scope,
                &reference,
                table,
                graph.scope().types(),
                &mut caller,
            )
            .map_err(|_| crate::model::observation::ObservationPreparationError::Denied),
            Err(crate::model::observation::ObservationPreparationError::Denied)
        ));
        assert!(
            matches!(caller.first, Some(BudgetStop::Accounting(original)) if original.limit_kind == filament_exact::LimitKind::WorkUnits && original.limit == 0)
        );
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    }
}
