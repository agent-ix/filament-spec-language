use filament_contract_model::{
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocusSource, SelectedExactIdentities,
};
use filament_exact::{EnumShape, NodeKey};
use fsl_package_base::internal::native_row::NativeRowError;
use fsl_package_base::*;
use fsl_package_read::internal::read::wire_graph;
use fsl_package_read::source_enum_catalog::test_support::{locus, node_equal};
use fsl_package_read::source_enum_catalog::*;
use std::sync::Arc;

#[cfg(test)]
#[path = "../../../fsl-semantics/tests/support/variant_fields.rs"]
#[allow(
    clippy::duplicate_mod,
    reason = "package tests share the genuine model fixture"
)]
mod model_fixture;

#[cfg(test)]
mod tests {
    use super::*;
    use filament_contract_model::{
        CheckedPackageEvidence, CheckedPackageReadLimits, CheckedPackageV2,
        CheckedPackageV2ReadResult, ExactTypeProjectionError,
    };
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use ix_trace_rs::trace;

    const ENUMS: &str = "enum Status { READY, DONE }\nordered enum Level { LOW, MID, HIGH }\nfunction ready using v(s: Status): Boolean pure { s = Status::READY }\n";

    struct Fixture {
        emission: fsl_package_base::Emission,
        admitted: CheckedPackageV2,
        checked: crate::CheckedPackage,
    }

    fn fixture(body: &str, model: bool) -> Fixture {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let mut evidence = CheckedPackageEvidence::new();
        let checked = if model {
            let document = serde_json::to_vec(&model_fixture::document()).unwrap();
            let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
            let text = format!(
                "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel M = {:?};\n{body}",
                model_fixture::PACKAGE
            );
            let parsed = fsl_cst::parse(
                &qsl3309_parser_context,
                fsl_foundation::SourceIdentity::new("test", "enum-catalog"),
                "catalog.native",
                text.as_bytes(),
                fsl_cst::SyntaxLimits::default(),
            )
            .unwrap();
            assert_eq!(parsed.diagnostics(), []);
            let unit = fsl_forms::build_unit(&parsed).unwrap();
            let models = fsl_semantics::model::intake::admit_unit(
                &unit.selections().models,
                &packages,
                fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            )
            .unwrap();
            let declarations = fsl_semantics::check::PackageDeclarations::assemble(
                parsed.source().reference().clone(),
                "pkg".into(),
                unit,
                models,
                Vec::new(),
            )
            .unwrap();
            evidence
                .insert_domain_package_document(model_fixture::PACKAGE, document.as_slice())
                .unwrap();
            crate::CheckedPackage::link(
                declarations
                    .check(
                        CheckMode::Linked,
                        CheckingLimits::default(),
                        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
                    )
                    .unwrap(),
            )
        } else {
            crate::emit::tests::package_from_text(body).1
        };
        let emission = crate::emit(
            &checked,
            &crate::EmitRequest::new(fsl_package_base::EmitLimits::fixture()),
        )
        .unwrap();
        let wire: serde_json::Value = serde_json::from_slice(emission.package().bytes()).unwrap();
        for feature in wire["lock"]["required_features"].as_array().unwrap() {
            evidence.support_feature(feature.as_str().unwrap());
        }
        let CheckedPackageV2ReadResult::Admitted(admitted) = CheckedPackageV2::read(
            emission.package().bytes(),
            CheckedPackageReadLimits::bounded(),
            &evidence,
        ) else {
            panic!("the actual source emission must admit")
        };
        Fixture {
            emission,
            admitted: *admitted,
            checked,
        }
    }

    #[derive(Debug)]
    enum BuildStop {
        Adapter(NativeRowError),
        Join(ExactTypeProjectionError),
        Catalog(SourceEnumCatalogError),
    }

    fn build(
        fixture: &Fixture,
        budget: &mut NativeJoinBudget,
    ) -> Result<SourceEnumCatalog, BuildStop> {
        let sources = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            budget,
        )
        .map_err(BuildStop::Adapter)?;
        let joined = SelectedExactIdentities::empty()
            .with_source_enum_rows(&fixture.admitted, sources, budget)
            .map_err(BuildStop::Join)?;
        SourceEnumCatalog::from_joined(&joined, &[], budget).map_err(BuildStop::Catalog)
    }

    #[trace("TC-1331", "FR-531-AC-50", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_retains_real_unused_cases_order_keys_and_shared_members() {
        let fixture = fixture(ENUMS, false);
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let original = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            &mut budget,
        )
        .unwrap();
        let catalog = build(&fixture, &mut budget).unwrap();
        let cloned = catalog.clone();
        assert!(Arc::ptr_eq(
            &catalog.retained_data_for_test(),
            &cloned.retained_data_for_test()
        ));
        for row in &original {
            let EnumScope::NamedSource { name } = catalog
                .classify_shape(&row.declaration.shape, &mut budget)
                .unwrap()
            else {
                panic!("ordinary source enum keeps its actual name")
            };
            assert_eq!(name, row.declaration.qualified_declaration[0].as_ref());
            let cases: Vec<_> = row
                .members
                .iter()
                .map(|member| member.case.as_ref())
                .collect();
            assert_eq!(
                cases,
                if name == "Status" {
                    vec!["DONE", "READY"]
                } else {
                    vec!["LOW", "MID", "HIGH"]
                }
            );
            for (rank, member) in row.members.iter().enumerate() {
                let actual = catalog
                    .enum_members()
                    .resolve(member.variant.clone())
                    .unwrap();
                assert_eq!(actual.member(), member.member_key);
                assert_eq!(actual.variant(), member.variant);
                assert_eq!(actual.position(), rank);
                assert_eq!(actual.is_ordered(), row.declaration.shape.is_ordered());
                assert!(std::ptr::eq(
                    actual,
                    cloned
                        .enum_members()
                        .resolve(member.variant.clone())
                        .unwrap()
                ));
                assert!(matches!(
                    catalog
                        .classify_variant(&member.variant, &mut budget)
                        .unwrap(),
                    EnumScope::NamedSource { .. }
                ));
            }
            let wrong = EnumShape::new(
                !row.declaration.shape.is_ordered(),
                row.declaration.shape.variants().cloned(),
            );
            assert!(matches!(
                catalog.classify_shape(&wrong, &mut budget).unwrap(),
                EnumScope::Missing
            ));
        }
    }

    #[trace("TC-1331", "FR-531-AC-50", "FR-531-AC-43")]
    #[test]
    fn source_enum_catalog_refuses_paired_variant_identity_changes_accepted_by_native_join() {
        let fixture = fixture(ENUMS, false);
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let original = fsl_package_read::source_read::identity_rows::identity_rows(
            &fixture.emission,
            &fixture.admitted,
            &mut budget,
        )
        .unwrap();
        let bytes = original.to_bytes(&fixture.admitted).unwrap();
        let file: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(file["format"], "filament.checked-handoff.identities/7");
        let rows = file["source_enums"]
            .as_array()
            .expect("real source enum carrier");
        assert_eq!(rows.len(), 2);
        let target = rows
            .iter()
            .position(|row| {
                row["declaration"]["qualified_declaration"] == serde_json::json!(["Status"])
            })
            .expect("real Status declaration");
        let other = rows
            .iter()
            .position(|row| {
                row["declaration"]["qualified_declaration"] == serde_json::json!(["Level"])
            })
            .expect("another actual admitted enum key");
        let target_node = rows[target]["declaration"]["structural_node"].clone();
        for (field, replacement) in [
            ("owner", rows[other]["declaration"]["node_key"].clone()),
            ("case", serde_json::json!("FRESH_CASE_2765")),
        ] {
            let mut changed = file.clone();
            let row = &mut changed["source_enums"][target];
            row["declaration"]["shape"]["variants"][0][field] = replacement.clone();
            row["members"][0]["variant"][field] = replacement;
            let bytes = serde_json::to_vec(&changed).unwrap();
            let mut ledger = NativeJoinBudget::new(u64::MAX, u64::MAX);
            let reread = crate::ReadIdentityRows::read(&bytes, &fixture.admitted, &mut ledger)
                .expect("paired claims still satisfy the pinned IR structural join");
            let joined = reread
                .selected(&fixture.admitted, &mut ledger)
                .expect("the real native join accepts the paired shape/member mutation");
            let (index, row) = joined
                .source_enum_rows()
                .enumerate()
                .find(|(_, row)| {
                    serde_json::to_value(&row.declaration.structural_node).unwrap() == target_node
                })
                .expect("mutated original declaration remains joined");
            let variant = row.declaration.shape.variants().next().unwrap();
            assert_eq!(variant, &row.members[0].variant);
            match field {
                "owner" => assert_ne!(variant.owner(), &row.declaration.node_key),
                "case" => assert_ne!(variant.case(), row.members[0].case.as_ref()),
                _ => unreachable!(),
            }
            assert!(
                matches!(
                    SourceEnumCatalog::from_joined(&joined, &[], &mut ledger),
                    Err(fsl_package_base::SourceEnumCatalogError::InvalidJoinedInvariant {
                        row_kind: fsl_package_base::SourceEnumRowKind::Source, index: refused,
                    }) if refused == index
                ),
                "the catalog must refuse instead of substituting a different VariantId for {field}"
            );
            assert_eq!(
                ledger.first_unpaid(),
                None,
                "semantic inconsistency is not exhaustion"
            );
        }
    }

    #[trace("TC-1331", "FR-531-AC-42", "FR-531-AC-50")]
    #[test]
    fn source_enum_catalog_combines_actual_model_and_source_members_without_overwrite() {
        let fixture = fixture(
            &format!("{ENUMS}\nfunction tier using v(t: M::Tier): M::Tier pure {{ t }}"),
            true,
        );
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let sources = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            &mut budget,
        )
        .unwrap();
        let models =
            fsl_package_read::source_read::selected_rows::selected_ir_model_enum_shape_rows(
                &fixture.emission,
                &mut budget,
            )
            .unwrap();
        let joined = SelectedExactIdentities::empty()
            .with_source_enum_rows(&fixture.admitted, sources.clone(), &mut budget)
            .unwrap()
            .with_admitted_model_enum_rows(
                &fixture.admitted,
                filament_contract_model::SelectedModelEnumRows {
                    declarations: fixture.emission.selected_model_enum_declaration_rows(),
                    members: fixture.emission.selected_model_enum_member_rows(),
                    shapes: &models,
                },
                &mut budget,
            )
            .unwrap();
        let catalog = SourceEnumCatalog::from_joined(&joined, &models, &mut budget).unwrap();
        assert!(!models.is_empty());
        for row in &models {
            let EnumScope::Model { name } =
                catalog.classify_shape(&row.shape, &mut budget).unwrap()
            else {
                panic!("actual model shape")
            };
            assert_eq!(name, row.original_identity.as_ref());
            for case in &row.cases {
                let member = catalog
                    .enum_members()
                    .resolve(case.variant.clone())
                    .unwrap();
                assert_eq!(member.member(), case.member_key);
                assert!(matches!(
                    catalog
                        .classify_variant(&case.variant, &mut budget)
                        .unwrap(),
                    EnumScope::Model { .. }
                ));
            }
        }
        for row in &sources {
            for member in &row.members {
                assert!(catalog
                    .enum_members()
                    .resolve(member.variant.clone())
                    .is_some());
                assert!(matches!(
                    catalog
                        .classify_variant(&member.variant, &mut budget)
                        .unwrap(),
                    EnumScope::NamedSource { .. }
                ));
            }
        }
    }

    #[trace("TC-1331", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_native_allowances_keep_one_cumulative_prefix_and_first_denial() {
        let fixture = fixture(ENUMS, false);
        let mut measured = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let catalog = build(&fixture, &mut measured).unwrap();
        assert!(
            !catalog.retained_data_for_test().sources.is_empty(),
            "the measured catalog contains actual source enum rows"
        );
        let spent = measured.consumed();
        assert!(spent.work > 0, "source enum rows consume work");
        assert!(spent.storage > 0, "source enum rows consume storage");
        let mut exact = NativeJoinBudget::new(spent.work, spent.storage);
        let admitted = build(&fixture, &mut exact).unwrap();
        assert!(!admitted.retained_data_for_test().sources.is_empty());
        assert_eq!(exact.consumed(), spent);
        for (work_limit, storage_limit, kind) in [
            (0, spent.storage, NativeJoinChargeKind::Work),
            (spent.work, 0, NativeJoinChargeKind::Storage),
            (spent.work - 1, spent.storage, NativeJoinChargeKind::Work),
            (spent.work, spent.storage - 1, NativeJoinChargeKind::Storage),
        ] {
            let mut budget = NativeJoinBudget::new(work_limit, storage_limit);
            let error = build(&fixture, &mut budget).unwrap_err();
            let denied = budget.first_unpaid().expect("actual owner denial");
            assert_eq!(denied.kind, kind);
            assert!(denied.amount > 0);
            assert!(budget.first_unpaid_locus().is_some());
            match error {
                BuildStop::Adapter(error)
                | BuildStop::Catalog(fsl_package_base::SourceEnumCatalogError::Native(error)) => {
                    assert_eq!(error.denied(), Some(denied));
                    assert_eq!(error.locus(), budget.first_unpaid_locus());
                    assert_eq!(
                        error.configured_bound(),
                        Some(if kind == NativeJoinChargeKind::Work {
                            work_limit
                        } else {
                            storage_limit
                        })
                    );
                }
                BuildStop::Join(error) => assert!(
                    fsl_semantics::model::intake::is_native_budget_denial(&error)
                ),
                other => panic!("must retain native owner denial: {other:?}"),
            }
            if work_limit != 0 && storage_limit != 0 {
                assert!(budget.consumed().work > 0);
            }
        }
    }

    #[trace("TC-1331", "FR-531-AC-30", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_charges_already_joined_source_rows() {
        let fixture = fixture(ENUMS, false);
        let mut setup = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let source_rows = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            &mut setup,
        )
        .expect("source rows materialize");
        let joined = SelectedExactIdentities::empty()
            .with_source_enum_rows(&fixture.admitted, source_rows, &mut setup)
            .expect("actual source enum rows join");

        let mut measured = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let catalog = SourceEnumCatalog::from_joined(&joined, &[], &mut measured)
            .expect("catalog materializes the already-joined rows");
        assert!(!catalog.retained_data_for_test().sources.is_empty());
        let last_source_row = catalog.retained_data_for_test().sources.len() - 1;
        let need = measured.consumed();
        assert!(need.work > 0, "catalog materialization consumes work");
        assert!(need.storage > 0, "catalog materialization owns storage");

        let mut exact = NativeJoinBudget::new(need.work, need.storage);
        SourceEnumCatalog::from_joined(&joined, &[], &mut exact)
            .expect("exact catalog-only budget admits");
        assert_eq!(exact.consumed(), need);

        for (work_limit, storage_limit, kind) in [
            (need.work - 1, need.storage, NativeJoinChargeKind::Work),
            (need.work, need.storage - 1, NativeJoinChargeKind::Storage),
        ] {
            let mut short = NativeJoinBudget::new(work_limit, storage_limit);
            let error = SourceEnumCatalog::from_joined(&joined, &[], &mut short)
                .expect_err("one-short catalog-only budget refuses");
            let fsl_package_base::SourceEnumCatalogError::Native(error) = error else {
                panic!("budget denial retains its native owner error")
            };
            let denied = short
                .first_unpaid()
                .expect("first unpaid source-row charge");
            let at = short
                .first_unpaid_locus()
                .expect("first unpaid source-row locus");
            assert_eq!(denied.kind, kind);
            assert_eq!(error.denied(), Some(denied));
            assert_eq!(error.locus(), Some(at));
            let NativeJoinLocusSource::AdapterRow(index) = at.source else {
                panic!("catalog denial retains its source-row index: {at:?}")
            };
            assert_eq!(
                index, last_source_row,
                "the last source row owns the denial"
            );
            assert_eq!(at.form, "source_enum_catalog_members");
        }
    }

    #[trace("TC-1331", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_lookup_zero_denial_precedes_inspection_and_stays_original() {
        let fixture = fixture(ENUMS, false);
        let mut preparation = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let catalog = build(&fixture, &mut preparation).unwrap();
        let row = &catalog.retained_data_for_test().sources[0];
        let mut budget = NativeJoinBudget::new(0, u64::MAX);
        let error = catalog
            .classify_shape(&row.declaration.shape, &mut budget)
            .unwrap_err();
        let fsl_package_base::SourceEnumCatalogError::Native(original) = error else {
            panic!("native lookup denial")
        };
        let denied = original.denied().unwrap();
        assert_eq!(denied.kind, NativeJoinChargeKind::Work);
        assert_eq!(denied.amount, 1);
        assert_eq!(original.configured_bound(), Some(0));
        let fsl_package_base::SourceEnumCatalogError::Native(again) = catalog
            .classify_variant(&row.members[0].variant, &mut budget)
            .unwrap_err()
        else {
            panic!("prior denial stays first")
        };
        assert_eq!(original, again);
        assert_eq!(budget.consumed().work, 0);
        assert_eq!(budget.consumed().storage, 0);
    }

    #[trace("TC-1331", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_construction_denial_precedes_any_catalog_allocation() {
        let fixture = fixture(ENUMS, false);
        let mut preparation = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let rows = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            &mut preparation,
        )
        .unwrap();
        let joined = SelectedExactIdentities::empty()
            .with_source_enum_rows(&fixture.admitted, rows, &mut preparation)
            .unwrap();
        for (work_limit, storage_limit, kind) in [
            (0, u64::MAX, NativeJoinChargeKind::Work),
            (u64::MAX, 0, NativeJoinChargeKind::Storage),
        ] {
            let mut budget = NativeJoinBudget::new(work_limit, storage_limit);
            let mut refusal = None;
            let allocation = allocation_counter::measure(|| {
                refusal =
                    Some(SourceEnumCatalog::from_joined(&joined, &[], &mut budget).unwrap_err());
            });
            assert_eq!(
                allocation.count_total, 0,
                "unpaid catalog construction must allocate nothing"
            );
            let Some(fsl_package_base::SourceEnumCatalogError::Native(error)) = refusal else {
                panic!("original native denial")
            };
            assert_eq!(error.denied().unwrap().kind, kind);
            assert_eq!(error.denied().unwrap().amount, 1);
            assert_eq!(error.configured_bound(), Some(0));
            assert_eq!(error.locus(), Some(locus(0, "source_enum_catalog")));
        }
    }

    #[trace("TC-1331", "FR-531-AC-50", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_generated_scope_keeps_genuine_context_after_catalog_drop() {
        let fixture = fixture(
            "type Lengths = Int[0,1];\nsynthesis Reach using v grammar M::Account domain Lengths minimize Reach.length satisfies { true };\n",
            true,
        );
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let rows = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            &mut budget,
        )
        .unwrap();
        let generated = rows
            .iter()
            .find(|row| row.declaration.qualified_declaration.len() > 1)
            .expect("the real plan synthesis emits its qualified operation enum");
        let operation_enum = &fixture
            .checked
            .checker_record()
            .syntheses()
            .iter()
            .find_map(|synthesis| synthesis.plan_facts())
            .expect("the checked source has its real plan synthesis")
            .operation_enum();
        assert_eq!(operation_enum.name, "M::Op");
        assert_eq!(
            operation_enum.declaration.key(),
            generated.declaration.node_key
        );
        assert_eq!(
            generated
                .declaration
                .qualified_declaration
                .iter()
                .map(AsRef::as_ref)
                .collect::<Vec<&str>>(),
            ["Reach", "M", "Op"]
        );
        let joined = SelectedExactIdentities::empty()
            .with_source_enum_rows(&fixture.admitted, rows.clone(), &mut budget)
            .unwrap();
        let catalog = SourceEnumCatalog::from_joined(&joined, &[], &mut budget).unwrap();
        let EnumScope::UnsupportedSourceScope {
            declaration,
            qualified_declaration,
            index,
        } = catalog
            .classify_shape(&generated.declaration.shape, &mut budget)
            .unwrap()
        else {
            panic!("a generated qualified enum must not acquire a fabricated Forms name")
        };
        assert_eq!(declaration, &generated.declaration.structural_node);
        assert_eq!(
            qualified_declaration,
            generated.declaration.qualified_declaration.as_slice()
        );
        let strong_count = Arc::strong_count(&catalog.retained_data_for_test());
        let mut no_work = NativeJoinBudget::new(0, u64::MAX);
        assert!(matches!(
            catalog.unsupported_scope_refusal(index, &mut no_work),
            fsl_package_base::SourceEnumCatalogError::Native(_)
        ));
        assert_eq!(
            Arc::strong_count(&catalog.retained_data_for_test()),
            strong_count
        );
        let mut no_storage = NativeJoinBudget::new(u64::MAX, 0);
        let fsl_package_base::SourceEnumCatalogError::Native(error) =
            catalog.unsupported_scope_refusal(index, &mut no_storage)
        else {
            panic!("retaining an unsupported scope handle requires original storage permission")
        };
        assert_eq!(error.denied().unwrap().kind, NativeJoinChargeKind::Storage);
        assert_eq!(error.denied().unwrap().amount, 1);
        assert_eq!(
            Arc::strong_count(&catalog.retained_data_for_test()),
            strong_count
        );
        let refusal = catalog.unsupported_scope_refusal(index, &mut budget);
        assert_eq!(
            Arc::strong_count(&catalog.retained_data_for_test()),
            strong_count + 1
        );
        let second = catalog.unsupported_scope_refusal(index, &mut budget);
        assert_eq!(
            refusal, second,
            "diagnostic equality compares actual retained context"
        );
        drop(second);
        drop(catalog);
        let fsl_package_base::SourceEnumCatalogError::UnsupportedSourceScope(context) = refusal
        else {
            panic!("typed unsupported source scope")
        };
        assert_eq!(
            context.declaration(),
            &generated.declaration.structural_node
        );
        assert_eq!(
            context.qualified_declaration(),
            generated.declaration.qualified_declaration.as_slice()
        );
    }

    #[trace("TC-1331", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_nested_identity_scratch_denies_before_allocating() {
        let child = NodeKey::new(
            "pkg",
            vec![filament_exact::PathSegment::Text("decl".into())],
            0,
        )
        .unwrap();
        let key = NodeKey::new("pkg", vec![filament_exact::PathSegment::Node(child)], 0).unwrap();
        let mut budget = NativeJoinBudget::new(u64::MAX, 0);
        let error = node_equal(
            &key,
            &key,
            &mut budget,
            locus(7, "source_enum_nested_identity"),
        )
        .unwrap_err();
        let fsl_package_base::SourceEnumCatalogError::Native(error) = error else {
            panic!("scratch storage must be paid")
        };
        assert_eq!(error.denied().unwrap().kind, NativeJoinChargeKind::Storage);
        assert_eq!(error.denied().unwrap().amount, 2);
        assert_eq!(error.locus(), Some(locus(7, "source_enum_nested_identity")));
        assert_eq!(budget.consumed().storage, 0);
        let mut exact = NativeJoinBudget::new(u64::MAX, 2);
        assert!(node_equal(
            &key,
            &key,
            &mut exact,
            locus(7, "source_enum_nested_identity")
        )
        .unwrap());
    }
}
