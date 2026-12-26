// SPDX-License-Identifier: AGPL-3.0-or-later
use filament_contract_model::SelectedExactIdentities;
use filament_exact::{Bounds, EnumShape, PhysicalStop, Stop, StorageBudget, StorageClass};
use fsl_package_base::NativeLedger;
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
        CheckedPackageV2ReadResult,
    };
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use ix_trace_rs::trace;

    const ENUMS: &str = "enum Status { READY, DONE }\nordered enum Level { LOW, MID, HIGH }\nfunction ready using v(s: Status): Boolean pure { s = Status::READY }\n";

    struct Fixture {
        emission: Arc<fsl_package_base::Emission>,
        admitted: CheckedPackageV2,
        checked: crate::CheckedPackage,
    }

    fn fixture(body: &str, model: bool) -> Fixture {
        let (bounds, storage) = crate::emit::tests::execution();
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let mut evidence = CheckedPackageEvidence::new();
        let checked = if model {
            let document = serde_json::to_vec(&model_fixture::document()).unwrap();
            let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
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
                &bounds,
                &storage,
            )
            .unwrap();
            let declarations = fsl_semantics::check::PackageDeclarations::assemble(
                parsed.source().reference().clone(),
                "pkg".into(),
                unit,
                models,
                Vec::new(),
                &bounds,
                &storage,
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

    fn ledger<'a>(bounds: &'a Bounds, storage: &'a StorageBudget) -> NativeLedger<'a> {
        NativeLedger::new(bounds, storage).expect("an empty reservation is admitted")
    }

    fn build(fixture: &Fixture, bounds: &Bounds, storage: &StorageBudget) -> SourceEnumCatalog {
        let sources = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            &mut ledger(bounds, storage),
        )
        .expect("source enum rows copy under the caller's storage owner");
        let joined = SelectedExactIdentities::empty()
            .with_source_enum_rows_bounded(&fixture.admitted, sources, bounds, storage)
            .expect("source enum rows join their checked package");
        SourceEnumCatalog::from_joined(&joined, &[], &mut ledger(bounds, storage))
            .expect("the admitted rows produce a source enum catalog")
    }

    #[trace("TC-1331", "FR-531-AC-50", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_retains_real_unused_cases_order_keys_and_shared_members() {
        let (bounds, storage) = crate::emit::tests::execution();
        let fixture = fixture(ENUMS, false);
        let original = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            &mut ledger(&bounds, &storage),
        )
        .unwrap();
        let catalog = build(&fixture, &bounds, &storage);
        let cloned = catalog.clone();
        assert!(Arc::ptr_eq(
            catalog.retained_data_for_test(),
            cloned.retained_data_for_test()
        ));
        for row in &original {
            let EnumScope::NamedSource { name } = catalog
                .classify_shape(&row.declaration.shape, &mut ledger(&bounds, &storage))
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
                    .resolve(&member.variant, &bounds, &storage)
                    .unwrap()
                    .expect("the member resolves");
                assert_eq!(actual.member(), member.member_key);
                assert_eq!(actual.variant(), member.variant);
                assert_eq!(actual.position(), rank);
                assert_eq!(actual.is_ordered(), row.declaration.shape.is_ordered());
                assert!(std::ptr::eq(
                    actual,
                    cloned
                        .enum_members()
                        .resolve(&member.variant, &bounds, &storage)
                        .unwrap()
                        .expect("the generous fixture allowance admits")
                ));
                assert!(matches!(
                    catalog
                        .classify_variant(&member.variant, &mut ledger(&bounds, &storage))
                        .unwrap(),
                    EnumScope::NamedSource { .. }
                ));
            }
            let wrong = EnumShape::construct(
                !row.declaration.shape.is_ordered(),
                row.declaration.shape.variants().cloned().collect(),
                &bounds,
                &storage,
            )
            .expect("a well-formed shape");
            assert!(matches!(
                catalog
                    .classify_shape(&wrong, &mut ledger(&bounds, &storage))
                    .unwrap(),
                EnumScope::Missing
            ));
        }
    }

    #[trace("TC-1331", "FR-531-AC-50", "FR-531-AC-43")]
    #[test]
    fn source_enum_catalog_refuses_paired_variant_identity_changes_accepted_by_native_join() {
        let (bounds, storage) = crate::emit::tests::execution();
        let fixture = fixture(ENUMS, false);
        let original = fsl_package_read::source_read::identity_rows::identity_rows(
            &fixture.emission,
            &fixture.admitted,
            &bounds,
            &storage,
        )
        .unwrap();
        let bytes = original
            .to_bytes(&fixture.admitted, &bounds, &storage)
            .unwrap();
        let file: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(file["format"], "filament.checked-handoff.identities/8");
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
            let reread =
                crate::ReadIdentityRows::read(&bytes, &fixture.admitted, &bounds, &storage)
                    .expect("paired claims still satisfy the pinned IR structural join");
            let joined = reread
                .selected(&fixture.admitted, &bounds, &storage)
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
                    SourceEnumCatalog::from_joined(
                        &joined,
                        &[],
                        &mut NativeLedger::new(&bounds, &storage).expect("an empty reservation"),
                    ),
                    Err(fsl_package_base::SourceEnumCatalogError::InvalidJoinedInvariant {
                        row_kind: fsl_package_base::SourceEnumRowKind::Source, index: refused,
                    }) if refused == index
                ),
                "the catalog must refuse instead of substituting a different VariantId for {field}"
            );
        }
    }

    #[trace("TC-1331", "FR-531-AC-42", "FR-531-AC-50")]
    #[test]
    fn source_enum_catalog_combines_actual_model_and_source_members_without_overwrite() {
        let (bounds, storage) = crate::emit::tests::execution();
        let fixture = fixture(
            &format!("{ENUMS}\nfunction tier using v(t: M::Tier): M::Tier pure {{ t }}"),
            true,
        );
        let sources = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            &mut ledger(&bounds, &storage),
        )
        .unwrap();
        let models =
            fsl_package_read::source_read::selected_rows::selected_ir_model_enum_shape_rows(
                &fixture.emission,
                &mut ledger(&bounds, &storage),
            )
            .unwrap();
        let joined = SelectedExactIdentities::empty()
            .with_source_enum_rows_bounded(
                &fixture.admitted,
                sources.iter().cloned(),
                &bounds,
                &storage,
            )
            .unwrap()
            .with_admitted_model_enum_rows_bounded(
                &fixture.admitted,
                filament_contract_model::SelectedModelEnumRows {
                    declarations: fixture.emission.selected_model_enum_declaration_rows(),
                    members: fixture.emission.selected_model_enum_member_rows(),
                    shapes: &models,
                },
                &bounds,
                &storage,
            )
            .unwrap();
        let catalog =
            SourceEnumCatalog::from_joined(&joined, &models, &mut ledger(&bounds, &storage))
                .unwrap();
        assert!(!models.is_empty());
        for row in &models {
            let EnumScope::Model { name } = catalog
                .classify_shape(&row.shape, &mut ledger(&bounds, &storage))
                .unwrap()
            else {
                panic!("actual model shape")
            };
            assert_eq!(name, row.original_identity.as_ref());
            for case in &row.cases {
                let member = catalog
                    .enum_members()
                    .resolve(&case.variant, &bounds, &storage)
                    .unwrap();
                assert_eq!(
                    member
                        .expect("the generous fixture allowance admits")
                        .member(),
                    case.member_key
                );
                assert!(matches!(
                    catalog
                        .classify_variant(&case.variant, &mut ledger(&bounds, &storage))
                        .unwrap(),
                    EnumScope::Model { .. }
                ));
            }
        }
        for row in &sources {
            for member in &row.members {
                assert!(catalog
                    .enum_members()
                    .resolve(&member.variant, &bounds, &storage)
                    .expect("the generous fixture allowance admits")
                    .is_some());
                assert!(matches!(
                    catalog
                        .classify_variant(&member.variant, &mut ledger(&bounds, &storage))
                        .unwrap(),
                    EnumScope::NamedSource { .. }
                ));
            }
        }
    }

    #[trace("TC-1331", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_build_refuses_without_storage() {
        let fixture = fixture(ENUMS, false);
        let (bounds, _) = crate::emit::tests::execution();
        let storage = StorageBudget::new(StorageClass::Workspace, 0);
        let error = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            &mut ledger(&bounds, &storage),
        )
        .expect_err("source enum rows need live storage");
        assert!(matches!(
            error.stop(),
            Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Workspace,
                bound: 0,
                ..
            }))
        ));
        assert_eq!(storage.live(), 0);
    }

    #[trace("TC-1331", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_lookups_observe_the_callers_cancellation() {
        let fixture = fixture(ENUMS, false);
        let (bounds, storage) = crate::emit::tests::execution();
        let catalog = build(&fixture, &bounds, &storage);
        let row = &catalog.retained_data_for_test().sources[0];
        let (lookup_bounds, lookup_storage) = crate::emit::tests::execution();
        // The ledgers open before the cancel, so the lookups themselves
        // observe it rather than the ledger's own opening poll.
        let mut shape_ledger = ledger(&lookup_bounds, &lookup_storage);
        let mut variant_ledger = ledger(&lookup_bounds, &lookup_storage);
        lookup_bounds
            .cancel()
            .cancel(filament_exact::CancelCause::Requested);
        let errors = [
            catalog
                .classify_shape(&row.declaration.shape, &mut shape_ledger)
                .unwrap_err(),
            catalog
                .classify_variant(&row.members[0].variant, &mut variant_ledger)
                .unwrap_err(),
        ];
        for error in errors {
            let fsl_package_base::SourceEnumCatalogError::Native(error) = error else {
                panic!("native lookup denial")
            };
            assert_eq!(
                error.stop(),
                Some(&filament_exact::Stop::Cancelled {
                    cause: filament_exact::CancelCause::Requested
                })
            );
        }
    }

    #[trace("TC-1331", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_construction_denial_precedes_any_catalog_allocation() {
        let fixture = fixture(ENUMS, false);
        let (bounds, storage) = crate::emit::tests::execution();
        let rows = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            &mut ledger(&bounds, &storage),
        )
        .unwrap();
        let joined = SelectedExactIdentities::empty()
            .with_source_enum_rows_bounded(&fixture.admitted, rows, &bounds, &storage)
            .unwrap();
        let empty = StorageBudget::new(StorageClass::Workspace, 0);
        let mut ledger = ledger(&bounds, &empty);
        let mut refusal = None;
        let allocation = allocation_counter::measure(|| {
            refusal = Some(SourceEnumCatalog::from_joined(&joined, &[], &mut ledger).unwrap_err());
        });
        assert_eq!(
            allocation.count_total, 0,
            "unpaid catalog construction must allocate nothing"
        );
        let Some(fsl_package_base::SourceEnumCatalogError::Native(error)) = refusal else {
            panic!("original native denial")
        };
        assert!(matches!(
            error.stop(),
            Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
                bound: 0,
                ..
            }))
        ));
        assert_eq!(error.locus(), Some(locus(0, "source_enum_catalog")));
    }

    #[trace("TC-1331", "FR-531-AC-50", "FR-531-AC-44")]
    #[test]
    fn source_enum_catalog_generated_scope_keeps_genuine_context_after_catalog_drop() {
        let fixture = fixture(
            "type Lengths = Int[0,1];\nsynthesis Reach using v grammar M::Account domain Lengths minimize Reach.length satisfies { true };\n",
            true,
        );
        let (bounds, storage) = crate::emit::tests::execution();
        let rows = fsl_package_read::source_read::selected_rows::selected_source_enum_rows(
            &fixture.emission,
            &mut ledger(&bounds, &storage),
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
            .with_source_enum_rows_bounded(
                &fixture.admitted,
                rows.iter().cloned(),
                &bounds,
                &storage,
            )
            .unwrap();
        let catalog =
            SourceEnumCatalog::from_joined(&joined, &[], &mut ledger(&bounds, &storage)).unwrap();
        let EnumScope::UnsupportedSourceScope {
            declaration,
            qualified_declaration,
            index,
        } = catalog
            .classify_shape(&generated.declaration.shape, &mut ledger(&bounds, &storage))
            .unwrap()
        else {
            panic!("a generated qualified enum must not acquire a fabricated Forms name")
        };
        assert_eq!(declaration, &generated.declaration.structural_node);
        assert_eq!(
            qualified_declaration,
            generated.declaration.qualified_declaration.as_slice()
        );
        let strong_count = Arc::strong_count(catalog.retained_data_for_test());
        let (cancelled, cancellation_storage) = crate::emit::tests::execution();
        let no_storage = StorageBudget::new(StorageClass::Workspace, 0);
        // Opened before the cancel, so the retention itself observes it.
        let refusing = [
            ledger(&cancelled, &cancellation_storage),
            ledger(&bounds, &no_storage),
        ];
        cancelled
            .cancel()
            .cancel(filament_exact::CancelCause::Requested);
        for mut refusing in refusing {
            let fsl_package_base::SourceEnumCatalogError::Native(error) =
                catalog.unsupported_scope_refusal(index, &mut refusing)
            else {
                panic!("retaining an unsupported scope handle observes the caller's stop")
            };
            assert!(error.stop().is_some());
            assert_eq!(
                Arc::strong_count(catalog.retained_data_for_test()),
                strong_count
            );
        }
        let refusal = catalog.unsupported_scope_refusal(index, &mut ledger(&bounds, &storage));
        assert_eq!(
            Arc::strong_count(catalog.retained_data_for_test()),
            strong_count + 1
        );
        let second = catalog.unsupported_scope_refusal(index, &mut ledger(&bounds, &storage));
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
        let (bounds, storage) = crate::emit::tests::execution();
        let child = crate::emit::tests::node_key(
            "pkg",
            vec![filament_exact::PathSegment::Text("decl".into())],
            0,
        );
        let key =
            crate::emit::tests::node_key("pkg", vec![filament_exact::PathSegment::Node(child)], 0);
        let none = StorageBudget::new(StorageClass::Workspace, 0);
        let error = node_equal(
            &key,
            &key,
            &mut ledger(&bounds, &none),
            locus(7, "source_enum_nested_identity"),
        )
        .unwrap_err();
        let fsl_package_base::SourceEnumCatalogError::Native(error) = error else {
            panic!("scratch storage must be paid")
        };
        assert!(matches!(
            error.stop(),
            Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
                bound: 0,
                ..
            }))
        ));
        assert_eq!(error.locus(), Some(locus(7, "source_enum_nested_identity")));
        assert_eq!(none.live(), 0);
        assert!(node_equal(
            &key,
            &key,
            &mut ledger(&bounds, &storage),
            locus(7, "source_enum_nested_identity")
        )
        .unwrap());
    }
}
