// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tests for model retention with the checking layer that constructs its type environment.

#[cfg(all(test, not(feature = "test-heavy")))]
mod retained_owner_tests {
    use super::*;
    use crate::model::accounting::{
        ModelNormalizationLimits, NormalizationChargePoint, NormalizationLimitKind,
    };
    use crate::model::intake::NormalizedModel;
    use crate::model::observation::admit_current_snapshot_with_provenance;
    use crate::model::observation::{DocumentRef, ObservationLimits};
    use fsl_semantics_model::model::state::*;
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use filament_contract_model::{NativeJoinBudget, NativeJoinChargeKind};
    use filament_semantic_value::declaration::TypeEnvironment;
    use ix_trace_rs::trace;
    use serde_json::json;
    use std::collections::BTreeMap;
    use std::sync::Arc;

    fn selection(identity: &str) -> DomainPackageRef {
        DomainPackageRef {
            identity: identity.to_owned(),
        }
    }

    fn owner(identity: &str, limits: ModelNormalizationLimits) -> NormalizedModel {
        let document = include_str!("../../../examples/config-version/model.semantic-ir.json")
            .replace("example/config-version", identity);
        let packages =
            crate::test_package_input([document.as_bytes()]).expect("real model document admits");
        let (model_selection, document) = crate::model::intake::admit(
            identity,
            &packages,
            fsl_foundation::IntakeLimits::default(),
        )
        .unwrap();
        let package =
            crate::model::intake::read_domain_package(model_selection, &document).unwrap();
        let crate::model::normalize::NormalizeOutcome::Completed(view) =
            crate::model::normalize::normalize(&package, ModelNormalizationLimits::default())
        else {
            panic!("fixture view normalizes for its checked type environment")
        };
        let types =
            crate::check::model_type_environment("M", &view).expect("fixture types assemble");
        let selected = DocumentRef {
            authority: "test".into(),
            identity: "current".into(),
        };
        let snapshot = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "current"},
            "observation": "current", "model": {"identity": identity},
            "populations": [{"population": format!("ix://{identity}/config_history"),
                "complete": true, "objects": []}]
        });
        let (_, _, mut owners) = admit_current_snapshot_with_provenance(
            &[selection(identity)],
            &types,
            &packages,
            limits,
            &BTreeMap::from([(selected.clone(), snapshot.to_string().into_bytes())]),
            &selected,
            ObservationLimits::default(),
        )
        .expect("real snapshot producer retains its model");
        assert_eq!(owners.len(), 1);
        owners.remove(0)
    }

    #[test]
    #[trace("FR-104-AC-5", "FR-336-AC-7")]
    fn population_reads_select_stored_domains_and_keep_ordinal_and_bound() {
        use filament_exact::{EffectiveId, OriginalDeclarationKey};

        let object = EffectiveId::new(None, OriginalDeclarationKey::new("example/model", "Object"));
        let other = EffectiveId::new(None, OriginalDeclarationKey::new("example/model", "Other"));
        let declaration = |node: &str| DeclarationKey {
            package: "example/model".to_owned(),
            node: node.to_owned(),
        };
        let mut model = StateModel::from_views(
            [],
            &TypeEnvironment::default(),
            ModelNormalizationLimits::default(),
        );
        model.retain_population_domains(vec![
            (
                declaration("z_population"),
                vec![object.clone()],
                filament_checked::construct::population_domain(object.clone(), 7, Some(3)),
            ),
            (
                declaration("a_population"),
                vec![object.clone(), other],
                filament_checked::construct::population_domain(object.clone(), 2, None),
            ),
        ]);

        let ambiguity = model
            .covering_population(object.clone())
            .expect_err("two selected populations cover the object");
        assert_eq!(
            ambiguity,
            vec![declaration("a_population"), declaration("z_population")]
        );

        let overlapping = model.overlapping_populations(object);
        assert_eq!(overlapping.len(), 2);
        assert_eq!(overlapping[0].ordinal(), 2);
        assert_eq!(overlapping[0].maximum(), None);
        assert_eq!(overlapping[1].ordinal(), 7);
        assert_eq!(overlapping[1].maximum(), Some(3));
    }

    #[trace("FR-940-AC-61")]
    #[test]
    fn runtime_preparation_without_snapshot_retains_original_payload_indexes_and_meter() {
        let document = include_bytes!("../../../examples/config-version/model.semantic-ir.json");
        let packages = crate::test_package_input([document.as_slice()]).unwrap();
        let (reference, document) = crate::model::intake::admit(
            "example/config-version",
            &packages,
            fsl_foundation::IntakeLimits::default(),
        )
        .unwrap();
        let package = crate::model::intake::read_domain_package(reference, &document).unwrap();
        let limits = ModelNormalizationLimits::default().with_ancestor_steps(7);
        let crate::model::normalize::NormalizeOutcome::Completed(checked_view) =
            crate::model::normalize::normalize(&package, limits)
        else {
            panic!("genuine fixture's compile-time view normalizes")
        };
        let types = crate::check::model_type_environment("M", &checked_view).unwrap();
        let selected = [selection("example/config-version")];
        let first = StateModel::new_retaining(&selected, &types, &packages, limits).unwrap();
        let owners = first.shared_normalized_models().unwrap();
        let original = &owners[0];
        let rows = original.exact_declaration_rows().as_ptr();
        let payload = original.view().domain_package().records.as_ptr();
        let before = original.consumed(NormalizationLimitKind::WorkUnits);
        let second = StateModel::from_prepared_models(&selected, &types, owners).unwrap();
        assert!(Arc::ptr_eq(
            owners,
            second.shared_normalized_models().unwrap()
        ));
        assert_eq!(second.ancestor_steps(), 7);
        assert!(std::ptr::eq(&*first.views[0], &original.data));
        assert!(std::ptr::eq(&*second.views[0], &original.data));
        assert_eq!(
            second.views[0].view.domain_package().records.as_ptr(),
            payload
        );
        assert_eq!(
            second.normalized_models().unwrap()[0]
                .exact_declaration_rows()
                .as_ptr(),
            rows
        );
        let (_, effective) = original.view().type_identities().iter().next().unwrap();
        let mut work = |units| {
            original.charge_reference_work(NormalizationChargePoint::ReferenceCatalog, units)
        };
        let first_key = first
            .declaration_key_with_work(effective, &mut work)
            .unwrap()
            .unwrap();
        let second_key = second
            .declaration_key_with_work(effective, &mut work)
            .unwrap()
            .unwrap();
        assert!(std::ptr::eq(first_key, second_key));
        assert!(original.consumed(NormalizationLimitKind::WorkUnits) > before);
        let consumed = original.consumed(NormalizationLimitKind::WorkUnits);
        second.normalized_models().unwrap()[0]
            .charge_reference_work(NormalizationChargePoint::ReferenceResult, 5)
            .unwrap();
        assert_eq!(
            first.normalized_models().unwrap()[0].consumed(NormalizationLimitKind::WorkUnits),
            consumed + 5
        );
        assert_eq!(original.normalization_limits(), limits);
    }

    #[trace("FR-940-AC-61")]
    #[test]
    fn runtime_scoping_keeps_selected_original_owner_without_reindexing_the_container() {
        let models = vec![
            owner("test/first", ModelNormalizationLimits::default()),
            owner("test/second", ModelNormalizationLimits::default()),
        ];
        let types = crate::check::model_type_environment("M", models[1].view()).unwrap();
        let mut budget = NativeJoinBudget::new(10_000_000, 10_000_000);
        let owners = StateModel::retain_normalized_models(models, &mut budget).unwrap();
        let selected = [selection("test/second")];
        let scoped = StateModel::from_prepared_models(&selected, &types, &owners).unwrap();
        assert_eq!(scoped.views.len(), 1);
        assert!(Arc::ptr_eq(
            &owners,
            scoped.shared_normalized_models().unwrap()
        ));
        assert_eq!(scoped.normalized_models().unwrap().len(), 2);
        assert!(std::ptr::eq(&*scoped.views[0], &owners[1].data));
        assert!(scoped.views[0].view.model_selection().identity == "test/second");
        assert!(scoped
            .object_type_identities_for_package("test/first")
            .is_none());
        assert!(scoped
            .object_type_identities_for_package("test/second")
            .is_some());
    }

    #[trace("FR-940-AC-10")]
    #[test]
    fn retained_owner_contexts_borrow_the_same_payload_reverse_index_and_counter() {
        let models = vec![
            owner(
                "test/first",
                ModelNormalizationLimits::default().with_ancestor_steps(4),
            ),
            owner(
                "test/second",
                ModelNormalizationLimits::default().with_ancestor_steps(4),
            ),
        ];
        let records = models[1].view().domain_package().records.as_ptr();
        let exact_rows = models[1].exact_declaration_rows().as_ptr();
        let before = models[1].consumed(NormalizationLimitKind::WorkUnits);
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let owners = StateModel::retain_normalized_models(models, &mut budget).unwrap();
        let types = Arc::new(crate::check::model_type_environment("M", owners[0].view()).unwrap());
        let selected = [selection("test/second"), selection("test/first")];
        let first = StateModel::from_normalized_models_shared_types(
            &selected,
            &types,
            &owners,
            &mut budget,
        )
        .unwrap();
        let second = StateModel::from_normalized_models_shared_types(
            &selected,
            &types,
            &owners,
            &mut budget,
        )
        .unwrap();
        assert_eq!(first.views.len(), 2);
        assert_eq!(second.views.len(), 2);
        assert!(std::ptr::eq(&*first.views[0], &owners[1].data));
        assert!(std::ptr::eq(&*first.views[1], &owners[0].data));
        assert!(std::ptr::eq(&*second.views[0], &owners[1].data));
        assert!(std::ptr::eq(&*second.views[1], &owners[0].data));
        assert_eq!(first.ancestor_steps(), 4);
        assert_eq!(
            first.ancestor_steps(),
            owners[0].view().effective_limits().ancestor_steps
        );
        assert!(std::ptr::eq::<TypeEnvironment>(&*first.types, &*types));
        assert!(std::ptr::eq::<TypeEnvironment>(&*second.types, &*types));
        let legacy = StateModel::from_views(
            [owners[0].view().clone()],
            &types,
            *owners[0].view().effective_limits(),
        );
        assert!(!std::ptr::eq::<TypeEnvironment>(&*legacy.types, &*types));
        assert_eq!(first.views[0].view.model_selection(), &selected[0]);
        assert_eq!(
            first.views[0].view.domain_package().records.as_ptr(),
            records
        );
        assert_eq!(owners[1].exact_declaration_rows().as_ptr(), exact_rows);
        let (key, effective) = first.views[0].view.type_identities().iter().next().unwrap();
        let first_key = first.views[0].declaration_key_for_test(effective).unwrap();
        let second_key = second.views[0].declaration_key_for_test(effective).unwrap();
        assert_eq!(first_key, key);
        assert!(std::ptr::eq(first_key, second_key));
        assert!(owners[1].consumed(NormalizationLimitKind::WorkUnits) > before);
        let consumed = owners[1].consumed(NormalizationLimitKind::WorkUnits);
        let other_consumed = owners[0].consumed(NormalizationLimitKind::WorkUnits);
        owners[1]
            .charge_reference_work(NormalizationChargePoint::ReferenceResult, 7)
            .unwrap();
        assert_eq!(
            owners[1].consumed(NormalizationLimitKind::WorkUnits),
            consumed + 7
        );
        assert_eq!(
            owners[0].consumed(NormalizationLimitKind::WorkUnits),
            other_consumed
        );
        assert!(std::ptr::eq(&*first.views[0], &*second.views[0]));
    }

    #[trace("FR-940-AC-10")]
    #[test]
    fn retained_owner_structural_policy_refuses_mixed_original_bounds_exactly() {
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let owners = StateModel::retain_normalized_models(
            vec![
                owner(
                    "test/first",
                    ModelNormalizationLimits::default().with_ancestor_steps(4),
                ),
                owner(
                    "test/second",
                    ModelNormalizationLimits::default().with_ancestor_steps(2),
                ),
            ],
            &mut budget,
        )
        .unwrap();
        let result = StateModel::from_normalized_models(
            &[selection("test/second"), selection("test/first")],
            TypeEnvironment::default(),
            &owners,
            &mut budget,
        );
        let Err(RetainedModelFailure::IncompatiblePolicy {
            first_owner,
            first_ancestor_steps,
            owner,
            ancestor_steps,
        }) = result
        else {
            panic!("mixed original structural policies must refuse explicitly")
        };
        assert_eq!(
            (first_owner, first_ancestor_steps, owner, ancestor_steps),
            (1, 2, 0, 4)
        );
        assert_eq!(budget.first_unpaid(), None);
        assert_eq!(owners[0].view().effective_limits().ancestor_steps, 4);
        assert_eq!(owners[1].view().effective_limits().ancestor_steps, 2);
    }

    #[trace("FR-940-AC-10")]
    #[test]
    fn retained_owner_selection_refuses_missing_repeated_and_ambiguous_owners() {
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let owners = StateModel::retain_normalized_models(
            vec![owner("test/model", ModelNormalizationLimits::default())],
            &mut budget,
        )
        .unwrap();
        for selected in [
            vec![selection("test/missing")],
            vec![selection("test/model"), selection("test/model")],
        ] {
            assert!(matches!(
                StateModel::from_normalized_models(
                    &selected,
                    TypeEnvironment::default(),
                    &owners,
                    &mut budget
                ),
                Err(RetainedModelFailure::Selection { .. })
            ));
        }
        let ambiguous = StateModel::retain_normalized_models(
            vec![
                owner("test/model", ModelNormalizationLimits::default()),
                owner("test/model", ModelNormalizationLimits::default()),
            ],
            &mut budget,
        )
        .unwrap();
        assert!(matches!(
            StateModel::from_normalized_models(
                &[selection("test/model")],
                TypeEnvironment::default(),
                &ambiguous,
                &mut budget
            ),
            Err(RetainedModelFailure::Selection { selection: 0 })
        ));
    }

    #[trace("FR-940-AC-10")]
    #[test]
    fn retained_owner_native_reservation_denial_precedes_model_inspection() {
        let mut budget = NativeJoinBudget::new(100, 0);
        let error = StateModel::retain_normalized_models(Vec::new(), &mut budget).unwrap_err();
        let RetainedModelFailure::Native {
            denied,
            locus,
            configured_bound,
        } = error
        else {
            panic!("native storage denial expected")
        };
        assert_eq!(denied.kind, NativeJoinChargeKind::Storage);
        assert_eq!(
            denied.amount,
            (std::mem::size_of::<Vec<NormalizedModel>>() + 2 * std::mem::size_of::<usize>())
                as u128
        );
        assert_eq!(configured_bound, 0);
        assert_eq!(Some(denied), budget.first_unpaid());
        assert_eq!(locus, budget.first_unpaid_locus());
        let owners = Arc::new(vec![owner(
            "test/model",
            ModelNormalizationLimits::default(),
        )]);
        let consumed = owners[0].consumed(NormalizationLimitKind::WorkUnits);
        let result = StateModel::from_normalized_models(
            &[selection("test/model")],
            TypeEnvironment::default(),
            &owners,
            &mut budget,
        );
        let Err(RetainedModelFailure::Native {
            denied: retained_denied,
            locus: retained_locus,
            configured_bound: retained_bound,
        }) = result
        else {
            panic!("original native denial must remain first")
        };
        assert_eq!(retained_denied, denied);
        assert_eq!(retained_locus, locus);
        assert_eq!(retained_bound, configured_bound);
        assert_eq!(
            owners[0].consumed(NormalizationLimitKind::WorkUnits),
            consumed
        );
        let mut work_short = NativeJoinBudget::new(0, u64::MAX);
        let result = StateModel::from_normalized_models(
            &[selection("test/model")],
            TypeEnvironment::default(),
            &owners,
            &mut work_short,
        );
        let Err(RetainedModelFailure::Native {
            denied,
            configured_bound,
            ..
        }) = result
        else {
            panic!("wrapper work must be admitted before allocating its vector")
        };
        assert_eq!(denied.kind, NativeJoinChargeKind::Work);
        assert_eq!(denied.amount, 1);
        assert_eq!(configured_bound, 0);
        assert_eq!(work_short.consumed().storage, 0);
        assert_eq!(
            owners[0].consumed(NormalizationLimitKind::WorkUnits),
            consumed
        );
    }

    #[trace("FR-940-AC-10")]
    #[test]
    fn retained_owner_reference_denial_keeps_the_original_limit_and_consumption() {
        let baseline = owner("test/model", ModelNormalizationLimits::default())
            .consumed(NormalizationLimitKind::WorkUnits);
        let original = ModelNormalizationLimits::default().with_work_units(baseline + 26);
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let owners =
            StateModel::retain_normalized_models(vec![owner("test/model", original)], &mut budget)
                .unwrap();
        for _ in 0..2 {
            StateModel::from_normalized_models(
                &[selection("test/model")],
                TypeEnvironment::default(),
                &owners,
                &mut budget,
            )
            .expect("the original allowance admits two retained contexts");
        }
        let result = StateModel::from_normalized_models(
            &[selection("test/model")],
            TypeEnvironment::default(),
            &owners,
            &mut budget,
        );
        let Err(RetainedModelFailure::Normalization {
            owner: index,
            incomplete,
        }) = result
        else {
            panic!("original normalization owner must deny reference inspection")
        };
        assert_eq!(index, 0);
        assert_eq!(incomplete.limit, original.work_units);
        assert_eq!(incomplete.consumed, original.work_units);
        assert_eq!(incomplete.next_charge, 1);
        assert_eq!(
            incomplete.charge_point,
            NormalizationChargePoint::ReferenceCatalog
        );
        assert_eq!(
            owners[0].consumed(NormalizationLimitKind::WorkUnits),
            original.work_units
        );
    }
}
