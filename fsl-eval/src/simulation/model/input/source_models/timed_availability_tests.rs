// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine source preparation retains the original optional fault and timed siblings.

use super::super::{pending_timed_model, UnreadModelForm};
use super::{PendingPackageForm, UnavailableSourceModels};
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{
    Bounds, Cancel, CancelCause, PhysicalStop, Stop, StorageBudget, StorageClass,
};
use fsl_package_read::input_preparation::{InputPreparation, InputPreparationStop};
use fsl_package_read::source_model_read::SourceModelFault;
use fsl_package_read::BarePackage;
use ix_trace_rs::trace;

fn fixture(
    missing_effect: bool,
    check: impl FnOnce(&BarePackage<'_>, &fsl_semantics::model::intake::ModelPackageInput),
) {
    fixture_with_provenance(missing_effect, false, check);
}

fn fixture_with_provenance(
    missing_effect: bool,
    ambiguous_imported_source: bool,
    check: impl FnOnce(&BarePackage<'_>, &fsl_semantics::model::intake::ModelPackageInput),
) {
    let (checked, packages) = super::super::tests::owner_fixture(
        "profile t = \"filament.temporal.complete/v1\";",
        "dimension Time; unit ms : Time = rational(1,1); unit s : Time = rational(1000,1) * ms;\n\
         object O { n: Int[0,9]; operation step() modifies self.n; }\n\
         time O dense unit ms;\ntime M dense unit s;\n\
         taskset Tasks { task command periodic 10 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo; }\n\
         release Tasks.command on O::step;\n\
         schedulable TaskClaim on Tasks under fixed_priority;\n",
    );
    let emission = fsl_package::emit(
        &checked,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::new(1 << 24)),
    )
    .unwrap();
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let original =
        fsl_package::admit_checked_package(emission.package().bytes(), &packages, limits).unwrap();
    let (bounds, storage) = limits.execution_resources(&filament_exact::Cancel::new());
    let identities = fsl_package::identity_rows(&emission, &original, &bounds, &storage)
        .unwrap()
        .to_bytes(&original, &bounds, &storage)
        .unwrap();
    let equality = fsl_package::equality_witness(&emission, &original, &bounds, &storage)
        .unwrap()
        .to_bytes(&original, &bounds, &storage)
        .unwrap();
    let mut wire: serde_json::Value = serde_json::from_slice(emission.package().bytes()).unwrap();
    if missing_effect {
        assert!(wire
            .as_object_mut()
            .unwrap()
            .remove("operation_effects")
            .is_some());
    }
    if ambiguous_imported_source {
        let original_identities =
            fsl_package::ReadIdentityRows::read(&identities, &original, &bounds, &storage).unwrap();
        let roots =
            fsl_package_read::TimedModelNodes::from_admitted(&original, &bounds, &storage).unwrap();
        let source_owner = &original_identities.source_objects()[0].structural_node;
        let source = roots
            .iter()
            .find(|root| &root.model == source_owner)
            .unwrap();
        let imported = roots
            .iter()
            .find(|root| &root.model != source_owner)
            .unwrap();
        let source_id = serde_json::to_value(&source.source.metadata.node_id).unwrap();
        let imported_id = serde_json::to_value(&imported.source.metadata.node_id).unwrap();
        let rows = wire["source_map"].as_array_mut().unwrap();
        let region = rows
            .iter()
            .find(|row| row["node_id"] == source_id && row["role"] == "expression")
            .unwrap()["regions"][0]
            .clone();
        let imported_row = rows
            .iter_mut()
            .find(|row| row["node_id"] == imported_id && row["role"] == "expression")
            .unwrap();
        imported_row["regions"].as_array_mut().unwrap().push(region);
        assert_eq!(imported_row["regions"].as_array().unwrap().len(), 2);
    }
    let admitted =
        fsl_package::admit_checked_package(&serde_json::to_vec(&wire).unwrap(), &packages, limits)
            .unwrap();
    let identities =
        fsl_package::ReadIdentityRows::read(&identities, &admitted, &bounds, &storage).unwrap();
    let equality =
        fsl_package::ReadEqualityRows::read(&equality, &admitted, &bounds, &storage).unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &bounds,
            &storage,
        )
        .unwrap();
    check(&bare, &packages);
}

fn prepare<'p>(
    bare: &'p BarePackage<'p>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    bounds: &Bounds,
    storage: &StorageBudget,
    retain: bool,
) -> Result<super::super::PackageModelInput<'p>, PendingPackageForm> {
    super::super::PackageModelInput::of_trace_input_for_refinements(
        super::super::TraceInputRequest {
            dense_observer: None,
            package: bare,
            packages,
            normalization: Default::default(),
            timed_trace: false,
            source_objects: true,
            retain_unavailable_sources: retain,
            owner: super::super::InputBudget::Bounded(bounds, storage),
            refinements: None,
            selected_tasks: None,
            held_keys: None,
            ordinary_item_scope: false,
        },
    )
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "timed-model-input",
    }
}

/// The kernel stop a native join row carries: a small caller owner can stop
/// the clock-graph row read before the preparation stage.
fn world_row_stop(original: PendingPackageForm) -> InputPreparationStop {
    if let PendingPackageForm::World(failure) = &original {
        if let fsl_package_read::BareSelectionFailure::NativeJoin(join) = failure.as_ref() {
            if let fsl_package_base::NativeJoinFailure::Rows(row) = join.as_ref() {
                if let Some(stop) = row.stop() {
                    return stop.clone();
                }
            }
        }
    }
    panic!("original preparation failure: {original:?}")
}

fn stopped(original: PendingPackageForm) -> InputPreparationStop {
    let PendingPackageForm::Preparation(original) = original else {
        return world_row_stop(original);
    };
    original
        .stop()
        .cloned()
        .expect("the original native stop is retained")
}

#[trace("FR-940-AC-67", "FR-940-AC-76", "FR-940-AC-77")]
#[test]
fn unavailable_timed_source_keeps_full_cache_and_distinct_available_model() {
    fixture(true, |bare, packages| {
        let (bounds, storage) = kernel();
        let owner = prepare(bare, packages, &bounds, &storage, true).unwrap();
        assert_eq!(owner.unavailable_sources.timed_model_nodes().len(), 2);
        assert_eq!(
            owner.unavailable_sources.timed_model_nodes(),
            fsl_package_read::TimedModelNodes::from_admitted(
                bare.package(),
                &kernel().0,
                &kernel().1
            )
            .unwrap()
        );
        assert_eq!(owner.timed_models.len(), 1);
        assert_eq!(owner.timed_models[0].model(), "example/config-version");
        let (_, unprepared) = UnavailableSourceModels::read_bounded(
            bare,
            true,
            true,
            &bounds,
            &storage,
            Some(&owner.timed_keys),
        )
        .unwrap();
        assert!(
            matches!(
                unprepared.direct_dense_tables(
                    &owner.model,
                    &owner.operations,
                    &owner.timed_keys,
                    &mut InputPreparation::new(&bounds, &storage, locus()),
                ),
                Err(fsl_package_read::BareTimedModelFailure::Unread(_))
            ),
            "an unprepared owner cannot treat an empty cache as permission to omit roots"
        );
        assert_ne!(
            owner.unavailable_sources.timed_model_nodes()[0].model,
            owner.unavailable_sources.timed_model_nodes()[1].model
        );
        let roots = owner.unavailable_sources.timed_model_nodes();
        let source_object = &bare.supply().unwrap().identities.source_objects()[0].structural_node;
        let imported = roots
            .iter()
            .find(|root| &root.model != source_object)
            .unwrap();
        let [published] = owner.time_sources.as_slice() else {
            panic!("exactly the independent imported time source is published");
        };
        let mut identity_preparation = InputPreparation::new(&bounds, &storage, locus());
        for (actual, original) in [
            (published.model_node(), &imported.model),
            (published.unit_node(), &imported.source.unit),
            (published.time_dimension(), &imported.time_dimension),
        ] {
            assert_eq!(
                actual,
                &owner
                    .timed_keys
                    .try_key_native(original, &mut identity_preparation)
                    .unwrap()
            );
        }
        assert_eq!(published.unit(), "s");
        assert!(matches!(
            published.source(),
            filament_checked::model::temporal::TimeSourceKind::Dense
        ));
        assert_eq!(
            roots[0]
                .metadata
                .declaration
                .as_ref()
                .unwrap()
                .qualified_name
                .last(),
            roots[1]
                .metadata
                .declaration
                .as_ref()
                .unwrap()
                .qualified_name
                .last()
        );
        let claim = bare.package().schedulability_claims().next().unwrap();
        let mut preparation = InputPreparation::new(&bounds, &storage, locus());
        let original = owner
            .unavailable_sources
            .task_refusal(
                claim.declaration(),
                claim.occurrence().ordinal,
                &mut preparation,
            )
            .unwrap()
            .unwrap();
        assert!(matches!(
            original.1,
            SourceModelFault::MissingOperationEffect { .. }
        ));
        let repeated = owner
            .unavailable_sources
            .task_refusal(
                claim.declaration(),
                claim.occurrence().ordinal,
                &mut preparation,
            )
            .unwrap()
            .unwrap();
        assert!(std::ptr::eq(original.1, repeated.1));
        assert!(std::ptr::eq(original.0.as_ptr(), repeated.0.as_ptr()));
        let root = roots
            .iter()
            .find(|root| {
                root.model == bare.supply().unwrap().identities.source_objects()[0].structural_node
            })
            .unwrap();
        let key = owner
            .timed_keys
            .try_key_native(&root.metadata.node_id, &mut preparation)
            .unwrap();
        let occurrence = &root.metadata.occurrences[0];
        let timed = owner
            .unavailable_sources
            .occurrence_refusal(
                &filament_semantic_value::provenance::OccurrenceKey::new(
                    key,
                    crate::test_ids::origin(occurrence.role.as_wire(), occurrence.ordinal),
                ),
                &mut preparation,
            )
            .unwrap()
            .unwrap();
        assert!(std::ptr::eq(original.1, timed.1));
        assert_eq!(
            owner
                .task_sets
                .iter()
                .map(|set| set.claims().len())
                .sum::<usize>(),
            0
        );
        assert!(matches!(
            bare.direct_dense_tables(
                &owner.model,
                &owner.operations,
                owner.unavailable_sources.timed_model_nodes(),
                &owner.timed_keys,
                &mut preparation
            ),
            Err(fsl_package_read::BareTimedModelFailure::Unread(_))
        ));
        assert!(matches!(
            prepare(bare, packages, &bounds, &storage, false),
            Err(PendingPackageForm::SourceModel(failure))
                if matches!(failure.as_ref(), SourceModelFault::MissingOperationEffect { .. })
        ));
    });
}

#[trace("FR-940-AC-67", "FR-940-AC-76", "FR-940-AC-77")]
#[test]
fn complete_timed_source_retains_ordinary_refusal_without_unavailability() {
    fixture(false, |bare, packages| {
        let (bounds, storage) = kernel();
        let (_, mut available) =
            UnavailableSourceModels::read_bounded(bare, true, true, &bounds, &storage, None)
                .unwrap();
        let original_node = {
            let mut preparation = InputPreparation::new(&bounds, &storage, locus());
            available.prepare_timed_models(&mut preparation).unwrap();
            assert_eq!(available.timed_model_nodes().len(), 2);
            let claim = bare.package().schedulability_claims().next().unwrap();
            assert!(
                available
                    .task_refusal(
                        claim.declaration(),
                        claim.occurrence().ordinal,
                        &mut preparation,
                    )
                    .unwrap()
                    .is_none(),
                "a complete source has no unavailable task fault"
            );
            let source_owner =
                &bare.supply().unwrap().identities.source_objects()[0].structural_node;
            available
                .timed_model_nodes()
                .iter()
                .find(|root| &root.model == source_owner)
                .unwrap()
                .metadata
                .node_id
                .clone()
        };
        for retain in [false, true] {
            // A complete source stays in the ordinary reader's strict subset:
            // its timed root is not converted into an unavailable-source omission.
            let Err(PendingPackageForm::Form { form, node }) =
                prepare(bare, packages, &bounds, &storage, retain)
            else {
                panic!("the complete source must retain the ordinary Form refusal category")
            };
            assert_eq!(form, UnreadModelForm::TimedModel);
            assert_eq!(form.name(), "timed-model", "the original refusal cause");
            assert_eq!(node, original_node, "the original refusal location");
        }
    });
}

#[trace("FR-940-AC-67", "FR-940-AC-77")]
#[test]
fn retained_timed_projection_preserves_original_storage_and_cancellation() {
    fixture(true, |bare, packages| {
        let (setup_bounds, setup_storage) = kernel();
        let owner = prepare(bare, packages, &setup_bounds, &setup_storage, true).unwrap();
        let project = |bounds: &Bounds, storage: &StorageBudget| {
            let mut preparation = InputPreparation::new(bounds, storage, locus());
            preparation.poll()?;
            preparation.reserve_bytes(0)?;
            owner
                .unavailable_sources
                .direct_dense_tables(
                    &owner.model,
                    &owner.operations,
                    &owner.timed_keys,
                    &mut preparation,
                )
                .map(|tables| tables.0.len())
                .map_err(|failure| stopped(pending_timed_model(failure)))
        };
        let bounds = Bounds::new(crate::test_support::value_limits(), Cancel::new());
        let roomy = StorageBudget::new(StorageClass::Workspace, 1 << 30);
        assert_eq!(project(&bounds, &roomy), Ok(1));

        // A small caller owner stops the projection on that owner.
        let refused = project(&bounds, &StorageBudget::new(StorageClass::Workspace, 64));
        assert!(
            matches!(
                refused,
                Err(Stop::Physical(PhysicalStop::WorkspaceLimit { .. }))
            ),
            "a small caller owner is the storage stop: {refused:?}"
        );

        let cancelled = Cancel::new();
        cancelled.cancel(CancelCause::Deadline);
        let cancelled = Bounds::new(crate::test_support::value_limits(), cancelled);
        let failure = owner
            .unavailable_sources
            .direct_dense_tables(
                &owner.model,
                &owner.operations,
                &owner.timed_keys,
                &mut InputPreparation::new(&cancelled, &roomy, locus()),
            )
            .unwrap_err();
        assert_eq!(
            stopped(pending_timed_model(failure)),
            Stop::Cancelled {
                cause: CancelCause::Deadline
            }
        );
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-77")]
fn unavailable_timed_source_does_not_suppress_unrelated_unsupported_root() {
    fixture_with_provenance(true, true, |bare, packages| {
        let source_owner = &bare.supply().unwrap().identities.source_objects()[0].structural_node;
        let roots = fsl_package_read::TimedModelNodes::from_admitted(
            bare.package(),
            &kernel().0,
            &kernel().1,
        )
        .unwrap();
        let imported = roots
            .iter()
            .find(|root| &root.model != source_owner)
            .unwrap();
        let (bounds, storage) = kernel();
        let claim = bare.package().schedulability_claims().next().unwrap();
        let (_, unavailable) =
            UnavailableSourceModels::read_bounded(bare, true, true, &bounds, &storage, None)
                .unwrap();
        let mut preparation = InputPreparation::new(&bounds, &storage, locus());
        let fault = unavailable
            .task_refusal(
                claim.declaration(),
                claim.occurrence().ordinal,
                &mut preparation,
            )
            .unwrap()
            .unwrap();
        assert!(matches!(
            fault.1,
            SourceModelFault::MissingOperationEffect { .. }
        ));
        let Err(PendingPackageForm::Form { form, node }) =
            prepare(bare, packages, &bounds, &storage, true)
        else {
            panic!("the unrelated root's unsupported provenance must stop preparation")
        };
        assert_eq!(form, UnreadModelForm::TimedModel);
        assert_eq!(node, imported.metadata.node_id);
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-77")]
fn timed_native_failure_conversion_keeps_the_original_source_input_and_stopped_payloads() {
    for source_input in [false, true] {
        let bounds = Bounds::new(crate::test_support::value_limits(), Cancel::new());
        let storage = StorageBudget::new(StorageClass::Workspace, 2);
        let stop = {
            let mut preparation = InputPreparation::new(&bounds, &storage, locus());
            preparation.poll().unwrap();
            preparation.reserve_bytes(2).unwrap();
            preparation.reserve_bytes(1).unwrap_err()
        };
        assert!(matches!(
            stop,
            Stop::Physical(PhysicalStop::WorkspaceLimit { bound: 2, .. })
        ));
        let failure = if source_input {
            fsl_package_read::BareTimedModelFailure::SourceInput(Box::new(
                fsl_package_read::input_preparation::InputPreparationFailure::from(stop.clone())
                    .into(),
            ))
        } else {
            fsl_package_read::BareTimedModelFailure::Stopped(stop.clone())
        };
        let PendingPackageForm::Preparation(retained) = pending_timed_model(failure) else {
            panic!("native failure must not become source unavailability or a model-form refusal")
        };
        assert_eq!(retained.stop(), Some(&stop));
    }
}

/// Value limits and a builder owner no fixture reaches.
fn kernel() -> (Bounds, StorageBudget) {
    (
        Bounds::new(crate::test_support::value_limits(), Cancel::new()),
        StorageBudget::new(StorageClass::Builder, 1 << 30),
    )
}
