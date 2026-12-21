// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected task preparation keeps the original occurrence, storage owner and cancellation.

use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Cancel, CancelCause, PhysicalStop, Stop};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package::input_preparation::InputPreparationStop;
use fsl_package::{BarePackage, BareSupply, EmitLimits, TaskInputRefusal, V2ReadLimits};
use fsl_replay_base::test_support::{fixture_origin, FixtureContext};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;
use std::sync::{
    atomic::{AtomicU32, Ordering},
    Arc, OnceLock,
};

fn with_input(body: &str, run: impl FnOnce(&BarePackage<'_>, &PackageModelInput<'_>)) {
    let world = crate::timed_world::world(
        &crate::zone_search::rpc_document(),
        crate::zone_search::TIMED,
        body,
    );
    let source = world.request();
    let emission = fsl_package::original_source_operation(&world.package)
        .and_then(|mut source| source.emit(&fsl_package::EmitRequest::new(EmitLimits::fixture())))
        .expect("emit the original S3 task fixture");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        source.packages,
        V2ReadLimits::fixture(),
    )
    .expect("strict authentic task admission");
    let mut original = V2ReadLimits::fixture().native_join_budget();
    let identities = fsl_package::identity_rows(&emission, &admitted, &mut original)
        .expect("original identity witnesses");
    let equality = fsl_package::equality_witness(&emission, &admitted, &mut original)
        .expect("original equality witnesses");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut original,
        )
        .expect("genuine admitted task supply");
    let owner = PackageModelInput::of(&bare, source.packages, ModelNormalizationLimits::default(), &mut original)
        .expect("original retained task input");
    run(&bare, &owner);
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "task-preparation-control",
    }
}

#[trace("FR-940-AC-76", "FR-940-AC-67")]
#[test]
fn one_selected_task_occurrence_respects_the_original_live_storage() {
    with_input(&super::fixture::body(1, 2), |bare, owner| {
        let row = bare
            .package()
            .claim_names()
            .unwrap()
            .iter()
            .find(|row| row.name.as_ref() == "TaskClaim")
            .expect("selected original task occurrence");
        let selected = [(&row.declaration, row.occurrence.ordinal)];
        let input = owner.input();
        let original = V2ReadLimits::fixture().native_join_budget();
        let (tasks, faults, identities) = bare
            .task_product_inputs_for_occurrences(
                owner.refinement_model(),
                input.operations,
                &selected,
                &original,
            )
            .expect("selected-only original task join");
        assert_eq!(tasks.len(), 1);
        assert!(faults.is_empty());
        assert_eq!(identities, selected);
        assert_eq!(tasks[0].claims()[0].name(), "TaskClaim");
        assert_eq!(tasks[0].task_sets()[0].tasks().len(), 1);
        assert_eq!(tasks[0].task_sets()[0].tasks()[0].name(), "command");
        let storage = original.storage();
        let bound = storage.bound();
        let held = storage.reserve(bound - storage.live()).unwrap();
        let result = bare.task_product_inputs_for_occurrences(
            owner.refinement_model(),
            input.operations,
            &selected,
            &original,
        );
        assert!(matches!(result, Err(TaskInputRefusal::Preparation(
            Stop::Physical(PhysicalStop::WorkspaceLimit { bound: actual, .. }),
        )) if actual == bound));
        assert_eq!(storage.live(), bound);
        drop(held);
        let (retried, faults, identities) = bare
            .task_product_inputs_for_occurrences(
                owner.refinement_model(),
                input.operations,
                &selected,
                &original,
            )
            .expect("released storage admits the same selected occurrence");
        assert_eq!(retried, tasks);
        assert!(faults.is_empty());
        assert_eq!(identities, selected);
    });
}

#[trace("FR-940-AC-76", "FR-940-AC-67")]
#[test]
fn task_occurrence_lookup_matches_the_original_occurrence_only() {
    with_input(&super::fixture::body(1, 2), |bare, owner| {
        let row = bare
            .package()
            .claim_names()
            .unwrap()
            .iter()
            .find(|row| row.name.as_ref() == "TaskClaim")
            .unwrap();
        let fixture = FixtureContext::new();
        let occurrence = OccurrenceKey::new(
            bare.node_key(&row.declaration, fixture.bounds(), fixture.storage()).unwrap().unwrap(),
            fixture_origin("claim", row.occurrence.ordinal),
        );
        let input = owner.input();
        let selected = input.task_sets_for(&occurrence).expect("the original task occurrence");
        assert_eq!(selected.claims()[0].name(), "TaskClaim");
        let missing = OccurrenceKey::new(
            occurrence.node().clone(),
            fixture_origin("claim", row.occurrence.ordinal + 1),
        );
        assert!(input.task_sets_for(&missing).is_none());
    });
}

#[trace("FR-940-AC-76", "FR-940-AC-67")]
#[test]
fn single_selected_task_input_observes_mid_read_cancellation() {
    let declarations = "taskset Tasks { task alpha periodic 10 ms deadline 10 ms bcet 1 ms wcet 1 ms priority 1 lo; task beta periodic 10 ms deadline 10 ms bcet 1 ms wcet 1 ms priority 2 lo; }\nrelease Tasks.alpha on M::Call::send;\nschedulable TaskClaim on Tasks under fixed_priority;\n";
    let body = crate::analyze_family_support::rpc_body_with(3, ">= 1", ">=", declarations);
    with_input(&body, |bare, owner| {
        let claim = bare.package().schedulability_claims().next().unwrap();
        assert_eq!(claim.tasks().len(), 2);
        let selected = [(claim.declaration(), claim.occurrence().ordinal)];
        let live = Cancel::new();
        let counting = live.count_charges();
        let fixture = FixtureContext::new().with_cancel(live.clone());
        let baseline = V2ReadLimits::fixture().native_join_budget()
            .with_execution(fixture.bounds(), fixture.storage());
        bare.task_product_inputs_for_occurrences(
            owner.refinement_model(),
            owner.input().operations,
            &selected,
            &baseline,
        )
        .unwrap();
        let stop_at = live.charges() / 2;
        assert!(stop_at > 1);
        drop(counting);
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let observed = Arc::new(AtomicU32::new(0));
        let seen = Arc::clone(&observed);
        let cancel = Cancel::observing(move || {
            if seen.fetch_add(1, Ordering::Relaxed) + 1 == stop_at {
                weak.upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(CancelCause::Deadline);
            }
        });
        slot.set(cancel.clone()).unwrap();
        let fixture = FixtureContext::new().with_cancel(cancel.clone());
        let original = V2ReadLimits::fixture().native_join_budget()
            .with_execution(fixture.bounds(), fixture.storage());
        let result = bare.task_product_inputs_for_occurrences(
            owner.refinement_model(),
            owner.input().operations,
            &selected,
            &original,
        );
        assert!(matches!(
            result,
            Err(TaskInputRefusal::Preparation(InputPreparationStop::Cancelled {
                cause: CancelCause::Deadline,
            }))
        ));
        assert_eq!(observed.load(Ordering::Relaxed), stop_at);
    });
}

#[trace("FR-940-AC-76", "FR-940-AC-67")]
#[test]
fn direct_source_task_selection_keeps_original_occurrence_and_observes_cancellation() {
    let world = crate::timed_world::world(
        &crate::zone_search::rpc_document(),
        crate::zone_search::TIMED,
        &super::fixture::body(1, 2),
    );
    let input = fsl_eval::simulation::model::ModelCheckInput::source(&world.package);
    let claim = world
        .package
        .checked()
        .task_sets()
        .claims()
        .iter()
        .find(|claim| claim.name() == "TaskClaim")
        .unwrap();
    let fixture = FixtureContext::new();
    let occurrence = fsl_semantics::source::schedule_claim_occurrence(
        claim,
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap()
    .unwrap();
    let run = |budget: &NativeJoinBudget| {
        let mut context =
            fsl_package::input_preparation::InputPreparation::of(budget, locus());
        input.prepare_task_occurrence(&occurrence, &mut context)
    };
    let live = Cancel::new();
    let fixture = FixtureContext::new().with_cancel(live.clone());
    let baseline = V2ReadLimits::fixture().native_join_budget()
        .with_execution(fixture.bounds(), fixture.storage());
    let counting = live.count_charges();
    let selected = run(&baseline).unwrap().unwrap();
    assert!(std::ptr::eq(selected.1, claim));
    assert_eq!(selected.2.name(), claim.task_set());
    let stop_at = live.charges() / 2;
    assert!(stop_at > 1);
    drop(counting);
    let slot = Arc::new(OnceLock::<Cancel>::new());
    let weak = Arc::downgrade(&slot);
    let observed = Arc::new(AtomicU32::new(0));
    let seen = Arc::clone(&observed);
    let cancel = Cancel::observing(move || {
        if seen.fetch_add(1, Ordering::Relaxed) + 1 == stop_at {
            weak.upgrade()
                .unwrap()
                .get()
                .unwrap()
                .cancel(CancelCause::Deadline);
        }
    });
    slot.set(cancel.clone()).unwrap();
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let original = V2ReadLimits::fixture().native_join_budget()
        .with_execution(fixture.bounds(), fixture.storage());
    let result = run(&original);
    let failure = result.expect_err("direct source selection observes the original cancellation");
    assert!(
        matches!(
            failure.stop(),
            Some(InputPreparationStop::Cancelled {
                cause: CancelCause::Deadline,
            })
        ),
        "{failure:?}"
    );
    assert_eq!(observed.load(Ordering::Relaxed), stop_at);
}
