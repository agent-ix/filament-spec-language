// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected task preparation keeps the original paid prefix and cancellation.

use filament_contract_model::{
    CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::{Cancel, CancelCause, Origin, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package::input_preparation::InputPreparationStop;
use fsl_package::{BarePackage, BareSupply, EmitLimits, TaskInputRefusal, V2ReadLimits};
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
    let owner = PackageModelInput::of(&bare, source.packages, ModelNormalizationLimits::default())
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
fn one_selected_task_occurrence_keeps_its_original_exact_paid_prefix() {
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
        let mut original = V2ReadLimits::fixture().native_join_budget();
        original
            .accounted_charge(NativeJoinChargeKind::Work, 7, locus())
            .unwrap();
        let (tasks, faults, identities) = bare
            .task_product_inputs_for_occurrences(
                owner.refinement_model(),
                input.operations,
                &selected,
                Some(&mut original),
                &Cancel::new(),
            )
            .expect("selected-only original task join");
        assert_eq!(tasks.len(), 1);
        assert!(faults.is_empty());
        assert_eq!(identities, selected);
        assert_eq!(tasks[0].claims()[0].name(), "TaskClaim");
        assert_eq!(tasks[0].task_sets()[0].tasks().len(), 1);
        assert_eq!(tasks[0].task_sets()[0].tasks()[0].name(), "command");
        let need = original.consumed();
        for (work, storage, denied_kind) in [
            (need.work, need.storage, None),
            (
                need.work - 1,
                need.storage,
                Some(NativeJoinChargeKind::Work),
            ),
            (
                need.work,
                need.storage - 1,
                Some(NativeJoinChargeKind::Storage),
            ),
        ] {
            let mut original = NativeJoinBudget::new(work, storage);
            original
                .accounted_charge(NativeJoinChargeKind::Work, 7, locus())
                .unwrap();
            let result = bare.task_product_inputs_for_occurrences(
                owner.refinement_model(),
                input.operations,
                &selected,
                Some(&mut original),
                &Cancel::new(),
            );
            if let Some(kind) = denied_kind {
                let Err(TaskInputRefusal::Preparation(InputPreparationStop::Native(
                    CheckedTraversalBudgetError::Exhausted {
                        denied,
                        bound: actual,
                        paid,
                        locus,
                    },
                ))) = result
                else {
                    panic!("the first unpaid selected task operation must stop preparation");
                };
                assert_eq!(denied.kind, kind);
                assert_eq!(original.first_unpaid(), Some(denied));
                // IndependentClaim has the same ordinal. Comparing its node
                // after TaskClaim uses the graph reader's work and storage.
                assert_eq!(locus.source, NativeJoinLocusSource::Package);
                assert_eq!(locus.form, "model-input-graph");
                assert_eq!(original.first_unpaid_locus(), Some(locus));
                assert_eq!(original.consumed(), paid);
                let (bound, consumed) = match kind {
                    NativeJoinChargeKind::Work => (work, paid.work),
                    NativeJoinChargeKind::Storage => (storage, paid.storage),
                };
                assert_eq!(actual, bound);
                assert_eq!(u128::from(consumed) + denied.amount, u128::from(bound) + 1);
            } else {
                assert_eq!(result.unwrap().0, tasks);
                assert_eq!(original.consumed(), need);
            }
        }
    });
}

#[trace("FR-940-AC-76", "FR-940-AC-67")]
#[test]
fn task_occurrence_lookup_funds_unmatched_collections_before_the_matched_slice() {
    with_input(&super::fixture::body(1, 2), |bare, owner| {
        let row = bare
            .package()
            .claim_names()
            .unwrap()
            .iter()
            .find(|row| row.name.as_ref() == "TaskClaim")
            .unwrap();
        let occurrence = OccurrenceKey::new(
            bare.node_key(&row.declaration).unwrap(),
            Origin::new(Role::new("claim"), row.occurrence.ordinal),
        );
        let input = owner.input();
        let mut used = 0;
        let selected = input
            .task_sets_for_funded(
                &occurrence,
                &mut |units| {
                    used += units;
                    Ok::<_, ()>(())
                },
                &mut |left, right| Ok(left == right),
            )
            .unwrap();
        assert!(selected.is_some());
        assert!(
            used >= 4,
            "both original task collections are independently visited"
        );
        let mut paid = 0;
        let result = input.task_sets_for_funded(
            &occurrence,
            &mut |units| {
                if paid + units > used - 1 {
                    return Err("first-unpaid-lookup");
                }
                paid += units;
                Ok(())
            },
            &mut |left, right| Ok(left == right),
        );
        assert_eq!(result, Err("first-unpaid-lookup"));
        assert!(paid <= used - 1);
        let missing = OccurrenceKey::new(
            occurrence.node().clone(),
            Origin::new(Role::new("claim"), row.occurrence.ordinal + 1),
        );
        let mut first = true;
        assert_eq!(
            input.task_sets_for_funded(
                &missing,
                &mut |_| {
                    assert!(first);
                    first = false;
                    Err::<(), _>("unpaid-before-miss")
                },
                &mut |left, right| Ok(left == right)
            ),
            Err("unpaid-before-miss")
        );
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
        let mut baseline = V2ReadLimits::fixture().native_join_budget();
        bare.task_product_inputs_for_occurrences(
            owner.refinement_model(),
            owner.input().operations,
            &selected,
            Some(&mut baseline),
            &live,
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
        let mut original = V2ReadLimits::fixture().native_join_budget();
        let result = bare.task_product_inputs_for_occurrences(
            owner.refinement_model(),
            owner.input().operations,
            &selected,
            Some(&mut original),
            &cancel,
        );
        assert!(matches!(
            result,
            Err(TaskInputRefusal::Preparation(InputPreparationStop::Native(
                CheckedTraversalBudgetError::Cancelled {
                    cause: CancelCause::Deadline,
                    ..
                }
            )))
        ));
        assert_eq!(observed.load(Ordering::Relaxed), stop_at);
        assert!(original.consumed().work > 0);
        assert!(original.consumed().work < baseline.consumed().work);
    });
}

#[trace("FR-940-AC-76", "FR-940-AC-67")]
#[test]
fn direct_source_task_selection_keeps_original_prefix_and_observes_cancellation() {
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
    let occurrence = fsl_semantics::source::schedule_claim_occurrence(claim).unwrap();
    let run = |budget: &mut NativeJoinBudget, cancel: &Cancel| {
        let mut context =
            fsl_package::input_preparation::InputPreparation::new(Some(budget), cancel, locus());
        input.prepare_task_occurrence(&occurrence, &mut context)
    };
    let mut baseline = V2ReadLimits::fixture().native_join_budget();
    baseline
        .accounted_charge(NativeJoinChargeKind::Work, 7, locus())
        .unwrap();
    let live = Cancel::new();
    let counting = live.count_charges();
    let selected = run(&mut baseline, &live).unwrap().unwrap();
    assert!(std::ptr::eq(selected.1, claim));
    assert_eq!(selected.2.name(), claim.task_set());
    let stop_at = live.charges() / 2;
    assert!(stop_at > 1);
    drop(counting);
    let work = baseline.consumed().work;
    for bound in [work, work - 1] {
        let mut original = NativeJoinBudget::new(bound, baseline.storage_limit());
        original
            .accounted_charge(NativeJoinChargeKind::Work, 7, locus())
            .unwrap();
        let result = run(&mut original, &Cancel::new());
        if bound == work {
            assert!(std::ptr::eq(result.unwrap().unwrap().1, claim));
            assert_eq!(original.consumed().work, work);
        } else {
            let failure =
                result.expect_err("direct source selection must retain the first unpaid event");
            let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
                paid,
                denied,
                bound: actual,
                ..
            })) = failure.stop()
            else {
                panic!(
                    "direct source selection must retain the original exhausted cause: {failure:?}"
                );
            };
            assert_eq!(actual, bound);
            assert_eq!(paid, original.consumed());
            assert!(u128::from(paid.work) + denied.amount > u128::from(bound));
        }
    }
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
    let mut original = V2ReadLimits::fixture().native_join_budget();
    original
        .accounted_charge(NativeJoinChargeKind::Work, 7, locus())
        .unwrap();
    let result = run(&mut original, &cancel);
    let failure = result.expect_err("direct source selection observes the original cancellation");
    assert!(
        matches!(
            failure.stop(),
            Some(InputPreparationStop::Native(
                CheckedTraversalBudgetError::Cancelled {
                    cause: CancelCause::Deadline,
                    ..
                }
            ))
        ),
        "{failure:?}"
    );
    assert_eq!(observed.load(Ordering::Relaxed), stop_at);
    assert!(original.consumed().work >= 7);
    assert!(original.consumed().work < work);
}
