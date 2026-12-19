// SPDX-License-Identifier: AGPL-3.0-or-later
//! Population preparation stops before allocating a projection request.
use super::*;
use crate::input_preparation::InputPreparationStop;
use filament_contract_model::{
    CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind, SelectedExactIdentities,
};
use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::trace;
use std::sync::{
    atomic::{AtomicBool, AtomicUsize, Ordering},
    Arc, OnceLock,
};

fn package() -> Arc<IrCheckedPackage> {
    let directory = crate::read::test_support::fspec_directory().unwrap();
    let fixture = "fixtures/positive-timed-clause-nodes.json";
    let value = serde_json::from_slice(
        &std::fs::read(
            directory
                .path()
                .join("proposals/checked-package-v2")
                .join(fixture),
        )
        .unwrap(),
    )
    .unwrap();
    crate::read::test_support::admitted_fixture(fixture, &value).unwrap()
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "probability-expression-index",
    }
}

fn stop(error: InputPreparationFailure) -> InputPreparationStop {
    error.stop().expect("retain the original preparation stop")
}

fn prepare(
    admitted: &IrCheckedPackage,
    work: u64,
    storage: u64,
    cancel: &Cancel,
    setup: bool,
    armed: Option<&AtomicBool>,
) -> (NativeJoinBudget, Option<InputPreparationFailure>, usize) {
    let bare = crate::BarePackage::new(admitted);
    let identities = SelectedExactIdentities::default();
    let equality = EqualityDecisions::default();
    let projections = ExactProjections::default();
    let mut original = NativeJoinBudget::new(work, storage);
    let mut entered = 0;
    let failure = {
        let mut preparation = InputPreparation::new(Some(&mut original), cancel, locus());
        preparation.work(7).unwrap();
        preparation.storage(3, 0).unwrap();
        let rows = &admitted.resolved_graph().nodes;
        let graph = WireGraph::try_with_operand_rows_native(
            rows.iter().map(|row| &row.node_id),
            &admitted.resolved_graph().operand_rows,
            &mut preparation,
        )
        .unwrap();
        let parameter = rows
            .iter()
            .position(|row| {
                admitted.node_kind(&row.node_id)
                    == Some(CheckedNodeKind::Value(ValueForm::Parameter))
            })
            .expect("the authentic admitted fixture has a parameter binder");
        let binders = vec![graph.keys()[parameter].clone()];
        let predicate = rows
            .iter()
            .position(|row| {
                row.body.literal_read().is_some_and(|literal| {
                    matches!(
                        literal.value,
                        filament_contract_model::CheckedLiteralValue::Boolean(_)
                    )
                })
            })
            .expect("the authentic admitted fixture has a Boolean predicate literal");
        let root = &graph.keys()[predicate];
        let context = RefCell::new(&mut preparation);
        let lookup = LookupPreparation::new(&context);
        let walker = BareWalker::new_with_retained_graph(
            admitted,
            &identities,
            &equality,
            &projections,
            &[],
            &graph,
            &lookup,
        )
        .unwrap();
        if setup {
            if let Some(armed) = armed {
                armed.store(true, Ordering::SeqCst);
            }
            walker
                .with_populations_prepared(&bare)
                .map(|_walker| {
                    // This is the same owned request setup that must remain
                    // unreachable after the original preparation stop.
                    entered += 1;
                    let request = SlotRequest {
                        root: root.clone(),
                        origin: format!("probabilistic {} expression 0", parameter),
                        binders: binders.clone(),
                        level_offset: 0,
                    };
                    assert_eq!(request.binders.len(), 1);
                    assert_eq!(request.binders[0], graph.keys()[parameter]);
                    assert_eq!(request.root, *root);
                })
                .err()
        } else {
            None
        }
    };
    (original, failure, entered)
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn population_setup_keeps_exact_work_and_storage_boundaries_before_slot_request() {
    let package = package();
    let cancel = Cancel::new();
    let (prefix, failure, entered) = prepare(&package, u64::MAX, u64::MAX, &cancel, false, None);
    assert!(failure.is_none());
    assert_eq!(entered, 0);
    let (complete, failure, entered) = prepare(&package, u64::MAX, u64::MAX, &cancel, true, None);
    assert!(failure.is_none());
    assert_eq!(entered, 1);
    assert_eq!(complete.consumed().work, prefix.consumed().work + 1);
    assert_eq!(complete.consumed().storage, prefix.consumed().storage + 1);
    for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
        let required = match kind {
            NativeJoinChargeKind::Work => complete.consumed().work,
            NativeJoinChargeKind::Storage => complete.consumed().storage,
        };
        for bound in [required, required - 1] {
            let (work, storage) = match kind {
                NativeJoinChargeKind::Work => (bound, u64::MAX),
                NativeJoinChargeKind::Storage => (u64::MAX, bound),
            };
            let (original, failure, entered) =
                prepare(&package, work, storage, &cancel, true, None);
            if bound == required {
                assert!(failure.is_none());
                assert_eq!(entered, 1);
                assert_eq!(original.consumed(), complete.consumed());
            } else {
                assert_eq!(entered, 0, "denied setup cannot construct SlotRequest");
                let InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
                    bound: actual,
                    paid,
                    denied,
                    ..
                }) = stop(failure.unwrap())
                else {
                    panic!("retain the original denial")
                };
                assert_eq!(actual, bound);
                assert_eq!(paid, original.consumed());
                assert_eq!(original.first_unpaid(), Some(denied));
                assert_eq!(denied.kind, kind);
                assert_eq!(denied.amount, 1);
                match kind {
                    NativeJoinChargeKind::Work => assert_eq!(paid, prefix.consumed()),
                    NativeJoinChargeKind::Storage => {
                        assert_eq!(paid.work, prefix.consumed().work + 1);
                        assert_eq!(paid.storage, prefix.consumed().storage);
                    }
                }
                assert!(paid.work >= 7 && paid.storage >= 3);
            }
        }
    }
}

#[trace("FR-940-AC-39", "FR-940-AC-67")]
#[test]
fn population_setup_observes_original_deadline_before_slot_request() {
    let package = package();
    let (prefix, _, _) = prepare(&package, u64::MAX, u64::MAX, &Cancel::new(), false, None);
    for trip in [1, 2] {
        let armed = Arc::new(AtomicBool::new(false));
        let polls = Arc::new(AtomicUsize::new(0));
        let retained = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&retained);
        let active = Arc::clone(&armed);
        let count = Arc::clone(&polls);
        let cancel = Cancel::observing(move || {
            if active.load(Ordering::SeqCst) && count.fetch_add(1, Ordering::SeqCst) + 1 == trip {
                weak.upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(CancelCause::Deadline);
            }
        });
        retained.set(cancel.clone()).unwrap();
        let (original, failure, entered) =
            prepare(&package, u64::MAX, u64::MAX, &cancel, true, Some(&armed));
        assert_eq!(entered, 0, "cancelled setup cannot construct SlotRequest");
        let InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
            cause: CancelCause::Deadline,
            paid,
            ..
        }) = stop(failure.unwrap())
        else {
            panic!("retain the original Deadline cancellation")
        };
        assert_eq!(paid, original.consumed());
        assert_eq!(paid.work, prefix.consumed().work + (trip - 1) as u64);
        assert_eq!(paid.storage, prefix.consumed().storage);
        assert_eq!(polls.load(Ordering::SeqCst), trip);
        assert!(original.first_unpaid().is_none());
    }
}
