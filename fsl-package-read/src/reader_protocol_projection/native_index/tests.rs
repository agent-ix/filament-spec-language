// SPDX-License-Identifier: AGPL-3.0-or-later
//! Raw membership and original-budget controls for the retained native index.
use super::*;
use crate::input_preparation::InputPreparationStop;
use filament_contract_model::{
    CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind,
};
use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::trace;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc, OnceLock,
};

fn package() -> Arc<CheckedPackageV2> {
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
    match error {
        InputPreparationFailure::Stop(original)
        | InputPreparationFailure::Graph(crate::wire_id::NativeWireGraphError::Funding(original)) => {
            original
        }
        other => panic!("retain the original native lookup stop: {other:?}"),
    }
}

#[trace("FR-940-AC-67", "FR-940-AC-39")]
#[test]
fn native_lookup_preserves_exact_raw_membership_and_original_inverse_associations() {
    let package = package();
    let rows = &package.resolved_graph().nodes;
    let target = &rows[0].node_id;
    let expected = rows.iter().rfind(|row| row.node_id == *target).unwrap();
    let mut miss = target.clone();
    miss.ordinal = u64::MAX;
    assert!(rows.iter().all(|row| row.node_id != miss));
    let cancel = Cancel::new();
    let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let mut preparation = InputPreparation::new(Some(&mut original), &cancel, locus());
    preparation.work(7).unwrap();
    let keys = WireGraph::try_with_operand_rows_native(
        rows.iter().map(|row| &row.node_id),
        &package.resolved_graph().operand_rows,
        &mut preparation,
    )
    .unwrap();
    let context = RefCell::new(&mut preparation);
    let lookup = LookupPreparation::new(&context);
    assert!(std::ptr::eq(
        lookup.lookup_node(&package, target).unwrap(),
        expected
    ));
    assert!(lookup.lookup_node(&package, &miss).is_none());
    assert!(
        lookup.take_failure().is_none(),
        "a funded miss is an ordinary raw-membership miss"
    );
    let legacy = rows
        .iter()
        .map(|row| keys.key(&row.node_id))
        .collect::<Result<Vec<_>, _>>();
    match (legacy, lookup.entries(&package, &keys)) {
        (Ok(legacy), Ok(native)) => {
            assert_eq!(legacy.len(), native.len());
            for (at, (expected, (actual, id))) in legacy.iter().zip(&native).enumerate() {
                assert_eq!(expected, actual);
                assert!(std::ptr::eq(*id, &rows[at].node_id));
            }
        }
        (
            Err(original),
            Err(InputPreparationFailure::Graph(crate::wire_id::NativeWireGraphError::Wire(native))),
        ) => {
            assert_eq!(
                std::mem::discriminant(&original),
                std::mem::discriminant(&native)
            );
        }
        (_, other) => panic!("retain the original arbitrary-ID/slot boundary: {other:?}"),
    }
    // A duplicate inverse key retains its actual last associated original ID,
    // independently of the graph's own index for that key.
    let key = keys.keys()[0].clone();
    let first = &rows[0].node_id;
    let last = &rows.last().unwrap().node_id;
    let associations = [(key.clone(), first), (key.clone(), last)];
    assert!(std::ptr::eq(lookup.id(&associations, &key).unwrap(), last));
    let associations = [(key.clone(), last), (key.clone(), first)];
    assert!(std::ptr::eq(lookup.id(&associations, &key).unwrap(), first));
    assert!(lookup.take_failure().is_none());
}

fn miss_case(
    package: &CheckedPackageV2,
    bound: u64,
    cancel: &Cancel,
) -> (NativeJoinBudget, Option<InputPreparationFailure>) {
    let mut miss = package.resolved_graph().nodes[0].node_id.clone();
    miss.ordinal = u64::MAX;
    let mut original = NativeJoinBudget::new(bound, u64::MAX);
    let failure = {
        let mut preparation = InputPreparation::new(Some(&mut original), cancel, locus());
        preparation.work(7).unwrap();
        let context = RefCell::new(&mut preparation);
        let lookup = LookupPreparation::new(&context);
        assert!(lookup.lookup_node(package, &miss).is_none());
        lookup.take_failure()
    };
    (original, failure)
}

#[trace("FR-940-AC-67", "FR-940-AC-39")]
#[test]
fn native_lookup_miss_keeps_original_exact_boundary_and_observing_stop() {
    let package = package();
    let (complete, failure) = miss_case(&package, u64::MAX, &Cancel::new());
    assert!(failure.is_none());
    let required = complete.consumed().work;
    let (exact, failure) = miss_case(&package, required, &Cancel::new());
    assert!(failure.is_none());
    assert_eq!(exact.consumed().work, required);
    let (denied, failure) = miss_case(&package, required - 1, &Cancel::new());
    let InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
        bound,
        paid,
        denied: unpaid,
        ..
    }) = stop(failure.unwrap())
    else {
        panic!("the original native work denial")
    };
    assert_eq!(bound, required - 1);
    assert_eq!(paid, denied.consumed());
    assert_eq!(denied.first_unpaid(), Some(unpaid));
    assert_eq!(unpaid.kind, NativeJoinChargeKind::Work);
    assert!(paid.work >= 7);
    assert!(u128::from(paid.work) + unpaid.amount > u128::from(bound));
    let polls = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&polls);
    let counting = Cancel::observing(move || {
        count.fetch_add(1, Ordering::SeqCst);
    });
    assert!(miss_case(&package, u64::MAX, &counting).1.is_none());
    let trip = polls.load(Ordering::SeqCst) / 2;
    assert!(trip > 4);
    let retained = Arc::new(OnceLock::<Cancel>::new());
    let weak = Arc::downgrade(&retained);
    let polls = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&polls);
    let cancel = Cancel::observing(move || {
        if count.fetch_add(1, Ordering::SeqCst) + 1 == trip {
            weak.upgrade()
                .unwrap()
                .get()
                .unwrap()
                .cancel(CancelCause::Deadline);
        }
    });
    retained.set(cancel.clone()).unwrap();
    let (original, failure) = miss_case(&package, u64::MAX, &cancel);
    let cancellation = stop(failure.unwrap());
    assert!(
        matches!(
            cancellation,
            InputPreparationStop::Cancelled(CancelCause::Deadline)
                | InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
                    cause: CancelCause::Deadline,
                    ..
                })
        ),
        "retain only the original Deadline cancellation: {cancellation:?}"
    );
    assert!(original.consumed().work >= 7 && original.consumed().work < required);
}


#[trace("FR-630-AC-13")]
#[test]
fn native_row_reservation_denial_precedes_vec_growth() {
    let cancel = Cancel::new();
    let mut original = NativeJoinBudget::new(u64::MAX, 2);
    let failure = {
        let mut preparation = InputPreparation::new(Some(&mut original), &cancel, locus());
        let context = RefCell::new(&mut preparation);
        let lookup = LookupPreparation::new(&context);
        let native = lookup.types();
        let mut rows = Vec::<u8>::new();
        assert!(reserve_native_rows(&mut rows, 2, &native).is_err());
        assert_eq!(rows.len(), 0);
        assert_eq!(rows.capacity(), 0, "denial occurs before allocator growth");
        lookup.take_failure()
    };
    match stop(failure.expect("the original allocation reservation refusal")) {
        InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
            bound,
            paid,
            denied,
            ..
        }) => {
            assert_eq!(bound, 2);
            assert!(paid.storage > 0, "logical row storage was admitted first");
            assert_eq!(denied.kind, NativeJoinChargeKind::Storage);
            assert_eq!(original.consumed().storage, paid.storage);
        }
        InputPreparationStop::Native(CheckedTraversalBudgetError::ReadStorageExhausted {
            requested,
            ..
        }) => assert!(requested > 0, "the allocator reservation is refused"),
        other => panic!("retain the original storage denial: {other:?}"),
    }
}
