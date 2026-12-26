// SPDX-License-Identifier: AGPL-3.0-or-later
//! Raw membership and original-budget controls for the retained native index.
use super::*;
use crate::input_preparation::InputPreparationStop;
use filament_exact::CancelCause;
use ix_trace_rs::trace;
use std::sync::Arc;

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
    let (bounds, storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let mut preparation = InputPreparation::new(&bounds, &storage, locus());
    preparation.poll().unwrap();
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
        .map(|row| keys.key(&row.node_id, &bounds, &storage))
        .collect::<Result<Vec<_>, _>>();
    match (legacy, lookup.entries(&package, &keys)) {
        (Ok(legacy), Ok(native)) => {
            assert_eq!(legacy.len(), native.entries.len());
            for (at, (expected, (actual, id))) in legacy.iter().zip(&native.entries).enumerate() {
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
    let associations = vec![(key.clone(), first), (key.clone(), last)];
    let associations = KeyedIds::new(associations, &mut context.borrow_mut()).unwrap();
    assert!(std::ptr::eq(lookup.id(&associations, &key).unwrap(), last));
    let associations = vec![(key.clone(), last), (key.clone(), first)];
    let associations = KeyedIds::new(associations, &mut context.borrow_mut()).unwrap();
    assert!(std::ptr::eq(lookup.id(&associations, &key).unwrap(), first));
    assert!(lookup.take_failure().is_none());
}

fn miss_case(package: &CheckedPackageV2, cancel: bool) -> Option<InputPreparationFailure> {
    let mut miss = package.resolved_graph().nodes[0].node_id.clone();
    miss.ordinal = u64::MAX;
    let (bounds, storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let mut preparation = InputPreparation::new(&bounds, &storage, locus());
    preparation.poll().unwrap();
    if cancel {
        bounds.cancel().cancel(CancelCause::Deadline);
    }
    let context = RefCell::new(&mut preparation);
    let lookup = LookupPreparation::new(&context);
    assert!(lookup.lookup_node(package, &miss).is_none());
    lookup.take_failure()
}

#[trace("FR-940-AC-67", "FR-940-AC-39")]
#[test]
fn native_lookup_miss_observes_the_original_cancellation() {
    let package = package();
    assert!(miss_case(&package, false).is_none());
    let cancellation = stop(miss_case(&package, true).unwrap());
    assert_eq!(
        cancellation,
        InputPreparationStop::Cancelled {
            cause: CancelCause::Deadline
        },
        "retain only the original Deadline cancellation"
    );
}

#[test]
fn native_row_reservation_denial_precedes_vec_growth() {
    let mut rows = Vec::<u8>::new();
    let mut admitted_rows = 0;
    let mut admitted_bytes = 0;
    let mut allocation_calls = 0;
    let result = reserve_native_rows_with(
        &mut rows,
        2,
        || "overflow",
        |count| {
            assert_eq!(count, 2);
            Ok::<_, &'static str>(())
        },
        |count, bytes| {
            admitted_rows = count;
            admitted_bytes = bytes;
            Ok(())
        },
        |_| Err("allocation permit denied"),
        |values, count| {
            allocation_calls += 1;
            values
                .try_reserve_exact(count)
                .map_err(|_| "allocator failed")
        },
    );

    assert_eq!(result, Err("allocation permit denied"));
    assert_eq!(admitted_rows, 2, "logical row storage was admitted first");
    assert_eq!(admitted_bytes, 2 * std::mem::size_of::<u8>());
    assert_eq!(allocation_calls, 0, "denial precedes allocator invocation");
    assert_eq!(rows.capacity(), 0);
}
