// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete callable bodies use the original loan after the header has succeeded.

use super::*;
use std::sync::atomic::{AtomicU64, Ordering};

fn read_body(
    input: &PackageModelInput<'_>,
    cancel: &Cancel,
) -> Result<(), fsl_package_read::CallableReadFailure> {
    let (function, declaration) = callable(input);
    let world = input
        .value_world_for(
            input.package(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
    let parameters = input
        .value_parameters_for(
            input.package(),
            &function,
            &declaration,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
    assert_eq!(parameters.unwrap().len(), 1);
    let model_input = input.input();
    let original = model_input.reference_budget().unwrap().0;
    let mut budget = original.lock().unwrap();
    let mut preparation = fsl_package::input_preparation::InputPreparation::new(
        Some(&mut budget),
        cancel,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "body-read-control",
        },
    );
    let projection = input
        .package()
        .project_value_function_in_world(&function, &declaration, &world, &mut preparation)?
        .expect("the genuine comparison body has a native projection");
    assert_eq!(projection.selected_function().unwrap().parameters.len(), 1);
    Ok(())
}

#[trace("FR-752-AC-26", "FR-753-AC-11")]
#[test]
fn complete_body_read_retains_its_last_original_denial_after_signature_success() {
    let world = callable_world();
    let complete = with_input(&world, u64::MAX, &Cancel::new(), |input, original| {
        read_body(&input, &Cancel::new()).unwrap();
        let paid = original.lock().unwrap().consumed().work;
        paid
    });
    with_input(&world, complete - 1, &Cancel::new(), |input, original| {
        let error = read_body(&input, &Cancel::new()).expect_err("the final body charge is unpaid");
        let fsl_package_read::CallableReadFailure::Preparation(failure) = error else {
            panic!("original body preparation owner: {error:?}")
        };
        let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
            denied,
            bound,
            paid,
            locus,
        })) = failure.stop()
        else {
            panic!("original body denial: {failure:?}")
        };
        assert_eq!(bound, complete - 1);
        assert_eq!(denied.kind, NativeJoinChargeKind::Work);
        assert_eq!(locus.form, "body-read-control");
        let original = original.lock().unwrap();
        assert_eq!(original.consumed(), paid);
        assert_eq!(original.first_unpaid(), Some(denied));
        assert_eq!(original.first_unpaid_locus(), Some(locus));
    });
}

#[trace("FR-752-AC-26", "FR-753-AC-11")]
#[test]
fn complete_body_read_retains_deadline_after_signature_success() {
    let world = callable_world();
    let polls = Arc::new(AtomicU64::new(0));
    let seen = Arc::clone(&polls);
    let observer = Cancel::observing(move || {
        seen.fetch_add(1, Ordering::SeqCst);
    });
    let last = with_input(&world, u64::MAX, &observer, |input, _| {
        polls.store(0, Ordering::SeqCst);
        read_body(&input, &observer).unwrap();
        polls.load(Ordering::SeqCst)
    });
    assert!(last > 1);
    let slot = Arc::new(std::sync::OnceLock::<Cancel>::new());
    let handle = Arc::downgrade(&slot);
    let seen = Arc::clone(&polls);
    let cancel = Cancel::observing(move || {
        if seen.fetch_add(1, Ordering::SeqCst) + 1 == last {
            if let Some(cancel) = handle.upgrade().and_then(|slot| slot.get().cloned()) {
                cancel.cancel(CancelCause::Deadline);
            }
        }
    });
    slot.set(cancel.clone()).unwrap();
    with_input(&world, u64::MAX, &cancel, |input, original| {
        polls.store(0, Ordering::SeqCst);
        let error =
            read_body(&input, &cancel).expect_err("the body keeps its observing cancellation");
        let fsl_package_read::CallableReadFailure::Preparation(failure) = error else {
            panic!("original body preparation owner: {error:?}")
        };
        let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
            cause,
            paid,
            locus,
        })) = failure.stop()
        else {
            panic!("original body cancellation: {failure:?}")
        };
        assert_eq!(cause, CancelCause::Deadline);
        assert_eq!(locus.form, "body-read-control");
        assert_eq!(original.lock().unwrap().consumed(), paid);
    });
}
