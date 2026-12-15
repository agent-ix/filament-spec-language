// SPDX-License-Identifier: AGPL-3.0-or-later
//! Parameter-read stops retain the caller after the world is acquired.

use super::*;
use std::sync::atomic::{AtomicU64, Ordering};

fn read_parameters(
    input: &PackageModelInput<'_>,
    cancel: &Cancel,
) -> Result<(), fsl_package_read::bare_slot::CallableSignatureReadFailure> {
    let (function, declaration) = callable(input);
    let world = input
        .value_world_for(input.package())
        .expect("world acquired before parameter read");
    let (original, _) = input
        .input()
        .reference_budget()
        .map(|(budget, limits)| (budget.clone(), limits))
        .unwrap();
    let mut budget = original.lock().unwrap();
    let mut preparation = fsl_package::input_preparation::InputPreparation::new(
        Some(&mut budget),
        cancel,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "parameter-read-control",
        },
    );
    let parameters = input.package().value_function_parameters_in_world(
        &function,
        &declaration,
        &world,
        &mut preparation,
    )?;
    assert_eq!(parameters.unwrap().len(), 1);
    Ok(())
}

#[trace("FR-753-AC-11", "FR-752-AC-26")]
#[test]
fn the_last_parameter_read_charge_retains_its_original_denial_after_world_acquisition() {
    let world = callable_world();
    let complete = with_input(&world, u64::MAX, &Cancel::new(), |input, original| {
        read_parameters(&input, &Cancel::new()).unwrap();
        let consumed = original.lock().unwrap().consumed().work;
        consumed
    });
    let cancel = Cancel::new();
    with_input(&world, complete - 1, &cancel, |input, original| {
        let error = read_parameters(&input, &cancel)
            .expect_err("the final native parameter charge is unpaid");
        let fsl_package_read::bare_slot::CallableSignatureReadFailure::Preparation(failure) = error else {
            panic!("original preparation owner: {error:?}")
        };
        let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
            denied,
            bound,
            paid,
            locus,
        })) = failure.stop()
        else {
            panic!("the original native work denial stays typed: {failure:?}");
        };
        assert_eq!(bound, complete - 1);
        assert_eq!(denied.kind, NativeJoinChargeKind::Work);
        assert_eq!(original.lock().unwrap().consumed(), paid);
        assert_eq!(original.lock().unwrap().first_unpaid(), Some(denied));
        assert_eq!(original.lock().unwrap().first_unpaid_locus(), Some(locus));
    });
}

#[trace("FR-753-AC-11", "FR-752-AC-26")]
#[test]
fn a_parameter_read_after_world_acquisition_retains_the_original_deadline() {
    let world = callable_world();
    let polls = Arc::new(AtomicU64::new(0));
    let seen = polls.clone();
    let observer = Cancel::observing(move || {
        seen.fetch_add(1, Ordering::SeqCst);
    });
    let target = with_input(&world, u64::MAX, &observer, |input, _| {
        let (function, declaration) = callable(&input);
        let owner = input.value_world_for(input.package()).unwrap();
        let (original, _) = input
            .input()
            .reference_budget()
            .map(|(budget, limits)| (budget.clone(), limits))
            .unwrap();
        polls.store(0, Ordering::SeqCst);
        let mut budget = original.lock().unwrap();
        let mut preparation = fsl_package::input_preparation::InputPreparation::new(
            Some(&mut budget),
            &observer,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "parameter-read-control",
            },
        );
        input
            .package()
            .value_function_parameters_in_world(&function, &declaration, &owner, &mut preparation)
            .unwrap();
        polls.load(Ordering::SeqCst)
    });
    assert!(target > 1);
    let slot = Arc::new(std::sync::OnceLock::<Cancel>::new());
    let retained = Arc::downgrade(&slot);
    let seen = polls.clone();
    let cancel = Cancel::observing(move || {
        if seen.fetch_add(1, Ordering::SeqCst) + 1 == target {
            if let Some(handle) = retained.upgrade().and_then(|slot| slot.get().cloned()) {
                handle.cancel(CancelCause::Deadline);
            }
        }
    });
    slot.set(cancel.clone()).unwrap();
    with_input(&world, u64::MAX, &cancel, |input, original| {
        let (function, declaration) = callable(&input);
        let owner = input.value_world_for(input.package()).unwrap();
        polls.store(0, Ordering::SeqCst);
        let mut budget = original.lock().unwrap();
        let mut preparation = fsl_package::input_preparation::InputPreparation::new(
            Some(&mut budget),
            &cancel,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "parameter-read-control",
            },
        );
        let failure = input
            .package()
            .value_function_parameters_in_world(&function, &declaration, &owner, &mut preparation)
            .err()
            .expect("the original parameter read is cancelled");
        let fsl_package_read::bare_slot::CallableSignatureReadFailure::Preparation(failure) = failure else {
            panic!("original preparation owner: {failure:?}")
        };
        let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
            cause,
            paid,
            ..
        })) = failure.stop()
        else {
            panic!("parameter cancellation keeps its original native category: {failure:?}");
        };
        assert_eq!(cause, CancelCause::Deadline);
        assert_eq!(budget.consumed(), paid);
    });
}
