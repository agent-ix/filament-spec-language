// SPDX-License-Identifier: AGPL-3.0-or-later
//! A genuine poisoned preparation cache remains a tool fault.

use super::*;
use filament_semantic_value::catalog::{CatalogCode, Category};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};

#[trace("FR-752-AC-25", "FR-752-AC-26")]
#[test]
fn a_genuinely_poisoned_preparation_cache_retains_its_fault_before_root_admission() {
    let mut world = temporal_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let request = request(&world, &initial, 10_000);
    let armed = std::sync::Arc::new(AtomicBool::new(false));
    let observer_armed = armed.clone();
    let observer = Cancel::observing(move || {
        assert!(
            !observer_armed.swap(false, Ordering::SeqCst),
            "test-induced observer panic while original preparation locks are borrowed"
        );
    });
    with_input(&world, u64::MAX, &observer, |input, original| {
        input
            .prepare_model_based_target(
                &request,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap();
        let paid = original.lock().unwrap().consumed();
        armed.store(true, Ordering::SeqCst);
        let unwind = catch_unwind(AssertUnwindSafe(|| {
            input.prepare_model_based_target(
                &request,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
        }));
        assert!(
            unwind.is_err(),
            "the real observer poisoned the borrowed locks"
        );
        let poison_cause = match original.lock() {
            Ok(_) => panic!("the original ledger must be poisoned by the observer unwind"),
            Err(poisoned) => {
                assert_eq!(poisoned.get_ref().consumed(), paid);
                assert!(poisoned.get_ref().first_unpaid().is_none());
                poisoned.to_string()
            }
        };
        let admission = CountAdmission::default();
        let result = catch_unwind(AssertUnwindSafe(|| {
            run_model_based_test(
                ModelBasedTestInput::Package(&input),
                &request,
                &admission,
                &observer,
            )
        }))
        .expect("the sole entry returns the typed cache fault without another panic");
        let ModelBasedTestError::Fault(fault) =
            result.expect_err("no accepted record is published")
        else {
            panic!("a poisoned native cache is not a request refusal");
        };
        assert_eq!(fault.stage(), "model-input");
        assert_eq!(fault.invariant(), "original-input-lock-is-available");
        assert_eq!(
            fault.catalog_code(),
            CatalogCode::new("runtime_invariant", "established-invariant-broken")
        );
        assert_eq!(fault.category(), Category::InternalFailure);
        assert_eq!(fault.category().exit_code(), 30);
        assert!(fault
            .named()
            .iter()
            .any(|(name, value)| *name == "lock" && value == "model-based-targets"));
        assert!(fault
            .named()
            .iter()
            .any(|(name, value)| *name == "source" && value == &poison_cause));
        assert_eq!(admission.0.get(), 0);
        let retained = input
            .input()
            .reference_budget()
            .map(|(budget, _)| budget.clone())
            .unwrap();
        assert!(std::sync::Arc::ptr_eq(&retained, &original));
        match original.lock() {
            Ok(_) => panic!("production did not recover the poisoned original ledger"),
            Err(poisoned) => {
                assert_eq!(poisoned.get_ref().consumed(), paid);
                assert!(poisoned.get_ref().first_unpaid().is_none());
            }
        };
    });
}
