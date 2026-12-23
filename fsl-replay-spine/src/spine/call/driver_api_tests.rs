// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use core::num::NonZeroU64;
use core::sync::atomic::{AtomicUsize, Ordering};
use filament_eval::StopAtStep;
use filament_exact::{Bounds, Cancel, CancelCause, StorageBudget, StorageClass};
use filament_semantic_value::supplied_stop::SuppliedLimits;
use fsl_foundation::exec::{Exec, StorageOwner};
use fsl_foundation::stop_record::StopCause;
use fsl_foundation::SourceIdentity;
use fsl_replay_base::limits::spine_limits::SpineLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;
use std::sync::{Arc, OnceLock};

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction seven using v(): Int[0, 10] pure { 7 }\n";

fn request<'a>(
    cancel: &'a Cancel,
    call: &'a Call,
    packages: &'a ModelPackageInput,
    dependencies: &'a crate::spine::DependencyInput,
    objects: &'a ObjectEnvironment,
) -> RunRequest<'a> {
    RunRequest::new(
        CompileUnit {
            source: SourceIdentity::new("agent-ix", "caller-owner-driver-api"),
            package_name: "caller-owner-driver-api".to_owned(),
            path: "caller-owner-driver-api.native",
            bytes: SOURCE.as_bytes(),
        },
        packages,
        dependencies,
        SpineLimits::default(),
        call,
        objects,
        cancel,
    )
}

#[trace("FR-255-AC-1", "FR-100-AC-27")]
#[test]
fn run_with_exec_uses_the_caller_storage_ledger() {
    let cancel = Cancel::new();
    let bounds = Bounds::new(crate::route::test_limits(), cancel.clone());
    let storage = StorageBudget::new(StorageClass::Builder, 1_000_000);
    let _held = storage
        .reserve(storage.bound())
        .expect("the caller reserves its complete storage grant");
    let exec = Exec::route_root(
        &bounds,
        StorageOwner::new(storage.clone(), crate::route::BUILDER_BYTES_SETTING),
    );
    let call = Call::new(
        "seven".to_owned(),
        Vec::new(),
        crate::route::test_limits(),
        SuppliedLimits::default(),
    );
    let packages = ModelPackageInput::new();
    let dependencies = crate::spine::DependencyInput::default();
    let objects = ObjectEnvironment::default();

    let result = run_with_exec::<fsl_package::UseEmissionBudget>(
        request(&cancel, &call, &packages, &dependencies, &objects),
        &exec,
    )
    .expect("the bounded route returns a typed incomplete result");

    assert_eq!(result.backend, None, "no engine ran");
    let CallOutcome::Incomplete(incomplete) = result.outcome else {
        panic!("the caller's exhausted storage owner must stop the run");
    };
    assert_eq!(
        incomplete.stop.setting.as_deref(),
        Some("storage.builder_bytes")
    );
}

const NESTED: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction one using v(): Int[0, 10] pure { 1 }\nfunction outer using v(): Int[0, 10] pure { one() }\n";

/// Run `outer` under a fresh request owner, stopping before dispatch `step`.
fn stop_outer_at(step: u64) -> CallOutcome {
    let cancel = Cancel::new();
    let bounds = Bounds::new(crate::route::test_limits(), cancel.clone());
    let exec = Exec::route_root(
        &bounds,
        StorageOwner::new(
            StorageBudget::new(StorageClass::Builder, 16 * 1024 * 1024),
            crate::route::BUILDER_BYTES_SETTING,
        ),
    );
    let call = Call::new(
        "outer".to_owned(),
        Vec::new(),
        crate::route::test_limits(),
        SuppliedLimits::default(),
    );
    let packages = ModelPackageInput::new();
    let dependencies = crate::spine::DependencyInput::default();
    let objects = ObjectEnvironment::default();
    let mut request = request(&cancel, &call, &packages, &dependencies, &objects);
    request.unit.bytes = NESTED.as_bytes();

    let result = run_with_stop_at_step::<fsl_package::UseEmissionBudget>(
        request,
        &exec,
        StopAtStep {
            step: NonZeroU64::new(step).expect("steps are numbered from 1"),
            cause: CancelCause::Requested,
        },
    )
    .expect("an injected stop is an incomplete outcome");
    assert!(!cancel.poll(), "injection leaves the caller's handle alone");
    result.outcome
}

#[trace("FR-277-AC-17", "FR-286-AC-5")]
#[test]
fn run_with_stop_at_step_reports_a_reproducible_stop_record() {
    // The step that lands inside the callee is found, never written down: the
    // count is build-specific.
    let (step, incomplete) = (1..64)
        .find_map(|step| match stop_outer_at(step) {
            CallOutcome::Incomplete(incomplete) if incomplete.stop.call_stack.len() == 2 => {
                Some((step, incomplete))
            }
            _ => None,
        })
        .expect("some dispatch is inside the callee");

    let stop = &incomplete.stop;
    assert_eq!(stop.cause, StopCause::Cancelled);
    assert_eq!(stop.setting, None);
    assert_eq!(stop.bound, None);
    assert_eq!(stop.needed, None);
    assert_eq!(stop.position, None, "the call route has no search position");
    assert!(incomplete.location.is_some());
    assert_ne!(stop.call_stack[0].callee, stop.call_stack[1].callee);
    assert_eq!(stop.steps, Some(step));

    let CallOutcome::Incomplete(again) = stop_outer_at(step) else {
        panic!("the same step stops again");
    };
    assert_eq!(again.stop, incomplete.stop);
    assert_eq!(again.stop.steps, incomplete.stop.steps);

    assert!(matches!(
        stop_outer_at(u64::MAX),
        CallOutcome::Completed(CallValue::Integer(_))
    ));
}

/// Run `outer` under a handle that cancels itself at its `at`th poll, and
/// report the polls the run made.
fn run_outer_cancelled_at_poll(at: usize) -> (Result<CallExecution, Box<RunRefusal>>, usize) {
    let polls = Arc::new(AtomicUsize::new(0));
    let handle = Arc::new(OnceLock::<Cancel>::new());
    let cancel = Cancel::observing({
        let (polls, handle) = (Arc::clone(&polls), Arc::clone(&handle));
        move || {
            if polls.fetch_add(1, Ordering::SeqCst) + 1 == at {
                if let Some(cancel) = handle.get() {
                    cancel.cancel(CancelCause::Requested);
                }
            }
        }
    });
    assert!(handle.set(cancel.clone()).is_ok());
    let bounds = Bounds::new(crate::route::test_limits(), cancel.clone());
    let exec = Exec::route_root(
        &bounds,
        StorageOwner::new(
            StorageBudget::new(StorageClass::Builder, 16 * 1024 * 1024),
            crate::route::BUILDER_BYTES_SETTING,
        ),
    );
    let call = Call::new(
        "outer".to_owned(),
        Vec::new(),
        crate::route::test_limits(),
        SuppliedLimits::default(),
    );
    let packages = ModelPackageInput::new();
    let dependencies = crate::spine::DependencyInput::default();
    let objects = ObjectEnvironment::default();
    let mut request = request(&cancel, &call, &packages, &dependencies, &objects);
    request.unit.bytes = NESTED.as_bytes();
    let result = run_with_exec::<fsl_package::UseEmissionBudget>(request, &exec);
    (result, polls.load(Ordering::SeqCst))
}

#[trace("FR-100-AC-12")]
#[test]
fn a_real_cancellation_at_any_poll_is_a_cancelled_refusal() {
    let (live, polls) = run_outer_cancelled_at_poll(usize::MAX);
    assert!(live.is_ok() && polls > 0);
    let mut cancelled = 0;
    for at in 1..=polls {
        match run_outer_cancelled_at_poll(at).0 {
            Err(refusal) => {
                assert!(
                    matches!(*refusal, RunRefusal::Cancelled(CancelCause::Requested)),
                    "poll {at}: {refusal:?}"
                );
                cancelled += 1;
            }
            // A poll whose caller does not act on it leaves the result standing.
            Ok(execution) => assert!(
                matches!(execution.outcome, CallOutcome::Completed(_)),
                "poll {at}: {:?}",
                execution.outcome
            ),
        }
    }
    assert!(cancelled > 0);
}
