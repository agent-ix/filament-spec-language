// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use core::sync::atomic::{AtomicUsize, Ordering};
use filament_exact::{Bounds, Cancel, CancelCause, StorageBudget, StorageClass};
use filament_semantic_value::supplied_stop::SuppliedLimits;
use fsl_foundation::exec::{Exec, StorageOwner};
use fsl_foundation::SourceIdentity;
use fsl_replay_base::limits::spine_limits::SpineLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;
use std::sync::{Arc, OnceLock};

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction seven using v(): Int[0, 10] pure { 7 }\n";
const NESTED: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction one using v(): Int[0, 10] pure { 1 }\nfunction outer using v(): Int[0, 10] pure { one() }\n";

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
