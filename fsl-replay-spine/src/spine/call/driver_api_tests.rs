// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass};
use filament_semantic_value::supplied_stop::SuppliedLimits;
use fsl_foundation::exec::{Exec, StorageOwner};
use fsl_foundation::SourceIdentity;
use fsl_replay_base::limits::spine_limits::SpineLimits;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::trace;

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

    let CallOutcome::Incomplete(incomplete) = result.outcome else {
        panic!("the caller's exhausted storage owner must stop the run");
    };
    assert_eq!(incomplete.stop.setting.as_deref(), Some("storage.builder_bytes"));
}

