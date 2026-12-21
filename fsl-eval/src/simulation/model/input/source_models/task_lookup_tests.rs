// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed task-availability lookup retains the original native first stop.

use super::{PendingPackageForm, UnavailableSourceModels};
use filament_contract_model::{
    CheckedNodeId, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{Bounds, Cancel, CancelCause, Stop, StorageBudget, StorageClass};
use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
use fsl_package_read::source_model_read::SourceModelFault;
use fsl_package_read::BarePackage;
use ix_trace_rs::trace;

fn fixture(
    check: impl FnOnce(
        &BarePackage<'_>,
        &fsl_semantics::model::intake::ModelPackageInput,
        &UnavailableSourceModels,
    ),
) {
    let prefix = "TaskAvailabilityLongSharedPrefix".repeat(8);
    let mut source = String::from("dimension Time; unit ms : Time = rational(1,1);\nobject O { n: Int[0,9]; operation step() modifies self.n; }\ntaskset Tasks { task command periodic 10 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo; }\nrelease Tasks.command on O::step;\ntime O dense unit ms;\n");
    for suffix in ["A", "B", "C"] {
        source.push_str(&format!(
            "schedulable {prefix}{suffix} on Tasks under fixed_priority;\n"
        ));
    }
    source.push_str(&format!("taskset Independent {{ task isolated periodic 10 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo; }}\nschedulable {prefix}Z on Independent under fixed_priority;\n"));
    let (checked, packages) = super::super::tests::owner_fixture(
        "profile t = \"filament.temporal.complete/v1\";",
        &source,
    );
    let emission = fsl_package::emit(
        &checked,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::new(1 << 24)),
    )
    .unwrap();
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let original =
        fsl_package::admit_checked_package(emission.package().bytes(), &packages, limits).unwrap();
    let mut witness_budget = limits.native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let identities = fsl_package::identity_rows(&emission, &original, &mut witness_budget)
        .unwrap()
        .to_bytes(&original, &kernel().0, &kernel().1)
        .unwrap();
    let equality = fsl_package::equality_witness(&emission, &original, &mut witness_budget)
        .unwrap()
        .to_bytes(&original, &kernel().0, &kernel().1)
        .unwrap();
    let mut wire: serde_json::Value = serde_json::from_slice(emission.package().bytes()).unwrap();
    assert!(wire
        .as_object_mut()
        .unwrap()
        .remove("operation_effects")
        .is_some());
    let bytes = serde_json::to_vec(&wire).unwrap();
    let admitted = fsl_package::admit_checked_package(&bytes, &packages, limits).unwrap();
    let identities =
        fsl_package::ReadIdentityRows::read(&identities, &admitted, &mut witness_budget).unwrap();
    let equality =
        fsl_package::ReadEqualityRows::read(&equality, &admitted, &kernel().0, &kernel().1)
            .unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut witness_budget,
        )
        .unwrap();
    let mut original = limits.native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let (_, unavailable) =
        UnavailableSourceModels::read_bounded(&bare, true, true, original.bounds(), original.storage(), None)
            .unwrap();
    let mut found = Vec::new();
    for claim in bare.package().schedulability_claims() {
        if let Some(fault) = unavailable
            .task_refusal(
                claim.declaration(),
                claim.occurrence().ordinal,
                &mut InputPreparation::of(&original, locus(0)),
            )
            .unwrap()
        {
            found.push(fault);
        }
    }
    assert_eq!(found.len(), 3);
    assert!(matches!(
        found[0].1,
        SourceModelFault::MissingOperationEffect { .. }
    ));
    assert!(found
        .iter()
        .all(|(_, fault)| std::ptr::eq(*fault, found[0].1)));
    check(&bare, &packages, &unavailable);
}

fn locus(row: usize) -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(row),
        form: "source-model-dependencies",
    }
}

fn selected_claim<'a>(bare: &'a BarePackage<'a>) -> (&'a CheckedNodeId, u64) {
    let claim = bare
        .package()
        .schedulability_claims()
        .filter(|row| row.release_bindings().next().is_some())
        .last()
        .unwrap();
    (claim.declaration(), claim.occurrence().ordinal)
}

fn lookup<'a>(
    unavailable: &'a UnavailableSourceModels,
    key: &CheckedNodeId,
    ordinal: u64,
    bounds: &Bounds,
) -> Result<Option<(&'a str, &'a SourceModelFault)>, PendingPackageForm> {
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 30);
    unavailable
        .task_refusal(
            key,
            ordinal,
            &mut InputPreparation::new(bounds, &storage, locus(0)),
        )
        .map_err(PendingPackageForm::from)
}

fn stop(error: PendingPackageForm) -> Stop {
    let PendingPackageForm::Preparation(failure) = error else {
        panic!("original native availability stop: {error:?}")
    };
    match *failure {
        InputPreparationFailure::Stop(original)
        | InputPreparationFailure::Graph(fsl_package_base::wire_id::NativeWireGraphError::Funding(
            original,
        )) => original,
        other => panic!("original native availability stop: {other:?}"),
    }
}

/// Bounds over the fixture limits whose handle `cancelled` decides.
fn bounds(cancelled: bool) -> Bounds {
    let cancel = Cancel::new();
    if cancelled {
        cancel.cancel(CancelCause::Deadline);
    }
    Bounds::new(crate::test_support::value_limits(), cancel)
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-76", "FR-940-AC-77")]
fn task_availability_borrows_long_prefix_hits_and_late_misses_and_keeps_the_caller_stop() {
    fixture(|bare, _, unavailable| {
        let (hit, ordinal) = selected_claim(bare);
        // The release's authenticated source owner exercises declaration-only
        // fallback; the hit and independent miss retain their long-prefix keys.
        let claim = bare
            .package()
            .schedulability_claims()
            .find(|claim| claim.declaration() == hit)
            .unwrap();
        let binding = claim.release_bindings().next().unwrap();
        let fallback = binding.operation_declaring_identity();
        let (expected_identity, expected_fault) = lookup(unavailable, hit, ordinal, &bounds(false))
            .unwrap()
            .unwrap();
        let missing_name = format!("{}Z", "TaskAvailabilityLongSharedPrefix".repeat(8));
        let names = bare.package().claim_names().unwrap();
        let missing = &names
            .iter()
            .find(|row| row.name.as_ref() == missing_name)
            .unwrap()
            .declaration;
        for (key, ordinal, expected) in [
            (hit, ordinal, true),
            (fallback, u64::MAX, true),
            (missing, ordinal, false),
        ] {
            let found = lookup(unavailable, key, ordinal, &bounds(false)).unwrap();
            assert_eq!(found.is_some(), expected);
            if let Some((identity, fault)) = found {
                assert!(std::ptr::eq(identity.as_ptr(), expected_identity.as_ptr()));
                assert!(std::ptr::eq(fault, expected_fault));
            }
            assert_eq!(
                stop(lookup(unavailable, key, ordinal, &bounds(true)).unwrap_err()),
                Stop::Cancelled {
                    cause: CancelCause::Deadline
                }
            );
        }
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-76", "FR-940-AC-77")]
fn task_availability_observes_the_caller_cancellation_through_the_owner() {
    fixture(|bare, packages, _unavailable| {
        let (key, ordinal) = selected_claim(bare);
        // This direct constructor reaches the selected_tasks=None availability
        // filter; the getter is the same caller used by the package frontend.
        let owner_bounds = bounds(false);
        let owner_storage = StorageBudget::new(StorageClass::Workspace, 1 << 30);
        let owner = super::super::PackageModelInput::of_trace_input_for_refinements(
            super::super::TraceInputRequest {
                dense_observer: None,
                package: bare,
                packages,
                normalization: Default::default(),
                timed_trace: false,
                source_objects: true,
                retain_unavailable_sources: true,
                owner: super::super::InputBudget::Bounded(&owner_bounds, &owner_storage),
                refinements: None,
                selected_tasks: None,
                held_keys: None,
                ordinary_item_scope: false,
            },
        )
        .unwrap();
        let storage = StorageBudget::new(StorageClass::Workspace, 1 << 30);
        let call = |bounds: &Bounds| {
            owner.task_source_unavailable(
                key,
                ordinal,
                &mut InputPreparation::new(bounds, &storage, locus(0)),
            )
        };
        assert!(call(&bounds(false)).unwrap());
        assert_eq!(
            stop(call(&bounds(true)).unwrap_err()),
            Stop::Cancelled {
                cause: CancelCause::Deadline
            }
        );
    });
}

/// Value limits and a builder owner no fixture reaches.
fn kernel() -> (Bounds, StorageBudget) {
    (
        Bounds::new(crate::test_support::value_limits(), Cancel::new()),
        StorageBudget::new(StorageClass::Builder, 1 << 30),
    )
}
