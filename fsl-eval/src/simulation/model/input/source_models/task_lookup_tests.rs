// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed task-availability lookup retains the original native first stop.

use super::{PendingPackageForm, UnavailableSourceModels};
use filament_contract_model::{
    CheckedNodeId, CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind,
    NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{Cancel, CancelCause};
use fsl_package_read::input_preparation::InputPreparationStop;
use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
use fsl_package_read::source_model_read::SourceModelFault;
use fsl_package_read::BarePackage;
use ix_trace_rs::trace;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc, OnceLock,
};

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
    let mut witness_budget = limits.native_join_budget();
    let identities = fsl_package::identity_rows(&emission, &original, &mut witness_budget)
        .unwrap()
        .to_bytes(&original)
        .unwrap();
    let equality = fsl_package::equality_witness(&emission, &original, &mut witness_budget)
        .unwrap()
        .to_bytes(&original)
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
    let equality = fsl_package::ReadEqualityRows::read(&equality, &admitted).unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut witness_budget,
        )
        .unwrap();
    let mut original = limits.native_join_budget();
    let (_, unavailable) =
        UnavailableSourceModels::read(&bare, true, true, Some(&mut original), &Cancel::new(), None)
            .unwrap();
    let mut found = Vec::new();
    for claim in bare.package().schedulability_claims() {
        if let Some(fault) = unavailable
            .task_refusal(
                claim.declaration(),
                claim.occurrence().ordinal,
                &mut InputPreparation::new(Some(&mut original), &Cancel::new(), locus(0)),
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

fn prior(original: &mut NativeJoinBudget) {
    original
        .accounted_charge(NativeJoinChargeKind::Work, 7, locus(0))
        .unwrap();
}

fn lookup<'a>(
    unavailable: &'a UnavailableSourceModels,
    key: &CheckedNodeId,
    ordinal: u64,
    original: &mut NativeJoinBudget,
    cancel: &Cancel,
) -> Result<Option<(&'a str, &'a SourceModelFault)>, PendingPackageForm> {
    unavailable
        .task_refusal(
            key,
            ordinal,
            &mut InputPreparation::new(Some(original), cancel, locus(0)),
        )
        .map_err(PendingPackageForm::from)
}

fn stop(error: PendingPackageForm) -> CheckedTraversalBudgetError {
    let PendingPackageForm::Preparation(failure) = error else {
        panic!("original native availability stop: {error:?}")
    };
    match *failure {
        InputPreparationFailure::Stop(InputPreparationStop::Native(original))
        | InputPreparationFailure::Graph(
            fsl_package_base::wire_id::NativeWireGraphError::Funding(InputPreparationStop::Native(
                original,
            )),
        ) => original,
        other => panic!("original native availability stop: {other:?}"),
    }
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-76", "FR-940-AC-77")]
fn task_availability_borrows_long_prefix_hits_and_late_misses_at_original_boundaries() {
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
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let (expected_identity, expected_fault) =
            lookup(unavailable, hit, ordinal, &mut original, &Cancel::new())
                .unwrap()
                .unwrap();
        let missing_name = format!("{}Z", "TaskAvailabilityLongSharedPrefix".repeat(8));
        let names = bare.package().claim_names().unwrap();
        let missing = &names
            .iter()
            .find(|row| row.name.as_ref() == missing_name)
            .unwrap()
            .declaration;
        assert!(
            lookup(unavailable, missing, ordinal, &mut original, &Cancel::new())
                .unwrap()
                .is_none()
        );
        for (key, ordinal, expected) in [
            (hit, ordinal, true),
            (fallback, u64::MAX, true),
            (missing, ordinal, false),
        ] {
            let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
            prior(&mut original);
            let found = lookup(unavailable, key, ordinal, &mut original, &Cancel::new()).unwrap();
            assert_eq!(found.is_some(), expected);
            if let Some((identity, fault)) = found {
                assert!(std::ptr::eq(identity.as_ptr(), expected_identity.as_ptr()));
                assert!(std::ptr::eq(fault, expected_fault));
            }
            let paid = original.consumed();
            assert!(paid.work > 7);
            assert!(paid.storage > 0);
            for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
                for below in [false, true] {
                    let bound = match kind {
                        NativeJoinChargeKind::Work => paid.work,
                        NativeJoinChargeKind::Storage => paid.storage,
                    } - u64::from(below);
                    let mut original = match kind {
                        NativeJoinChargeKind::Work => NativeJoinBudget::new(bound, u64::MAX),
                        NativeJoinChargeKind::Storage => NativeJoinBudget::new(u64::MAX, bound),
                    };
                    prior(&mut original);
                    let result = lookup(unavailable, key, ordinal, &mut original, &Cancel::new());
                    if !below {
                        assert_eq!(result.unwrap().is_some(), expected);
                        assert_eq!(original.consumed(), paid);
                    } else {
                        let CheckedTraversalBudgetError::Exhausted {
                            denied,
                            paid: stopped,
                            bound: actual,
                            ..
                        } = stop(result.unwrap_err())
                        else {
                            panic!("first unpaid availability operation");
                        };
                        assert_eq!(actual, bound);
                        assert_eq!(denied.kind, kind);
                        assert_eq!(stopped, original.consumed());
                        let prefix = match kind {
                            NativeJoinChargeKind::Work => stopped.work,
                            NativeJoinChargeKind::Storage => stopped.storage,
                        };
                        assert!(u128::from(prefix) + denied.amount > u128::from(bound));
                    }
                }
            }
        }
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-76", "FR-940-AC-77")]
fn task_availability_observes_cancellation_inside_long_prefix_comparisons() {
    fixture(|bare, packages, _unavailable| {
        let (key, ordinal) = selected_claim(bare);
        let live = Cancel::new();
        // This direct constructor reaches the selected_tasks=None availability
        // filter; the getter is the same caller used by the package frontend.
        let mut owner_budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let owner = super::super::PackageModelInput::of_trace_input_for_refinements(
            super::super::TraceInputRequest {
                dense_observer: None,
                package: bare,
                packages,
                normalization: Default::default(),
                cancel: &live,
                timed_trace: false,
                source_objects: true,
                retain_unavailable_sources: true,
                native_budget: Some(&mut owner_budget),
                refinements: None,
                selected_tasks: None,
                held_keys: None,
                ordinary_item_scope: false,
            },
        )
        .unwrap();
        let call = |budget: &mut NativeJoinBudget, cancel: &Cancel| {
            owner.task_source_unavailable(
                key,
                ordinal,
                &mut InputPreparation::new(Some(budget), cancel, locus(0)),
            )
        };
        let counting = live.count_charges();
        let mut baseline = NativeJoinBudget::new(u64::MAX, u64::MAX);
        prior(&mut baseline);
        assert!(call(&mut baseline, &live).unwrap());
        let stop_at = live.charges() as usize / 2;
        assert!(stop_at > 1);
        drop(counting);
        let observed = Arc::new(AtomicUsize::new(0));
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let seen = Arc::clone(&observed);
        let cancel = Cancel::observing(move || {
            if seen.fetch_add(1, Ordering::Relaxed) + 1 == stop_at {
                weak.upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(CancelCause::Deadline);
            }
        });
        slot.set(cancel.clone()).unwrap();
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        prior(&mut original);
        assert!(matches!(
            stop(call(&mut original, &cancel).unwrap_err()),
            CheckedTraversalBudgetError::Cancelled {
                cause: CancelCause::Deadline,
                ..
            }
        ));
        assert_eq!(observed.load(Ordering::Relaxed), stop_at);
        assert!(
            original.consumed().work >= 7 && original.consumed().work < baseline.consumed().work
        );
    });
}
