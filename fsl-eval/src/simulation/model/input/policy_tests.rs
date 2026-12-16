// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected policy queries borrow the input's original allowance and cancellation.

use super::*;
use filament_contract_model::{
    CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind,
};
use filament_exact::{CancelCause, Origin, Role};
use fsl_package_read::input_preparation::InputPreparationStop;
use fsl_package_read::{BareClauseRefusal, BareSelectionFailure, ProbabilityReadFailure};
use ix_trace_rs::trace;
use std::sync::{Arc, Mutex};

fn with_owner<R>(
    mut original: NativeJoinBudget,
    cancel: &filament_exact::Cancel,
    check: impl FnOnce(&PackageModelInput<'_>, &Arc<Mutex<NativeJoinBudget>>, &OccurrenceKey) -> R,
) -> R {
    let packages = fsl_model_intake::package_input([include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../fsl-package-read/src/bare_probability/fixtures/places/domain-0.json"
    ))
    .as_slice()])
    .unwrap();
    let limits = fsl_package::V2ReadLimits::fixture();
    let admitted = fsl_package::admit_checked_package(
        include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../fsl-package-read/src/bare_probability/fixtures/places/package.json"
        )),
        &packages,
        limits,
    )
    .unwrap();
    let identities = fsl_package::ReadIdentityRows::read(
        include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../fsl-package-read/src/bare_probability/fixtures/places/identities.json"
        )),
        &admitted,
        &mut original,
    )
    .unwrap();
    let equality = fsl_package::ReadEqualityRows::read(
        include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../fsl-package-read/src/bare_probability/fixtures/places/equality.json"
        )),
        &admitted,
    )
    .unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut original,
        )
        .unwrap();
    let selected = fsl_package::AnalysisView::claim_name(&bare, "Alpha").unwrap();
    let owner = PackageModelInput::of_item_inputs_cancellable(
        &bare,
        None,
        &[],
        &packages,
        Default::default(),
        cancel,
        &mut original,
    )
    .unwrap();
    let ledger = Arc::new(Mutex::new(original));
    let owner = owner.with_reference_budget(
        Arc::clone(&ledger),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let claim = OccurrenceKey::new(
        owner
            .prepare_node_key(owner.package(), &selected.declaration)
            .unwrap(),
        Origin::new(Role::new("claim"), selected.occurrence.ordinal),
    );
    check(&owner, &ledger, &claim)
}

fn repeat(
    owner: &PackageModelInput<'_>,
    ledger: &Arc<Mutex<NativeJoinBudget>>,
    claim: &OccurrenceKey,
) -> Result<usize, ProbabilityReadFailure> {
    let mut count = 0;
    let mut previous = ledger.lock().unwrap().consumed();
    for _ in 0..3 {
        let policy = match owner.probability_claim_policy(claim).unwrap_err() {
            ProbabilityReadFailure::Policy(policy) => policy,
            original => return Err(original),
        };
        assert_clock_policy(owner, claim, &policy);
        let paid = ledger.lock().unwrap().consumed();
        assert!(paid.work > previous.work);
        assert!(paid.storage > previous.storage);
        previous = paid;
        count += 1;
    }
    Ok(count)
}

fn assert_clock_policy(
    owner: &PackageModelInput<'_>,
    claim: &OccurrenceKey,
    policy: &fsl_package_read::ProbabilityPolicyRefusal,
) {
    let (construct, fact, node) = policy.test_parts();
    assert_eq!(
        construct,
        fsl_semantics::check::TimedConstruct::ClockReadingPredicate
    );
    assert_eq!(fact, "probabilistic-clock-predicate");
    assert_eq!(owner.timed_keys.key(node).unwrap(), *claim.node());
}

fn stop(error: ProbabilityReadFailure) -> InputPreparationStop {
    let ProbabilityReadFailure::Preparation(original) = error else {
        panic!("the original native stop, not policy or a missing profile")
    };
    original.stop().expect("the original native stop survives")
}

#[trace("FR-940-AC-67")]
#[test]
fn selected_policy_queries_share_the_exact_original_work_and_storage_bound() {
    let cancel = filament_exact::Cancel::new();
    let required = with_owner(
        NativeJoinBudget::new(u64::MAX, u64::MAX),
        &cancel,
        |owner, ledger, claim| {
            assert_eq!(repeat(owner, ledger, claim).unwrap(), 3);
            ledger.lock().unwrap().consumed()
        },
    );
    assert!(required.work > 1 && required.storage > 1);
    for (work, storage, denied_kind) in [
        (required.work, required.storage, None),
        (
            required.work - 1,
            required.storage,
            Some(NativeJoinChargeKind::Work),
        ),
        (
            required.work,
            required.storage - 1,
            Some(NativeJoinChargeKind::Storage),
        ),
    ] {
        with_owner(
            NativeJoinBudget::new(work, storage),
            &cancel,
            |owner, ledger, claim| {
                let result = repeat(owner, ledger, claim);
                let original = ledger.lock().unwrap();
                if let Some(kind) = denied_kind {
                    let InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
                        denied,
                        paid,
                        bound,
                        locus,
                    }) = stop(result.unwrap_err())
                    else {
                        panic!("the original first exhausted native charge")
                    };
                    assert_eq!(denied.kind, kind);
                    assert_eq!(original.consumed(), paid);
                    assert_eq!(original.first_unpaid(), Some(denied));
                    assert_eq!(original.first_unpaid_locus(), Some(locus));
                    let (expected_bound, paid_amount) = match kind {
                        NativeJoinChargeKind::Work => (work, paid.work),
                        NativeJoinChargeKind::Storage => (storage, paid.storage),
                    };
                    assert_eq!(bound, expected_bound);
                    assert!(u128::from(paid_amount) + denied.amount > u128::from(bound));
                } else {
                    assert_eq!(result.unwrap(), 3);
                    assert_eq!(original.consumed(), required);
                    assert_eq!(original.first_unpaid(), None);
                }
            },
        );
    }
}

#[trace("FR-940-AC-67")]
#[test]
fn selected_policy_query_keeps_original_cancellation_before_classification() {
    let cancel = filament_exact::Cancel::new();
    with_owner(
        NativeJoinBudget::new(u64::MAX, u64::MAX),
        &cancel,
        |owner, ledger, claim| {
            let prefix = ledger.lock().unwrap().consumed();
            cancel.cancel(CancelCause::Deadline);
            for _ in 0..2 {
                let InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
                    cause,
                    paid,
                    ..
                }) = stop(owner.probability_claim_policy(claim).unwrap_err())
                else {
                    panic!("the original deadline precedes policy")
                };
                assert_eq!(cause, CancelCause::Deadline);
                assert_eq!(paid, prefix);
                assert_eq!(ledger.lock().unwrap().consumed(), prefix);
                assert_eq!(ledger.lock().unwrap().first_unpaid(), None);
            }
        },
    );
}

#[trace("FR-254-AC-17")]
#[test]
fn selected_policy_query_authenticates_the_original_occurrence() {
    with_owner(
        NativeJoinBudget::new(u64::MAX, u64::MAX),
        &filament_exact::Cancel::new(),
        |owner, _, claim| {
            let ordinal = claim.origin().ordinal();
            for origin in [
                Origin::new(Role::new("claim"), ordinal.checked_add(1).unwrap()),
                Origin::new(Role::new("declaration"), ordinal),
            ] {
                let wrong = OccurrenceKey::new(claim.node().clone(), origin);
                for error in [
                    owner.probability_claim_policy(&wrong).unwrap_err(),
                    owner.probability_claim_form(&wrong).unwrap_err(),
                ] {
                    let ProbabilityReadFailure::Form(BareClauseRefusal::Selection(
                        BareSelectionFailure::Slot(
                            fsl_package_read::SlotSelectionFailure::MalformedNode(node),
                        ),
                    )) = error
                    else {
                        panic!("the malformed occurrence must fail selection: {error:?}");
                    };
                    assert_eq!(&node, wrong.node());
                }
            }
            let row = fsl_package::AnalysisView::claim_name(owner.package, "Zebra").unwrap();
            let neighbor = OccurrenceKey::new(
                owner
                    .prepare_node_key(owner.package(), &row.declaration)
                    .unwrap(),
                Origin::new(Role::new("claim"), row.occurrence.ordinal),
            );
            assert_ne!(neighbor.node(), claim.node());
            for occurrence in [claim, &neighbor] {
                let ProbabilityReadFailure::Policy(policy) =
                    owner.probability_claim_policy(occurrence).unwrap_err()
                else {
                    panic!("the genuine occurrence must reach policy");
                };
                assert_clock_policy(owner, occurrence, &policy);
            }
        },
    );
}
