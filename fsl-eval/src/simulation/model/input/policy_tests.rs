// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selected policy queries borrow the input's original allowance and cancellation.

use super::*;
use filament_contract_model::NativeJoinBudget;
use filament_exact::{Bounds, CancelCause, Stop, StorageBudget, StorageClass};
use fsl_package_read::input_preparation::InputPreparationStop;
use fsl_package_read::{BareClauseRefusal, BareSelectionFailure, ProbabilityReadFailure};
use ix_trace_rs::trace;
use std::sync::{Arc, Mutex};

/// The bounds and builder owner the selected policy queries run under.
type Kernel = (Bounds, StorageBudget);

fn with_owner<R>(
    mut original: NativeJoinBudget,
    cancel: &filament_exact::Cancel,
    check: impl FnOnce(
        &PackageModelInput<'_>,
        &Arc<Mutex<NativeJoinBudget>>,
        &OccurrenceKey,
        &Kernel,
    ) -> R,
) -> R {
    // The queries run under `cancel`, as the caller's route does.
    let kernel = (
        Bounds::new(crate::test_support::value_limits(), cancel.clone()),
        StorageBudget::new(StorageClass::Builder, 1 << 30),
    );
    let packages = fsl_model_intake::package_input(
        [include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../fsl-package-read/src/bare_probability/fixtures/places/domain-0.json"
        ))
        .as_slice()],
        &kernel.0,
        &kernel.1,
    )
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
        &kernel.0,
        &kernel.1,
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
            .prepare_node_key(owner.package(), &selected.declaration, &kernel.0, &kernel.1)
            .unwrap(),
        crate::test_ids::origin("claim", selected.occurrence.ordinal),
    );
    check(&owner, &ledger, &claim, &kernel)
}

fn repeat(
    owner: &PackageModelInput<'_>,
    ledger: &Arc<Mutex<NativeJoinBudget>>,
    claim: &OccurrenceKey,
    kernel: &Kernel,
) -> Result<usize, ProbabilityReadFailure> {
    let mut count = 0;
    let mut previous = ledger.lock().unwrap().visits();
    for _ in 0..3 {
        let policy = match owner
            .probability_claim_policy(claim, &kernel.0, &kernel.1)
            .unwrap_err()
        {
            ProbabilityReadFailure::Policy(policy) => policy,
            original => return Err(original),
        };
        assert_clock_policy(owner, claim, &policy, kernel);
        let paid = ledger.lock().unwrap().visits();
        assert!(paid > previous);
        previous = paid;
        count += 1;
    }
    Ok(count)
}

fn assert_clock_policy(
    owner: &PackageModelInput<'_>,
    claim: &OccurrenceKey,
    policy: &fsl_package_read::ProbabilityPolicyRefusal,
    kernel: &Kernel,
) {
    let (construct, fact, node) = policy.test_parts();
    assert_eq!(
        construct,
        fsl_semantics::check::TimedConstruct::ClockReadingPredicate
    );
    assert_eq!(fact, "probabilistic-clock-predicate");
    assert_eq!(
        owner.timed_keys.key(node, &kernel.0, &kernel.1).unwrap(),
        *claim.node()
    );
}

fn stop(error: ProbabilityReadFailure) -> InputPreparationStop {
    let ProbabilityReadFailure::Preparation(original) = error else {
        panic!("the original native stop, not policy or a missing profile")
    };
    original
        .stop()
        .expect("the original native stop survives")
        .clone()
}

#[trace("FR-940-AC-67")]
#[test]
fn selected_policy_queries_share_the_exact_original_visit_bound() {
    let cancel = filament_exact::Cancel::new();
    let required = with_owner(
        NativeJoinBudget::new(u64::MAX, u64::MAX),
        &cancel,
        |owner, ledger, claim, kernel| {
            assert_eq!(repeat(owner, ledger, claim, kernel).unwrap(), 3);
            ledger.lock().unwrap().visits()
        },
    );
    assert!(required > 1);
    with_owner(
        NativeJoinBudget::new(required, u64::MAX),
        &cancel,
        |owner, ledger, claim, kernel| {
            assert_eq!(repeat(owner, ledger, claim, kernel).unwrap(), 3);
            let original = ledger.lock().unwrap();
            assert_eq!(original.visits(), required);
            assert_eq!(original.visit_denial(), None);
        },
    );
    with_owner(
        NativeJoinBudget::new(required - 1, u64::MAX),
        &cancel,
        |owner, ledger, claim, kernel| {
            let refused = repeat(owner, ledger, claim, kernel);
            let original = ledger.lock().unwrap();
            assert!(
                original.visit_denial().is_some(),
                "the shared bound refuses the last visit: {refused:?}"
            );
            assert!(original.visits() < required);
            drop(stop(refused.unwrap_err()));
        },
    );
}

#[trace("FR-940-AC-67")]
#[test]
fn selected_policy_query_keeps_original_cancellation_before_classification() {
    let cancel = filament_exact::Cancel::new();
    with_owner(
        NativeJoinBudget::new(u64::MAX, u64::MAX),
        &cancel,
        |owner, ledger, claim, kernel| {
            let prefix = ledger.lock().unwrap().visits();
            cancel.cancel(CancelCause::Deadline);
            for _ in 0..2 {
                assert_eq!(
                    stop(
                        owner
                            .probability_claim_policy(claim, &kernel.0, &kernel.1)
                            .unwrap_err(),
                    ),
                    Stop::Cancelled {
                        cause: CancelCause::Deadline
                    },
                    "the original deadline precedes policy"
                );
                assert_eq!(ledger.lock().unwrap().visits(), prefix);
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
        |owner, _, claim, kernel| {
            let ordinal = claim.origin().ordinal();
            for origin in [
                crate::test_ids::origin("claim", ordinal.checked_add(1).unwrap()),
                crate::test_ids::origin("declaration", ordinal),
            ] {
                let wrong = OccurrenceKey::new(claim.node().clone(), origin);
                for error in [
                    owner
                        .probability_claim_policy(&wrong, &kernel.0, &kernel.1)
                        .unwrap_err(),
                    owner
                        .probability_claim_form(&wrong, &kernel.0, &kernel.1)
                        .unwrap_err(),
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
                    .prepare_node_key(owner.package(), &row.declaration, &kernel.0, &kernel.1)
                    .unwrap(),
                crate::test_ids::origin("claim", row.occurrence.ordinal),
            );
            assert_ne!(neighbor.node(), claim.node());
            for occurrence in [claim, &neighbor] {
                let ProbabilityReadFailure::Policy(policy) = owner
                    .probability_claim_policy(occurrence, &kernel.0, &kernel.1)
                    .unwrap_err()
                else {
                    panic!("the genuine occurrence must reach policy");
                };
                assert_clock_policy(owner, occurrence, &policy, kernel);
            }
        },
    );
}
