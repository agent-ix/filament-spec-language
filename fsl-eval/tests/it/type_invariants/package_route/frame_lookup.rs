// SPDX-License-Identifier: AGPL-3.0-or-later
//! First-stop evidence for effective operation selection over an admitted package.

use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use fsl_eval::simulation::model::{PackageModelInput, PendingPackageForm};
use fsl_package::input_preparation::InputPreparation;
use ix_trace_rs::trace;

use super::{documents_with, fixture_f, id, json, order_unit, origin, type_named_mut, with_bare};
use super::{Cancel, CancelCause, ModelNormalizationLimits, NativeJoinBudget};

#[test]
#[trace("FR-1039-AC-19", "FR-940-AC-76")]
fn admitted_inherited_and_missing_operations_use_the_original_lookup_budget() {
    let document = fixture_f(|doc| {
        let base = type_named_mut(doc, "Order");
        let kind = base["kind"].clone();
        let identity_fields = base["identityFields"].clone();
        doc["types"].as_array_mut().unwrap().push(json!({
            "identity": id("SpecialOrder"), "displayName": "SpecialOrder",
            "kind": kind, "identityFields": identity_fields,
            "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "origin": origin("SpecialOrder"), "supertypes": [id("Order")],
            "fields": [], "operations": []
        }));
    });
    let documents = documents_with(&document, &order_unit("requote"));
    with_bare(&documents, |bare| {
        let limits = ModelNormalizationLimits::default();
        let prepare = |budget: &mut NativeJoinBudget, cancel: &Cancel| {
            PackageModelInput::of_with_native_budget(
                bare,
                &documents.packages,
                limits,
                cancel,
                Some(budget),
            )
            .expect("the strict package and normalized model are admitted")
        };
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "test-frame",
        };
        let lookup_locus = NativeJoinLocus {
            form: "frame-effective-operation",
            ..locus
        };
        let context = |model: &PackageModelInput<'_>| {
            model
                .refinement_model()
                .views
                .iter()
                .flat_map(|view| view.view.type_identities())
                .find(|(key, _)| key.node == id("SpecialOrder"))
                .map(|(_, identity)| identity.clone())
                .expect("the admitted selecting type")
        };
        for (operation, present) in [("requote", true), ("absent", false)] {
            let live = Cancel::new();
            let mut wide = NativeJoinBudget::new(1 << 40, u64::MAX);
            let model = prepare(&mut wide, &live);
            let selected = context(&model);
            let admitted = wide.consumed();
            let frame = model
                .operation_frame(
                    &selected,
                    operation,
                    &mut InputPreparation::new(Some(&mut wide), &live, locus),
                )
                .expect("the original budget funds the lookup");
            assert_eq!(frame.is_some(), present);
            if let Some(frame) = frame {
                assert_eq!(frame.owner().node, id("Order"));
                assert_eq!(frame.facts().context, &selected);
            }
            let exact = wide.consumed();
            assert!(exact.work > admitted.work);
            for (work, succeeds) in [
                (exact.work, true),
                (exact.work - 1, false),
                (admitted.work + 1, false),
            ] {
                let mut budget = NativeJoinBudget::new(work, exact.storage);
                let model = prepare(&mut budget, &live);
                let outcome = model.operation_frame(
                    &selected,
                    operation,
                    &mut InputPreparation::new(Some(&mut budget), &live, locus),
                );
                if succeeds {
                    assert_eq!(
                        outcome.expect("the exact allowance admits").is_some(),
                        present
                    );
                    assert_eq!(budget.consumed(), exact);
                } else {
                    let Err(PendingPackageForm::Preparation(stop)) = outcome else {
                        panic!("{operation}: lookup must preserve the original stop");
                    };
                    assert_eq!(stop.limit().unwrap().configured_bound(), work);
                    assert!(budget.first_unpaid().unwrap().amount > 0);
                    assert!(budget.consumed().work >= admitted.work);
                    if work == admitted.work + 1 || !present {
                        assert_eq!(budget.first_unpaid_locus(), Some(lookup_locus));
                    }
                }
            }

            let cancel = Cancel::new();
            let mut ledger = NativeJoinBudget::new(1 << 40, u64::MAX);
            let model = prepare(&mut ledger, &cancel);
            let paid = ledger.consumed();
            cancel.cancel(CancelCause::Deadline);
            let outcome = model.operation_frame(
                &selected,
                operation,
                &mut InputPreparation::new(Some(&mut ledger), &cancel, locus),
            );
            let Err(PendingPackageForm::Preparation(stop)) = outcome else {
                panic!("{operation}: lookup must preserve cancellation");
            };
            assert_eq!(stop.catalog().1, Some("deadline"));
            assert_eq!(ledger.consumed(), paid);
            assert_eq!(cancel.tripped(), Some(CancelCause::Deadline));
        }
    });
}
