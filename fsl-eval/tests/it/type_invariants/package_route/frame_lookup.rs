// SPDX-License-Identifier: AGPL-3.0-or-later
//! First-stop evidence for effective operation selection over an admitted package.

use filament_exact::{CancelCause, Stop};
use fsl_eval::simulation::model::{PackageModelInput, PendingPackageForm};
use ix_trace_rs::trace;

use super::{documents_with, fixture_f, id, json, order_unit, origin, type_named_mut, with_bare};
use super::{route, ModelNormalizationLimits};

#[test]
#[trace("FR-1039-AC-19", "FR-940-AC-76")]
fn admitted_inherited_and_missing_operations_use_the_callers_bounds() {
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
        let bounds = route::bounds();
        let storage = route::builder(route::STORAGE_BYTES);
        let model = PackageModelInput::of_bounded(
            bare,
            &documents.packages,
            ModelNormalizationLimits::default(),
            &bounds,
            &storage,
        )
        .expect("the strict package and normalized model are admitted");
        let selected = model
            .refinement_model()
            .views
            .iter()
            .flat_map(|view| view.view.type_identities())
            .find(|(key, _)| key.node == id("SpecialOrder"))
            .map(|(_, identity)| identity.clone())
            .expect("the admitted selecting type");
        for (operation, present) in [("requote", true), ("absent", false)] {
            let bounds = route::bounds();
            let frame = model
                .operation_frame(
                    &selected,
                    operation,
                    &bounds,
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("roomy bounds admit the lookup");
            assert_eq!(frame.is_some(), present);
            if let Some(frame) = frame {
                assert_eq!(frame.owner().node, id("Order"));
                assert_eq!(frame.facts().context, &selected);
            }

            // Only a found operation retains storage: an absent name completes
            // under an empty owner, having allocated nothing.
            let outcome = model.operation_frame(&selected, operation, &bounds, &route::builder(0));
            if present {
                let Err(PendingPackageForm::Preparation(stop)) = outcome else {
                    panic!("{operation}: an empty owner stops the lookup");
                };
                assert!(
                    matches!(stop.stop(), Some(Stop::Physical(_))),
                    "{operation}: {stop:?}"
                );
            } else {
                assert!(
                    matches!(outcome, Ok(None)),
                    "{operation}: nothing to retain"
                );
            }

            let cancelled = route::cancelled(CancelCause::Deadline);
            let outcome = model.operation_frame(
                &selected,
                operation,
                &cancelled,
                &route::builder(route::STORAGE_BYTES),
            );
            let Err(PendingPackageForm::Preparation(stop)) = outcome else {
                panic!("{operation}: lookup must preserve cancellation");
            };
            assert_eq!(stop.catalog().1, Some("deadline"));
        }
    });
}
