// SPDX-License-Identifier: AGPL-3.0-or-later
//! Previously supported literal helpers retain the complete body reader's loan.

use super::*;
use std::sync::atomic::{AtomicU64, Ordering};

fn literal_world(json: bool) -> World {
    let declarations = if json {
        "function Piece using v(x: Int[0,1]): JsonObject pure { if x = 0 then JsonObject(\"1.5\") else JsonObject(\"1e+30\") }\n\
         function Consume using v(t: JsonObject, x: Int[0,1]): Boolean pure { x = 0 }\n\
         function Target using v(x: Int[0,1]): Boolean pure { Consume(Piece(x), x) }\n"
    } else {
        "function Piece using v(x: Int[0,1]): Text[0,8; nfc] pure { if x = 0 then Text(\"é\") else Text(\"b\") }\n\
         function Consume using v(t: Text[0,8; nfc], x: Int[0,1]): Boolean pure { x = 0 }\n\
         function Target using v(x: Int[0,1]): Boolean pure { Consume(Piece(x), x) }\n"
    };
    build_world_document_with_header(
        counters_document(
            vec![operation("observe", &[], None, frame(&[], false, false))],
            false,
        ),
        &format!("{declarations}temporal Prepared using ep over (c: M::Counter) clock \"model-steps\" on origin {{ always[0,3] holds(c.value >= 0) }}"),
        "profile ep = \"filament.temporal.event-position.false-extension/v1\";\n",
        false,
        false,
    )
    .expect("the genuine typed literal helper checks")
}

fn read_literal_body(
    input: &PackageModelInput<'_>,
    cancel: &Cancel,
) -> Result<(), fsl_package_read::CallableReadFailure> {
    let (function, declaration) = callable(input);
    let world = input
        .value_world_for(
            input.package(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
    assert_eq!(
        input
            .value_parameters_for(
                input.package(),
                &function,
                &declaration,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES)
            )
            .unwrap()
            .unwrap()
            .len(),
        1,
    );
    let model_input = input.input();
    let original = model_input.reference_budget().unwrap().0;
    let mut budget = original.lock().unwrap();
    let mut preparation = fsl_package::input_preparation::InputPreparation::new(
        Some(&mut budget),
        cancel,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "literal-body-read-control",
        },
    );
    let projection = input
        .package()
        .project_value_function_in_world(&function, &declaration, &world, &mut preparation)?
        .expect("the helper's typed literals have a complete native body projection");
    assert_eq!(projection.selected_function().unwrap().parameters.len(), 1);
    let mut texts = std::collections::BTreeSet::new();
    let mut json_objects = std::collections::BTreeSet::new();
    for node in &projection.nodes {
        let filament_checked::node::NodeKind::Literal(literal) = &node.kind else {
            continue;
        };
        match &literal.0 {
            filament_exact::Value::Text(value) => {
                assert_eq!(
                    value.text_type().profile(),
                    filament_exact::TextProfile::Nfc
                );
                texts.insert(value.retained());
            }
            filament_exact::Value::JsonObject(value) => {
                json_objects.insert(value.canonical_text());
            }
            _ => {}
        }
    }
    if texts.is_empty() {
        assert_eq!(
            json_objects,
            std::collections::BTreeSet::from(["1.5", "1e+30"])
        );
    } else {
        assert_eq!(texts, std::collections::BTreeSet::from(["b", "é"]));
        assert!(json_objects.is_empty());
    }
    Ok(())
}

#[trace("FR-752-AC-26", "FR-753-AC-11")]
#[test]
fn text_and_json_helper_bodies_keep_the_original_final_charge() {
    for json in [false, true] {
        let world = literal_world(json);
        let complete = with_input(&world, u64::MAX, &Cancel::new(), |input, original| {
            read_literal_body(&input, &Cancel::new()).unwrap();
            let paid = original.lock().unwrap().consumed().work;
            paid
        });
        with_input(&world, complete - 1, &Cancel::new(), |input, original| {
            let error = read_literal_body(&input, &Cancel::new())
                .expect_err("the complete literal helper body cannot acquire another allowance");
            let fsl_package_read::CallableReadFailure::Preparation(failure) = error else {
                panic!("original literal body owner: {error:?}")
            };
            let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
                denied,
                bound,
                paid,
                locus,
            })) = failure.stop()
            else {
                panic!("original literal body denial: {failure:?}")
            };
            assert_eq!(bound, complete - 1);
            assert_eq!(denied.kind, NativeJoinChargeKind::Work);
            assert_eq!(locus.form, "literal-body-read-control");
            let original = original.lock().unwrap();
            assert_eq!(original.consumed(), paid);
            assert_eq!(original.first_unpaid(), Some(denied));
            assert_eq!(original.first_unpaid_locus(), Some(locus));
        });
    }
}

#[trace("FR-752-AC-26", "FR-753-AC-11")]
#[test]
fn text_and_json_helper_bodies_keep_original_deadline_after_signature_success() {
    for json in [false, true] {
        let world = literal_world(json);
        let polls = Arc::new(AtomicU64::new(0));
        let seen = Arc::clone(&polls);
        let observer = Cancel::observing(move || {
            seen.fetch_add(1, Ordering::SeqCst);
        });
        let last = with_input(&world, u64::MAX, &observer, |input, _| {
            polls.store(0, Ordering::SeqCst);
            read_literal_body(&input, &observer).unwrap();
            polls.load(Ordering::SeqCst)
        });
        assert!(last > 1);
        let slot = Arc::new(std::sync::OnceLock::<Cancel>::new());
        let handle = Arc::downgrade(&slot);
        let seen = Arc::clone(&polls);
        let cancel = Cancel::observing(move || {
            if seen.fetch_add(1, Ordering::SeqCst) + 1 == last {
                if let Some(cancel) = handle.upgrade().and_then(|slot| slot.get().cloned()) {
                    cancel.cancel(CancelCause::Deadline);
                }
            }
        });
        slot.set(cancel.clone()).unwrap();
        with_input(&world, u64::MAX, &cancel, |input, original| {
            polls.store(0, Ordering::SeqCst);
            let error = read_literal_body(&input, &cancel)
                .expect_err("the complete literal body retains the observing deadline");
            let fsl_package_read::CallableReadFailure::Preparation(failure) = error else {
                panic!("original literal body owner: {error:?}")
            };
            let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
                cause,
                paid,
                locus,
            })) = failure.stop()
            else {
                panic!("original literal body cancellation: {failure:?}")
            };
            assert_eq!(cause, CancelCause::Deadline);
            assert_eq!(locus.form, "literal-body-read-control");
            assert_eq!(original.lock().unwrap().consumed(), paid);
        });
    }
}
