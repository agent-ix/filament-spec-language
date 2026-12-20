// SPDX-License-Identifier: AGPL-3.0-or-later
//! Parameter-read stops retain the caller after the world is acquired.

use super::*;
use std::sync::atomic::{AtomicU64, Ordering};

fn read_parameters(
    input: &PackageModelInput<'_>,
    cancel: &Cancel,
) -> Result<(), fsl_package_read::bare_slot::CallableReadFailure> {
    let (function, declaration) = callable(input);
    let world = input
        .value_world_for(
            input.package(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("world acquired before parameter read");
    let (original, _) = input
        .input()
        .reference_budget()
        .map(|(budget, limits)| (budget.clone(), limits))
        .unwrap();
    let mut budget = original.lock().unwrap();
    let mut preparation = fsl_package::input_preparation::InputPreparation::new(
        Some(&mut budget),
        cancel,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "parameter-read-control",
        },
    );
    let parameters = input.package().value_function_parameters_in_world(
        &function,
        &declaration,
        &world,
        &mut preparation,
    )?;
    assert_eq!(parameters.unwrap().len(), 1);
    Ok(())
}

fn callable_world_with_large_unrelated_owner() -> World {
    let mut clauses = String::new();
    for ordinal in 0..1024 {
        clauses.push_str(&format!(
            "function unrelated_{ordinal} using v(x: Int[{ordinal}, {ordinal}]): Boolean pure {{ true }}\n"
        ));
    }
    clauses.push_str(
        "temporal Prepared using ep over (c: M::Counter) clock \"model-steps\" \
         on origin { always[0,3] holds(c.value >= 0) }",
    );
    build_world_document_with_header(
        counters_document(
            vec![operation("observe", &[], None, frame(&[], false, false))],
            false,
        ),
        &clauses,
        "profile ep = \"filament.temporal.event-position.false-extension/v1\";\n",
        false,
        false,
    )
    .expect("the large unrelated callable owner checks")
}

#[test]
fn native_zero_parameter_read_skips_large_unrelated_projection_owner() {
    let world = callable_world_with_large_unrelated_owner();
    let original_work = fsl_package::V2ReadLimits::fixture().work;
    with_input(&world, original_work, &Cancel::new(), |input, original| {
        let package = input.package();
        let projection_count = package.exact_type_projections().len();
        let graph_nodes = package.package().resolved_graph().nodes.len();
        assert!(
            projection_count >= 1024,
            "owner has {projection_count} projections"
        );
        assert!(
            graph_nodes == projection_count,
            "fixture projects every graph node exactly once: rows={projection_count}, nodes={graph_nodes}"
        );
        let function = package
            .value_function("Noop")
            .expect("the source retains its zero-parameter callable");
        let key = input
            .prepare_node_key(
                package,
                &function.node,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("the original caller funds the callable key");
        let declaration = OccurrenceKey::new(
            key,
            Origin::construct(
                Role::construct(
                    function.declaration.role.as_wire(),
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                ),
                function.declaration.ordinal,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            ),
        );
        let owner = input
            .value_world_for(
                package,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("the original owner retains its world");
        let cancel = Cancel::new();
        let mut budget = original.lock().unwrap();
        let before = budget.consumed().work;
        let mut preparation = fsl_package::input_preparation::InputPreparation::new(
            Some(&mut budget),
            &cancel,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "zero-parameter-large-projection-owner",
            },
        );
        let parameters = package
            .value_function_parameters_in_world(&function, &declaration, &owner, &mut preparation)
            .expect("native zero-parameter read does not resolve unrelated projections");
        assert!(parameters.expect("the callable is admitted").is_empty());
        let spent = budget.consumed().work - before;
        // The old eager setup repeated one native graph-key lookup for each
        // projection. Here every graph node has one projection row, so that
        // added pass has the same cardinality as the existing admitted-key
        // intake. Keep the measured zero-parameter path below 95% of that
        // projection-by-graph candidate product.
        let candidate_pairs =
            u128::try_from(projection_count).unwrap() * u128::try_from(graph_nodes).unwrap();
        assert!(
            u128::from(spent) * 100 < candidate_pairs * 95,
            "zero-parameter native read avoids the eager projection-by-graph scan: \
             work={spent}, rows={projection_count}, graph_nodes={graph_nodes}, \
             projection_graph_pairs={candidate_pairs}"
        );
    });
}

#[trace("FR-753-AC-11", "FR-752-AC-26")]
#[test]
fn the_last_parameter_read_charge_retains_its_original_denial_after_world_acquisition() {
    let world = callable_world();
    let complete = with_input(&world, u64::MAX, &Cancel::new(), |input, original| {
        read_parameters(&input, &Cancel::new()).unwrap();
        let consumed = original.lock().unwrap().consumed().work;
        consumed
    });
    let cancel = Cancel::new();
    with_input(&world, complete - 1, &cancel, |input, original| {
        let error = read_parameters(&input, &cancel)
            .expect_err("the final native parameter charge is unpaid");
        let fsl_package_read::bare_slot::CallableReadFailure::Preparation(failure) = error else {
            panic!("original preparation owner: {error:?}")
        };
        let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
            denied,
            bound,
            paid,
            locus,
        })) = failure.stop()
        else {
            panic!("the original native work denial stays typed: {failure:?}");
        };
        assert_eq!(bound, complete - 1);
        assert_eq!(denied.kind, NativeJoinChargeKind::Work);
        assert_eq!(original.lock().unwrap().consumed(), paid);
        assert_eq!(original.lock().unwrap().first_unpaid(), Some(denied));
        assert_eq!(original.lock().unwrap().first_unpaid_locus(), Some(locus));
    });
}

#[trace("FR-753-AC-11", "FR-752-AC-26")]
#[test]
fn a_parameter_read_after_world_acquisition_retains_the_original_deadline() {
    let world = callable_world();
    let polls = Arc::new(AtomicU64::new(0));
    let seen = polls.clone();
    let observer = Cancel::observing(move || {
        seen.fetch_add(1, Ordering::SeqCst);
    });
    let target = with_input(&world, u64::MAX, &observer, |input, _| {
        let (function, declaration) = callable(&input);
        let owner = input
            .value_world_for(
                input.package(),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap();
        let (original, _) = input
            .input()
            .reference_budget()
            .map(|(budget, limits)| (budget.clone(), limits))
            .unwrap();
        polls.store(0, Ordering::SeqCst);
        let mut budget = original.lock().unwrap();
        let mut preparation = fsl_package::input_preparation::InputPreparation::new(
            Some(&mut budget),
            &observer,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "parameter-read-control",
            },
        );
        input
            .package()
            .value_function_parameters_in_world(&function, &declaration, &owner, &mut preparation)
            .unwrap();
        polls.load(Ordering::SeqCst)
    });
    assert!(target > 1);
    let slot = Arc::new(std::sync::OnceLock::<Cancel>::new());
    let retained = Arc::downgrade(&slot);
    let seen = polls.clone();
    let cancel = Cancel::observing(move || {
        if seen.fetch_add(1, Ordering::SeqCst) + 1 == target {
            if let Some(handle) = retained.upgrade().and_then(|slot| slot.get().cloned()) {
                handle.cancel(CancelCause::Deadline);
            }
        }
    });
    slot.set(cancel.clone()).unwrap();
    with_input(&world, u64::MAX, &cancel, |input, original| {
        let (function, declaration) = callable(&input);
        let owner = input
            .value_world_for(
                input.package(),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap();
        polls.store(0, Ordering::SeqCst);
        let mut budget = original.lock().unwrap();
        let mut preparation = fsl_package::input_preparation::InputPreparation::new(
            Some(&mut budget),
            &cancel,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "parameter-read-control",
            },
        );
        let failure = input
            .package()
            .value_function_parameters_in_world(&function, &declaration, &owner, &mut preparation)
            .err()
            .expect("the original parameter read is cancelled");
        let fsl_package_read::bare_slot::CallableReadFailure::Preparation(failure) = failure else {
            panic!("original preparation owner: {failure:?}")
        };
        let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
            cause,
            paid,
            ..
        })) = failure.stop()
        else {
            panic!("parameter cancellation keeps its original native category: {failure:?}");
        };
        assert_eq!(cause, CancelCause::Deadline);
        assert_eq!(budget.consumed(), paid);
    });
}
