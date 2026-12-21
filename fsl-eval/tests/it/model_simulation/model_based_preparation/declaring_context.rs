// SPDX-License-Identifier: AGPL-3.0-or-later
//! Declaring-world, signature and key caches belong to the original invocation.

use super::*;
#[path = "declaring_context/body_read.rs"]
mod body_read;
#[path = "declaring_context/literal_read.rs"]
mod literal_read;
#[path = "declaring_context/parameter_read.rs"]
mod parameter_read;
use crate::support::kernel::built;
use crate::support::released;
use filament_exact::{Origin, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package::AnalysisView;
use fsl_package_read::input_preparation::InputPreparation;

#[derive(Clone, Copy, Debug)]
enum Boundary {
    World,
    Signature,
    Key,
}

const BOUNDARIES: [Boundary; 3] = [Boundary::World, Boundary::Signature, Boundary::Key];

fn callable_world() -> World {
    build_world_document_with_header(
        counters_document(
            vec![operation("observe", &[], None, frame(&[], false, false))],
            false,
        ),
        "function Target using v(x: Int[0,2]): Boolean pure { x >= 0 }\n\
         temporal Prepared using ep over (c: M::Counter) clock \"model-steps\" \
         on origin { always[0,3] holds(c.value >= 0) }",
        "profile ep = \"filament.temporal.event-position.false-extension/v1\";\n",
        false,
        false,
    )
    .expect("the genuine callable and temporal source fixture checks")
}

fn callable(input: &PackageModelInput<'_>) -> (fsl_package::ValueFunction, OccurrenceKey) {
    let declaring = input.package();
    let function = declaring
        .value_function("Target")
        .expect("the admitted package retains the authored callable");
    let key = input
        .prepare_node_key(
            declaring,
            &function.node,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the original invocation holds the actual declaration key");
    let declaration = occurrence(key, &function);
    (function, declaration)
}

/// The occurrence of `function`'s declaration at `key`.
fn occurrence(
    key: filament_exact::NodeKey,
    function: &fsl_package::ValueFunction,
) -> OccurrenceKey {
    let bounds = route::bounds();
    let storage = route::builder(route::STORAGE_BYTES);
    let role = built(Role::construct(
        function.declaration.role.as_wire().to_owned(),
        &bounds,
        &storage,
    ));
    OccurrenceKey::new(
        key,
        built(Origin::construct(
            role,
            function.declaration.ordinal,
            &bounds,
            &storage,
        )),
    )
}

/// A loan of the caller's `bounds` and `storage` at the control locus `form`.
fn loan<'a>(
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    form: &'static str,
) -> InputPreparation<'a> {
    InputPreparation::new(
        bounds,
        storage,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form,
        },
    )
}

/// The least byte bound of a live owner under which `admits` holds, over a
/// read that `admits` at [`route::STORAGE_BYTES`] and refuses at zero.
fn least_admitting(admits: impl Fn(u64) -> bool) -> u64 {
    assert!(admits(route::STORAGE_BYTES), "the generous owner admits");
    let mut least = 0;
    let mut most = route::STORAGE_BYTES;
    while least < most {
        let middle = least + (most - least) / 2;
        if admits(middle) {
            most = middle;
        } else {
            least = middle + 1;
        }
    }
    least
}

/// The read `read` holds bytes on its caller's owner: the least admitting
/// bound admits, one byte below stops on storage, and no byte outlives it.
fn assert_holds_its_bytes(
    read: impl Fn(&StorageBudget) -> Result<(), fsl_package_read::CallableReadFailure>,
    form: &str,
) {
    let run = |bytes: u64| {
        let storage = route::builder(bytes);
        let result = read(&storage);
        assert!(
            released(&storage),
            "{form}: every byte returns to the owner"
        );
        result
    };
    let least = least_admitting(|bytes| run(bytes).is_ok());
    assert!(least > 0, "{form} holds bytes on the caller's owner");
    let error = run(least - 1).expect_err("one byte below the held bytes stops the read");
    let fsl_package_read::CallableReadFailure::Preparation(failure) = error else {
        panic!("{form}: the original preparation owner keeps the stop: {error:?}")
    };
    assert!(
        matches!(failure.stop(), Some(Stop::Physical(_))),
        "{form}: a short owner is a storage stop: {failure:?}"
    );
}

/// The read `read` under a cancelled caller stops with the cancellation.
fn assert_stops_on_cancellation(
    read: impl FnOnce(&Bounds) -> Result<(), fsl_package_read::CallableReadFailure>,
    form: &str,
) {
    let error = read(&route::cancelled(CancelCause::Deadline))
        .expect_err("the cancelled caller stops the read");
    let fsl_package_read::CallableReadFailure::Preparation(failure) = error else {
        panic!("{form}: the original preparation owner keeps the stop: {error:?}")
    };
    assert_eq!(failure.stop(), Some(&DEADLINE), "{form}");
}

#[trace("FR-753-AC-8", "FR-752-AC-26")]
#[test]
fn the_signature_reader_refuses_another_admitted_world_before_any_charge() {
    let world = callable_world();
    with_input(&world, |owner, _| {
        let (function, occurrence) = callable(&owner);
        with_input(&world, |other, _| {
            let foreign = other
                .value_world_for(
                    other.package(),
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .unwrap();
            assert!(!foreign.belongs_to(owner.package()));
            // A cancelled handle and an empty owner: any access before the
            // refusal would stop instead of refusing.
            let bounds = route::cancelled(CancelCause::Deadline);
            let storage = route::builder(0);
            let mut preparation = loan(&bounds, &storage, "foreign-signature-control");
            assert!(matches!(
                owner.package().value_function_parameters_in_world(
                    &function,
                    &occurrence,
                    &foreign,
                    &mut preparation,
                ),
                Err(fsl_package_read::bare_slot::CallableReadFailure::InvalidBinding)
            ));
            drop(preparation);
            assert!(released(&storage));
        });
    });
}

impl Boundary {
    fn query(
        self,
        input: &PackageModelInput<'_>,
        function: &fsl_package::ValueFunction,
        declaration: &OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), PendingPackageForm> {
        let declaring = input.package();
        match self {
            Self::World => {
                let world = input.value_world_for(declaring, bounds, storage)?;
                assert!(world.belongs_to(declaring));
                assert!(Arc::ptr_eq(&world, input.refinement_world_owner()));
            }
            Self::Signature => {
                let parameters = input
                    .value_parameters_for(declaring, function, declaration, bounds, storage)?
                    .expect("the real selected callable has a complete signature");
                assert_eq!(parameters.len(), 1);
                assert_eq!(parameters[0].name, "x");
                assert!(matches!(
                    parameters[0].value_type,
                    filament_exact::ValueType::Int(_)
                ));
            }
            Self::Key => {
                let key = input.prepare_node_key(declaring, &function.node, bounds, storage)?;
                assert_eq!(&key, declaration.node());
            }
        }
        Ok(())
    }
}

fn warm_all(
    input: &PackageModelInput<'_>,
    function: &fsl_package::ValueFunction,
    declaration: &OccurrenceKey,
) {
    for boundary in BOUNDARIES {
        boundary
            .query(
                input,
                function,
                declaration,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap_or_else(|error| panic!("the original {boundary:?} owner warms: {error:?}"));
    }
}

fn preparation_stop(failure: PendingPackageForm) -> Stop {
    let PendingPackageForm::Preparation(failure) = failure else {
        panic!(
            "the declaring boundary preserves the original native preparation stop: {failure:?}"
        );
    };
    failure
        .stop()
        .cloned()
        .unwrap_or_else(|| panic!("the preparation retains its kernel stop: {failure:?}"))
}

#[trace("FR-752-AC-26")]
#[test]
fn warm_declaring_boundaries_refuse_rebinding_before_touching_the_caller() {
    let world = callable_world();
    for change_identity_policy in [false, true] {
        with_input(&world, |input, original| {
            let (function, declaration) = callable(&input);
            warm_all(&input, &function, &declaration);
            let replacement = if change_identity_policy {
                Arc::clone(&original)
            } else {
                Arc::new(ReferenceExecution::new(
                    &route::bounds(),
                    &route::builder(0),
                ))
            };
            let policy = if change_identity_policy {
                IdentityLimits::default().with_input_bytes(1_048_576)
            } else {
                IdentityLimits::default()
            };
            let input = input.with_reference_budget(replacement, policy);
            // A cancelled handle and an empty owner: an access before the
            // binding check would stop instead of refusing.
            let bounds = route::cancelled(CancelCause::Deadline);
            let storage = route::builder(0);
            for boundary in BOUNDARIES {
                let failure = boundary
                    .query(&input, &function, &declaration, &bounds, &storage)
                    .expect_err("a warm cached value cannot cross an invocation rebind");
                assert!(
                    matches!(failure, PendingPackageForm::InvalidBinding),
                    "{boundary:?} must refuse the original binding before access: {failure:?}",
                );
                assert!(released(&storage), "{boundary:?}");
            }
        });
    }
}

#[trace("FR-752-AC-26")]
#[test]
fn identical_declaring_binding_keeps_each_native_hit_cancellable() {
    let world = callable_world();
    with_input(&world, |input, original| {
        let (function, declaration) = callable(&input);
        warm_all(&input, &function, &declaration);
        let input = input.with_reference_budget(Arc::clone(&original), IdentityLimits::default());
        assert!(Arc::ptr_eq(
            input
                .input()
                .reference_budget()
                .expect("the original binding remains")
                .0,
            &original,
        ));
        for boundary in BOUNDARIES {
            boundary
                .query(
                    &input,
                    &function,
                    &declaration,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("identical reattachment retains the actual warmed facts");
        }
        let cancelled = route::cancelled(CancelCause::Deadline);
        for boundary in BOUNDARIES {
            let stop = preparation_stop(
                boundary
                    .query(
                        &input,
                        &function,
                        &declaration,
                        &cancelled,
                        &route::builder(route::STORAGE_BYTES),
                    )
                    .expect_err("a warmed declaring fact cannot bypass the caller's cancellation"),
            );
            assert_eq!(
                stop, DEADLINE,
                "{boundary:?} keeps the cancellation's cause"
            );
        }
    });
}
