// SPDX-License-Identifier: AGPL-3.0-or-later
//! Declaring-world, signature and key caches belong to the original invocation.

use super::*;
#[path = "declaring_context/body_read.rs"]
mod body_read;
#[path = "declaring_context/literal_read.rs"]
mod literal_read;
#[path = "declaring_context/parameter_read.rs"]
mod parameter_read;
use filament_contract_model::{NativeJoinCharge, NativeJoinDeniedCharge};
use filament_exact::{Origin, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package::AnalysisView;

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
        .expect("the original invocation funds the actual declaration key");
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
    (function, declaration)
}

#[trace("FR-753-AC-8", "FR-752-AC-26")]
#[test]
fn the_signature_reader_refuses_another_admitted_world_before_any_charge() {
    let world = callable_world();
    let cancel = Cancel::new();
    with_input(&world, u64::MAX, &cancel, |owner, ledger| {
        let (function, occurrence) = callable(&owner);
        with_input(&world, u64::MAX, &cancel, |other, other_ledger| {
            let foreign = other
                .value_world_for(
                    other.package(),
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .unwrap();
            assert!(!foreign.belongs_to(owner.package()));
            let original_paid = ledger_state(&ledger);
            let other_paid = ledger_state(&other_ledger);
            let mut budget = ledger.lock().unwrap();
            let mut preparation = fsl_package::input_preparation::InputPreparation::new(
                Some(&mut budget),
                &cancel,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::Package,
                    form: "foreign-signature-control",
                },
            );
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
            drop(budget);
            assert_eq!(ledger_state(&ledger), original_paid);
            assert_eq!(ledger_state(&other_ledger), other_paid);
        });
    });
}

impl Boundary {
    fn query(
        self,
        input: &PackageModelInput<'_>,
        function: &fsl_package::ValueFunction,
        declaration: &OccurrenceKey,
    ) -> Result<(), PendingPackageForm> {
        let declaring = input.package();
        match self {
            Self::World => {
                let world = input.value_world_for(
                    declaring,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )?;
                assert!(world.belongs_to(declaring));
                assert!(Arc::ptr_eq(&world, input.refinement_world_owner()));
            }
            Self::Signature => {
                let parameters = input
                    .value_parameters_for(
                        declaring,
                        function,
                        declaration,
                        &route::bounds(),
                        &route::builder(route::STORAGE_BYTES),
                    )?
                    .expect("the real selected callable has a complete signature");
                assert_eq!(parameters.len(), 1);
                assert_eq!(parameters[0].name, "x");
                assert!(matches!(
                    parameters[0].value_type,
                    filament_exact::ValueType::Int(_)
                ));
            }
            Self::Key => {
                let key = input.prepare_node_key(
                    declaring,
                    &function.node,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )?;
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
            .query(input, function, declaration)
            .unwrap_or_else(|error| panic!("the original {boundary:?} owner warms: {error:?}"));
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct LedgerState {
    paid: NativeJoinCharge,
    read_storage_paid: u64,
    denied: Option<NativeJoinDeniedCharge>,
    denied_read_storage: Option<u128>,
    locus: Option<NativeJoinLocus>,
}

fn ledger_state(ledger: &SharedBudget) -> LedgerState {
    let budget = ledger.lock().unwrap();
    LedgerState {
        paid: budget.consumed(),
        read_storage_paid: budget.read_storage_consumed(),
        denied: budget.first_unpaid(),
        denied_read_storage: budget.first_unpaid_read_storage(),
        locus: budget.first_unpaid_locus(),
    }
}

fn original_stop(failure: PendingPackageForm) -> CheckedTraversalBudgetError {
    let PendingPackageForm::Preparation(failure) = failure else {
        panic!(
            "the declaring boundary preserves the original native preparation stop: {failure:?}"
        );
    };
    match failure.stop() {
        Some(InputPreparationStop::Native(stop)) => stop,
        other => panic!("a retained original ledger owns this native stop: {other:?}"),
    }
}

#[trace("FR-752-AC-26")]
#[test]
fn warm_declaring_boundaries_refuse_rebinding_before_touching_either_ledger() {
    let world = callable_world();
    for change_identity_policy in [false, true] {
        with_input(&world, u64::MAX, &Cancel::new(), |input, original| {
            let (function, declaration) = callable(&input);
            warm_all(&input, &function, &declaration);
            let original_before = ledger_state(&original);
            let replacement = if change_identity_policy {
                Arc::clone(&original)
            } else {
                Arc::new(Mutex::new(
                    NativeJoinBudget::new(0, 0).with_read_storage_limit(0),
                ))
            };
            let replacement_before = ledger_state(&replacement);
            let policy = if change_identity_policy {
                IdentityLimits::default().with_input_bytes(1_048_576)
            } else {
                IdentityLimits::default()
            };
            let input = input.with_reference_budget(Arc::clone(&replacement), policy);
            for boundary in BOUNDARIES {
                let failure = boundary
                    .query(&input, &function, &declaration)
                    .expect_err("a warm cached value cannot cross an invocation rebind");
                assert!(
                    matches!(failure, PendingPackageForm::InvalidBinding),
                    "{boundary:?} must refuse the original binding before access: {failure:?}",
                );
                assert_eq!(ledger_state(&original), original_before, "{boundary:?}");
                assert_eq!(
                    ledger_state(&replacement),
                    replacement_before,
                    "{boundary:?}"
                );
            }
        });
    }
}

#[trace("FR-752-AC-26")]
#[test]
fn identical_declaring_binding_keeps_each_native_hit_charged_and_cancellable() {
    let world = callable_world();
    let cancel = Cancel::new();
    with_input(&world, u64::MAX, &cancel, |input, original| {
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
            let before = ledger_state(&original);
            boundary
                .query(&input, &function, &declaration)
                .expect("identical reattachment retains the actual warmed facts");
            let after = ledger_state(&original);
            assert!(
                after.paid.work > before.paid.work,
                "{boundary:?} still pays its native hit"
            );
            assert!(after.paid.storage >= before.paid.storage);
        }
        cancel.cancel(CancelCause::Deadline);
        let before_cancelled_hits = ledger_state(&original);
        for boundary in BOUNDARIES {
            let stop = original_stop(
                boundary
                    .query(&input, &function, &declaration)
                    .expect_err("a warmed declaring fact cannot bypass original cancellation"),
            );
            let CheckedTraversalBudgetError::Cancelled { cause, paid, .. } = stop else {
                panic!("{boundary:?} retains cancellation instead of exhaustion: {stop:?}");
            };
            assert_eq!(cause, CancelCause::Deadline);
            assert_eq!(paid, before_cancelled_hits.paid);
            assert_eq!(
                ledger_state(&original),
                before_cancelled_hits,
                "{boundary:?}"
            );
        }
    });
}

#[trace("FR-752-AC-26")]
#[test]
fn each_warm_declaring_boundary_retains_the_original_first_unpaid_charge() {
    let world = callable_world();
    for boundary in BOUNDARIES {
        let exact_prefix_work = with_input(&world, u64::MAX, &Cancel::new(), |input, original| {
            let (function, declaration) = callable(&input);
            warm_all(&input, &function, &declaration);
            let prefix = ledger_state(&original);
            boundary
                .query(&input, &function, &declaration)
                .expect("the original generous allowance pays the actual hit");
            assert!(
                ledger_state(&original).paid.work > prefix.paid.work,
                "{boundary:?}"
            );
            prefix.paid.work
        });
        with_input(
            &world,
            exact_prefix_work,
            &Cancel::new(),
            |input, original| {
                let (function, declaration) = callable(&input);
                warm_all(&input, &function, &declaration);
                let prefix = ledger_state(&original);
                assert_eq!(prefix.paid.work, exact_prefix_work);
                let stop =
                    original_stop(boundary.query(&input, &function, &declaration).expect_err(
                        "the next warmed-boundary charge exceeds the original allowance",
                    ));
                let CheckedTraversalBudgetError::Exhausted {
                    denied,
                    bound,
                    paid,
                    locus,
                } = stop
                else {
                    panic!("{boundary:?} retains the original native work exhaustion: {stop:?}");
                };
                let actual = ledger_state(&original);
                assert_eq!(bound, exact_prefix_work);
                assert_eq!(paid, prefix.paid);
                assert_eq!(actual.paid, paid);
                assert_eq!(actual.read_storage_paid, prefix.read_storage_paid);
                assert_eq!(actual.denied, Some(denied));
                assert_eq!(actual.locus, Some(locus));
                assert_eq!(denied.kind, NativeJoinChargeKind::Work);
                assert!(u128::from(paid.work) + denied.amount > u128::from(bound));
            },
        );
    }
}
