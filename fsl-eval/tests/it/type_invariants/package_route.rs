// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-366, FR-940: the invariant walk over an admitted package's own invariant
//! table agrees with the checked-source walk, reads the table under the
//! caller's own bounds and storage, and reports an unavailable table
//! separately from a complete empty one.

use super::*;
use filament_exact::{CancelCause, Stop};
use fsl_eval::simulation::model::PackageModelInput;
use fsl_eval::value::ValueInvariantEvaluationFailure;
use fsl_package::{
    BarePackage, BareSupply, BareTypeInvariantFailure, EmitLimits, NativeJoinBudget, V2ReadLimits,
};
use fsl_semantics::model::observation::{
    admit_value_invariant_selection, ValueInvariantObservations,
};

#[path = "package_route/frame_lookup.rs"]
mod frame_lookup;

/// K2 with `Money/NonNegative`.
fn package_fixture(extra: impl FnOnce(&mut Value)) -> Value {
    mutate_k2(|document| {
        set_clauses(
            document,
            "Money",
            vec![clause("Money", "NonNegative", "self.amount_minor >= 0")],
        );
        document["populations"] = json!([{
            "identity": id("orders"), "displayName": id("orders"),
            "kind": {"module": crate::tc235_k2::BUSINESS, "name": "population"},
            "members": [id("Order")], "extent": "closed",
            "origin": origin("orders"),
        }]);
        extra(document);
    })
}

const BODY: &str = "invariant Any using v on M::Order at current { true }";

/// An `Order` whose `total` is `total`.
fn plain_order(key: &str, last: u8, total: Value) -> Value {
    json!({"key": key, "type": id("Order"),
           "fields": {"order_id": uuid_json(last), "total": total}})
}

/// A documents set holding the current snapshot `s1` of `objects`.
fn with_snapshot(document: &Value, objects: &[Value]) -> Documents {
    let mut documents = documents_with(document, BODY);
    documents.add_snapshot(snapshot_doc("s1", "current", &id("orders"), objects));
    documents
}

/// A native-join context of the fixture read limits over `bounds` and an
/// owner of `bytes`.
fn ledger_over(bounds: &filament_exact::Bounds, bytes: u64) -> NativeJoinBudget {
    NativeJoinBudget::new(u64::MAX, bytes).with_execution(bounds, &route::builder(bytes))
}

/// Run `check` on the bare package the admitted emission of `documents` reads.
fn with_bare<R>(documents: &Documents, check: impl FnOnce(&BarePackage<'_>) -> R) -> R {
    let read = fsl_package::read_evaluation_package(
        &documents.package,
        fsl_semantics::library::LibraryName::new(documents.package.checked().package_name())
            .expect("package name"),
        &documents.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("the package emits and reads back");
    let rows = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("identity rows");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: None,
            },
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("bare package")
        .with_call_model(
            &documents.packages,
            ModelNormalizationLimits::default(),
            &kernel::bounds(),
            &kernel::storage(),
        )
        .expect("the call model admits");
    check(&bare)
}

type Walk = Vec<(String, RuntimeValuePath, bool)>;

fn assert_rows_match(
    actual: &[(String, RuntimeValuePath, bool)],
    expected: &[(String, RuntimeValuePath, bool)],
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_eq!(actual.len(), expected.len());
    for (
        (actual_name, actual_path, actual_holds),
        (expected_name, expected_path, expected_holds),
    ) in actual.iter().zip(expected)
    {
        assert_eq!(actual_name, expected_name);
        assert_eq!(actual_holds, expected_holds);
        assert!(runtime_value_path_equal(
            actual_path,
            expected_path,
            &kernel::bounds(),
            &kernel::storage(),
            owner,
        )
        .expect("the original fixture owner funds typed path comparison"));
    }
}

/// The no-clause selection of snapshot `s1` and invocation `i1`, admitted
/// over the checked source's own types.
fn source_selection(documents: &Documents) -> ValueInvariantObservations {
    let graph = documents.package.checked();
    admit_value_invariant_selection(
        graph.model_selections(),
        graph.scope().types(),
        graph.scope().operations(),
        &documents.packages,
        ModelNormalizationLimits::default(),
        &Provisions {
            snapshots: &documents.snapshots,
            invocations: &documents.invocations,
        },
        &lifecycle_document_ref("s1"),
        None,
        ObservationLimits::default(),
        &kernel::bounds(),
        &kernel::storage(),
    )
    .expect("the source selection admits")
    .0
}

/// The same selection admitted over the package's own model world.
fn package_selection(documents: &Documents, bare: &BarePackage<'_>) -> ValueInvariantObservations {
    let bounds = route::bounds();
    let storage = route::builder(route::STORAGE_BYTES);
    let model = PackageModelInput::of_bounded(
        bare,
        &documents.packages,
        ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("the package model world");
    let input = model.input();
    admit_value_invariant_selection(
        input.model_inputs(),
        input.types,
        input.operations,
        &documents.packages,
        ModelNormalizationLimits::default(),
        &Provisions {
            snapshots: &documents.snapshots,
            invocations: &documents.invocations,
        },
        &lifecycle_document_ref("s1"),
        None,
        ObservationLimits::default(),
        &kernel::bounds(),
        &kernel::storage(),
    )
    .expect("the package selection admits")
    .0
}

fn source_walk(
    documents: &Documents,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Walk, ValueInvariantEvaluationFailure> {
    let observations = source_selection(documents);
    let evaluation =
        documents
            .package
            .evaluate_value_invariant_selection(&observations, ctx, owner)?;
    Ok(rows(&evaluation))
}

fn package_walk(
    documents: &Documents,
    bare: &BarePackage<'_>,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Walk, ValueInvariantEvaluationFailure> {
    let observations = package_selection(documents, bare);
    let evaluation = fsl_eval::value::evaluate_bare_value_invariant_selection(
        bare,
        &bare
            .world(&kernel::bounds(), &kernel::storage())
            .expect("the package world reads"),
        &observations,
        ctx,
        owner,
    )
    .map_err(|failure| match failure {
        fsl_eval::value::BareValueInvariantFailure::Call(failure) => {
            ValueInvariantEvaluationFailure::Call(failure)
        }
        fsl_eval::value::BareValueInvariantFailure::PathComparison(failure) => {
            ValueInvariantEvaluationFailure::PathComparison(failure)
        }
        fsl_eval::value::BareValueInvariantFailure::Stopped(stop) => {
            ValueInvariantEvaluationFailure::Stopped(stop)
        }
        fsl_eval::value::BareValueInvariantFailure::TypeInvariantsUnavailable => {
            panic!("the fixture package carries an invariant table")
        }
        fsl_eval::value::BareValueInvariantFailure::Funding(failure) => {
            panic!("an unbounded context reads the table: {failure}")
        }
    })?;
    Ok(rows(&evaluation))
}

/// FR-366-AC-4 over the package: every reachable `Money` value has the result
/// the checked-source walk gives, at the same path and in the same order.
/// (The package world does not yet admit a subtype value at a `Money` slot,
/// so inherited applicability is controlled on the emitted table in
/// `fsl-package`.)
#[trace("FR-366-AC-4", "FR-940-AC-65")]
#[test]
fn the_package_walk_matches_the_source_walk() {
    let documents = with_snapshot(
        &package_fixture(|_| {}),
        &[
            plain_order("o1", 1, money_json(-5)),
            plain_order("o2", 2, money_json(3)),
        ],
    );
    let mut owner = invariant_output_owner();
    let bounds = route::bounds();
    let source = source_walk(&documents, &mut route::root(&bounds), &mut owner)
        .expect("the source walk completes");
    let package = with_bare(&documents, |bare| {
        package_walk(&documents, bare, &mut route::root(&bounds), &mut owner)
            .expect("the package walk completes")
    });
    assert_rows_match(&package, &source, &mut owner);
    let holds: Vec<bool> = package.iter().map(|(_, _, holds)| *holds).collect();
    assert_eq!(holds, [false, true], "{package:?}");
}

/// FR-940-AC-65: a stop ends the package walk exactly where it ends the
/// source walk, with the same results before it.
#[trace("FR-366-AC-8", "FR-940-AC-65")]
#[test]
fn a_stop_ends_the_package_walk_where_it_ends_the_source_walk() {
    let squared = package_fixture(|document| {
        set_clauses(
            document,
            "Money",
            vec![clause(
                "Money",
                "NonNegative",
                "self.amount_minor * self.amount_minor >= 0",
            )],
        );
    });
    let documents = with_snapshot(
        &squared,
        &[
            plain_order("o1", 1, money_json(-5)),
            plain_order("o2", 2, money_json(1 << 10)),
        ],
    );
    let mut owner = invariant_output_owner();
    // The second value is within the bound and its square is not.
    let bounds = route::bounds_of(filament_exact::ValueLimits {
        integer_bits: 16,
        ..route::LIMITS
    });
    let source = source_walk(&documents, &mut route::root(&bounds), &mut owner)
        .expect("a stop ends the source walk as an outcome");
    assert_eq!(source.len(), 1, "the second value was stopped: {source:?}");
    let package = with_bare(&documents, |bare| {
        package_walk(&documents, bare, &mut route::root(&bounds), &mut owner)
            .expect("a stop ends the package walk as an outcome")
    });
    assert_rows_match(&package, &source, &mut owner);
}

/// FR-940-AC-65: the table read runs under the caller's own bounds and
/// storage owner. An owner that holds the table reads it whole; an owner
/// too small for it stops with the kernel's storage stop and no partial
/// table, and a cancelled handle reports cancellation, never an exhausted
/// resource.
#[trace("FR-940-AC-65")]
#[test]
fn the_table_read_runs_under_the_callers_owner_and_honours_cancellation() {
    let documents = documents_with(&package_fixture(|_| {}), BODY);
    with_bare(&documents, |bare| {
        let bounds = route::bounds();
        let table = bare
            .type_invariants(&bounds, &route::builder(route::STORAGE_BYTES))
            .expect("a roomy owner reads the table");
        assert!(!table.is_empty());

        let failure = bare
            .type_invariants(&bounds, &route::builder(0))
            .err()
            .expect("an empty owner stops the read");
        assert!(
            matches!(
                failure,
                BareTypeInvariantFailure::Funding(
                    filament_contract_model::CheckedReferenceTraversalError::Budget(
                        Stop::Physical(_)
                    )
                )
            ),
            "{failure:?}"
        );

        let cancelled = route::cancelled(CancelCause::Requested);
        let failure = bare
            .type_invariants(&cancelled, &route::builder(route::STORAGE_BYTES))
            .err()
            .expect("a cancelled handle stops the read");
        assert!(
            matches!(
                failure,
                BareTypeInvariantFailure::Funding(
                    filament_contract_model::CheckedReferenceTraversalError::Budget(
                        Stop::Cancelled {
                            cause: CancelCause::Requested
                        }
                    )
                )
            ),
            "{failure:?}"
        );
    });
}

/// FR-940-AC-65: a model with no invariant clause carries a complete empty
/// table, which walks to no result; it is not the unavailable table.
#[trace("FR-940-AC-65")]
#[test]
fn a_complete_empty_table_is_not_an_unavailable_one() {
    let document = package_fixture(|document| set_clauses(document, "Money", Vec::new()));
    let documents = with_snapshot(&document, &[plain_order("o1", 1, money_json(-5))]);
    let mut owner = invariant_output_owner();
    with_bare(&documents, |bare| {
        let table = bare
            .type_invariants(&route::bounds(), &route::builder(route::STORAGE_BYTES))
            .expect("an emitted empty table is complete");
        assert!(table.is_empty());
        let results = package_walk(
            &documents,
            bare,
            &mut route::root(&route::bounds()),
            &mut owner,
        )
        .expect("a complete empty table walks to no result");
        assert!(results.is_empty(), "{results:?}");
    });
}

/// FR-366-AC-7, FR-940-AC-65: a `TaxedMoney` value at a `Money` slot is
/// admitted over the package's own model world and walked once at its path
/// under the inherited invariant, with the result and order the
/// checked-source walk gives it.
#[trace("FR-366-AC-7", "FR-940-AC-65")]
#[test]
fn a_subtype_value_at_a_supertype_slot_walks_as_the_source_walk_does() {
    let document = package_fixture(with_taxed_money);
    let taxed = record_json(
        "TaxedMoney",
        json!({"amount_minor": {"integer": "-5"}, "currency": string_json("EUR"),
               "tax_minor": {"integer": "20"}}),
    );
    let documents = with_snapshot(
        &document,
        &[
            plain_order("o1", 1, taxed),
            plain_order("o2", 2, money_json(3)),
        ],
    );
    let mut owner = invariant_output_owner();
    let bounds = route::bounds();
    let source = source_walk(&documents, &mut route::root(&bounds), &mut owner)
        .expect("the source walk completes");
    with_bare(&documents, |bare| {
        let package = package_walk(&documents, bare, &mut route::root(&bounds), &mut owner)
            .expect("the package walk completes");
        assert_rows_match(&package, &source, &mut owner);
        assert_eq!(
            package
                .iter()
                .map(|(_, _, holds)| *holds)
                .collect::<Vec<_>>(),
            [false, true],
            "the taxed value violates at o1 and the plain one holds at o2"
        );
    });
}

fn with_bare_text_note(document: &mut Value) {
    type_named_mut(document, "Order")["fields"]
        .as_array_mut()
        .expect("Order fields")
        .push(field("Order", "note", "ix://filament/native/Text"));
}

fn restore_state_object_types(
    bare: &BarePackage<'_>,
    documents: &Documents,
    work: u64,
    budget: &mut NativeJoinBudget,
) -> Result<(), fsl_package::BareStateObjectFailure> {
    let (bounds, storage) = (budget.bounds().clone(), budget.storage().clone());
    let mut world = bare
        .world(&kernel::bounds(), &kernel::storage())
        .expect("the genuine package world");
    let selected = bare.model_selections();
    let mut model = fsl_semantics::model::state::StateModel::new_retaining(
        fsl_semantics::model::observation::ModelSelections::new(&selected, &[]),
        kernel::built(
            world
                .types()
                .checked_copy(&kernel::bounds(), &kernel::storage()),
        ),
        &documents.packages,
        ModelNormalizationLimits::default().with_work_units(work),
        &bounds,
        &storage,
    )
    .map_err(fsl_package::BareStateObjectFailure::Admission)?;
    assert!(
        model.state_object_declaration_count() > 0,
        "the real restoration seam is reached"
    );
    world.read_state_object_types_bounded(
        &mut model, &BTreeMap::new(), budget.bounds(), budget.storage(),
    )?;
    let order = model.type_identity(&key("Order")).expect("Order identity");
    let attributes = world
        .types()
        .attributes(order)
        .expect("restored Order attributes");
    let names: Vec<_> = attributes
        .iter()
        .map(|attribute| attribute.field().name())
        .collect();
    assert!(
        names.contains(&"order_id") && names.contains(&"total"),
        "typed siblings survive: {names:?}"
    );
    assert!(
        !names.contains(&"note"),
        "the untyped member gains no invented type"
    );
    Ok(())
}

/// FR-940-AC-67: ordinary, state-machine and process types are restored from
/// the package model's original normalization allowance and stop on the
/// request's cancellation handle; no allowance is granted afresh. The exact
/// allowance restores the attributes; one unit short refuses typed at the
/// type admission; a tripped handle stops the declaration.
#[trace("FR-056-AC-43", "FR-940-AC-67")]
#[test]
fn the_state_object_types_pay_the_original_allowance_and_stop_on_cancel() {
    use fsl_package::BareStateObjectFailure;
    let documents = with_snapshot(&package_fixture(with_bare_text_note), &[]);
    with_bare(&documents, |bare| {
        let live = route::bounds();
        let build = |work: u64, bounds: &filament_exact::Bounds| {
            restore_state_object_types(
                bare,
                &documents,
                work,
                &mut ledger_over(bounds, route::STORAGE_BYTES),
            )
        };
        let ceiling = 1_u64 << 40;
        assert!(build(ceiling, &live).is_ok());
        let (mut low, mut high) = (0_u64, ceiling);
        while high - low > 1 {
            let middle = low + (high - low) / 2;
            if build(middle, &live).is_ok() {
                high = middle;
            } else {
                low = middle;
            }
        }
        assert!(
            build(high, &live).is_ok(),
            "the exact original allowance admits"
        );
        match build(high - 1, &live) {
            // The owner has paid normalization; its remaining work bounds
            // this actual type admission.
            Err(BareStateObjectFailure::Assembly(refusal)) => {
                let [error] = refusal.errors() else {
                    panic!("one first denial: {refusal:?}")
                };
                let fsl_semantics::check::AssemblyCause::TypeLimit(limit) = &error.cause else {
                    panic!("remaining owner work bounds admission: {refusal:?}")
                };
                assert_eq!(
                    limit.setting(),
                    fsl_foundation::Setting::EnvironmentWorkUnits
                );
                assert!(
                    limit.configured_bound() < high,
                    "only the owner's remaining work is granted"
                );
                assert_eq!(limit.actual(), u128::from(limit.configured_bound()) + 1);
            }
            other => panic!("one unit short is a typed refusal: {other:?}"),
        }

        let tripped = route::cancelled(CancelCause::Requested);
        let failure = build(ceiling, &tripped).expect_err("a tripped handle stops the read");
        assert!(
            matches!(
                &failure,
                BareStateObjectFailure::Stopped(Stop::Cancelled {
                    cause: CancelCause::Requested
                }) | BareStateObjectFailure::Admission(_)
                    | BareStateObjectFailure::Assembly(_)
            ),
            "a tripped handle stops the declaration: {failure:?}"
        );
    });
}

/// FR-940-AC-67: the restored object types are held on the invocation's
/// own storage owner. An owner too small for them stops the read with the
/// kernel's storage stop.
#[trace("FR-056-AC-43", "FR-940-AC-67")]
#[test]
fn the_state_object_types_hold_the_invocations_storage_owner() {
    use fsl_package::BareStateObjectFailure;
    let documents = with_snapshot(&package_fixture(with_bare_text_note), &[]);
    with_bare(&documents, |bare| {
        let bounds = route::bounds();
        assert!(restore_state_object_types(
            bare,
            &documents,
            1 << 40,
            &mut ledger_over(&bounds, route::STORAGE_BYTES),
        )
        .is_ok());
        let failure =
            restore_state_object_types(bare, &documents, 1 << 40, &mut ledger_over(&bounds, 0))
                .expect_err("an empty owner stops the restoration");
        assert!(
            matches!(
                &failure,
                BareStateObjectFailure::Stopped(Stop::Physical(_))
                    | BareStateObjectFailure::Admission(_)
                    | BareStateObjectFailure::Assembly(_)
            ),
            "{failure:?}"
        );
    });
}

#[trace("FR-1044-AC-16", "FR-1051-AC-43")]
#[test]
fn ordinary_package_reconstruction_keeps_the_callers_cancel_and_storage() {
    use fsl_eval::simulation::model::PendingPackageForm;

    let documents = with_snapshot(&package_fixture(|_| {}), &[]);
    with_bare(&documents, |bare| {
        let build = |bounds: &filament_exact::Bounds,
                     storage: &filament_exact::StorageBudget| {
            PackageModelInput::of_bounded(
                bare,
                &documents.packages,
                ModelNormalizationLimits::default(),
                bounds,
                storage,
            )
            .map(|input| input.state_clauses().len())
        };
        let ordinary_bounds = route::bounds();
        let ordinary_storage = route::builder(route::STORAGE_BYTES);
        let ordinary = PackageModelInput::of_bounded(
            bare,
            &documents.packages,
            ModelNormalizationLimits::default(),
            &ordinary_bounds,
            &ordinary_storage,
        )
        .expect("ordinary reconstruction admits");
        let live = route::bounds();
        let storage = route::builder(route::STORAGE_BYTES);
        assert_eq!(build(&live, &storage).unwrap(), ordinary.state_clauses().len());
        assert_eq!(
            build(&live, &storage).unwrap(),
            ordinary.state_clauses().len(),
            "a repeated read over the same context admits the same input"
        );

        let preparation_stop = |result: Result<usize, PendingPackageForm>| {
            let Err(PendingPackageForm::Preparation(failure)) = result else {
                panic!("the original graph preparation stop is retained: {result:?}");
            };
            failure.stop().cloned().expect("an original typed stop")
        };
        let cancelled = route::cancelled(CancelCause::Deadline);
        let cancelled_storage = route::builder(route::STORAGE_BYTES);
        assert_eq!(
            preparation_stop(build(&cancelled, &cancelled_storage)),
            Stop::Cancelled {
                cause: CancelCause::Deadline
            }
        );
        let empty_storage = route::builder(0);
        assert!(matches!(preparation_stop(build(&live, &empty_storage)), Stop::Physical(_)));
    });
}
