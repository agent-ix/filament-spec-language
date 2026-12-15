// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-366, FR-940: the invariant walk over an admitted package's own invariant
//! table agrees with the checked-source walk, charges the same meter points,
//! pays the table read from the caller's original ledger, and reports an
//! unavailable table separately from a complete empty one.

use super::*;
use filament_exact::{Cancel, CancelCause};
use fsl_eval::simulation::model::PackageModelInput;
use fsl_eval::value::ValueInvariantEvaluationFailure;
use fsl_package::{
    BarePackage, BareSupply, BareTypeInvariantFailure, EmitLimits, NativeJoinBudget, V2ReadLimits,
};
use fsl_semantics::model::observation::{
    admit_value_invariant_selection, ValueInvariantObservations,
};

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
        &read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("identity rows");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: None,
            },
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("bare package")
        .with_call_model(&documents.packages, ModelNormalizationLimits::default());
    check(&bare)
}

type Walk = (Vec<(String, RuntimeValuePath, bool)>, Vec<ChargePoint>);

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
        assert!(
            fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
                actual_path,
                expected_path,
                owner,
            )
            .expect("the original fixture owner funds typed path comparison")
        );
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
    )
    .expect("the source selection admits")
    .0
}

/// The same selection admitted over the package's own model world.
fn package_selection(documents: &Documents, bare: &BarePackage<'_>) -> ValueInvariantObservations {
    let model = PackageModelInput::of(
        bare,
        &documents.packages,
        ModelNormalizationLimits::default(),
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
    )
    .expect("the package selection admits")
    .0
}

fn source_walk(
    documents: &Documents,
    mut meter: Meter,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Walk, ValueInvariantEvaluationFailure> {
    let observations = source_selection(documents);
    let evaluation =
        documents
            .package
            .evaluate_value_invariant_selection(&observations, &mut meter, owner)?;
    Ok((
        rows(&evaluation),
        crate::support::admitted_charge_points(&meter),
    ))
}

fn package_walk(
    documents: &Documents,
    bare: &BarePackage<'_>,
    mut meter: Meter,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Walk, ValueInvariantEvaluationFailure> {
    let observations = package_selection(documents, bare);
    // The unfunded trait entry refuses; the walk pays the caller's own ledger.
    let mut ledger = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let evaluation = fsl_eval::value::evaluate_bare_value_invariant_selection(
        bare,
        &bare.world().expect("the package world reads"),
        &observations,
        &mut meter,
        &mut ledger,
        &Cancel::new(),
        owner,
    )
    .map_err(|failure| match failure {
        fsl_eval::value::BareValueInvariantFailure::Call(failure) => {
            ValueInvariantEvaluationFailure::Call(failure)
        }
        fsl_eval::value::BareValueInvariantFailure::PathComparison(failure) => {
            ValueInvariantEvaluationFailure::PathComparison(failure)
        }
        fsl_eval::value::BareValueInvariantFailure::TypeInvariantsUnavailable => {
            panic!("the fixture package carries an invariant table")
        }
        fsl_eval::value::BareValueInvariantFailure::Funding(failure) => {
            panic!("an unbounded ledger funds the table read: {failure}")
        }
    })?;
    Ok((
        rows(&evaluation),
        crate::support::admitted_charge_points(&meter),
    ))
}

/// FR-366-AC-4 over the package: every reachable `Money` value has the result
/// the checked-source walk gives, at the same path, in the same order and with
/// the same meter charges. (The package world does not yet admit a subtype
/// value at a `Money` slot, so inherited applicability is controlled on the
/// emitted table in `fsl-package`.)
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
    let source =
        source_walk(&documents, unlimited(), &mut owner).expect("the source walk completes");
    let package = with_bare(&documents, |bare| {
        package_walk(&documents, bare, unlimited(), &mut owner).expect("the package walk completes")
    });
    assert_rows_match(&package.0, &source.0, &mut owner);
    assert_eq!(package.1, source.1);
    let holds: Vec<bool> = package.0.iter().map(|(_, _, holds)| *holds).collect();
    assert_eq!(holds, [false, true], "{:?}", package.0);
}

/// FR-940-AC-65: a denied charge stops the package walk exactly where it stops
/// the source walk, with the same results before it.
#[trace("FR-366-AC-8", "FR-940-AC-65")]
#[test]
fn a_denied_charge_stops_the_package_walk_where_it_stops_the_source_walk() {
    let documents = with_snapshot(
        &package_fixture(|_| {}),
        &[
            plain_order("o1", 1, money_json(-5)),
            plain_order("o2", 2, money_json(-6)),
        ],
    );
    let denied = || denying(ChargePoint::OrderingOperands, 2);
    let mut owner = invariant_output_owner();
    let source = source_walk(&documents, denied(), &mut owner)
        .expect("a denied charge ends the source walk as an incomplete outcome");
    let package = with_bare(&documents, |bare| {
        package_walk(&documents, bare, denied(), &mut owner)
            .expect("a denied charge ends the package walk as an incomplete outcome")
    });
    assert_rows_match(&package.0, &source.0, &mut owner);
    assert_eq!(package.1, source.1);
    assert_eq!(
        package.0.len(),
        1,
        "the second value was denied: {:?}",
        package.0
    );
}

/// FR-940-AC-65: the table read is paid from the caller's own ledger. The
/// exact allowance reads the whole table; one unit short refuses at the first
/// unpaid charge without a partial table, and a cancelled handle reports
/// cancellation, never an exhausted resource.
#[trace("FR-940-AC-65")]
#[test]
fn the_table_read_pays_the_callers_ledger_and_honours_cancellation() {
    let documents = documents_with(&package_fixture(|_| {}), BODY);
    with_bare(&documents, |bare| {
        let cancel = Cancel::new();
        let mut measured = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let table = bare
            .type_invariants(&mut measured, &cancel)
            .expect("an unconstrained ledger reads the table");
        assert!(!table.is_empty());
        let paid = measured.consumed();
        assert!(paid.work > 0);

        let mut exact = NativeJoinBudget::new(paid.work, paid.storage);
        assert_eq!(
            bare.type_invariants(&mut exact, &cancel)
                .expect("the exact allowance suffices")
                .len(),
            table.len()
        );

        let mut short = NativeJoinBudget::new(paid.work - 1, paid.storage);
        let failure = bare
            .type_invariants(&mut short, &cancel)
            .err()
            .expect("one unit short refuses");
        assert!(matches!(failure, BareTypeInvariantFailure::Funding(_)));
        assert!(
            short.first_unpaid().is_some(),
            "the refusal is the first unpaid charge"
        );

        let cancelled = Cancel::new();
        cancelled.cancel(CancelCause::Requested);
        let mut ledger = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let failure = bare
            .type_invariants(&mut ledger, &cancelled)
            .err()
            .expect("a cancelled handle stops the read");
        assert!(
            matches!(failure, BareTypeInvariantFailure::Funding(_)),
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
        let cancel = Cancel::new();
        let mut ledger = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let table = bare
            .type_invariants(&mut ledger, &cancel)
            .expect("an emitted empty table is complete");
        assert!(table.is_empty());
        let (results, _) = package_walk(&documents, bare, unlimited(), &mut owner)
            .expect("a complete empty table walks to no result");
        assert!(results.is_empty(), "{results:?}");
    });
}

/// FR-366-AC-7, FR-940-AC-65: a `TaxedMoney` value at a `Money` slot is
/// admitted over the package's own model world and walked once at its path
/// under the inherited invariant, with the result, order and meter charges
/// the checked-source walk gives it.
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
    let (source, source_points) =
        source_walk(&documents, unlimited(), &mut owner).expect("the source walk completes");
    with_bare(&documents, |bare| {
        let (package, package_points) = package_walk(&documents, bare, unlimited(), &mut owner)
            .expect("the package walk completes");
        assert_rows_match(&package, &source, &mut owner);
        assert_eq!(package_points, source_points);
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
    cancel: &Cancel,
    budget: Option<&mut NativeJoinBudget>,
) -> Result<(), fsl_package::BareStateObjectFailure> {
    let mut world = bare.world().expect("the genuine package world");
    let selected = bare.model_selections();
    let mut model = fsl_semantics::model::state::StateModel::new_retaining(
        fsl_semantics::model::observation::ModelSelections::new(&selected, &[]),
        world.types(),
        &documents.packages,
        ModelNormalizationLimits::default().with_work_units(work),
    )
    .map_err(fsl_package::BareStateObjectFailure::Admission)?;
    assert!(
        model.state_object_declaration_count() > 0,
        "the real restoration seam is reached"
    );
    let owners = model
        .shared_normalized_models()
        .expect("original owners")
        .clone();
    let consumed: Vec<_> = owners
        .iter()
        .map(|owner| {
            owner.consumed(fsl_semantics::model::accounting::NormalizationLimitKind::WorkUnits)
        })
        .collect();
    world.read_state_object_types(&mut model, &BTreeMap::new(), cancel, budget)?;
    assert!(std::sync::Arc::ptr_eq(
        &owners,
        model
            .shared_normalized_models()
            .expect("same retained owners")
    ));
    assert!(
        owners.iter().zip(consumed).any(|(owner, before)| owner
            .consumed(fsl_semantics::model::accounting::NormalizationLimitKind::WorkUnits)
            > before),
        "restoration advances the original owner counter"
    );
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

/// FR-940-AC-67: the state-machine and process object types the package model
/// declares are paid from the model's original normalization allowance and
/// stop on the request's Cancel; no allowance is granted afresh. The exact
/// allowance builds the input; one unit short refuses typed at the first
/// unpaid charge; a tripped Cancel stops the declaration.
#[trace("FR-056-AC-43", "FR-940-AC-67")]
#[test]
fn the_state_object_types_pay_the_original_allowance_and_stop_on_cancel() {
    use fsl_package::BareStateObjectFailure;
    use fsl_semantics::model::observation::AdmissionFailure;
    let documents = with_snapshot(&package_fixture(with_bare_text_note), &[]);
    with_bare(&documents, |bare| {
        let build = |work: u64, cancel: &Cancel| {
            restore_state_object_types(bare, &documents, work, cancel, None)
        };
        let live = Cancel::new();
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
            // The retained owner's own counter denies the declaration charge.
            Err(BareStateObjectFailure::Admission(
                AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_),
            )) => {}
            // Or the work the owner has left bounds the type admission, which
            // names its setting, bound and the first unpaid amount.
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

        let tripped = Cancel::new();
        tripped.cancel(CancelCause::Requested);
        assert!(
            matches!(
                build(ceiling, &tripped),
                Err(BareStateObjectFailure::Assembly(_))
            ),
            "a tripped Cancel stops the declaration"
        );
        assert_eq!(tripped.tripped(), Some(CancelCause::Requested));
    });
}

/// FR-940-AC-67: the state-machine and process object types are charged to
/// the invocation's cumulative native ledger before they are admitted. The
/// exact native allowance builds the input; one unit short refuses as the
/// world's native-join denial, whose first unpaid charge is the state-object
/// type environment.
#[trace("FR-056-AC-43", "FR-940-AC-67", "FR-1044-AC-16")]
#[test]
fn the_state_object_types_pay_the_invocations_native_ledger() {
    use fsl_package::BareStateObjectFailure;
    let documents = with_snapshot(&package_fixture(with_bare_text_note), &[]);
    with_bare(&documents, |bare| {
        let build = |work: u64| {
            let mut ledger = NativeJoinBudget::new(work, u64::MAX);
            let result = restore_state_object_types(
                bare,
                &documents,
                1 << 40,
                &Cancel::new(),
                Some(&mut ledger),
            );
            if let Err(BareStateObjectFailure::Native(failure)) = &result {
                if let fsl_package::NativeJoinFailure::Rows(error) = failure.native() {
                    assert_eq!(error.denied(), ledger.first_unpaid());
                    assert_eq!(error.configured_bound(), Some(work));
                }
            }
            result
        };
        let ceiling = 1_u64 << 40;
        assert!(build(ceiling).is_ok());
        let (mut low, mut high) = (0_u64, ceiling);
        while high - low > 1 {
            let middle = low + (high - low) / 2;
            if build(middle).is_ok() {
                high = middle;
            } else {
                low = middle;
            }
        }
        assert!(build(high).is_ok(), "the exact native allowance admits");
        match build(high - 1) {
            Err(BareStateObjectFailure::Native(failure)) => {
                let fsl_package::NativeJoinFailure::Rows(error) = failure.native() else {
                    panic!("the state-object row charge owns the denial: {failure:?}")
                };
                assert_eq!(error.locus().unwrap().form, "state-object-type-environment");
                assert_eq!(error.configured_bound(), Some(high - 1));
                let limit = failure.limit().expect("original native limit");
                assert_eq!(limit.setting(), fsl_foundation::Setting::I2WorkUnits);
                assert!(limit.actual() >= u128::from(high));
            }
            other => panic!("one unit short is the native-join denial: {other:?}"),
        }
        let mut original = NativeJoinBudget::new(high, u64::MAX);
        original
            .accounted_charge(
                filament_contract_model::NativeJoinChargeKind::Work,
                1,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::PreparationOutput(0),
                    form: "preceding-invocation-work",
                },
            )
            .expect("the original caller pays its preceding work");
        let Err(BareStateObjectFailure::Native(failure)) = restore_state_object_types(
            bare,
            &documents,
            1 << 40,
            &Cancel::new(),
            Some(&mut original),
        ) else {
            panic!("the spent caller allowance cannot be granted afresh")
        };
        let fsl_package::NativeJoinFailure::Rows(error) = failure.native() else {
            panic!("the state charge retains its original denial: {failure:?}")
        };
        assert_eq!(error.denied(), original.first_unpaid());
        assert_eq!(error.configured_bound(), Some(high));
        assert_eq!(error.locus().unwrap().form, "state-object-type-environment");
        assert_eq!(
            original.consumed().work,
            1,
            "the preceding paid prefix survives"
        );
    });
}

#[trace("FR-1044-AC-16", "FR-1051-AC-43")]
#[test]
fn ordinary_package_reconstruction_keeps_cancel_and_cumulative_native_ledger() {
    use filament_contract_model::{NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource};
    use fsl_eval::simulation::model::PendingPackageForm;

    let documents = with_snapshot(&package_fixture(|_| {}), &[]);
    with_bare(&documents, |bare| {
        let live = Cancel::new();
        let mut ledger = NativeJoinBudget::new(1 << 40, u64::MAX);
        let build = |ledger: &mut NativeJoinBudget, cancel: &Cancel| {
            PackageModelInput::of_with_native_budget(
                bare,
                &documents.packages,
                ModelNormalizationLimits::default(),
                cancel,
                Some(ledger),
            )
            .map(|input| input.state_clauses().len())
        };
        let ordinary = PackageModelInput::of(
            bare,
            &documents.packages,
            ModelNormalizationLimits::default(),
        )
        .expect("ordinary reconstruction admits");
        assert_eq!(
            build(&mut ledger, &live).unwrap(),
            ordinary.state_clauses().len()
        );
        let first = ledger.consumed();
        assert!(
            first.work > 0,
            "actual type-environment construction charges work"
        );
        build(&mut ledger, &live).unwrap();
        assert!(
            ledger.consumed().work > first.work,
            "a repeated read charges the same ledger"
        );

        let mut exhausted = NativeJoinBudget::new(7, u64::MAX);
        exhausted
            .accounted_charge(
                NativeJoinChargeKind::Work,
                7,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::PreparationOutput(0),
                    form: "preceding-invocation-work",
                },
            )
            .unwrap();
        let first_denial = match build(&mut exhausted, &live) {
            Err(PendingPackageForm::World(failure)) => match *failure {
                fsl_package::BareSelectionFailure::NativeJoin(error) => error,
                other => panic!("the first unpaid environment charge remains native: {other:?}"),
            },
            other => panic!("the first unpaid environment charge remains native: {other:?}"),
        };
        match first_denial.native() {
            fsl_package::NativeJoinFailure::Rows(error) => {
                assert_eq!(error.denied(), exhausted.first_unpaid());
                assert_eq!(error.configured_bound(), Some(7));
                assert_eq!(error.locus().unwrap().form, "bare-world-type-environment");
            }
            other => panic!("the owning world read retains its first unpaid charge: {other:?}"),
        }
        assert_eq!(exhausted.consumed().work, 7);

        let cancelled = Cancel::new();
        cancelled.cancel(CancelCause::Deadline);
        match build(&mut exhausted, &cancelled) {
            Err(PendingPackageForm::World(failure)) => {
                let fsl_package::BareSelectionFailure::NativeJoin(error) = *failure else {
                    panic!("the unpaid ledger charge precedes cancellation: {failure:?}")
                };
                assert_eq!(error, first_denial);
            }
            other => panic!("the unpaid ledger charge precedes cancellation: {other:?}"),
        }
        assert_eq!(
            cancelled.tripped(),
            None,
            "the first denial returns before the next native cancellation poll"
        );
        let mut original = NativeJoinBudget::new(1 << 40, u64::MAX);
        match build(&mut original, &cancelled) {
            Err(PendingPackageForm::Operations(error)) => assert_eq!(
                error.errors()[0].cause.catalog_code().code(),
                fsl_foundation::diagnostic::Code::StageLimitExceeded.as_str(),
            ),
            other => panic!("the original cancellation stops the type declaration: {other:?}"),
        }
        assert_eq!(cancelled.tripped(), Some(CancelCause::Deadline));
    });
}
