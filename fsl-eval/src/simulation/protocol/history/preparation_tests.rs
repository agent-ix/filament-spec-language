// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual paid package preparation under the native request's retention owner.
//! These controls qualify prepared products, not warning-history completion.

use filament_eval::SessionLimits;
use filament_exact::{Cancel, CancelCause, Meter, ScalarLimits, Value};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
use fsl_package::{
    BarePackage, BareProtocolPreparationError, BareSlot, BareSupply, BareWorld,
    ProtocolSlotDescriptor, ReaderProtocolProjection, V2ReadLimits,
};
use ix_trace_rs::trace;

use super::admission::ProjectionStop;
use super::values::{NativeValues, ValueConstructionStop};
use crate::simulation::model::{DiagnosticValueAdmission, ModelKeyExpansionError};

const SESSION: SessionLimits = SessionLimits {
    live_occurrences: 4096,
    held: 0,
};
const LIMITS: ScalarLimits = ScalarLimits {
    integer_bits: 100_000,
    decimal_digits: 100_000,
    scale_expansion: 100_000,
    text_input_bytes: 100_000,
    text_scalars: 100_000,
    normalized_scalars: 100_000,
    unit_edges: 100_000,
    value_occurrences: 100_000,
    work_units: 10_000_000,
    result_units: 100_000,
    projection_bytes: 0,
};

/// All fixture admission is explicit setup outside the measured diagnostic
/// request. Only the original selected package's world is passed to its paid
/// preparation; a second genuine owner's world is available for the refusal.
fn with_package(
    capture: usize,
    run: impl FnOnce(&BarePackage<'_>, &BareWorld, &BareWorld, &ProtocolSlotDescriptor),
) {
    super::source_tests::with_fixture(|source, _, _| {
        let models = fsl_model_intake::package_input([include_bytes!(
            "../../../../../examples/config-version/model.semantic-ir.json"
        )
        .as_slice()])
        .expect("the original selected fixture model");
        with_bare(source, &models, |bare, world, foreign| {
            let descriptor = ProtocolSlotDescriptor::new(
                source
                    .checked()
                    .protocol_node_keys("Frames")
                    .expect("actual checked protocol identities")
                    .clause()
                    .expect("actual clause node")
                    .clone(),
                "captures".to_owned(),
                Some(capture),
            );
            run(bare, world, foreign, &descriptor);
        });
    });
}

fn with_bare(
    source: &fsl_package::CheckedPackage,
    models: &fsl_semantics::model::intake::ModelPackageInput,
    run: impl FnOnce(&BarePackage<'_>, &BareWorld, &BareWorld),
) {
    with_bare_owners(source, models, |bare, world, _other, foreign| {
        run(bare, world, foreign)
    });
}

fn with_bare_owners(
    source: &fsl_package::CheckedPackage,
    models: &fsl_semantics::model::intake::ModelPackageInput,
    run: impl FnOnce(&BarePackage<'_>, &BareWorld, &BarePackage<'_>, &BareWorld),
) {
    let read = fsl_package::read_evaluation_package(
        source,
        fsl_semantics::library::LibraryName::new(source.checked().package_name())
            .expect("fixture library"),
        models,
        V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("the actual checked source emits and strictly reads");
    let identities = fsl_package::identity_rows(
        &read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("original strict native identity rows");
    let equality = fsl_package::equality_witness(
        &read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("original strict native equality witness");
    let make_owner = || {
        BarePackage::new(read.admitted())
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut V2ReadLimits::fixture().native_join_budget(),
            )
            .expect("an actual native package owner")
    };
    let bare = make_owner();
    let world = bare.world().expect("that owner's original native world");
    let other = make_owner();
    let foreign = other.world().expect("a genuinely distinct owner's world");
    assert!(world.belongs_to(&bare));
    assert!(!foreign.belongs_to(&bare));
    run(&bare, &world, &other, &foreign);
}

struct Attempt {
    original: Result<Option<Value>, ValueConstructionStop>,
    product: Option<(BareSlot, ReaderProtocolProjection)>,
    refusal: Option<BareProtocolPreparationError>,
    usage: DiagnosticUsage,
}

fn attempt(
    bare: &BarePackage<'_>,
    world: &BareWorld,
    descriptor: &ProtocolSlotDescriptor,
    retained: u64,
    work: u64,
    cancellation: Option<CancelCause>,
) -> Attempt {
    let verdict_cancel = Cancel::new();
    let _polls = verdict_cancel.count_charges();
    let owner = DiagnosticBudget::new(
        retained,
        ScalarLimits {
            work_units: work,
            ..LIMITS
        },
        &verdict_cancel,
    );
    if let Some(source) = cancellation {
        owner.cancel(source);
    }
    // This is the real native constructor/admission adapter, including its
    // original shared-backing ledger. None means temporary preparation only;
    // it does not authorize Value adoption or a no-op input-retention hook.
    let mut values = NativeValues::new(&owner);
    let mut product = None;
    let mut refusal = None;
    let mut build =
        |meter: &mut Meter, _: SessionLimits, admission: &mut dyn DiagnosticValueAdmission| {
            match bare.prepare_protocol_slot_with(descriptor, world, meter, admission) {
                Ok(prepared) => product = Some(prepared),
                Err(original) => refusal = Some(original),
            }
            Ok::<_, ModelKeyExpansionError>(None)
        };
    let original = values.construct_value(&mut build, SESSION);
    if original.is_err() {
        // The callback's prepared product is temporary until the original
        // owner accepts the entire construction/admission result.
        product = None;
    }
    assert_eq!(
        verdict_cancel.charges(),
        0,
        "diagnostic preparation does not poll the original verdict token"
    );
    assert_eq!(verdict_cancel.tripped(), None);
    Attempt {
        original,
        product,
        refusal,
        usage: owner.usage(),
    }
}

fn assert_same_product(
    paid: &Attempt,
    expected_slot: &BareSlot,
    expected: &ReaderProtocolProjection,
) {
    match &paid.original {
        Ok(None) => {}
        Ok(Some(_)) => panic!("paid metadata preparation unexpectedly produced a value"),
        Err(ValueConstructionStop::Projection(original)) => {
            panic!("original paid projection refusal: {original:?}")
        }
        Err(ValueConstructionStop::Expansion(original)) => {
            panic!("original paid expansion refusal: {original:?}")
        }
    }
    assert!(paid.refusal.is_none(), "{:?}", paid.refusal);
    let (slot, projection) = paid.product.as_ref().expect("complete prepared products");
    assert_eq!(slot.root(), expected_slot.root());
    assert_eq!(slot.origin(), expected_slot.origin());
    assert_eq!(slot.sources().len(), expected_slot.sources().len());
    for (actual, original) in slot.sources().iter().zip(expected_slot.sources()) {
        assert_eq!(actual.index(), original.index());
        assert_eq!(actual.binder(), original.binder());
        assert_eq!(actual.value_type(), original.value_type());
    }
    assert_eq!(
        projection.kind(projection.root()),
        expected.kind(expected.root())
    );
    let retained_locations: Vec<_> = projection
        .prepared_pre_read_locations()
        .expect("paid empty and absent tables remain distinct")
        .cloned()
        .collect();
    assert_eq!(retained_locations, expected.pre_read_locations());
}

#[trace("FR-226-AC-13")]
#[test]
fn paid_preparation_uses_real_native_retention_at_exact_storage_and_work_bounds() {
    // The original fixture has both an actual function/reference capture and
    // a Boolean capture. Equality of results is established by the ordinary
    // original selector/projector, independently of the paid construction.
    for capture in [0, 1] {
        with_package(capture, |bare, world, _, descriptor| {
            let original_slot = bare
                .select_protocol_slot(descriptor)
                .expect("original selected slot");
            let original = bare
                .project_protocol_slot(&original_slot)
                .expect("original native reader");
            assert!(original.prepared_pre_read_locations().is_none());
            let full = attempt(
                bare,
                world,
                descriptor,
                100_000_000,
                LIMITS.work_units,
                None,
            );
            assert_same_product(&full, &original_slot, &original);
            assert!(full.usage.retained_bytes > 0);
            assert!(full.usage.work_units > 0);
            for retained in [
                0,
                full.usage.retained_bytes - 1,
                full.usage.retained_bytes,
                full.usage.retained_bytes + 1,
            ] {
                let paid = attempt(bare, world, descriptor, retained, LIMITS.work_units, None);
                if retained < full.usage.retained_bytes {
                    assert!(paid.product.is_none());
                    let Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                        BudgetStop::Limit(original),
                    ))) = &paid.original
                    else {
                        panic!(
                            "the original retained-byte refusal is preserved: {:?}",
                            paid.original
                        );
                    };
                    assert_eq!(
                        original.setting(),
                        fsl_foundation::setting::Setting::AnalysisRetainedBytes
                    );
                    assert_eq!(original.configured_bound(), retained);
                    assert!(original.actual() > u128::from(retained));
                    assert!(paid.usage.retained_bytes <= retained);
                } else {
                    assert_same_product(&paid, &original_slot, &original);
                    assert_eq!(paid.usage, full.usage);
                }
            }
            for work in [
                0,
                full.usage.work_units - 1,
                full.usage.work_units,
                full.usage.work_units + 1,
            ] {
                let paid = attempt(bare, world, descriptor, 100_000_000, work, None);
                if work < full.usage.work_units {
                    assert!(paid.product.is_none());
                    let Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                        BudgetStop::Accounting(original),
                    ))) = &paid.original
                    else {
                        panic!(
                            "the original work refusal is preserved: {:?}",
                            paid.original
                        );
                    };
                    assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
                    assert_eq!(original.limit, work);
                    assert_eq!(original.consumed, paid.usage.work_units);
                    assert!(original.next_charge > filament_exact::Integer::zero());
                    assert!(paid.usage.work_units <= work);
                } else {
                    assert_same_product(&paid, &original_slot, &original);
                    assert_eq!(paid.usage, full.usage);
                }
            }
        });
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn paid_preparation_authenticates_the_direct_local_root_before_frame_transfer() {
    use filament_checked::node::NodeKind;
    use fsl_foundation::diagnostic::{DiagnosticEvaluation, DiagnosticFrameError, ProtocolFrame};
    use fsl_semantics::model::object_environment::{ObjectEnvironment, ReferenceOrigins};

    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("fixture model");
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Frames using p over (c: M::ConfigVersion) on origin {
  capture flag: Boolean = true;
  capture copied: Boolean = flag;
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}"#;
    super::source_tests::with_source(text, &models, |source, _| {
        let keys = source
            .checked()
            .protocol_node_keys("Frames")
            .expect("Frames");
        let capture = |index| {
            ProtocolSlotDescriptor::new(
                keys.clause().expect("clause").clone(),
                "captures".to_owned(),
                Some(index),
            )
        };
        with_bare(source, &models, |bare, world, _| {
            let prepare = |descriptor: &ProtocolSlotDescriptor| {
                let full = attempt(
                    bare,
                    world,
                    descriptor,
                    100_000_000,
                    LIMITS.work_units,
                    None,
                );
                let (slot, projected) = full.product.as_ref().expect("funded projection");
                assert_eq!(projected.node_key(projected.root()), Some(slot.root()));
                let ordinary = bare
                    .project_protocol_slot(slot)
                    .expect("ordinary projection");
                assert_same_product(&full, slot, &ordinary);
                (full, ordinary)
            };
            let (literal, ordinary_literal) = prepare(&capture(0));
            let (local, missing) = prepare(&capture(1));
            let (literal_slot, literal_projection) = literal.product.as_ref().unwrap();
            let (slot, projection) = local.product.as_ref().unwrap();
            assert_ne!(literal_slot.root(), slot.root());
            assert_eq!(
                ordinary_literal.node_key(ordinary_literal.root()),
                Some(literal_slot.root())
            );
            assert_eq!(missing.node_key(missing.root()), None);
            let [source] = slot.sources() else {
                panic!("one captured Boolean")
            };
            assert!(
                matches!(projection.kind(projection.root()), Some(NodeKind::Local(i)) if *i == source.index())
            );
            let declarations = bare
                .clock_declaration_table()
                .expect("original declarations");
            let evaluate = |selected: &BareSlot, reader: &ReaderProtocolProjection, flag| {
                let frame = ProtocolFrame {
                    frame: vec![Some(Value::Boolean(flag))],
                    reference_origins: vec![ReferenceOrigins::default()],
                    binder_slots: [(0, source.binder().clone())].into(),
                    unavailable: Default::default(),
                };
                let owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
                crate::value::evaluate_owned_package_protocol_frame_diagnostic(
                    (world, &declarations),
                    (selected, reader),
                    frame,
                    &ObjectEnvironment::default(),
                    (SESSION, Default::default()),
                    &owner,
                )
            };
            for flag in [false, true] {
                assert!(matches!(evaluate(slot, projection, flag),
                    Ok(DiagnosticEvaluation::Completed { value: Value::Boolean(v), .. }) if v == flag));
            }
            assert!(matches!(
                evaluate(literal_slot, literal_projection, false),
                Ok(DiagnosticEvaluation::Completed {
                    value: Value::Boolean(true),
                    ..
                })
            ));
            for (reader, invariant) in [
                (
                    literal_projection,
                    "native-frame-projection-is-selected-slot",
                ),
                (&missing, "native-frame-projection-has-admitted-root"),
            ] {
                assert!(matches!(evaluate(slot, reader, true),
                    Err(DiagnosticFrameError::Fault(fault))
                        if fault.stage() == "FR-533" && fault.invariant() == invariant));
            }
            assert_local_preparation_bounds(bare, world, &capture(1), local.usage);
        });
    });
}

fn assert_local_preparation_bounds(
    bare: &BarePackage<'_>,
    world: &BareWorld,
    descriptor: &ProtocolSlotDescriptor,
    usage: DiagnosticUsage,
) {
    let run = |storage, work| attempt(bare, world, descriptor, storage, work, None);
    let exact = run(usage.retained_bytes, usage.work_units);
    let (slot, projected) = exact.product.expect("exactly funded direct local");
    assert_eq!(projected.node_key(projected.root()), Some(slot.root()));
    assert_eq!(exact.usage, usage);
    let storage = run(usage.retained_bytes - 1, usage.work_units);
    assert!(storage.product.is_none());
    assert!(matches!(storage.original,
        Err(ValueConstructionStop::Projection(ProjectionStop::Owned(BudgetStop::Limit(limit))))
            if limit.configured_bound() == usage.retained_bytes - 1
                && limit.setting() == fsl_foundation::setting::Setting::AnalysisRetainedBytes));
    let work = run(usage.retained_bytes, usage.work_units - 1);
    assert!(work.product.is_none());
    assert!(matches!(work.original,
        Err(ValueConstructionStop::Projection(ProjectionStop::Owned(BudgetStop::Accounting(limit))))
            if limit.limit_kind == filament_exact::LimitKind::WorkUnits
                && limit.limit == usage.work_units - 1 && limit.consumed == work.usage.work_units));
}

#[trace("FR-226-AC-13")]
#[test]
fn paid_preparation_refuses_a_foreign_original_world_before_request_work() {
    with_package(0, |bare, _, foreign, descriptor| {
        let paid = attempt(bare, foreign, descriptor, 0, 0, None);
        assert!(matches!(paid.original, Ok(None)));
        assert!(matches!(
            paid.refusal,
            Some(BareProtocolPreparationError::ForeignWorld)
        ));
        assert!(paid.product.is_none());
        assert_eq!(paid.usage.retained_bytes, 0);
        assert_eq!(paid.usage.work_units, 0);
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn paid_preparation_retains_the_original_diagnostic_cancellation_source() {
    with_package(1, |bare, world, _, descriptor| {
        for source in [CancelCause::Requested, CancelCause::Deadline] {
            let paid = attempt(
                bare,
                world,
                descriptor,
                100_000_000,
                LIMITS.work_units,
                Some(source),
            );
            assert!(
                matches!(paid.original, Err(ValueConstructionStop::Projection(ProjectionStop::Owned(BudgetStop::Cancelled(actual)))) if actual == source)
            );
            assert!(paid.product.is_none());
            assert_eq!(paid.usage.retained_bytes, 0);
            assert_eq!(paid.usage.work_units, 0);
        }
    });
}

#[trace("FR-226-AC-13", "FR-940-AC-39")]
#[test]
fn paid_clause_preparation_preserves_actual_named_population_members_at_exact_bounds() {
    use filament_checked::node::NodeKind;

    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("the original selected model");
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "example/config-version";
invariant PopulationHasMembers using v on M::ConfigVersion at current {
  size(allInstances<M::ConfigVersion>(M::config_history)) >= 0
}"#;
    super::source_tests::with_source(text, &models, |source, _| {
        with_bare(source, &models, |bare, world, _| {
            let declaration = bare
                .state_clause_declarations()
                .expect("actual strict clause declarations")
                .into_iter()
                .find(|clause| clause.name == "PopulationHasMembers")
                .expect("the actual named source invariant");
            let original = bare
                .project_state_clause(&declaration.identity, &declaration.name)
                .expect("the original native clause reader");
            let native_population = |projection: &ReaderProtocolProjection| {
                let mut index = 0;
                while let Some(kind) = projection.kind(index) {
                    if let NodeKind::NamedPopulation {
                        population,
                        members,
                    } = kind
                    {
                        return Some((population.clone(), members.clone()));
                    }
                    index += 1;
                }
                None
            };
            let expected = native_population(original.projection())
                .expect("the real population read is reached");
            assert_eq!(expected.0.package, "example/config-version");
            assert_eq!(
                expected.0.node,
                "ix://example/config-version/config_history"
            );
            assert!(
                !expected.1.is_empty(),
                "original member identities are retained"
            );
            let run = |retained, work| {
                let request = Cancel::new();
                let _polls = request.count_charges();
                let owner = DiagnosticBudget::new(
                    retained,
                    ScalarLimits {
                        work_units: work,
                        ..LIMITS
                    },
                    &request,
                );
                let mut values = NativeValues::new(&owner);
                let mut clause = None;
                let mut refusal = None;
                let mut build =
                    |meter: &mut Meter,
                     _: SessionLimits,
                     admission: &mut dyn DiagnosticValueAdmission| {
                        match bare.project_state_clause_with(
                            &declaration.identity,
                            &declaration.name,
                            world,
                            meter,
                            admission,
                        ) {
                            Ok(prepared) => clause = Some(prepared),
                            Err(original) => refusal = Some(original),
                        }
                        Ok::<_, ModelKeyExpansionError>(None)
                    };
                let result = values.construct_value(&mut build, SESSION);
                if let Some(prepared) = &clause {
                    assert!(matches!(result, Ok(None)));
                    assert!(refusal.is_none(), "{refusal:?}");
                    assert_eq!(prepared.parameters(), original.parameters());
                    assert_eq!(prepared.binders(), original.binders());
                    assert_eq!(prepared.observation(), original.observation());
                    assert_eq!(prepared.owner_index(), original.owner_index());
                    assert_eq!(
                        native_population(prepared.projection()),
                        Some(expected.clone())
                    );
                    let locations: Vec<_> = prepared
                        .projection()
                        .prepared_pre_read_locations()
                        .expect("original prepared table, including empty")
                        .cloned()
                        .collect();
                    assert_eq!(locations, original.projection().pre_read_locations());
                }
                assert_eq!(request.charges(), 0);
                assert_eq!(request.tripped(), None);
                (result, clause.is_some(), owner.usage())
            };
            // Wire preparation admits the full checked package graph before
            // the focused state-clause projection; keep the exact-bound
            // checks below while giving that baseline sufficient work.
            let (result, complete, required) = run(100_000_000, 100_000_000);
            assert!(matches!(result, Ok(None)));
            assert!(complete);
            assert!(required.retained_bytes > 0);
            assert!(required.work_units > 0);
            for retained in [
                0,
                required.retained_bytes - 1,
                required.retained_bytes,
                required.retained_bytes + 1,
            ] {
                let (result, complete, used) = run(retained, 100_000_000);
                if retained < required.retained_bytes {
                    assert!(!complete);
                    let Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                        BudgetStop::Limit(original),
                    ))) = result
                    else {
                        panic!("actual original retention limit");
                    };
                    assert_eq!(original.configured_bound(), retained);
                    assert!(used.retained_bytes <= retained);
                } else {
                    assert!(matches!(result, Ok(None)));
                    assert!(complete);
                    assert_eq!(used, required);
                }
            }
            for work in [
                0,
                required.work_units - 1,
                required.work_units,
                required.work_units + 1,
            ] {
                let (result, complete, used) = run(100_000_000, work);
                if work < required.work_units {
                    assert!(!complete);
                    let Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                        BudgetStop::Accounting(original),
                    ))) = result
                    else {
                        panic!("the original native work record");
                    };
                    assert_eq!(original.limit, work);
                    assert_eq!(original.consumed, used.work_units);
                } else {
                    assert!(matches!(result, Ok(None)));
                    assert!(complete);
                    assert_eq!(used, required);
                }
            }
        });
    });
}

#[trace("FR-1048-AC-4", "FR-226-AC-13")]
#[test]
fn paid_clock_place_preparation_keeps_original_place_and_nonempty_selector_slots() {
    use filament_checked::node::NodeKind;

    // The actual intake document owns this Clock field. The parser, model
    // admission, source checker, emitter and strict reader establish all
    // identities; no runtime Clock value or place identity is fabricated.
    let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("the original model fixture");
    let config = &mut document["types"][1];
    let mut field = config["fields"][0].clone();
    let identity = "ix://example/config-version/ConfigVersion/s";
    field["identity"] = serde_json::json!(identity);
    field["name"] = serde_json::json!("s");
    field["typeRef"] = serde_json::json!("ix://filament/native/Clock");
    field["multiplicity"] =
        serde_json::json!({"lower": 1, "upper": 3, "ordered": true, "unique": false});
    field["origin"]["generated"]["generatorIdentity"] = serde_json::json!(identity);
    field["origin"]["generated"]["inputIdentities"] = serde_json::json!([identity]);
    let mut scalar = field.clone();
    let scalar_identity = "ix://example/config-version/ConfigVersion/x";
    scalar["identity"] = serde_json::json!(scalar_identity);
    scalar["name"] = serde_json::json!("x");
    scalar["multiplicity"] =
        serde_json::json!({"lower": 1, "upper": 1, "ordered": false, "unique": true});
    scalar["origin"]["generated"]["generatorIdentity"] = serde_json::json!(scalar_identity);
    scalar["origin"]["generated"]["inputIdentities"] = serde_json::json!([scalar_identity]);
    let fields = config["fields"]
        .as_array_mut()
        .expect("actual declared fields");
    fields.push(field);
    fields.push(scalar);
    let bytes = serde_json::to_vec(&document).expect("the authored native model input");
    let models =
        fsl_model_intake::package_input([bytes.as_slice()]).expect("actual Clock model intake");
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile t = "filament.temporal.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
dimension Time;
unit ms : Time = rational(1, 1);
time M dense unit ms;
protocol Frames using p over (c: M::ConfigVersion) on origin {
  capture chosen: Reference<Clock> = if true then ref(c.s[0]) else ref(c.x);
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}"#;
    super::source_tests::with_source(text, &models, |source, _| {
        with_bare(source, &models, |bare, world, _| {
            let descriptor = ProtocolSlotDescriptor::new(
                source
                    .checked()
                    .protocol_node_keys("Frames")
                    .expect("native protocol")
                    .clause()
                    .expect("actual source clause")
                    .clone(),
                "captures".to_owned(),
                Some(0),
            );
            let slot = bare
                .select_protocol_slot(&descriptor)
                .expect("ordinary selected Clock slot");
            let original = bare
                .project_protocol_slot(&slot)
                .expect("the original native Clock projection");
            let selected_place = |projection: &ReaderProtocolProjection, indexed: bool| {
                let mut index = 0;
                while let Some(kind) = projection.kind(index) {
                    if let NodeKind::PlaceReference { place, slots, .. } = kind {
                        if !slots.is_empty() == indexed {
                            return Some((place.clone(), slots.clone()));
                        }
                    }
                    index += 1;
                }
                None
            };
            let (_place, slots) = selected_place(&original, true)
                .expect("the actual declared selected Clock place is reached");
            assert_eq!(
                slots.len(),
                1,
                "the actual indexed Clock place retains its selector"
            );
            let scalar_place = selected_place(&original, false)
                .expect("the actual scalar Clock fallback remains projected");
            assert!(scalar_place.1.is_empty());
            let paid = attempt(
                bare,
                world,
                &descriptor,
                100_000_000,
                LIMITS.work_units,
                None,
            );
            assert!(
                paid.product.is_none(),
                "a refused paid product does not escape"
            );
            let Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                BudgetStop::Accounting(cause),
            ))) = &paid.original
            else {
                panic!("the native work refusal is preserved: {:?}", paid.original);
            };
            assert_eq!(cause.limit_kind, filament_exact::LimitKind::WorkUnits);
            assert_eq!(cause.limit, LIMITS.work_units);
            assert_eq!(cause.consumed, paid.usage.work_units);
            assert!(cause.next_charge > filament_exact::Integer::zero());
            assert!(paid.usage.work_units <= LIMITS.work_units);
        });
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn paid_unit_equality_copy_preserves_native_affine_and_compound_tables_at_bounds() {
    use filament_checked::node::NodeKind;
    use filament_semantic_value::declaration::EqualitySchedule;

    fn required_graph_work(bare: &BarePackage<'_>) -> (u64, u64) {
        use filament_contract_model::CheckedNodePathSegment;
        use filament_exact::PathSegmentView;

        let nodes = &bare.package().resolved_graph().nodes;
        let paths: usize = nodes.iter().map(|node| node.node_id.path.len()).sum();
        let copied_nodes: usize = nodes
            .iter()
            .flat_map(|node| &node.node_id.path)
            .filter(|segment| matches!(segment, CheckedNodePathSegment::Node(_)))
            .count();
        assert_eq!((nodes.len(), paths, copied_nodes), (39, 225, 0));
        // All held IDs are rebuilt before graph index insertion. Each rebuild
        // owes one setup plus five bounded steps per direct segment. The new
        // work for direct Node copies is zero for this original fixture.
        let added = u64::try_from(nodes.len() + 5 * paths + copied_nodes).unwrap();
        assert_eq!(added, 1_164);

        // These original native keys establish the map's actual entry count;
        // neither raw position alone nor equal-looking unit data implies it.
        let mut preceding = Vec::new();
        for node in nodes.iter().take(22) {
            let key = bare
                .node_key(&node.node_id)
                .expect("original fixture native key");
            assert!(!preceding.contains(&key));
            preceding.push(key);
        }
        let key = bare
            .node_key(&nodes[22].node_id)
            .expect("original refused index key");
        assert!(!preceding.contains(&key));
        assert_eq!(preceding.len(), 22);
        let mut pending = vec![key.view()];
        let (mut heads, mut segments, mut text) = (0_usize, 0_usize, 0_usize);
        while let Some(view) = pending.pop() {
            heads += 1;
            text += view.package().len();
            for segment in view.path() {
                segments += 1;
                match segment {
                    PathSegmentView::Text(value) => text += value.len(),
                    PathSegmentView::Node(child) => pending.push(child),
                }
            }
        }
        assert_eq!((heads, segments, text), (29, 104, 1093));
        // One head visit and one terminal visit per expanded node, plus each
        // path segment, give162 visits. Native comparison bounds use twice
        // that structure count and the original UTF8 text bytes per entry.
        let structure = 2 * (2 * heads + segments);
        let next = u64::try_from(preceding.len() * structure * (structure + text)).unwrap();
        assert_eq!(next, 10_100_376);
        assert!(next > LIMITS.work_units);
        (added, next)
    }

    // These native checked functions exercise a selected affine conversion and
    // a genuine compound UnitId. Parsing, checking, emission and strict reading
    // produce the original admitted decisions; this fixture does not mint them.
    // The control qualifies local UnitTable-copy admission. It does not certify
    // the separate shared EnumMemberIndex ownership boundary or H completion.
    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original native model input");
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
dimension Length;
unit m : Length = rational(1, 1);
unit cm : Length = rational(1, 100) * m;
function same using v(a: Quantity<cm>, b: Quantity<m>): Boolean pure {
  convert<Quantity<m>>(a) = b
}
function square using v(a: Quantity<m>, b: Quantity<m>): Boolean pure {
  a * b = a * b
}
protocol Frames using p over (c: M::ConfigVersion) on origin {
  capture affine: Boolean = same(rational(100, 1) cm, rational(1, 1) m);
  capture compound: Boolean = square(rational(1, 1) m, rational(1, 1) m);
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}"#;
    super::source_tests::with_source(text, &models, |source, _| {
        with_bare(source, &models, |bare, world, _| {
            for capture in [0, 1] {
                let descriptor = ProtocolSlotDescriptor::new(
                    source
                        .checked()
                        .protocol_node_keys("Frames")
                        .expect("native checked protocol")
                        .clause()
                        .expect("native original clause")
                        .clone(),
                    "captures".to_owned(),
                    Some(capture),
                );
                let slot = bare
                    .select_protocol_slot(&descriptor)
                    .expect("ordinary selected unit capture");
                let original = bare
                    .project_protocol_slot(&slot)
                    .expect("original native unit equality projection");
                let equality_nodes = |projection: &ReaderProtocolProjection| {
                    let mut found = Vec::new();
                    let mut index = 0;
                    while let Some(kind) = projection.kind(index) {
                        if let NodeKind::Equality(_, equality, _, _) = kind {
                            assert_eq!(equality.schedule(), EqualitySchedule::Quantity);
                            found.push(kind.clone());
                        }
                        index += 1;
                    }
                    found
                };
                let expected = equality_nodes(&original);
                assert!(
                    !expected.is_empty(),
                    "the actual native equality is projected"
                );
                let full = attempt(
                    bare,
                    world,
                    &descriptor,
                    100_000_000,
                    LIMITS.work_units,
                    None,
                );
                if let Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                    BudgetStop::Accounting(cause),
                ))) = &full.original
                {
                    assert!(full.product.is_none(), "a refused product escapes");
                    assert!(
                        full.refusal.is_some(),
                        "the native refusal marker is retained"
                    );
                    assert_eq!(cause.limit_kind, filament_exact::LimitKind::WorkUnits);
                    assert_eq!(cause.limit, LIMITS.work_units);
                    assert_eq!(cause.consumed, full.usage.work_units);
                    assert!(cause.next_charge > filament_exact::Integer::zero());
                    assert_eq!(cause.charge_point, filament_exact::ChargePoint::GraphEdge);
                    if capture == 0 {
                        // Inspect original fixture facts only AFTER the paid
                        // call: setup/cache warming cannot alter its ledger.
                        let (added, next) = required_graph_work(bare);
                        // The original paid receipt predates held-ID funding;
                        // preserve its exact base and add only the required
                        // graph rebuild work derived above.
                        assert_eq!(cause.consumed, 5_372_691 + added);
                        assert_eq!(cause.next_charge, filament_exact::Integer::from(next));
                        assert_eq!(
                            cause.next_charge,
                            filament_exact::Integer::from(10_100_376_i64)
                        );
                    }
                    return;
                }
                assert_same_product(&full, &slot, &original);
                assert_eq!(
                    equality_nodes(&full.product.as_ref().expect("full native product").1),
                    expected,
                    "the original native equality includes its actual copied unit table"
                );
                for retained in [
                    0,
                    full.usage.retained_bytes - 1,
                    full.usage.retained_bytes,
                    full.usage.retained_bytes + 1,
                ] {
                    let paid = attempt(bare, world, &descriptor, retained, LIMITS.work_units, None);
                    if retained < full.usage.retained_bytes {
                        assert!(paid.product.is_none());
                        let Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                            BudgetStop::Limit(original),
                        ))) = paid.original
                        else {
                            panic!("actual original retained-byte denial");
                        };
                        assert_eq!(original.configured_bound(), retained);
                        assert!(paid.usage.retained_bytes <= retained);
                    } else {
                        assert_same_product(&paid, &slot, &original);
                        assert_eq!(paid.usage, full.usage);
                    }
                }
                for work in [
                    0,
                    full.usage.work_units - 1,
                    full.usage.work_units,
                    full.usage.work_units + 1,
                ] {
                    let paid = attempt(bare, world, &descriptor, 100_000_000, work, None);
                    if work < full.usage.work_units {
                        assert!(paid.product.is_none());
                        let Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                            BudgetStop::Accounting(original),
                        ))) = paid.original
                        else {
                            panic!("actual original work denial");
                        };
                        assert_eq!(original.limit, work);
                        assert_eq!(original.consumed, paid.usage.work_units);
                    } else {
                        assert_same_product(&paid, &slot, &original);
                        assert_eq!(paid.usage, full.usage);
                    }
                }
                let cancelled = attempt(
                    bare,
                    world,
                    &descriptor,
                    100_000_000,
                    LIMITS.work_units,
                    Some(CancelCause::Requested),
                );
                assert!(cancelled.product.is_none());
                assert!(matches!(
                    cancelled.original,
                    Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                        BudgetStop::Cancelled(CancelCause::Requested)
                    )))
                ));
            }
        });
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn paid_native_text_literal_moves_runtime_payload_and_only_actual_normalized_storage() {
    use filament_checked::node::NodeKind;
    use filament_exact::{Text, TextProvenance};

    fn projected_text(projection: &ReaderProtocolProjection) -> &Text {
        let mut index = 0;
        while let Some(kind) = projection.kind(index) {
            if let NodeKind::Literal(literal) = kind {
                if let Value::Text(text) = &literal.0 {
                    return text;
                }
            }
            index += 1;
        }
        panic!("the actual strict package projects its native Text literal");
    }

    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("the actual fixture model intake");
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Frames using p over (c: M::ConfigVersion) on origin {
  capture raw: Text[0, 8; binary-utf8] = Text("é");
  capture normalized: Text[0, 8; nfc] = Text("é");
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}"#;
    // Authored source -> original checked IR -> strict package admission. Its
    // Text literal API lends runtime UTF8, so no SourceLiteral spelling is
    // invented. H's original produced SourceLiteral values are a separate path.
    super::source_tests::with_source(text, &models, |source, _| {
        with_bare(source, &models, |bare, world, _| {
            for capture in [0, 1] {
                let descriptor = ProtocolSlotDescriptor::new(
                    source
                        .checked()
                        .protocol_node_keys("Frames")
                        .expect("native checked protocol")
                        .clause()
                        .expect("actual source clause")
                        .clone(),
                    "captures".to_owned(),
                    Some(capture),
                );
                let slot = bare
                    .select_protocol_slot(&descriptor)
                    .expect("ordinary Text slot");
                let original = bare
                    .project_protocol_slot(&slot)
                    .expect("original Text projection");
                let expected = projected_text(&original);
                let full = attempt(
                    bare,
                    world,
                    &descriptor,
                    100_000_000,
                    LIMITS.work_units,
                    None,
                );
                assert!(matches!(full.original, Ok(None)));
                assert!(full.refusal.is_none(), "{:?}", full.refusal);
                let (paid_slot, projection) =
                    full.product.as_ref().expect("actual paid projection");
                assert_eq!(paid_slot.root(), slot.root());
                let actual = projected_text(projection);
                assert_eq!(actual.text_type(), expected.text_type());
                let expected_payload = if capture == 0 { "e\u{301}" } else { "\u{e9}" };
                assert_eq!(actual.payload().as_str(), expected_payload);
                assert_eq!(actual.payload(), expected.payload());
                assert_eq!(actual.payload().provenance(), &TextProvenance::Runtime);
                assert_eq!(actual.retained(), expected.retained());
                if capture == 0 {
                    assert_eq!(actual.retained(), "é");
                    assert_eq!(
                        actual.retained_storage(),
                        None,
                        "native reserved nonnormalizing admission aliases its MOVED payload"
                    );
                } else {
                    assert_eq!(actual.retained(), "é");
                    assert_eq!(
                        actual.retained_storage(),
                        Some("é"),
                        "only native normalization owns a distinct retained UTF8 buffer"
                    );
                }
                for retained in [
                    0,
                    full.usage.retained_bytes - 1,
                    full.usage.retained_bytes,
                    full.usage.retained_bytes + 1,
                ] {
                    let paid = attempt(bare, world, &descriptor, retained, LIMITS.work_units, None);
                    if retained < full.usage.retained_bytes {
                        assert!(paid.product.is_none());
                        let Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                            BudgetStop::Limit(original),
                        ))) = paid.original
                        else {
                            panic!("the same owner's actual retained-byte denial");
                        };
                        assert_eq!(original.configured_bound(), retained);
                        assert!(paid.usage.retained_bytes <= retained);
                    } else {
                        assert!(matches!(paid.original, Ok(None)));
                        let (_, projection) =
                            paid.product.as_ref().expect("exact-bound Text product");
                        let actual = projected_text(projection);
                        assert_eq!(actual.payload(), expected.payload());
                        assert_eq!(actual.retained(), expected.retained());
                        assert_eq!(paid.usage, full.usage);
                    }
                }
            }
        });
    });
}

/// Real strict-reader products lend their actual admitted decisions; an
/// independent equal package cannot borrow authority from the projection.
#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn prepared_equality_inputs_keep_original_owner_and_first_work_stop() {
    use filament_semantic_value::declaration::AdmittedEqualityDecision;
    use fsl_foundation::diagnostic::DiagnosticFrameError;

    fn inspect<'a>(
        bare: &'a BarePackage<'_>,
        projection: &ReaderProtocolProjection,
        work: u64,
        cancelled: bool,
    ) -> (
        Result<bool, DiagnosticFrameError>,
        DiagnosticUsage,
        usize,
        Option<&'a AdmittedEqualityDecision>,
    ) {
        let verdict = Cancel::new();
        let owner = DiagnosticBudget::new(
            10_000_000,
            ScalarLimits {
                work_units: work,
                ..LIMITS
            },
            &verdict,
        );
        if cancelled {
            owner.cancel(CancelCause::Requested);
        }
        let mut first = None;
        let mut visited = 0;
        let result = bare.try_for_each_projection_equality_input_with_work(
            projection,
            &mut |units| {
                owner
                    .charge(
                        filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                            .work(filament_exact::Integer::from(units)),
                    )
                    .map_err(DiagnosticFrameError::Budget)
            },
            &mut |left, right| crate::value::native_frame_keys_equal(left, right, &owner),
            &mut |decision| {
                if first.is_none() {
                    first = Some(decision);
                }
                visited += 1;
                Ok(())
            },
        );
        assert_eq!(verdict.tripped(), None);
        (result, owner.usage(), visited, first)
    }

    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original selected fixture model");
    super::source_tests::with_source(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
ordered enum Mode { READY, DONE }
protocol Frames using p over (c: M::ConfigVersion) on origin {
  capture same: Boolean = Mode::READY = Mode::DONE;
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}"#,
        &models,
        |source, _model| {
            with_bare_owners(source, &models, |bare, world, other, _foreign| {
                let descriptor = ProtocolSlotDescriptor::new(
                    source
                        .checked()
                        .protocol_node_keys("Frames")
                        .expect("original protocol identities")
                        .clause()
                        .expect("original clause key")
                        .clone(),
                    "captures",
                    Some(0),
                );
                let prepared = attempt(bare, world, &descriptor, 10_000_000, 10_000_000, None);
                assert!(matches!(prepared.original, Ok(None)));
                assert!(prepared.refusal.is_none());
                let (_, projection) = prepared
                    .product
                    .as_ref()
                    .expect("actual paid native projection");
                let (result, exact, visited, first) = inspect(bare, projection, 10_000_000, false);
                assert!(matches!(result, Ok(true)));
                assert!(
                    visited > 0,
                    "actual equality expression exercises original-decision view"
                );
                let first = first.expect("original native equality input");
                assert_eq!(
                    first.resolved_enum_members().entries().len(),
                    2,
                    "actual admitted enum decision retains both original ordered members"
                );
                let (again, _, count, original) =
                    inspect(bare, projection, exact.work_units, false);
                assert!(matches!(again, Ok(true)));
                assert_eq!(count, visited);
                assert!(std::ptr::eq(
                    first,
                    original.expect("same original decision")
                ));
                for work in [
                    0,
                    exact.work_units - 1,
                    exact.work_units,
                    exact.work_units + 1,
                ] {
                    let (result, usage, _, _) = inspect(bare, projection, work, false);
                    assert_eq!(matches!(result, Ok(true)), work >= exact.work_units);
                    if work < exact.work_units {
                        assert!(matches!(
                            result,
                            Err(DiagnosticFrameError::Budget(BudgetStop::Accounting(_)))
                        ));
                        assert!(usage.work_units <= work);
                    }
                }
                let (foreign, usage, count, borrowed) = inspect(other, projection, 1, false);
                assert!(matches!(foreign, Ok(false)));
                assert_eq!(count, 0);
                assert!(borrowed.is_none());
                assert_eq!(usage.work_units, 1);
                assert_eq!(usage.retained_bytes, 0);
                let (cancelled, usage, count, _) =
                    inspect(bare, projection, exact.work_units, true);
                assert!(matches!(
                    cancelled,
                    Err(DiagnosticFrameError::Budget(BudgetStop::Cancelled(
                        CancelCause::Requested
                    )))
                ));
                assert_eq!(count, 0);
                assert_eq!(usage.work_units, 0);
                assert_eq!(usage.retained_bytes, 0);
            });
        },
    );
}
