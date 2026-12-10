// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::model::domain_package::{
    DomainPackageRecord, EnumRecord, TuplePositionRecord, TupleValueTypeRecord, ValueTypeRef,
    VariantRecord,
};
use crate::model::observation::{normalize_view, ModelNormalizationLimits};
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::{DomainPackageRef, OperationEffect};
use filament_exact::ValueType;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, UnionMemberDeclaration,
};
use ix_trace_rs::trace;

mod collection_elements;

/// Authenticated reference admission retains the native physical error
/// after resolving the actual declared owner and Clock template.
#[cfg(not(feature = "allocation-counter-tests"))]
#[trace("FR-1040-AC-13")]
#[test]
fn ordinary_references_clock_preserves_real_allocation_and_retry() {
    use crate::model::clock_reference::{encode_identity, identity::PlaceIdentity};
    use crate::model::observation::{model_views, ModelSelections};

    let checked = crate::test_native_clock::checked();
    let graph = &checked.graph;
    let table = graph.clock_declaration_table();
    let selections =
        ModelSelections::new(graph.checked().model_selections(), graph.source_packages())
            .with_clock_declaration_table(table);
    let views = model_views(
        selections,
        &checked.packages,
        ModelNormalizationLimits::default(),
    )
    .expect("original selected models and their Clock authority admit");
    let population = crate::test_native_clock::node(crate::test_native_clock::CLOCKS, "calls");
    let populations = vec![RawPopulation {
        population: population.clone(),
        complete: true,
        objects: vec![RawObject {
            key: "c1".to_owned(),
            type_identity: RawTypeIdentity(crate::test_native_clock::node(
                crate::test_native_clock::CLOCKS,
                "Call",
            )),
            fields: Vec::new(),
        }],
    }];
    let mut references = References::over(&views, graph.scope().types(), &populations)
        .expect("the original owner is indexed by its declared population");
    let owner = references
        .admitted
        .get(&(population.as_str(), "c1"))
        .expect("the declared owner actually resolves")
        .clone();
    let declaration = references
        .population_keys
        .get(&population)
        .expect("the actual selected declaration");
    let scope = table
        .source_declarations()
        .scope(declaration)
        .expect("the original population scope");
    let (_, place) = table
        .run_places()
        .find(|(_, place)| {
            graph
                .scope()
                .types()
                .conforms(owner.object_type().clone(), place.owner.clone())
        })
        .expect("an actual declared Clock place on the admitted owner");
    let identity = PlaceIdentity {
        population: scope,
        owner: owner.object().as_str().to_owned(),
        template: place.template.as_ref().clone(),
        indices: Vec::new(),
    };
    let original = encode_identity(
        &owner,
        &identity,
        filament_canonical::Limits::new(
            filament_semantic_value::identity_limits::IdentityLimits::default().input_bytes,
        ),
    )
    .expect("the original native codec produces the admitted identity");
    let input = SnapshotValue::reference(SelectedObject {
        population: PopulationKey::decode(population.clone()),
        key: original.object().as_str().to_owned(),
    });
    let expected = admit_leaf(
        &mut references,
        input.form(),
        &ValueType::ClockReference,
        None,
    )
    .expect("the genuine native Clock DATA admits before the allocator is armed");

    // The original native constructor rejects malformed identity text
    // before it asks the ordinary policy for its text allocation.
    let malformed = filament_exact::ClockPlaceReference::new(
        owner.universe().clone(),
        "place/v2/",
        &mut crate::test_native_clock::FailNativeAllocation,
    );
    let premature_allocation = fsv_failing_allocator::disarm();
    assert!(matches!(
        malformed,
        Err(filament_exact::ClockPlaceReferenceError::Construction(_))
    ));
    assert_eq!(premature_allocation, None);

    let failed = admit_leaf_using(
        &mut references,
        input.form(),
        &ValueType::ClockReference,
        None,
        &mut crate::test_native_clock::FailNativeAllocation,
    );
    let requested =
        fsv_failing_allocator::disarm().expect("the original SDK allocator actually failed");
    let failed = failed.expect_err("no Clock value is returned after physical failure");
    assert_eq!(
        failed.catalog,
        fsl_foundation::diagnostic::ALLOCATION_FAILED
    );
    assert_eq!(failed.fields.get("requested"), Some(&requested.to_string()));
    assert!(!failed.fields.contains_key("bound"));
    assert!(!failed.fields.contains_key("setting"));
    let retry = admit_leaf(
        &mut references,
        input.form(),
        &ValueType::ClockReference,
        None,
    )
    .expect("disarmed retry returns the same authenticated native value");
    assert_eq!(
        filament_exact::compare_keys(&retry, &expected),
        Some(std::cmp::Ordering::Equal)
    );
}

/// The value form `text` spells, read as the admission reads it.
fn snapshot(text: &str) -> SnapshotValue {
    let document =
        filament_canonical::read(text.as_bytes(), u64::MAX).expect("test fixture is JSON");
    read_raw_value(Json::of(document.root()), &mut || Ok::<(), ()>(()))
        .expect("an uncharged read does not fail")
        .expect("test fixture is a value form")
}

/// A fixture whose model view names a two-position tuple and a sealed
/// union with one nullary and one Integer-carrying case.
fn composite_fixture(
    seal_union: bool,
) -> (
    Vec<ModelView>,
    TypeEnvironment,
    filament_exact::ValueType,
    filament_exact::ValueType,
) {
    let tuple = DeclarationKey::fixture("Pair");
    let holder = DeclarationKey::fixture("Holder");
    let records = vec![
        DomainPackageRecord::TupleValueType(TupleValueTypeRecord { key: tuple.clone() }),
        DomainPackageRecord::TuplePosition(TuplePositionRecord {
            key: DeclarationKey::fixture("Pair/p0"),
            owner: tuple.clone(),
            ordinal: 0,
            value_type: ValueTypeRef::Native(
                crate::model::domain_package::NativeValueType::Integer,
            ),
        }),
        DomainPackageRecord::TuplePosition(TuplePositionRecord {
            key: DeclarationKey::fixture("Pair/p1"),
            owner: tuple.clone(),
            ordinal: 1,
            value_type: ValueTypeRef::Native(
                crate::model::domain_package::NativeValueType::Boolean,
            ),
        }),
        DomainPackageRecord::Enum(EnumRecord {
            key: holder.clone(),
            name: "Holder".to_owned(),
            members: vec!["Empty".to_owned(), "Has".to_owned()],
        }),
        DomainPackageRecord::Variant(VariantRecord {
            key: DeclarationKey::fixture("variant/Holder-Empty"),
            owner: holder.clone(),
            case: "Empty".to_owned(),
            payload_type: None,
            position: 0,
        }),
        DomainPackageRecord::Variant(VariantRecord {
            key: DeclarationKey::fixture("variant/Holder-Has"),
            owner: holder.clone(),
            case: "Has".to_owned(),
            payload_type: Some(ValueTypeRef::Native(
                crate::model::domain_package::NativeValueType::Integer,
            )),
            position: 1,
        }),
    ];
    let package = crate::model::domain_package::DomainPackage::new(
        DomainPackageRef {
            identity: "test/orders".to_owned(),
        },
        records.clone(),
    );
    let view = ModelView::new(
        normalize_view(&package, ModelNormalizationLimits::default())
            .expect("fixture model normalizes"),
    );
    let tuple_key = crate::model::key::record_node_key(&records[0])
        .expect("tuple key resolves")
        .expect("tuple has a model node");
    let holder_key = crate::model::key::record_node_key(&records[3])
        .expect("union key resolves")
        .expect("union has a model node");
    let settled_holder = filament_exact::NodeKey::new(
        "fixture",
        vec![filament_exact::PathSegment::Text(
            "Holder-settled".to_owned(),
        )],
        1,
    )
    .expect("settled union key");
    let bindings = ["Empty", "Has"]
        .into_iter()
        .map(|name| {
            filament_exact::UnionMember::from_admitted(settled_holder.clone(), name)
                .expect("member key")
        })
        .collect::<Vec<_>>();
    let mut types = TypeEnvironment::new(
        [
            CompositeDeclaration::new(
                tuple_key.clone(),
                "Pair",
                CompositeShape::Tuple(vec![
                    filament_exact::ValueType::Integer,
                    filament_exact::ValueType::Boolean,
                ]),
            ),
            CompositeDeclaration::new(
                holder_key.clone(),
                "Holder",
                CompositeShape::Union(vec![
                    UnionMemberDeclaration::resolved(
                        filament_exact::Identifier::new("Empty").expect("identifier"),
                        Vec::new(),
                    ),
                    UnionMemberDeclaration::resolved(
                        filament_exact::Identifier::new("Has").expect("identifier"),
                        vec![filament_exact::ValueType::Integer],
                    ),
                ]),
            ),
        ],
        [],
    )
    .expect("fixture types admit");
    if seal_union {
        types
            .seal_union_verified(holder_key.clone(), settled_holder, bindings)
            .expect("fixture union seals");
    }
    (
        vec![view],
        types,
        filament_exact::ValueType::Composite(tuple_key),
        filament_exact::ValueType::Composite(holder_key),
    )
}

fn admit_composite(text: &str, slot: &filament_exact::ValueType) -> Result<Value, AdmissionRecord> {
    let (views, types, _, _) = composite_fixture(true);
    let mut references = References::over(&views, &types, &[]).expect("fixture references admit");
    admit_form(&mut references, snapshot(text).form(), slot, None)
}

/// `collect_references` finds a reference nested under `present` and
/// inside a `sequence`, in walk order.
#[test]
fn collect_references_walks_present_and_sequence() {
    let raw = SnapshotValue::sequence(vec![
        SnapshotValue::present(reference("p1", "k1")),
        reference("p2", "k2"),
    ]);
    let mut found = Vec::new();
    collect_references(&raw, &mut found);
    assert_eq!(
        found,
        vec![
            ("p1".to_owned(), "k1".to_owned()),
            ("p2".to_owned(), "k2".to_owned()),
        ]
    );
}

/// `collect_references` finds nothing under a scalar or absent value.
#[test]
fn collect_references_finds_nothing_in_a_scalar() {
    let mut found = Vec::new();
    collect_references(&SnapshotValue::boolean(true), &mut found);
    collect_references(&SnapshotValue::absent(), &mut found);
    collect_references(&SnapshotValue::integer("1"), &mut found);
    assert!(found.is_empty());
}

#[test]
fn omitted_optional_parameter_is_the_same_value_as_explicit_absent() {
    let operation = filament_checked::construct::operation_declaration_with_optional_parameters(
        filament_checked::construct::operation_declaration(
            "sample",
            vec![("maybe".to_owned(), ValueType::option(ValueType::Integer))],
            None,
            OperationEffect::default(),
        ),
        &[true],
    );
    let types = TypeEnvironment::new([], []).expect("an empty environment admits");
    let mut omitted_references =
        References::over(&[], &types, &[]).expect("empty declared catalog");
    let omitted = admit_parameters(&mut omitted_references, &operation, &[])
        .expect("an optional argument may be omitted");
    let mut explicit_references =
        References::over(&[], &types, &[]).expect("empty declared catalog");
    let explicit = admit_parameters(
        &mut explicit_references,
        &operation,
        &[("maybe".to_owned(), snapshot(r#"{"absent":{}}"#))],
    )
    .expect("an explicit absent optional argument admits");
    let [(omitted_name, omitted_value)] = omitted.as_slice() else {
        panic!("the optional parameter is materialized at full arity");
    };
    let [(explicit_name, explicit_value)] = explicit.as_slice() else {
        panic!("the explicit optional parameter is materialized at full arity");
    };
    assert_eq!(omitted_name, explicit_name);
    assert_eq!(format!("{omitted_value:?}"), format!("{explicit_value:?}"));
}

fn reference(population: &str, key: &str) -> SnapshotValue {
    SnapshotValue::reference(SelectedObject {
        population: PopulationKey::decode(population.to_owned()),
        key: key.to_owned(),
    })
}

#[trace("TC-464")]
#[test]
fn raw_clock_data_refusal_keeps_its_typed_value_locus() {
    let types = TypeEnvironment::default();
    let clock = ValueType::ClockReference;
    let raw = reference("ix://model/calls", "place/v1/not-a-v2-identity");
    for (raw, slot, path) in [
        (raw.clone(), clock.clone(), Vec::new()),
        (
            SnapshotValue::present(raw.clone()),
            ValueType::Option(std::sync::Arc::new(clock.clone())),
            vec![PathStep::OptionValue],
        ),
        (
            SnapshotValue::sequence(vec![raw]),
            ValueType::collection(filament_exact::CollectionType::new(
                CollectionKind::Sequence,
                clock,
                None,
            )),
            vec![PathStep::Index(0)],
        ),
    ] {
        let mut references = References::over(&[], &types, &[]).expect("empty declared catalog");
        let record = admit_form(&mut references, raw.form(), &slot, None)
            .expect_err("raw Clock DATA has no route-neutral place identity here");
        assert_eq!(record.catalog.code(), Code::UnknownRequiredFeature.as_str());
        assert_eq!(record.catalog.cause(), "unsupported-feature");
        assert_eq!(
            record.fields,
            BTreeMap::from([("reason", "missing-route-neutral-place-identity".to_owned())])
        );
        assert_eq!(record.path, path);
    }
}

/// FR-1040-AC-11: typed ClockReference collection admission rejects a
/// repeated Set member at the later member without requiring a raw
/// snapshot decoder in this value-semantics test.
#[trace("TC-3084", "FR-1040-AC-11")]
#[test]
fn a_typed_clock_reference_set_rejects_duplicate_members() {
    let components = [
        serde_json::json!([]),
        serde_json::json!("k"),
        serde_json::json!([]),
        serde_json::json!([["field"]]),
        serde_json::json!([]),
    ];
    let mut text = "place/v2".to_owned();
    for component in components {
        text.push('/');
        for byte in serde_json::to_vec(&component).expect("canonical place component") {
            use std::fmt::Write;
            write!(&mut text, "{byte:02x}").expect("write canonical place component");
        }
    }
    let universe = filament_exact::UniverseId::new(
        filament_exact::NodeKey::new(
            "fixture",
            vec![filament_exact::PathSegment::Text(
                "clock-universe".to_owned(),
            )],
            1,
        )
        .expect("universe node key"),
    );
    let reference = filament_exact::Value::ClockReference(
        filament_exact::ClockPlaceReference::new(
            universe,
            &text,
            &mut fsl_foundation::native_allocation::NoQuotaReservation,
        )
        .expect("canonical clock place reference"),
    );
    let set = filament_exact::CollectionType::new(
        filament_exact::CollectionKind::Set,
        ValueType::ClockReference,
        None,
    );
    let path = vec![PathStep::Field("members".to_owned())];
    let record = form_collection_value(&set, vec![reference.clone(), reference], &path)
        .expect_err("a duplicated typed clock-place member refuses");
    assert_eq!(record.catalog.code(), Code::InvalidRuntimeInput.as_str());
    assert_eq!(record.catalog.cause(), "duplicate-member");
    assert_eq!(
        record.fields.get("earlier-index").map(String::as_str),
        Some("0")
    );
    assert_eq!(
        record.path,
        vec![PathStep::Field("members".to_owned()), PathStep::Index(1)]
    );
}

fn empty_population(population: &str, complete: bool) -> RawPopulation {
    RawPopulation {
        population: population.to_owned(),
        complete,
        objects: Vec::new(),
    }
}

/// SR-771 FND-001: `References::check_closure` (check 8 over a check-10
/// value) refuses a reference naming no object of a complete population
/// and of a population the snapshot does not list, and tolerates one
/// into a population listed incomplete -- the same rule
/// `check_population_closure` plus `finish_populations` apply to object
/// fields. The refusal names the reference's population and key, and a
/// reference nested under `present` or a `sequence` is found.
#[test]
fn check_closure_refuses_dangling_and_tolerates_incomplete() {
    let populations = vec![
        empty_population("complete", true),
        empty_population("partial", false),
    ];
    let types = TypeEnvironment::new([], []).expect("an empty environment admits");
    let references = References::over(&[], &types, &populations).expect("empty declared catalog");

    let record = references
        .check_closure(&SnapshotValue::present(reference("complete", "k")))
        .expect_err("a key absent from a complete population refuses");
    assert_eq!(record.catalog.code(), Code::DanglingReference.as_str());
    assert_eq!(
        record.catalog.cause(),
        "absent-target-in-complete-population"
    );
    assert_eq!(
        record.fields.get("population").map(String::as_str),
        Some("complete")
    );
    assert_eq!(record.fields.get("object").map(String::as_str), Some("k"));

    let record = references
        .check_closure(&reference("unlisted", "k"))
        .expect_err("a population the snapshot does not list refuses");
    assert_eq!(record.catalog.code(), Code::DanglingReference.as_str());

    assert_eq!(
        references.check_closure(&SnapshotValue::sequence(vec![reference("partial", "k")])),
        Ok(())
    );
    assert_eq!(
        references.check_closure(&SnapshotValue::boolean(true)),
        Ok(())
    );
}
/// The integer an admitted scalar holds.
fn integer_of(admitted: Result<Value, AdmissionRecord>) -> Integer {
    match admitted {
        Ok(Value::Integer(integer)) => integer,
        other => panic!("expected an admitted integer, got {other:?}"),
    }
}

fn range_0_1000() -> filament_exact::ValueType {
    filament_exact::ValueType::Int(
        filament_exact::IntegerInterval::new(Integer::from(0_i64), Integer::from(1000_i64))
            .expect("a non-empty interval"),
    )
}

/// FR-106-AC-12: an operation argument (admitted with no witness sink)
/// outside its declared `Int[0, 1000]` is refused `invalid-value`, a
/// value in range is admitted.
#[trace("TC-465", "FR-106-AC-12")]
#[test]
fn an_out_of_range_integer_with_no_witness_sink_refuses() {
    let types = TypeEnvironment::new([], []).expect("an empty environment admits");
    let mut references = References::over(&[], &types, &[]).expect("empty declared catalog");
    let record = admit_form(
        &mut references,
        snapshot(r#"{"integer":"-1"}"#).form(),
        &range_0_1000(),
        None,
    )
    .expect_err("-1 is outside [0, 1000]");
    assert_eq!(record.catalog.code(), Code::InvalidRuntimeInput.as_str());
    assert_eq!(record.catalog.cause(), "invalid-value");
    let admitted = admit_form(
        &mut references,
        snapshot(r#"{"integer":"1000"}"#).form(),
        &range_0_1000(),
        None,
    );
    assert_eq!(integer_of(admitted), Integer::from(1000_i64));
}

#[cfg(not(feature = "allocation-counter-tests"))]
#[trace("FR-106-AC-12")]
#[test]
fn a_native_integer_allocation_failure_precedes_its_range_refusal() {
    let types = TypeEnvironment::new([], []).expect("empty environment");
    let mut references = References::over(&[], &types, &[]).expect("empty catalog");
    let input = snapshot(r#"{"integer":"340282366920938463463374607431768211457"}"#);
    let bounded = range_0_1000();
    let expected =
        native_integer("340282366920938463463374607431768211457").expect("original native Integer");

    fsv_failing_allocator::arm(0);
    let failed = admit_leaf(&mut references, input.form(), &bounded, None);
    let requested =
        fsv_failing_allocator::disarm().expect("the original native limb allocator was reached");

    let failed = failed.expect_err("native limb allocation must stop admission");
    assert_eq!(
        failed.catalog,
        fsl_foundation::diagnostic::ALLOCATION_FAILED
    );
    assert_eq!(failed.fields.get("requested"), Some(&requested.to_string()));
    assert!(!failed.fields.contains_key("setting"));
    assert!(!failed.fields.contains_key("bound"));
    let outside = admit_leaf(&mut references, input.form(), &bounded, None)
        .expect_err("disarmed retry retains the original range refusal");
    assert_eq!(outside.catalog.code(), Code::InvalidRuntimeInput.as_str());
    assert_eq!(outside.catalog.cause(), "invalid-value");
    assert_eq!(
        integer_of(admit_leaf(
            &mut references,
            input.form(),
            &ValueType::Integer,
            None,
        )),
        expected,
    );
}

/// FR-106-AC-12: with a witness sink the same integer is admitted
/// exactly (never clamped) and recorded with its declared range; an
/// in-range one records nothing.
#[trace("TC-465", "FR-106-AC-12")]
#[test]
fn an_out_of_range_integer_with_a_witness_sink_is_admitted_exactly() {
    let types = TypeEnvironment::new([], []).expect("an empty environment admits");
    let mut references = References::over(&[], &types, &[]).expect("empty declared catalog");
    let mut found = Vec::new();
    let admitted = admit_form(
        &mut references,
        snapshot(r#"{"integer":"1001"}"#).form(),
        &range_0_1000(),
        Some(&mut found),
    );
    assert_eq!(integer_of(admitted), Integer::from(1001_i64));
    assert_eq!(found.len(), 1);
    let breach = &found[0];
    assert_eq!(breach.range.lower(), &Integer::from(0_i64));
    assert_eq!(breach.range.upper(), &Integer::from(1000_i64));
    assert_eq!(breach.observed, Integer::from(1001_i64));
    assert_eq!(breach.index, None);
    let in_range = admit_form(
        &mut references,
        snapshot(r#"{"integer":"7"}"#).form(),
        &range_0_1000(),
        Some(&mut found),
    );
    assert_eq!(integer_of(in_range), Integer::from(7_i64));
    assert_eq!(found.len(), 1);
}
/// FR-106-AC-12: a post-state sequence field's out-of-range element is
/// admitted exactly and reported at its index under a witness sink,
/// and refused without one.
#[trace("TC-465", "FR-106-AC-12")]
#[test]
fn an_out_of_range_sequence_element_is_witnessed_at_its_index() {
    let types = TypeEnvironment::new([], []).expect("an empty environment admits");
    let mut references = References::over(&[], &types, &[]).expect("empty declared catalog");
    let sequence = filament_exact::ValueType::collection(filament_exact::CollectionType::new(
        CollectionKind::Sequence,
        range_0_1000(),
        None,
    ));
    let raw = snapshot(r#"{"sequence":[{"integer":"5"},{"integer":"1001"}]}"#);
    let mut found = Vec::new();
    admit_object_field(
        &mut references,
        &raw,
        &sequence,
        filament_exact::Presence::Required,
        Some(&mut found),
    )
    .expect("a witnessed sequence admits");
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].index, Some(1));
    assert_eq!(found[0].observed, Integer::from(1001_i64));
    let record = admit_object_field(
        &mut references,
        &raw,
        &sequence,
        filament_exact::Presence::Required,
        None,
    )
    .expect_err("an unwitnessed sequence refuses");
    assert_eq!(record.catalog.cause(), "invalid-value");
}

/// The raw value `text` spells, or `None` when it is not a value form.
fn read(text: &str) -> Option<SnapshotValue> {
    let document =
        filament_canonical::read(text.as_bytes(), u64::MAX).expect("test fixture is JSON");
    read_raw_value(Json::of(document.root()), &mut || Ok::<(), ()>(()))
        .expect("an uncharged read does not fail")
}

/// FR-106 record form: the `record` tag reads its `type` and its fields
/// in document order, nested records included, and equals the value built
/// from its parts; a payload with any member besides `type` and `fields`,
/// or either missing or of the wrong kind, is not a value form.
#[trace("FR-106-AC-15", "FR-359-AC-9")]
#[test]
fn a_record_value_reads_by_its_type_and_fields_in_document_order() {
    let read_back = snapshot(
        r#"{"record":{"type":"ix://p/T","fields":{"b":{"integer":"2"},"a":{"record":{"type":"ix://p/U","fields":{}}}}}}"#,
    );
    let RawForm::Record(record) = read_back.form() else {
        panic!("a record");
    };
    assert_eq!(record.type_identity(), "ix://p/T");
    let names: Vec<&str> = record.fields().map(|(name, _)| name).collect();
    assert_eq!(names, ["b", "a"], "document order");
    assert_eq!(
        read_back,
        SnapshotValue::record(
            "ix://p/T",
            vec![
                ("b".to_owned(), SnapshotValue::integer("2")),
                (
                    "a".to_owned(),
                    SnapshotValue::record("ix://p/U", Vec::new())
                ),
            ]
        )
    );
    for malformed in [
        r#"{"record":{"type":"ix://p/T"}}"#,
        r#"{"record":{"fields":{}}}"#,
        r#"{"record":{"type":7,"fields":{}}}"#,
        r#"{"record":{"type":"ix://p/T","fields":[]}}"#,
        r#"{"record":"ix://p/T"}"#,
    ] {
        assert!(read(malformed).is_none(), "{malformed}");
    }
    let extra = snapshot(r#"{"record":{"type":"ix://p/T","fields":{},"extra":1}}"#);
    let RawForm::Record(record) = extra.form() else {
        panic!("record with extra member")
    };
    assert!(record.has_extra_member());
    // FR-106-AC-66 requires retaining an unknown object envelope so a
    // collection slot can name its missing declared tag. A record's
    // field retains that defect for the same typed admission check.
    let defective = snapshot(r#"{"record":{"type":"ix://p/T","fields":{"a":{"nope":1}}}}"#);
    let RawForm::Record(record) = defective.form() else {
        panic!("record envelope")
    };
    let (_, field) = record.fields().next().expect("field a");
    let RawForm::ObjectMembers(names) = field.form() else {
        panic!("defective field envelope")
    };
    assert_eq!(names, &["nope".to_owned()]);
    assert_eq!(
        admit_form(
            &mut References {
                document: None,
                views: &[],
                types: &TypeEnvironment::default(),
                admitted: BTreeMap::new(),
                completeness: BTreeMap::new(),
                unresolved: Vec::new(),
                clock_references: Vec::new(),
                population_nodes: BTreeMap::new(),
                population_keys: BTreeMap::new(),
                population_members: BTreeMap::new(),
                origins: ReferenceOriginBuilder::default(),
                parameter_origins: BTreeMap::new(),
                result_origins: ReferenceOrigins::default(),
                record_keys: None,
                variant_keys: None
            },
            field.form(),
            &filament_exact::ValueType::Integer,
            None
        )
        .unwrap_err()
        .catalog
        .cause(),
        "wrong-value-kind"
    );
}

/// FR-360 item 9: the `variant` tag keeps the members of its payload as
/// written, so a missing or an extra one is judged by admission in its
/// own order; a payload that is not an object, or a `type` or `case` that
/// is not text, is not a value form.
#[trace("FR-360-AC-9", "FR-360-AC-10")]
#[test]
fn a_variant_value_reads_its_members_as_written() {
    let read_back = snapshot(r#"{"variant":{"case":"Gold","type":"ix://p/Tier"}}"#);
    let RawForm::Variant(variant) = read_back.form() else {
        panic!("a variant");
    };
    assert_eq!(variant.type_identity(), Some("ix://p/Tier"));
    assert_eq!(variant.case(), Some("Gold"));
    assert!(!variant.has_extra_member());
    assert_eq!(
        read_back,
        SnapshotValue::variant("ix://p/Tier", "Gold"),
        "member order does not change the value"
    );
    let partial = snapshot(r#"{"variant":{"x":1}}"#);
    let RawForm::Variant(variant) = partial.form() else {
        panic!("a variant");
    };
    assert_eq!((variant.type_identity(), variant.case()), (None, None));
    assert!(variant.has_extra_member());
    let malformed = r#"{"variant":"Gold"}"#;
    assert!(read(malformed).is_none(), "{malformed}");
    let wrong_kind = snapshot(r#"{"variant":{"type":7,"case":"Gold"}}"#);
    let RawForm::Variant(variant) = wrong_kind.form() else {
        panic!("variant payload")
    };
    assert!(variant.has_invalid_identity());
}

/// FR-106-AC-84: tuple and union payload carriers retain their nominal
/// identity and ordered components; the obsolete `values` member is not
/// treated as a components array.
#[trace("FR-106-AC-84")]
#[test]
fn nominal_tuple_and_payload_union_values_read_components_in_order() {
    let tuple = snapshot(
        r#"{"tuple":{"type":"ix://p/Pair","components":[{"integer":"3"},{"boolean":true}]}}"#,
    );
    let RawForm::Tuple(tuple_form) = tuple.form() else {
        panic!("tuple carrier")
    };
    assert_eq!(tuple_form.type_identity(), Some("ix://p/Pair"));
    let values: Vec<_> = tuple_form
        .components()
        .expect("tuple components")
        .iter()
        .map(RawValue::form)
        .collect();
    assert!(matches!(values[0], RawForm::Integer("3")));
    assert!(matches!(values[1], RawForm::Boolean(true)));
    assert_eq!(
        tuple,
        SnapshotValue::tuple(
            "ix://p/Pair",
            vec![SnapshotValue::integer("3"), SnapshotValue::boolean(true)]
        )
    );

    let union = snapshot(
        r#"{"variant":{"type":"ix://p/Holder","case":"Has","components":[{"integer":"3"}]}}"#,
    );
    let RawForm::Variant(variant) = union.form() else {
        panic!("union carrier")
    };
    assert_eq!(variant.case(), Some("Has"));
    assert_eq!(
        variant.components().expect("union components").iter().len(),
        1
    );
    assert_eq!(
        union,
        SnapshotValue::variant_with_components(
            "ix://p/Holder",
            "Has",
            vec![SnapshotValue::integer("3")]
        )
    );

    let wrong_kind = snapshot(r#"{"tuple":{"type":"ix://p/Pair","components":{}}}"#);
    let RawForm::Tuple(tuple) = wrong_kind.form() else {
        panic!("tuple payload")
    };
    assert!(tuple.has_invalid_components());
    let obsolete = read(r#"{"tuple":{"type":"ix://p/Pair","values":[{"integer":"3"}]}}"#)
        .expect("tuple envelope remains available for a typed missing-member refusal");
    let RawForm::Tuple(obsolete) = obsolete.form() else {
        panic!("tuple envelope")
    };
    assert!(obsolete.components().is_none());
    assert!(obsolete.has_extra_member());
}

/// FR-106-AC-84: typed tuple and union admission checks cardinality,
/// nominal identity and envelope defects in the specified order; the
/// nullary union case remains a valid value without `components`.
#[trace("FR-106-AC-84")]
#[test]
fn tuple_and_union_admission_preserves_refusal_order_and_nullary_cases() {
    let (_, _, tuple_type, holder_type) = composite_fixture(true);
    let refusals = [
        (
            r#"{"tuple":{"type":"Pair","components":[{"integer":"1"}]}}"#,
            &tuple_type,
            "invalid-value",
        ),
        (
            r#"{"tuple":{"type":"Pair","components":[{"integer":"1"},{"boolean":true},{"integer":"3"}]}}"#,
            &tuple_type,
            "invalid-value",
        ),
        (
            r#"{"tuple":{"type":"Holder","components":[{"integer":"1"},{"boolean":true}]}}"#,
            &tuple_type,
            "wrong-value-kind",
        ),
        (
            r#"{"tuple":{"type":"Pair","values":[{"integer":"1"},{"boolean":true}]}}"#,
            &tuple_type,
            "missing-member",
        ),
        (
            r#"{"tuple":{"type":"Pair","components":{},"x":1}}"#,
            &tuple_type,
            "unknown-member",
        ),
        (
            r#"{"tuple":{"type":"Holder","components":{}}}"#,
            &tuple_type,
            "wrong-value-kind",
        ),
        (
            r#"{"variant":{"type":"Holder","case":"Has"}}"#,
            &holder_type,
            "missing-member",
        ),
        (
            r#"{"variant":{"type":"Holder","case":"Has","components":{}}}"#,
            &holder_type,
            "wrong-value-kind",
        ),
        (
            r#"{"variant":{"type":"Holder","case":"Has","components":{},"x":1}}"#,
            &holder_type,
            "unknown-member",
        ),
        (
            r#"{"variant":{"type":"Pair","case":"Has","components":{}}}"#,
            &holder_type,
            "wrong-value-kind",
        ),
        (
            r#"{"variant":{"type":"Holder","case":"Has","components":[]}}"#,
            &holder_type,
            "invalid-value",
        ),
        (
            r#"{"variant":{"type":"Holder","case":"Has","components":[{"integer":"1"},{"integer":"2"}]}}"#,
            &holder_type,
            "invalid-value",
        ),
        (
            r#"{"variant":{"type":"Holder","case":"Missing","components":[]}}"#,
            &holder_type,
            "invalid-value",
        ),
        (
            r#"{"variant":{"type":"Holder","case":"Has","components":[{"integer":"1"}],"x":1}}"#,
            &holder_type,
            "unknown-member",
        ),
        (
            r#"{"variant":{"type":"Pair","case":"Has","components":[{"integer":"1"}]}}"#,
            &holder_type,
            "wrong-value-kind",
        ),
        (
            r#"{"variant":{"type":"Holder","case":"Empty","components":{}}}"#,
            &holder_type,
            "unknown-member",
        ),
    ];
    for (raw, value_type, cause) in refusals {
        let record =
            admit_composite(raw, value_type).expect_err("the malformed composite value refuses");
        assert_eq!(record.catalog.cause(), cause, "{raw}");
    }

    let (views, types, _, unsealed_holder_type) = composite_fixture(false);
    let filament_exact::ValueType::Composite(holder_handle) = &unsealed_holder_type else {
        panic!("Holder is a composite type")
    };
    let Some(CompositeShape::Union(members)) = types
        .composite(holder_handle.clone())
        .map(|declared| declared.shape())
    else {
        panic!("Holder is a union")
    };
    assert!(members
        .iter()
        .find(|member| member.identifier() == "Empty")
        .expect("Empty is declared")
        .member()
        .is_none());
    let mut references = References::over(&views, &types, &[]).expect("fixture references admit");
    let empty = admit_form(
        &mut references,
        snapshot(r#"{"variant":{"type":"Holder","case":"Empty"}}"#).form(),
        &unsealed_holder_type,
        None,
    )
    .expect("the declared nullary union member admits without components");
    assert!(matches!(empty, Value::Union(_)));
}

/// A reference inside a record is found by the closure walk.
#[trace("FR-106-AC-15", "FR-359-AC-9")]
#[test]
fn collect_references_walks_into_a_record() {
    let raw = snapshot(
        r#"{"record":{"type":"ix://p/T","fields":{"a":{"reference":{"population":"p","key":"k"}}}}}"#,
    );
    let mut found = Vec::new();
    collect_references(&raw, &mut found);
    assert_eq!(found, [("p".to_owned(), "k".to_owned())]);
}

/// A `Text[min, max; profile]` slot.
fn text_slot(
    min: u64,
    max: u64,
    profile: filament_exact::TextProfile,
) -> filament_exact::ValueType {
    filament_exact::ValueType::Text(
        filament_exact::TextType::new(min, max, profile).expect("the bounds are not empty"),
    )
}

fn title() -> filament_exact::ValueType {
    text_slot(1, 8, filament_exact::TextProfile::Nfc)
}

fn tag() -> filament_exact::ValueType {
    text_slot(0, 4, filament_exact::TextProfile::UnicodeScalars)
}

fn code() -> filament_exact::ValueType {
    text_slot(0, 4, filament_exact::TextProfile::BinaryUtf8)
}

/// The Text object of `text`, admitted into `slot`.
fn admit_text_object(
    text: &str,
    slot: &filament_exact::ValueType,
) -> Result<Value, AdmissionRecord> {
    let object = snapshot(&serde_json::json!({"kind": "text", "text": text}).to_string());
    let RawForm::Native(native) = object.form() else {
        panic!("a native object");
    };
    admit_native(native, slot, &TypeEnvironment::default())
}

/// The retained sequence of an admitted Text value.
fn retained(admitted: Result<Value, AdmissionRecord>) -> String {
    match admitted {
        Ok(Value::Text(text)) => text.retained().to_owned(),
        other => panic!("a Text value, not {other:?}"),
    }
}

/// TC-1038 step 2 (FR-106-AC-33): each text admits into its declared
/// type; under `nfc` U+00E9 and U+0065 U+0301 retain one sequence and
/// sixteen supplied scalars retain eight.
#[trace("TC-1038", "FR-106-AC-33")]
#[test]
fn a_text_object_admits_into_a_text_slot_under_its_profile() {
    for text in ["a", "abcdefgh", "a;b>>>c", "\u{e9}", "\u{0}", "\u{1f600}"] {
        assert_eq!(retained(admit_text_object(text, &title())), text);
    }
    assert_eq!(retained(admit_text_object("e\u{301}", &title())), "\u{e9}");
    assert_eq!(
        retained(admit_text_object(&"e\u{301}".repeat(8), &title())),
        "\u{e9}".repeat(8)
    );
    // Unicode scalars and bytes retain what was supplied.
    assert_eq!(
        retained(admit_text_object(&"\u{e9}".repeat(4), &tag())),
        "\u{e9}".repeat(4)
    );
    assert_eq!(retained(admit_text_object("", &tag())), "");
    for text in ["abcd", "\u{e9}\u{e9}", "\u{1f600}"] {
        assert_eq!(retained(admit_text_object(text, &code())), text);
    }
}

/// TC-1038 step 4 (FR-106-AC-34): each object defect refuses in the
/// payload order, the first defect naming its member.
#[trace("TC-1038", "FR-106-AC-34")]
#[test]
fn a_defective_text_object_refuses_in_the_payload_order() {
    for (object, cause, member) in [
        (r#"{"kind":1}"#, "wrong-value-kind", Some("kind")),
        (r#"{"kind":null}"#, "wrong-value-kind", Some("kind")),
        (r#"{"kind":{}}"#, "wrong-value-kind", Some("kind")),
        (
            r#"{"kind":"Text","text":"x"}"#,
            "invalid-value",
            Some("kind"),
        ),
        (
            r#"{"kind":"TEXT","text":"x"}"#,
            "invalid-value",
            Some("kind"),
        ),
        (
            r#"{"kind":"blob","value":"x"}"#,
            "invalid-value",
            Some("kind"),
        ),
        (
            r#"{"kind":"blob","text":"x"}"#,
            "invalid-value",
            Some("kind"),
        ),
        (r#"{"kind":"text"}"#, "missing-member", Some("text")),
        (
            r#"{"kind":"text","nanoseconds":"0"}"#,
            "missing-member",
            Some("text"),
        ),
        (
            r#"{"kind":"text","text":"Ready","extra":1}"#,
            "unknown-member",
            Some("extra"),
        ),
        (
            r#"{"kind":"text","text":"Ready","nanoseconds":"0"}"#,
            "unknown-member",
            Some("nanoseconds"),
        ),
        (
            r#"{"kind":"text","text":5}"#,
            "wrong-value-kind",
            Some("text"),
        ),
        (
            r#"{"kind":"text","text":null}"#,
            "wrong-value-kind",
            Some("text"),
        ),
        (
            r#"{"kind":"text","text":true}"#,
            "wrong-value-kind",
            Some("text"),
        ),
        (
            r#"{"kind":"text","text":["x"]}"#,
            "wrong-value-kind",
            Some("text"),
        ),
        (
            r#"{"kind":"text","text":{}}"#,
            "wrong-value-kind",
            Some("text"),
        ),
        (
            r#"{"extra":1,"kind":"text","text":5}"#,
            "unknown-member",
            Some("extra"),
        ),
    ] {
        let object_value = snapshot(object);
        let RawForm::Native(native) = object_value.form() else {
            panic!("a native object: {object}");
        };
        let Err(record) = admit_native(native, &title(), &TypeEnvironment::default()) else {
            panic!("a refusal: {object}");
        };
        assert_eq!(
            record.catalog.code(),
            Code::InvalidRuntimeInput.as_str(),
            "{object}"
        );
        assert_eq!(record.catalog.cause(), cause, "{object}");
        assert_eq!(
            record.fields.get("member").map(String::as_str),
            member,
            "{object}"
        );
    }
}

/// TC-1038 step 5 (FR-106-AC-35): a String object in a Text slot and a
/// Text object in any other native slot refuse `wrong-value-kind`
/// naming no member, and a Text object longer than the Text slot's
/// maximum placed in a String slot refuses fit, not length.
#[trace("TC-1038", "FR-106-AC-35")]
#[test]
fn text_and_string_objects_fit_only_their_own_slots() {
    let string_object = snapshot(r#"{"kind":"string","text":"Ready"}"#);
    let RawForm::Native(native) = string_object.form() else {
        panic!("a native object");
    };
    let refusal = admit_native(native, &title(), &TypeEnvironment::default())
        .expect_err("a String fits no Text slot");
    assert_eq!(refusal.catalog.code(), Code::InvalidRuntimeInput.as_str());
    assert_eq!(refusal.catalog.cause(), "wrong-value-kind");
    assert!(!refusal.fields.contains_key("member"));
    for slot in [
        filament_exact::ValueType::String,
        filament_exact::ValueType::Uuid,
        filament_exact::ValueType::Timestamp,
        filament_exact::ValueType::Integer,
    ] {
        for text in ["Ready", "00112233-4455-6677-8899-aabbccddeeff", "aaaaaaaaa"] {
            let refusal = admit_text_object(text, &slot).expect_err("a Text fits no such slot");
            assert_eq!(
                refusal.catalog.cause(),
                "wrong-value-kind",
                "{slot:?} {text}"
            );
            assert!(!refusal.fields.contains_key("member"), "{slot:?} {text}");
        }
    }
    // A defect before type fit still wins: `text` 5 in a UUID slot.
    let broken = snapshot(r#"{"kind":"text","text":5}"#);
    let RawForm::Native(native) = broken.form() else {
        panic!("a native object");
    };
    let refusal = admit_native(
        native,
        &filament_exact::ValueType::Uuid,
        &TypeEnvironment::default(),
    )
    .expect_err("refused");
    assert_eq!(refusal.catalog.cause(), "wrong-value-kind");
    assert_eq!(
        refusal.fields.get("member").map(String::as_str),
        Some("text")
    );
}

/// TC-1038 step 6 (FR-106-AC-36): the length is the profile length of the
/// retained sequence; a text outside the declared bounds refuses
/// `invalid-value` naming `text`, the declared type and the measured
/// length.
#[trace("TC-1038", "FR-106-AC-36")]
#[test]
fn a_text_outside_its_declared_length_refuses_with_the_measured_length() {
    let long = "a".repeat(65_536);
    let pairs = |count: usize| "e\u{301}".repeat(count);
    for (text, slot, expected, measured) in [
        ("", title(), "Text[1, 8; nfc]", 0),
        ("abcdefghi", title(), "Text[1, 8; nfc]", 9),
        (pairs(9).as_str(), title(), "Text[1, 8; nfc]", 9),
        (long.as_str(), title(), "Text[1, 8; nfc]", 65_536),
        ("abcde", tag(), "Text[0, 4; unicode-scalars]", 5),
        (pairs(3).as_str(), tag(), "Text[0, 4; unicode-scalars]", 6),
        ("\u{e9}\u{e9}\u{e9}", code(), "Text[0, 4; binary-utf8]", 6),
        ("\u{1f600}\u{1f600}", code(), "Text[0, 4; binary-utf8]", 8),
    ] {
        let refusal = admit_text_object(text, &slot).expect_err("outside the bounds");
        assert_eq!(refusal.catalog.code(), Code::InvalidRuntimeInput.as_str());
        assert_eq!(refusal.catalog.cause(), "invalid-value");
        let field = |name: &str| refusal.fields.get(name).map(String::as_str);
        assert_eq!(field("member"), Some("text"));
        assert_eq!(field("expected"), Some(expected));
        assert_eq!(field("actual"), Some(measured.to_string().as_str()));
    }
}

/// `Rational[-10, 10; 1, 12]`, the declared domain of FR-106-AC-55 and
/// FR-106-AC-56 (a domain package cannot declare it, so the slot is built
/// directly).
fn rational_slot() -> filament_exact::ValueType {
    let interval = |low: i64, high: i64| {
        filament_exact::IntegerInterval::new(Integer::from(low), Integer::from(high))
            .expect("a non-empty interval")
    };
    filament_exact::ValueType::Rational(
        filament_exact::RationalDomain::new(interval(-10, 10), interval(1, 12))
            .expect("the denominators are at least one"),
    )
}

/// The object `object` admitted into `slot` with no declared unit.
fn admit_object(object: &str, slot: &filament_exact::ValueType) -> Result<Value, AdmissionRecord> {
    let value = snapshot(object);
    let RawForm::Native(native) = value.form() else {
        panic!("a native object: {object}");
    };
    admit_native(native, slot, &TypeEnvironment::default())
}

/// The Rational object `numerator` / `denominator`.
fn rational_object(numerator: &str, denominator: &str) -> String {
    serde_json::json!({"kind": "rational", "numerator": numerator, "denominator": denominator})
        .to_string()
}

fn rational_of(numerator: i64, denominator: i64) -> filament_exact::Rational {
    filament_exact::Rational::new(Integer::from(numerator), Integer::from(denominator))
        .expect("a nonzero denominator")
}

/// Part of FR-106-AC-55 (TC-1171): a Rational object admits as its
/// normalized value (`2`/`4` as `1`/`2`, `-1`/`-2` as `1`/`2`, `0`/`-7`
/// as `0`/`1`), and the boundary values `-10`/`1` and `10`/`1` admit.
#[trace("TC-1171")]
#[test]
fn a_rational_object_admits_as_its_normalized_value() {
    for (numerator, denominator, expected) in [
        ("2", "4", rational_of(1, 2)),
        ("-1", "-2", rational_of(1, 2)),
        ("0", "-7", rational_of(0, 1)),
        ("-10", "1", rational_of(-10, 1)),
        ("10", "1", rational_of(10, 1)),
    ] {
        let admitted = admit_object(&rational_object(numerator, denominator), &rational_slot());
        let Ok(Value::Rational(value)) = &admitted else {
            panic!("{numerator}/{denominator}: a Rational, not {admitted:?}");
        };
        assert_eq!(value, &expected, "{numerator}/{denominator}");
    }
}

/// Part of FR-106-AC-56 (TC-1171): a Rational outside the declared domain
/// refuses `invalid-value` naming the declared type (`expected`) and the
/// normalized pair (`actual`); `22`/`2` normalizes to `11`/`1` first.
#[trace("TC-1171")]
#[test]
fn a_rational_outside_its_domain_refuses_with_the_normalized_pair() {
    for (numerator, denominator, actual) in [
        ("11", "1", "11/1"),
        ("22", "2", "11/1"),
        ("1", "13", "1/13"),
    ] {
        let refusal = admit_object(&rational_object(numerator, denominator), &rational_slot())
            .expect_err("outside the domain");
        assert_eq!(refusal.catalog.code(), Code::InvalidRuntimeInput.as_str());
        assert_eq!(refusal.catalog.cause(), "invalid-value");
        let field = |name: &str| refusal.fields.get(name).map(String::as_str);
        assert_eq!(field("expected"), Some("Rational[-10, 10; 1, 12]"));
        assert_eq!(field("actual"), Some(actual), "{numerator}/{denominator}");
    }
}

/// Part of FR-106-AC-56 (TC-1171): each defective Rational object
/// refuses with its cause naming the defective member: a zero
/// denominator or a noncanonical integer spelling `invalid-value`, a
/// numeric denominator `wrong-value-kind`, a missing denominator
/// `missing-member`, an added `unit` `unknown-member` and a `kind`
/// spelled `Rational` `invalid-value`.
#[trace("TC-1171")]
#[test]
fn a_defective_rational_object_refuses_naming_its_member() {
    for (object, cause, member) in [
        (
            r#"{"kind":"rational","numerator":"1","denominator":"0"}"#,
            "invalid-value",
            "denominator",
        ),
        (
            r#"{"kind":"rational","numerator":"0","denominator":"0"}"#,
            "invalid-value",
            "denominator",
        ),
        (
            r#"{"kind":"rational","numerator":"01","denominator":"2"}"#,
            "invalid-value",
            "numerator",
        ),
        (
            r#"{"kind":"rational","numerator":"+1","denominator":"2"}"#,
            "invalid-value",
            "numerator",
        ),
        (
            r#"{"kind":"rational","numerator":"-0","denominator":"2"}"#,
            "invalid-value",
            "numerator",
        ),
        (
            r#"{"kind":"rational","numerator":"1","denominator":2}"#,
            "wrong-value-kind",
            "denominator",
        ),
        (
            r#"{"kind":"rational","numerator":"1"}"#,
            "missing-member",
            "denominator",
        ),
        (
            r#"{"kind":"rational","numerator":"1","denominator":"2","unit":"s"}"#,
            "unknown-member",
            "unit",
        ),
        (
            r#"{"kind":"Rational","numerator":"1","denominator":"2"}"#,
            "invalid-value",
            "kind",
        ),
    ] {
        let refusal = admit_object(object, &rational_slot()).expect_err(object);
        assert_eq!(
            refusal.catalog.code(),
            Code::InvalidRuntimeInput.as_str(),
            "{object}"
        );
        assert_eq!(refusal.catalog.cause(), cause, "{object}");
        assert_eq!(
            refusal.fields.get("member").map(String::as_str),
            Some(member),
            "{object}"
        );
    }
}

/// Part of FR-106-AC-56 and FR-106-AC-59 (TC-1171): a Decimal or a
/// Quantity object in a Rational slot, a Rational object in a Float64
/// slot and a Rational object in a Quantity slot each refuse
/// `wrong-value-kind`.
#[trace("TC-1171")]
#[test]
fn a_rational_fits_only_a_rational_slot() {
    let float64 = filament_exact::ValueType::Float(filament_exact::FloatType::new(
        filament_exact::IeeeWidth::Binary64,
        filament_exact::RoundingMode::Exact,
    ));
    let quantity =
        filament_exact::ValueType::Quantity(filament_exact::UnitId::compound(Vec::new()));
    let decimal = r#"{"kind":"decimal","coefficient":"5","scale":"1"}"#;
    let in_quantity = r#"{"kind":"quantity","unit":"s","magnitude":{"kind":"rational","numerator":"1","denominator":"2"}}"#;
    let rational = rational_object("1", "2");
    for (object, slot, place) in [
        (decimal, rational_slot(), "Decimal in Rational"),
        (in_quantity, rational_slot(), "Quantity in Rational"),
        (rational.as_str(), float64, "Rational in Float64"),
        (rational.as_str(), quantity, "Rational in Quantity"),
    ] {
        let refusal = admit_object(object, &slot).expect_err(place);
        assert_eq!(
            refusal.catalog.code(),
            Code::InvalidRuntimeInput.as_str(),
            "{place}"
        );
        assert_eq!(refusal.catalog.cause(), "wrong-value-kind", "{place}");
    }
}

/// Check 6.2 and 6.12 refuse a set, bag or ordered set of a population
/// (no model document declares one, so the predicate is tested directly):
/// through an option or a nested collection too, and never a sequence or
/// a collection of values.
#[test]
fn a_collection_of_a_population_is_refused_by_kind_and_depth() {
    use filament_exact::{CollectionType, ValueType};
    let of = |kind: CollectionKind, element: ValueType| {
        ValueType::collection(CollectionType::new(kind, element, None))
    };
    let population = || ValueType::Population(Some(3));
    for kind in [
        CollectionKind::Set,
        CollectionKind::Bag,
        CollectionKind::OrderedSet,
    ] {
        assert!(
            is_population_collection(&of(kind, population())),
            "{kind:?}"
        );
        assert!(
            is_population_collection(&of(
                kind,
                ValueType::Option(std::sync::Arc::new(population()))
            )),
            "{kind:?} of an option"
        );
        assert!(
            is_population_collection(&of(kind, of(CollectionKind::Sequence, population()))),
            "{kind:?} of a sequence"
        );
        assert!(!is_population_collection(&of(kind, ValueType::Boolean)));
    }
    assert!(!is_population_collection(&of(
        CollectionKind::Sequence,
        population()
    )));
    assert!(!is_population_collection(&population()));
}
