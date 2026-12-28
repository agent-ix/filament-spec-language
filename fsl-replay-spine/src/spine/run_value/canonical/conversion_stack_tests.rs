// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical normalization order, bounded prior-body oracle and deep native boundary.

use super::*;
use filament_exact::{Bounds, Cancel, CancelCause, StorageBudget, StorageClass};
use ix_trace_rs::trace;

#[test]
#[trace("FR-1059-AC-4")]
fn native_result_uses_the_checked_canonical_value_reader() {
    use fsl_replay_base::reference_budget::ReferenceResources;
    use fsl_replay_base::reference_codec::with_admitted_json_member;

    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let types = TypeEnvironment::default();
    let forms = Forms::new(&types, &[], &exec);
    let resources = ReferenceResources::new(exec.bounds(), exec.storage().budget());
    let read = |bytes: &[u8]| {
        let document = filament_canonical::read(bytes, bytes.len() as u64).unwrap();
        with_admitted_json_member(document.root(), resources, |member| {
            forms.read_canonical(member, &ValueType::Boolean)
        })
        .unwrap()
    };
    assert!(matches!(
        read(br#"{"type":"boolean","value":true}"#),
        Ok(Value::Boolean(true))
    ));
    assert!(matches!(read(b"true"), Err(ReadStop::Defect(_))));
    assert!(matches!(
        read(br#"{"type":"integer","value":"1"}"#),
        Err(ReadStop::Defect(_))
    ));
}

fn kind_error(
    forms: &Forms<'_>,
    form: &Json,
    ty: &ValueType,
    prior: bool,
) -> (Code, &'static str, String) {
    let result = if prior {
        let normalized = ConvertedJson(
            forms
                .oracle_canonical_input(
                    form,
                    ty,
                    &mut Path::new(),
                    &mut Conversion::new(forms.exec).unwrap(),
                )
                .expect("bounded prior normalization reaches native validation"),
        );
        forms
            .oracle_read_at(&normalized.0, ty, &mut Path::new())
            .map_err(|stop| match stop {
                ReadStop::Defect(mut defect) => {
                    defect.path = canonical_pointer(form, &normalized.0, &defect.path);
                    ReadStop::Defect(defect)
                }
                other => other,
            })
            .map(|value| (value, Json::Null))
    } else {
        forms.read_canonical_with_form(form, ty)
    };
    match result {
        Err(ReadStop::Defect(defect)) => (defect.code, defect.cause, defect.path),
        Err(other) => panic!("expected the typed malformed-member defect: {other:?}"),
        Ok((_, form)) => {
            fsl_foundation::node_wire::discard_node_json(form);
            panic!("malformed scalar member was admitted");
        }
    }
}

#[test]
#[trace("FR-650-AC-3", "FR-650-AC-10")]
fn malformed_deep_enum_and_quantity_members_keep_delayed_kind_refusals() {
    std::thread::Builder::new().stack_size(512 * 1024).spawn(|| {
        let bounds = crate::route::test_bounds();
        let storage = StorageBudget::new(StorageClass::Builder, crate::route::DEFAULT_BUILDER_BYTES);
        let packages = fsl_model_intake::package_input(
            std::iter::empty::<&[u8]>(),
            &bounds,
            &storage,
        )
        .unwrap();
        let compiled = crate::spine::compose(
            fsl_foundation::SourceIdentity::new("test", "malformed-native-members"), "members.native",
            b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nenum Color { RED, GREEN }\ndimension Time;\nunit s : Time = rational(1, 1);\nfunction color using v(c: Color): Color pure { c }\nfunction amount using v(q: Quantity<s>): Quantity<s> pure { q }\n",
            &packages, &crate::spine::DependencyInput::default(), crate::spine::SpineLimits::default(),
        ).expect("the actual enum and unit declarations check");
        let scope = compiled.package.checker_record().scope();
        let bounds = crate::route::test_bounds();
        let exec = crate::route::route_exec(&bounds);
        let forms = Forms::new(scope.types(), compiled.package.checked().scope().enums(), &exec).in_world(compiled.package.checked().package_name(), None);
        let shape = scope.enums()[0].shape();
        let owner = shape.variants().next().expect("enum has members").owner().clone();
        let name = declaration_form(&owner).expect("enum declaration has a canonical name");
        let enum_ty = ValueType::Enum(shape);
        let shallow = pair([("type", Json::String("enum".into())), ("name", name.clone()), ("member", Json::Bool(false))]);
        let expected = kind_error(&forms, &shallow, &enum_ty, true);
        let mut raw = Json::Bool(false);
        for _ in 0..100_000 { raw = Json::Array(vec![raw]); }
        let deep = ConvertedJson(pair([("type", Json::String("enum".into())), ("name", name), ("member", raw)]));
        assert_eq!(kind_error(&forms, &deep.0, &enum_ty, false), expected);

        let unit = forms
            .unit_named("s", &Path::new())
            .expect("unit lookup succeeds")
            .expect("declared source unit resolves");
        let unit_text = crate::id_text::unit_text(
            &unit,
            &fsl_foundation::identity_text::WireLimits::new(&bounds, &storage),
        )
        .expect("unit spelling succeeds")
        .expect("unit has a canonical form");
        let quantity_ty = ValueType::Quantity(unit);
        for member in ["numerator", "denominator"] {
            let mut shallow = pair([("type", Json::String("rational".into())), ("unit", Json::String(unit_text.clone())), ("numerator", Json::String("1".into())), ("denominator", Json::String("1".into()))]);
            shallow[member] = Json::Bool(false);
            let expected = kind_error(&forms, &shallow, &quantity_ty, true);
            let mut raw = Json::Bool(false);
            for _ in 0..100_000 { raw = Json::Array(vec![raw]); }
            let mut deep = ConvertedJson(shallow);
            deep.0[member] = raw;
            assert_eq!(kind_error(&forms, &deep.0, &quantity_ty, false), expected);
        }
    }).expect("small-stack worker starts").join().expect("native normalization refuses and releases malformed deep members");
}

fn convert(
    forms: &Forms<'_>,
    form: &Json,
    ty: &ValueType,
    cancelled: bool,
    prior: bool,
) -> Result<Json, String> {
    let cancel = Cancel::new();
    if cancelled {
        cancel.cancel(CancelCause::Requested);
    }
    let bounds = Bounds::new(crate::route::test_limits(), cancel);
    let exec = crate::route::route_exec(&bounds);
    let conversion_exec = if cancelled { &exec } else { forms.exec };
    let result = Conversion::new(conversion_exec).and_then(|mut conversion| {
        if prior {
            forms.oracle_canonical_input(form, ty, &mut Path::new(), &mut conversion)
        } else {
            forms.canonical_input(form, ty, &mut Path::new(), &mut conversion)
        }
    });
    if cancelled {
        assert!(
            matches!(
                &result,
                Err(ReadStop::Refusal(refusal))
                    if matches!(
                        refusal.as_ref(),
                        super::super::super::RunRefusal::Cancelled(CancelCause::Requested)
                    )
            ),
            "conversion must report the caller cancellation: {result:?}"
        );
    }
    result.map_err(|stop| format!("{stop:?}"))
}

#[test]
#[trace("FR-650-AC-11", "FR-650-AC-13", "FR-650-AC-20")]
fn canonical_mixed_conversion_matches_prior_output_errors_and_polls() {
    let (types, cases) = super::super::read_stack_tests::fixtures();
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let forms = Forms::new(&types, &[], &exec);
    for (ty, native, canonical) in cases {
        let expected = convert(&forms, &canonical, &ty, false, true);
        let actual = convert(&forms, &canonical, &ty, false, false);
        assert_eq!(actual, expected);
        assert_eq!(actual.as_ref().unwrap(), &native);
        let value = forms.read_canonical(&canonical, &ty).unwrap();
        let prior = forms.read(&native, &ty).unwrap();
        let bounds = crate::route::test_bounds();
        let storage =
            StorageBudget::new(StorageClass::Builder, crate::route::DEFAULT_BUILDER_BYTES);
        assert!(matches!(
            types.admits(&ty, &value, &bounds, &storage),
            Ok(true)
        ));
        assert!(matches!(
            types.admits(&ty, &prior, &bounds, &storage),
            Ok(true)
        ));
        assert_eq!(forms.write(&value).unwrap(), forms.write(&prior).unwrap());
        assert_eq!(
            convert(&forms, &canonical, &ty, true, false),
            convert(&forms, &canonical, &ty, true, true)
        );
        let mut invalid = canonical.clone();
        invalid
            .as_object_mut()
            .unwrap()
            .insert("extra".to_owned(), Json::Bool(true));
        assert_eq!(
            convert(&forms, &invalid, &ty, false, false),
            convert(&forms, &invalid, &ty, false, true)
        );
    }
}

#[test]
#[trace("FR-650-AC-11", "FR-650-AC-20")]
fn canonical_map_stops_before_later_entry_validation_and_disposes_completed_children() {
    let bounds = crate::route::test_bounds();
    let storage = StorageBudget::new(StorageClass::Builder, crate::route::DEFAULT_BUILDER_BYTES);
    let types = TypeEnvironment::bounded(
        [],
        [],
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        &bounds,
        &storage,
    )
    .unwrap();
    let exec = crate::route::route_exec(&bounds);
    let forms = Forms::new(&types, &[], &exec);
    let ty = ValueType::map(
        MapType::new(
            ValueType::String,
            ValueType::option(ValueType::Integer, &bounds, &storage)
                .expect("option descriptor is admitted"),
            None,
        )
        .unwrap(),
        &bounds,
        &storage,
    )
    .expect("map descriptor is admitted");
    for entries in [
        json!([{"key":{"type":"integer","value":"1"},"value":null},{"extra":true}]),
        json!([{"key":{"type":"string","value":"a"},"value":{"type":"option","value":{"type":"integer","value":"2"}}},{"extra":true}]),
        json!([{"key":{"type":"string","value":"a"},"value":{"type":"option","value":null}},{"key":{"type":"string","value":"a"},"value":{"type":"option","value":null}}]),
    ] {
        let form = json!({"type":"map","entries":entries});
        let expected = convert(&forms, &form, &ty, false, true);
        assert_eq!(convert(&forms, &form, &ty, false, false), expected);
    }
}

#[test]
#[trace("FR-650-AC-11", "FR-650-AC-20")]
fn record_children_refuse_before_later_field_descriptors_are_validated() {
    let (types, cases) = super::super::read_stack_tests::fixtures();
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let forms = Forms::new(&types, &[], &exec);
    let (ty, _, mut form) = cases.into_iter().next().expect("record fixture");
    form["fields"][0]["value"]["elements"][0] = json!({"type":"boolean","value":true});
    form["fields"][1]["name"] = Json::Bool(false);
    let expected = convert(&forms, &form, &ty, false, true);
    assert!(expected.is_err(), "the first child's kind is invalid");
    assert_eq!(convert(&forms, &form, &ty, false, false), expected);
    form["fields"][0]["value"]["elements"][0] = json!({"type":"integer","value":"7"});
    let expected = convert(&forms, &form, &ty, false, true);
    assert!(expected.is_err(), "the later field descriptor is invalid");
    assert_eq!(convert(&forms, &form, &ty, false, false), expected);
}

#[test]
#[trace("FR-650-AC-11", "FR-650-AC-13")]
fn a_later_map_refusal_releases_actual_completed_deep_conversion_children() {
    std::thread::Builder::new().stack_size(512 * 1024).spawn(|| {
        let bounds = crate::route::test_bounds();
        let storage = StorageBudget::new(StorageClass::Builder, crate::route::DEFAULT_BUILDER_BYTES);
        let types = TypeEnvironment::bounded(
            [],
            [],
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            &bounds,
            &storage,
        )
        .unwrap();
        let exec = crate::route::route_exec(&bounds);
        let forms = Forms::new(&types, &[], &exec);
        let map_type = |value| {
            ValueType::map(
                MapType::new(ValueType::String, value, None).unwrap(),
                &bounds,
                &storage,
            )
            .expect("map descriptor is admitted")
        };
        let shallow_type = map_type(ValueType::Boolean);
        let native_shallow = json!({"map":[{"key":{"kind":"string","text":"a"},"value":{"boolean":true}},{"extra":true}]});
        let canonical_shallow = json!({"type":"map","entries":[{"key":{"type":"string","value":"a"},"value":{"type":"boolean","value":true}},{"extra":true}]});
        let expected_native = forms.oracle_read_at(&native_shallow, &shallow_type, &mut Path::new())
            .expect_err("the later native entry is malformed");
        let expected_canonical = convert(&forms, &canonical_shallow, &shallow_type, false, true)
            .expect_err("the later canonical entry is malformed");
        let mut ty = ValueType::Boolean;
        let mut native = ConvertedJson(single("boolean", Json::Bool(true)));
        let mut canonical = ConvertedJson(pair([("type", Json::String("boolean".into())), ("value", Json::Bool(true))]));
        for _ in 0..100_000 {
            ty = ValueType::option(ty, &bounds, &storage).expect("option descriptor is admitted");
            native.0 = single("present", native.take());
            canonical.0 = pair([("type", Json::String("option".into())), ("value", canonical.take())]);
        }
        let ty = map_type(ty);
        let mut native_parent = ConvertedJson(native_shallow);
        native_parent.0["map"][0]["value"] = native.take();
        let actual = forms.read(&native_parent.0, &ty).expect_err("later native entry refuses after the completed child");
        assert_eq!(format!("{actual:?}"), format!("{expected_native:?}"));
        let mut canonical_parent = ConvertedJson(canonical_shallow);
        canonical_parent.0["entries"][0]["value"] = canonical.take();
        let actual = match convert(&forms, &canonical_parent.0, &ty, false, false) {
            Err(error) => error,
            Ok(value) => {
                fsl_foundation::node_wire::discard_node_json(value);
                panic!("later canonical entry must refuse after the completed child");
            }
        };
        assert_eq!(actual, expected_canonical);
    }).expect("small-stack worker starts").join().expect("pending deep owners release normally on the later refusal");
}

fn deepest_boolean(value: &Value) -> bool {
    let mut value = value;
    let mut depth = 0;
    loop {
        value = match value {
            Value::Option(option) => option.payload().unwrap(),
            Value::Collection(collection) => &collection.elements()[0],
            Value::Map(map) => &map.entries()[0].1,
            Value::Boolean(leaf) => {
                assert_eq!(depth, 100_000);
                return *leaf;
            }
            _ => panic!("the independently constructed type has only one child"),
        };
        depth += 1;
    }
}

/// This is the actual typed native conversion boundary used by call.rs. It
/// does not qualify request parsing, source-type reachability or raw Json Drop.
#[test]
#[trace("FR-650-AC-13")]
fn deep_mixed_native_and_canonical_reads_and_refusals_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let bounds = crate::route::test_bounds();
            let storage =
                StorageBudget::new(StorageClass::Builder, crate::route::DEFAULT_BUILDER_BYTES);
            let types = TypeEnvironment::bounded(
                [],
                [],
                filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
                &bounds,
                &storage,
            )
            .unwrap();
            let exec = crate::route::route_exec(&bounds);
            let forms = Forms::new(&types, &[], &exec);
            let mut ty = ValueType::Boolean;
            let mut native = ConvertedJson(single("boolean", Json::Bool(true)));
            let mut canonical = ConvertedJson(pair([
                ("type", Json::String("boolean".into())),
                ("value", Json::Bool(true)),
            ]));
            for level in 0..100_000 {
                match level % 3 {
                    0 => {
                        ty = ValueType::option(ty, &bounds, &storage)
                            .expect("option descriptor is admitted");
                        native.0 = single("present", native.take());
                        canonical.0 = pair([
                            ("type", Json::String("option".into())),
                            ("value", canonical.take()),
                        ]);
                    }
                    1 => {
                        ty = ValueType::collection(
                            CollectionType::new(CollectionKind::Sequence, ty, None),
                            &bounds,
                            &storage,
                        )
                        .expect("collection descriptor is admitted");
                        native.0 = single("sequence", Json::Array(vec![native.take()]));
                        canonical.0 = pair([
                            ("type", Json::String("sequence".into())),
                            ("elements", Json::Array(vec![canonical.take()])),
                        ]);
                    }
                    _ => {
                        ty = ValueType::map(
                            MapType::new(ValueType::String, ty, None).unwrap(),
                            &bounds,
                            &storage,
                        )
                        .expect("map descriptor is admitted");
                        native.0 = single(
                            "map",
                            Json::Array(vec![pair([
                                (
                                    "key",
                                    pair([
                                        ("kind", Json::String("string".into())),
                                        ("text", Json::String("k".into())),
                                    ]),
                                ),
                                ("value", native.take()),
                            ])]),
                        );
                        canonical.0 = pair([
                            ("type", Json::String("map".into())),
                            (
                                "entries",
                                Json::Array(vec![pair([
                                    (
                                        "key",
                                        pair([
                                            ("type", Json::String("string".into())),
                                            ("value", Json::String("k".into())),
                                        ]),
                                    ),
                                    ("value", canonical.take()),
                                ])]),
                            ),
                        ]);
                    }
                }
            }
            let read = forms.read(&native.0, &ty).unwrap();
            assert!(deepest_boolean(&read));
            let read_canonical = forms.read_canonical(&canonical.0, &ty).unwrap();
            assert!(deepest_boolean(&read_canonical));
            // Change only the deepest value. Both paths must descend all levels.
            let mut current = &mut canonical.0;
            for _ in 0..100_000 {
                current = match current["type"].as_str().unwrap() {
                    "option" => &mut current["value"],
                    "sequence" => &mut current["elements"][0],
                    "map" => &mut current["entries"][0]["value"],
                    _ => unreachable!(),
                };
            }
            current["value"] = Json::Bool(false);
            let changed = forms.read_canonical(&canonical.0, &ty).unwrap();
            assert!(!deepest_boolean(&changed));
            current = &mut canonical.0;
            for _ in 0..100_000 {
                current = match current["type"].as_str().unwrap() {
                    "option" => &mut current["value"],
                    "sequence" => &mut current["elements"][0],
                    "map" => &mut current["entries"][0]["value"],
                    _ => unreachable!(),
                };
            }
            current["value"] = Json::String("wrong".into());
            let Err(ReadStop::Defect(error)) = forms.read_canonical(&canonical.0, &ty)
            else {
                panic!("the deepest Boolean must refuse");
            };
            assert!(error.path.ends_with("/value"));
            assert_eq!(error.cause, "wrong-value-kind");
            // Inputs, completed Values and pending conversion outputs release
            // normally through their established iterative ownership adapters.
        })
        .unwrap()
        .join()
        .unwrap();
}
