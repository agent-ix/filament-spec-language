// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical normalization order, bounded prior-body oracle and deep native boundary.

use super::*;
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use ix_trace_rs::trace;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc, Mutex,
};

fn convert(
    forms: &Forms<'_>,
    form: &Json,
    ty: &ValueType,
    limit: u64,
    cancelled: bool,
    prior: bool,
) -> (Result<Json, String>, u64, usize) {
    let polls = Arc::new(AtomicUsize::new(0));
    let observed = polls.clone();
    let cancel = Cancel::observing(move || {
        observed.fetch_add(1, Ordering::Relaxed);
    });
    let run = Mutex::new(
        SuppliedRun::new(
            SuppliedLimits::default().with_conversion_work_units(limit),
            cancel.clone(),
        )
        .unwrap(),
    );
    if cancelled {
        cancel.cancel(CancelCause::Requested);
    }
    let mut position = Position {
        argument: 3,
        next: 0,
        run: &run,
    };
    let result = if prior {
        forms.oracle_canonical_input(form, ty, &mut Path::new(), &mut position)
    } else {
        forms.canonical_input(form, ty, &mut Path::new(), &mut position)
    };
    let spent = run.lock().unwrap().conversion_spent();
    (
        result.map_err(|stop| format!("{stop:?}")),
        spent,
        polls.load(Ordering::Relaxed),
    )
}

#[test]
#[trace("FR-650-AC-11", "FR-650-AC-13", "FR-650-AC-20")]
fn canonical_mixed_conversion_matches_prior_output_errors_charges_and_polls() {
    let (types, cases) = super::super::read_stack_tests::fixtures();
    let forms = Forms::new(&types, &[]);
    for (ty, native, canonical) in cases {
        let expected = convert(&forms, &canonical, &ty, u64::MAX, false, true);
        let actual = convert(&forms, &canonical, &ty, u64::MAX, false, false);
        assert_eq!(actual, expected);
        assert_eq!(actual.0.as_ref().unwrap(), &native);
        let value = forms
            .read_canonical(
                &canonical,
                &ty,
                3,
                &Mutex::new(SuppliedRun::new(SuppliedLimits::default(), Cancel::new()).unwrap()),
            )
            .unwrap();
        assert_eq!(value, forms.read(&native, &ty).unwrap());
        // Every charge boundary is an independent first-refusal oracle.
        for limit in 0..=expected.1 {
            assert_eq!(
                convert(&forms, &canonical, &ty, limit, false, false),
                convert(&forms, &canonical, &ty, limit, false, true),
                "limit {limit}"
            );
        }
        assert_eq!(
            convert(&forms, &canonical, &ty, u64::MAX, true, false),
            convert(&forms, &canonical, &ty, u64::MAX, true, true)
        );
        let mut invalid = canonical.clone();
        invalid
            .as_object_mut()
            .unwrap()
            .insert("extra".to_owned(), Json::Bool(true));
        assert_eq!(
            convert(&forms, &invalid, &ty, u64::MAX, false, false),
            convert(&forms, &invalid, &ty, u64::MAX, false, true)
        );
    }
}

#[test]
#[trace("FR-650-AC-11", "FR-650-AC-20")]
fn canonical_map_stops_before_later_entry_validation_and_disposes_completed_children() {
    let types = TypeEnvironment::new([], []).unwrap();
    let forms = Forms::new(&types, &[]);
    let ty = ValueType::Map(Arc::new(
        MapType::new(
            ValueType::String,
            ValueType::option(ValueType::Integer),
            None,
        )
        .unwrap(),
    ));
    for entries in [
        json!([{"key":{"type":"integer","value":"1"},"value":null},{"extra":true}]),
        json!([{"key":{"type":"string","value":"a"},"value":{"type":"option","value":{"type":"integer","value":"2"}}},{"extra":true}]),
        json!([{"key":{"type":"string","value":"a"},"value":{"type":"option","value":null}},{"key":{"type":"string","value":"a"},"value":{"type":"option","value":null}}]),
    ] {
        let form = json!({"type":"map","entries":entries});
        let expected = convert(&forms, &form, &ty, u64::MAX, false, true);
        assert_eq!(
            convert(&forms, &form, &ty, u64::MAX, false, false),
            expected
        );
        for limit in 0..=expected.1 {
            assert_eq!(
                convert(&forms, &form, &ty, limit, false, false),
                convert(&forms, &form, &ty, limit, false, true)
            );
        }
    }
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
            let types = TypeEnvironment::new([], []).unwrap();
            let forms = Forms::new(&types, &[]);
            let mut ty = ValueType::Boolean;
            let mut native = ConvertedJson(single("boolean", Json::Bool(true)));
            let mut canonical = ConvertedJson(pair([
                ("type", Json::String("boolean".into())),
                ("value", Json::Bool(true)),
            ]));
            for level in 0..100_000 {
                match level % 3 {
                    0 => {
                        ty = ValueType::option(ty);
                        native.0 = single("present", native.take());
                        canonical.0 = pair([
                            ("type", Json::String("option".into())),
                            ("value", canonical.take()),
                        ]);
                    }
                    1 => {
                        ty = ValueType::Collection(Arc::new(CollectionType::new(
                            CollectionKind::Sequence,
                            ty,
                            None,
                        )));
                        native.0 = single("sequence", Json::Array(vec![native.take()]));
                        canonical.0 = pair([
                            ("type", Json::String("sequence".into())),
                            ("elements", Json::Array(vec![canonical.take()])),
                        ]);
                    }
                    _ => {
                        ty = ValueType::Map(Arc::new(
                            MapType::new(ValueType::String, ty, None).unwrap(),
                        ));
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
            let run = Mutex::new(
                SuppliedRun::new(
                    SuppliedLimits::default().with_conversion_work_units(u64::MAX),
                    Cancel::new(),
                )
                .unwrap(),
            );
            let read_canonical = forms.read_canonical(&canonical.0, &ty, 0, &run).unwrap();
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
            let changed = forms.read_canonical(&canonical.0, &ty, 0, &run).unwrap();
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
            let Err(ReadStop::Defect(error)) = forms.read_canonical(&canonical.0, &ty, 0, &run)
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
