// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public bounded corpus leaf controls at the original mapping owner.
use super::*;
use filament_exact::CancelCause;
use ix_trace_rs::trace;

fn graph() -> fsl_replay::WireGraph {
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    fsl_replay::WireGraph::new([], fixture.bounds(), fixture.storage()).unwrap()
}
fn witness(raw: &[u8], limit: usize) -> Result<WitnessValue, ReplayLeafReadError> {
    read_corpus_witness_value(
        raw,
        "/assignments/2/value",
        &graph(),
        ReplayLimits {
            input_bytes: limit as u64,
        },
        &Cancel::new(),
    )
}

fn exact_integer_text(value: &filament_exact::Integer) -> String {
    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        &cancel,
    );
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    crate::bounded::integer_text(value, exec.bounds(), exec.storage().budget())
        .expect("fixture integer fits the route defaults")
        .as_str()
        .to_owned()
}

#[trace("FR-862-AC-10")]
#[test]
fn corpus_leaf_raw_exact_and_one_short_are_typed_before_parse() {
    let raw = br#"{"kind":"boolean","value":true}"#;
    assert!(matches!(
        witness(raw, raw.len()).unwrap(),
        WitnessValue::Boolean(true)
    ));
    assert!(
        matches!(witness(raw, raw.len()-1), Err(ReplayLeafReadError::Bound { bound: BoundExceeded { actual, .. }, .. }) if actual == raw.len() as u128)
    );
    let malformed = b"invalid";
    assert!(matches!(
        witness(malformed, malformed.len() - 1),
        Err(ReplayLeafReadError::Bound { .. })
    ));
    let token = Cancel::new();
    token.cancel(CancelCause::Requested);
    assert!(
        matches!(read_corpus_witness_value(raw, "exact/~caller", &graph(), ReplayLimits::default(), &token),
        Err(ReplayLeafReadError::Stopped { ref pointer, stop: filament_exact::Stop::Cancelled { cause: CancelCause::Requested } }) if pointer == "exact/~caller")
    );
}

#[trace("FR-862-AC-11")]
#[test]
fn corpus_complex_converted_bytes_are_larger_than_raw_and_exactly_bounded() {
    let raw = br#"{"kind":"option","value":{"kind":"float32","bits":"0"}}"#;
    let value = fsl_foundation::unique_json::read(raw).unwrap();
    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        &cancel,
    );
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let (converted, _) = witness_json(
        &value,
        "",
        &graph(),
        WitnessForm::Option,
        &LeafRead {
            limits: ReplayLimits::default(),
            bounds: exec.bounds(),
            storage: exec.storage().budget(),
        },
    )
    .unwrap();
    let bytes =
        filament_canonical::to_vec(&*converted, filament_canonical::Limits::new(1024)).unwrap();
    assert!(
        bytes.len() > raw.len(),
        "converted native admission is independently exercised"
    );
    assert!(witness(raw, bytes.len()).is_ok());
    assert!(
        matches!(witness(raw, bytes.len()-1), Err(ReplayLeafReadError::Bound { bound, .. }) if bound.bound == (bytes.len()-1) as u64 && bound.actual > u128::from(bound.bound))
    );
}

#[trace("FR-862-AC-12")]
#[test]
fn corpus_nested_task_cancellation_returns_no_partial_value() {
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let mut value = json!({"kind":"boolean", "value":true});
    for _ in 0..30 {
        value = json!({"kind":"option", "value":value});
    }
    let bytes = serde_json::to_vec(&value).unwrap();
    let result = read_corpus_witness_value(
        &bytes,
        "/nested",
        &graph(),
        ReplayLimits::default(),
        &cancel,
    );
    assert!(
        matches!(result, Err(ReplayLeafReadError::Stopped { stop: filament_exact::Stop::Cancelled { cause: CancelCause::Requested }, ref pointer }) if pointer == "/nested")
    );
}

#[test]
#[trace("FR-862-AC-13", "FR-862-AC-14")]
fn corpus_native_record_field_name_keeps_original_row_and_admission_order() {
    let (graph, declaration) = tuple_graph();
    for first_slot in [
        json!({"kind":"absent"}),
        json!({"kind":"present","value":{"kind":"boolean","value":"bad"}}),
    ] {
        let record = json!({"kind":"record","declaration":declaration,"fields":[
            {"name":"ok","slot":first_slot}, {"name":false,"slot":{"kind":"absent"}}
        ]});
        for (value, inner) in [
            (record.clone(), "/v/fields/1/name"),
            (
                json!({"kind":"option","value":record}),
                "/v/value/fields/1/name",
            ),
        ] {
            match read_corpus_witness_value(
                &serde_json::to_vec(&value).unwrap(),
                "/v",
                &graph,
                ReplayLimits::default(),
                &Cancel::new(),
            ) {
                Err(ReplayLeafReadError::Request { pointer, defect }) => {
                    assert_eq!(pointer, "/v");
                    assert_eq!(defect.pointer(), inner);
                    assert_eq!(defect.message(), "Shape");
                }
                other => panic!("original native record row fault required: {other:?}"),
            }
        }
    }
    let valid = json!({"kind":"record","declaration":declaration,"fields":[
        {"name":"ok","slot":{"kind":"absent"}}, {"name":"later","slot":{"kind":"absent"}}
    ]});
    let value = read_corpus_witness_value(
        &serde_json::to_vec(&valid).unwrap(),
        "/v",
        &graph,
        ReplayLimits::default(),
        &Cancel::new(),
    )
    .unwrap();
    assert!(
        matches!(value, WitnessValue::Record { ref fields, .. } if fields.len() == 2 && fields[0].name == "ok" && fields[1].name == "later" && fields.iter().all(|field| matches!(field.slot, fsl_replay::WitnessSlot::Absent)))
    );
}

fn tuple_graph() -> (fsl_replay::WireGraph, Value) {
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let key = filament_exact::NodeKey::construct(
        "fixture".to_owned(),
        vec![filament_exact::PathSegment::Text("shape".into())],
        0,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("a bounded fixture node key");
    let id = fsl_package_base::wire_id::structural_id(&key);
    let graph = fsl_replay::WireGraph::new([&id], fixture.bounds(), fixture.storage()).unwrap();
    let wire = graph.wire_value(&key).unwrap();
    (graph, wire)
}

#[trace("FR-862-AC-13")]
#[test]
fn corpus_nested_defect_paths_and_declaration_precedence_are_distinct() {
    let (graph, declaration) = tuple_graph();
    let value = json!({"kind":"tuple", "declaration":declaration, "components":[
        {"kind":"boolean", "value":true}, {"kind":"unknown"}
    ]});
    let raw = serde_json::to_vec(&value).unwrap();
    match read_corpus_witness_value(
        &raw,
        "/assignments/2/value",
        &graph,
        ReplayLimits::default(),
        &Cancel::new(),
    ) {
        Err(ReplayLeafReadError::Request { pointer, defect }) => {
            assert_eq!(pointer, "/assignments/2/value");
            assert_eq!(defect.pointer(), "/assignments/2/value/components/1");
        }
        other => panic!("nested mapping defect required: {other:?}"),
    }
    for kind in ["tuple", "union"] {
        let value = json!({"kind":kind, "declaration":null, "components":[{"kind":"unknown"}]});
        let raw = serde_json::to_vec(&value).unwrap();
        assert!(
            matches!(read_corpus_witness_value(&raw, "/v", &graph, ReplayLimits::default(), &Cancel::new()),
            Err(ReplayLeafReadError::Request { defect, .. }) if defect.pointer() == "/v/declaration")
        );
    }
    for (kind, member) in [("record", "fields"), ("quantity", "magnitude")] {
        let mut value = json!({"kind":kind, "declaration":null, "unit":null});
        value[member] = if kind == "record" {
            json!([{"slot":{"kind":"present","value":{"kind":"unknown"}}}])
        } else {
            json!({"kind":"unknown"})
        };
        let raw = serde_json::to_vec(&value).unwrap();
        assert!(
            matches!(read_corpus_witness_value(&raw, "/v", &graph, ReplayLimits::default(), &Cancel::new()),
            Err(ReplayLeafReadError::Request { defect, .. }) if defect.message() == "unknown witness value")
        );
    }
}

#[test]
#[trace("FR-862-AC-13", "FR-862-AC-14", "FR-862-AC-15")]
fn corpus_native_faults_keep_second_child_and_domain_row_locations() {
    let (graph, declaration) = tuple_graph();
    for bad in [
        json!({"kind":"boolean","value":"bad"}),
        json!({"kind":"text","value":false}),
    ] {
        let value = json!({"kind":"tuple","declaration":declaration,"components":[
            {"kind":"boolean","value":true}, bad
        ]});
        let raw = serde_json::to_vec(&value).unwrap();
        match read_corpus_witness_value(
            &raw,
            "/assignments/2/value",
            &graph,
            ReplayLimits::default(),
            &Cancel::new(),
        ) {
            Err(ReplayLeafReadError::Request { pointer, defect }) => {
                assert_eq!(pointer, "/assignments/2/value");
                assert_eq!(defect.pointer(), "/assignments/2/value/components/1");
                assert_eq!(defect.message(), "Shape");
            }
            other => panic!("original native child fault required: {other:?}"),
        }
    }
    let valid = json!({"kind":"tuple","declaration":declaration,"components":[
        {"kind":"boolean","value":true}, {"kind":"boolean","value":false}
    ]});
    assert!(read_corpus_witness_value(
        &serde_json::to_vec(&valid).unwrap(),
        "/v",
        &graph,
        ReplayLimits::default(),
        &Cancel::new()
    )
    .is_ok());
    let nested_collection = json!({"kind":"tuple","declaration":declaration,"components":[
        {"kind":"set","elements":[{"kind":"boolean","value":false}]},
        {"kind":"option","value":{"kind":"ordered_set","elements":[
            {"kind":"boolean","value":true}, {"kind":"boolean","value":true}
        ]}}
    ]});
    match read_corpus_witness_value(
        &serde_json::to_vec(&nested_collection).unwrap(),
        "/v",
        &graph,
        ReplayLimits::default(),
        &Cancel::new(),
    ) {
        Err(ReplayLeafReadError::Request { pointer, defect }) => {
            assert_eq!(pointer, "/v");
            assert_eq!(defect.pointer(), "/v/components/1/value");
            assert_eq!(defect.message(), "Elements");
        }
        other => panic!("original nested collection admission required: {other:?}"),
    }
    for (value, expected) in [
        (
            json!({"domain":{"kind":"node","node":declaration,"path":["0","bad"]},"kind":null,"bound":{"kind":"cardinality","maximum":"2"}}),
            "/domains/0/domain/path/1",
        ),
        (
            json!({"domain":{"kind":"node","node":declaration,"path":[]},"kind":null,"bound":{"kind":"variants","members":["ok",false]}}),
            "/domains/0/bound/members/1",
        ),
    ] {
        match read_corpus_declared_domain(
            &serde_json::to_vec(&value).unwrap(),
            "/domains/0",
            &graph,
            ReplayLimits::default(),
            &Cancel::new(),
        ) {
            Err(ReplayLeafReadError::Request { pointer, defect }) => {
                assert_eq!(pointer, "/domains/0");
                assert_eq!(defect.pointer(), expected);
            }
            other => panic!("original row fault required: {other:?}"),
        }
    }
}

#[trace("FR-862-AC-12", "FR-862-AC-15")]
#[test]
fn corpus_domain_keeps_ordered_keys_bounds_and_row_cancellation() {
    let (graph, node) = tuple_graph();
    let value = json!({"domain":{"kind":"node", "node":node, "path":["2","0","3"]},
        "kind":null,"bound":{"kind":"variants", "members":["A","Z"]}});
    let raw = serde_json::to_vec(&value).unwrap();
    let limit = ReplayLimits {
        input_bytes: raw.len() as u64,
    };
    let actual =
        read_corpus_declared_domain(&raw, "/domains/0", &graph, limit, &Cancel::new()).unwrap();
    let original = declared_domain(&value, "/domains/0", &graph).unwrap();
    assert_eq!(actual, original);
    assert!(matches!(actual.domain(), DomainKey::Node { path, .. } if path == &[2,0,3]));
    assert_eq!(actual.bound().kind(), fsl_replay::FiniteBoundKind::Variants);
    assert!(matches!(
        read_corpus_declared_domain(
            &raw,
            "/domains/0",
            &graph,
            ReplayLimits {
                input_bytes: raw.len() as u64 - 1
            },
            &Cancel::new()
        ),
        Err(ReplayLeafReadError::Bound { .. })
    ));
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    let result = read_corpus_declared_domain(&raw, "/domains/0", &graph, limit, &cancel);
    assert!(matches!(
        result,
        Err(ReplayLeafReadError::Stopped {
            stop: filament_exact::Stop::Cancelled {
                cause: CancelCause::Deadline,
            },
            ..
        })
    ));
}

#[trace("FR-862-AC-14")]
#[test]
fn corpus_public_values_keep_scalar_exact_and_nested_native_representations() {
    let (graph, declaration) = tuple_graph();
    let cases: Vec<(Value, fn(&WitnessValue) -> bool)> = vec![
        (json!({"kind":"integer","decimal":"-17"}), |v| {
            matches!(v, WitnessValue::Integer(-17))
        }),
        (
            json!({"kind":"exact_integer","decimal":"340282366920938463463374607431768211456"}),
            |v| matches!(v, WitnessValue::ExactInteger(n) if exact_integer_text(n) == "340282366920938463463374607431768211456"),
        ),
        (
            json!({"kind":"text","value":"λ"}),
            |v| matches!(v, WitnessValue::Text(s) if s == "λ"),
        ),
        (
            json!({"kind":"string","value":"λ"}),
            |v| matches!(v, WitnessValue::String(s) if s == "λ"),
        ),
        (
            json!({"kind":"uuid","value":"00000000-0000-0000-0000-000000000000"}),
            |v| matches!(v, WitnessValue::Uuid(s) if s == "00000000-0000-0000-0000-000000000000"),
        ),
        (
            json!({"kind":"timestamp","decimal":"-17"}),
            |v| matches!(v, WitnessValue::Timestamp(s) if s == "-17"),
        ),
        (
            json!({"kind":"rational","numerator":"1","denominator":"3"}),
            |v| matches!(v, WitnessValue::Rational { numerator, denominator } if exact_integer_text(numerator) == "1" && exact_integer_text(denominator) == "3"),
        ),
        (
            json!({"kind":"decimal","coefficient":"-123","scale":"2"}),
            |v| matches!(v, WitnessValue::Decimal { coefficient, scale } if exact_integer_text(coefficient) == "-123" && exact_integer_text(scale) == "2"),
        ),
        (json!({"kind":"float32","bits":"1065353216"}), |v| {
            matches!(v, WitnessValue::Float32(0x3f800000))
        }),
        (
            json!({"kind":"float64","bits":"4607182418800017408"}),
            |v| matches!(v, WitnessValue::Float64(0x3ff0000000000000)),
        ),
        (json!({"kind":"option","value":null}), |v| {
            matches!(v, WitnessValue::Option(None))
        }),
        (
            json!({"kind":"enum","declaration":declaration,"member":"Arm"}),
            |v| matches!(v, WitnessValue::Enum { member, .. } if member == "Arm"),
        ),
        (
            json!({"kind":"tuple","declaration":declaration,"components":[{"kind":"boolean","value":true},{"kind":"integer","decimal":"9"}]}),
            |v| matches!(v, WitnessValue::Tuple { components, .. } if matches!(&components[..], [WitnessValue::Boolean(true), WitnessValue::ExactInteger(n)] if exact_integer_text(n) == "9")),
        ),
        (
            json!({"kind":"union","declaration":declaration,"member":"Arm","components":[{"kind":"boolean","value":false}]}),
            |v| matches!(v, WitnessValue::Union { member, components, .. } if member == "Arm" && matches!(&components[..], [WitnessValue::Boolean(false)])),
        ),
        (
            json!({"kind":"quantity","unit":declaration,"magnitude":{"kind":"rational","numerator":"1","denominator":"3"}}),
            |v| matches!(v, WitnessValue::Quantity { magnitude: fsl_replay::QuantityMagnitude::Rational { numerator, denominator }, .. } if exact_integer_text(numerator) == "1" && exact_integer_text(denominator) == "3"),
        ),
        (
            json!({"kind":"reference","universe":declaration,"object_type":declaration,"identity":"0001ff"}),
            |v| matches!(v, WitnessValue::Reference { identity, .. } if identity == &[0,1,255]),
        ),
    ];
    for (value, oracle) in cases {
        let raw = serde_json::to_vec(&value).unwrap();
        let actual = read_corpus_witness_value(
            &raw,
            "/value",
            &graph,
            ReplayLimits::default(),
            &Cancel::new(),
        )
        .unwrap_or_else(|error| panic!("{value}: {error:?}"));
        assert!(
            oracle(&actual),
            "native representation must survive for {value}"
        );
    }
    let noncanonical = br#"{"kind":"set","elements":[{"kind":"boolean","value":true},{"kind":"boolean","value":false}]}"#;
    assert!(
        matches!(
            read_corpus_witness_value(
                noncanonical,
                "/set",
                &graph,
                ReplayLimits::default(),
                &Cancel::new()
            ),
            Err(ReplayLeafReadError::Request { .. })
        ),
        "native canonical collection admission stays authoritative"
    );
}
