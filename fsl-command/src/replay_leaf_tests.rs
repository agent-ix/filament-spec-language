// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public bounded corpus leaf controls at the original mapping owner.
use super::*;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

fn graph() -> fsl_replay::WireGraph {
    fsl_replay::WireGraph::new([]).unwrap()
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
        Err(ReplayLeafReadError::Cancelled { ref pointer, cause: CancelCause::Requested }) if pointer == "exact/~caller")
    );
}

#[test]
fn corpus_complex_converted_bytes_are_larger_than_raw_and_exactly_bounded() {
    let raw = br#"{"kind":"option","value":{"kind":"float32","bits":"0"}}"#;
    let value = fsl_foundation::unique_json::read(raw).unwrap();
    let cancel = Cancel::new();
    let converted = witness_json(
        &value,
        "",
        &graph(),
        WitnessForm::Option,
        &LeafRead {
            limits: ReplayLimits::default(),
            cancel: &cancel,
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

#[test]
fn corpus_nested_task_cancellation_returns_no_partial_value() {
    let holder = Arc::new(Mutex::new(None::<Cancel>));
    let state = Arc::clone(&holder);
    let polls = Arc::new(AtomicUsize::new(0));
    let seen = Arc::clone(&polls);
    let cancel = Cancel::observing(move || {
        if seen.fetch_add(1, Ordering::SeqCst) == 12 {
            state
                .lock()
                .unwrap()
                .as_ref()
                .unwrap()
                .cancel(CancelCause::Requested);
        }
    });
    *holder.lock().unwrap() = Some(cancel.clone());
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
    holder.lock().unwrap().take();
    assert!(
        matches!(result, Err(ReplayLeafReadError::Cancelled { cause: CancelCause::Requested, ref pointer }) if pointer == "/nested")
    );
    assert_eq!(polls.load(Ordering::SeqCst), 13);
}

fn tuple_graph() -> (fsl_replay::WireGraph, Value) {
    let key = filament_exact::NodeKey::new(
        "fixture",
        vec![filament_exact::PathSegment::Text("shape".into())],
        0,
    )
    .unwrap();
    let id = fsl_package_base::wire_id::structural_id(&key);
    let graph = fsl_replay::WireGraph::new([&id]).unwrap();
    let wire = graph.wire_value(&key).unwrap();
    (graph, wire)
}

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
fn corpus_domain_keeps_ordered_keys_bounds_and_row_cancellation() {
    let (graph, node) = tuple_graph();
    let value = json!({"domain":{"kind":"node", "node":node, "path":["2","0","3"]},
        "kind":null,"bound":{"kind":"variants", "members":["Z","A"]}});
    let raw = serde_json::to_vec(&value).unwrap();
    let limit = ReplayLimits {
        input_bytes: raw.len() as u64,
    };
    let actual =
        read_corpus_declared_domain(&raw, "/domains/0", &graph, limit, &Cancel::new()).unwrap();
    let original = declared_domain(&value, "/domains/0", &graph).unwrap();
    assert_eq!(actual, original);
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
    let holder = Arc::new(Mutex::new(None::<Cancel>));
    let held = Arc::clone(&holder);
    let count = Arc::new(AtomicUsize::new(0));
    let polls = Arc::clone(&count);
    let cancel = Cancel::observing(move || {
        if polls.fetch_add(1, Ordering::SeqCst) == 3 {
            held.lock()
                .unwrap()
                .as_ref()
                .unwrap()
                .cancel(CancelCause::Deadline);
        }
    });
    *holder.lock().unwrap() = Some(cancel.clone());
    let result = read_corpus_declared_domain(&raw, "/domains/0", &graph, limit, &cancel);
    holder.lock().unwrap().take();
    assert!(matches!(
        result,
        Err(ReplayLeafReadError::Cancelled {
            cause: CancelCause::Deadline,
            ..
        })
    ));
    assert_eq!(count.load(Ordering::SeqCst), 4);
}
