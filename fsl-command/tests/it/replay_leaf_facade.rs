// SPDX-License-Identifier: AGPL-3.0-or-later
//! An external caller uses only documented leaf and shared facade types.
use fsl_command::replay_request::{
    read_corpus_declared_domain, read_corpus_witness_value, ReplayLeafReadError,
};
use fsl_replay::{Cancel, CancelCause, ReplayLimits, WireGraph, WitnessValue};
use ix_trace_rs::trace;

#[trace("FR-862-AC-10", "FR-862-AC-15")]
#[test]
fn public_corpus_leaves_retain_native_values_and_distinguishable_payloads() {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    let graph = WireGraph::new([], bounds, storage).unwrap_or_else(|stop| {
        std::panic::panic_any(stop)
    });
    let raw = br#"{"kind":"boolean","value":true}"#;
    let value = read_corpus_witness_value(
        raw,
        "/source/assignments/0/value",
        &graph,
        ReplayLimits {
            input_bytes: raw.len() as u64,
        },
        &Cancel::new(),
    )
    .unwrap_or_else(|error| std::panic::panic_any(error));
    assert!(matches!(value, WitnessValue::Boolean(true)));
    match read_corpus_declared_domain(
        b"null",
        "/declared_domains/1",
        &graph,
        ReplayLimits::default(),
        &Cancel::new(),
    ) {
        Err(ReplayLeafReadError::Request { pointer, defect }) => {
            assert_eq!(pointer, "/declared_domains/1");
            assert_eq!(defect.pointer(), "/declared_domains/1");
            assert_eq!(defect.message(), "expected a string");
        }
        other => panic!("the original typed request defect is public: {other:?}"),
    }
    let token = Cancel::new();
    token.cancel(CancelCause::Deadline);
    assert!(
        matches!(read_corpus_declared_domain(b"null", "/d", &graph, ReplayLimits::default(), &token),
        Err(ReplayLeafReadError::Stopped {
            pointer,
            stop: filament_exact::Stop::Cancelled { cause: CancelCause::Deadline },
        }) if pointer == "/d")
    );
}
