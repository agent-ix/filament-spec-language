// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite MeanTime lower evidence, its native replay and a fresh checker.

use super::super::bounded::{document, requests_with_mode, run};
use super::{domain, snapshot};
use fsl_analyze::exact_probabilistic::ExactProbLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn no_operation_domain() -> Vec<u8> {
    let mut domain: Value = serde_json::from_slice(&domain()).unwrap();
    domain["types"][1]["operations"] = json!([]);
    serde_json::to_vec(&domain).unwrap()
}

/// No operations, clock initially zero, the only target `x >= 1 ms`, and
/// hence a clock cap of 2. No invariant forces an observation or a delay.
fn no_operation_source() -> &'static str {
    "language \"ix:native\" edition \"1-draft\";\n\
     profile inf = \"filament.temporal.infinite-trace/v1\";\n\
     model M = \"test/link\";\n\
     dimension Time;\n\
     unit s : Time = rational(1, 1);\n\
     unit ms : Time = rational(1, 1000) * s;\n\
     time M dense unit ms;\n\
     probabilistic Likely using inf on M over (m: M::Msg) under every scheduler on origin {\n\
         expected elapsed until holds(m.x >= 1 ms) <= 3 ms\n\
     }\n"
}

/// The same oracle's minimum is 1 ms. Its one-state explored prefix already
/// accounts for that unavoidable first unit delay, with no finite upper end.
#[trace("TC-639", "FR-1042-AC-11")]
#[test]
fn a_partial_mean_time_lower_has_an_infinite_upper_without_a_counterpart() {
    let source = no_operation_source().replace("<= 3 ms", ">= 1 ms");
    let mut limits = ExactProbLimits::default();
    limits.model.limits.max_states = 1;
    let (requests, settlement) =
        requests_with_mode(&source, &snapshot(), limits, &no_operation_domain(), false);
    let fsl_analyze::analyze::Settlement::Terminal(record) = settlement else {
        panic!("the one-state MeanTime lower settles terminal: {settlement:?}");
    };
    assert!(
        matches!(
            record.value(),
            fsl_replay::TerminalValue::Proved {
                basis: fsl_replay::ProofBasis::ValueBounds {
                    lower,
                    upper: fsl_replay::ExactBound::Infinity,
                    exploration: fsl_replay::BoundsExploration::Partial,
                    ..
                },
                certification: fsl_replay::Certification::Certified,
            } if lower.value() == &filament_exact::Rational::from_integer(1_i64.into())
        ),
        "the partial minimum lower is 1 ms, never the maximum witness's 5 ms: {record:?}"
    );
    let [request] = requests.as_slice() else {
        panic!("one finite lower without a counterpart: {requests:?}");
    };
    let doc = document(request);
    assert_eq!(doc["kind"], "lower");
    assert_eq!(doc["objective"]["base"]["optimization"], "minimum");
    for states in [1, 100] {
        let mut request = request.clone();
        request["limits"]["states"] = json!(states);
        let (code, output) = run(&request);
        assert_eq!(
            code, 0,
            "the finite partial minimum lower at {states}: {output}"
        );
        assert_eq!(output["value"], json!({"numerator":"1", "denominator":"1"}));
    }
}

