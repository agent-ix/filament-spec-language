// SPDX-License-Identifier: AGPL-3.0-or-later
//! TEMP-025 compares complete native analyze documents for infinite-trace claims.
//! The Counter starts at zero and increments to two. Bounded holds throughout,
//! BelowTwo is refuted on the second increment, and depth one cannot decide Bounded.

use crate::negotiation::Fr290;
use filament_exact::Cancel;
use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::fs;
use std::path::Path;

fn analyze(name: &str, exit: u8) -> Value {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let cases = fixtures.join("route_temp025");
    let stage = tempfile::tempdir().expect("TEMP-025 workspace");
    let request = format!("{name}.json");
    for file in ["workflow.fsl", "start.json", &request] {
        fs::copy(cases.join(file), stage.path().join(file)).unwrap();
    }
    fs::copy(
        fixtures.join("cli-contract/counter.semantic-ir.json"),
        stage.path().join("counter.json"),
    )
    .unwrap();
    let result = command::analyze(&stage.path().join(request), &mut Fr290, &Cancel::new())
        .expect("admitted temporal item");
    assert_eq!(result.exit_code, exit, "{name}");
    let bytes = result.value.to_bytes().expect("native outcome bytes");
    // Canonical command-library bytes, without the CLI line terminator.
    assert_eq!(
        std::str::from_utf8(&bytes).unwrap(),
        fs::read_to_string(cases.join(format!("{name}.out"))).unwrap(),
        "{name}"
    );
    fsl_replay::read_outcome_document(&bytes).expect("strict native outcome read");
    let output: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(output["items"].as_array().unwrap().len(), 1);
    output["items"][0].clone()
}

#[test]
#[trace("FR-622-AC-3", "FSpec-FR-521-AC-2")]
fn infinite_trace_claims_proved_and_refuted_on_the_same_counter() {
    let proved = analyze("proved", 0);
    assert_eq!(proved["record"]["result"], "proved");
    assert_eq!(proved["record"]["backend"], "en-1");
    assert_eq!(proved["certificate"]["accepted"], true);
    assert_eq!(proved["certificate"]["checker"], "en-1-closure");
    assert_eq!(
        proved["axes"],
        json!({"activation":"active","execution":"completed","truth":"true","settlement":"closed-scope"})
    );

    let refuted = analyze("refuted", 10);
    assert_eq!(refuted["record"]["result"], "refuted");
    assert_eq!(refuted["record"]["backend"], "en-1");
    assert_eq!(refuted["replay"]["reproduced"], true);
    assert_eq!(
        refuted["axes"],
        json!({"activation":"active","execution":"completed","truth":"false","settlement":"decisive-counterexample"})
    );
}

#[test]
#[trace("FR-622-AC-3", "FSpec-FR-521-AC-2", "FR-621-AC-37")]
fn infinite_trace_horizon_and_state_limit_have_distinct_results_and_axes() {
    let horizon = analyze("horizon", 22);
    assert_eq!(horizon["record"]["result"], "inconclusive");
    assert_eq!(horizon["record"]["cause"]["kind"], "bound-reached");
    assert_eq!(horizon["record"]["cause"]["depth"], 1);
    assert_eq!(horizon["accounting"]["max_depth"], 1);
    assert!(horizon["accounting"].get("reached").is_none());
    assert_eq!(
        horizon["axes"],
        json!({"activation":"active","execution":"completed","truth":null,"settlement":"unsettled"})
    );

    let resource = analyze("resource", 22);
    assert_eq!(resource["record"]["result"], "incomplete");
    assert_eq!(
        resource["record"]["cause"],
        json!({"kind":"limit-reached","limit":"max_states","setting":"model_check.max_states","value":1})
    );
    assert_eq!(resource["accounting"]["limits"]["max_states"], 1);
    assert_eq!(resource["accounting"]["reached"], json!(["max_states"]));
    assert!(resource["accounting"].get("max_depth").is_none());
    assert_eq!(
        resource["axes"],
        json!({"activation":"active","execution":"failed","truth":null,"settlement":"unsettled"})
    );
}

#[test]
#[trace("FR-622-AC-3", "FSpec-FR-521-AC-2", "FR-964-AC-5")]
fn infinite_trace_without_an_engine_has_unavailable_axes() {
    let item = analyze("unsupported", 21);
    assert_eq!(item["record"]["result"], "unsupported");
    assert_eq!(
        item["record"]["diagnostic"]["cause"],
        "unsupported-requested-capability"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["kind"],
        "temporal-satisfaction"
    );
    assert_eq!(
        item["axes"],
        json!({"activation":"unavailable","execution":null,"truth":null,"settlement":"unavailable"})
    );
}
