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
    let request_path = stage.path().join(request);
    let checked = matches!(name, "proved" | "refuted");
    if checked {
        let mut document: Value =
            serde_json::from_slice(&fs::read(&request_path).unwrap()).unwrap();
        document["request"]["evidence"] = json!("checked");
        fs::write(&request_path, serde_json::to_vec(&document).unwrap()).unwrap();
    }
    let result = command::analyze(&request_path, &mut Fr290, &Cancel::new())
        .expect("admitted temporal item");
    assert_eq!(result.exit_code, exit, "{name}");
    let bytes = result.value.to_bytes().expect("native outcome bytes");
    // Canonical command-library bytes, without the CLI line terminator.
    assert_eq!(
        bytes,
        fs::read(cases.join(format!("{name}.out"))).unwrap(),
        "{name}"
    );
    fsl_replay::read_outcome_document(&bytes)
        .unwrap_or_else(|error| panic!("{name}: strict native outcome read: {error:?}"));
    let output: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(output["items"].as_array().unwrap().len(), 1);
    output["items"][0].clone()
}

#[test]
#[trace("FR-620-AC-25", "FR-621-AC-55")]
fn ordinary_analyze_skips_independent_checking_until_requested() {
    use command::{AnalyzePhase, CommandLimits, RunLimits};
    use fsl_analyze::provider::ProviderOptions;
    use std::cell::Cell;

    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let cases = fixtures.join("route_temp025");
    let stage = tempfile::tempdir().unwrap();
    for file in ["workflow.fsl", "start.json"] {
        fs::copy(cases.join(file), stage.path().join(file)).unwrap();
    }
    fs::copy(
        fixtures.join("cli-contract/counter.semantic-ir.json"),
        stage.path().join("counter.json"),
    )
    .unwrap();
    let request_path = stage.path().join("analyze.json");
    let mut request: Value =
        serde_json::from_slice(&fs::read(cases.join("proved.json")).unwrap()).unwrap();

    let observe_current_request = || {
        let observed_checking = Cell::new(false);
        let observe = |event: command::AnalyzePhaseObservation| {
            if event.phase == AnalyzePhase::IndependentChecking {
                observed_checking.set(true);
            }
        };
        let result = command::with_analyze_execution_observing_phases(
            &request_path,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &Cancel::new(),
            &observe,
            |execution| execution.execute_observing_native_and_phases(&mut |_| {}, &observe),
        )
        .unwrap()
        .unwrap();
        (result, observed_checking.get())
    };

    for (checking, certification) in [("not-checked", "uncertified"), ("checked", "certified")] {
        let checked = checking == "checked";
        if checked {
            request["request"]["evidence"] = json!("checked");
        }
        fs::write(&request_path, serde_json::to_vec(&request).unwrap()).unwrap();
        let (result, observed_checking) = observe_current_request();
        assert_eq!(result.exit_code, 0);
        assert_eq!(observed_checking, checked);
        let output = result.value.as_value();
        let item = &output["items"][0];
        assert_eq!(item["record"]["result"], "proved", "{item}");
        assert_eq!(item["record"]["certification"], certification, "{item}");
        assert_eq!(item["checking"], checking, "{item}");
        assert_eq!(item.get("certificate").is_some(), checked, "{item}");
        assert_eq!(output["artifacts"], json!([]));
    }

    request["request"]["evidence"] = Value::Null;
    fs::write(&request_path, serde_json::to_vec(&request).unwrap()).unwrap();
    let refused = command::analyze(&request_path, &mut Fr290, &Cancel::new());
    assert!(refused.is_err());

    let members = request["request"].as_object_mut().unwrap();
    members.remove("evidence");
    members.insert("require_certified".to_owned(), json!(true));
    fs::write(&request_path, serde_json::to_vec(&request).unwrap()).unwrap();
    let (withheld, observed_checking) = observe_current_request();
    assert_eq!(withheld.exit_code, 22);
    assert!(!observed_checking);
    let item = &withheld.value.as_value()["items"][0];
    assert_eq!(item["record"]["result"], "inconclusive", "{item}");
    assert_eq!(
        item["record"]["cause"]["kind"], "proof-not-certified",
        "{item}"
    );
    assert_eq!(item["checking"], "not-checked", "{item}");
    assert!(item.get("certificate").is_none(), "{item}");

    let compile = json!({"format": "native-compile/1", "request": {
        "program": request["request"]["program"],
        "models": request["request"]["models"],
        "output": {"package": "package.json"},
        "handoff": {"directory": "handoff", "package_name": "temp025",
            "native_join": {"storage": 1_u64 << 24}},
    }});
    let compile_path = stage.path().join("compile.json");
    fs::write(&compile_path, serde_json::to_vec(&compile).unwrap()).unwrap();
    command::compile(&command::CompileRequest::new(&compile_path)).unwrap();
    let mut packaged = request.clone();
    let members = packaged["request"].as_object_mut().unwrap();
    members.remove("program");
    members.remove("require_certified");
    members.insert("package".to_owned(), json!({"directory": "handoff"}));
    for (checking, certification) in [("not-checked", "uncertified"), ("checked", "certified")] {
        if checking == "checked" {
            packaged["request"]["evidence"] = json!("checked");
        }
        fs::write(&request_path, serde_json::to_vec(&packaged).unwrap()).unwrap();
        let outcome = command::analyze(&request_path, &mut Fr290, &Cancel::new()).unwrap();
        assert_eq!(outcome.exit_code, 0);
        let item = &outcome.value.as_value()["items"][0];
        assert_eq!(item["record"]["result"], "proved", "{item}");
        assert_eq!(item["record"]["certification"], certification, "{item}");
        assert_eq!(item["checking"], checking, "{item}");
        assert_eq!(
            item.get("certificate").is_some(),
            checking == "checked",
            "{item}"
        );
    }

    let mut request: Value =
        serde_json::from_slice(&fs::read(cases.join("refuted.json")).unwrap()).unwrap();
    fs::write(&request_path, serde_json::to_vec(&request).unwrap()).unwrap();
    let refuted = command::analyze(&request_path, &mut Fr290, &Cancel::new()).unwrap();
    let output = refuted.value.as_value();
    assert_eq!(refuted.exit_code, 10, "{output}");
    let item = &output["items"][0];
    assert_eq!(item["record"]["result"], "refuted", "{item}");
    assert_eq!(item["checking"], "not-checked", "{item}");
    assert_eq!(item["counterexample"]["kind"], "formula", "{item}");
    assert_eq!(item["axes"]["settlement"], "engine-finding", "{item}");
    assert!(item.get("replay").is_none());
    fsl_replay::read_outcome_document(&refuted.value.to_bytes().unwrap())
        .expect("strict native finding read");

    request["format"] = json!("native-prove/1");
    let members = request["request"].as_object_mut().unwrap();
    members.remove("engine_set");
    members.insert("items".to_owned(), json!([{"claim": "Bounded"}]));
    for (checking, certification) in [("not-checked", "uncertified"), ("checked", "certified")] {
        if checking == "checked" {
            request["request"]["evidence"] = json!("checked");
        }
        fs::write(&request_path, serde_json::to_vec(&request).unwrap()).unwrap();
        let proved = command::prove(&request_path, &mut Fr290, &Cancel::new()).unwrap();
        assert_eq!(proved.exit_code, 0);
        let item = &proved.outcome.items()[0];
        assert_eq!(item["record"]["result"], "proved", "{item}");
        assert_eq!(item["record"]["certification"], certification, "{item}");
        assert_eq!(item["checking"], checking, "{item}");
    }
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
