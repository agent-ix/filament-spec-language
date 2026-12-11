// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4099: the library prove entry shares FR-520 input and FSL's provider,
//! package, terminal and outcome writers with analyze.

use filament_exact::Cancel;
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, CommandLimits, RunLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::Case;

const MODEL: &[u8] = include_bytes!("../../fixtures/cli-contract/counter.semantic-ir.json");
const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile values = \"filament.value.complete/v1\";\n\
    profile paths = \"filament.temporal.infinite-trace/v1\";\n\
    model Queue = \"test/counter\";\n\
    temporal WithinCapacity using paths over (q: Queue::Counter) clock \"model-steps\" on origin {\n\
      always holds(q.value <= 3)\n\
    }\n";

fn model_selection() -> Value {
    json!({"format":"semantic-ir/2.0.0","source":{"file":"counter.json",
        "authority":"contracts","identity":"counter-reference",
        "document":"CounterInput","formal_revision":1}})
}

fn source_selection() -> Value {
    json!({"file":"workflow.fsl","authority":"contracts","identity":"qsl-4099-workflow",
        "document":"ProveWorkflow","formal_revision":1})
}

fn start() -> Value {
    json!({"format":"filament.state.snapshot/v1",
        "identity":{"authority":"contracts","identity":"queue-start"},
        "observation":"current","model":{"identity":"test/counter"},
        "anchor":{"kind":"initialization","name":"queue-start"},
        "populations":[{"population":"ix://test/counter/counters","complete":true,
            "objects":[{"key":"queue-east","type":"ix://test/counter/Counter",
                "fields":{"value":{"integer":"0"}}}]}]})
}

fn prove_request(package: bool) -> Value {
    let subject = if package {
        json!({"package":{"directory":"handoff"}})
    } else {
        json!({"program":{"source":source_selection()}})
    };
    let mut request = json!({
        "models":[model_selection()],
        "documents":[{"file":"start.json"}],
        "items":[{"claim":"WithinCapacity"}]
    });
    request
        .as_object_mut()
        .unwrap()
        .extend(subject.as_object().unwrap().clone());
    json!({"format":"native-prove/1","request":request})
}

fn prove_request_for_backend(backend: &str) -> (Case, std::path::PathBuf) {
    let (case, path) = prepare_source_case();
    let bytes = std::fs::read(path).expect("prove request was written");
    let mut request: Value = serde_json::from_slice(&bytes).expect("prove request is JSON");
    request["request"]["items"][0]["backend"] = json!(backend);
    let path = case.json(&format!("prove-{backend}.json"), &request);
    (case, path)
}

fn prepare_source_case() -> (Case, std::path::PathBuf) {
    let case = Case::new();
    case.write("workflow.fsl", SOURCE.as_bytes());
    case.write("counter.json", MODEL);
    case.json("start.json", &start());
    let path = case.json("prove.json", &prove_request(false));
    (case, path)
}

fn assert_prove_result(result: &command::ProveResult) {
    assert_eq!(result.exit_code, 0, "{}", result.outcome.as_json());
    assert_eq!(result.outcome.operation(), fsl_replay::Operation::Prove);
    assert_eq!(result.outcome.category(), "success");
    assert_eq!(result.outcome.items().len(), 1);
    assert_eq!(result.outcome.items()[0]["result"], "proved");
    assert_eq!(result.outcome.items()[0]["record"]["settled_by"], "result");
    assert_eq!(result.outcome.items()[0]["record"]["result"], "proved");
    assert!(result.outcome.items()[0]["record"]["basis"].is_object());
    assert!(result.outcome.items()[0]["record"]["certification"].is_string());
    assert!(result.outcome.registry().is_some());
    assert_eq!(result.outcome.aggregate().unwrap()["status"], "complete");
    assert!(result.outcome.aggregate().unwrap()["gaps"]
        .as_array()
        .unwrap()
        .is_empty());
    let bytes = result.outcome.to_bytes().unwrap();
    let canonical = fsl_foundation::canonical_json::encode(&result.outcome.as_json()).unwrap();
    assert_eq!(bytes, canonical);
}

#[test]
#[trace("FSpec-FR-833-AC-1", "FSpec-FR-833-AC-20", "FSpec-FR-520-AC-14")]
fn prove_source_route_writes_the_shared_request_and_terminal_document() {
    let (_case, path) = prepare_source_case();
    let result = command::prove_with_providers_and_limits_and_certification(
        &path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        command::ProveRunControls {
            require_certified: Some(true),
            cancel: &Cancel::new(),
        },
    )
    .expect("native prove reads the FR-520 members and settles the claim");
    assert_prove_result(&result);

    let mut explicit = prove_request(false);
    explicit["request"]["require_certified"] = json!(true);
    let explicit_path = _case.json("prove-source-require-certified.json", &explicit);
    let explicit = command::prove(&explicit_path, &crate::negotiation::Fr290, &Cancel::new())
        .expect("the explicit certification request is admitted");
    assert_eq!(result.exit_code, explicit.exit_code);
    assert_eq!(
        result.outcome.to_bytes().unwrap(),
        explicit.outcome.to_bytes().unwrap()
    );
}

#[test]
#[trace("FSpec-FR-833-AC-20")]
fn prove_outcome_reread_uses_the_caller_replay_input_bound() {
    let (_case, path) = prepare_source_case();
    let negotiate = &crate::negotiation::Fr290;
    let baseline = command::prove(&path, negotiate, &Cancel::new())
        .expect("the fixture settles without counterexample replay");
    let bytes = baseline.outcome.to_bytes().expect("the outcome writes");
    let exact = u64::try_from(bytes.len()).expect("the fixture length fits");
    let run_at = |bound| {
        let mut limits = CommandLimits::prove();
        limits
            .set(
                fsl_foundation::SettingName::Stage(fsl_foundation::Setting::ReplayInputBytes),
                bound,
            )
            .expect("Prove accepts its replay input bound");
        command::prove_with_limits(
            &path,
            RunLimits::default(),
            &limits,
            negotiate,
            &Cancel::new(),
        )
    };
    let admitted = run_at(exact).expect("the exact outcome length is admitted");
    assert_eq!(
        admitted.outcome.to_bytes().expect("the outcome writes"),
        bytes
    );
    assert!(run_at(exact - 1).is_err());
}

#[test]
#[trace("FSpec-FR-833-AC-15")]
fn caller_certification_does_not_hide_an_invalid_request_member() {
    let (case, path) = prepare_source_case();
    let bytes = std::fs::read(path).expect("prove request was written");
    let mut request: Value = serde_json::from_slice(&bytes).expect("prove request is JSON");
    request["request"]["require_certified"] = json!("yes");
    let path = case.json("prove-invalid-certification.json", &request);

    let error = command::prove_with_providers_and_limits_and_certification(
        &path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        command::ProveRunControls {
            require_certified: Some(true),
            cancel: &Cancel::new(),
        },
    )
    .expect_err("a non-boolean request member remains a refusal");
    let document: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(
            &error.outcome_document(fsl_replay::Operation::Prove),
        )
        .expect("the refusal document writes"),
    )
    .expect("the refusal document is JSON");
    assert_eq!(document["category"], "refusal");
    assert_eq!(document["diagnostics"][0]["code"], "invalid-request");
    assert!(document["diagnostics"][0]["message"]
        .as_str()
        .is_some_and(|message| message.contains("require_certified")));
}

#[test]
#[trace(
    "FSpec-FR-833-AC-2",
    "FSpec-FR-833-AC-14",
    "FSpec-FR-833-AC-20",
    "FR-850-AC-12"
)]
fn prove_package_route_settles_from_the_admitted_handoff() {
    let (case, source_request) = prepare_source_case();
    let compile = json!({"format":"native-compile/1","request":{
        "models":[model_selection()],
        "program":{"source":source_selection()},
        "output":{"package":"package.json"},
        "handoff":{"directory":"handoff","package_name":"qsl-4099-prove",
            "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}
    }});
    let compile_path = case.json("compile.json", &compile);
    command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("source emits a checked package handoff");

    let prove_path = case.json("prove-package.json", &prove_request(true));
    let result = command::prove_with_providers_and_limits_and_certification(
        &prove_path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        command::ProveRunControls {
            require_certified: Some(true),
            cancel: &Cancel::new(),
        },
    )
    .expect("native prove reads and settles the admitted handoff with caller certification");
    assert_prove_result(&result);
    assert!(
        result.sources.is_empty(),
        "package route has no program source"
    );
    let mut explicit = prove_request(true);
    explicit["request"]["require_certified"] = json!(true);
    let explicit_path = case.json("prove-package-require-certified.json", &explicit);
    let explicit = command::prove_with_providers_and_limits(
        &explicit_path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
    )
    .expect("the explicit certification request is admitted");
    assert_eq!(result.exit_code, explicit.exit_code);
    assert_eq!(
        result.outcome.to_bytes().unwrap(),
        explicit.outcome.to_bytes().unwrap()
    );
    assert!(source_request.exists());
}

#[test]
#[trace("FSpec-FR-833-AC-6", "FSpec-FR-833-AC-20", "FSpec-FR-290-AC-1")]
fn prove_unknown_backend_is_invalid_capability_without_a_result_entry() {
    let (_case, path) = prove_request_for_backend("missing-backend");
    let result = command::prove(&path, &crate::negotiation::Fr290, &Cancel::new())
        .expect("an item refusal is a settled prove outcome");
    assert_eq!(result.exit_code, 20);
    let item = &result.outcome.items()[0];
    assert!(item.get("result").is_none());
    assert_eq!(item["request"]["kind"], "temporal-satisfaction");
    assert_eq!(item["request"]["backend"], "missing-backend");
    assert_eq!(item["record"]["settled_by"], "disposition");
    assert_eq!(item["record"]["diagnostic"]["cause"], "unknown-backend");
    assert!(item["request"]["claim"]["node"].is_object());
    assert!(item["request"]["claim"]["occurrence"].is_object());
}

#[test]
#[trace("FSpec-FR-833-AC-7", "FSpec-FR-833-AC-20", "FSpec-FR-290-AC-1")]
fn prove_known_backend_without_a_candidate_is_unsupported() {
    let (_case, path) = prove_request_for_backend("contract-checker");
    let result = command::prove(&path, &crate::negotiation::Fr290, &Cancel::new())
        .expect("an unsupported candidate is a settled prove outcome");
    assert_eq!(result.exit_code, 21);
    let item = &result.outcome.items()[0];
    assert_eq!(item["category"], "unsupported");
    assert!(item.get("result").is_none());
    assert_eq!(item["request"]["kind"], "temporal-satisfaction");
    assert_eq!(item["request"]["backend"], "contract-checker");
    assert_eq!(item["request"]["candidates"]["backends"], json!([]));
    assert_eq!(item["record"]["settled_by"], "disposition");
    assert_eq!(item["record"]["result"], "unsupported");
    assert_eq!(
        item["record"]["diagnostic"]["code"],
        "unsupported_projection"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"],
        "unsupported-requested-capability"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["kind"],
        "temporal-satisfaction"
    );
    assert!(item["request"]["claim"]["node"].is_object());
    assert!(item["request"]["claim"]["occurrence"].is_object());
}
