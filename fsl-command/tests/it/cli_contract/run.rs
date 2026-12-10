// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2471: `fsl run <request>` at the command surface the driver calls
//! (`command::run`): a completed call,
//! an indeterminate finite-window clause, refusals, an exhausted budget, the
//! `--clocks`, `--limit`, `--request-bytes` and `--dependent-bytes` inputs,
//! and odd request and source input.

use crate::config_version_spine::spine as config_domain;
use fsl_command::command::{CommandRunLimits, RequestOverrides};
use fsl_foundation::AccountingSetting;
use ix_trace_rs::trace;
use serde_json::value::RawValue;
use serde_json::{json, Value};

use super::{run, Case, Outcome, INVALID_UTF8};

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function Remaining using v(total: Integer, held: Integer): Integer pure { total - held }\n\
    function IsPacked using v(n: Int[0, 10]): Boolean pure { n >= 6 }\n";

const STAMPED: &str = "filament.temporal.timestamped-event.finite-window/v1";

fn request(file: &str, function: &str, arguments: &[(&str, Value)]) -> Value {
    let arguments: Vec<Value> = arguments
        .iter()
        .map(|(parameter, value)| json!({"parameter": parameter, "value": value}))
        .collect();
    json!({"format": "native-run/1", "request": {"models": [], "program": {"source": {
        "file": file, "authority": "run-contracts", "identity": "contracts:packing",
        "document": "Packing", "formal_revision": 1}},
        "call": {"function": function, "arguments": arguments}}})
}

fn packing(function: &str, arguments: &[(&str, Value)]) -> (Case, std::path::PathBuf) {
    let case = Case::new();
    case.write("packing.fsl", SOURCE.as_bytes());
    let path = case.json("run.json", &request("packing.fsl", function, arguments));
    (case, path)
}

fn plain(path: &std::path::Path) -> Outcome {
    run(
        path,
        CommandRunLimits::default(),
        &RequestOverrides::default(),
    )
}

fn with_provider_context(path: &std::path::Path, overrides: &RequestOverrides<'_>) -> Outcome {
    let cancel = filament_exact::Cancel::new();
    let options = fsl_analyze::provider::ProviderOptions::default();
    match fsl_command::command::run(&fsl_command::command::RunRequest {
        limits: CommandRunLimits::default(),
        overrides: *overrides,
        providers: Vec::new(),
        options,
        cancel: Some(&cancel),
        ..fsl_command::command::RunRequest::new(path, &crate::negotiation::Fr290)
    }) {
        Ok(result) => match &result.outcome {
            Some(document) => Outcome::from_document(document, result.exit_code),
            None => Outcome::from_value(result.value.as_value(), result.exit_code),
        },
        Err(error) => Outcome::refusal(&error, fsl_replay::Operation::Execute),
    }
}

/// The caller override naming `accounting.work_units` at zero.
fn no_work() -> std::collections::BTreeMap<AccountingSetting, u64> {
    std::collections::BTreeMap::from([(AccountingSetting::WorkUnits, 0)])
}

/// A driver's named accounting counters are used by calls and each item.
#[test]
#[trace("FR-100-AC-1", "FR-651-AC-1")]
fn caller_overrides_reach_call_and_items_accounting() {
    let (case, _) = remaining();
    let mut job = request(
        "packing.fsl",
        "Remaining",
        &[
            ("total", json!({"type":"integer","value":"17"})),
            ("held", json!({"type":"integer","value":"5"})),
        ],
    );
    job["request"]["call"]["accounting"] = json!({"work_units":u64::MAX});
    let path = case.json("accounting.json", &job);
    assert_eq!(plain(&path).exit, 0);
    let accounting = no_work();
    let overrides = RequestOverrides {
        accounting: Some(&accounting),
        ..Default::default()
    };
    let call = with_provider_context(&path, &overrides);
    call.expect("execute", "incomplete", 22);
    assert!(
        call.document.to_string().contains("work_units"),
        "{}",
        call.document
    );

    let selected = job["request"]
        .as_object_mut()
        .unwrap()
        .remove("call")
        .unwrap();
    job["request"]["items"] = json!({"selections":[{"call":selected.clone()},{"call":selected}]});
    let path = case.json("accounting-items.json", &job);
    assert_eq!(plain(&path).exit, 0);
    let items = with_provider_context(&path, &overrides);
    assert_eq!(items.exit, 22, "{}", items.document);
    let rows = items.document["items"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    for (index, row) in rows.iter().enumerate() {
        assert_eq!(row["selection"], index);
        assert!(row["result"].to_string().contains("work_units"), "{row}");
    }
}

fn remaining() -> (Case, std::path::PathBuf) {
    packing(
        "Remaining",
        &[
            ("total", json!({"type":"integer", "value": "17"})),
            ("held", json!({"type":"integer", "value": "5"})),
        ],
    )
}

/// The command admits canonical values through the declared kernel type and
/// writes canonical results, preserving exact values and normalizing sets
/// and rational fractions.
#[test]
#[trace("FSpec-FR-550-AC-1", "FR-650-AC-18")]
fn canonical_run_values_preserve_exact_values_and_normalize_admitted_inputs() {
    let case = Case::new();
    case.write(
        "identity.fsl",
        br#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function Number using v(x: Integer): Integer pure { x }
function Flag using v(x: Boolean): Boolean pure { x }
function Fraction using v(x: Rational[-10, 10; 1, 20]): Rational[-10, 10; 1, 20] pure { x }
function Words using v(x: Text[0, 40; unicode-scalars]): Text[0, 40; unicode-scalars] pure { x }
function List using v(x: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] pure { x }
function Members using v(x: Set<Integer>[0, 3]): Set<Integer>[0, 3] pure { x }
function Constant using v(): Integer pure { 5 }
"#,
    );
    let integer = |value: &str| json!({"type":"integer", "value":value});
    let inputs = [
        (
            "Number",
            integer("12345678901234567890123"),
            integer("12345678901234567890123"),
        ),
        ("Number", integer("-5"), integer("-5")),
        ("Number", integer("0"), integer("0")),
        (
            "Flag",
            json!({"type":"boolean","value":true}),
            json!({"type":"boolean","value":true}),
        ),
        (
            "Fraction",
            json!({"type":"rational","numerator":"4","denominator":"6"}),
            json!({"type":"rational","numerator":"2","denominator":"3"}),
        ),
        (
            "Words",
            json!({"type":"text","value":"hello"}),
            json!({"type":"text","value":"hello"}),
        ),
        (
            "List",
            json!({"type":"sequence","elements":[]}),
            json!({"type":"sequence","elements":[]}),
        ),
        (
            "List",
            json!({"type":"sequence","elements":[integer("3"),integer("1"),integer("2")]}),
            json!({"type":"sequence","elements":[integer("3"),integer("1"),integer("2")]}),
        ),
        (
            "Members",
            json!({"type":"set","elements":[integer("3"),integer("1")]}),
            json!({"type":"set","elements":[integer("1"),integer("3")]}),
        ),
    ];
    for (function, input, expected) in inputs {
        let path = case.json(
            "run.json",
            &request("identity.fsl", function, &[("x", input)]),
        );
        let outcome = plain(&path);
        let document = outcome.expect("execute", "success", 0);
        assert_eq!(
            document["result"]["value"], expected,
            "{function}: {document}"
        );
    }
    let path = case.json("constant.json", &request("identity.fsl", "Constant", &[]));
    assert_eq!(
        plain(&path).expect("execute", "success", 0)["result"]["value"],
        integer("5")
    );
}

/// Legacy shapes and malformed canonical inputs refuse at the command boundary.
#[test]
#[trace("FSpec-FR-550-AC-1", "FR-650-AC-19")]
fn canonical_run_values_refuse_legacy_and_malformed_inputs() {
    for value in [
        json!({"integer":"7"}),
        json!(7),
        json!({"type":"integer","value":"07"}),
        json!({"type":"integer","value":"7","extra":true}),
    ] {
        let (_case, path) = packing("IsPacked", &[("n", value)]);
        let outcome = plain(&path);
        assert_eq!(outcome.exit, 20, "{}", outcome.document);
    }
    let (_case, path) = packing("IsPacked", &[("n", json!({"type":"integer","value":"11"}))]);
    assert_eq!(plain(&path).exit, 20);
}

/// A value-only call has no model work to charge, even when its result is
/// emitted through the borrowed canonical writer.
#[test]
#[trace("FR-650-AC-23")]
fn canonical_run_without_models_preserves_zero_model_work_limit() {
    let (_case, path) = remaining();
    let limits = std::collections::BTreeMap::from([(fsl_foundation::Setting::ModelWorkUnits, 0)]);
    let outcome = run(
        &path,
        CommandRunLimits::default(),
        &RequestOverrides {
            limits: Some(&limits),
            ..RequestOverrides::default()
        },
    );
    let document = outcome.expect("execute", "success", 0);
    assert_eq!(
        document["result"]["value"],
        json!({"type":"integer","value":"12"})
    );
}

/// Native selections retain their index and order through the owned runner.
#[test]
#[trace("FSpec-FR-550-AC-3", "FR-651-AC-1")]
fn canonical_run_values_items_keep_selection_order_and_individual_results() {
    let case = Case::new();
    case.write("packing.fsl", SOURCE.as_bytes());
    let integer = |value: &str| json!({"type":"integer", "value":value});
    let mut job = request("packing.fsl", "Remaining", &[]);
    let selections: Vec<Value> = ["3", "1", "2"]
        .into_iter()
        .map(|value| {
            let call = request(
                "packing.fsl",
                "Remaining",
                &[("total", integer(value)), ("held", integer("0"))],
            );
            json!({"call": call["request"]["call"]})
        })
        .collect();
    let body = job["request"]
        .as_object_mut()
        .expect("the authored request is an object");
    body.remove("call");
    body.insert("items".to_owned(), json!({"selections": selections}));
    let outcome = plain(&case.json("items.json", &job));
    assert_eq!(outcome.exit, 0, "{}", outcome.document);
    let document = &outcome.document;
    assert_eq!(document["category"], "success", "{document}");
    assert_eq!(
        document["selections"],
        json!([{"index":0,"expanded":1},{"index":1,"expanded":1},{"index":2,"expanded":1}]),
        "{document}"
    );
    let items = document["items"]
        .as_array()
        .expect("one result per selection");
    assert_eq!(items.len(), 3, "{document}");
    for (index, expected) in ["3", "1", "2"].into_iter().enumerate() {
        assert_eq!(items[index]["selection"], index, "{document}");
        assert_eq!(
            items[index]["result"]["outcome"]["value"],
            integer(expected),
            "{document}"
        );
    }
}

fn reference_call_world() -> (Case, Value, &'static str) {
    let case = Case::new();
    case.write("domain.json", config_domain::DOMAIN_PACKAGE.as_bytes());
    let source = format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = {:?};\nfunction Keep using v(x: Config::ConfigVersion): Config::ConfigVersion pure {{ x }}\nfunction Find using v(p: Population<Config::ConfigVersion>[4], r: Config::ConfigVersion): Config::ConfigVersion pure {{ lookup<Config::ConfigVersion>(p, r) absent refused }}\n", config_domain::PACKAGE_IDENTITY);
    case.write("world.native", source.as_bytes());
    let population = "ix://example/config-version/config_history";
    let objects: Vec<Value> = [("root", "1"), ("child", "2")]
        .into_iter()
        .map(|(key, number)| {
            json!({
                "key":key,"type":"ix://example/config-version/ConfigVersion",
                "fields":{"versionNumber":{"integer":number},"parent":{"absent":{}}}
            })
        })
        .collect();
    case.json("current.json", &json!({
        "format":"filament.state.snapshot/v1", "identity":{"authority":"test","identity":"current"},
        "observation":"current","anchor":{"kind":"handler","name":"read"},
        "model":{"identity":config_domain::PACKAGE_IDENTITY},
        "populations":[{"population":population,"complete":true,"objects":objects}]
    }));
    let mut job = request("world.native", "Keep", &[]);
    job["request"]["models"] = json!([{"format":"semantic-ir/2.0.0", "source":{
        "file":"domain.json","authority":"test","identity":"domain",
        "document":"Domain","formal_revision":1
    }}]);
    (case, job, population)
}

/// FSpec FR-824-AC-2: selecting a source claim or synthesis declaration as a
/// verification plan refuses with its form and exact request location.
#[test]
#[trace("FSpec-TC-1601", "FSpec-FR-824-AC-2", "FR-1038-AC-2")]
fn selecting_a_non_plan_declaration_refuses_with_its_form() {
    let declarations = [
        (
            "temporal Safe using inf over (c: Config::ConfigVersion) clock \"model-steps\" on origin { always holds(c.versionNumber >= 0) }\n",
            "claim",
            "claim-as-plan.json",
        ),
        (
            "type Lengths = Int[0,1];\n\
             synthesis Safe using v grammar Config::ConfigVersion domain Lengths satisfies { true };\n",
            "synthesis",
            "synthesis-as-plan.json",
        ),
    ];
    for (declaration, form, request_file) in declarations {
        let (case, mut job, _) = reference_call_world();
        case.write(
            "world.native",
            format!(
                "language \"ix:native\" edition \"1-draft\";\n\
                 profile {profile} = \"filament.temporal.infinite-trace/v1\";\n\
                 model Config = {package:?};\n\
                 {declaration}",
                profile = if form == "claim" { "inf" } else { "v" },
                package = config_domain::PACKAGE_IDENTITY
            )
            .as_bytes(),
        );
        job["request"].as_object_mut().unwrap().remove("call");
        job["request"]["verification_plan"] = json!({"plan":"Safe"});

        let outcome = plain(&case.json(request_file, &job));
        let diagnostic = outcome.refused("execute", 20, "missing_declaration");
        assert_eq!(diagnostic["cause"], "missing-name", "{diagnostic}");
        assert_eq!(
            diagnostic["details"]["path"],
            "/request/verification_plan/plan"
        );
        assert!(
            diagnostic["message"]
                .as_str()
                .is_some_and(|message| message.contains("Safe") && message.contains(form)),
            "{diagnostic}"
        );
    }
}

/// FSpec FR-805-AC-7: a source plan is independently certified before its
/// optimal result is returned.
#[test]
#[trace("FSpec-FR-805-AC-7", "FSpec-FR-808-AC-1")]
fn native_source_plan_synthesis_returns_an_accepted_certificate() {
    let (case, mut job, _) = reference_call_world();
    let mut initial: Value =
        serde_json::from_slice(&std::fs::read(case.path("current.json")).unwrap()).unwrap();
    initial["anchor"] = json!({"kind":"initialization","name":"start"});
    case.json("current.json", &initial);
    case.write(
        "world.native",
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             model Config = {:?};\n\
             type Lengths = Int[0,0];\n\
             synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies {{ true }};\n",
            config_domain::PACKAGE_IDENTITY
        )
        .as_bytes(),
    );
    job["request"].as_object_mut().unwrap().remove("call");
    job["request"]["synthesis"] = json!({"declaration":"Reach", "initial":"current.json"});

    let outcome = plain(&case.json("source-plan.json", &job));
    assert_eq!(outcome.exit, 0, "{}", outcome.document);
    assert_eq!(
        outcome.document["synthesis"]["status"], "optimal",
        "{}",
        outcome.document
    );
    assert_eq!(
        outcome.document["synthesis"]["certificate"]["outcome"], "accepted",
        "{}",
        outcome.document
    );
}

/// FSpec FR-824-AC-2: a named schedulability claim is a non-plan declaration.
#[test]
#[trace("FSpec-TC-1601", "FSpec-FR-824-AC-2", "FR-1038-AC-2")]
fn selecting_a_schedulability_claim_refuses_with_its_form() {
    let (case, mut job, _) = reference_call_world();
    case.write(
        "world.native",
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile complete = \"filament.temporal.complete/v1\";\n\
             model Config = {:?};\n\
             dimension Time;\n\
             unit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\n\
             taskset Ctl {{ task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo; }}\n\
             schedulable Safe on Ctl under fixed_priority;\n",
            config_domain::PACKAGE_IDENTITY
        )
        .as_bytes(),
    );
    job["request"].as_object_mut().unwrap().remove("call");
    job["request"]["verification_plan"] = json!({"plan":"Safe"});

    let outcome = plain(&case.json("schedulable-claim-as-plan.json", &job));
    let diagnostic = outcome.refused("execute", 20, "missing_declaration");
    assert_eq!(diagnostic["cause"], "missing-name", "{diagnostic}");
    assert_eq!(
        diagnostic["details"]["path"],
        "/request/verification_plan/plan"
    );
    assert!(
        diagnostic["message"]
            .as_str()
            .is_some_and(|message| message.contains("Safe") && message.contains("claim")),
        "{diagnostic}"
    );
}

/// Caller settings reach the existing plan compiler and initial-state reader.
#[test]
#[trace("FR-640-AC-14", "FR-001-AC-4", "FR-753-AC-1")]
fn caller_overrides_reach_plan_clocks_stages_and_observations() {
    let (case, mut job, _) = reference_call_world();
    let mut initial: Value =
        serde_json::from_slice(&std::fs::read(case.path("current.json")).unwrap()).unwrap();
    initial["anchor"] = json!({"kind":"initialization","name":"start"});
    case.json("initial.json", &initial);
    case.write(
        "world.native",
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             model Config = {:?};\n\
             temporal Safe using inf over (c: Config::ConfigVersion) clock \"model-steps\" on origin {{ always holds(c.versionNumber >= 0) }}\n\
             verify Release using v {{ check safe claim Safe method model_check domain Config::ConfigVersion bound 2; }}\n",
            config_domain::PACKAGE_IDENTITY
        )
        .as_bytes(),
    );
    job["request"].as_object_mut().unwrap().remove("call");
    job["request"]["verification_plan"] =
        json!({"plan":"Release","initial":"initial.json","emit":true,"execute":false});
    let path = case.json("plan.json", &job);
    let control = plain(&path);
    assert_eq!(control.exit, 0, "{}", control.document);

    let stages = std::collections::BTreeMap::from([(fsl_foundation::Setting::S1InputBytes, 1)]);
    let stage = run(
        &path,
        CommandRunLimits::default(),
        &RequestOverrides {
            limits: Some(&stages),
            ..Default::default()
        },
    );
    let diagnostic = stage.refused("execute", 22, "stage_limit_exceeded");
    assert!(diagnostic.to_string().contains("s1.input_bytes"));

    let observation =
        std::collections::BTreeMap::from([(fsl_foundation::Setting::ObservationInputBytes, 1)]);
    let initial = run(
        &path,
        CommandRunLimits::default(),
        &RequestOverrides {
            limits: Some(&observation),
            ..Default::default()
        },
    );
    let diagnostic = initial.refused("execute", 22, "stage_limit_exceeded");
    assert!(diagnostic.to_string().contains("observation.input_bytes"));

    let mut executing = job.clone();
    executing["request"]["verification_plan"]["execute"] = json!(true);
    executing["request"]["requirements"] = json!({"backend":"en-1"});
    let accounting = no_work();
    let budgeted = with_provider_context(
        &case.json("plan-accounting.json", &executing),
        &RequestOverrides {
            accounting: Some(&accounting),
            ..Default::default()
        },
    );
    assert_eq!(budgeted.exit, 22, "{}", budgeted.document);
    assert!(
        budgeted.document.to_string().contains("work_units"),
        "{}",
        budgeted.document
    );

    job["request"]["clocks"] = json!({});
    let clocks = RawValue::from_string("{}".to_owned()).unwrap();
    run(
        &case.json("duplicate-clocks.json", &job),
        CommandRunLimits::default(),
        &RequestOverrides {
            clocks: Some(&clocks),
            ..Default::default()
        },
    )
    .refused("execute", 20, "invalid-request");
}

/// Population materialization keeps document order internally, while native
/// population arguments retain their declared form and references can be reused.
#[test]
#[trace("FR-650-AC-15", "FR-651-AC-2")]
fn canonical_run_population_materialization_and_reference_roundtrip() {
    let (case, mut job, population) = reference_call_world();
    let body = job["request"].as_object_mut().unwrap();
    body.remove("call");
    body.insert(
        "items".into(),
        json!({"observations":{"current":"current.json"},
            "selections":[{"call":{"function":"Keep","snapshot":"current",
                "arguments":[{"parameter":"x","value":{"each":{"population":population}}}]}}]
        }),
    );
    let expanded = plain(&case.json("each.json", &job));
    assert_eq!(expanded.exit, 0, "{}", expanded.document);
    assert_eq!(
        expanded.document["selections"],
        json!([{"index":0,"expanded":2}])
    );
    let items = expanded.document["items"].as_array().unwrap();
    assert_eq!(items.len(), 2);
    for (item, key) in items.iter().zip(["root", "child"]) {
        assert_eq!(item["object"], json!({"population":population,"key":key}));
        assert_eq!(item["result"]["outcome"]["value"]["type"], "reference");
    }
    let root = items[0]["result"]["outcome"]["value"].clone();
    let child = items[1]["result"]["outcome"]["value"].clone();
    assert_eq!(root["identity"], "726f6f74");
    assert_eq!(child["identity"], "6368696c64");
    let body = job["request"].as_object_mut().unwrap();
    body.remove("items");
    body.insert(
        "call".into(),
        json!({"function":"Keep","snapshot":"current.json",
        "arguments":[{"parameter":"x","value":root}]}),
    );
    let roundtrip = plain(&case.json("reference.json", &job));
    assert_eq!(roundtrip.exit, 0, "{}", roundtrip.document);
    assert_eq!(roundtrip.document["result"]["value"], root);
    job["request"]["call"] = json!({"function":"Find","snapshot":"current.json",
        "arguments":[{"parameter":"p","value":{"population":population}},
            {"parameter":"r","value":root}]});
    let members = plain(&case.json("population.json", &job));
    assert_eq!(members.exit, 0, "{}", members.document);
    assert_eq!(members.document["result"]["value"], root);
    job["request"]["call"] = json!({"function":"Keep","snapshot":"current.json",
        "arguments":[{"parameter":"x","value":{"reference":{"population":population,"key":"root"}}}]});
    assert_eq!(plain(&case.json("legacy-reference.json", &job)).exit, 20);
}

/// The package route retains the genuine snapshot normalization owners and
/// strict artifact identities, then reads its own canonical reference result.
#[test]
#[trace("FR-945-AC-1", "FR-650-AC-22")]
fn canonical_run_package_reference_roundtrip_uses_retained_snapshot_owners() {
    let (case, mut job, population) = reference_call_world();
    let mut compile = job["request"].clone();
    compile.as_object_mut().unwrap().remove("call");
    compile["output"] = json!({"package":"package.json"});
    compile["handoff"] = json!({"directory":"handoff","package_name":"canonical-world",
        "native_join":{"work_units":1_000_000,"storage":16_777_216}});
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&case.json(
        "compile.json",
        &json!({
            "format":"native-compile/1","request":compile
        }),
    )))
    .map(|outcome| outcome.package_bytes().to_vec())
    .expect("the genuine checked package and its identity witnesses are emitted");
    let body = job["request"].as_object_mut().unwrap();
    body.remove("call");
    body.insert(
        "items".into(),
        json!({"observations":{"current":"current.json"},
            "selections":[{"call":{"function":"Keep","snapshot":"current",
                "arguments":[{"parameter":"x","value":{"each":{"population":population}}}]}}]
        }),
    );
    let source = plain(&case.json("source-reference.json", &job));
    assert_eq!(source.exit, 0, "{}", source.document);
    let reference = source.document["items"][0]["result"]["outcome"]["value"].clone();
    assert_eq!(reference["type"], "reference");
    std::fs::remove_file(case.path("world.native")).unwrap();
    let body = job["request"].as_object_mut().unwrap();
    body.remove("program");
    body.remove("items");
    body.insert("package".into(), json!({"directory":"handoff"}));
    body.insert(
        "call".into(),
        json!({"function":"Keep","snapshot":"current.json",
        "arguments":[{"parameter":"x","value":reference}]}),
    );
    let first = plain(&case.json("package-reference.json", &job));
    assert_eq!(first.exit, 0, "{}", first.document);
    assert_eq!(first.document["result"]["value"], reference);
    job["request"]["call"]["arguments"][0]["value"] = first.document["result"]["value"].clone();
    let second = plain(&case.json("package-reference-again.json", &job));
    assert_eq!(second.exit, 0, "{}", second.document);
    assert_eq!(second.document["result"]["value"], reference);
}

/// Review FND-002: valid deep results exceed both former JSON and codec caps.
#[test]
fn review_fix_deep_completed_values_use_actual_depth_policy() {
    fn deep_result(path: &std::path::Path) -> Value {
        let result = fsl_command::command::run(&fsl_command::command::RunRequest {
            limits: CommandRunLimits::default(),
            overrides: RequestOverrides::default(),
            ..fsl_command::command::RunRequest::new(path, &crate::negotiation::Fr290)
        })
        .expect("deep call completes");
        assert_eq!(result.exit_code, 0);
        let bytes = result.outcome.expect("call outcome").to_bytes().unwrap();
        // This regression deliberately exceeds serde's default test-reader cap.
        let mut reader = serde_json::Deserializer::from_slice(&bytes);
        reader.disable_recursion_limit();
        let document: Value = serde::Deserialize::deserialize(&mut reader).unwrap();
        reader.end().unwrap();
        assert_eq!(document["operation"], "execute");
        assert_eq!(document["category"], "success");
        document
    }

    fn source(reference: bool) -> String {
        let profile = if reference { "model" } else { "value" };
        let mut source = format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.{profile}.complete/v1\";\n");
        if reference {
            source.push_str(&format!(
                "model Config = {:?};\n",
                config_domain::PACKAGE_IDENTITY
            ));
        }
        let arguments = if reference {
            "x: Config::ConfigVersion"
        } else {
            ""
        };
        let actual = if reference { "x" } else { "" };
        for index in 0..100 {
            let ty = if index == 0 {
                if reference {
                    "Config::ConfigVersion".to_owned()
                } else {
                    "Integer".to_owned()
                }
            } else {
                format!("D{}", index - 1)
            };
            source.push_str(&format!("record D{index} {{ inner: {ty}; }}\n"));
            let inner = if index == 0 {
                if reference {
                    "x".to_owned()
                } else {
                    "5".to_owned()
                }
            } else {
                format!("Make{}({actual})", index - 1)
            };
            source.push_str(&format!("function Make{index} using v({arguments}): D{index} pure {{ D{index}{{inner: {inner}}} }}\n"));
        }
        source.push_str(&format!(
            "function Deep using v({arguments}): D99 pure {{ Make99({actual}) }}\n"
        ));
        source
    }
    let case = Case::new();
    case.write("deep.native", source(false).as_bytes());
    let document = deep_result(&case.json("deep.json", &request("deep.native", "Deep", &[])));
    let mut leaf = &document["result"]["value"];
    for _ in 0..100 {
        assert_eq!(leaf["type"], "record");
        leaf = &leaf["fields"][0]["value"];
    }
    assert_eq!(leaf, &json!({"type":"integer","value":"5"}));

    let (case, mut job, population) = reference_call_world();
    job["request"].as_object_mut().unwrap().remove("call");
    job["request"]["items"] = json!({"observations":{"current":"current.json"},"selections":[{"call":{
        "function":"Keep","snapshot":"current","arguments":[{"parameter":"x","value":{"each":{"population":population}}}]
    }}]});
    let reference = plain(&case.json("input-reference.json", &job));
    assert_eq!(reference.exit, 0, "{}", reference.document);
    let input = reference.document["items"][0]["result"]["outcome"]["value"].clone();
    case.write("world.native", source(true).as_bytes());
    job["request"].as_object_mut().unwrap().remove("items");
    job["request"]["call"] = json!({"function":"Deep","snapshot":"current.json","arguments":[{"parameter":"x","value":input}]});
    let document = deep_result(&case.json("deep-reference.json", &job));
    let mut leaf = &document["result"]["value"];
    for _ in 0..100 {
        assert_eq!(leaf["type"], "record");
        leaf = &leaf["fields"][0]["value"];
    }
    assert_eq!(leaf, &input);
}

/// Run the owner-maintained corpus in place; the source checkout is never
/// copied into this repository and its refusal snapshots are not the oracle.
#[test]
#[ignore = "make examples-check: external acceptance lane, FSL_RUN_INPUTS_FIXTURES names the authoritative examples/run-inputs directory"]
#[trace("FSpec-FR-550-AC-1", "FR-650-AC-18")]
fn canonical_run_acceptance_values_from_authoritative_examples() {
    let directory = std::path::PathBuf::from(
        std::env::var_os("FSL_RUN_INPUTS_FIXTURES")
            .expect("the acceptance lane supplies its read-only fixture directory"),
    );
    let integer = |value: &str| json!({"type":"integer", "value":value});
    for (case, expected) in [
        ("call-two-arguments", integer("5")),
        ("call-arguments-reordered", integer("5")),
        ("call-big-integer", integer("99999999999999999999999")),
        ("call-negative-integer", integer("-5")),
        ("call-zero-integer", integer("0")),
        ("call-boolean", json!({"type":"boolean","value":true})),
        (
            "call-sequence-at-bound",
            json!({"type":"sequence","elements":[integer("1"),integer("2"),integer("3")]}),
        ),
        (
            "call-sequence-empty",
            json!({"type":"sequence","elements":[]}),
        ),
        ("call-digit-at-max", integer("9")),
        ("call-digit-at-min", integer("0")),
        ("call-tagged-integer", integer("5")),
        (
            "call-tagged-rational",
            json!({"type":"rational","numerator":"2","denominator":"3"}),
        ),
        ("call-tagged-text", json!({"type":"text","value":"hi"})),
        (
            "call-tagged-set-order",
            json!({"type":"set","elements":[integer("1"),integer("3")]}),
        ),
        ("option-engine-interpreter", integer("5")),
        ("option-request-bytes-large", integer("5")),
    ] {
        let path = directory.join("requests").join(format!("{case}.json"));
        let limits = if case == "option-request-bytes-large" {
            CommandRunLimits {
                request_bytes: 100_000,
                ..CommandRunLimits::default()
            }
        } else {
            CommandRunLimits::default()
        };
        let outcome = run(&path, limits, &RequestOverrides::default());
        let document = outcome.expect("execute", "success", 0);
        assert_eq!(document["result"]["value"], expected, "{case}: {document}");
    }
}

/// The public command entry uses the existing plan coordinator and retains
/// distinct passed, refuted and blocked outcomes.
#[test]
#[ignore = "make examples-check: external acceptance lane, FSL_RUN_INPUTS_FIXTURES names the authoritative examples/run-inputs directory"]
#[trace("FSpec-FR-824-AC-1", "FSpec-FR-824-AC-6", "FR-1038-AC-1")]
fn canonical_run_acceptance_plans_retain_dispositions_and_severity() {
    let directory = std::path::PathBuf::from(
        std::env::var_os("FSL_RUN_INPUTS_FIXTURES")
            .expect("the acceptance lane supplies its read-only fixture directory"),
    );
    let temporary = Case::new();
    for (case, status, exit) in [
        ("plan-passes", "passed", 0),
        ("plan-fails", "failed", 10),
        ("plan-blocks", "failed", 22),
        ("plan-null-members-as-absent", "passed", 0),
    ] {
        let originals = directory.join("requests");
        let mut job: Value = serde_json::from_slice(
            &std::fs::read(originals.join(format!("{case}.json")))
                .expect("the authoritative request exists"),
        )
        .expect("the authored request is JSON");
        // Only the private request selects a backend. Its source/model/snapshot
        // files remain in the authoritative read-only checkout.
        let body = &mut job["request"];
        body["requirements"] = json!({"backend":"en-1"});
        for model in body["models"].as_array_mut().unwrap() {
            model["source"]["file"] =
                json!(originals.join(model["source"]["file"].as_str().unwrap()));
        }
        body["program"]["source"]["file"] =
            json!(originals.join(body["program"]["source"]["file"].as_str().unwrap()));
        body["verification_plan"]["initial"] =
            json!(originals.join(body["verification_plan"]["initial"].as_str().unwrap()));
        let outcome = plain(&temporary.json(&format!("{case}.json"), &job));
        let document = &outcome.document["verification_plan"];
        assert_eq!(outcome.exit, exit, "{case}: {document}");
        assert_eq!(document["status"], status, "{case}: {document}");
        let dispositions = document["dispositions"]
            .as_object()
            .expect("one named disposition per plan step");
        assert_eq!(dispositions.len(), 2, "{case}: {document}");
        if case == "plan-passes" || case == "plan-null-members-as-absent" {
            assert!(
                dispositions.values().all(|step| step["status"] == "proved"),
                "{case}: {document}"
            );
        }
        if case == "plan-fails" || case == "plan-blocks" {
            assert_eq!(document["failed_steps"], json!(["low"]), "{document}");
            assert_eq!(dispositions["low"]["status"], "refuted", "{document}");
        }
        if case == "plan-blocks" {
            assert_eq!(dispositions["safe"]["blocked_by"], "low", "{document}");
            assert!(
                dispositions
                    .values()
                    .any(|step| step["status"] == "blocked" && step["result"].is_null()),
                "{document}"
            );
        }
        if case == "plan-fails" {
            assert_eq!(dispositions["safe"]["status"], "proved", "{document}");
        }
        if case == "plan-passes" {
            job["request"]["requirements"]["backend"] = json!("fsl.absent");
            let unknown = plain(&temporary.json("unknown-plan-backend.json", &job));
            assert_eq!(unknown.exit, 20, "{}", unknown.document);
            assert_eq!(
                unknown.document["verification_plan"]["dispositions"]["safe"]["result"]
                    ["diagnostic"]["cause"],
                "unknown-backend",
                "{}",
                unknown.document
            );
        }
    }
}

/// FR-286-AC-5: a completed call writes one `execute` outcome with
/// `result` `completed` and its value, exit 0.
#[test]
#[trace("FR-286-AC-5", "FR-285-AC-1")]
fn a_completed_call_writes_its_value() {
    let (_case, path) = remaining();
    let outcome = plain(&path);
    let document = outcome.expect("execute", "success", 0);
    assert_eq!(
        document["result"],
        json!({"kind": "completed", "value": {"type":"integer", "value": "12"}}),
        "{document}"
    );
    let (_case, path) = packing(
        "IsPacked",
        &[("n", json!({"type":"integer", "value": "7"}))],
    );
    let document = plain(&path);
    assert_eq!(
        document.expect("execute", "success", 0)["result"]["value"],
        json!({"type":"boolean", "value": true})
    );
}

/// A finite-window timestamped clause over stamps 0, 2 and 5 whose
/// `level > 0` atom holds as `levels` says; `missing` leaves the valuation of
/// the atom absent at position 1 (FR-501-AC-4).
fn finite_window(case: &Case, levels: [i64; 3], missing: bool) -> std::path::PathBuf {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile t = \"{STAMPED}\";\n\
         record Reading {{ level: Int[0, 9]; }}\n\
         temporal Seen using t over (r: Reading) clock \"plant-ms\" on origin {{\n\
           eventually[0,5] holds(r.level > 0)\n\
         }}\n"
    );
    case.write("program.native", source.as_bytes());
    let clocks = json!({"plant-ms": {"kind": "timestamped_event", "timestamp_unit": "ms"}});
    let observations: Vec<Value> = [0_u64, 2, 5]
        .into_iter()
        .zip(levels)
        .map(|(stamp, level)| {
            json!({"position": {"sample": {"level": {"integer": level.to_string()}}},
                "stamp": stamp})
        })
        .collect();
    let missing: Vec<Value> = if missing {
        vec![json!({"position": 1, "atom": 1})]
    } else {
        vec![]
    };
    let request = json!({"format": "native-run/1", "request": {"models": [],
        "program": {"source": {"file": "program.native", "authority": "test",
            "identity": "test:finite-window", "document": "FiniteWindow", "formal_revision": 1}},
        "clocks": clocks,
        "clause": {"selection": {"temporal": {"name": "Seen", "trace": {"timestamped": {
            "observations": observations,
            "progress": {"watermark": 5, "completeness": {"complete": {"through": 5}},
                "scope": "closed", "execution": "closed"},
            "lower_boundary": "authoritative-origin",
            "binding": {"profile": STAMPED, "clock": "plant-ms",
                "parameters": clocks["plant-ms"]},
            "missing": missing}}}},
            "observations": {}}}});
    case.json("run.json", &request)
}

/// FR-285-AC-7, AC-12, FR-501-AC-4: a finite-window clause whose valuation is
/// absent is `indeterminate`, exit 11; complete and satisfied it succeeds,
/// exit 0; complete and never satisfied it is a violation, exit 10.
#[test]
#[trace("FR-285-AC-7", "FR-285-AC-12", "FR-501-AC-4")]
fn finite_window_clause_reaches_indeterminate_and_violation() {
    let case = Case::new();
    let open = plain(&finite_window(&case, [0, 0, 0], true));
    let document = open.expect("monitor", "indeterminate", 11);
    let item = &document["items"][0];
    assert_eq!(item["result"], "indeterminate", "{document}");
    assert_eq!(item["cause"]["kind"], "missing-valuation", "{document}");
    let held = plain(&finite_window(&case, [0, 0, 1], false));
    assert_eq!(held.exit, 0, "{}", held.document);
    let failed = plain(&finite_window(&case, [0, 0, 0], false));
    assert_eq!(failed.exit, 10, "{}", failed.document);
}

/// FR-100-AC-5: an unknown function refuses `missing_declaration` at stage
/// `call`, exit 20, naming the function in `details`.
#[test]
#[trace("FR-100-AC-5")]
fn an_unknown_function_refuses_missing_declaration() {
    let (_case, path) = packing("nope", &[]);
    let diagnostic = plain(&path)
        .refused("execute", 20, "missing_declaration")
        .clone();
    assert_eq!(
        diagnostic["details"],
        json!({"function": "nope"}),
        "{diagnostic}"
    );
}

/// FR-100-AC-4: an out-of-range argument (`invalid-value`) and a wrong value
/// kind (`wrong-value-kind`) each refuse `invalid_runtime_input`, exit 20.
#[test]
#[trace("FR-100-AC-4")]
fn call_defects_refuse_invalid_runtime_input() {
    for (function, arguments, cause) in [
        (
            "IsPacked",
            vec![("n", json!({"type":"integer", "value": "11"}))],
            "invalid-value",
        ),
        (
            "IsPacked",
            vec![("n", json!({"type":"boolean", "value": true}))],
            "wrong-value-kind",
        ),
    ] {
        let (_case, path) = packing(function, &arguments);
        let outcome = plain(&path);
        let diagnostic = outcome.refused("execute", 20, "invalid_runtime_input");
        assert_eq!(diagnostic["cause"], cause, "{diagnostic}");
    }
}

/// FR-100-AC-6: a call budget of zero work units ends `incomplete`, exit 22.
#[test]
#[trace("FR-100-AC-6", "FR-285-AC-6")]
fn an_exhausted_call_budget_exits_22() {
    let case = Case::new();
    case.write("packing.fsl", SOURCE.as_bytes());
    let mut exhausted = request(
        "packing.fsl",
        "Remaining",
        &[
            ("total", json!({"type":"integer", "value": "17"})),
            ("held", json!({"type":"integer", "value": "5"})),
        ],
    );
    exhausted["request"]["call"]["accounting"] = json!({"work_units": 0});
    let outcome = plain(&case.json("run.json", &exhausted));
    outcome.expect("execute", "incomplete", 22);
}

/// `--request-bytes` and `--dependent-bytes` (FR-026-AC-4): one byte under the
/// request or source size stops at intake with exit 22 naming the ceiling;
/// the exact size runs.
#[test]
#[trace("FR-026-AC-4")]
fn request_and_dependent_byte_ceilings_are_reached_and_raised() {
    let (_case, path) = remaining();
    let request_size = std::fs::metadata(&path).unwrap().len() as usize;
    let over = run(
        &path,
        CommandRunLimits {
            request_bytes: request_size - 1,
            ..CommandRunLimits::default()
        },
        &RequestOverrides::default(),
    );
    over.expect("execute", "incomplete", 22);
    assert!(
        over.document.to_string().contains("request_bytes"),
        "{}",
        over.document
    );

    let over = run(
        &path,
        CommandRunLimits {
            dependent_bytes: SOURCE.len() - 1,
            ..CommandRunLimits::default()
        },
        &RequestOverrides::default(),
    );
    over.expect("execute", "incomplete", 22);
    assert!(
        over.document.to_string().contains("dependent_bytes"),
        "{}",
        over.document
    );

    let fits = run(
        &path,
        CommandRunLimits {
            request_bytes: request_size,
            dependent_bytes: SOURCE.len(),
        },
        &RequestOverrides::default(),
    );
    fits.expect("execute", "success", 0);
}

/// FR-001-AC-4 and FR-285-AC-5 (`--limit s1.input_bytes=N`): a run whose
/// source is over the S1 byte ceiling refuses `stage_limit_exceeded`
/// naming the setting, exit 22.
#[test]
#[trace("FR-001-AC-4", "FR-285-AC-5")]
fn source_byte_stage_limit_is_reached() {
    let (_case, path) = remaining();
    let limits = std::collections::BTreeMap::from([(fsl_foundation::Setting::S1InputBytes, 1)]);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    let outcome = run(&path, CommandRunLimits::default(), &overrides);
    let diagnostic = outcome.refused("execute", 22, "stage_limit_exceeded");
    assert!(
        diagnostic.to_string().contains("s1.input_bytes"),
        "{diagnostic}"
    );
}

/// FR-640-AC-14 (`--clocks`): a request that carries `clocks` and is also
/// handed the override refuses `invalid-request` at stage `request`, exit 20.
#[test]
#[trace("FR-640-AC-14")]
fn clocks_given_twice_refuse() {
    let case = Case::new();
    let path = finite_window(&case, [0, 0, 1], false);
    let supplied = RawValue::from_string(
        json!({"plant-ms": {"kind": "timestamped_event",
            "timestamp_unit": "ms"}})
        .to_string(),
    )
    .unwrap();
    let overrides = RequestOverrides {
        clocks: Some(&supplied),
        ..RequestOverrides::default()
    };
    let outcome = run(&path, CommandRunLimits::default(), &overrides);
    outcome.refused("execute", 20, "invalid-request");
    assert!(
        outcome.document["last_stage"].is_null(),
        "{}",
        outcome.document
    );
}

/// FR-001-AC-3, AC-8: invalid UTF-8 and NUL sources refuse, exit 20.
#[test]
#[trace("FR-001-AC-3", "FR-001-AC-8")]
fn invalid_utf8_and_nul_sources_refuse() {
    let mut nul = SOURCE.as_bytes().to_vec();
    nul.extend_from_slice(b"\0\n");
    for source in [INVALID_UTF8.to_vec(), nul] {
        let case = Case::new();
        case.write("packing.fsl", &source);
        let path = case.json("run.json", &request("packing.fsl", "Remaining", &[]));
        let outcome = plain(&path);
        outcome.expect("execute", "refusal", 20);
        assert!(
            !outcome.document["diagnostics"]
                .as_array()
                .unwrap()
                .is_empty(),
            "{}",
            outcome.document
        );
    }
}

/// file errors and malformed requests: a missing, a directory and an
/// empty request operand, a missing source, malformed JSON and an unknown
/// member each refuse, exit 20, with one diagnostic.
#[test]
#[trace("FR-286")]
fn odd_operands_and_malformed_requests_refuse() {
    let case = Case::new();
    case.write("packing.fsl", SOURCE.as_bytes());
    std::fs::create_dir_all(case.path("folder")).unwrap();
    let mut unknown = request("packing.fsl", "Remaining", &[]);
    unknown["request"]["extra"] = json!(1);
    for path in [
        case.path("absent.json"),
        case.path("folder"),
        case.write("empty.json", b""),
        case.json("source.json", &request("absent.fsl", "Remaining", &[])),
        case.write("malformed.json", b"[1,"),
        case.json("unknown.json", &unknown),
    ] {
        let outcome = plain(&path);
        outcome.expect("execute", "refusal", 20);
        assert_eq!(
            outcome.document["diagnostics"].as_array().map(Vec::len),
            Some(1),
            "{}: {}",
            path.display(),
            outcome.document
        );
    }
}

/// The single-invariant body an extracted Markdown clause carries.
fn extracted_body() -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {:?};\n\
         invariant ParentOrder using v on Config::ConfigVersion at current {{\n\
         present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber\n\
         }}\n",
        config_domain::PACKAGE_IDENTITY
    )
}

/// A closed `ParentOrder` clause run over the genuine config-version spine,
/// either from a native program or from an extracted Markdown clause.
fn spine_clause(case: &Case, extracted: bool) -> (Value, std::path::PathBuf) {
    use crate::config_version_spine::{spine, Case as Observed};
    spine::write(&case.path(""), Observed::Healthy).expect("observations write");
    let source = |file: &str, identity: &str, document: &str| {
        json!({"file": file, "authority": "agent-ix", "identity": identity,
            "document": document, "formal_revision": 1})
    };
    let program = if extracted {
        case.write(
            "spec.md",
            format!(
                "# Doc\n\n## Invariants\n\n### parent_order\n```ix:native\n{}```\n",
                extracted_body()
            )
            .as_bytes(),
        );
        json!({"source": source("spec.md", "ix://agent-ix/spec", "Doc"),
            "extraction": {"body": {"authority": "agent-ix", "identity": "body", "document": "Body"}},
            "clauses": [{"clause": "parent_order", "package": spine::PACKAGE_IDENTITY}]})
    } else {
        case.write("program.native", spine::unit_text().as_bytes());
        json!({"source": source("program.native", "ix://agent-ix/spec", "Doc")})
    };
    let job = json!({"format": "native-run/1", "request": {
        "models": [{"format": "semantic-ir/2.0.0",
            "source": source("spine-model.semantic-ir.json", "model", "Model")}],
        "program": program,
        "clause": {"selection": {"clause": {"name": "ParentOrder", "observation": "current",
            "self": {"population": format!("ix://{}/config_history", spine::PACKAGE_IDENTITY),
                "key": "child"}, "anchor": {"kind": "handler", "name": "validate"}}},
            "observations": {"current": "spine-snapshot.json"}}}});
    let path = case.json("clause.json", &job);
    (job, path)
}

fn clause_overrides_reach_accounting_and_stages(extracted: bool) {
    let case = Case::new();
    let (job, path) = spine_clause(&case, extracted);
    let control = plain(&path);
    assert_eq!(control.exit, 0, "{}", control.document);

    let accounting = no_work();
    let limited = run(
        &path,
        CommandRunLimits::default(),
        &RequestOverrides {
            accounting: Some(&accounting),
            ..Default::default()
        },
    );
    let document = limited.expect("monitor", "incomplete", 22);
    let cause = &document["items"][0]["cause"];
    assert_eq!(cause["code"], "resource_exhausted", "{document}");
    assert_eq!(cause["setting"], "accounting.work_units", "{document}");
    assert_eq!(cause["field"], "work_units", "{document}");
    assert_eq!(cause["bound"], "0", "{document}");

    let stages = std::collections::BTreeMap::from([(fsl_foundation::Setting::S1InputBytes, 1)]);
    let staged = run(
        &path,
        CommandRunLimits::default(),
        &RequestOverrides {
            limits: Some(&stages),
            ..Default::default()
        },
    );
    let document = staged.expect("monitor", "incomplete", 22);
    let cause = &document["items"][0]["cause"];
    assert_eq!(cause["code"], "stage_limit_exceeded", "{document}");
    assert_eq!(cause["kind"], "input-bytes-exceeded", "{document}");
    assert_eq!(
        document["items"][0]["cause"],
        json!({"code": "stage_limit_exceeded", "kind": "input-bytes-exceeded"}),
        "{document}"
    );

    // A caller's clocks beside the request's own are refused on this path too.
    let mut doubled = job.clone();
    doubled["request"]["clocks"] = json!({});
    let clocks = RawValue::from_string("{}".to_owned()).unwrap();
    run(
        &case.json("clause-clocks.json", &doubled),
        CommandRunLimits::default(),
        &RequestOverrides {
            clocks: Some(&clocks),
            ..Default::default()
        },
    )
    .refused("execute", 20, "invalid-request");

    // Just-enough caller limits (the published defaults, supplied explicitly)
    // leave the result exactly as it is without overrides.
    let enough = std::collections::BTreeMap::from([(
        AccountingSetting::WorkUnits,
        fsl_replay::AccountingLimits::default().0.work_units,
    )]);
    let stages = std::collections::BTreeMap::new();
    let with = run(
        &path,
        CommandRunLimits::default(),
        &RequestOverrides {
            accounting: Some(&enough),
            limits: Some(&stages),
            ..Default::default()
        },
    );
    assert_eq!(with.exit, control.exit, "{}", with.document);
    assert_eq!(with.document, control.document);
}

/// FR-312-AC-9: the request's observation document limit is reported as
/// `observation.input_bytes`, separately from the outer dependent-file limit.
#[test]
#[trace("TC-2982")]
fn clause_observation_document_limit_names_input_bytes() {
    let case = Case::new();
    let (mut job, _) = spine_clause(&case, false);
    let bytes = std::fs::read(case.path("spine-snapshot.json")).unwrap();
    let n = bytes.len() as u64;
    job["request"]["clause"]["observation_limits"] = json!({"document_bytes": n - 1});
    let limited_path = case.json("clause-observation-limited.json", &job);
    let dependent_bytes = CommandRunLimits::default().dependent_bytes;
    assert!(dependent_bytes as u64 > n);
    let limited = run(
        &limited_path,
        CommandRunLimits {
            dependent_bytes,
            ..CommandRunLimits::default()
        },
        &RequestOverrides::default(),
    );
    let document = limited.expect("monitor", "incomplete", 22);
    let item = &document["items"][0];
    assert_eq!(item["result"], "incomplete", "{document}");
    assert_eq!(item["category"], "incomplete", "{document}");
    assert_eq!(item["cause"]["code"], "stage_limit_exceeded", "{document}");
    assert_eq!(item["cause"]["kind"], "input-bytes-exceeded", "{document}");
    assert_eq!(item["cause"]["bound"], (n - 1).to_string(), "{document}");
    assert_eq!(item["cause"]["counter"], n.to_string(), "{document}");
    assert_eq!(
        item["cause"]["setting"], "observation.input_bytes",
        "{document}"
    );
    assert!(document["diagnostics"].as_array().unwrap().is_empty());

    let mut exact = job;
    exact["request"]["clause"]["observation_limits"] = json!({"document_bytes": n});
    let exact_path = case.json("clause-observation-exact.json", &exact);
    assert_eq!(
        plain(&exact_path).exit,
        0,
        "the exact observation bound admits"
    );
}

/// FR-640-AC-14, FR-651-AC-1: an ordinary clause run honors the caller's
/// accounting, S1 stage limits and clocks, and a just-enough limit completes.
#[test]
#[trace("FR-640-AC-14", "FR-651-AC-1")]
fn caller_overrides_reach_ordinary_clause_runs() {
    clause_overrides_reach_accounting_and_stages(false);
}

/// The same caller overrides reach an extracted Markdown clause run.
#[cfg(feature = "filament-extraction")]
#[test]
#[trace("FR-640-AC-14", "FR-651-AC-1")]
fn caller_overrides_reach_extracted_clause_runs() {
    clause_overrides_reach_accounting_and_stages(true);
}
