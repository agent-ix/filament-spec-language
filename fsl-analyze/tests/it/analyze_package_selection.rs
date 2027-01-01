// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-850 (TC-2410): a `native-analyze/1` request that selects a v2 checked
//! package is analyzed from the package bytes alone, equals the request over
//! the source, and refuses malformed or mismatched package input before any
//! engine runs. FR-850-AC-1 is `analyze_request_wire`'s
//! `a_package_selection_analyzes_as_its_source`.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, analyze_under_replay_bytes, below_three, bounded, clause, counter_request,
    counter_request_with, label, package_selection, request_members, Run, Workspace, HANDOFF,
};

fn at_most_two() -> String {
    clause("AtMostTwo", "", "always holds(c.value <= 2)")
}

/// Compile the Counter program with `body` into its FR-517 handoff
/// directory; returns the request members with `package` selecting it and no
/// `program`, and the package bytes.
fn package_request(ws: &Workspace, body: &str, items: Value) -> (Value, Vec<u8>) {
    // Writes the program, model and snapshot files beside the request.
    let _ = counter_request(ws, body, items.clone());
    package_selection(ws, &request_members(Some(items)))
}

/// The handoff file `name` of FR-850's `package` selection.
fn handoff_file(name: &str) -> String {
    format!("{HANDOFF}/{name}")
}

fn analyze_members(ws: &Workspace, name: &str, members: &Value) -> Run {
    let document = json!({"format": "native-analyze/1", "request": members});
    analyze(&ws.write(name, document.to_string().as_bytes()))
}

fn first_diagnostic(run: &Run) -> Value {
    run.document()["diagnostics"][0].clone()
}

/// A package's recorded clocks cannot be restated at analyze request intake.
#[trace("TC-2410", "FR-850-AC-3")]
#[test]
fn a_package_analyze_refuses_request_clocks_before_file_intake() {
    let ws = Workspace::new("package-request-clocks");
    let unavailable = json!({
        "package": {"directory": "absent-handoff"},
        "clocks": {"Bounded": {"kind": "event_position", "sequence_authority": "events"}}
    });
    let run = analyze_members(&ws, "clocks.json", &unavailable);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(run.exit, 20, "{diagnostic}");
    assert_eq!(diagnostic["code"], "invalid-request");
    assert_eq!(run.document()["last_stage"], Value::Null);
    assert!(diagnostic.to_string().contains("clocks"), "{diagnostic}");
    let error = fsl_command::command::analyze(
        &ws.path("clocks.json"),
        &mut crate::analyze_cli_support::Fr290,
        &filament_exact::Cancel::new(),
    )
    .expect_err("clock restatement refuses at request intake");
    assert_eq!(error.value().expect("request refusal")["stage"], "request");

    let mut empty = unavailable;
    empty["clocks"] = json!({});
    let run = analyze_members(&ws, "empty-clocks.json", &empty);
    assert_eq!(first_diagnostic(&run)["code"], "invalid_package");
    assert!(first_diagnostic(&run).to_string().contains("missing-file"));

    let body = format!("record ClockReading {{ ready: Boolean; }}\ntemporal Clocked using ep over (r: ClockReading) clock \"events\" on origin {{ always[0,1] holds(r.ready) }}\n{}", bounded());
    // The source control admits a required clock selection without requesting
    // an engine item; the clock must still be supplied to compilation.
    let source = counter_request(&ws, &body, json!([]));
    let program = std::fs::read_to_string(ws.path("program.fsl")).expect("source program");
    let program = program.replace(
        "profile t0 = \"filament.temporal.infinite-trace/v1\";",
        "profile t0 = \"filament.temporal.infinite-trace/v1\";\nprofile ep = \"filament.temporal.event-position.false-extension/v1\";",
    );
    ws.write("program.fsl", program.as_bytes());
    let mut source: Value =
        serde_json::from_slice(&std::fs::read(&source).expect("source request"))
            .expect("request JSON");
    source["request"]["clocks"] =
        json!({"events": {"kind": "event_position", "sequence_authority": "events"}});
    let source = analyze(&ws.write("source-clocks.json", source.to_string().as_bytes()));
    assert_eq!(source.exit, 0, "{}", source.document());
}

/// FR-850-AC-2: the package route refutes `AtMostTwo` with the source
/// route's counterexample and replay.
#[trace("TC-2410", "FR-850-AC-2")]
#[test]
fn a_package_refutation_equals_the_source_refutation() {
    let body = format!("{}{}{}", bounded(), below_three(), at_most_two());
    let items = json!([{"claim": "AtMostTwo"}]);
    let ws = Workspace::new("package-refutes");
    let source = analyze(&counter_request(&ws, &body, items.clone()));
    let (members, _) = package_request(&ws, &body, items);
    let run = analyze_members(&ws, "analyze-package.json", &members);
    assert_eq!(label(&run.item(0)), "refuted", "{}", run.item(0));
    assert_eq!(
        run.item(0)["counterexample"],
        source.item(0)["counterexample"]
    );
    assert_eq!(run.item(0)["replay"], source.item(0)["replay"]);
    assert_eq!(run.item(0)["replay"]["reproduced"], true);
    assert_eq!(run.exit, source.exit);
}

/// FR-850-AC-3 (negative): bytes the strict reader refuses refuse the whole
/// request `invalid_package` at the request stage, with no item.
#[trace("TC-2410", "FR-850-AC-3")]
#[test]
fn malformed_package_bytes_refuse_invalid_package() {
    let ws = Workspace::new("package-malformed");
    let (members, package) = package_request(&ws, &bounded(), json!([{"claim": "Bounded"}]));
    let good: Value = serde_json::from_slice(&package).expect("package JSON");
    let mut no_entry = good.clone();
    if let Some(entries) = no_entry["source_map"].as_array_mut() {
        entries.remove(0);
    }
    let mut v1 = good;
    v1["contract_version"] = json!("filament.checked-package/v1");
    for (name, bytes) in [
        ("empty", b"{}".to_vec()),
        ("v1", v1.to_string().into_bytes()),
        ("no-entry", no_entry.to_string().into_bytes()),
        ("not-json", b"not json".to_vec()),
    ] {
        ws.write(&handoff_file("checked-package.json"), &bytes);
        let run = analyze_members(&ws, &format!("analyze-{name}.json"), &members);
        let diagnostic = first_diagnostic(&run);
        assert_eq!(
            diagnostic["code"], "invalid_package",
            "{name}: {diagnostic}"
        );
        assert_eq!(run.document()["items"], json!([]), "{name}");
        assert_eq!(run.exit, 20, "{name}");
    }
}

/// FR-850 "Admission" (lead ruling on the handoff selection): a handoff
/// with no `identities.json`, or one the identity reader refuses, refuses
/// the whole request `invalid_package` with a named cause, exit 20, before
/// any item resolves; a present equality file the reader refuses refuses
/// the same way.
#[trace("TC-2410", "FR-850-AC-3")]
#[trace("TC-2966", "FR-850-AC-6", "FSpec-TC-2009", "FSpec-FR-520-AC-7")]
#[test]
fn a_handoff_without_its_identity_rows_refuses_invalid_package() {
    let ws = Workspace::new("package-identities");
    let (members, _) = package_request(&ws, &bounded(), json!([{"claim": "Missing"}]));
    let identities = ws.path(&handoff_file("identities.json"));
    let rows = std::fs::read(&identities).expect("the handoff writes identities.json");
    let equality = ws.path(&handoff_file("equality.json"));
    let equality_rows = std::fs::read(&equality).expect("the handoff writes equality.json");

    std::fs::remove_file(&identities).expect("the identity file is removed");
    let run = analyze_members(&ws, "analyze-no-identities.json", &members);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "invalid_package", "{diagnostic}");
    assert_eq!(diagnostic["cause"], "missing-file", "{diagnostic}");
    assert!(
        diagnostic["message"]
            .as_str()
            .is_some_and(|message| message.contains("identities.json")),
        "{diagnostic}"
    );
    assert_eq!(run.document()["items"], json!([]));
    assert_eq!(run.exit, 20);

    ws.write(&handoff_file("identities.json"), b"not json");
    let run = analyze_members(&ws, "analyze-bad-identities.json", &members);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "invalid_package", "{diagnostic}");
    assert_eq!(diagnostic["cause"], "malformed-file", "{diagnostic}");
    assert_eq!(run.exit, 20);

    ws.write(&handoff_file("identities.json"), &rows);
    ws.write(&handoff_file("equality.json"), b"{}");
    let run = analyze_members(&ws, "analyze-bad-equality.json", &members);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "invalid_package", "{diagnostic}");
    assert_eq!(diagnostic["cause"], "refused-file", "{diagnostic}");
    assert_eq!(run.exit, 20);

    // With both files restored the request is admitted and its unknown
    // claim settles as an item.
    ws.write(&handoff_file("equality.json"), &equality_rows);
    let run = analyze_members(&ws, "analyze-restored.json", &members);
    assert_eq!(
        run.item(0)["record"]["diagnostic"]["cause"],
        "unknown-claim",
        "{}",
        run.document()
    );
}

/// FR-850-AC-4 (negative): compile members beside `package`, missing models
/// and an unrecorded model refuse before any engine runs.
#[trace("TC-2410", "FR-850-AC-4")]
#[test]
fn compile_members_and_mismatched_models_refuse_beside_a_package() {
    let ws = Workspace::new("package-members");
    let (members, _) = package_request(&ws, &bounded(), json!([{"claim": "Bounded"}]));
    let source = request_members(None);
    let mut with_program = members.clone();
    with_program["program"] = source["program"].clone();
    let mut with_library = members.clone();
    with_library["libraries"] =
        json!([{"identity": "test/lib", "source": source["program"]["source"]}]);
    let mut with_division = members.clone();
    with_division["integer_division"] = json!("floor");
    for (member, request) in [
        ("program", with_program),
        ("libraries", with_library),
        ("integer_division", with_division),
    ] {
        let run = analyze_members(&ws, &format!("analyze-{member}.json"), &request);
        let diagnostic = first_diagnostic(&run);
        assert_eq!(
            diagnostic["code"], "invalid-request",
            "{member}: {diagnostic}"
        );
        assert!(
            diagnostic["message"]
                .as_str()
                .is_some_and(|message| message.contains(member)),
            "{member}: {diagnostic}"
        );
        assert_eq!(run.exit, 20, "{member}");
    }
    let mut no_models = members.clone();
    no_models["models"] = json!([]);
    let run = analyze_members(&ws, "analyze-no-models.json", &no_models);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "missing_import", "{diagnostic}");
    assert_eq!(diagnostic["cause"], "missing-selection", "{diagnostic}");
    assert!(
        diagnostic["message"]
            .as_str()
            .is_some_and(|message| message.contains("test/counter")),
        "{diagnostic}"
    );
    assert_eq!(run.exit, 20);

    let mut extra = members;
    let mut entry = extra["models"][0].clone();
    entry["source"]["identity"] = json!("other-model");
    extra["models"].as_array_mut().expect("models").push(entry);
    let run = analyze_members(&ws, "analyze-extra-model.json", &extra);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "invalid_package", "{diagnostic}");
    assert_eq!(
        diagnostic["cause"], "conflicting-definition",
        "{diagnostic}"
    );
    assert_eq!(run.exit, 20);
}

/// FR-850-AC-5 (negative): a name the package does not carry settles that
/// item `unknown-claim`, as the source route does.
#[trace("TC-2410", "FR-850-AC-5")]
#[test]
fn an_unknown_claim_over_a_package_settles_unknown_claim() {
    let ws = Workspace::new("package-unknown-claim");
    let (members, _) = package_request(&ws, &bounded(), json!([{"claim": "Missing"}]));
    let run = analyze_members(&ws, "analyze-missing.json", &members);
    let item = run.item(0);
    assert_eq!(item["category"], "refusal", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_capability",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "unknown-claim",
        "{item}"
    );
    assert_eq!(run.exit, 20);
}

/// Without a recording, the invalid execution instance takes precedence even
/// over an unknown name. A unique temporal declaration still supplies scope.
#[trace("FSpec-FR-520-AC-22", "FSpec-FR-521-AC-2")]
#[test]
fn invalid_execution_instance_preserves_inferred_scope_on_both_routes() {
    let ws = Workspace::new("package-execution-instance-axes");
    let instance = json!({"authority": "runtime-B", "kind": "workflow-instance",
        "identity": [0, 255, 128]});
    let items = json!([
        {"claim": "Bounded", "execution_instance": instance},
        {"claim": "Bounded", "kind": "temporal-satisfaction", "execution_instance": instance},
        {"claim": "CanInc", "execution_instance": instance},
        {"claim": "Missing", "execution_instance": instance}
    ]);
    let source = analyze(&counter_request(&ws, &bounded(), items.clone()));
    let (members, _) = package_request(&ws, &bounded(), items);
    let package = analyze_members(&ws, "analyze-execution-instance.json", &members);
    for run in [&source, &package] {
        assert_eq!(run.exit, 20, "{}", run.document());
        for index in 0..4 {
            let item = run.item(index);
            let diagnostic = &item["record"]["diagnostic"];
            assert_eq!(diagnostic["code"], "invalid_runtime_input", "{item}");
            assert_eq!(diagnostic["cause"], "invalid-value", "{item}");
            assert_eq!(
                diagnostic["detail"]["member"], "execution_instance",
                "{item}"
            );
            assert!(item["request"].is_null(), "{item}");
            if index < 2 {
                assert_eq!(
                    item["axes"],
                    json!({"activation": "unavailable", "execution": null,
                        "truth": null, "settlement": "unavailable"}),
                    "{item}"
                );
            } else {
                assert!(item.get("axes").is_none(), "{item}");
            }
        }
    }
}

/// The same unpublished option prevents either request from being echoed.
/// Only the inferred temporal capability has an activation scope.
#[trace("FSpec-FR-521-AC-2")]
#[test]
fn unknown_option_preserves_the_resolved_claim_scope_on_both_routes() {
    let ws = Workspace::new("package-option-axes");
    let items = json!([
        {"claim": "Bounded", "backend": "en-1", "options": {"alpha": "2"}},
        {"claim": "CanInc", "kind": "operation-contract",
            "backend": "en-1", "options": {"alpha": "2"}}
    ]);
    let source = analyze(&counter_request(&ws, &bounded(), items.clone()));
    let (members, _) = package_request(&ws, &bounded(), items);
    let package = analyze_members(&ws, "analyze-option.json", &members);
    for run in [&source, &package] {
        let temporal = run.item(0);
        let contract = run.item(1);
        for item in [&temporal, &contract] {
            assert_eq!(
                item["record"]["diagnostic"]["cause"], "unknown-option",
                "{item}"
            );
            assert!(item["request"].is_null(), "{item}");
        }
        assert_eq!(
            temporal["axes"],
            json!({"activation": "unavailable", "execution": null,
                "truth": null, "settlement": "unavailable"}),
            "{temporal}"
        );
        assert!(contract.get("axes").is_none(), "{contract}");
    }
}

/// FR-940-AC-1 and AC-3: the package route's `BarePackage` reads the same
/// facts through `AnalysisView` as the source route's `AdmittedPackageRead`
/// of the compiled package, so a `package` request is no longer
/// refused as not implemented and its items equal the source route's.
#[trace("TC-2620", "FR-940-AC-1", "FR-940-AC-3")]
#[test]
fn a_package_request_reads_the_source_route_facts_through_the_view() {
    let body = format!("{}{}{}", bounded(), below_three(), at_most_two());
    let items = json!([{"claim": "Bounded"}, {"claim": "BelowThree"}, {"claim": "AtMostTwo"}]);
    let ws = Workspace::new("package-view");
    let source = analyze(&counter_request(&ws, &body, items.clone()));
    let (members, _) = package_request(&ws, &body, items);
    let run = analyze_members(&ws, "analyze-view.json", &members);
    assert!(
        !run.document().to_string().contains("not-yet-implemented"),
        "{}",
        run.document()
    );
    assert_eq!(run.document()["items"], source.document()["items"]);
    assert_eq!(run.exit, source.exit);
}

fn not_above_three() -> &'static str {
    "invariant NotAboveThree using v on M::Counter at current { self.value <= 3 }\n"
}

/// FR-940-AC-4: analysis from source decides the temporal, refuted and
/// invariant items over its compiled package, and no record is `unsupported`
/// for a fact the package bytes lack.
#[trace("TC-2958", "FR-940-AC-4")]
#[test]
fn source_analysis_decides_every_family_over_its_checked_graph() {
    let body = format!("{}{}{}", bounded(), at_most_two(), not_above_three());
    let items = json!([{"claim": "Bounded"}, {"claim": "AtMostTwo"}, {"claim": "NotAboveThree"}]);
    let ws = Workspace::new("source-route-families");
    let run = analyze(&counter_request(&ws, &body, items));
    assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
    assert_eq!(label(&run.item(1)), "refuted", "{}", run.document());
    assert_eq!(run.item(1)["replay"]["reproduced"], true);
    assert_eq!(label(&run.item(2)), "proved", "{}", run.document());
    assert_eq!(
        run.item(2)["record"]["basis"]["type"],
        "exhaustive",
        "{}",
        run.document()
    );
    for index in 0..3 {
        assert_ne!(label(&run.item(index)), "unsupported", "{}", run.document());
    }
}

/// FR-940-AC-5: the package route reaches the invariant and model-check
/// evaluators through their package forms with the source route's records.
#[trace("TC-2958", "FR-940-AC-5")]
#[test]
fn the_package_route_reaches_the_source_checked_evaluators() {
    let body = format!("{}{}{}", bounded(), at_most_two(), not_above_three());
    let items = json!([{"claim": "NotAboveThree"}, {"claim": "AtMostTwo"}]);
    let ws = Workspace::new("package-route-evaluators");
    let source = analyze(&counter_request(&ws, &body, items.clone()));
    let (members, _) = package_request(&ws, &body, items);
    let run = analyze_members(&ws, "analyze-evaluators.json", &members);
    assert_eq!(
        run.item(0)["record"],
        source.item(0)["record"],
        "{}",
        run.document()
    );
    assert_eq!(
        run.item(1)["record"],
        source.item(1)["record"],
        "{}",
        run.document()
    );
    assert_eq!(
        run.item(1)["counterexample"],
        source.item(1)["counterexample"]
    );
    assert_eq!(run.item(1)["replay"], source.item(1)["replay"]);
    assert_eq!(run.item(1)["replay"]["reproduced"], true);
}

/// FR-940-AC-6: every item family settles equally on both routes, and a
/// package the strict reader refuses settles no
/// item and is never analyzed from source instead.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn a_refused_package_never_falls_back_to_source() {
    let families = format!("{}{}{}", bounded(), at_most_two(), not_above_three());
    let all = json!([{"claim": "Bounded"}, {"claim": "AtMostTwo"}, {"claim": "NotAboveThree"}]);
    let ws = Workspace::new("package-equal-families");
    let source = analyze(&counter_request(&ws, &families, all.clone()));
    let (members, _) = package_request(&ws, &families, all);
    let package = analyze_members(&ws, "analyze-families.json", &members);
    assert_eq!(package.document()["items"], source.document()["items"]);
    for index in 0..3 {
        assert_ne!(
            label(&package.item(index)),
            "unsupported",
            "{}",
            package.document()
        );
    }
    let body = format!("{}{}", bounded(), not_above_three());
    let items = json!([{"claim": "NotAboveThree"}]);
    let ws = Workspace::new("package-no-fallback");
    let (members, _) = package_request(&ws, &body, items);
    ws.write(&handoff_file("checked-package.json"), b"{}");
    let run = analyze_members(&ws, "analyze-refused.json", &members);
    assert_eq!(run.exit, 20, "{}", run.document());
    assert!(
        run.document()["items"]
            .as_array()
            .is_some_and(Vec::is_empty),
        "{}",
        run.document()
    );
    assert_eq!(
        run.document()["last_stage"],
        Value::Null,
        "{}",
        run.document()
    );
    assert_eq!(
        first_diagnostic(&run)["code"],
        "invalid_package",
        "{}",
        run.document()
    );
}

/// FR-850-AC-6 (the cases the admission tests above leave): an identity file
/// with a foreign `format` refuses `invalid_package`/`unknown-format`, and a
/// handoff with no `equality.json` of a package holding an equality
/// application refuses `invalid_package`/`missing-file`.
#[trace("TC-2966", "FR-850-AC-6")]
#[test]
fn a_foreign_identity_format_and_an_absent_equality_file_refuse_invalid_package() {
    let ws = Workspace::new("package-handoff-identities");
    let (members, _) = package_request(&ws, &bounded(), json!([{"claim": "Bounded"}]));
    let identities = ws.path(&handoff_file("identities.json"));
    let rows = std::fs::read(&identities).expect("the handoff writes identities.json");

    let mut foreign: Value = serde_json::from_slice(&rows).expect("identities JSON");
    foreign["format"] = json!("filament.checked-handoff.identities/0");
    ws.write(
        &handoff_file("identities.json"),
        foreign.to_string().as_bytes(),
    );
    let run = analyze_members(&ws, "analyze-foreign-identities.json", &members);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "invalid_package", "{diagnostic}");
    assert_eq!(diagnostic["cause"], "unknown-format", "{diagnostic}");
    assert_eq!(run.document()["items"], json!([]));
    assert_eq!(run.exit, 20);

    // The Counter package holds the `Inc` postcondition's equality
    // application, so its equality rows are required (FR-850-AC-10).
    ws.write(&handoff_file("identities.json"), &rows);
    std::fs::remove_file(ws.path(&handoff_file("equality.json"))).expect("remove equality");
    let run = analyze_members(&ws, "analyze-no-equality.json", &members);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "invalid_package", "{diagnostic}");
    assert_eq!(diagnostic["cause"], "missing-file", "{diagnostic}");
    assert_eq!(run.document()["items"], json!([]));
    assert_eq!(run.exit, 20);
}

/// FSpec FR-520-AC-7: the `package` member is the closed `{directory}`
/// selection; the package file spelling `{file}` refuses `invalid-request`
/// naming `file`.
#[trace("FSpec-TC-2009", "FSpec-FR-520-AC-7")]
#[test]
fn a_package_selection_names_a_directory_not_a_file() {
    let ws = Workspace::new("package-selection-directory");
    let (members, _) = package_request(&ws, &bounded(), json!([{"claim": "Bounded"}]));
    let run = analyze_members(&ws, "analyze-directory.json", &members);
    assert_eq!(run.exit, 0, "{}", run.document());

    let mut file = members;
    file["package"] = json!({"file": handoff_file("checked-package.json")});
    let run = analyze_members(&ws, "analyze-file.json", &file);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "invalid-request", "{diagnostic}");
    assert!(diagnostic.to_string().contains("file"), "{diagnostic}");
    assert_eq!(run.exit, 20);
}

fn reach_three() -> &'static str {
    "possible ReachThree using v over (c: M::Counter) { c.value = 3 }\n"
}

/// FR-255-AC-79: a claim whose replay reads a package of more than 1 MiB
/// proves at the default limits, and not under a 1 MiB `replay.input_bytes`.
#[trace("FR-255-AC-79")]
#[test]
fn a_claim_over_a_package_above_one_mebibyte_proves_at_the_default_limits() {
    let mut body = reach_three().to_owned();
    for at in 0..120 {
        body.push_str(&format!(
            "function Unused{at} using v(n: Int[0, 9]): Boolean pure {{ n <= 9 and n >= {} }}\n",
            at % 10
        ));
    }
    let items = json!([{"claim": "ReachThree"}]);
    let ws = Workspace::new("package-above-one-mebibyte");
    let source = counter_request(&ws, &body, items);
    let source_run = analyze(&source);
    assert_eq!(
        label(&source_run.item(0)),
        "proved",
        "{}",
        source_run.item(0)
    );
    assert_eq!(source_run.exit, 0);
    let mut compiled = request_members(None);
    compiled
        .as_object_mut()
        .expect("members")
        .retain(|name, _| matches!(name.as_str(), "models" | "program"));
    let compile = json!({"format": "native-compile/1", "request": compiled});
    let compile = ws.write("compile.json", compile.to_string().as_bytes());
    let bytes = fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&compile))
        .map(|outcome| outcome.package_bytes().len())
        .expect("the program compiles");
    assert!(
        (1 << 20..1 << 24).contains(&bytes),
        "the package has {bytes} bytes"
    );
    let bounded = analyze_under_replay_bytes(&source, 1 << 20);
    assert_ne!(label(&bounded.item(0)), "proved", "{}", bounded.document());
}

/// FR-126-AC-37, FR-169-AC-21: the four claims of one request read one
/// expansion of each of the Counter's four states, on the source route and over
/// the selected package, and their certificate checkers read one of their own.
#[trace("FR-126-AC-37", "FR-169-AC-21")]
#[test]
fn the_claims_of_a_request_expand_each_state_once_for_engines_and_once_for_checkers() {
    use fsl_eval::simulation::model::{take_expansion_counts, ExpansionCounts};
    let reach = "possible ReachTwo using v over (c: M::Counter) { c.value = 2 }\n";
    let not_four = clause("NotFour", "", "always holds(c.value < 4)");
    let body = format!("{}{not_four}{}{reach}", bounded(), reach_three());
    let claims = ["Bounded", "NotFour", "ReachThree", "ReachTwo"];
    let run_of = |route: &str, claims: &[&str]| {
        let ws = &Workspace::new(&format!("shared-expansions-{route}-{}", claims.join("-")));
        let items = claims.iter().map(|claim| json!({"claim": claim})).collect();
        let _ = take_expansion_counts();
        let run = match route {
            "source" => analyze(&counter_request(ws, &body, items)),
            _ => {
                let (members, _) = package_request(ws, &body, items);
                let _ = take_expansion_counts();
                analyze_members(ws, "analyze-shared.json", &members)
            }
        };
        for (at, claim) in claims.iter().enumerate() {
            let item = run.item(at);
            assert_eq!(label(&item), "proved", "{route} {claim}: {item}");
            assert_eq!(item["record"]["certification"], "certified", "{item}");
        }
        take_expansion_counts()
    };
    for route in ["source", "package"] {
        let mut alone = ExpansionCounts::default();
        for claim in claims {
            let counts = run_of(route, &[claim]);
            assert_eq!(counts.engine_generated, 4, "{route} {claim}: {counts:?}");
            assert_eq!(counts.checker_generated, 4, "{route} {claim}: {counts:?}");
            alone.engine_read += counts.engine_read;
            alone.checker_read += counts.checker_read;
        }
        assert_eq!(
            run_of(route, &claims),
            ExpansionCounts {
                engine_generated: 4,
                engine_read: alone.engine_read + 3 * 4,
                checker_generated: 4,
                checker_read: alone.checker_read + 3 * 4,
            },
            "{route}"
        );
    }
}

#[trace("FR-125-AC-9", "FR-940-AC-61", "FR-169-AC-20")]
#[test]
fn compatible_clauses_reuse_preparation_on_source_and_package_routes() {
    use fsl_eval::simulation::model::take_preparation_counts;

    let body = format!(
        "{}{}",
        bounded(),
        clause("NotFour", "", "always holds(c.value < 4)")
    );
    for package in [false, true] {
        for checked in [false, true] {
            let run_of = |names: &[&str]| {
                let ws = Workspace::new(&format!("prepare-{package}-{checked}-{}", names.len()));
                let items = names.iter().map(|claim| json!({"claim": claim})).collect();
                let mut members = request_members(Some(items));
                if checked {
                    members["evidence"] = json!("checked");
                }
                let path = crate::analyze_cli_support::counter_request_with(
                    &ws, &body, members.clone(),
                );
                let package_members = package.then(|| package_selection(&ws, &members).0);
                let _ = take_preparation_counts();
                let run = match package_members {
                    Some(members) => analyze_members(&ws, "package-preparation.json", &members),
                    None => analyze(&path),
                };
                for position in 0..names.len() {
                    assert_eq!(label(&run.item(position)), "proved", "{}", run.document());
                }
                take_preparation_counts()
            };
            let single = run_of(&["Bounded"]);
            let many = run_of(&["Bounded", "NotFour"]);
            eprintln!("package={package} checked={checked} single={single:?} many={many:?}");
            assert!(many.root_sets_reused > single.root_sets_reused);
        }
    }
}

/// FR-940-AC-11: the four state-graph claims, one of each form, with an
/// `always possible` claim written without `from`.
fn state_graph_claims() -> &'static str {
    concat!(
        "possible ReachThree using v over (c: M::Counter) { c.value = 3 }\n",
        "always possible Back using v over (c: M::Counter) { c.value = 0 }\n",
        "always possible FromOne using v over (c: M::Counter) from (c.value = 1) { c.value = 0 }\n",
        "unique path Straight using v over (c: M::Counter) from (c.value = 0) to (c.value = 1);\n",
    )
}

/// FR-850-AC-7 and FR-940-AC-7: the package names its invariant and
/// state-graph claims in FSpec FR-322's `claim_names`, the package route
/// resolves them through it with the source route's records, an absent name
/// is `unknown-claim`, and an uncovered or duplicate name table refuses the
/// request before any engine runs.
#[trace(
    "TC-2967",
    "FSpec-TC-2011",
    "FR-850-AC-7",
    "FR-940-AC-7",
    "FSpec-FR-322-AC-457"
)]
#[test]
fn package_claims_resolve_through_the_claim_name_table() {
    let body = format!("{}{}{}", bounded(), not_above_three(), reach_three());
    let items = json!([{"claim": "NotAboveThree"}, {"claim": "ReachThree"}, {"claim": "Missing"}]);
    let ws = Workspace::new("package-claim-names");
    let source = analyze(&counter_request(&ws, &body, items.clone()));
    let (members, _) = package_request(&ws, &body, items);
    let package_path = ws.path(&handoff_file("checked-package.json"));
    let package: Value =
        serde_json::from_slice(&std::fs::read(&package_path).expect("package")).expect("JSON");
    let rows = package["claim_names"].as_array().expect("claim_names rows");
    let names: Vec<&Value> = rows.iter().map(|row| &row["qualified_name"]).collect();
    assert!(names.contains(&&json!(["NotAboveThree"])), "{rows:?}");
    assert!(names.contains(&&json!(["ReachThree"])), "{rows:?}");

    let run = analyze_members(&ws, "analyze-claim-names.json", &members);
    for index in 0..2 {
        assert_eq!(
            run.item(index)["record"],
            source.item(index)["record"],
            "{index}"
        );
    }
    assert_eq!(
        run.item(2)["record"]["diagnostic"]["cause"],
        "unknown-claim",
        "{}",
        run.item(2)
    );

    let reach = rows
        .iter()
        .find(|row| row["qualified_name"] == json!(["ReachThree"]))
        .expect("the ReachThree row")
        .clone();
    let mut uncovered = package.clone();
    uncovered["claim_names"] = json!([reach.clone()]);
    std::fs::write(&package_path, uncovered.to_string()).expect("write");
    let run = analyze_members(&ws, "analyze-uncovered.json", &members);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "invalid_package", "{diagnostic}");
    assert_eq!(run.document()["items"], json!([]));

    let mut duplicate = package;
    for row in duplicate["claim_names"].as_array_mut().expect("rows") {
        row["qualified_name"] = json!(["ReachThree"]);
        row["name"] = json!("ReachThree");
    }
    std::fs::write(&package_path, duplicate.to_string()).expect("write");
    let run = analyze_members(&ws, "analyze-duplicate.json", &members);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "ambiguous_declaration", "{diagnostic}");
    assert_eq!(diagnostic["cause"], "ambiguous-name", "{diagnostic}");
}

/// FR-940-AC-11: the four state-graph claims, one of each form, settle over
/// a package with the source route's records, witnesses or counterexamples,
/// replays and certificates, and no package-route record is `unsupported`.
#[trace("TC-3034", "FR-940-AC-11", "FR-940-AC-39")]
#[test]
fn a_package_state_graph_claim_settles_as_its_source_claim() {
    let body = format!("{}{}", bounded(), state_graph_claims());
    let names = ["ReachThree", "Back", "FromOne", "Straight"];
    let items = json!(names.map(|name| json!({"claim": name})));
    let ws = Workspace::new("package-state-graph");
    let source = analyze(&counter_request(&ws, &body, items.clone()));
    let (members, _) = package_request(&ws, &body, items);
    let run = analyze_members(&ws, "analyze-state-graph.json", &members);
    for (index, name) in names.iter().enumerate() {
        assert_eq!(
            run.item(index),
            source.item(index),
            "{name}: {}",
            run.document()
        );
        assert!(
            !run.item(index).to_string().contains("unsupported"),
            "{name}: {}",
            run.item(index)
        );
    }
    for member in ["items", "aggregate", "last_stage", "category"] {
        assert_eq!(
            run.document()[member],
            source.document()[member],
            "{member}"
        );
    }
    assert_eq!(run.exit, source.exit);
}

/// FR-940-AC-31: payload-bearing source unions survive both analyze claim
/// forms across the source and admitted package routes.
#[trace("TC-2958", "TC-3034", "FR-940-AC-31")]
#[test]
fn payload_union_in_invariant_and_state_graph_claim_match_across_routes() {
    let body = format!(
        "{}union Reading {{ Raw(Integer), Wide(Int[0, 9]) }}\n\
         invariant ReadingInvariant using v on M::Counter at current {{\
           case Reading::Raw(self.value) {{ Raw(n): n <= 3; Wide(n): n = 0; }}\
         }}\n\
         possible ReadingReach using v over (c: M::Counter) {{\
           case Reading::Wide(c.value) {{ Raw(n): false; Wide(n): n = 3; }}\
         }}\n",
        bounded()
    );
    let items = json!([{"claim": "ReadingInvariant"}, {"claim": "ReadingReach"}]);
    let ws = Workspace::new("package-payload-union-claims");
    let source = analyze(&counter_request(&ws, &body, items.clone()));
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(label(&source.item(0)), "proved", "{}", source.item(0));
    assert_eq!(label(&source.item(1)), "proved", "{}", source.item(1));

    let (members, _) = package_request(&ws, &body, items);
    let package = analyze_members(&ws, "analyze-payload-union.json", &members);
    assert_eq!(
        package.document()["items"],
        source.document()["items"],
        "package: {}; source: {}",
        package.document(),
        source.document()
    );
    for index in 0..2 {
        assert_eq!(
            label(&package.item(index)),
            "proved",
            "{}",
            package.item(index)
        );
    }
    assert_eq!(package.exit, source.exit);
}

/// FR-940-AC-11 under `reductions.partial_order`: the four state-graph
/// claims and a refuted and a proved temporal claim of the same unit settle
/// over the package with the source route's whole item, reduced state counts,
/// counterexample, replay and certificate included, and none settles
/// `unsupported`: the package route derives the operation footprints and the
/// atom reads through the evaluator port.
#[trace("TC-3034", "FR-940-AC-11")]
#[test]
fn a_package_partial_order_run_settles_as_its_source_run() {
    let body = format!("{}{}{}", bounded(), at_most_two(), state_graph_claims());
    let names = [
        "ReachThree",
        "Back",
        "FromOne",
        "Straight",
        "Bounded",
        "AtMostTwo",
    ];
    let items = json!(names.map(|name| json!({
        "claim": name,
        "reductions": {"partial_order": true}
    })));
    let ws = Workspace::new("package-partial-order");
    let source = analyze(&counter_request(&ws, &body, items.clone()));
    let (members, _) = package_request(&ws, &body, items);
    let run = analyze_members(&ws, "analyze-partial-order.json", &members);
    for (index, name) in names.iter().enumerate() {
        assert_eq!(
            run.item(index),
            source.item(index),
            "{name}: {}",
            run.document()
        );
        assert!(
            !run.item(index).to_string().contains("unsupported"),
            "{name}: {}",
            run.item(index)
        );
    }
    assert_eq!(label(&run.item(5)), "refuted", "{}", run.item(5));
    assert_eq!(run.item(5)["replay"]["reproduced"], true);
    for member in ["items", "aggregate", "last_stage", "category"] {
        assert_eq!(
            run.document()[member],
            source.document()[member],
            "{member}"
        );
    }
    assert_eq!(run.exit, source.exit);
}

/// FR-850-AC-7, FR-940 (review round 1): an `invariant` state clause is
/// named by its `claim_names` row, so a request naming it over the package
/// is never settled `unknown-claim` while the source route decides it: it
/// settles with the source route's document, member by member.
#[trace("TC-2410", "FR-850-AC-5")]
#[trace("TC-2958", "FR-940-AC-6")]
#[trace("TC-2967", "FR-850-AC-7")]
#[test]
fn an_invariant_named_over_a_package_is_never_an_unknown_claim() {
    let items = json!([{"claim": "NotAboveThree"}]);
    let ws = Workspace::new("package-invariant-name");
    let source = analyze(&counter_request(&ws, not_above_three(), items.clone()));
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    let (members, _) = package_request(&ws, not_above_three(), items);
    let run = analyze_members(&ws, "analyze-invariant.json", &members);
    assert!(
        !run.document().to_string().contains("unknown-claim"),
        "{}",
        run.document()
    );
    for member in ["items", "aggregate", "last_stage", "category", "registry"] {
        assert_eq!(
            run.document()[member],
            source.document()[member],
            "{member}: {}",
            run.document()
        );
    }
    assert_eq!(run.exit, source.exit);
}

/// FR-962-AC-1: package `claim_names` resolves named operation clauses
/// to their claim occurrence, and the admitted requirement row gives the item:
/// it reaches `contract-checker` alone and, over an unbounded subject, settles
/// `requires_bound` exactly as the source route settles it.
#[trace("TC-2702", "FR-962-AC-1")]
#[test]
fn named_operation_clauses_resolve_over_a_package() {
    for (name, clause) in [
        (
            "Keeps",
            "post Keeps using v on M::Counter::setTo { self.value = n }\n",
        ),
        (
            "CanSet",
            "pre CanSet using v on M::Counter::setTo { true }\n",
        ),
    ] {
        let items = json!([{"claim": name}]);
        let ws = Workspace::new(&format!("package-operation-clause-{name}"));
        let request = crate::analyze_cli_support::request_over(
            &ws,
            &crate::counter::unit_text(&format!("{}{clause}", crate::counter::CONTRACT)),
            &crate::counter::document_with_ranged_parameter(),
            &[crate::analyze_cli_support::counter_snapshot(&[("a", 0)])],
            json!({"items": items.clone()}),
        );
        let source = analyze(&request);
        let (members, _) = package_selection(&ws, &request_of(&request));
        let run = analyze_members(&ws, &format!("analyze-{name}.json"), &members);
        let item = run.item(0);
        assert_eq!(item["claim_name"], name, "{item}");
        assert_eq!(claim_ordinal(&item), json!(0), "{item}");
        assert_eq!(
            item["request"]["candidates"]["backends"],
            json!(["contract-checker"]),
            "{item}"
        );
        assert_eq!(
            item["record"]["diagnostic"]["cause"], "requires-bound",
            "{item}"
        );
        assert_eq!(item, source.item(0), "{}", run.document());
        assert_eq!(run.exit, source.exit, "{}", run.document());
    }
}

/// FR-104-AC-6: two operation-contract claims that share one structural node
/// keep their own claim occurrence ordinals, in source order, when their
/// names resolve over a package. The later name must not fall back to the
/// first state clause on that node, and each settles as the source route
/// settles the same name.
#[trace("TC-461", "FR-104-AC-6")]
#[test]
fn shared_operation_contract_node_keeps_each_named_occurrence() {
    let body = concat!(
        "post First using v on M::Counter::setTo { self.value = n }\n",
        "post Second using v on M::Counter::setTo { self.value = n }\n",
    );
    let items = json!([{"claim": "First"}, {"claim": "Second"}]);
    let ws = Workspace::new("package-shared-operation-contract-node");
    let request = crate::analyze_cli_support::request_over(
        &ws,
        &crate::counter::unit_text(&format!("{}{body}", crate::counter::CONTRACT)),
        &crate::counter::document_with_ranged_parameter(),
        &[crate::analyze_cli_support::counter_snapshot(&[("a", 0)])],
        json!({"items": items.clone()}),
    );
    let source = analyze(&request);
    let (members, package_bytes) = package_selection(&ws, &request_of(&request));
    let package: Value = serde_json::from_slice(&package_bytes).expect("checked package JSON");
    let rows = package["claim_names"].as_array().expect("claim_names rows");
    let first = rows
        .iter()
        .find(|row| row["name"] == "First")
        .expect("First claim-name row");
    let second = rows
        .iter()
        .find(|row| row["name"] == "Second")
        .expect("Second claim-name row");
    assert_eq!(first["declaration"], second["declaration"]);
    assert_eq!(first["occurrence"]["ordinal"], 0);
    assert_eq!(second["occurrence"]["ordinal"], 1);

    for (index, expected_ordinal) in [0, 1].into_iter().enumerate() {
        let item = source.item(index);
        assert_eq!(item["claim_name"], items[index]["claim"]);
        assert_eq!(claim_ordinal(&item), json!(expected_ordinal));
        let mut selected = members.clone();
        selected["items"] = json!([items[index].clone()]);
        let run = analyze_members(&ws, &format!("analyze-shared-{index}.json"), &selected);
        let selected_item = run.item(0);
        assert_eq!(selected_item["claim_name"], items[index]["claim"]);
        assert_eq!(claim_ordinal(&selected_item), json!(expected_ordinal));
        assert_eq!(
            selected_item["request"]["claim"], item["request"]["claim"],
            "{selected_item}"
        );
        assert_eq!(selected_item["record"], item["record"], "{selected_item}");
    }
    let run = analyze_members(&ws, "analyze-shared-both.json", &members);
    assert_eq!(
        run.document()["items"],
        source.document()["items"],
        "{}",
        run.document()
    );
    assert_eq!(run.exit, source.exit, "{}", run.document());
}

/// FR-850 "Admission" (FSpec FR-520): an absent handoff directory, and a
/// handoff with no `checked-package.json`, refuse the request
/// `invalid_package`/`missing-file` at the request stage, exit 20.
#[trace("TC-2410", "FR-850-AC-3")]
#[trace("TC-2966", "FR-850-AC-6")]
#[test]
fn an_absent_handoff_or_package_file_refuses_missing_file() {
    let ws = Workspace::new("package-absent");
    let (members, _) = package_request(&ws, &bounded(), json!([{"claim": "Missing"}]));
    let mut elsewhere = members.clone();
    elsewhere["package"] = json!({"directory": "no-such-handoff"});
    std::fs::remove_file(ws.path(&handoff_file("checked-package.json")))
        .expect("the package file is removed");
    for (name, request) in [("no-directory", &elsewhere), ("no-package", &members)] {
        let run = analyze_members(&ws, &format!("analyze-{name}.json"), request);
        let diagnostic = first_diagnostic(&run);
        assert_eq!(
            diagnostic["code"], "invalid_package",
            "{name}: {diagnostic}"
        );
        assert_eq!(diagnostic["cause"], "missing-file", "{name}: {diagnostic}");
        assert_eq!(run.document()["items"], json!([]), "{name}");
        assert_eq!(run.exit, 20, "{name}");
    }
}

/// FR-940-AC-8, FR-940-AC-12 and FSpec FR-322-AC-459: claim names and every
/// other declaration's name are one namespace, and the later declaration in
/// source order is the one refused. A source unit declaring the temporal
/// clause `Bounded` and the state-graph claim `Bounded`, in either order, is
/// refused `ambiguous_declaration`/`ambiguous-name` at the later name before
/// any item is analyzed (exit 20, category `refusal`, last stage `S3`).
#[trace("TC-2970", "FR-940-AC-8", "FSpec-TC-2012", "FSpec-FR-322-AC-459")]
#[trace("TC-3034", "FR-940-AC-12")]
#[test]
fn a_name_in_both_name_tables_is_refused_at_the_source_route() {
    let claim = "possible Bounded using v over (c: M::Counter) { c.value = 3 }\n";
    let orders = [
        ("temporal-first", format!("{}{claim}", bounded())),
        ("claim-first", format!("{claim}{}", bounded())),
    ];
    for (name, body) in orders {
        let ws = Workspace::new(&format!("claim-name-namespace-source-{name}"));
        let run = analyze(&counter_request(&ws, &body, json!([{"claim": "Bounded"}])));
        let document = run.document();
        let diagnostic = first_diagnostic(&run);
        assert_eq!(
            diagnostic["code"], "ambiguous_declaration",
            "{name}: {document}"
        );
        assert_eq!(diagnostic["cause"], "ambiguous-name", "{name}: {document}");
        assert_eq!(run.exit, 20, "{name}: {document}");
        assert_eq!(document["category"], "refusal", "{name}: {document}");
        assert_eq!(document["last_stage"], "S3", "{name}: {document}");
        assert_eq!(document["items"], json!([]), "{name}: {document}");
        let text = std::fs::read_to_string(ws.path("program.fsl")).expect("the unit");
        let later = text.rfind("Bounded").expect("the later name");
        assert_eq!(
            (
                diagnostic["locus"]["start"].as_u64(),
                diagnostic["locus"]["end"].as_u64()
            ),
            (Some(later as u64), Some((later + "Bounded".len()) as u64)),
            "{name}: located at the later declaration's name: {document}"
        );
    }
}

/// FR-940-AC-12, package half: a package whose `claim_names` row is renamed
/// to a `temporal_clause_names` row's name is refused the same at that row
/// (`details.path` `/claim_names/{i}/name`) before any engine runs; with
/// distinct names both resolve.
#[trace("TC-3034", "FR-940-AC-12")]
#[test]
fn a_name_in_both_name_tables_is_refused_at_the_package_route() {
    let items = json!([{"claim": "Bounded"}, {"claim": "ReachThree"}]);
    let ws = Workspace::new("claim-name-namespace-package");
    let body = format!("{}{}", bounded(), reach_three());
    let source = analyze(&counter_request(&ws, &body, items.clone()));
    let (members, _) = package_request(&ws, &body, items);
    let run = analyze_members(&ws, "analyze-distinct.json", &members);
    for index in 0..2 {
        assert_eq!(
            run.item(index)["record"],
            source.item(index)["record"],
            "{index}"
        );
    }
    let package_path = ws.path(&handoff_file("checked-package.json"));
    let mut package: Value =
        serde_json::from_slice(&std::fs::read(&package_path).expect("package")).expect("JSON");
    for row in package["claim_names"]
        .as_array_mut()
        .expect("claim_names rows")
    {
        if row["name"] == json!("ReachThree") {
            row["name"] = json!("Bounded");
            row["qualified_name"] = json!(["Bounded"]);
        }
    }
    std::fs::write(&package_path, package.to_string()).expect("write");
    let run = analyze_members(&ws, "analyze-colliding.json", &members);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "ambiguous_declaration", "{diagnostic}");
    assert_eq!(diagnostic["cause"], "ambiguous-name", "{diagnostic}");
    let path = diagnostic["details"]["path"].as_str().unwrap_or_default();
    assert!(
        path.starts_with("/claim_names/") && path.ends_with("/name"),
        "{diagnostic}"
    );
    assert_eq!(run.exit, 20, "{diagnostic}");
    assert_eq!(run.document()["category"], "refusal", "{diagnostic}");
    assert_eq!(run.document()["last_stage"], Value::Null, "{diagnostic}");
    assert_eq!(run.document()["items"], json!([]));
}

/// The `request` members of the `native-analyze/1` request at `path`.
fn request_of(path: &std::path::Path) -> Value {
    let document: Value =
        serde_json::from_slice(&std::fs::read(path).expect("the request")).expect("JSON");
    document["request"].clone()
}

/// The item `{claim, temporal: {item_kind: deadlock-freedom}}` over the
/// model selection `identity`.
fn deadlock_item(identity: &str) -> Value {
    json!({"claim": identity, "temporal": {"item_kind": "deadlock-freedom"}})
}

/// Analyze `unit` over `model` from counter `a` at 0 with `request`, from
/// source and from its handoff directory; returns both runs.
fn both_routes(name: &str, unit: &str, model: &[u8], request: Value) -> (Run, Run) {
    let ws = Workspace::new(name);
    let path = crate::analyze_cli_support::request_over(
        &ws,
        unit,
        model,
        &[crate::analyze_cli_support::counter_snapshot(&[("a", 0)])],
        request,
    );
    let source = analyze(&path);
    let (members, _) = package_selection(&ws, &request_of(&path));
    let package = analyze_members(&ws, "analyze-package.json", &members);
    (source, package)
}

/// FR-850 "Equality with the source route", FR-940-AC-3 and AC-6 (QSL-2406):
/// `fsl analyze` over the handoff directory of a Counter unit whose
/// operations come from its domain package gives the source route's
/// document: the temporal clauses `Bounded` (proved) and `AtMostTwo`
/// (refuted, its counterexample replayed from the package bytes) and the
/// derived deadlock-freedom item over `test/counter` settle with equal
/// items, aggregate, last stage and exit code; over the Counter with no
/// operation the deadlock item is refuted on both routes with the same
/// counterexample and replay.
#[trace("TC-2410", "FR-850-AC-2")]
#[trace("TC-2620", "FR-940-AC-3")]
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn a_package_request_settles_temporal_and_deadlock_items_as_the_source_route() {
    let unit = crate::counter::unit_text(&format!("{}{}", bounded(), at_most_two()));
    let items =
        json!([{"claim": "Bounded"}, {"claim": "AtMostTwo"}, deadlock_item("test/counter")]);
    let (source, package) = both_routes(
        "package-route-families",
        &unit,
        &crate::counter::document(false),
        json!({"items": items, "evidence": "checked"}),
    );
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    assert_eq!(label(&source.item(1)), "refuted", "{}", source.document());
    assert_eq!(label(&source.item(2)), "proved", "{}", source.document());
    assert_eq!(package.item(1)["replay"]["reproduced"], true);
    for member in ["items", "aggregate", "last_stage", "category", "registry"] {
        assert_eq!(
            package.document()[member],
            source.document()[member],
            "{member}: {}",
            package.document()
        );
    }
    assert_eq!(package.exit, source.exit);

    let still = crate::model_world::still_counter();
    let (source, package) = both_routes(
        "package-route-deadlock",
        &crate::counter::unit_text(&bounded()),
        &still.document,
        json!({"items": [deadlock_item("test/counter")], "evidence": "checked"}),
    );
    assert_eq!(label(&source.item(0)), "refuted", "{}", source.document());
    assert_eq!(package.item(0)["replay"]["reproduced"], true);
    assert_eq!(
        package.document()["items"],
        source.document()["items"],
        "{}",
        package.document()
    );
    assert_eq!(package.exit, source.exit);
}

/// Bounded past and future operators retain their closed step endpoints on
/// both routes. The Counter advances 0, 1, 2, 3 and then stutters at 3.
/// The package run has neither the authored source nor handoff source files.
#[trace("TC-2410", "FR-850-AC-2")]
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn bounded_step_intervals_settle_from_bytes_as_from_source() {
    let cases = [
        (
            "OnceEndpoint",
            "always (holds(c.value = 2) implies once[2,2] holds(c.value = 0))",
            "proved",
        ),
        (
            "OnceOutside",
            "always (holds(c.value = 2) implies once[1,1] holds(c.value = 0))",
            "refuted",
        ),
        (
            "HistoricallyInside",
            "always (holds(c.value = 2) implies historically[1,2] holds(c.value <= 1))",
            "proved",
        ),
        (
            "HistoricallyEndpoint",
            "always (holds(c.value = 2) implies historically[1,2] holds(c.value < 1))",
            "refuted",
        ),
        (
            "EventuallyEndpoint",
            "eventually[1,3] holds(c.value = 3)",
            "proved",
        ),
        (
            "EventuallyOutside",
            "eventually[1,2] holds(c.value = 3)",
            "refuted",
        ),
        (
            "AlwaysInside",
            "always[1,2] holds(c.value >= 1 and c.value <= 2)",
            "proved",
        ),
        (
            "AlwaysEndpoint",
            "always[1,3] holds(c.value <= 2)",
            "refuted",
        ),
        (
            "SharedFutureCore",
            "eventually[0,2] holds(c.value = 2) and eventually[1,3] holds(c.value = 2)",
            "proved",
        ),
    ];
    let body: String = cases
        .iter()
        .map(|(name, formula, _)| clause(name, "", formula))
        .collect();
    let items: Vec<_> = cases
        .iter()
        .map(|(name, _, _)| json!({"claim": name}))
        .collect();
    let ws = Workspace::new("package-bounded-step-intervals");
    let mut members = request_members(Some(json!(items)));
    members["evidence"] = json!("checked");
    let path = counter_request_with(&ws, &body, members);
    let source = analyze(&path);
    let (members, _) = package_selection(&ws, &request_of(&path));
    std::fs::remove_file(ws.path("program.fsl")).expect("remove authored source");
    std::fs::remove_dir_all(ws.path(&handoff_file("sources")))
        .expect("remove the handoff source directory");
    let package = analyze_members(&ws, "analyze-package.json", &members);
    for (index, (name, _, expected)) in cases.iter().enumerate() {
        for run in [&source, &package] {
            assert_eq!(
                label(&run.item(index)),
                *expected,
                "{name}: {}",
                run.document()
            );
            if *expected == "proved" {
                assert_eq!(
                    run.item(index)["record"]["certification"],
                    "certified",
                    "{name}: {}",
                    run.document()
                );
            }
        }
    }
    for member in ["items", "aggregate", "last_stage", "category", "registry"] {
        assert_eq!(
            package.document()[member],
            source.document()[member],
            "{member}: {}",
            package.document()
        );
    }
    assert_eq!(source.exit, 10, "{}", source.document());
    assert_eq!(package.exit, source.exit, "{}", package.document());
}

/// A simulation after a supported clause retains its request index and
/// coverage instead of refusing the entire package request.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn a_package_simulation_follows_a_supported_clause() {
    let unit = crate::counter::unit_text(&bounded());
    {
        let items = json!([{"claim": "Bounded"},
            {"kind": "simulation", "simulation": {"mode": "enumerate"}}]);
        let (source, package) = both_routes(
            "package-route-simulation",
            &unit,
            &crate::counter::document(false),
            json!({"items": items}),
        );
        assert_eq!(package.exit, source.exit, "{}", package.document());
        assert_eq!(label(&package.item(0)), "proved", "{}", package.document());
        assert_eq!(package.item(1), source.item(1));
    }
}

/// Selections with no repeat anchor settle per item while the preceding
/// ordinary claim still proves. Authored, model and unknown names retain
/// their distinct dispositions on both routes.
#[trace("TC-1580", "TC-2410", "FR-620-AC-4", "FR-850-AC-5", "FR-940-AC-6")]
#[test]
fn non_repeat_loop_proof_selections_settle_without_blocking_siblings() {
    let ws = Workspace::new("package-loop-proof-wire");
    let (mut members, _) = package_request(&ws, &bounded(), json!([]));
    let mut source_pairs = 0;
    for kind in ["loop-invariant", "loop-termination"] {
        for (claim, exit, code, cause) in [
            (
                json!("Bounded"),
                21,
                "unsupported_construct",
                "not-yet-implemented",
            ),
            (
                json!("test/counter"),
                20,
                "invalid_capability",
                "inapplicable-kind",
            ),
            (Value::Null, 20, "invalid_capability", "unknown-claim"),
            (json!("Missing"), 20, "invalid_capability", "unknown-claim"),
        ] {
            members["items"] = json!([
                {"claim": "Bounded"},
                {"claim": claim, "temporal": {"item_kind": kind}}
            ]);
            let run = analyze_members(&ws, "analyze-loop.json", &members);
            let document = run.document();
            assert_eq!(
                document["items"].as_array().expect("items").len(),
                2,
                "{kind}/{claim}: {document}"
            );
            assert_eq!(run.exit, exit, "{kind}/{claim}: {document}");
            assert_eq!(label(&run.item(0)), "proved", "{document}");
            let refused = run.item(1);
            let diagnostic = &refused["record"]["diagnostic"];
            assert_eq!(diagnostic["code"], code, "{diagnostic}");
            assert_eq!(diagnostic["cause"], cause, "{diagnostic}");
            if claim.is_string() {
                let source = analyze(&counter_request(&ws, &bounded(), members["items"].clone()));
                let source_document = source.document();
                assert_eq!(source.exit, run.exit, "{source_document}");
                assert_eq!(
                    source_document["items"].as_array().map(Vec::len),
                    Some(2),
                    "{kind}/{claim}: {source_document}"
                );
                assert_eq!(label(&source.item(0)), "proved", "{source_document}");
                assert_eq!(document["items"], source_document["items"]);
                source_pairs += 1;
            }
        }
    }
    assert_eq!(source_pairs, 6, "all named selector parity controls ran");
}

/// FR-850-AC-9 (TC-2987): on the package route a derived item names its
/// model by the package identity its model selection records; the source
/// alias `M` settles that item `invalid-request` `model-alias` naming the
/// identity to use, never refusing the request as not implemented, and a
/// unit importing the model as `N` writes the same package bytes.
#[trace("TC-2987", "FR-850-AC-9")]
#[test]
fn a_package_request_names_its_model_by_identity_and_settles_an_alias_model_alias() {
    let unit = crate::counter::unit_text(&bounded());
    let identity = json!([{"claim": "Bounded"}, deadlock_item("test/counter")]);
    let (source, package) = both_routes(
        "package-model-identity",
        &unit,
        &crate::counter::document(false),
        json!({"items": identity}),
    );
    for index in 0..2 {
        assert_eq!(
            package.item(index)["record"],
            source.item(index)["record"],
            "{index}"
        );
    }

    let aliased = json!([{"claim": "Bounded"}, deadlock_item("M")]);
    let (source_alias, package_alias) = both_routes(
        "package-model-alias",
        &unit,
        &crate::counter::document(false),
        json!({"items": aliased}),
    );
    assert_eq!(
        source_alias.item(1)["record"],
        source.item(1)["record"],
        "{}",
        source_alias.document()
    );
    assert_eq!(
        package_alias.item(0)["record"],
        source.item(0)["record"],
        "{}",
        package_alias.document()
    );
    let item = package_alias.item(1);
    assert_eq!(item["category"], "refusal", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_capability",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "model-alias",
        "{item}"
    );
    let text = item["record"]["diagnostic"].to_string();
    assert!(
        text.contains("\"M\"") || text.contains("`M`"),
        "names the alias: {item}"
    );
    assert!(
        text.contains("test/counter"),
        "names the identity to use: {item}"
    );
    let document = package_alias.document().to_string();
    assert!(!document.contains("not-yet-implemented"), "{document}");
    assert!(!document.contains("\"unsupported\""), "{document}");

    let package_bytes = |name: &str, unit: &str| {
        let ws = Workspace::new(name);
        let path = crate::analyze_cli_support::request_over(
            &ws,
            unit,
            &crate::counter::document(false),
            &[crate::analyze_cli_support::counter_snapshot(&[("a", 0)])],
            json!({ "items": identity.clone() }),
        );
        package_selection(&ws, &request_of(&path)).1
    };
    let renamed = unit.replace("model M =", "model N =").replace("M::", "N::");
    assert_eq!(
        package_bytes("package-model-m", &unit),
        package_bytes("package-model-n", &renamed),
        "units importing one model as M and as N write equal package bytes"
    );
}

/// The `claim` ordinal an item's request names.
fn claim_ordinal(item: &Value) -> Value {
    item["request"]["claim"]["occurrence"]["ordinal"].clone()
}

/// FR-850-AC-10 (QSL-2406): a package holding an equality application is
/// read with its producer's equality rows, so a handoff without
/// `equality.json` refuses the whole request `invalid_package`/
/// `missing-file` at the request stage; a package holding none is admitted
/// without the file and settles as the source route does.
#[trace("TC-3025", "FR-850-AC-10")]
#[test]
fn an_absent_equality_file_refuses_a_package_that_holds_an_equality() {
    let items = json!([{"claim": "Bounded"}]);
    let ws = Workspace::new("package-equality-held");
    let source = analyze(&counter_request(&ws, &bounded(), items.clone()));
    let (members, package) = package_request(&ws, &bounded(), items.clone());
    let package: Value = serde_json::from_slice(&package).expect("package JSON");
    assert!(
        package["checked_term_data"]["equality_decisions"]
            .as_array()
            .is_some_and(|decisions| !decisions.is_empty()),
        "the Inc postcondition's `=` is an equality application"
    );
    let equality = ws.path(&handoff_file("equality.json"));
    let rows = std::fs::read(&equality).expect("the handoff writes equality.json");
    std::fs::remove_file(&equality).expect("remove equality");
    let run = analyze_members(&ws, "analyze-equality-absent.json", &members);
    let diagnostic = first_diagnostic(&run);
    assert_eq!(diagnostic["code"], "invalid_package", "{diagnostic}");
    assert_eq!(diagnostic["cause"], "missing-file", "{diagnostic}");
    assert!(
        diagnostic["message"]
            .as_str()
            .is_some_and(|message| message.contains("equality.json")),
        "{diagnostic}"
    );
    assert_eq!(run.document()["items"], json!([]));
    assert_eq!(run.exit, 20);

    ws.write(&handoff_file("equality.json"), &rows);
    let run = analyze_members(&ws, "analyze-equality-present.json", &members);
    assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
    assert_eq!(run.item(0)["record"], source.item(0)["record"]);

    let greater = format!(
        "pre CanInc using v on M::Counter::inc {{ self.value < 3 }}\n\
         post Inc using v on M::Counter::inc {{ self.value > pre(self.value) }}\n{}",
        bounded()
    );
    let ws = Workspace::new("package-equality-none");
    let path = crate::analyze_cli_support::request_over(
        &ws,
        &crate::counter::unit_text(&greater),
        &crate::counter::document(false),
        &[crate::analyze_cli_support::counter_snapshot(&[("a", 0)])],
        json!({ "items": items }),
    );
    let source = analyze(&path);
    let (members, package) = package_selection(&ws, &request_of(&path));
    let package: Value = serde_json::from_slice(&package).expect("package JSON");
    assert!(
        package["checked_term_data"]["equality_decisions"]
            .as_array()
            .is_none_or(Vec::is_empty),
        "no equality application"
    );
    std::fs::remove_file(ws.path(&handoff_file("equality.json"))).expect("remove equality");
    let run = analyze_members(&ws, "analyze-no-equality-held.json", &members);
    assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
    assert_eq!(run.item(0)["record"], source.item(0)["record"]);
    assert_eq!(run.exit, 0);
}

/// FR-940-AC-10 (QSL-2402): `BelowThree` and `AtMostTwo` share one
/// `temporal_clause` node, each its own `claim` occurrence numbered in
/// source order. Both routes refute each item with a reproduced replay at
/// its own declaration's occurrence, whether both are requested or only the
/// later one, and swapping the declarations swaps the ordinals.
#[trace("TC-3026", "FR-940-AC-10")]
#[test]
fn declarations_of_a_shared_clause_node_keep_their_own_occurrence() {
    for (name, order, items) in [
        (
            "both",
            [("BelowThree", 0), ("AtMostTwo", 1)],
            json!([{"claim": "BelowThree"}, {"claim": "AtMostTwo"}]),
        ),
        (
            "later",
            [("BelowThree", 0), ("AtMostTwo", 1)],
            json!([{"claim": "AtMostTwo"}]),
        ),
        (
            "swapped",
            [("AtMostTwo", 0), ("BelowThree", 1)],
            json!([{"claim": "BelowThree"}, {"claim": "AtMostTwo"}]),
        ),
    ] {
        let body = if name == "swapped" {
            format!("{}{}{}", bounded(), at_most_two(), below_three())
        } else {
            format!("{}{}{}", bounded(), below_three(), at_most_two())
        };
        let ws = Workspace::new(&format!("shared-node-{name}"));
        let source = analyze(&counter_request(&ws, &body, items.clone()));
        let (members, _) = package_request(&ws, &body, items.clone());
        let run = analyze_members(&ws, &format!("analyze-shared-{name}.json"), &members);
        let requested = items.as_array().expect("items").len();
        for index in 0..requested {
            let claim = items[index]["claim"].as_str().expect("claim name");
            let ordinal = order
                .iter()
                .find(|(declared, _)| *declared == claim)
                .map(|(_, ordinal)| json!(ordinal))
                .expect("a declared name");
            for (route, result) in [("source", &source), ("package", &run)] {
                let item = result.item(index);
                assert_eq!(label(&item), "refuted", "{name} {route} {claim}: {item}");
                assert_eq!(item["replay"]["reproduced"], true, "{name} {route} {claim}");
                assert_eq!(claim_ordinal(&item), ordinal, "{name} {route} {claim}");
            }
        }
        assert_eq!(
            run.document()["items"],
            source.document()["items"],
            "{name}"
        );
        assert_eq!(run.exit, source.exit, "{name}");
    }
}

/// The `(claim_name, kind)` of each item of `run`, in document order.
fn item_heads(run: &Run) -> Vec<(Value, Value)> {
    run.document()["items"]
        .as_array()
        .map(|items| {
            items
                .iter()
                .map(|item| (item["claim_name"].clone(), item["request"]["kind"].clone()))
                .collect()
        })
        .unwrap_or_default()
}

/// FR-620 "Subject, compilation and default items" (QSL-2726): a task-set
/// claim is a default item of the package as of the source.
#[trace("TC-1580", "FR-620-AC-1")]
#[test]
fn package_default_items_equal_the_source_defaults() {
    // A task set with its schedulability claim.
    let ws = Workspace::new("package-defaults-task-set");
    let path = crate::analyze_family_cli::ctl_request(
        &ws,
        "schedulable CtlFp on Ctl under fixed_priority;\n",
        json!(null),
    );
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the request")).expect("JSON");
    document["request"]
        .as_object_mut()
        .expect("request")
        .remove("items");
    let path = ws.write("analyze-defaults.json", document.to_string().as_bytes());
    let source = analyze(&path);
    let (members, _) = package_selection(&ws, &document["request"]);
    let package = analyze_members(&ws, "analyze-package-defaults.json", &members);
    // The source and package routes select and settle the same default
    // task-set claim, preserving its complete result and process exit.
    assert_eq!(
        item_heads(&source),
        vec![(json!("CtlFp"), json!("schedulability"))],
        "{}",
        source.document()
    );
    assert_eq!(item_heads(&package), item_heads(&source));
    assert_eq!(package.document()["items"], source.document()["items"]);
    assert_eq!(package.exit, source.exit);
}

/// FR-620 (QSL-2726): the Counter's temporal clauses, `invariant` and
/// state-graph claims give the same default items over the package as over
/// the source, each claim at its declaration's place in the source order.
#[trace("TC-1580", "FR-620-AC-1")]
#[test]
fn package_default_items_equal_the_source_defaults_over_every_claim_form() {
    let body = format!(
        "{}{}{}{}",
        bounded(),
        not_above_three(),
        state_graph_claims(),
        at_most_two()
    );
    let ws = Workspace::new("package-defaults-claim-forms");
    let path = counter_request(&ws, &body, json!(null));
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the request")).expect("JSON");
    document["request"]
        .as_object_mut()
        .expect("request")
        .remove("items");
    let path = ws.write("analyze-defaults.json", document.to_string().as_bytes());
    let source = analyze(&path);
    let (members, _) = package_selection(&ws, &document["request"]);
    let package = analyze_members(&ws, "analyze-package-defaults.json", &members);
    assert!(!item_heads(&source).is_empty(), "{}", source.document());
    assert_eq!(
        item_heads(&package),
        item_heads(&source),
        "package: {}\nsource: {}",
        package.document(),
        source.document()
    );
}

/// A state-graph claim whose target is the Boolean `false` literal: no state
/// satisfies it.
fn never_holds() -> &'static str {
    "possible NeverHolds using v over (c: M::Counter) { false }\n"
}

/// The source route's and the package route's documents and exits of one
/// request over `body`, the first with its `items` as written and the second
/// selecting the compiled package.
fn counter_routes(name: &str, body: &str, items: Option<Value>) -> (Run, Run) {
    let ws = Workspace::new(name);
    let path = counter_request(&ws, body, json!(null));
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the request")).expect("JSON");
    let request = document["request"].as_object_mut().expect("request");
    match items {
        Some(items) => request.insert("items".to_owned(), items),
        None => request.remove("items"),
    };
    let path = ws.write("analyze-source.json", document.to_string().as_bytes());
    let source = analyze(&path);
    let (members, _) = package_selection(&ws, &document["request"]);
    // The package route reads the handoff's bytes alone.
    std::fs::remove_file(ws.path("program.fsl")).expect("remove authored source");
    std::fs::remove_dir_all(ws.path(&handoff_file("sources")))
        .expect("remove the handoff source directory");
    let package = analyze_members(&ws, "analyze-package.json", &members);
    (source, package)
}

/// The parts of two outcomes FR-850 holds equal across the routes.
fn assert_same_outcome(package: &Run, source: &Run) {
    let (package_document, source_document) = (package.document(), source.document());
    for member in ["items", "registry", "aggregate"] {
        assert_eq!(
            package_document[member], source_document[member],
            "{member}: package {package_document}\nsource {source_document}"
        );
    }
    assert_eq!(package.exit, source.exit, "{package_document}");
}

/// FR-850 "Equality with the source route", FR-940: a state-graph claim whose
/// target is the Boolean `false` literal is read from the package as a written
/// predicate, and settles as it does over the source, never as a declaration
/// the package route does not read.
#[trace("TC-2410", "FR-850-AC-2", "FR-940-AC-6")]
#[test]
fn a_package_false_literal_state_graph_claim_equals_the_source() {
    let (source, package) = counter_routes(
        "package-false-state-graph",
        &format!("{}{}", bounded(), never_holds()),
        Some(json!([{"claim": "NeverHolds"}])),
    );
    assert_eq!(label(&source.item(0)), "refuted", "{}", source.document());
    assert_same_outcome(&package, &source);
}

/// FR-620 "Subject, compilation and default items", FR-850: a request that
/// omits `items` over a package with a `false`-target claim among the other
/// claim forms writes the source route's default items, in its order, and
/// settles each as the source does. A Boolean function is no default item on
/// either route: its value-validity records are over the applications in its
/// body, which are not declarations.
#[trace("TC-1580", "FR-620-AC-1", "FR-850-AC-2")]
#[test]
fn omitted_items_settle_over_a_package_as_over_the_source() {
    let body = format!(
        "{}{}{}{}function Small using v(n: Int[0, 9]): Boolean pure {{ n <= 9 }}\n",
        bounded(),
        state_graph_claims(),
        never_holds(),
        not_above_three()
    );
    let (source, package) = counter_routes("package-omitted-items", &body, None);
    assert!(!item_heads(&source).is_empty(), "{}", source.document());
    assert!(
        item_heads(&source)
            .iter()
            .all(|(name, _)| name != &json!("Small")),
        "{}",
        source.document()
    );
    assert_eq!(item_heads(&package), item_heads(&source));
    assert_same_outcome(&package, &source);
}

/// FR-940-AC-22 (QSL-2698): with the run's `replay.input_bytes` below the
/// length of the package's emission, a replay refused by the bound settles
/// only the replaying item `inconclusive` `replay_refused` carrying
/// `stage_limit_exceeded`, on the source route and on the package route, for
/// a refuted temporal clause and for the evidence replay of a state-graph
/// claim; the other item settles as without the setting, and the document is
/// no fault.
#[trace("TC-2958", "FR-940-AC-22")]
#[test]
fn a_replay_over_the_input_bytes_bound_settles_replay_refused_on_both_routes() {
    let unit =
        crate::counter::unit_text(&format!("{}{}{}", bounded(), at_most_two(), reach_three()));
    let items = json!([{"claim": "Bounded"}, {"claim": "AtMostTwo"}, {"claim": "ReachThree"}]);
    let ws = Workspace::new("replay-input-bytes");
    let path = crate::analyze_cli_support::request_over(
        &ws,
        &unit,
        &crate::counter::document(false),
        &[crate::analyze_cli_support::counter_snapshot(&[("a", 0)])],
        json!({"items": items, "evidence": "checked"}),
    );
    let (members, package) = package_selection(&ws, &request_of(&path));
    let package_path = ws.write(
        "analyze-package.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let below = u64::try_from(package.len() / 2).expect("a length");
    for (route, request) in [("source", &path), ("package", &package_path)] {
        let unset = analyze(request);
        assert_eq!(
            label(&unset.item(1)),
            "refuted",
            "{route}: {}",
            unset.document()
        );
        let run = crate::analyze_cli_support::analyze_under_replay_bytes(request, below);
        let document = run.document();
        assert_eq!(label(&run.item(0)), "proved", "{route}: {document}");
        for index in [1, 2] {
            let item = run.item(index);
            assert_eq!(label(&item), "inconclusive", "{route} {index}: {document}");
            assert_eq!(
                item["record"]["cause"]["kind"], "replay-refused",
                "{route} {index}: {item}"
            );
            assert_eq!(
                item["record"]["cause"]["code"], "stage_limit_exceeded",
                "{route} {index}: {item}"
            );
            assert_eq!(
                item["record"]["cause"]["cause"], "input-bytes-exceeded",
                "{route} {index}: {item}"
            );
            assert_eq!(
                item["record"]["cause"]["setting"], "replay.input_bytes",
                "{route} {index}: {item}"
            );
        }
        assert_eq!(document["category"], "inconclusive", "{route}: {document}");
        assert_ne!(run.exit, 30, "{route}: {document}");
    }
}

/// An actual writer fault during replay affects the replaying item alone.
#[cfg(feature = "test-support")]
#[trace("TC-2958", "FR-940-AC-22")]
#[test]
fn a_replay_emitter_fault_settles_only_the_replaying_item_failed() {
    let ws = Workspace::new("replay-emitter-fault");
    let mut members = request_members(Some(json!([{"claim": "Bounded"}, {"claim": "AtMostTwo"}])));
    members["evidence"] = json!("checked");
    let path = crate::analyze_cli_support::counter_request_with(
        &ws,
        &format!("{}{}", bounded(), at_most_two()),
        members,
    );
    let control = analyze(&path);
    assert_eq!(label(&control.item(0)), "proved");
    assert_eq!(label(&control.item(1)), "refuted");

    let run = fsl_replay::with_failing_replay_emitter(|| analyze(&path));
    assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
    let failed = run.item(1);
    assert_eq!(label(&failed), "failed", "{failed}");
    let diagnostic = &failed["record"]["diagnostic"];
    assert_eq!(diagnostic["code"], "runtime_invariant", "{failed}");
    assert_eq!(
        diagnostic["cause"],
        "established-invariant-broken",
        "{failed}"
    );
    assert_eq!(diagnostic["detail"]["stage"], "analyze", "{failed}");
    assert_eq!(
        diagnostic["detail"]["invariant"],
        "package-emission",
        "{failed}"
    );
    assert!(failed.get("counterexample").is_none(), "{failed}");
}

fn at_most_two_invariant() -> &'static str {
    "invariant AtMostTwoInv using v on M::Counter at current { self.value <= 2 }\n"
}

/// FR-850 "Equality with the source route", FR-940 (QSL-2765): an `invariant`
/// state clause a reachable state violates settles over the package as it
/// does from source: refuted, with the source route's counterexample,
/// replay, record, aggregate and exit code. The replay is read from the
/// package bytes alone.
#[trace("TC-2410", "FR-850-AC-5")]
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn a_refuted_invariant_settles_over_a_package_as_from_source() {
    let items = json!([{"claim": "AtMostTwoInv"}]);
    let ws = Workspace::new("package-invariant-refuted");
    let source = analyze(&counter_request(
        &ws,
        at_most_two_invariant(),
        items.clone(),
    ));
    assert_eq!(label(&source.item(0)), "refuted", "{}", source.document());
    assert_eq!(source.item(0)["replay"]["reproduced"], true);
    let (members, _) = package_request(&ws, at_most_two_invariant(), items);
    let run = analyze_members(&ws, "analyze-invariant-refuted.json", &members);
    assert_eq!(label(&run.item(0)), "refuted", "{}", run.document());
    assert_eq!(
        run.item(0)["replay"]["reproduced"],
        true,
        "{}",
        run.document()
    );
    for member in ["items", "aggregate", "last_stage", "category", "registry"] {
        assert_eq!(
            run.document()[member],
            source.document()[member],
            "{member}: {}",
            run.document()
        );
    }
    assert_eq!(run.exit, source.exit);
}

/// An invariant that holds stays proved on both routes with equal items.
#[trace("TC-2410", "FR-850-AC-5")]
#[test]
fn a_held_invariant_stays_proved_beside_a_refuted_one_over_a_package() {
    let body = format!("{}{}", not_above_three(), at_most_two_invariant());
    let items = json!([{"claim": "NotAboveThree"}, {"claim": "AtMostTwoInv"}]);
    let ws = Workspace::new("package-invariant-mixed");
    let source = analyze(&counter_request(&ws, &body, items.clone()));
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    let (members, _) = package_request(&ws, &body, items);
    let run = analyze_members(&ws, "analyze-invariant-mixed.json", &members);
    assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
    assert_eq!(run.document()["items"], source.document()["items"]);
    for member in ["aggregate", "category"] {
        assert_eq!(
            run.document()[member],
            source.document()[member],
            "{member}"
        );
    }
    assert_eq!(run.exit, source.exit);
}
