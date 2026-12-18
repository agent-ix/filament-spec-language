// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1039 (TC-3019) and FR-100-AC-22: a `native-run/2` request that
//! selects a checked package in place of a `program` runs from the package's
//! own `lock` and name rows, never reads or compiles source, and refuses a
//! package that cannot run at stage `request` with the code and locus stated.

use std::path::Path;

use ix_trace_rs::trace;
use serde_json::{json, Value};

const HALF: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     function half using v(): Integer pure { -7 div 2 }\n";

const PICK: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     type Digit = Int[0, 9];\n\
     synthesis Pick using v grammar Digit domain Digit satisfies { Pick * Pick = 49 };\n";

mod timed_planning;

const CONTEXT_BOUND: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.model.complete/v1\";\n\
     model Config = \"example/config-version\";\n\
     bound HistoryBound on Config::config_history [2]\n\
     invariant ContextBound using v on Config::ConfigVersion at current { true }\n";

#[path = "../../examples/config-version/spine_unit.rs"]
mod config_version_seed;

fn source(file: &str) -> Value {
    json!({"file": file, "authority": "agent-ix", "identity": format!("test:w60-package:{file}"),
        "document": "W60Package", "formal_revision": 1})
}

/// Compiles `unit` in `directory` with the extra compile `members`, writing
/// `package.json` and the `handoff` directory, then removes the source.
fn compile(directory: &Path, unit: &str, members: Value) {
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    let mut request = json!({"models": [], "program": {"source": source("unit.native")},
        "output": {"package": "package.json"},
        "handoff": {"directory": "handoff", "package_name": "w60-unit",
            "native_join": {"work_units": 1_u64 << 40, "storage": 1_u64 << 24}}});
    for (key, value) in members.as_object().into_iter().flatten() {
        request[key] = value.clone();
    }
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/2","accounting_policy":"filament.value.accounting/v2", "request": request})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the unit compiles");
    std::fs::remove_file(directory.join("unit.native")).unwrap();
}

/// Runs `request` as a `native-run/2` request in `directory`.
fn run(directory: &Path, request: Value) -> (u8, Value) {
    let path = directory.join("request.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-run/2","accounting_policy":"filament.value.accounting/v2", "request": request})).unwrap(),
    )
    .unwrap();
    match fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    )) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).expect("a JSON document"),
        ),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

fn names(value: &Value, text: &str) {
    assert!(value.to_string().contains(text), "names {text}: {value}");
}

/// FR-1039-AC-1 and FR-100-AC-22: the package's recorded `floor` law
/// evaluates `-7 div 2` to `-4` with the source removed; `integer_division`
/// beside `package` and a request with neither selection refuse.
#[test]
#[trace("TC-3019", "FR-1039-AC-1")]
#[trace("TC-3019", "FR-100-AC-22")]
fn a_package_only_run_uses_the_recorded_law_without_source() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), HALF, json!({"integer_division": "floor"}));
    let call = json!({"function": "half", "arguments": []});
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "package.json"}, "call": call}),
    );
    assert_eq!(exit, 0, "{value}");
    names(&value, "-4");
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "absent.json"},
            "integer_division": "floor", "call": call}),
    );
    assert_eq!(exit, 20, "{value}");
    names(&value, "integer_division");
    assert!(!value.to_string().contains("absent.json"), "{value}");
    let (exit, value) = run(directory.path(), json!({"models": [], "call": call}));
    assert_eq!(exit, 20, "{value}");
    names(&value, "program");
}

/// FR-945-AC-1: a `{file}` package run admits the model identity rows from its
/// selected domain package and returns the same typed refusal as source.
#[test]
#[trace("FR-945-AC-1")]
#[trace("FR-1039-AC-1")]
fn a_config_version_file_call_preserves_the_source_refusal() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("model.semantic-ir.json"),
        config_version_seed::DOMAIN_PACKAGE,
    )
    .unwrap();
    let models = json!([{"format": "semantic-ir/2.0.0", "source": {
        "file": "model.semantic-ir.json", "authority": "agent-ix",
        "identity": config_version_seed::PACKAGE_IDENTITY,
        "document": "ConfigVersion", "formal_revision": 1
    }}]);
    let call = json!({"function": "sameIdentity", "arguments": []});
    let source_unit = config_version_seed::unit_text();
    std::fs::write(directory.path().join("unit.native"), &source_unit).unwrap();
    let (source_exit, source_value) = run(
        directory.path(),
        json!({"models": models, "program": {"source": source("unit.native")}, "call": call}),
    );
    assert_eq!(source_exit, 20, "source call: {source_value}");
    assert_eq!(
        source_value["code"], "invalid_runtime_input",
        "{source_value}"
    );
    assert_eq!(source_value["stage"], "call", "{source_value}");
    assert_eq!(source_value["details"]["parameter"], "a", "{source_value}");

    compile(directory.path(), &source_unit, json!({"models": models}));
    let (package_exit, package_value) = run(
        directory.path(),
        json!({
            "models": models,
            "package": {"file": "package.json", "equality": "handoff/equality.json"},
            "call": call
        }),
    );
    assert_eq!(package_exit, source_exit, "package call: {package_value}");
    assert_eq!(
        package_value["code"], source_value["code"],
        "{package_value}"
    );
    assert_eq!(
        package_value["stage"], source_value["stage"],
        "{package_value}"
    );
    assert_eq!(
        package_value["cause"], source_value["cause"],
        "{package_value}"
    );
    assert_eq!(
        package_value["details"]["parameter"], source_value["details"]["parameter"],
        "{package_value}"
    );
}

/// FR-380-AC-7: the authored bound applies to a clause's context population
/// even when its body has no `reaches`. Source and emitted, strictly read
/// package routes must both refuse three objects against the maximum of two.
#[test]
#[trace("TC-1054", "FR-380-AC-7")]
fn a_context_population_bound_is_preserved_without_reachability() {
    use crate::support::config_version_spine::{spine, Case};

    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    let snapshot_path = directory.path().join("spine-snapshot.json");
    let mut snapshot: Value =
        serde_json::from_slice(&std::fs::read(&snapshot_path).unwrap()).unwrap();
    let models = json!([{"format": "semantic-ir/2.0.0", "source": {
        "file": "spine-model.semantic-ir.json", "authority": "agent-ix",
        "identity": "ix://example/config-version/spine/model", "document": "ConfigVersion",
        "formal_revision": 1
    }}]);
    let clause = json!({
        "selection": {"clause": {"name": "ContextBound", "observation": "current",
            "self": {"population": "ix://example/config-version/config_history", "key": "root"},
            "anchor": {"kind": "handler", "name": "validate"}}},
        "observations": {"current": "spine-snapshot.json"}
    });
    compile(directory.path(), CONTEXT_BOUND, json!({"models": models}));
    std::fs::write(directory.path().join("unit.native"), CONTEXT_BOUND).unwrap();
    let source_request = json!({"models": models, "program": {"source": source("unit.native")},
        "clause": clause});
    let package_request = json!({"models": models, "package": {"directory": "handoff"},
        "clause": clause});
    let (source_exit, source_value) = run(directory.path(), source_request.clone());
    let (package_exit, package_value) = run(directory.path(), package_request.clone());
    assert_eq!(source_exit, 0, "source at the bound: {source_value}");
    assert_eq!(package_exit, 0, "package at the bound: {package_value}");
    assert_eq!(package_value["disposition"]["outcome"], source_value["disposition"]["outcome"]);

    let objects = snapshot["populations"][0]["objects"].as_array_mut().unwrap();
    assert_eq!(objects.len(), 2);
    let mut third = objects[0].clone();
    third["key"] = json!("third");
    third["fields"]["versionNumber"] = json!({"integer": "3"});
    objects.push(third);
    std::fs::write(&snapshot_path, serde_json::to_vec(&snapshot).unwrap()).unwrap();

    let (source_exit, source_value) = run(directory.path(), source_request);
    assert_eq!(source_exit, 20, "source route: {source_value}");
    assert_eq!(
        source_value["disposition"]["outcome"]["code"],
        "cardinality_out_of_bound",
        "{source_value}"
    );
    assert_eq!(
        source_value["disposition"]["outcome"]["cause"],
        "above-maximum",
        "{source_value}"
    );

    let (package_exit, package_value) = run(directory.path(), package_request);
    assert_eq!(package_exit, source_exit, "package route: {package_value}");
    assert_eq!(
        package_value["disposition"]["outcome"]["code"],
        source_value["disposition"]["outcome"]["code"],
        "{package_value}"
    );
    assert_eq!(
        package_value["disposition"]["outcome"]["cause"],
        source_value["disposition"]["outcome"]["cause"],
        "{package_value}"
    );
}

/// FR-1039-AC-2: a value synthesis runs from the handoff directory and from
/// the package file; a `clause` member over a file selection needs the
/// directory.
#[test]
#[trace("TC-3019", "FR-1039-AC-2")]
#[trace("TC-3019", "FR-1037-AC-1")]
#[trace("TC-3019", "FR-754-AC-3")]
fn a_package_run_selects_its_form_by_the_member() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), PICK, json!({}));
    for package in [
        json!({"directory": "handoff"}),
        json!({"file": "package.json", "equality": "handoff/equality.json"}),
    ] {
        let (exit, value) = run(
            directory.path(),
            json!({"models": [], "package": package, "synthesis": {"declaration": "Pick"}}),
        );
        assert_eq!(exit, 0, "package selection {package}: {value}");
        assert_eq!(
            value["synthesis"]["candidate"],
            json!({"type": "integer", "value": "7"}),
            "{value}"
        );
    }
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "package.json"},
            "synthesis": {"declaration": "Pick"}}),
    );
    assert_eq!(
        exit, 20,
        "a package with equality decisions needs its witness: {value}"
    );
    assert_eq!(value["stage"], "request", "{value}");
    assert_eq!(value["code"], "invalid_package", "{value}");
    names(&value, "invalid_package/missing-file");
    names(&value, "/request/package/equality");
    assert!(value.get("synthesis").is_none(), "{value}");

    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "package.json",
            "equality": "missing-equality.json"},
            "synthesis": {"declaration": "Pick"}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    names(&value, "package.equality");
    names(&value, "no equality file is at missing-equality.json");

    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "package.json"},
            "clause": {"selection": {"clause": {"name": "Pick", "observation": "current"}},
                "observations": {}}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    assert_eq!(
        value["details"],
        json!({"member": "clause", "requires": "directory"}),
        "{value}"
    );
}

/// The outcome without the package name, which the source route derives from
/// the program's identity and the package route reads from the package.
fn without_package_name(mut value: Value) -> Value {
    value["synthesis"]["package"] = Value::Null;
    value["synthesis"]["lineage"]["node"]["package"] = Value::Null;
    value
}

/// FR-1039-AC-2: the outcome over a package equals the outcome of the same
/// request over the source the package was compiled from, with and without
/// an objective, and over a limit that stops the search.
#[test]
#[trace("TC-3019", "FR-1039-AC-2")]
fn a_package_synthesis_outcome_equals_the_source_outcome() {
    let pick = |block: &str, objective: &str| {
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             type Digit = Int[0, 9];\n\
             synthesis Pick using v grammar Digit domain Digit {objective} \
             satisfies {{ {block} }};\n"
        )
    };
    for (unit, synthesis) in [
        (pick("Pick * Pick = 49", ""), json!({"declaration": "Pick"})),
        (
            pick("Pick >= 3", "minimize Pick"),
            json!({"declaration": "Pick"}),
        ),
        (
            pick("Pick >= 3", "maximize Pick"),
            json!({"declaration": "Pick"}),
        ),
        (
            pick("Pick >= 7", "maximize Pick * (9 - Pick)"),
            json!({"declaration": "Pick"}),
        ),
        (
            pick("Pick * Pick = 50", ""),
            json!({"declaration": "Pick", "limits": {"max_candidates": 3}}),
        ),
        (
            pick("Pick >= 3", "minimize Pick"),
            json!({"declaration": "Pick", "limits": {"max_work": 2}}),
        ),
    ] {
        let from_source = tempfile::tempdir().unwrap();
        std::fs::write(from_source.path().join("unit.native"), &unit).unwrap();
        let (source_exit, source_value) = run(
            from_source.path(),
            json!({"models": [], "program": {"source": source("unit.native")},
                "synthesis": synthesis}),
        );
        let packaged = tempfile::tempdir().unwrap();
        compile(packaged.path(), &unit, json!({}));
        let (package_exit, package_value) = run(
            packaged.path(),
            json!({"models": [], "package": {"directory": "handoff"}, "synthesis": synthesis}),
        );
        assert_eq!(
            source_exit, package_exit,
            "{unit}: {source_value} {package_value}"
        );
        assert_eq!(
            without_package_name(source_value),
            without_package_name(package_value),
            "{unit}"
        );
    }
}

/// Both host routes bind the original policy profile and read the same
/// counted final-state stutter at terminal and nonterminal plan cuts.
#[test]
#[trace("FR-1012-AC-15")]
fn step_profile_plan_tails_agree_between_source_and_strict_package_runs() {
    for profile in [
        "filament.temporal.infinite-trace/v1",
        "filament.temporal.event-position.false-extension/v1",
    ] {
        for terminal in [false, true] {
            for kept in [false, true] {
                let directory = tempfile::tempdir().unwrap();
                let maximum = if terminal { 1 } else { 2 };
                let model = format!(
                    "language \"ix:native\" edition \"1-draft\"; domain \"test/plan-tail\"; \
                     object Counter {{ number: Int[0,2]; operation inc() modifies self.number {{ \
                     pre Enabled {{ self.number < {maximum} }}; \
                     post Advanced {{ (pre(self.number) = 0 and self.number = 1) \
                     or (pre(self.number) = 1 and self.number = 2) }}; }} }} \
                     population counters: Counter;"
                );
                std::fs::write(
                    directory.path().join("model.json"),
                    crate::support::plan_model::compile(&model),
                )
                .unwrap();
                let initial = json!({
                    "format":"filament.state.snapshot/v1", "identity":{"authority":"test","identity":"plan-tail-start"},
                    "observation":"current", "model":{"identity":"test/plan-tail"}, "anchor":{"kind":"initialization","name":"start"},
                    "populations":[{"population":"ix://test/plan-tail/counters", "complete":true,
                    "objects":[{"key":"c","type":"ix://test/plan-tail/Counter","fields":{"number":{"integer":"0"}}}]}]
                });
                std::fs::write(
                    directory.path().join("initial.json"),
                    serde_json::to_vec(&initial).unwrap(),
                )
                .unwrap();
                let formula = if kept {
                    "always[0,4] holds(c.number >= 0)"
                } else {
                    "eventually[0,4] holds(c.number = 2)"
                };
                let unit = format!(
                    "language \"ix:native\" edition \"1-draft\"; \
                     profile v = \"filament.value.complete/v1\"; profile t = \"{profile}\"; \
                     model M = \"test/plan-tail\"; type Lengths = Int[1,1]; \
                     temporal Policy using t over (c: M::Counter) clock \"model-steps\" on origin {{ {formula} }} \
                     synthesis Reach using v grammar M::Counter domain Lengths satisfies {{ true }};"
                );
                std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
                let models = json!([{"format":"semantic-ir/2.0.0", "source":source("model.json")}]);
                let synthesis = json!({
                    "declaration":"Reach", "initial":"initial.json", "policy":["Policy"],
                    "i2":{"work_units":100_000_000_u64}
                });
                let from_source = run(
                    directory.path(),
                    json!({"models":models,"program":{"source":source("unit.native")},"synthesis":synthesis}),
                );
                compile(directory.path(), &unit, json!({"models":models}));
                assert!(!directory.path().join("unit.native").exists());
                let from_package = run(
                    directory.path(),
                    json!({"models":models,"package":{"directory":"handoff"},"synthesis":synthesis}),
                );
                assert_eq!(
                    from_source.0,
                    if kept { 0 } else { 10 },
                    "{profile} terminal={terminal}: {}",
                    from_source.1
                );
                assert_eq!(from_package.0, from_source.0, "{}", from_package.1);
                assert_eq!(
                    without_package_name(from_source.1.clone()),
                    without_package_name(from_package.1),
                    "{profile} terminal={terminal}"
                );
                let outcome = &from_source.1["synthesis"];
                assert_eq!(
                    outcome["status"],
                    if kept { "optimal" } else { "infeasible" }
                );
                assert_eq!(outcome["certification"], "certified");
                assert_eq!(outcome["certificate"]["outcome"], "accepted");
                if kept {
                    assert_eq!(outcome["plan"]["length"], 1);
                    assert_eq!(outcome["replay"]["outcome"], "reproduced");
                } else {
                    assert!(outcome["plan"].is_null());
                }
            }
        }
    }
}

/// FR-1039-AC-3: a missing file, a non-v2 document, a package the reader
/// refuses and a `models` entry the package does not record each refuse at
/// stage `request` with the stated code.
#[test]
#[trace("TC-3019", "FR-1039-AC-3")]
fn a_package_that_cannot_run_refuses_at_the_request() {
    let directory = tempfile::tempdir().unwrap();
    crate::support::config_version_spine::spine::write(
        directory.path(),
        crate::support::config_version_spine::Case::Healthy,
    )
    .unwrap();
    compile(directory.path(), HALF, json!({"integer_division": "floor"}));
    let mut wire: Value =
        serde_json::from_slice(&std::fs::read(directory.path().join("package.json")).unwrap())
            .unwrap();
    wire["contract_version"] = json!("filament.checked-package/v1");
    std::fs::write(directory.path().join("v1.json"), wire.to_string()).unwrap();
    wire["contract_version"] = json!("filament.checked-package/v2");
    wire["unexpected"] = json!(true);
    std::fs::write(directory.path().join("extra.json"), wire.to_string()).unwrap();
    let call = json!({"function": "half", "arguments": []});
    let spine_entry = json!([{"format": "semantic-ir/2.0.0",
        "source": source("spine-model.semantic-ir.json")}]);
    for (file, models, code, locus) in [
        ("absent.json", json!([]), "invalid-request", "package"),
        (
            "v1.json",
            json!([]),
            "unsupported-wire",
            "/request/package/contract_version",
        ),
        (
            "extra.json",
            json!([]),
            "invalid_package",
            "/request/package",
        ),
        (
            "package.json",
            spine_entry,
            "invalid-request",
            "/request/models/0",
        ),
    ] {
        let (exit, value) = run(
            directory.path(),
            json!({"models": models, "package": {"file": file}, "call": call}),
        );
        assert_eq!(exit, 20, "{file}: {value}");
        names(&value, code);
        names(&value, locus);
        names(&value, "request");
    }
}

/// FR-1039 `{file, equality}` (TC-3019): the equality file is read through
/// `ReadEqualityRows::read` against the admitted package, and each row of
/// "A package that cannot run" for the member refuses at the request.
#[cfg(feature = "checked-handoff")]
#[test]
#[trace("TC-3019", "FR-1039-AC-6")]
fn a_file_selection_reads_the_equality_file_beside_it() {
    let (holder, _request, _files) =
        crate::bare_equality::handoff(crate::bare_equality::tc1070::SOURCE);
    let directory = holder.path();
    std::fs::copy(
        directory.join("handoff/checked-package.json"),
        directory.join("package.json"),
    )
    .unwrap();
    std::fs::write(
        directory.join("other-format.json"),
        r#"{"format":"x/1","applications":[],"facts":[],"source_units":[]}"#,
    )
    .unwrap();
    std::fs::write(directory.join("garbage.json"), "not json").unwrap();
    let models = json!([{"format": "semantic-ir/2.0.0", "source": source("model.json")}]);
    let lower = json!({"clause": "Nothing"});
    let attempt = |package: Value| {
        run(
            directory,
            json!({"models": models, "package": package, "tl_lowering": lower}),
        )
    };
    // A package that holds an equality application needs its witness file.
    let (exit, value) = attempt(json!({"file": "package.json"}));
    assert_eq!(exit, 20, "{value}");
    names(&value, "missing-file");
    names(&value, "/request/package/equality");
    // With the producer's file the package is admitted, and the request
    // reaches the member, which refuses its own missing clause.
    let (exit, value) =
        attempt(json!({"file": "package.json", "equality": "handoff/equality.json"}));
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "missing_declaration", "{value}");
    // `equality` beside `directory`, or not a string.
    for package in [
        json!({"directory": "handoff", "equality": "handoff/equality.json"}),
        json!({"file": "package.json", "equality": 7}),
    ] {
        let (exit, value) = attempt(package);
        assert_eq!(exit, 20, "{value}");
        assert_eq!(value["code"], "invalid-request", "{value}");
        names(&value, "package.equality");
    }
    // A missing file.
    let (exit, value) = attempt(json!({"file": "package.json", "equality": "absent.json"}));
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    names(&value, "package.equality");
    names(&value, "absent.json");
    // A file the equality reader refuses retains its variant.
    for (file, variant) in [
        ("other-format.json", "Format"),
        ("garbage.json", "Malformed"),
    ] {
        let (exit, value) = attempt(json!({"file": "package.json", "equality": file}));
        assert_eq!(exit, 20, "{value}");
        assert_eq!(value["code"], "invalid_package", "{value}");
        names(&value, "refused-file");
        names(&value, variant);
        names(&value, "/request/package/equality");
    }
}

/// FR-1039-AC-2: an `equality` file that is the handoff witness of another
/// unit with an equality application, none of whose rows this package joins,
/// refuses `invalid_package`/`refused-file` with the `Unjoined` variant.
#[test]
#[trace("TC-3019", "FR-1039-AC-2")]
fn a_foreign_equality_witness_refuses_unjoined() {
    let unit = |body: &str| {
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function e using v(n: Integer): Boolean pure {{ {body} }}\n"
        )
    };
    let own = tempfile::tempdir().unwrap();
    compile(own.path(), &unit("n * 2 - n = n"), json!({}));
    let foreign = tempfile::tempdir().unwrap();
    compile(foreign.path(), &unit("n * 3 - n = n * 2"), json!({}));
    std::fs::copy(
        foreign.path().join("handoff/equality.json"),
        own.path().join("foreign-equality.json"),
    )
    .unwrap();
    let (exit, value) = run(
        own.path(),
        json!({"models": [], "package": {"file": "package.json", "equality": "foreign-equality.json"},
            "call": {"function": "e", "arguments": []}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid_package", "{value}");
    names(&value, "refused-file");
    names(&value, "Unjoined");
}

/// FR-1039-AC-5 (`Even`): a function whose `n * 2 - n = n` is an equality
/// application runs over `{file, equality}` with the source removed and gives
/// the source route's outcome; selected as `{file}` alone it refuses
/// `invalid_package`/`missing-file` at `/request/package/equality`, exit 20.
#[test]
#[trace("TC-3019", "FR-1039-AC-5")]
fn an_equality_function_runs_over_a_file_with_its_equality_file() {
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
                profile v = \"filament.value.complete/v1\";\n\
                function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n";
    let call = json!({"function": "Even", "arguments": [{"parameter": "n", "value": {"type": "integer", "value": "4"}}]});
    let with_source = tempfile::tempdir().unwrap();
    std::fs::write(with_source.path().join("unit.native"), unit).unwrap();
    let (source_exit, from_source) = run(
        with_source.path(),
        json!({"models": [], "program": {"source": source("unit.native")}, "call": call}),
    );
    assert_eq!(source_exit, 0, "{from_source}");
    let packaged = tempfile::tempdir().unwrap();
    compile(packaged.path(), unit, json!({}));
    let (exit, from_package) = run(
        packaged.path(),
        json!({"models": [], "call": call,
            "package": {"file": "package.json", "equality": "handoff/equality.json"}}),
    );
    assert_eq!(exit, source_exit, "{from_package}");
    assert_eq!(
        from_package["outcome"], from_source["outcome"],
        "{from_package}"
    );
    let (exit, value) = run(
        packaged.path(),
        json!({"models": [], "call": call, "package": {"file": "package.json"}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid_package", "{value}");
    names(&value, "missing-file");
    names(&value, "/request/package/equality");
}

/// FR-1039-AC-7 (the defect half): FR-1039-AC-6's `Low` package with its
/// `temporal_clause_names` member removed refuses the whole request at stage
/// `request`, exit 20, `invalid_package`/`invalid-value` at
/// `/request/package/temporal_clause_names`; with the `temporal_profile` law of
/// the `Low` node naming `filament.temporal.unknown/v1` it refuses
/// `unknown_profile`/`unsupported-selection` at
/// `/request/package/semantic_graph/nodes/{n}/body/operation/laws/0/definition`.
/// Neither answer carries a `tl_lowering` record.
#[test]
#[trace("TC-3019", "FR-1039-AC-7")]
fn a_defective_lowering_input_refuses_the_whole_request() {
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
                profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
                model Config = \"example/config-version\";\n\
                temporal Low using t over (c: Config::ConfigVersion) clock \"model-steps\" \
                on origin { always [0, 3] holds(c.versionNumber <= 2) }\n";
    let directory = tempfile::tempdir().unwrap();
    crate::support::config_version_spine::spine::write(
        directory.path(),
        crate::support::config_version_spine::Case::Healthy,
    )
    .unwrap();
    let models = json!([{"format": "semantic-ir/2.0.0",
        "source": source("spine-model.semantic-ir.json")}]);
    compile(directory.path(), unit, json!({"models": models}));
    let wire: Value =
        serde_json::from_slice(&std::fs::read(directory.path().join("package.json")).unwrap())
            .unwrap();
    let lower = |package: &str| {
        run(
            directory.path(),
            json!({"models": models, "package": {"file": package},
                "tl_lowering": {"clause": "Low"}}),
        )
    };
    let (exit, value) = lower("package.json");
    assert_eq!(exit, 0, "the undamaged package lowers: {value}");
    assert!(value.get("tl_lowering").is_some(), "{value}");

    let mut without_names = wire.clone();
    without_names
        .as_object_mut()
        .unwrap()
        .remove("temporal_clause_names");
    std::fs::write(
        directory.path().join("no-names.json"),
        without_names.to_string(),
    )
    .unwrap();
    let (exit, value) = lower("no-names.json");
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    assert_eq!(value["code"], "invalid_package", "{value}");
    assert_eq!(value["cause"], "invalid-value", "{value}");
    names(&value, "/request/package/temporal_clause_names");
    assert!(value.get("tl_lowering").is_none(), "{value}");

    let mut unknown = wire.clone();
    let nodes = unknown["semantic_graph"]["nodes"].as_array_mut().unwrap();
    let index = nodes
        .iter()
        .position(|node| node["body"]["operation"]["laws"][0]["role"] == "temporal_profile")
        .expect("the Low node carries a temporal_profile law");
    nodes[index]["body"]["operation"]["laws"][0]["definition"]["identity"] =
        json!("filament.temporal.unknown/v1");
    std::fs::write(directory.path().join("unknown.json"), unknown.to_string()).unwrap();
    let (exit, value) = lower("unknown.json");
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    assert_eq!(value["code"], "unknown_profile", "{value}");
    assert_eq!(value["cause"], "unsupported-selection", "{value}");
    names(
        &value,
        &format!("/request/package/semantic_graph/nodes/{index}/body/operation/laws/0/definition"),
    );
    assert!(value.get("tl_lowering").is_none(), "{value}");
}
