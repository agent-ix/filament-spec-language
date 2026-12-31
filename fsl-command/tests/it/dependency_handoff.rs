// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recursive package artifacts are sufficient after every source is removed.

use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";

fn source(file: &str) -> Value {
    source_labelled(file, &format!("test:dependency:{file}"))
}

fn source_labelled(file: &str, identity: &str) -> Value {
    json!({"file": file, "authority": "agent-ix", "identity": identity, "document": "DependencyHandoff", "formal_revision": 1})
}

fn prepare(directory: &Path, diamond: bool) -> Value {
    prepare_with(directory, diamond, |file| source(file))
}

/// The request of `prepare`, with each library's source labelled by `label`.
fn prepare_with(directory: &Path, diamond: bool, label: impl Fn(&str) -> Value) -> Value {
    let libraries = if diamond {
        vec![("test/shared", "shared.native", "function answer using v(): Integer pure { 21 }".to_owned()),
            ("test/left", "left.native", "import \"test/shared\" as s; function answer using v(): Integer pure { s::answer() }".to_owned()),
            ("test/right", "right.native", "import \"test/shared\" as s; function answer using v(): Integer pure { s::answer() }".to_owned())]
    } else {
        vec![
            (
                "test/a",
                "a.native",
                "record A { level: Integer; } function answer using v(): Integer pure { if 1 = 1 then (let reading = A{level: 42} in reading.level) else 41 }".to_owned(),
            ),
            (
                "test/z",
                "z.native",
                "import \"test/a\" as a; record Z { level: Integer; } function answer using v(): Integer pure { if 2 = 2 then a::answer() else 41 }"
                    .to_owned(),
            ),
        ]
    };
    let unit = if diamond {
        "import \"test/left\" as l; import \"test/right\" as r; function answer using v(): Integer pure { l::answer() + r::answer() }"
    } else {
        "import \"test/z\" as z; function answer using v(): Integer pure { z::answer() }"
    };
    std::fs::write(directory.join("unit.native"), format!("{HEADER}{unit}\n")).unwrap();
    for (_, file, body) in &libraries {
        std::fs::write(directory.join(file), format!("{HEADER}{body}\n")).unwrap();
    }
    let libraries: Vec<_> = libraries
        .into_iter()
        .map(|(identity, file, _)| json!({"identity": identity, "source": label(file)}))
        .collect();
    let request = json!({"models": [], "program": {"source": source("unit.native")}, "libraries": libraries,
        "handoff": {"directory": "handoff", "package_name": "dependency-root", "native_join": {"storage": 1_u64 << 24}}});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the transitive unit compiles and writes its artifact closure");
    request
}

fn run(directory: &Path, package: Value) -> (u8, Value) {
    run_request(
        directory,
        json!({"models": [], "package": package, "call": {"function": "answer", "arguments": []}}),
        Default::default(),
    )
}

fn run_request(
    directory: &Path,
    request: Value,
    limits: fsl_command::command::RunLimits,
) -> (u8, Value) {
    let path = directory.join("run.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-run/1", "request": request})).unwrap(),
    )
    .unwrap();
    match fsl_command::command::run(&mut fsl_command::command::RunRequest {
        limits,
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    }) {
        Ok(result) => (result.exit_code, result.value.as_value().clone()),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

/// FR-517-AC-35: a command library's file name comes from its role and path,
/// whatever source identity the caller gave it, and the directory reads back
/// through `compile` and `inspect --handoff`.
#[test]
#[trace("FR-517-AC-35")]
fn a_library_file_name_does_not_depend_on_its_source_identity() {
    let identities: [fn(&str) -> String; 3] = [
        |file| format!("test:dependency:{file}"),
        |file| format!("unrelated-{file}"),
        |file| format!("a:b:c:{file}"),
    ];
    for identity in identities {
        let directory = tempfile::tempdir().unwrap();
        prepare_with(directory.path(), false, |file| {
            source_labelled(file, &identity(file))
        });
        let handoff = directory.path().join("handoff");
        let selection: Value =
            serde_json::from_slice(&std::fs::read(handoff.join("selection.json")).unwrap())
                .unwrap();
        let rows = selection["package"]["evidence"]["libraries"]
            .as_array()
            .unwrap();
        assert_eq!(rows.len(), 2, "{selection}");
        for (row, file) in rows.iter().zip(["a.native", "z.native"]) {
            assert_eq!(
                row["file"],
                format!("sources/library/{file}"),
                "{selection}"
            );
            assert_eq!(
                row["source_identity"],
                json!({"authority": "agent-ix", "identity": identity(file)}),
                "{selection}"
            );
            assert!(handoff.join(row["file"].as_str().unwrap()).is_file());
        }
        fsl_command::checked_handoff::compile(&handoff)
            .expect("the handoff recompiles with each library's caller-selected identity");
        fsl_command::checked_handoff::verify(&handoff).expect("the handoff verifies");
        let document = fsl_command::command::inspect_handoff_with_operand(&handoff, "handoff");
        let outcome: Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
        )
        .unwrap();
        assert_eq!(outcome["category"], "success", "{outcome}");
    }
}

#[test]
#[trace("FR-517-AC-27", "FR-850-AC-12", "TC-1312", "TC-2410")]
fn transitive_library_calls_run_with_only_handoff_artifacts() {
    let directory = tempfile::tempdir().unwrap();
    let request = prepare(directory.path(), false);
    let manifest: Value = serde_json::from_slice(
        &std::fs::read(directory.path().join("handoff/dependencies.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(
        manifest,
        json!({"format": "filament.checked-handoff.dependencies/1", "dependencies": [{"identity": "test/a", "directory": "dependencies/0"}, {"identity": "test/z", "directory": "dependencies/1"}]})
    );
    std::fs::remove_dir_all(directory.path().join("handoff/sources")).unwrap();
    std::fs::remove_file(directory.path().join("unit.native")).unwrap();
    for library in request["libraries"].as_array().unwrap() {
        std::fs::remove_file(
            directory
                .path()
                .join(library["source"]["file"].as_str().unwrap()),
        )
        .unwrap();
    }
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 0, "{result}");
    assert_eq!(
        result["outcome"]["value"],
        json!({"type":"integer", "value":"42"}),
        "{result}"
    );
    let (exit, result) = run(
        directory.path(),
        json!({"file": "handoff/checked-package.json"}),
    );
    assert_eq!(
        exit, 20,
        "bare files cannot discover neighboring dependency evidence: {result}"
    );
    assert_eq!(result["code"], "missing_import", "{result}");
    assert_eq!(result["cause"], "missing-selection", "{result}");
    assert_eq!(
        result["details"]["path"], "/request/package/lock/dependency_selections/0",
        "{result}"
    );
}

#[test]
#[trace("FR-517-AC-28", "FR-850-AC-13", "TC-1312", "TC-2410")]
fn diamond_closure_shares_one_artifact_and_missing_transitive_supply_refuses() {
    let directory = tempfile::tempdir().unwrap();
    let mut request = prepare(directory.path(), true);
    request.as_object_mut().unwrap().remove("handoff");
    request["call"] = json!({"function": "answer", "arguments": []});
    let (source_exit, source_result) =
        run_request(directory.path(), request.clone(), Default::default());
    assert_eq!(source_exit, 0, "{source_result}");
    assert_eq!(
        source_result["outcome"]["value"],
        json!({"type":"integer", "value":"42"}),
        "{source_result}"
    );
    for file in [
        "unit.native",
        "left.native",
        "right.native",
        "shared.native",
    ] {
        std::fs::remove_file(directory.path().join(file)).unwrap();
    }
    std::fs::remove_dir_all(directory.path().join("handoff/sources")).unwrap();
    let manifest_file = directory.path().join("handoff/dependencies.json");
    let manifest: Value = serde_json::from_slice(&std::fs::read(&manifest_file).unwrap()).unwrap();
    assert_eq!(manifest["dependencies"].as_array().unwrap().len(), 3);
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, source_exit, "{result}");
    assert_eq!(result["outcome"], source_result["outcome"], "{result}");
    let mut omitted = manifest.clone();
    omitted["dependencies"].as_array_mut().unwrap().pop();
    std::fs::write(&manifest_file, serde_json::to_vec(&omitted).unwrap()).unwrap();
    assert!(directory
        .path()
        .join("handoff/dependencies/2/checked-package.json")
        .is_file());
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["stage"], "request", "{result}");
    assert_eq!(result["code"], "missing_import", "{result}");
    assert_eq!(result["cause"], "missing-selection", "{result}");
    assert_eq!(
        result["details"]["path"], "/lock/dependency_selections/0",
        "{result}"
    );
    assert!(
        result
            .to_string()
            .contains("dependencies/0/checked-package.json"),
        "{result}"
    );
    assert!(result.to_string().contains("test/shared"), "{result}");
    let selection =
        json!({"package": {"directory": "handoff"}, "models": [], "items": [{"claim": "Missing"}]});
    let (exit, result) = analyze(directory.path(), selection.clone(), 1 << 20);
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["items"], json!([]), "{result}");
    assert_eq!(result["last_stage"], Value::Null, "{result}");
    let diagnostic = &result["diagnostics"][0];
    assert_eq!(diagnostic["code"], "missing_import", "{result}");
    assert_eq!(diagnostic["cause"], "missing-selection", "{result}");
    assert_eq!(
        diagnostic["details"]["path"], "/lock/dependency_selections/0",
        "{result}"
    );
    assert!(
        diagnostic["message"]
            .as_str()
            .unwrap()
            .contains("dependencies/0/checked-package.json"),
        "{result}"
    );
    assert!(
        diagnostic["message"]
            .as_str()
            .unwrap()
            .contains("test/shared"),
        "{result}"
    );
    std::fs::write(&manifest_file, serde_json::to_vec(&manifest).unwrap()).unwrap();
    std::fs::remove_file(
        directory
            .path()
            .join("handoff/dependencies/2/checked-package.json"),
    )
    .unwrap();
    let (exit, result) = analyze(directory.path(), selection, 1 << 20);
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["items"], json!([]), "{result}");
    assert_eq!(result["last_stage"], Value::Null, "{result}");
    let diagnostic = &result["diagnostics"][0];
    assert_eq!(diagnostic["code"], "invalid_package", "{result}");
    assert_eq!(diagnostic["cause"], "missing-file", "{result}");
    assert_eq!(diagnostic["details"]["path"], Value::Null, "{result}");
    assert!(
        diagnostic["message"]
            .as_str()
            .unwrap()
            .contains("dependencies/2/checked-package.json"),
        "{result}"
    );
}

#[test]
#[trace("FR-850-AC-13", "FR-850-AC-14", "TC-2410")]
fn malformed_manifests_and_missing_indexed_witnesses_refuse_before_a_call() {
    let directory = tempfile::tempdir().unwrap();
    prepare(directory.path(), false);
    let handoff = directory.path().join("handoff");
    let manifest_file = handoff.join("dependencies.json");
    let original = std::fs::read(&manifest_file).unwrap();
    for (raw, cause, pointer) in [
        ("not json", "malformed-file", ""),
        ("{\"format\":7,\"dependencies\":[]}", "malformed-file", "/format"),
        ("{\"format\":\"filament.checked-handoff.dependencies/2\",\"dependencies\":[]}", "unknown-format", "/format"),
        ("{\"format\":\"filament.checked-handoff.dependencies/1\",\"format\":\"filament.checked-handoff.dependencies/1\",\"dependencies\":[]}", "malformed-file", "/format"),
        ("{\"format\":\"filament.checked-handoff.dependencies/1\",\"dependencies\":[{\"identity\":\"test/a\",\"directory\":\"../escape\"}]}", "invalid-value", "/dependencies/0/directory"),
        ("{\"format\":\"filament.checked-handoff.dependencies/1\",\"dependencies\":[{\"identity\":\"test/a\",\"directory\":\"/absolute\"}]}", "invalid-value", "/dependencies/0/directory"),
        ("{\"format\":\"filament.checked-handoff.dependencies/1\",\"dependencies\":[{\"identity\":\"test/a\",\"directory\":\"dependencies/7\"}]}", "invalid-value", "/dependencies/0/directory"),
    ] {
        std::fs::write(&manifest_file, raw).unwrap();
        let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
        assert_eq!(exit, 20, "{raw}: {result}");
        assert_eq!(result["stage"], "request", "{result}");
        assert_eq!(result["code"], "invalid_package", "{result}");
        assert_eq!(result["cause"], cause, "{result}");
        assert_eq!(result["details"]["path"], pointer, "{result}");
        assert!(result.to_string().contains("dependencies.json"), "{result}");
    }
    std::fs::write(&manifest_file, original).unwrap();
    for file in [
        "dependencies.json",
        "dependencies/0/checked-package.json",
        "dependencies/0/identities.json",
        "dependencies/0/equality.json",
        "dependencies/1/identities.json",
        "dependencies/1/equality.json",
    ] {
        let path = handoff.join(file);
        let bytes = std::fs::read(&path).unwrap();
        std::fs::remove_file(&path).unwrap();
        let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
        assert_eq!(exit, 20, "{file}: {result}");
        assert_eq!(result["code"], "invalid_package", "{result}");
        assert_eq!(result["cause"], "missing-file", "{result}");
        assert!(result.to_string().contains(file), "{result}");
        std::fs::write(path, bytes).unwrap();
    }
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 0, "unchanged positive control: {result}");
}

fn analyze(directory: &Path, request: Value, replay_input_bytes: u64) -> (u8, Value) {
    let path = directory.join("analyze.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-analyze/1", "request": request})).unwrap(),
    )
    .unwrap();
    let mut caller = fsl_command::command::CommandLimits::analyze();
    assert!(fsl_foundation::SettingLimits::set_bound(
        &mut caller,
        fsl_foundation::Setting::ReplayInputBytes,
        replay_input_bytes,
    ));
    match fsl_command::command::analyze_with_limits(
        &path,
        fsl_command::command::RunLimits::default(),
        &caller,
        &mut crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    ) {
        Ok(result) => (result.exit_code, result.value.as_value().clone()),
        Err(error) => (
            error.category().exit_code(),
            serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                    .unwrap(),
            )
            .unwrap(),
        ),
    }
}

fn replay_boundary(
    directory: &Path,
    request: &Value,
    unlimited: &Value,
    root_bytes: u64,
    external_bytes: u64,
    refused_external_bytes: u64,
) -> (u64, Value, Value) {
    // The existing decoder runs first. At the root file length it measures
    // the unchanged encoded request, independently of the later artifact charge.
    let (_, measured) = analyze(directory, request.clone(), root_bytes);
    let cause = &measured["items"][0]["record"]["cause"];
    assert_eq!(cause["code"], "stage_limit_exceeded", "{measured}");
    let message = cause["message"]
        .as_str()
        .expect("the original byte refusal is retained");
    let baseline = message
        .split_once("encoded size ")
        .and_then(|(_, rest)| rest.split_whitespace().next())
        .and_then(|value| value.parse::<u64>().ok())
        .expect("the typed byte refusal renders its attempted encoded size");
    assert!(
        baseline > root_bytes,
        "target and source metadata remain charged"
    );
    let total = baseline.checked_add(external_bytes).unwrap();
    // FR-255-AC-1: `actual` is the count the refused charge would have reached.
    // The package route charges the supplied artifacts together before any
    // recompile (`total`); the source route charges each library package as it
    // is emitted, so its refused charge is the first emitted library (`test/a`,
    // which `test/z` imports).
    let crossing = baseline.checked_add(refused_external_bytes).unwrap();
    let (exit, refused) = analyze(directory, request.clone(), baseline);
    assert_eq!(
        exit, 22,
        "the item-local replay refusal keeps FR-621's inconclusive exit: {refused}"
    );
    assert_eq!(refused["category"], "inconclusive", "{refused}");
    assert_eq!(refused["items"].as_array().unwrap().len(), 2, "{refused}");
    assert_eq!(
        refused["items"][0]["record"]["result"], "inconclusive",
        "{refused}"
    );
    assert_eq!(
        refused["items"][0]["record"]["cause"],
        json!({
            "kind": "replay-refused", "code": "stage_limit_exceeded", "cause": "input-bytes-exceeded",
            "setting": "replay.input_bytes", "bound": baseline.to_string(),
            "message": fsl_replay::BoundExceeded { bound: baseline, actual: u128::from(crossing) }.to_string(),
        }),
        "the encoded request fits; only unique external artifacts exceed the allowance: {refused}"
    );
    assert_eq!(
        refused["items"][1]["record"], unlimited["items"][1]["record"],
        "the proved sibling's full record is unaffected"
    );
    let (exit, exact) = analyze(directory, request.clone(), total);
    assert_eq!(
        exit, 10,
        "exact root-plus-external allowance reproduces the refutation: {exact}"
    );
    assert_eq!(
        exact["items"], unlimited["items"],
        "no root is charged a second time: {exact}"
    );
    (
        baseline,
        exact,
        refused["items"][0]["record"]["cause"].clone(),
    )
}

/// FR-850-AC-15: both routes refuse the same request with the same code, cause
/// and setting; the package route's `actual` is its baseline plus every supplied
/// artifact (all sizes are known before any work), and the source route's is the
/// size reached when the bound was crossed: above the bound and at most that
/// total. Both routes admit at the total (asserted by `replay_boundary`).
fn assert_bound_rule(source: (u64, &Value), package: (u64, &Value), external_bytes: u64) {
    let (source_baseline, source_cause) = source;
    let (package_baseline, package_cause) = package;
    for member in ["kind", "code", "cause", "setting"] {
        assert_eq!(source_cause[member], package_cause[member], "{member}");
    }
    let actual = |cause: &Value| -> u64 {
        cause["message"]
            .as_str()
            .and_then(|message| message.split_once("encoded size "))
            .and_then(|(_, rest)| rest.split_whitespace().next())
            .and_then(|value| value.parse().ok())
            .expect("the refusal renders its reached size")
    };
    assert_eq!(actual(package_cause), package_baseline + external_bytes);
    let reached = actual(source_cause);
    assert!(reached > source_baseline, "the crossing is over the bound");
    assert!(
        reached <= source_baseline + external_bytes,
        "the crossing is at most the supplied total"
    );
}

#[test]
#[trace("FR-850-AC-12", "FR-850-AC-15", "TC-2410")]
fn transitive_library_claim_analysis_and_replay_equal_source_after_source_deletion() {
    let directory = tempfile::tempdir().unwrap();
    let directory = directory.path();
    let mut compile = prepare(directory, false);
    std::fs::remove_dir_all(directory.join("handoff")).unwrap();
    let unit = format!("{HEADER}\
        profile paths = \"filament.temporal.infinite-trace/v1\";\n\
        import \"test/z\" as z;\n\
        model M = \"test/counter\";\n\
        pre Space using v on M::Counter::inc {{ self.value < 3 }}\n\
        post Inc using v on M::Counter::inc {{ self.value - pre(self.value) = 1 }}\n\
        temporal Bounded using paths over (c: M::Counter) clock \"model-steps\" on origin {{ always holds(c.value <= 3) }}\n\
        temporal LibraryBound using paths over (c: M::Counter) clock \"model-steps\" on origin {{ always holds(c.value <= z::answer() - 40) }}\n");
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    std::fs::write(
        directory.join("counter.json"),
        include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
    )
    .unwrap();
    let models = json!([{"format": "semantic-ir/2.0.0", "source": source("counter.json")}]);
    compile["models"] = models.clone();
    compile["handoff"]["package_name"] = source("unit.native")["identity"].clone();
    let compile_path = directory.join("compile.json");
    std::fs::write(
        &compile_path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": compile})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the library-dependent Counter compiles");
    std::fs::write(directory.join("start.json"), serde_json::to_vec(&json!({"format": "filament.state.snapshot/v1", "identity": {"authority": "contracts", "identity": "counter-start"}, "observation": "current", "model": {"identity": "test/counter"}, "anchor": {"kind": "initialization", "name": "counter-start"}, "populations": [{"population": "ix://test/counter/counters", "complete": true, "objects": [{"key": "counter", "type": "ix://test/counter/Counter", "fields": {"value": {"integer": "0"}}}]}]})).unwrap()).unwrap();
    let source_request = json!({"program": {"source": source("unit.native")}, "libraries": compile["libraries"], "models": models, "documents": [{"file": "start.json"}], "items": [{"claim": "LibraryBound"}, {"claim": "Bounded"}]});
    let (source_exit, source_result) = analyze(directory, source_request.clone(), 1 << 20);
    assert_eq!(
        source_result["items"][0]["record"]["result"], "refuted",
        "{source_result}"
    );
    assert_eq!(
        source_result["items"][1]["record"]["result"], "proved",
        "{source_result}"
    );
    assert_eq!(
        source_result["items"][0]["replay"]["reproduced"], true,
        "{source_result}"
    );
    let root_bytes = std::fs::metadata(directory.join("handoff/checked-package.json"))
        .unwrap()
        .len();
    let external_bytes = (0..2)
        .map(|index| {
            std::fs::metadata(
                directory.join(format!("handoff/dependencies/{index}/checked-package.json")),
            )
            .unwrap()
            .len()
        })
        .sum();
    // `test/a` is imported by `test/z`, so it is the first library emitted and
    // the first package the allowance is charged for.
    let manifest: Value = serde_json::from_slice(
        &std::fs::read(directory.join("handoff/dependencies.json")).unwrap(),
    )
    .unwrap();
    let first_directory = manifest["dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["identity"] == "test/a")
        .and_then(|row| row["directory"].as_str())
        .expect("the manifest lists test/a");
    let first_external_bytes = std::fs::metadata(
        directory.join(format!("handoff/{first_directory}/checked-package.json")),
    )
    .unwrap()
    .len();
    assert!(
        first_external_bytes < external_bytes,
        "a later library follows the one that crosses"
    );
    assert!(external_bytes > 0);
    let (source_baseline, source_exact, source_cause) = replay_boundary(
        directory,
        &source_request,
        &source_result,
        root_bytes,
        external_bytes,
        first_external_bytes,
    );
    let package_request = json!({"package": {"directory": "handoff"}, "models": models, "documents": [{"file": "start.json"}], "items": [{"claim": "LibraryBound"}, {"claim": "Bounded"}]});
    std::fs::remove_dir_all(directory.join("handoff/sources")).unwrap();
    for file in ["unit.native", "a.native", "z.native"] {
        std::fs::remove_file(directory.join(file)).unwrap();
    }
    let (exit, result) = analyze(directory, package_request.clone(), 1 << 20);
    assert_eq!(exit, source_exit, "{result}");
    assert_eq!(result["items"], source_result["items"], "{result}");
    let (package_baseline, package_exact, package_cause) = replay_boundary(
        directory,
        &package_request,
        &result,
        root_bytes,
        external_bytes,
        external_bytes,
    );
    assert!(
        source_baseline > package_baseline,
        "source references and provisions keep their legitimate byte charges"
    );
    assert_eq!(source_exact["items"], package_exact["items"]);
    assert_bound_rule(
        (source_baseline, &source_cause),
        (package_baseline, &package_cause),
        external_bytes,
    );
}

#[test]
#[trace("FR-850-AC-15", "TC-2410")]
fn artifact_intake_counts_the_unique_closure_bytes_at_exact_and_one_short_bounds() {
    let directory = tempfile::tempdir().unwrap();
    prepare(directory.path(), true);
    let handoff = directory.path().join("handoff");
    let manifest: Value =
        serde_json::from_slice(&std::fs::read(handoff.join("dependencies.json")).unwrap()).unwrap();
    let mut files = vec![
        "checked-package.json".to_owned(),
        "dependencies.json".to_owned(),
        "identities.json".to_owned(),
        "equality.json".to_owned(),
    ];
    for row in manifest["dependencies"].as_array().unwrap() {
        for file in ["checked-package.json", "identities.json", "equality.json"] {
            files.push(format!("{}/{file}", row["directory"].as_str().unwrap()));
        }
    }
    assert_eq!(files.len(), 13, "the diamond's shared triple counts once");
    let bytes = files
        .iter()
        .map(|file| std::fs::read(handoff.join(file)).unwrap().len())
        .sum::<usize>();
    let request = json!({"models": [], "package": {"directory": "handoff"}, "call": {"function": "answer", "arguments": []}});
    for (bound, expected) in [(bytes, 0), (bytes - 1, 22)] {
        let (exit, result) = run_request(
            directory.path(),
            request.clone(),
            fsl_command::command::RunLimits {
                dependent_bytes: bound,
                ..Default::default()
            },
        );
        assert_eq!(exit, expected, "bound {bound}: {result}");
        if expected == 22 {
            assert_eq!(result["code"], "resource_exhausted", "{result}");
            assert!(result.to_string().contains("dependent_bytes"), "{result}");
            assert!(result.to_string().contains(&bound.to_string()), "{result}");
            assert!(result.to_string().contains("--dependent-bytes"), "{result}");
        }
    }
}

/// FR-850-AC-19: an equality-heavy handoff over 8 MiB is analyzed at the
/// published default limits to the source route's items.
#[test]
#[trace("FR-850-AC-19", "TC-2410")]
fn a_handoff_over_eight_mebibytes_is_analyzed_at_the_default_limits() {
    const HANDOFF_ENUM_MEMBER_COUNT: usize = 270;
    let directory = tempfile::tempdir().unwrap();
    let directory = directory.path();
    let mut unit = format!(
        "{HEADER}profile paths = \"filament.temporal.infinite-trace/v1\";\n\
         model M = \"test/counter\";\n\
         pre Space using v on M::Counter::inc {{ self.value < 3 }}\n\
         post Inc using v on M::Counter::inc {{ self.value - pre(self.value) = 1 }}\n\
         temporal Bounded using paths over (c: M::Counter) clock \"model-steps\" on origin {{ always holds(c.value <= 3) }}\n"
    );
    unit.push_str("enum Large {");
    for at in 0..HANDOFF_ENUM_MEMBER_COUNT {
        unit.push_str(&format!("Case{at:05},"));
    }
    unit.push_str(
        "}\nfunction same using v(a: Large, b: Large): Boolean pure { a = b }\n",
    );
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    std::fs::write(
        directory.join("counter.json"),
        include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
    )
    .unwrap();
    std::fs::write(
        directory.join("start.json"),
        json!({"format": "filament.state.snapshot/v1", "identity": {"authority": "contracts", "identity": "counter-start"}, "observation": "current", "model": {"identity": "test/counter"}, "anchor": {"kind": "initialization", "name": "counter-start"}, "populations": [{"population": "ix://test/counter/counters", "complete": true, "objects": [{"key": "counter", "type": "ix://test/counter/Counter", "fields": {"value": {"integer": "0"}}}]}]}).to_string(),
    )
    .unwrap();
    let models = json!([{"format": "semantic-ir/2.0.0", "source": source("counter.json")}]);
    let program = json!({"source": source("unit.native")});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        json!({"format": "native-compile/1", "request": {"models": models, "program": program,
            "handoff": {"directory": "handoff", "package_name": source("unit.native")["identity"],
                "native_join": {"storage": 1_u64 << 30}}}})
        .to_string(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().len())
        .expect("the handoff is written");
    let bytes = [
        "checked-package.json",
        "dependencies.json",
        "identities.json",
        "equality.json",
    ]
    .iter()
    .map(|file| {
        std::fs::metadata(directory.join("handoff").join(file))
            .unwrap()
            .len()
    })
    .sum::<u64>();
    assert!(bytes > 8 << 20, "the handoff has {bytes} bytes");
    let defaults = fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES;
    let request = |selected: Value| {
        let mut request = json!({"models": models, "documents": [{"file": "start.json"}],
            "items": [{"claim": "Bounded"}]});
        request
            .as_object_mut()
            .unwrap()
            .extend(selected.as_object().unwrap().clone());
        request
    };
    let (exit, packaged) = analyze(
        directory,
        request(json!({"package": {"directory": "handoff"}})),
        defaults,
    );
    assert_eq!(exit, 0, "{packaged}");
    assert_eq!(
        packaged["items"][0]["record"]["result"], "proved",
        "{packaged}"
    );
    let (exit, sourced) = analyze(directory, request(json!({"program": program})), defaults);
    assert_eq!(exit, 0, "{sourced}");
    assert_eq!(packaged["items"], sourced["items"]);
}

#[test]
#[trace("FR-850-AC-16", "TC-2410")]
fn a_domain_document_selected_only_by_a_library_is_bound_to_that_library() {
    let directory = tempfile::tempdir().unwrap();
    let directory = directory.path();
    let mut compile = prepare(directory, false);
    std::fs::remove_dir_all(directory.join("handoff")).unwrap();
    std::fs::write(directory.join("a.native"), format!("{HEADER}model M = \"test/counter\"; function answer using v(): Integer pure {{ 42 }}\n")).unwrap();
    std::fs::write(
        directory.join("counter.json"),
        include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
    )
    .unwrap();
    let models = json!([{"format": "semantic-ir/2.0.0", "source": source("counter.json")}]);
    compile["models"] = models.clone();
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": compile})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("a library-only model selection compiles");
    let request = json!({"models": models, "package": {"directory": "handoff"}, "call": {"function": "answer", "arguments": []}});
    let (exit, result) = run_request(directory, request.clone(), Default::default());
    assert_eq!(
        exit, 0,
        "library-only selected model is not extraneous: {result}"
    );
    assert_eq!(
        result["outcome"]["value"],
        json!({"type": "integer", "value": "42"})
    );
    let (exit, result) = run(directory, json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["code"], "missing_import", "{result}");
    assert_eq!(result["cause"], "missing-selection", "{result}");
    assert!(result.to_string().contains("test/counter"), "{result}");
    assert!(
        result
            .to_string()
            .contains("dependencies/0/checked-package.json"),
        "{result}"
    );
    let changed = std::fs::read_to_string(directory.join("counter.json"))
        .unwrap()
        .replace("test/counter", "test/replacement-counter")
        .into_bytes();
    crate::fixture_package_input([changed.as_slice()])
        .expect("the replacement passes outer validation before dependency selection");
    std::fs::write(directory.join("counter.json"), changed).unwrap();
    let (exit, result) = run_request(directory, request, Default::default());
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["code"], "missing_import", "{result}");
    assert_eq!(result["cause"], "missing-selection", "{result}");
    assert!(result.to_string().contains("test/counter"), "{result}");
    assert!(
        result
            .to_string()
            .contains("dependencies/0/checked-package.json"),
        "{result}"
    );
}

#[test]
#[trace("FR-850-AC-13", "FR-850-AC-14", "TC-2410")]
fn foreign_artifacts_and_dependency_witnesses_and_unsafe_files_are_refused() {
    let directory = tempfile::tempdir().unwrap();
    prepare(directory.path(), false);
    let handoff = directory.path().join("handoff");
    let package = handoff.join("dependencies/1/checked-package.json");
    let original = std::fs::read(&package).unwrap();
    std::fs::copy(
        handoff.join("dependencies/0/checked-package.json"),
        &package,
    )
    .unwrap();
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["cause"], "conflicting-definition", "{result}");
    assert!(
        result
            .to_string()
            .contains("dependencies/1/checked-package.json"),
        "{result}"
    );
    std::fs::write(&package, original).unwrap();
    let witness = handoff.join("dependencies/1/identities.json");
    let original = std::fs::read(&witness).unwrap();
    std::fs::copy(handoff.join("dependencies/0/identities.json"), &witness).unwrap();
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{result}");
    assert!(
        result
            .to_string()
            .contains("dependencies/1/identities.json"),
        "{result}"
    );
    std::fs::write(&witness, original).unwrap();
    let equality = handoff.join("dependencies/1/equality.json");
    let original = std::fs::read(&equality).unwrap();
    std::fs::copy(handoff.join("dependencies/0/equality.json"), &equality).unwrap();
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["cause"], "refused-file", "{result}");
    assert!(
        result.to_string().contains("dependencies/1/equality.json"),
        "{result}"
    );
    std::fs::write(&equality, original).unwrap();
    std::fs::remove_file(&package).unwrap();
    std::fs::create_dir(&package).unwrap();
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["cause"], "invalid-value", "{result}");
    #[cfg(unix)]
    {
        std::fs::remove_dir(&package).unwrap();
        std::os::unix::fs::symlink(
            handoff.join("dependencies/0/checked-package.json"),
            &package,
        )
        .unwrap();
        let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
        assert_eq!(exit, 20, "{result}");
        assert_eq!(result["cause"], "invalid-value", "{result}");
    }
}

fn tree(directory: &Path) -> std::collections::BTreeMap<std::path::PathBuf, Vec<u8>> {
    let mut files = std::collections::BTreeMap::new();
    let mut pending = vec![directory.to_path_buf()];
    while let Some(path) = pending.pop() {
        for entry in std::fs::read_dir(path).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else {
                files.insert(
                    path.strip_prefix(directory).unwrap().to_path_buf(),
                    std::fs::read(path).unwrap(),
                );
            }
        }
    }
    files
}

#[test]
#[trace("FR-517-AC-27", "FR-517-AC-28", "FR-850-AC-12", "TC-1312", "TC-2410")]
fn dependency_handoff_is_deterministic_under_provision_order_and_refuses_conflicts_atomically() {
    let directory = tempfile::tempdir().unwrap();
    let mut request = prepare(directory.path(), false);
    let original = tree(&directory.path().join("handoff"));
    request["libraries"].as_array_mut().unwrap().reverse();
    request["handoff"]["directory"] = json!("reordered");
    let path = directory.path().join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("reordered library provision remains valid");
    assert_eq!(tree(&directory.path().join("reordered")), original);
    request["libraries"]
        .as_array_mut()
        .unwrap()
        .push(json!({"identity": "test/a", "source": source("z.native")}));
    request["handoff"]["directory"] = json!("conflicting");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    assert!(
        fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
            .map(|outcome| outcome.package_bytes().to_vec())
            .is_err(),
        "conflicting provisions cannot choose the first artifact"
    );
    assert!(
        !directory.path().join("conflicting").exists(),
        "a refused write leaves no partial directory"
    );
    std::fs::write(
        directory.path().join("unit.native"),
        format!("{HEADER}function answer using v(): Integer pure {{ 42 }}\n"),
    )
    .unwrap();
    request["libraries"] = json!([]);
    request["handoff"]["directory"] = json!("empty");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("import-free handoff writes an explicit empty closure");
    assert_eq!(std::fs::read(directory.path().join("empty/dependencies.json")).unwrap(), b"{\n  \"format\": \"filament.checked-handoff.dependencies/1\",\n  \"dependencies\": []\n}\n");
    assert!(!directory.path().join("empty/dependencies").exists());
    std::fs::remove_file(directory.path().join("empty/dependencies.json")).unwrap();
    let (exit, outcome) = analyze(
        directory.path(),
        json!({"package": {"directory": "empty"}, "models": [], "items": [{"claim": "Missing"}]}),
        1 << 20,
    );
    assert_eq!(exit, 20, "{outcome}");
    assert_eq!(outcome["items"], json!([]), "{outcome}");
    assert_eq!(outcome["last_stage"], Value::Null, "{outcome}");
    assert_eq!(
        outcome["diagnostics"][0]["code"], "invalid_package",
        "{outcome}"
    );
    assert_eq!(
        outcome["diagnostics"][0]["cause"], "missing-file",
        "{outcome}"
    );
    assert!(
        outcome["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("dependencies.json"),
        "{outcome}"
    );
}

#[test]
#[trace("FR-850-AC-13", "TC-2410")]
fn closure_cycles_keep_the_first_recorded_back_edge_and_manifest_order_is_canonical() {
    let directory = tempfile::tempdir().unwrap();
    prepare(directory.path(), false);
    let handoff = directory.path().join("handoff");
    let manifest_file = handoff.join("dependencies.json");
    let original = std::fs::read(&manifest_file).unwrap();
    let mut manifest: Value = serde_json::from_slice(&original).unwrap();
    manifest["dependencies"].as_array_mut().unwrap().reverse();
    std::fs::write(&manifest_file, serde_json::to_vec(&manifest).unwrap()).unwrap();
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["cause"], "invalid-value", "{result}");
    std::fs::write(&manifest_file, original).unwrap();
    let package = handoff.join("dependencies/0/checked-package.json");
    let package_bytes = std::fs::read(&package).unwrap();
    let mut value: Value = serde_json::from_slice(&package_bytes).unwrap();
    value["lock"]["dependency_selections"] = json!([{"identity": "test/z"}]);
    std::fs::write(&package, serde_json::to_vec(&value).unwrap()).unwrap();
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["code"], "invalid_package", "{result}");
    assert_eq!(result["cause"], "definition-cycle", "{result}");
    assert_eq!(
        result["details"]["path"], "/lock/dependency_selections/0",
        "{result}"
    );
    assert!(
        result
            .to_string()
            .contains("dependencies/0/checked-package.json"),
        "{result}"
    );
    assert!(
        result.to_string().contains("test/a") && result.to_string().contains("test/z"),
        "{result}"
    );
    std::fs::write(&package, package_bytes).unwrap();
    let root = handoff.join("checked-package.json");
    let mut value: Value = serde_json::from_slice(&std::fs::read(&root).unwrap()).unwrap();
    value["lock"]["dependency_selections"] = json!([{"identity": value["name"]}]);
    std::fs::write(root, serde_json::to_vec(&value).unwrap()).unwrap();
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{result}");
    assert_eq!(result["cause"], "definition-cycle", "{result}");
    assert_eq!(
        result["details"]["path"], "/lock/dependency_selections/0",
        "{result}"
    );
    assert!(
        result.to_string().contains("checked-package.json"),
        "{result}"
    );
}

#[test]
#[trace("FR-850-AC-15", "TC-2410")]
fn closure_expansion_shares_the_selected_file_limit_with_runtime_inputs() {
    let directory = tempfile::tempdir().unwrap();
    let mut imports = String::new();
    let mut libraries = Vec::new();
    for index in 0..20 {
        let identity = format!("test/lib{index:02}");
        let file = format!("lib{index:02}.native");
        imports.push_str(&format!("import \"{identity}\" as l{index:02};\n"));
        std::fs::write(
            directory.path().join(&file),
            format!("{HEADER}function answer using v(): Integer pure {{ {index} }}\n"),
        )
        .unwrap();
        libraries.push(json!({"identity": identity, "source": source(&file)}));
    }
    std::fs::write(
        directory.path().join("unit.native"),
        format!("{HEADER}{imports}function answer using v(): Integer pure {{ l00::answer() }}\n"),
    )
    .unwrap();
    let request = json!({"program": {"source": source("unit.native")}, "models": [], "libraries": libraries, "handoff": {"directory": "handoff", "package_name": "root", "native_join": {"storage": 1_u64 << 26}}});
    let path = directory.path().join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("twenty unique libraries fit the source intake");
    let artifacts = tree(&directory.path().join("handoff"));
    assert_eq!(
        artifacts
            .keys()
            .filter(|path| !path.starts_with("sources")
                && !matches!(path.to_str(), Some("selection.json" | "inventory.json")))
            .count(),
        64
    );
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(
        exit, 0,
        "exactly 64 selected artifact files complete: {result}"
    );
    // A runtime selection consumes the same shared file allowance. Its
    // content is deliberately absent: the file-count refusal precedes opening it.
    let documents = (0..16_321)
        .map(|index| json!({"file": format!("not-opened-{index}.json")}))
        .collect::<Vec<_>>();
    let request = json!({
        "package": {"directory": "handoff"},
        "models": [],
        "documents": documents,
        "items": []
    });
    // Keep this explicit one-MiB request ceiling below the new default while
    // still admitting the count-control envelope.
    let (exit, result) = analyze(directory.path(), request, 1 << 20);
    assert_eq!(exit, 22, "a 16,385th selected file stops intake: {result}");
    assert_eq!(result["category"], "incomplete", "{result}");
    assert_eq!(
        result["diagnostics"][0]["code"], "resource_exhausted",
        "{result}"
    );
    assert!(
        result.to_string().contains("selected files limit 16384"),
        "{result}"
    );
    let message = result["diagnostics"][0]["message"]
        .as_str()
        .unwrap_or_default();
    assert!(
        ["programs", "models", "observations", "extensions"]
            .iter()
            .any(|category| message.contains(&format!("exceeded: {category} requested"))),
        "the message names the file category in words: {message}"
    );
}

#[test]
#[trace("FR-850-AC-13", "TC-2410")]
fn every_raw_manifest_member_refusal_keeps_its_exact_pointer_before_analysis() {
    let directory = tempfile::tempdir().unwrap();
    prepare(directory.path(), true);
    let manifest = directory.path().join("handoff/dependencies.json");
    let original = std::fs::read(&manifest).unwrap();
    let format = "\"format\":\"filament.checked-handoff.dependencies/1\"";
    let cases = [
            ("not json".to_owned(), ""),
            ("{\"dependencies\":[]}".to_owned(), "/format"),
            (format!("{{{format},{format},\"dependencies\":[]}}"), "/format"),
            (format!("{{{format}}}"), "/dependencies"),
            (format!("{{{format},\"dependencies\":[],\"dependencies\":[]}}"), "/dependencies"),
            (format!("{{{format},\"dependencies\":[],\"extra\":0}}"), "/extra"),
            ("{\"format\":7,\"dependencies\":[]}".to_owned(), "/format"),
            (format!("{{{format},\"dependencies\":{{}}}}"), "/dependencies"),
            (format!("{{{format},\"dependencies\":[null]}}"), "/dependencies/0"),
            (format!("{{{format},\"dependencies\":[{{\"directory\":\"dependencies/0\"}}]}}"), "/dependencies/0/identity"),
            (format!("{{{format},\"dependencies\":[{{\"identity\":\"test/a\"}}]}}"), "/dependencies/0/directory"),
            (format!("{{{format},\"dependencies\":[{{\"identity\":\"test/a\",\"identity\":\"test/a\",\"directory\":\"dependencies/0\"}}]}}"), "/dependencies/0/identity"),
            (format!("{{{format},\"dependencies\":[{{\"identity\":\"test/a\",\"directory\":\"dependencies/0\",\"directory\":\"dependencies/0\"}}]}}"), "/dependencies/0/directory"),
            (format!("{{{format},\"dependencies\":[{{\"identity\":\"test/a\",\"directory\":\"dependencies/0\",\"extra\":0}}]}}"), "/dependencies/0/extra"),
            (format!("{{{format},\"dependencies\":[{{\"identity\":7,\"directory\":\"dependencies/0\"}}]}}"), "/dependencies/0/identity"),
            (format!("{{{format},\"dependencies\":[{{\"identity\":\"test/a\",\"directory\":7}}]}}"), "/dependencies/0/directory"),
        ];
    let unknown_format = String::from_utf8(original.clone()).unwrap().replace(
        "filament.checked-handoff.dependencies/1",
        "filament.checked-handoff.dependencies/2",
    );
    for (bytes, pointer, cause) in cases
        .into_iter()
        .map(|(bytes, pointer)| (bytes, pointer, "malformed-file"))
        .chain(std::iter::once((
            unknown_format,
            "/format",
            "unknown-format",
        )))
    {
        std::fs::write(&manifest, &bytes).unwrap();
        let request = json!({"package": {"directory": "handoff"}, "models": [], "items": [{"claim": "Missing"}]});
        let (exit, outcome) = analyze(directory.path(), request, 1 << 20);
        assert_eq!(exit, 20, "{bytes}: {outcome}");
        assert_eq!(outcome["category"], "refusal", "{outcome}");
        assert_eq!(outcome["last_stage"], Value::Null, "{outcome}");
        assert_eq!(outcome["items"], json!([]), "{outcome}");
        let diagnostic = &outcome["diagnostics"][0];
        assert_eq!(diagnostic["code"], "invalid_package", "{bytes}: {outcome}");
        assert_eq!(diagnostic["cause"], cause, "{bytes}: {outcome}");
        assert_eq!(diagnostic["details"]["path"], pointer, "{bytes}: {outcome}");
        assert!(
            diagnostic["message"]
                .as_str()
                .unwrap()
                .contains("dependencies.json"),
            "{outcome}"
        );
    }
    std::fs::write(manifest, original).unwrap();
    let (exit, outcome) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(
        exit, 0,
        "the unchanged positive control completes: {outcome}"
    );
}

#[test]
#[trace("FR-850-AC-13", "TC-2410")]
fn duplicate_and_unreachable_selected_identities_refuse_at_the_manifest_row() {
    use fsl_command::{checked_handoff, package_inputs};
    let directory = tempfile::tempdir().unwrap();
    prepare(directory.path(), false);
    let manifest_file = directory.path().join("handoff/dependencies.json");
    let original = std::fs::read(&manifest_file).unwrap();
    let mut manifest: Value = serde_json::from_slice(&original).unwrap();
    manifest["dependencies"][1]["identity"] = manifest["dependencies"][0]["identity"].clone();
    std::fs::write(&manifest_file, serde_json::to_vec(&manifest).unwrap()).unwrap();
    let (exit, outcome) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{outcome}");
    assert_eq!(outcome["cause"], "invalid-value", "{outcome}");
    assert_eq!(
        outcome["details"]["path"], "/dependencies/1/identity",
        "{outcome}"
    );

    let source = directory.path().join("unrelated.native");
    std::fs::write(
        &source,
        format!("{HEADER}function unrelated using v(): Integer pure {{ 7 }}"),
    )
    .unwrap();
    let unrelated = directory.path().join("unrelated");
    checked_handoff::write(
        &checked_handoff::CheckedHandoffRequest {
            emit: package_inputs::Request {
                source,
                package_name: "test/zz".to_owned(),
                models: vec![],
                libraries: vec![],
                execution_points: None,
                temporal_selections: vec![],
                out: None,
            },
            corpus: checked_handoff::Corpus::None,
            bounds: filament_exact::Bounds::new(
                fsl_replay_base::limits::default_value_limits(),
                filament_exact::Cancel::new(),
            ),
            storage: filament_exact::StorageBudget::new(
                filament_exact::StorageClass::Builder,
                1 << 28,
            ),
        },
        &unrelated,
    )
    .unwrap();
    let extra = directory.path().join("handoff/dependencies/2");
    std::fs::create_dir(&extra).unwrap();
    for name in ["checked-package.json", "identities.json", "equality.json"] {
        std::fs::copy(unrelated.join(name), extra.join(name)).unwrap();
    }
    let mut manifest: Value = serde_json::from_slice(&original).unwrap();
    manifest["dependencies"]
        .as_array_mut()
        .unwrap()
        .push(json!({
            "identity": "test/zz", "directory": "dependencies/2"
        }));
    std::fs::write(&manifest_file, serde_json::to_vec(&manifest).unwrap()).unwrap();
    let (exit, outcome) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{outcome}");
    assert_eq!(outcome["code"], "invalid_package", "{outcome}");
    assert_eq!(outcome["cause"], "invalid-value", "{outcome}");
    assert_eq!(
        outcome["details"]["path"], "/dependencies/2/identity",
        "{outcome}"
    );
    assert!(
        outcome.to_string().contains("dependencies.json"),
        "{outcome}"
    );
    let extra_package = extra.join("checked-package.json");
    let mut cyclic: Value =
        serde_json::from_slice(&std::fs::read(&extra_package).unwrap()).unwrap();
    cyclic["lock"]["dependency_selections"] = json!([{"identity": "test/zz"}]);
    std::fs::write(extra_package, serde_json::to_vec(&cyclic).unwrap()).unwrap();
    let (exit, outcome) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{outcome}");
    assert_eq!(outcome["cause"], "definition-cycle", "{outcome}");
    assert_eq!(
        outcome["details"]["path"], "/lock/dependency_selections/0",
        "{outcome}"
    );
    assert!(
        outcome
            .to_string()
            .contains("dependencies/2/checked-package.json"),
        "{outcome}"
    );
    std::fs::write(manifest_file, original).unwrap();
    let (exit, outcome) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(
        exit, 0,
        "unlisted physical artifacts are never searched: {outcome}"
    );
}

#[test]
#[trace("FR-850-AC-12", "TC-2410")]
fn nested_library_composites_keep_source_values_after_source_deletion() {
    let directory = tempfile::tempdir().unwrap();
    let mut request = prepare(directory.path(), false);
    std::fs::remove_dir_all(directory.path().join("handoff")).unwrap();
    for (file, body) in [
        ("a.native", "record A { level: Integer; } record NestedA { inner: A; } function answer using v(): Integer pure { let wrapped = NestedA{inner: A{level: 42}} in wrapped.inner.level }"),
        ("z.native", "import \"test/a\" as a; record LocalZ { level: Integer; } record Z { inner: LocalZ; } function answer using v(): Integer pure { let wrapped = Z{inner: LocalZ{level: a::answer()}} in wrapped.inner.level }"),
        ("unit.native", "import \"test/z\" as z; record LocalRoot { level: Integer; } record Wrapped { inner: LocalRoot; } function answer using v(): Integer pure { let wrapped = Wrapped{inner: LocalRoot{level: z::answer()}} in wrapped.inner.level }"),
    ] {
        std::fs::write(directory.path().join(file), format!("{HEADER}{body}")).unwrap();
    }
    std::fs::write(
        directory.path().join("compile.json"),
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(
        &directory.path().join("compile.json"),
    ))
    .map(|outcome| outcome.package_bytes().to_vec())
    .expect("library-local nested records and imported scalar calls are valid source");
    request.as_object_mut().unwrap().remove("handoff");
    request["call"] = json!({"function": "answer", "arguments": []});
    let (source_exit, source_result) = run_request(directory.path(), request, Default::default());
    assert_eq!(source_exit, 0, "{source_result}");
    assert_eq!(
        source_result["outcome"]["value"],
        json!({"type":"integer", "value":"42"}),
        "{source_result}"
    );
    for file in ["a.native", "z.native", "unit.native"] {
        std::fs::remove_file(directory.path().join(file)).unwrap();
    }
    std::fs::remove_dir_all(directory.path().join("handoff/sources")).unwrap();
    let (exit, result) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(
        exit, source_exit,
        "the strict bytes route keeps the valid nested types: {result}"
    );
    assert_eq!(result["outcome"], source_result["outcome"], "{result}");
}

#[test]
#[trace("FR-1039-AC-3", "FR-850-AC-4", "TC-2410")]
fn extraneous_models_keep_the_run_request_pointer_and_analyze_mapping() {
    let directory = tempfile::tempdir().unwrap();
    let mut compile = prepare(directory.path(), false);
    std::fs::remove_dir_all(directory.path().join("handoff")).unwrap();
    std::fs::write(
        directory.path().join("unit.native"),
        format!("{HEADER}function answer using v(): Integer pure {{ 42 }}"),
    )
    .unwrap();
    compile["libraries"] = json!([]);
    std::fs::write(
        directory.path().join("compile.json"),
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": compile})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(
        &directory.path().join("compile.json"),
    ))
    .map(|outcome| outcome.package_bytes().to_vec())
    .unwrap();
    std::fs::write(
        directory.path().join("counter.json"),
        include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
    )
    .unwrap();
    let models = json!([{"format": "semantic-ir/2.0.0", "source": source("counter.json")}]);
    let call = json!({"function": "answer", "arguments": []});
    let mut refused = Vec::new();
    for package in [
        json!({"file": "handoff/checked-package.json"}),
        json!({"directory": "handoff"}),
    ] {
        let (exit, positive) = run_request(
            directory.path(),
            json!({"package": package, "models": [], "call": call}),
            Default::default(),
        );
        assert_eq!(exit, 0, "{positive}");
        let (exit, outcome) = run_request(
            directory.path(),
            json!({"package": package, "models": models, "call": call}),
            Default::default(),
        );
        assert_eq!(exit, 20, "{outcome}");
        assert_eq!(outcome["stage"], "request", "{outcome}");
        assert_eq!(outcome["code"], "invalid-request", "{outcome}");
        assert!(
            outcome["message"]
                .as_str()
                .unwrap()
                .contains("/request/models/0"),
            "{outcome}"
        );
        assert!(
            outcome["message"]
                .as_str()
                .unwrap()
                .contains("test/counter"),
            "{outcome}"
        );
        refused.push(outcome);
    }
    assert_eq!(
        refused[0], refused[1],
        "file and directory preserve the complete original run refusal"
    );
    let (exit, outcome) = analyze(
        directory.path(),
        json!({"package": {"directory": "handoff"}, "models": models, "items": [{"claim": "Missing"}]}),
        1 << 20,
    );
    assert_eq!(exit, 20, "{outcome}");
    assert_eq!(outcome["items"], json!([]), "{outcome}");
    assert_eq!(outcome["last_stage"], Value::Null, "{outcome}");
    assert_eq!(
        outcome["diagnostics"][0]["code"], "invalid_package",
        "{outcome}"
    );
    assert_eq!(
        outcome["diagnostics"][0]["cause"], "conflicting-definition",
        "{outcome}"
    );
    assert!(
        outcome["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("test/counter"),
        "{outcome}"
    );
}

/// Adds to the prepared handoff a dependency artifact under the root's package
/// name, with its own witnesses and other content, as manifest row 0.
fn supply_under_root_name(directory: &Path) {
    use fsl_command::{checked_handoff, package_inputs};

    // Another content under the root's package name, with its own witnesses.
    let handoff = directory.join("handoff");
    let other_source = directory.join("other.native");
    std::fs::write(
        &other_source,
        format!("{HEADER}function answer using v(): Integer pure {{ 7 }}"),
    )
    .unwrap();
    let other = directory.join("other");
    checked_handoff::write(
        &checked_handoff::CheckedHandoffRequest {
            emit: package_inputs::Request {
                source: other_source,
                package_name: "dependency-root".to_owned(),
                models: vec![],
                libraries: vec![],
                execution_points: None,
                temporal_selections: vec![],
                out: None,
            },
            corpus: checked_handoff::Corpus::None,
            bounds: filament_exact::Bounds::new(
                fsl_replay_base::limits::default_value_limits(),
                filament_exact::Cancel::new(),
            ),
            storage: filament_exact::StorageBudget::new(
                filament_exact::StorageClass::Builder,
                1 << 28,
            ),
        },
        &other,
    )
    .unwrap();

    // The manifest stays ordered by identity, so the new row is row 0.
    let dependencies = handoff.join("dependencies");
    std::fs::rename(dependencies.join("1"), dependencies.join("2")).unwrap();
    std::fs::rename(dependencies.join("0"), dependencies.join("1")).unwrap();
    let extra = dependencies.join("0");
    std::fs::create_dir(&extra).unwrap();
    for name in ["checked-package.json", "identities.json", "equality.json"] {
        std::fs::copy(other.join(name), extra.join(name)).unwrap();
    }
    let manifest_file = handoff.join("dependencies.json");
    let mut manifest: Value =
        serde_json::from_slice(&std::fs::read(&manifest_file).unwrap()).unwrap();
    manifest["dependencies"] = json!([
        {"identity": "dependency-root", "directory": "dependencies/0"},
        {"identity": "test/a", "directory": "dependencies/1"},
        {"identity": "test/z", "directory": "dependencies/2"},
    ]);
    std::fs::write(&manifest_file, serde_json::to_vec(&manifest).unwrap()).unwrap();
}

#[test]
#[trace("FR-850-AC-13", "TC-2410")]
fn an_artifact_under_the_root_name_is_refused_unselected_and_selected() {
    let directory = tempfile::tempdir().unwrap();
    prepare(directory.path(), false);
    let dependencies = directory.path().join("handoff/dependencies");

    supply_under_root_name(directory.path());
    let (exit, outcome) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{outcome}");
    assert_eq!(outcome["code"], "invalid_package", "{outcome}");
    assert_eq!(outcome["cause"], "invalid-value", "{outcome}");
    assert_eq!(
        outcome["details"]["path"], "/dependencies/0/identity",
        "{outcome}"
    );

    // A library that selects the root's name closes a cycle back to the root.
    let library = dependencies.join("1/checked-package.json");
    let mut value: Value = serde_json::from_slice(&std::fs::read(&library).unwrap()).unwrap();
    value["lock"]["dependency_selections"] = json!([{"identity": "dependency-root"}]);
    std::fs::write(&library, serde_json::to_vec(&value).unwrap()).unwrap();
    let (exit, outcome) = run(directory.path(), json!({"directory": "handoff"}));
    assert_eq!(exit, 20, "{outcome}");
    assert_eq!(outcome["code"], "invalid_package", "{outcome}");
    assert_eq!(outcome["cause"], "definition-cycle", "{outcome}");
}

/// A closure that holds the root's name, directly or through a library, is an
/// import cycle for the directory loader whether or not an artifact is
/// supplied under that name, and refuses before any item runs.
#[test]
#[trace("FR-531-AC-63", "TC-1331")]
fn a_closure_holding_the_root_name_is_a_cycle_with_or_without_an_artifact() {
    for through_library in [false, true] {
        for supplied in [false, true] {
            let case = format!("through a library: {through_library}, supplied: {supplied}");
            let directory = tempfile::tempdir().unwrap();
            prepare(directory.path(), false);
            if supplied {
                supply_under_root_name(directory.path());
            }
            // The root selects `test/z`, which selects `test/a`.
            let (file, selections) = if through_library {
                let library = if supplied { 1 } else { 0 };
                (
                    format!("handoff/dependencies/{library}/checked-package.json"),
                    json!([{"identity": "dependency-root"}]),
                )
            } else {
                (
                    "handoff/checked-package.json".to_owned(),
                    json!([{"identity": "dependency-root"}, {"identity": "test/z"}]),
                )
            };
            let file = directory.path().join(file);
            let mut value: Value = serde_json::from_slice(&std::fs::read(&file).unwrap()).unwrap();
            value["lock"]["dependency_selections"] = selections;
            std::fs::write(&file, serde_json::to_vec(&value).unwrap()).unwrap();

            let (exit, outcome) = run(directory.path(), json!({"directory": "handoff"}));
            assert_eq!(exit, 20, "{case}: {outcome}");
            assert_eq!(outcome["code"], "invalid_package", "{case}: {outcome}");
            assert_eq!(outcome["cause"], "definition-cycle", "{case}: {outcome}");
            assert_eq!(outcome.get("outcome"), None, "{case}: {outcome}");
        }
    }
}
