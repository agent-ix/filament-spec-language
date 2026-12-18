// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-alias ownership, source order, and ordinary lookup refusal.

use std::path::Path;

use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::super::{
    compile_config_version, compile_config_version_with_model, from_source_then_package, run,
    source,
};
use super::{spine, Case};

fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
}

#[test]
#[trace("FR-531-AC-84")]
fn model_aliases_preserve_each_handoffs_root_declaration_order() {
    const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    std::fs::write(dir.join("model.json"), spine::DOMAIN_PACKAGE).unwrap();
    std::fs::write(
        dir.join("dependency.fsl"),
        format!(
            "{HEADER}
        model Dependency = \"example/config-version\";
        pre Check using v on Dependency::ConfigVersion::attemptUpdate {{ true }}
        function answer using v(): Integer pure {{ 42 }}"
        ),
    )
    .unwrap();
    std::fs::write(
        dir.join("program.fsl"),
        format!(
            "{HEADER}
        import \"test/dependency\" as dep;
        model Zebra = \"example/config-version\";
        model Apple = \"example/config-version\";
        function answer using v(): Integer pure {{ dep::answer() }}"
        ),
    )
    .unwrap();
    let models = json!([{"format":"semantic-ir/2.0.0", "source": {
        "file":"model.json", "authority":"agent-ix", "identity":"example/config-version",
        "document":"ConfigVersion", "formal_revision":1}}]);
    let path = dir.join("compile.json");
    let compile = json!({"format":"native-compile/2", "accounting_policy":"filament.value.accounting/v2", "request": {
        "models":models, "program":{"source":source("program.fsl")},
        "libraries":[{"identity":"test/dependency", "source":source("dependency.fsl")}],
        "handoff":{"directory":"handoff", "package_name":"alias-root", "native_join": {
            "work_units":1_u64 << 40, "storage":1_u64 << 24}}}});
    std::fs::write(&path, serde_json::to_vec(&compile).unwrap()).unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .expect("the root and the model-selecting dependency compile");

    let root = read_json(&dir.join("handoff/identities.json"));
    let dependencies = read_json(&dir.join("handoff/dependencies.json"));
    let dependency = &dependencies["dependencies"][0];
    assert_eq!(dependency["identity"], "test/dependency");
    let dependency_path = dir
        .join("handoff")
        .join(dependency["directory"].as_str().unwrap());
    let dependency_identities = read_json(&dependency_path.join("identities.json"));
    let binding = |alias| json!({"alias":alias, "model":"example/config-version"});
    assert_eq!(
        root["model_aliases"],
        json!([binding("Zebra"), binding("Apple")])
    );
    assert_eq!(
        dependency_identities["model_aliases"],
        json!([binding("Dependency")])
    );
    std::fs::remove_file(dir.join("program.fsl")).unwrap();
    std::fs::remove_file(dir.join("dependency.fsl")).unwrap();
    let (exit, outcome) = run(
        dir,
        json!({"models":models, "package":{"directory":"handoff"},
        "call":{"function":"answer", "arguments":[]}}),
    );
    assert_eq!(exit, 0, "{outcome}");
}

#[test]
#[trace("FR-1039-AC-19")]
fn admitted_handoff_frame_lookup_reports_the_sources_missing_name() {
    for operation in [
        "Unknown::ConfigVersion::attemptUpdate",
        "Config::ConfigVersion::unknown",
    ] {
        let directory = tempfile::tempdir().unwrap();
        let models = compile_config_version(directory.path(), Case::Advanced);
        let clause = json!({"selection":{"frame":{"operation":operation, "invocation":"call"}},
            "observations":{"call":"spine-invocation.json", "pre":"spine-pre-snapshot.json",
                "post":"spine-post-snapshot.json"}});
        let (source, package) =
            from_source_then_package(directory.path(), &models, json!({"clause":clause}));
        assert_eq!(source.0, 20, "{source:?}");
        assert_eq!(
            source.1["disposition"]["refusal"]["cause"], "missing-name",
            "{source:?}"
        );
        assert_eq!(package, source, "{operation}");
    }
}

#[test]
#[trace("FR-1039-AC-19")]
fn ambiguous_effective_operation_has_the_sources_full_result() {
    const MODEL: &str = "ix://example/config-version/";
    let directory = tempfile::tempdir().unwrap();
    let models = compile_config_version_with_model(directory.path(), Case::Advanced, |path| {
        let mut document = read_json(path);
        let origin = |identity: &str| {
            json!({"generated": {
            "generatorIdentity":identity, "generatorVersion":"1.0.0", "inputIdentities":[identity]}})
        };
        let type_node = |name, parents: &[&str], declares| {
            let identity = format!("{MODEL}{name}");
            let operation = format!("{identity}/choose");
            let operations = if declares {
                json!([{
                    "identity":operation, "name":"choose", "params":[], "pre":[], "post":[],
                    "frame":{"modifies":[], "creates":[], "deletes":[]}, "origin":origin(&operation)
                }])
            } else {
                json!([])
            };
            let parents: Vec<_> = parents
                .iter()
                .map(|parent| format!("{MODEL}{parent}"))
                .collect();
            json!({"identity":identity, "displayName":name,
                "kind":{"module":"example/config-version", "name":"object_type"},
                "roles":[], "constraints":[], "extensions":[], "unknownPolicy":"reject",
                "origin":origin(&identity), "supertypes":parents, "fields":[], "operations":operations})
        };
        document["types"].as_array_mut().unwrap().extend([
            type_node("Left", &["ConfigVersion"], true),
            type_node("Right", &["ConfigVersion"], true),
            type_node("Fork", &["Left", "Right"], false),
        ]);
        std::fs::write(path, serde_json::to_vec(&document).unwrap()).unwrap();
    });
    let operation = "Config::Fork::choose";
    let checked = read_json(&directory.path().join("package.json"));
    let declarations: Vec<_> = checked["operation_effects"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|effect| effect["operation"] == "choose")
        .map(|effect| effect["declaring"]["path"][2].as_str().unwrap())
        .collect();
    assert_eq!(
        declarations,
        [
            "ix://example/config-version/Left",
            "ix://example/config-version/Right",
        ]
    );
    let clause = json!({"selection":{"frame":{"operation":operation, "invocation":"call"}},
        "observations":{"call":"spine-invocation.json", "pre":"spine-pre-snapshot.json",
            "post":"spine-post-snapshot.json"}});
    let (source, package) =
        from_source_then_package(directory.path(), &models, json!({"clause":clause}));
    assert_eq!(source.0, 20, "{source:?}");
    assert_eq!(
        source.1["disposition"]["refusal"]["cause"], "missing-name",
        "{source:?}"
    );
    assert_eq!(package, source);
}
