// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-2141 and TC-2144 to TC-2147 (FR-760, FR-761): the pin check over the
//! workspace manifests, and the consumer API contract check that binds every
//! fact of the standard's consumer-fact inventory to a public accessor.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use ix_trace_rs::trace;
use serde_json::{json, Value};

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask sits in the workspace")
        .to_path_buf()
}

fn xtask(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_xtask"))
        .current_dir(workspace_root())
        .args(args)
        .output()
        .expect("xtask runs")
}

fn report(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn committed_bindings() -> Value {
    let text = fs::read_to_string(workspace_root().join("docs/consumer-facades.json"))
        .expect("the committed binding document");
    serde_json::from_str(&text).expect("bindings are JSON")
}

fn protocol_facts(bindings: &mut Value) -> &mut Vec<Value> {
    bindings["consumers"]
        .as_array_mut()
        .expect("consumers array")
        .iter_mut()
        .find(|consumer| consumer["consumer"] == "protocol")
        .expect("the protocol consumer is bound")["facts"]
        .as_array_mut()
        .expect("facts array")
}

/// Runs the contract check over `bindings` written to a scratch file.
fn check_with(bindings: &Value) -> Output {
    let scratch = tempfile::tempdir().expect("scratch directory");
    let path = scratch.path().join("consumer-facades.json");
    fs::write(&path, serde_json::to_vec_pretty(bindings).expect("encode")).expect("write");
    xtask(&[
        "consumer-facades",
        "--bindings",
        path.to_str().expect("UTF-8 path"),
    ])
}

#[test]
#[trace("TC-2141", "FR-760-AC-3", "FSpec-TC-1642", "FSpec-FR-660-AC-3")]
fn pin_check_passes_the_workspace_and_refuses_a_branch_dependency() {
    let workspace = xtask(&["pin-check"]);
    assert_eq!(workspace.status.code(), Some(0), "{}", report(&workspace));

    let scratch = tempfile::tempdir().expect("scratch directory");
    let manifest = scratch.path().join("Cargo.toml");
    fs::write(
        &manifest,
        "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n\
         [dependencies]\nfilament-contract-model = { git = \"https://github.com/agent-ix/filament-contract-ir\", branch = \"main\" }\n\n\
         [patch.\"https://github.com/agent-ix/filament-contract-ir\"]\nfilament-contract-model = { git = \"https://github.com/agent-ix/filament-contract-ir\", branch = \"main\" }\n",
    )
    .expect("write scratch manifest");
    fs::create_dir(scratch.path().join("src")).expect("src");
    fs::write(scratch.path().join("src/lib.rs"), "").expect("lib.rs");
    let refused = xtask(&[
        "pin-check",
        "--manifest",
        manifest.to_str().expect("UTF-8 path"),
    ]);
    let text = report(&refused);
    assert_eq!(refused.status.code(), Some(1), "{text}");
    assert!(text.contains("filament-contract-model"), "{text}");
    assert!(
        text.contains(manifest.to_str().expect("UTF-8 path")),
        "{text}"
    );

    fs::write(
        &manifest,
        "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n\
         [patch.\"https://github.com/agent-ix/filament-contract-ir\"]\nfilament-contract-model = { git = \"https://github.com/agent-ix/filament-contract-ir\", branch = \"main\" }\n",
    )
    .expect("write patch-only manifest");
    let refused = xtask(&[
        "pin-check",
        "--manifest",
        manifest.to_str().expect("UTF-8 path"),
    ]);
    let text = report(&refused);
    assert_eq!(refused.status.code(), Some(1), "{text}");
    assert!(text.contains("filament-contract-model"), "{text}");
    assert!(text.contains("uses branch"), "{text}");
    assert!(
        text.contains(manifest.to_str().expect("UTF-8 path")),
        "{text}"
    );

    fs::write(
        &manifest,
        "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n\
         [replace]\n\"filament-contract-model:0.1.0\" = { git = \"https://github.com/agent-ix/filament-contract-ir\", rev = \"deadbeef\" }\n",
    )
    .expect("write replace-only manifest");
    let refused = xtask(&[
        "pin-check",
        "--manifest",
        manifest.to_str().expect("UTF-8 path"),
    ]);
    let text = report(&refused);
    assert_eq!(refused.status.code(), Some(1), "{text}");
    assert!(text.contains("replace"), "{text}");
    assert!(
        text.contains("uses rev that is not a full 40-hex sha"),
        "{text}"
    );
}

#[test]
#[trace("TC-2141", "FR-760-AC-3")]
fn pin_check_accepts_tag_and_full_sha_rev_and_refuses_short_rev() {
    let scratch = tempfile::tempdir().expect("scratch directory");
    let manifest = scratch.path().join("Cargo.toml");
    let check = |dependency: &str| {
        fs::write(
            &manifest,
            format!(
                "[package]\nname = \"scratch\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n\
                 [dependencies]\nfilament-contract-model = {{ git = \"https://github.com/agent-ix/filament-contract-ir\"{dependency} }}\n"
            ),
        )
        .expect("write scratch manifest");
        xtask(&[
            "pin-check",
            "--manifest",
            manifest.to_str().expect("UTF-8 path"),
        ])
    };
    let sha = "f5c913bd0123456789abcdef0123456789abcdef";
    let tag = check(", tag = \"v1.2.3\"");
    assert_eq!(tag.status.code(), Some(0), "{}", report(&tag));
    let full = check(&format!(", rev = \"{sha}\""));
    assert_eq!(full.status.code(), Some(0), "{}", report(&full));
    let short = format!(", rev = \"{}\"", &sha[..8]);
    let non_hex = format!(", rev = \"{}z\"", &sha[..39]);
    let both = format!(", tag = \"v1.2.3\", rev = \"{sha}\"");
    for (dependency, message) in [
        (short.as_str(), "uses rev that is not a full 40-hex sha"),
        (non_hex.as_str(), "uses rev that is not a full 40-hex sha"),
        (", branch = \"main\"", "uses branch"),
        ("", "missing tag or full-sha rev"),
        (both.as_str(), "uses both tag and rev"),
    ] {
        let refused = check(dependency);
        let text = report(&refused);
        assert_eq!(refused.status.code(), Some(1), "{text}");
        assert!(text.contains(message), "{dependency}: {text}");
        assert!(text.contains("filament-contract-model"), "{text}");
    }
}

#[test]
#[trace("TC-2144", "FR-761-AC-1", "FSpec-TC-1646", "FSpec-FR-661-AC-3")]
fn the_contract_check_passes_over_the_committed_bindings() {
    let output = xtask(&["consumer-facades"]);
    let text = report(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    let bindings = committed_bindings();
    for consumer in bindings["consumers"].as_array().expect("consumers") {
        for fact in consumer["facts"].as_array().expect("facts") {
            let id = fact["fact"].as_str().expect("fact id");
            assert!(text.contains(id), "the report lists {id}: {text}");
            let module = consumer["module"].as_str().expect("facade module");
            for accessor in fact["accessors"].as_array().expect("accessors") {
                let path = format!("{module}::{}", accessor.as_str().expect("accessor"));
                assert!(
                    text.contains(&path),
                    "the report lists {id} at {path}: {text}"
                );
            }
        }
    }
    for path in [
        "fsl_replay::check_closed_form",
        "fsl_package::SchedulabilityRoot::obligation_identity",
        "fsl_package::checked_views::subject_kinds",
        "fsl_analyze::monitor_root::admit_progress_view",
    ] {
        assert!(text.contains(path), "the report lists {path}: {text}");
    }
}

#[test]
#[trace("TC-2144", "FR-761-AC-1")]
fn a_pending_field_is_rejected_by_the_closed_binding_schema() {
    let mut bindings = committed_bindings();
    let code_generation = bindings["consumers"]
        .as_array_mut()
        .expect("consumers")
        .iter_mut()
        .find(|consumer| consumer["consumer"] == "code-generation")
        .expect("code-generation consumer");
    let closed_form = code_generation["facts"]
        .as_array_mut()
        .expect("facts")
        .iter_mut()
        .find(|fact| fact["fact"] == "CF-CG-04")
        .expect("CF-CG-04 binding");
    closed_form["pending_ticket"] = json!("QSL-9999");

    let output = check_with(&bindings);
    let text = report(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(
        text.contains("binding fact: unexpected field pending_ticket"),
        "{text}"
    );
}

#[test]
#[trace("TC-2145", "FR-761-AC-2", "FSpec-TC-1646", "FSpec-FR-661-AC-3")]
fn an_accessor_no_module_exposes_fails_the_check() {
    let mut bindings = committed_bindings();
    let facts = protocol_facts(&mut bindings);
    let endpoints = facts
        .iter_mut()
        .find(|fact| fact["fact"] == "CF-PR-03")
        .expect("CF-PR-03 is bound");
    endpoints["accessors"] = json!(["no_such_accessor"]);
    let output = check_with(&bindings);
    let text = report(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("CF-PR-03"), "{text}");
    assert!(
        text.contains("fsl_package::protocol_view::no_such_accessor"),
        "{text}"
    );

    let mut private_binding = committed_bindings();
    let facts = protocol_facts(&mut private_binding);
    let endpoints = facts
        .iter_mut()
        .find(|fact| fact["fact"] == "CF-PR-03")
        .expect("CF-PR-03 is bound");
    endpoints["accessors"] = json!(["argument"]);
    let private = check_with(&private_binding);
    let text = report(&private);
    assert_eq!(private.status.code(), Some(1), "{text}");
    assert!(text.contains("CF-PR-03"), "{text}");
    assert!(
        text.contains("fsl_package::protocol_view::argument"),
        "{text}"
    );
}

#[test]
#[trace("TC-2145", "FR-761-AC-2")]
fn a_support_only_method_cannot_be_a_consumer_accessor() {
    let mut bindings = committed_bindings();
    let observation = bindings["consumers"]
        .as_array_mut()
        .expect("consumers")
        .iter_mut()
        .find(|consumer| consumer["consumer"] == "observation")
        .expect("observation consumer");
    observation["facts"][0]["accessors"] = json!(["TemporalSubjectView::with_profile"]);
    let output = check_with(&bindings);
    let text = report(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("CF-OB-01: unresolved public accessor fsl_package::checked_views::TemporalSubjectView::with_profile"), "{text}");
}

#[test]
#[trace("TC-2146", "FR-761-AC-3", "FSpec-TC-1646", "FSpec-FR-661-AC-3")]
fn an_unbound_inventory_fact_fails_the_check() {
    let mut bindings = committed_bindings();
    protocol_facts(&mut bindings).retain(|fact| fact["fact"] != "CF-PR-05");
    let output = check_with(&bindings);
    let text = report(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("CF-PR-05"), "{text}");
    assert!(text.contains("unbound"), "{text}");
}

#[test]
#[trace("TC-2147", "FR-761-AC-4", "FSpec-TC-1646", "FSpec-FR-661-AC-3")]
fn a_binding_with_no_inventory_fact_fails_the_check() {
    let mut bindings = committed_bindings();
    protocol_facts(&mut bindings).push(json!({"fact": "CF-PR-99", "accessors": ["protocol_view"]}));
    let output = check_with(&bindings);
    let text = report(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("CF-PR-99"), "{text}");
}

/// FR-761-AC-1: the committed binding document names each consumer once,
/// gives each a module, and binds each fact once to at least one accessor.
#[test]
#[trace("TC-2144", "FR-761-AC-1")]
fn the_committed_bindings_name_each_consumer_and_fact_once() {
    let bindings = committed_bindings();
    assert_eq!(bindings["bindings"], "fsl.consumer-facade-bindings/v1");
    let consumers = bindings["consumers"].as_array().expect("consumers");
    let mut consumer_names = std::collections::BTreeSet::new();
    let mut fact_ids = std::collections::BTreeSet::new();
    for consumer in consumers {
        let name = consumer["consumer"].as_str().expect("consumer name");
        assert!(consumer_names.insert(name), "{name} is bound twice");
        assert!(
            consumer["module"]
                .as_str()
                .is_some_and(|module| !module.is_empty()),
            "{name} names no module"
        );
        for fact in consumer["facts"].as_array().expect("facts") {
            let id = fact["fact"].as_str().expect("fact id");
            assert!(fact_ids.insert(id), "{id} is bound twice");
            assert!(
                fact["accessors"]
                    .as_array()
                    .is_some_and(|accessors| !accessors.is_empty()),
                "{id} names no accessor"
            );
        }
    }
}
