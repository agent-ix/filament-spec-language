// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native request intake shared by emitted compilation and checked consumers.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use fsl_command::command::{self, RequestOverrides, RunLimits};
use fsl_foundation::{Setting, SourceIdentity};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const SOURCE: &[u8] = include_bytes!("../../../tests/fixtures/spine-compile.native");

fn request(directory: &Path, source: &[u8]) -> (PathBuf, Value) {
    fs::write(directory.join("source.native"), source).unwrap();
    let path = directory.join("compile.json");
    let value = json!({"format":"native-compile/1","request":{
        "models":[],"program":{"source":{"file":"source.native","authority":"author",
            "identity":"callback/package","document":"Original","formal_revision":7}}
    }});
    fs::write(&path, serde_json::to_vec(&value).unwrap()).unwrap();
    (path, value)
}

#[test]
#[trace("FR-350-AC-69")]
fn checked_callback_borrows_the_authored_s4_unit_without_writing_artifacts() {
    let directory = tempfile::tempdir().unwrap();
    let (path, _) = request(directory.path(), SOURCE);
    let calls = Cell::new(0);
    let functions = command::with_checked_compile_request(
        &path,
        RunLimits::default(),
        &RequestOverrides::default(),
        |checked| {
            calls.set(calls.get() + 1);
            assert_eq!(
                checked.source().identity(),
                &SourceIdentity::new("author", "callback/package")
            );
            assert_eq!(checked.source().path(), "source.native");
            assert_eq!(checked.source().text().as_bytes(), SOURCE);
            assert_eq!(checked.package().graph().package_name(), "callback/package");
            checked.package().graph().functions().len()
        },
    )
    .expect("checked unit");
    assert_eq!(calls.get(), 1);
    assert_eq!(functions, 2);
    assert_eq!(
        fs::read_dir(directory.path()).unwrap().count(),
        2,
        "no package, handoff or output written"
    );
}

#[test]
#[trace("FR-350-AC-69", "FR-869-AC-1", "FR-869-AC-2")]
fn checked_callback_and_compile_share_request_dependent_and_stage_limits() {
    let directory = tempfile::tempdir().unwrap();
    let (path, _) = request(directory.path(), SOURCE);
    let syntax = BTreeMap::from([(Setting::S1Tokens, 1)]);
    for (run_limits, overrides) in [
        (
            RunLimits {
                request_bytes: 1,
                ..RunLimits::default()
            },
            RequestOverrides::default(),
        ),
        (
            RunLimits {
                dependent_bytes: 1,
                ..RunLimits::default()
            },
            RequestOverrides::default(),
        ),
        (
            RunLimits::default(),
            RequestOverrides {
                limits: Some(&syntax),
                ..RequestOverrides::default()
            },
        ),
    ] {
        let callback = command::with_checked_compile_request(&path, run_limits, &overrides, |_| {
            panic!("refused input reached callback")
        })
        .expect_err("callback input limit");
        let emitted =
            command::compile_outcome_with_limits_and_overrides(&path, run_limits, &overrides)
                .err()
                .expect("emitted input limit");
        let callback = callback.value().unwrap();
        let emitted = emitted.value().unwrap();
        assert_eq!(
            callback, emitted,
            "both routes preserve the same typed limit refusal"
        );
    }
}

#[test]
#[trace("FR-350-AC-69")]
fn checked_callback_shares_strict_request_and_source_admission() {
    let directory = tempfile::tempdir().unwrap();
    let (path, mut value) = request(directory.path(), SOURCE);
    value["request"]["misspelled"] = json!(true);
    fs::write(&path, serde_json::to_vec(&value).unwrap()).unwrap();
    for bad_source in [false, true] {
        if bad_source {
            value["request"]
                .as_object_mut()
                .unwrap()
                .remove("misspelled");
            fs::write(&path, serde_json::to_vec(&value).unwrap()).unwrap();
            fs::write(
                directory.path().join("source.native"),
                b"language \"wrong\" edition \"1-draft\";",
            )
            .unwrap();
        }
        let callback = command::with_checked_compile_request(
            &path,
            RunLimits::default(),
            &RequestOverrides::default(),
            |_| panic!("refused request reached callback"),
        )
        .expect_err("callback admission");
        let emitted = command::compile_outcome_with_limits_and_overrides(
            &path,
            RunLimits::default(),
            &RequestOverrides::default(),
        )
        .err()
        .expect("emitted admission");
        assert_eq!(callback.value().unwrap(), emitted.value().unwrap());
    }
}

#[test]
#[trace("FR-350-AC-69")]
fn checked_callback_refuses_output_handoff_and_model_unit_modes() {
    let directory = tempfile::tempdir().unwrap();
    let (path, original) = request(directory.path(), SOURCE);
    fs::remove_file(directory.path().join("source.native")).unwrap();
    for (member, offered) in [
        ("output", json!({"package":"out.json"})),
        (
            "handoff",
            json!({"directory":"handoff", "package_name":"held"}),
        ),
    ] {
        let mut value = original.clone();
        value["request"][member] = offered;
        fs::write(&path, serde_json::to_vec(&value).unwrap()).unwrap();
        let error = command::with_checked_compile_request(
            &path,
            RunLimits::default(),
            &RequestOverrides::default(),
            |_| panic!("side-effect request reached callback"),
        )
        .expect_err("artifact selection refused before missing source read");
        let error = error.value().unwrap();
        assert_eq!(error["code"], "invalid_request", "{error}");
        assert_eq!(error["details"]["member"], member, "{error}");
    }
    fs::write(&path, serde_json::to_vec(&original).unwrap()).unwrap();
    let output = directory.path().join("override.json");
    let overrides = RequestOverrides {
        output: Some(&output),
        ..RequestOverrides::default()
    };
    let error =
        command::with_checked_compile_request(&path, RunLimits::default(), &overrides, |_| {
            panic!("output override reached callback")
        })
        .expect_err("output override refused");
    assert_eq!(error.value().unwrap()["details"]["member"], "output");
    assert!(!output.exists());
    let (path, _) = request(
        directory.path(),
        b"language \"ix:native\" edition \"1-draft\";\ndomain \"example/model\";\n",
    );
    let error = command::with_checked_compile_request(
        &path,
        RunLimits::default(),
        &RequestOverrides::default(),
        |_| panic!("model unit reached callback"),
    )
    .expect_err("model unit is not an FSL checked unit");
    assert_eq!(error.value().unwrap()["details"]["member"], "program");
    assert!(!directory.path().join("handoff").exists());
    assert!(!directory.path().join("out.json").exists());
}
