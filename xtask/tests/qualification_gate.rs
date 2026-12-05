// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2049: the `qualify` gate fails on a vector whose recorded outcome
//! differs from the compiler's, runs the published corpus when no `--corpus`
//! is given, and is reachable from the Makefile without `CORPUS=`.

use std::fs;
use std::path::Path;
use std::process::Command;

use ix_trace_rs::trace;
use serde_json::Value;

#[path = "common/qualify_fixture.rs"]
mod fixture;

fn makefile() -> String {
    fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../Makefile")).unwrap()
}

#[test]
#[ignore = "qualify joins CI_CHECKS once the published corpus qualifies under the Driver host (see the PR body)"]
fn ci_checks_include_qualify() {
    let makefile = makefile();
    let checks = makefile
        .lines()
        .find_map(|line| line.strip_prefix("CI_CHECKS :="))
        .expect("the Makefile has a CI_CHECKS line");
    assert!(checks.split_whitespace().any(|name| name == "qualify"));
}

#[test]
fn the_qualify_recipe_needs_no_corpus_argument() {
    let makefile = makefile();
    let recipe = makefile
        .split_once("\nqualify:\n")
        .expect("a qualify target")
        .1
        .lines()
        .take_while(|line| line.starts_with('\t'))
        .collect::<Vec<_>>();
    assert!(recipe
        .iter()
        .any(|line| line.contains("--package xtask -- qualify")));
    assert!(recipe.iter().all(|line| !line.contains("test -n")));
}

#[trace("FR-353-AC-6")]
#[test]
fn without_corpus_the_published_corpus_is_read_and_the_missing_host_refuses() {
    let output = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .arg("qualify")
        .output()
        .expect("xtask starts");
    let stderr = String::from_utf8_lossy(&output.stderr);
    // A usage refusal would mean no default corpus; the published corpus holds
    // native analysis vectors, which the command line cannot host.
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(stderr.contains("missing-analysis-host"), "{stderr}");
    assert!(output.stdout.is_empty());
}

#[trace("FR-353-AC-2")]
#[test]
fn a_vector_whose_expected_value_differs_from_the_compilers_fails_the_run() {
    let fixture = fixture::fixture();
    let (code, control) = fixture::run(&fixture);
    assert_eq!(code, 0, "the unmodified fixture qualifies: {control}");
    assert_eq!(control["verdict"], "qualified");

    let path = fixture::corpus_file(&fixture);
    let mut document: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let positive = document["vectors"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|vector| vector["class"] == "positive")
        .unwrap();
    positive["expected"]["value"] = serde_json::json!({"recorded": "differs"});
    fs::write(&path, serde_json_canonicalizer::to_vec(&document).unwrap()).unwrap();

    let (code, report) = fixture::run(&fixture);
    assert_eq!(code, 1, "{report}");
    assert_eq!(report["verdict"], "not-qualified");
    assert_eq!(report["capabilities"][0]["outcome"], "failed");
    let corpus = report["parts"]
        .as_array()
        .unwrap()
        .iter()
        .find(|part| part["part"] == "corpus")
        .unwrap();
    assert_eq!(corpus["result"], "failed");
    assert_eq!(corpus["failures"], serde_json::json!(["V1-BACK-025"]));
}
