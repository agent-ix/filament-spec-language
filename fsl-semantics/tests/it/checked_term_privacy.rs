// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-4: outside `filament-checked`, a struct literal of a checked
//! term and a write to a `Node` field fail to compile, and a paired probe
//! that only names the same provider type compiles.
//!
//! The probes are compiled with `rustc` against the provider's own rlib, so
//! they name the types that exist, not FSL copies of them.

use crate::cargo_artifacts::{dependency_dirs, newest_rlib, search_arguments};
use ix_trace_rs::trace;
use std::path::Path;
use std::process::{Command, Output};

/// A provider type, its path from the provider's root and a private field.
struct Term {
    path: &'static str,
    field: &'static str,
}

const TERMS: [Term; 3] = [
    Term {
        path: "filament_checked::node::CheckedBody",
        field: "nodes",
    },
    Term {
        path: "filament_checked::node::Node",
        field: "kind",
    },
    Term {
        path: "filament_checked::model::operation::OperationSelection",
        field: "object",
    },
];

fn compile(directory: &Path, source: &str) -> Output {
    let dependencies = dependency_dirs();
    let file = directory.join("probe.rs");
    std::fs::write(&file, source).expect("probe source");
    Command::new("rustc")
        .arg("--edition=2021")
        .arg("--crate-type=lib")
        .arg("--crate-name")
        .arg("checked_term_privacy_probe")
        .arg(&file)
        .arg("--extern")
        .arg(format!(
            "filament_checked={}",
            newest_rlib(&dependencies, "filament_checked").display()
        ))
        .args(search_arguments(&dependencies))
        .arg("--out-dir")
        .arg(directory)
        .output()
        .expect("rustc probe invocation")
}

fn assert_fails_with(directory: &Path, source: &str, text: &str) {
    let output = compile(directory, source);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "probe compiled: {source}");
    assert!(
        stderr.contains(text),
        "expected {text} for {source}, got: {stderr}"
    );
}

#[test]
#[trace("TC-400", "FR-400-AC-4")]
fn checked_terms_are_private_outside_the_provider() {
    let directory = tempfile::tempdir().expect("probe directory");
    for term in TERMS {
        let literal = format!(
            "pub fn f() {{ let _ = {} {{ {}: loop {{}} }}; }}\n",
            term.path, term.field
        );
        assert_fails_with(directory.path(), &literal, "private field");
        let named = format!("pub fn f(_: Option<{}>) {{}}\n", term.path);
        let output = compile(directory.path(), &named);
        assert!(
            output.status.success(),
            "the paired probe naming {} must compile: {}",
            term.path,
            String::from_utf8_lossy(&output.stderr)
        );
    }
    assert_fails_with(
        directory.path(),
        "pub fn f(node: &mut filament_checked::node::Node) { node.value_type = loop {}; }\n",
        "private",
    );
}
