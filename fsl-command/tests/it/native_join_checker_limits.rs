// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255-AC-66: the user's `i2.work_units` and `i2.native_join_storage`
//! bound the `NativeJoinBudget` of the checked-handoff compile route.

use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
const WIDE: u64 = 1 << 40;

fn source(file: &str) -> Value {
    json!({"file": file, "authority": "agent-ix", "identity": format!("test:native-join:{file}"),
        "document": "NativeJoinCheckerLimits", "formal_revision": 1})
}

/// One handoff compile of a unit with two library dependencies, with the
/// request's `native_join` member.
fn handoff_compile(work_units: u64, storage: u64) -> Result<(), Value> {
    let directory = tempfile::tempdir().unwrap();
    let files = [
        (
            "a.native",
            "record A { level: Integer; } function answer using v(): Integer pure { 42 }",
        ),
        (
            "z.native",
            "import \"test/a\" as a; function answer using v(): Integer pure { a::answer() }",
        ),
        (
            "unit.native",
            "import \"test/z\" as z; function answer using v(): Integer pure { z::answer() }",
        ),
    ];
    for (file, body) in files {
        std::fs::write(directory.path().join(file), format!("{HEADER}{body}\n")).unwrap();
    }
    let request = json!({"models": [], "program": {"source": source("unit.native")},
        "libraries": [
            {"identity": "test/a", "source": source("a.native")},
            {"identity": "test/z", "source": source("z.native")}],
        "handoff": {"directory": "handoff", "package_name": "root",
            "native_join": {"work_units": work_units, "storage": storage}}});
    write_and_compile(directory.path(), &request)
}

fn write_and_compile(directory: &Path, request: &Value) -> Result<(), Value> {
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/2", "accounting_policy":"filament.value.accounting/v2", "request": request})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|_| ())
        .map_err(|error| error.value().expect("a refusal envelope"))
}

fn smallest_sufficient(ceiling: u64, succeeds: impl Fn(u64) -> bool) -> u64 {
    assert!(succeeds(ceiling), "the ceiling suffices");
    let (mut low, mut high) = (0_u64, ceiling);
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if succeeds(middle) {
            high = middle;
        } else {
            low = middle;
        }
    }
    high
}

fn refusal_text(result: Result<(), Value>) -> String {
    result.expect_err("the short allowance refuses").to_string()
}

/// FR-255-AC-66: the compile request's `handoff.native_join.work_units` bounds
/// the handoff's `NativeJoinBudget`; one below the need refuses naming `i2.work_units`.
#[test]
#[trace("FR-255-AC-66")]
fn the_handoff_native_join_work_units_member_bounds_its_budget() {
    let need = smallest_sufficient(WIDE, |bound| handoff_compile(bound, WIDE).is_ok());
    assert!(need > 1, "the handoff charges work: {need}");
    let text = refusal_text(handoff_compile(need - 1, WIDE));
    assert!(
        text.contains("i2.work_units") && text.contains("native join budget"),
        "{text}"
    );
}

/// FR-255-AC-66: the compile request's `handoff.native_join.storage` bounds
/// the handoff's `NativeJoinBudget`; one below the need refuses naming `i2.native_join_storage`.
#[test]
#[trace("FR-255-AC-66")]
fn the_handoff_native_join_storage_member_bounds_its_budget() {
    let need = smallest_sufficient(WIDE, |bound| handoff_compile(WIDE, bound).is_ok());
    assert!(need > 1, "the handoff charges storage: {need}");
    let text = refusal_text(handoff_compile(WIDE, need - 1));
    assert!(
        text.contains("i2.native_join_storage") && text.contains("native join budget"),
        "{text}"
    );
}
