// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-104: `=` types only an arithmetic operand against an `Int[..]` peer, so
//! a dispatch call returning `Integer` compared with an `Int[..]` field is
//! refused `ill_typed`/`type-mismatch` by `fsl run`.

use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

const MODEL: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"example/shop\";\n\
    object Order identity (id) {\n\
      id: Int[0, 9999];\n\
      weight: WEIGHT;\n\
      operation measure(n: Integer): Integer;\n\
    }\n\
    population orders: Order;\n";

fn model(weight: &str) -> String {
    MODEL.replace("WEIGHT", weight)
}

fn program(comparison: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = \"example/shop\";\n\
         body B using v on M::Order::measure(n) {{ n + 7 }}\n\
         invariant Q using v on M::Order at current {{ {comparison} }}\n"
    )
}

const SNAPSHOT: &str = r#"{
  "format": "filament.state.snapshot/v1",
  "identity": {"authority": "agent-ix", "identity": "test:dispatch-field:current"},
  "model": {"identity": "example/shop"},
  "observation": "current",
  "anchor": {"kind": "handler", "name": "validate"},
  "populations": [{
    "population": "ix://example/shop/orders",
    "complete": true,
    "objects": [{
      "key": "o1",
      "type": "ix://example/shop/Order",
      "fields": {"id": {"integer": "1"}, "weight": {"integer": "7"}}
    }]
  }]
}"#;

fn source(file: &str) -> Value {
    json!({"file": file, "authority": "agent-ix",
        "identity": format!("test:dispatch-field:{file}"),
        "document": file, "formal_revision": 1})
}

/// Runs the invariant `comparison` over the one order whose `weight` is declared
/// `weight`; its exit code and
/// result document.
fn run(weight: &str, comparison: &str) -> (u8, Value) {
    let directory = tempfile::tempdir().expect("temporary directory");
    let dir: &Path = directory.path();
    std::fs::create_dir_all(dir.join("data")).unwrap();
    std::fs::write(dir.join("model.fsl"), model(weight)).unwrap();
    std::fs::write(dir.join("program.fsl"), program(comparison)).unwrap();
    std::fs::write(dir.join("data/current.json"), SNAPSHOT).unwrap();
    let request = json!({"format": "native-run/2", "accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [{"format": "native-model-unit/1", "source": source("model.fsl")}],
        "program": {"source": source("program.fsl")},
        "clause": {
            "selection": {"clause": {"name": "Q", "observation": "current",
                "self": {"population": "ix://example/shop/orders", "key": "o1"},
                "anchor": {"kind": "handler", "name": "validate"}}},
            "observations": {"current": "data/current.json"}}}});
    let path = dir.join("run.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    match command::run(&command::RunRequest::new(&path, &crate::negotiation::Fr290)) {
        Ok(result) => (result.exit_code, result.value.as_value().clone()),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

/// `self.measure(0)` is declared `Integer` and `self.weight` is `Int[0, 9999]`:
/// a call is no arithmetic operand, so the comparison is refused at compile
/// time, at the whole comparison. With `weight: Integer` both sides are
/// `Integer` and the comparison is decided. In `1 * self.weight` integer
/// multiply gives `Integer`, so there too both sides are `Integer` and the
/// comparison is decided.
#[test]
#[trace("FR-104-AC-12")]
fn dispatch_result_equal_to_bounded_field_is_ill_typed() {
    let (exit, value) = run("Int[0, 9999]", "self.measure(0) = self.weight");
    assert_eq!(exit, 20, "{value}");
    assert_eq!(
        value["disposition"]["refusal"]["code"], "ill_typed",
        "{value}"
    );
    assert_eq!(
        value["disposition"]["refusal"]["cause"], "type-mismatch",
        "{value}"
    );
    assert_eq!(value["disposition"]["stage"], "compile", "{value}");
    // The refusal region is the whole comparison in the program source, not
    // the call or the field alone.
    let comparison = "self.measure(0) = self.weight";
    let start = program(comparison).find(comparison).unwrap();
    let locus = &value["disposition"]["refusal"]["locus"];
    assert_eq!(locus["kind"], "region", "{value}");
    assert_eq!(locus["start"], start, "{value}");
    assert_eq!(locus["end"], start + comparison.len(), "{value}");

    for (weight, comparison) in [
        ("Integer", "self.measure(0) = self.weight"),
        ("Int[0, 9999]", "self.measure(0) = 1 * self.weight"),
    ] {
        let (exit, value) = run(weight, comparison);
        assert_eq!(exit, 0, "{weight} {comparison}: {value}");
    }
}
