// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kept model contracts exclude precondition transfer; unit clauses and own guards prove ranges.

use fsl_command::command::{self, CompileRequest, RunRequest};
use fsl_replay::Operation;
use ix_trace_rs::trace;
use serde_json::{json, Value};

#[test]
#[trace("FR-577-AC-37")]
fn kept_contracts_exclude_precondition_range_transfer_through_public_commands() {
    let mut failures = Vec::new();
    for (name, parameter, pre, difference, guarded) in [
        ("strict", "", "self.id > 0", "pre(self.id) - 1", false),
        ("inclusive", "", "1 <= self.id", "pre(self.id) - 1", false),
        (
            "path",
            "amount: Int[0, 999]",
            "amount <= self.id",
            "pre(self.id) - amount",
            false,
        ),
        ("absent", "", "", "pre(self.id) - 1", false),
        ("own_guard", "", "", "pre(self.id) - 1", true),
    ] {
        for post_first in [false, true] {
            let body = if guarded {
                format!("pre(self.id) > 0 implies self.id = {difference}")
            } else {
                format!("self.id = {difference}")
            };
            let model_pre = if pre.is_empty() {
                String::new()
            } else {
                format!("pre CanPay {{ {pre} }};\n")
            };
            let model_post = format!("post Paid {{ {body} }};\n");
            let source_pre = if pre.is_empty() {
                String::new()
            } else {
                format!("pre CanPay using P on M::Order::pay {{ {pre} }}\n")
            };
            let source_post = format!("post Paid using P on M::Order::pay {{ {body} }}\n");
            let ordered = |pre: &str, post: &str| {
                if post_first {
                    format!("{post}{pre}")
                } else {
                    format!("{pre}{post}")
                }
            };
            for route in ["model-unit", "compiled-document", "source-operation"] {
                let directory = tempfile::tempdir().unwrap();
                let clauses = if route == "source-operation" {
                    String::new()
                } else {
                    ordered(&model_pre, &model_post)
                };
                let operation_declaration = if clauses.is_empty() {
                    format!("operation pay({parameter}): Boolean modifies self.id;\n")
                } else {
                    format!(
                        "operation pay({parameter}): Boolean modifies self.id {{\n{clauses}}}\n"
                    )
                };
                let model = format!(
                    "language \"ix:native\" edition \"1-draft\";\n\
                     domain \"example/shop\";\n\
                     object Order identity (id) {{\n\
                     id: Int[0, 999];\n\
                     {operation_declaration}}}\n"
                );
                std::fs::write(directory.path().join("shop.fsl"), &model).unwrap();
                let (file, format) = if route == "model-unit" {
                    ("shop.fsl", "native-model-unit/1")
                } else {
                    let packages = fsl_model_intake::package_input([model.as_bytes()])
                        .expect("model intake preserves the operation declarations");
                    let tree = packages.get("example/shop").unwrap().tree();
                    std::fs::write(
                        directory.path().join("shop.json"),
                        serde_json::to_vec(tree).unwrap(),
                    )
                    .unwrap();
                    ("shop.json", "semantic-ir/2.0.0")
                };
                let source_clauses = if route == "source-operation" {
                    ordered(&source_pre, &source_post)
                } else {
                    String::new()
                };
                let program = format!(
                    "language \"ix:native\" edition \"1-draft\";\n\
                     profile P = \"filament.model.complete/v1\";\n\
                     model M = \"example/shop\";\n\
                     {source_clauses}\
                     function one using P(): Int[1, 1] pure {{ 1 }}\n"
                );
                std::fs::write(directory.path().join("program.fsl"), &program).unwrap();
                let request = json!({
                    "models": [{"format": format, "source": super::model_unit_request::source(file)}],
                    "program": {"source": super::model_unit_request::source("program.fsl")}
                });
                for operation in ["compile", "run"] {
                    let mut request = request.clone();
                    if operation == "run" {
                        request["call"] = json!({"function": "one", "arguments": [],
                            "accounting": {"work_units": 1000}});
                    }
                    let path = directory.path().join(format!("{operation}.json"));
                    std::fs::write(
                        &path,
                        serde_json::to_vec(&json!({
                            "format": format!("native-{operation}/1"), "request": request
                        }))
                        .unwrap(),
                    )
                    .unwrap();
                    let result = if operation == "compile" {
                        command::compile(&CompileRequest::new(&path)).map(|_| (0, Value::Null))
                    } else {
                        command::run(&RunRequest::new(&path, &crate::negotiation::Fr290))
                            .map(|result| (result.exit_code, result.value.as_value().clone()))
                    };
                    let (exit, outcome) = match result {
                        Ok(result) => result,
                        Err(error) => (
                            error.category().exit_code(),
                            serde_json::from_slice(
                                &fsl_command::outcome_format::outcome_document_bytes(
                                    &error.outcome_document(if operation == "compile" {
                                        Operation::Package
                                    } else {
                                        Operation::Execute
                                    }),
                                )
                                .unwrap(),
                            )
                            .unwrap(),
                        ),
                    };
                    let label = format!("{name}/{route}/{operation}/post_first={post_first}");
                    eprintln!("{label}: exit={exit} {outcome}");
                    let refused = name == "absent" || (!guarded && route != "source-operation");
                    if refused {
                        let diagnostic = &outcome["diagnostics"][0];
                        let locus = &diagnostic["locus"];
                        let (identity, start) = if route == "source-operation" {
                            ("test:program.fsl", program.find(difference).unwrap())
                        } else {
                            (
                                "ix://example/shop/Order/Paid",
                                body.find(difference).unwrap(),
                            )
                        };
                        if exit != 20
                            || diagnostic["code"] != "undefined_expression"
                            || diagnostic["cause"] != "unproved-range"
                            || locus["source"]["identity"] != identity
                            || locus["start"] != start
                            || locus["end"] != start + difference.len()
                        {
                            failures.push(format!("{label}: expected unproved-range at {identity}[{start}, {}), got {outcome}", start + difference.len()));
                        }
                    } else {
                        if exit != 0 {
                            failures.push(format!(
                                "{label}: expected range proof, exit={exit} {outcome}"
                            ));
                        }
                        if operation == "run"
                            && outcome["outcome"]["value"]
                                != json!({"type": "integer", "value": "1"})
                        {
                            failures.push(format!(
                                "{label}: expected scalar constant 1, got {outcome}"
                            ));
                        }
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
#[trace("FR-577-AC-37")]
fn guarded_abstraction_shop_fixture_is_admitted_through_the_public_run_command() {
    let directory = tempfile::tempdir().unwrap();
    let shop =
        include_str!("../../../fsl-model-intake/tests/fixtures/abstraction-rust-shop.native");
    std::fs::write(directory.path().join("shop.fsl"), shop).unwrap();
    let program = r#"language "ix:native" edition "1-draft";
profile P = "filament.model.complete/v1";
model M = "example/shop";
abstraction Link using P { type M::Order to "store::Order" { id to "id"; }; }
function one using P(): Int[1, 1] pure { 1 }
"#;
    std::fs::write(directory.path().join("program.fsl"), program).unwrap();
    let path = directory.path().join("run.json");
    std::fs::write(&path, serde_json::to_vec(&json!({
        "format": "native-run/1",
        "request": {
            "models": [{"format": "native-model-unit/1", "source": super::model_unit_request::source("shop.fsl")}],
            "program": {"source": super::model_unit_request::source("program.fsl")},
            "call": {"function": "one", "arguments": [], "accounting": {"work_units": 1000}}
        }
    })).unwrap()).unwrap();
    // The scalar call forces product checking of the shared model and binding, without invoking pay.
    let result = command::run(&RunRequest::new(&path, &crate::negotiation::Fr290))
        .expect("the guarded abstraction fixture reaches public scalar execution");
    assert_eq!(result.exit_code, 0, "{}", result.value);
    assert_eq!(
        result.value.as_value()["outcome"]["value"],
        json!({"type": "integer", "value": "1"})
    );
}
