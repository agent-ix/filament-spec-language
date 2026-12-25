// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255-AC-32: a route that accepts `value.*` runs under the caller's bound.
//! `super::guard` tolerates a route that ignores the bound; this table does not.

use super::{run_path, synthesis::transfer_request, Outcome};
use crate::cli_contract::Case;
use crate::negotiation::Fr290;
use crate::package_workflows as workflow;
use filament_exact::Cancel;
use fsl_analyze::analyze::Engine;
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, CommandLimits, RequestOverrides, RunLimits, RunRequest};
use fsl_foundation::Setting;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

/// One route: its name, the `value.integer_bits` bound its work exceeds, its
/// exit with no caller limit, and the run under the given limits.
struct Row {
    name: &'static str,
    bound: u64,
    control: u8,
    run: Box<dyn Fn(&BTreeMap<Setting, u64>) -> (u8, Value)>,
}

/// The workflow declarations with a plan of one tester step.
fn tester_plan() -> String {
    let declarations = workflow::PROGRAM.split("verify Release").next().unwrap();
    format!(
        "{declarations}verify Release using v {{\n  \
         check tested claim Ready method model_based_test domain M::Counter bound 20;\n}}\n"
    )
}

/// The call `sq(3)` needs 5 bits; settling `sq` over its domain needs 7.
const SQ: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
model M = "test/workflows";
function sq using v(x: Int[0, 9]): Integer pure { (x + 1) * (x + 1) }
"#;

fn workflow_row(
    name: &'static str,
    program: &str,
    package: bool,
    bound: u64,
    request: impl FnOnce(&Path) -> Value,
) -> Row {
    let directory = workflow::fixture_with_program(program);
    let request = request(directory.path());
    Row {
        name,
        bound,
        control: 0,
        run: Box::new(move |limits| {
            workflow::run(directory.path(), package, request.clone(), limits)
        }),
    }
}

fn transfer_row() -> Row {
    let directory = tempfile::tempdir().unwrap();
    let path = run_path(directory.path(), transfer_request(directory.path()));
    Row {
        name: "refinement_transfer",
        bound: 0,
        control: 0,
        run: Box::new(move |limits| {
            // The row owns the directory its request file is in.
            let _directory = &directory;
            run_with_engines(&path, limits, Vec::new())
        }),
    }
}

fn run_with_engines(
    path: &Path,
    limits: &BTreeMap<Setting, u64>,
    providers: Vec<Engine>,
) -> (u8, Value) {
    let outcome = Outcome::run(command::run(&mut RunRequest {
        overrides: RequestOverrides {
            limits: Some(limits),
            ..Default::default()
        },
        providers,
        options: ProviderOptions::default(),
        ..RunRequest::new(path, &mut Fr290)
    }));
    (outcome.exit, outcome.value)
}

fn hybrid_row() -> Row {
    let case = Case::new();
    case.write(
        "unit.native",
        br#"language "ix:native" edition "1-draft";
profile p = "filament.temporal.infinite-trace/v1";
hybrid Tank using p {
  initial { mode Fill when { h = 0 }; }
  mode Fill invariant { h <= 10 } flow { h' = 1; }
    transition to Drain when { h >= 8 } reset { h = h };
  mode Drain invariant { h >= 0 } flow { h' = -2; }
}
type Lengths = Int[0, 1];
synthesis Reach using p grammar Tank domain Lengths
  satisfies { Reach.final.mode = Tank::Mode::Drain };
"#,
    );
    let path = case.json(
        "run.json",
        &json!({"format":"native-run/1","request":{
            "models":[],"program":{"source":super::source("unit.native")},
            "synthesis":{"declaration":"Reach","dwell_grid":{
                "type":"rational","numerator":"1","denominator":"1"}}}}),
    );
    Row {
        name: "hybrid plan synthesis",
        bound: 0,
        control: 0,
        run: Box::new(move |limits| {
            let _case = &case;
            let engine = Engine::hybrid_reference().expect("the reference provider registers");
            run_with_engines(&path, limits, vec![engine])
        }),
    }
}

fn monitor_row() -> Row {
    let case = Case::new();
    case.write(
        "load.fsl",
        br#"language "ix:native" edition "1-draft";
profile t = "filament.temporal.infinite-trace/v1";
record Load { bins: Int[0, 15]; }
temporal StaysLow using t over (s: Load) clock "steps" on origin {
    always holds(s.bins <= 6)
}
"#,
    );
    let path = case.json(
        "monitor.json",
        &json!({"format":"native-monitor/1","request":{
            "models":[],"program":{"source":super::source("load.fsl")},
            "clauses":[{"name":"StaysLow"}],"trace":{"kind":"finite"}}}),
    );
    Row {
        name: "monitor",
        bound: 0,
        control: 10,
        run: Box::new(move |limits| {
            let _case = &case;
            let mut caller = CommandLimits::monitor(command::MonitorPreparationLimits {
                work: 16_777_216,
                storage: 268_435_456,
            });
            for (setting, bound) in limits {
                caller.set(*setting, *bound).unwrap();
            }
            let records = br#"{"observation":{"sample":{"bins":{"integer":"9"}}}}
{"end":true}
"#;
            let providers = command::MonitorProviders {
                negotiate: &mut Fr290,
                providers: Vec::new(),
                options: &ProviderOptions::default(),
            };
            match command::monitor(
                &path,
                std::io::BufRead::split(&records[..], b'\n'),
                &mut |_| {},
                providers,
                RunLimits::default(),
                &caller,
                &Cancel::new(),
            ) {
                Ok(summary) => (summary.exit_code, summary.as_value().clone()),
                Err(error) => (error.category().exit_code(), error.value().unwrap()),
            }
        }),
    }
}

fn rows() -> Vec<Row> {
    let plan = || {
        json!({"verification_plan":{"plan":"Release","initial":"initial.json",
            "seed":7,"max_trace_length":8}})
    };
    let call = || {
        json!({"call":{"function":"sq","requirements":{},
            "arguments":[{"parameter":"x","value":{"type":"integer","value":"3"}}]}})
    };
    let lowering = || {
        json!({"tl_lowering":{"clause":"Safe",
            "cross_evaluate":{"initial":"initial.json","max_steps":1}}})
    };
    let invariants = || {
        json!({"items":{"observations":{"s":"initial.json"},
            "selections":[{"value_invariants":{"snapshot":"s"}}]}})
    };
    let tester = tester_plan();
    let program = workflow::PROGRAM;
    vec![
        workflow_row("verification_plan", &tester, false, 0, |_| plan()),
        workflow_row("package verification_plan", &tester, true, 0, |root| {
            workflow::emitted_plan(root);
            workflow::package_plan(plan())
        }),
        workflow_row("call requirements", SQ, false, 5, |_| call()),
        workflow_row("package call requirements", SQ, true, 5, |_| call()),
        workflow_row("model_based_test", program, false, 0, |_| {
            workflow::model_test("Ready")
        }),
        workflow_row("package model_based_test", program, true, 0, |_| {
            workflow::model_test("Ready")
        }),
        workflow_row("tl_lowering", program, false, 0, |_| lowering()),
        workflow_row("package tl_lowering", program, true, 0, |_| lowering()),
        workflow_row("value_invariants", program, false, 0, |_| invariants()),
        workflow_row("package value_invariants", program, true, 0, |_| {
            invariants()
        }),
        transfer_row(),
        hybrid_row(),
        monitor_row(),
    ]
}

#[test]
#[trace("FR-255-AC-32", "FR-285-AC-3")]
fn every_route_settles_under_the_callers_value_bound() {
    let mut failures = Vec::new();
    for row in rows() {
        let (exit, value) = (row.run)(&BTreeMap::new());
        if exit != row.control {
            failures.push(format!("{} control exit={exit} {value}", row.name));
        }
        let limits = BTreeMap::from([(Setting::ValueIntegerBits, row.bound)]);
        let (exit, value) = (row.run)(&limits);
        if exit != 22 || !value.to_string().contains(Setting::ValueIntegerBits.name()) {
            failures.push(format!("{} bounded exit={exit} {value}", row.name));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Calls whose arguments, results or both hold each value shape.
const SHAPES: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
model M = "test/workflows";
function int using v(x: Integer): Integer pure { x }
function big using v(): Integer pure { 1000000 * 1000000 }
function text using v(s: Text[0, 8; nfc]): Text[0, 8; nfc] pure { s }
function seq using v(s: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] pure { s }
function dec using v(d: Decimal[-1000000,1000000;0,6;exact]): Decimal[-1000000,1000000;0,6;exact] pure { d }
"#;

/// FR-255-AC-32, FR-100-AC-13: a call's arguments and result run under each
/// `value.*` bound the caller names exactly as under the same bound in the
/// request's `bounds`, over the source and over the package.
#[test]
#[trace("FR-255-AC-32", "FR-100-AC-13")]
fn a_call_applies_each_callers_value_bound() {
    let int = |value: &str| json!({"type":"integer","value":value});
    let calls = [
        (
            "int",
            json!([{"parameter":"x","value":int("1267650600228229401496703205376")}]),
        ),
        ("big", json!([])),
        (
            "text",
            json!([{"parameter":"s","value":{"type":"text","value":"abcd"}}]),
        ),
        (
            "seq",
            json!([{"parameter":"s","value":{"type":"sequence","elements":[int("1"),int("2")]}}]),
        ),
        (
            "dec",
            json!([{"parameter":"d","value":{"type":"decimal","coefficient":"123456","scale":"3"}}]),
        ),
    ];
    let directory = workflow::fixture_with_program(SHAPES);
    let root = directory.path();
    let mut failures = Vec::new();
    for package in [false, true] {
        for (function, arguments) in &calls {
            let call = json!({"call":{"function":function,"arguments":arguments}});
            let control = workflow::run(root, package, call.clone(), &BTreeMap::new());
            assert_eq!(control.0, 0, "{function} package={package}: {}", control.1);
            for setting in fsl_foundation::VALUE_SETTINGS {
                let member = setting.name().trim_start_matches("value.");
                let mut bounded = call.clone();
                bounded["call"]["bounds"] = json!({member: 0});
                let wanted = workflow::run(root, package, bounded, &BTreeMap::new());
                let limits = BTreeMap::from([(setting, 0)]);
                let found = workflow::run(root, package, call.clone(), &limits);
                eprintln!(
                    "shape {function} package={package} {} exit={}",
                    setting.name(),
                    wanted.0
                );
                if found != wanted {
                    failures.push(format!(
                        "{function} package={package} {}: {found:?} != {wanted:?}",
                        setting.name()
                    ));
                }
                if setting == Setting::ValueIntegerBits
                    && matches!(*function, "int" | "big")
                    && found.0 != 22
                {
                    failures.push(format!("{function} package={package} exit={}", found.0));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn probe_real_term() {
    let case = Case::new();
    let terms = "- ".repeat(45_000);
    case.write(
        "unit.native",
        format!(
            r#"language "ix:native" edition "1-draft";
profile p = "filament.temporal.infinite-trace/v1";
hybrid Tank using p {{
  initial {{ mode Fill when {{ h = 0 }}; }}
  mode Fill invariant {{ h <= 10 }} flow {{ h' = 1; }}
    transition to Drain when {{ h >= 8 }} reset {{ h = h }};
  mode Drain invariant {{ h >= 0 }} flow {{ h' = -2; }}
}}
type Lengths = Int[0, 1];
synthesis Reach using p grammar Tank domain Lengths
  satisfies {{ {terms}Reach.final.h >= 0 }};
"#
        )
        .as_bytes(),
    );
    let path = case.json(
        "run.json",
        &json!({"format":"native-run/1","request":{
            "models":[],"program":{"source":super::source("unit.native")},
            "synthesis":{"declaration":"Reach","dwell_grid":{
                "type":"rational","numerator":"1","denominator":"1"}}}}),
    );
    let engine = Engine::hybrid_reference().expect("the reference provider registers");
    let (exit, value) = run_with_engines(&path, &BTreeMap::new(), vec![engine]);
    eprintln!("probe exit={exit} {value}");
}
