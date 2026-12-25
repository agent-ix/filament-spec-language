// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public native-run controls for searches, transfer, lowering and verification.

use super::{compile_package, compile_package_with_models, guard_run, source, write};
use crate::config_version_spine::{spine, Case};
use crate::support::refinement_cas::{self, Variant};
use fsl_command::command::RunRoute;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

fn exercise(route: RunRoute, dir: &Path, request: Value) {
    let path = write(
        dir,
        "run.json",
        json!({"format":"native-run/1","request":request}),
    );
    guard_run(route, &path, 0);
}

fn program(dir: &Path, unit: &str) -> Value {
    std::fs::write(dir.join("unit.native"), unit).unwrap();
    json!({"source":source("unit.native")})
}

const PICK: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
type Digit = Int[0, 9];
synthesis Pick using v grammar Digit domain Digit satisfies { Pick * Pick = 49 };
"#;

#[test]
#[trace("FR-285-AC-3")]
fn value_synthesis() {
    let dir = tempfile::tempdir().unwrap();
    exercise(
        RunRoute::ValueSynthesis,
        dir.path(),
        json!({
            "models":[], "program":program(dir.path(), PICK), "synthesis":{"declaration":"Pick"}
        }),
    );
}

#[test]
#[trace("FR-285-AC-3")]
fn package_synthesis() {
    let dir = tempfile::tempdir().unwrap();
    let package = compile_package(dir.path(), program(dir.path(), PICK));
    exercise(
        RunRoute::PackageSynthesis,
        dir.path(),
        json!({
            "models":[], "package":package, "synthesis":{"declaration":"Pick"}
        }),
    );
}

#[test]
#[trace("FR-287-AC-15", "FR-276-AC-7")]
fn injected_deadline_stops_actual_source_and_package_synthesis() {
    let dir = tempfile::tempdir().unwrap();
    let program = program(dir.path(), PICK);
    let package = compile_package(dir.path(), program.clone());
    for request in [
        json!({"models":[],"program":program,"synthesis":{"declaration":"Pick"}}),
        json!({"models":[],"package":package,"synthesis":{"declaration":"Pick"}}),
    ] {
        let path = write(
            dir.path(),
            "run.json",
            json!({"format":"native-run/1","request":request}),
        );
        super::assert_injected_deadline_route_stop(&path);
    }
}

fn config(dir: &Path) -> Value {
    spine::write(dir, Case::Healthy).unwrap();
    let mut start: Value =
        serde_json::from_slice(&std::fs::read(dir.join("spine-snapshot.json")).unwrap()).unwrap();
    start["anchor"] = json!({"kind":"initialization","name":"start"});
    write(dir, "initial.json", start);
    json!([{"format":"semantic-ir/2.0.0","source":source("spine-model.semantic-ir.json")}])
}

// Dispatch accepts observation settings before it knows which declaration was
// selected. Exercise a plan here so those settings reach an actual snapshot.
fn plan(route: RunRoute, selection: Value) {
    let dir = tempfile::tempdir().unwrap();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.temporal.infinite-trace/v1";
profile g = "filament.model.complete/v1";
model Config = "example/config-version";
post VersionAdvances using g on Config::ConfigVersion::attemptUpdate {
  (result implies convert<Integer>(self.versionNumber) = pre(self.versionNumber) + 1)
  and (not result implies self.versionNumber = pre(self.versionNumber))
}
type Lengths = Int[0, 0];
synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies { true };
"#;
    let models = config(dir.path());
    exercise(
        route,
        dir.path(),
        json!({
            "models":models,"program":program(dir.path(),unit),"synthesis":selection
        }),
    );
}

#[test]
#[trace("FR-285-AC-3")]
fn synthesis() {
    plan(RunRoute::Synthesis, json!({"initial":"initial.json"}));
}

#[test]
#[trace("FR-285-AC-3")]
fn plan_synthesis() {
    plan(
        RunRoute::PlanSynthesis,
        json!({"declaration":"Reach","initial":"initial.json"}),
    );
}

#[test]
#[trace("FR-285-AC-3")]
fn model_based_test() {
    let dir = tempfile::tempdir().unwrap();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
predicate Nonneg using v (q: Int[0, 3]): Boolean { q >= 0 }
"#;
    exercise(
        RunRoute::ModelBasedTest,
        dir.path(),
        json!({
            "models":[],"program":program(dir.path(),unit),
            "model_based_test":{"clause":"Nonneg","seed":7,"max_cases":10}
        }),
    );
}

fn lower(route: RunRoute) {
    let dir = tempfile::tempdir().unwrap();
    let unit = r#"language "ix:native" edition "1-draft";
profile t = "filament.temporal.event-position.false-extension/v1";
model Config = "example/config-version";
temporal Low using t over (c: Config::ConfigVersion) clock "model-steps"
on origin { always [0, 3] holds(c.versionNumber <= 2) }
"#;
    let models = config(dir.path());
    let program = program(dir.path(), unit);
    let mut request = json!({"models":models,"tl_lowering":{"clause":"Low"}});
    if route == RunRoute::PackageTlLowering {
        request["package"] = compile_package_with_models(dir.path(), program, models);
    } else {
        request["program"] = program;
    }
    exercise(route, dir.path(), request);
}

#[test]
#[trace("FR-285-AC-3")]
fn tl_lowering() {
    lower(RunRoute::TlLowering);
}

#[test]
#[trace("FR-285-AC-3")]
fn package_tl_lowering() {
    lower(RunRoute::PackageTlLowering);
}

fn orders_model() -> Value {
    // Retain the catalog's Order identity and its Money field. The invariant
    // must run over a real nested value rather than an empty selection.
    let mut model: Value = serde_json::from_str(include_str!(
        "../../../../fsl-conformance/cases/catalog-source/compensation.semantic-ir.json"
    ))
    .unwrap();
    model["constructs"]
        .as_array_mut()
        .unwrap()
        .retain(|row| row["kind"]["name"] != "bounded");
    let types = model["types"].as_array_mut().unwrap();
    types.retain(|ty| matches!(ty["displayName"].as_str(), Some("Money" | "Order")));
    for ty in types {
        if ty["displayName"] == "Order" {
            ty["fields"]
                .as_array_mut()
                .unwrap()
                .retain(|field| matches!(field["name"].as_str(), Some("order_id" | "total")));
        } else {
            let key = "ix://catalog/compensation/Money/NonNegative";
            ty["clauses"] = json!([{
                "identity":key,"language":"filament","clauseId":"NonNegative",
                "text":"self.amount_minor >= 0",
                "origin":{"generated":{"generatorIdentity":key,"generatorVersion":"1.0.0",
                    "inputIdentities":[key]}}
            }]);
        }
    }
    model["populations"]
        .as_array_mut()
        .unwrap()
        .retain(|row| row["identity"] == "ix://catalog/compensation/orders");
    model
}

#[test]
#[trace("FR-285-AC-3")]
fn value_invariants() {
    let dir = tempfile::tempdir().unwrap();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "catalog/compensation";
invariant Any using v on M::Order at current { true }
"#;
    write(dir.path(), "orders.json", orders_model());
    write(
        dir.path(),
        "snapshot.json",
        json!({
            "format":"filament.state.snapshot/v1","observation":"current",
            "identity":{"authority":"agent-ix","identity":"test:invariant:current"},
            "anchor":{"kind":"handler","name":"validate"},"model":{"identity":"catalog/compensation"},
            "populations":[{"population":"ix://catalog/compensation/orders","complete":true,
                "objects":[{"key":"o1","type":"ix://catalog/compensation/Order",
                    "fields":{"order_id":{"integer":"1"},"total":{"record":{
                        "type":"ix://catalog/compensation/Money",
                        "fields":{"amount_minor":{"integer":"1"},"currency":{"integer":"2"}}
                    }}}}]}]
        }),
    );
    exercise(
        RunRoute::ValueInvariants,
        dir.path(),
        json!({
            "models":[{"format":"semantic-ir/2.0.0","source":source("orders.json")}],
            "program":program(dir.path(),unit),
            "items":{"observations":{"s1":"snapshot.json"},
                "selections":[{"value_invariants":{"snapshot":"s1"}}]}
        }),
    );
}

#[test]
#[trace("FR-285-AC-3")]
fn verification_plan() {
    let dir = tempfile::tempdir().unwrap();
    // Model checking reaches negotiation for the during-run cancellation
    // probe. The model-based step consumes the seed and trace length.
    std::fs::write(
        dir.path().join("counter.json"),
        include_bytes!("../../fixtures/cli-contract/counter.semantic-ir.json"),
    )
    .unwrap();
    std::fs::write(
        dir.path().join("initial.json"),
        include_bytes!("../../../../examples/protocol-recommendation/start.json"),
    )
    .unwrap();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile t = "filament.temporal.infinite-trace/v1";
model M = "test/counter";
pre Space using v on M::Counter::inc { self.value < 2 }
post Add using v on M::Counter::inc { self.value - pre(self.value) = 1 }
invariant Ready using v on M::Counter at current { self.value <= 2 }
temporal Safe using t over (c: M::Counter) clock "model-steps" on origin {
    always holds(c.value <= 2)
}
verify Release using v {
  check safe claim Safe method model_check domain M::Counter bound 4;
  check tested claim Ready method model_based_test domain M::Counter bound 2;
}
"#;
    exercise(
        RunRoute::VerificationPlan,
        dir.path(),
        json!({
            "models":[{"format":"semantic-ir/2.0.0","source":source("counter.json")}],
            "program":program(dir.path(),unit),
            "requirements":{"backend":"en-1"},
            "verification_plan":{"plan":"Release","initial":"initial.json","execute":true,
                "seed":7,"max_trace_length":2}
        }),
    );
}

/// A `refinement_transfer` request over files it writes to `dir`.
pub(super) fn transfer_request(dir: &Path) -> Value {
    let docs = refinement_cas::documents(Variant::CAS);
    let mut models = Vec::new();
    for (id, bytes, name) in [
        (refinement_cas::SPEC, &docs[0], "spec"),
        (refinement_cas::THIRD, &docs[2], "third"),
    ] {
        let file = format!("{name}.json");
        std::fs::write(dir.join(&file), bytes).unwrap();
        models.push(json!({"format":"semantic-ir/2.0.0","source":source(&file)}));
        write(
            dir,
            &format!("{name}-0.json"),
            json!({
                "format":"filament.state.snapshot/v1","model":{"identity":id},
                "identity":{"authority":"test","identity":format!("{id}/start")},
                "observation":"current","anchor":{"kind":"initialization","name":"start"},
                "populations":[{"population":format!("ix://{id}/counters"),"complete":true,
                    "objects":[{"key":"c","type":format!("ix://{id}/Counter"),
                        "fields":{"value":{"integer":"0"}}}]}]
            }),
        );
    }
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile inf = "filament.temporal.infinite-trace/v1";
model Spec = "example/counter-spec";
model Third = "example/counter-third";
pre CanInc using v on Spec::Counter::inc { self.value < 2 }
post Inc using v on Spec::Counter::inc { pre(self.value) < 2 and self.value = pre(self.value) + 1 }
pre ThirdCanInc using v on Third::Counter::inc { self.value < 2 }
post ThirdInc using v on Third::Counter::inc { pre(self.value) < 2 and self.value = pre(self.value) + 1 }
temporal PrevSafe using inf over (c: Spec::Counter) clock "model-steps"
  on origin { always (holds(c.value = 1) implies once[1,1] holds(c.value = 0)) }
refinement ThirdRefinesSpec using inf abstract Spec concrete Third {
  population Spec::counters from Third::counters;
  object Spec::Counter from Third::Counter { value = self.value; }
  step Third::Counter::inc -> Spec::Counter::inc(self);
}
"#;
    json!({
        "models":models,"program":program(dir,unit),
        "refinement_transfer":{"refinement":"ThirdRefinesSpec","clauses":["PrevSafe"],
            "abstract":{"model":"Spec","initial":["spec-0"]},
            "concrete":{"model":"Third","initial":["third-0"]},
            "observations":{"spec-0":"spec-0.json","third-0":"third-0.json"}}
    })
}

#[test]
#[trace("FR-285-AC-3")]
fn refinement_transfer() {
    let dir = tempfile::tempdir().unwrap();
    let request = transfer_request(dir.path());
    exercise(RunRoute::RefinementTransfer, dir.path(), request);
}
