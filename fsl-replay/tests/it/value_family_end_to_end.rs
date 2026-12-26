// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-784 (FR-299): one `1-draft` source with `Value`-family function claims
//! goes through `check`, `package` and `execute` by the library operations
//! the CLI calls, with and without a supplied library. As an integration
//! test it reaches only the crate's public API.

use filament_exact::{Cancel, CancelCause, Integer, Value};
use fsl_foundation::diagnostic::{StageFailure, Staged};
use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{
    self, Call, CallArgument, CallOutcome, CallValue, CheckedUnit,
    DependencyInput, EmittedUnit, FrontEndFailure, PackageEmissionLimits, ParseRequest,
    SpineLimits, SuppliedLibrary,
};
use fsl_replay::{compile_package, CompileUnit, OutcomeDocument, ReplayLimits, StageLimits};
use fsl_replay_base::limits::default_value_limits;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_replay_spine::route::{route_bounds, route_exec, test_bounds, test_limits};
use ix_trace_rs::trace;
use serde_json::Value as Json;

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
const CLAIMS: &str = "function p using v(x: Int[0, 9]): Boolean pure { x < 10 }\n\
                      function q using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
const GEOMETRY: &str = "function f using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
const IMPORTING: &str = "import \"test/geometry\" as g;\n\
                         function p using v(x: Int[0, 9]): Boolean pure { g::f(x) }\n\
                         function q using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";

type Checked = Result<Staged<CheckedUnit>, FrontEndFailure>;
type Packaged = Result<Staged<EmittedUnit>, FrontEndFailure>;

fn program_identity() -> SourceIdentity {
    SourceIdentity::new("agent-ix", "test:program")
}

fn geometry_identity() -> SourceIdentity {
    SourceIdentity::new("agent-ix", "test:geometry")
}

fn program(body: &str) -> String {
    format!("{HEADER}{body}")
}

fn dependencies(with_library: bool) -> DependencyInput {
    if !with_library {
        return DependencyInput::default();
    }
    DependencyInput::new([SuppliedLibrary {
        identity: "test/geometry".to_owned(),
        source: geometry_identity(),
        path: "geometry.native".to_owned(),
        bytes: program(GEOMETRY).into_bytes(),
    }])
    .expect("one library under its own owner")
}

/// The library `check` operation over `text`, under `cancel`.
fn check(text: &str, dependencies: &DependencyInput, cancel: &Cancel) -> Checked {
    let source = program_identity();
    let limits = SpineLimits::default();
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "program.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        &Cancel::new(),
    )
    .expect("the source parses")
    .into_value();
    let models = spine::select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.model,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("no model is selected")
    .into_value();
    let bounds = route_bounds(test_limits(), cancel);
    spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            dependencies,
            limits,
            &bounds,
            fixture_storage(),
        ),
    )
}

fn package(checked: &Checked, cancel: &Cancel) -> Packaged {
    let staged = checked.as_ref().expect("the source checks");
    spine::package(staged.value(), PackageEmissionLimits::default(), cancel)
}

/// `execute` of `p` with `x = 3` on the interpreter, the default backend.
fn execute_p(text: &str, dependencies: &DependencyInput) -> Result<CallOutcome, String> {
    let call = Call::new(
        "p".to_owned(),
        vec![CallArgument {
            parameter: "x".to_owned(),
            value: Value::Integer(Integer::from(3_i64)),
        }],
        default_value_limits(),
        Default::default(),
    );
    spine::run(fsl_replay::RunRequest::new(
        fsl_replay::CompileUnit {
            source: program_identity(),
            package_name: "fixture".to_owned(),
            path: "program.native",
            bytes: text.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        dependencies,
        SpineLimits::default(),
        &call,
        &Default::default(),
        &Cancel::new(),
    ))
    .map(|execution| execution.outcome)
    .map_err(|refusal| refusal.to_string())
}

/// The FR-278 composition's bytes over the same source and inputs.
fn composed_bytes(text: &str, dependencies: &DependencyInput) -> Vec<u8> {
    let route = test_bounds();
    let exec = route_exec(&route);
    compile_package(
        fsl_replay::CompileRequest::new(
            CompileUnit {
                source: program_identity(),
                package_name: "fixture".to_owned(),
                path: "program.native",
                bytes: text.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies,
            StageLimits::default(),
            ReplayLimits::default(),
        ),
        &exec,
    )
    .expect("the composition compiles the source")
    .package()
    .bytes()
    .to_vec()
}

fn is_true(outcome: &CallOutcome) -> bool {
    matches!(outcome, CallOutcome::Completed(CallValue::Boolean(true)))
}

fn json_of(document: &OutcomeDocument) -> Json {
    serde_json::json!({
        "operation": document.operation(),
        "category": document.category().as_str(),
        "last_stage": document.last_stage(),
        "items": document.items(),
        "diagnostics": document.diagnostics(),
        "result": document.result_data(),
    })
}

/// The three outcomes over `text` and their documents, shared by AC-1 and AC-3.
fn all_three(text: &str, dependencies: &DependencyInput) -> [(Json, u8); 3] {
    let cancel = Cancel::new();
    let checked = check(text, dependencies, &cancel);
    let emitted = package(&checked, &cancel);
    let mut executed = execute_p(text, dependencies).expect("p runs");
    assert!(is_true(&executed), "p completes true");
    let bytes = emitted
        .as_ref()
        .expect("packages")
        .value()
        .package()
        .bytes();
    assert_eq!(bytes, composed_bytes(text, dependencies).as_slice());
    let documents = [
        OutcomeDocument::from_check(&checked),
        OutcomeDocument::from_package(&emitted),
        OutcomeDocument::from_call(&mut executed, None)
            .expect("non-semantic call outcome serializes"),
    ];
    documents.map(|document| (json_of(&document), document.category().exit_code()))
}

/// FR-299-AC-1: `check` succeeds with exit 0, `package` returns the bytes
/// the FR-278 composition writes, and `execute` of `p` with `x = 3`
/// completes `true` with exit 0.
#[trace("TC-784", "FR-299-AC-1")]
#[test]
fn one_source_checks_packages_and_executes() {
    let text = program(CLAIMS);
    let outcomes = all_three(&text, &dependencies(false));
    for (document, exit) in &outcomes {
        assert_eq!(document["category"], "success");
        assert_eq!(*exit, 0);
    }
    assert_eq!(
        outcomes[2].0["result"],
        serde_json::json!({"kind": "completed", "value": {"boolean": true}})
    );
}

/// FR-299-AC-2: each outcome retains its typed operation, category and result.
#[trace("TC-784", "FR-299-AC-2")]
#[test]
fn each_outcome_serializes_to_one_stable_document() {
    let text = program(CLAIMS);
    let no_libraries = dependencies(false);
    let cancel = Cancel::new();
    let checked = check(&text, &no_libraries, &cancel);
    let emitted = package(&checked, &cancel);
    let mut executed = execute_p(&text, &no_libraries).expect("p runs");
    let documents = [
        (OutcomeDocument::from_check(&checked), "check"),
        (OutcomeDocument::from_package(&emitted), "package"),
        (
            OutcomeDocument::from_call(&mut executed, None)
                .expect("non-semantic call outcome serializes"),
            "execute",
        ),
    ];
    for (document, operation) in documents {
        let written = json_of(&document);
        assert_eq!(written["operation"], operation);
        assert_eq!(written["category"], "success");
    }
}

/// FR-299-AC-3: over a source importing `test/geometry`, with that library
/// supplied, the dispositions and exit codes equal AC-1's.
#[trace("TC-784", "FR-299-AC-3")]
#[test]
fn a_supplied_library_gives_the_same_dispositions() {
    let plain = all_three(&program(CLAIMS), &dependencies(false));
    let imported = all_three(&program(IMPORTING), &dependencies(true));
    for ((plain, plain_exit), (imported, imported_exit)) in plain.iter().zip(&imported) {
        assert_eq!(plain["category"], imported["category"]);
        assert_eq!(plain["operation"], imported["operation"]);
        assert_eq!(plain_exit, imported_exit);
    }
}

/// FR-299-AC-4: `check` with its `Cancel` handle cancelled before the call
/// returns `StageFailure::Cancelled`, exit 22.
#[trace("TC-784", "FR-299-AC-4")]
#[test]
fn a_cancelled_check_returns_cancelled_with_exit_22() {
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let checked = check(&program(CLAIMS), &dependencies(false), &cancel);
    assert!(matches!(checked, Err(StageFailure::Cancelled(_))));
    assert_eq!(
        OutcomeDocument::from_check(&checked).category().exit_code(),
        22
    );
}
