// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-768: core lifecycle and replay results do not depend on ambient process state.

use std::collections::BTreeMap;
use std::process::{Command, Output, Stdio};

use filament_eval::{FamilyOutcome, SessionLimits};
use filament_exact::{Cancel, Outcome, Value};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::execution::{
    self, ExecuteLimits, ExecuteRequest, ExecuteSelection, PrepareLimits, SuppliedBackends,
};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES;
use fsl_foundation::{QualifiedName, SourceIdentity};
use fsl_inspect::query::{query_view, ViewDocument};
use fsl_inspect::{InspectLimits, RenderSources};
use fsl_replay::settle::replay_result_function_json;
use fsl_replay::spine::{self, ParseRequest, SpineLimits};
use fsl_replay_base::test_support::{fixture_identifier, FixtureContext};
use fsl_replay::{
    DependencyInput, InvocationDocumentRef, QualifiedName as ReplayQualifiedName,
    RenderLimits, ReplayLimits, ReplayPackage, ReplayRequestWire, ReplaySource, RequestTargetWire,
    StateEnvironment,
};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::trace;
use serde_json::{json, Value as JsonValue};

const FIXTURE: &[u8] = include_bytes!("../../../tests/fixtures/spine-compile.native");
const COUNTEREXAMPLE_SOURCE: &[u8] = b"language \"ix:native\" edition \"1-draft\";\n\
profile v = \"filament.value.complete/v1\";\n\
function counterexample using v(): Boolean pure { false }\n";
const CHILD_RESULT: &str = "FSL_FR284_CHILD_RESULT";
const CHILD_CWD: &str = "FSL_FR284_CHILD_CWD";
const CHILD_MODE: &str = "FSL_FR284_CHILD_MODE";
const GENERATED_VARIABLES: usize = 200;
const OBSERVATION_IDENTITY: &str = "ix://test/qualified-core-environment-observation";

fn source_documents() -> Vec<Vec<u8>> {
    let invocation = InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    };
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: OBSERVATION_IDENTITY.to_owned(),
    };
    fsl_replay::test_support::function_source_documents(&invocation, &observation)
}

fn lifecycle_outcome() -> JsonValue {
    let identity = SourceIdentity::new("agent-ix", "test:lifecycle");
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let context = FixtureContext::new().with_cancel(cancel.clone());
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "spine-compile.native",
            bytes: FIXTURE,
        },
        limits.source,
        &cancel,
    )
    .expect("the fixture parses")
    .into_value();
    let formatted = fsl_cst::format::format(parsed.syntax()).expect("the fixture formats");
    let models = spine::select(
        &parsed,
        &ModelPackageInput::new(),
        limits.model,
        context.bounds(),
        context.storage(),
    )
    .expect("the fixture model selections admit")
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            context.bounds(),
            context.storage(),
        ),
    )
    .expect("the fixture checks")
    .into_value();
    let emitted = spine::package(&checked, limits.package, &cancel)
        .expect("the fixture package emits")
        .into_value();

    let mut run = SuppliedRun::new(
        SuppliedLimits::default(),
        context.bounds().clone(),
        context.storage().clone(),
    )
        .expect("the supplied-value run starts");
    let executed = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        execution::execute(
            checked.package(),
            &ExecuteRequest {
                selection: ExecuteSelection::Function {
                    name: QualifiedName::unqualified("seven", ctx.bounds(), ctx.builder())
                        .expect("function name"),
                    arguments: Vec::new(),
                    environment:
                        fsl_semantics::model::object_environment::ObjectEnvironment::default(),
                },
                backend: filament_eval::ExecutionBackendChoice::Interpreter,
            },
            &SuppliedBackends::default(),
            &ExecuteLimits {
                prepare: PrepareLimits::default(),
                session: SessionLimits::default(),
            },
            ctx,
            &mut run,
            &cancel,
        )
    })
    .map(|executed| executed.evaluation)
    .expect("seven executes");
    let seven = match executed.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) => value
            .to_decimal_text(context.bounds(), context.storage())
            .expect("the integer result has a decimal spelling")
            .as_str()
            .to_owned(),
        other => panic!("expected completed integer seven, got {other:?}"),
    };

    let request = json!({
        "format": "view-request/1",
        "package": "fixture",
        "view": "package",
        "subject": "fixture",
        "traversal": null,
        "filter": null,
        "projection": null,
        "bound": u64::MAX,
        "renderer": {"form": "text", "profile": "filament.inspect-view/v1"},
    });
    let query = ViewDocument::from_bytes(request.to_string().as_bytes())
        .expect("the request reads")
        .bind(
            "fixture",
            checked.package(),
            emitted.emission(),
            context.bounds(),
            context.storage(),
        )
        .expect("the request binds");
    let rendered = query_view(
        query.subject,
        &query.options,
        &RenderSources::from_sources(emitted.sources().iter().cloned()),
        InspectLimits::default(),
        RenderLimits::default(),
        &cancel,
        context.bounds(),
        context.storage(),
    )
    .expect("the package view renders")
    .into_value()
    .rendered;

    json!({
        "formatted": formatted,
        "package": emitted.package().bytes(),
        "seven": seven,
        "rendered": rendered.as_str(),
    })
}

fn replay_outcome() -> JsonValue {
    let identity = SourceIdentity::new("agent-ix", "test:counterexample");
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let context = FixtureContext::new().with_cancel(cancel.clone());
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "counterexample.native",
            bytes: COUNTEREXAMPLE_SOURCE,
        },
        limits.source,
        &cancel,
    )
    .expect("the counterexample fixture parses")
    .into_value();
    let models = spine::select(
        &parsed,
        &ModelPackageInput::new(),
        limits.model,
        context.bounds(),
        context.storage(),
    )
    .expect("the counterexample fixture model selections admit")
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "counterexample".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            context.bounds(),
            context.storage(),
        ),
    )
    .expect("the counterexample fixture checks")
    .into_value();
    let emitted = spine::package(&checked, limits.package, &cancel)
        .expect("the counterexample fixture emits")
        .into_value();
    let function = ReplayQualifiedName::new(vec![fixture_identifier("counterexample")])
        .expect("qualified function name");
    let site = fsl_replay::locate_in_checked(&checked, "counterexample", &function, &context.exec())
        .expect("the counterexample function is located");
    let invocation = InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    };
    let wire = ReplayRequestWire {
        package: ReplayPackage::read(
            emitted.package().bytes(),
            ReplayLimits::default().input_bytes,
        )
        .expect("the fixture package reads"),
        profile_selections: Vec::new(),
        dependencies: Vec::new(),
        replay_target: RequestTargetWire::function(function, site.declaration.clone()),
        source: ReplaySource::Input(Vec::new()).into(),
        invocation: Some(invocation.clone()),
        observation: Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: OBSERVATION_IDENTITY.to_owned(),
        }),
        source_invocation: Some(invocation),
        certificate: None,
        obligation_identity: site.obligation_identity().clone(),
        backend: "fsl.test-counterexample".to_owned(),
        state_environment: StateEnvironment::new(Vec::new()),
        value_limits: fsl_foundation::default_value_limits(),
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![(
            "agent-ix".to_owned(),
            "test:counterexample".to_owned(),
            COUNTEREXAMPLE_SOURCE.to_vec(),
        )],
        documents: source_documents(),
    };
    let replay_bounds = fsl_replay_spine::route::route_bounds(wire.value_limits, &cancel);
    let mut replay_context =
        fsl_replay_spine::route::route_ctx(&replay_bounds, filament_eval::StorageLimits::default());
    let replay_storage = replay_context.builder().clone();
    let mut output_owner = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: DEFAULT_OUTPUT_PROJECTED_NODES,
    });
    let replayed = fsl_replay::replay(fsl_replay::ReplayJob::new_with_owner(
        fsl_replay::decode_replay_request(wire, ReplayLimits::default()),
        &ModelPackageInput::new(),
        ReplayLimits::default(),
        &mut replay_context,
        &mut output_owner,
        &replay_storage,
    ))
    .expect("the fixture counterexample replays");
    let wire_limits =
        fsl_foundation::identity_text::WireLimits::new(&replay_bounds, &replay_storage);
    serde_json::from_str(
        &replay_result_function_json(&replayed, Some(&mut output_owner), &wire_limits)
            .expect("the replay result serializes"),
    )
    .expect("the replay result is JSON")
}

fn core_outcomes() -> JsonValue {
    json!({
        "lifecycle": lifecycle_outcome(),
        "counterexample_replay": replay_outcome(),
    })
}

fn assert_harness_output(output: &Output, test_name: &str) {
    assert!(
        output.status.success(),
        "child status: {:?}; stderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stderr.is_empty(), "core stderr: {:?}", output.stderr);

    let stdout = std::str::from_utf8(&output.stdout).expect("test harness output is UTF-8");
    let stdout = stdout.trim_matches('\n');
    let ordinary_prefix = format!(
        "running 1 test\ntest {test_name} ... ok\n\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; "
    );
    let summary = stdout
        .strip_prefix(&ordinary_prefix)
        .expect("ordinary libtest lifecycle output contains no core stdout");
    let (filtered, elapsed) = summary
        .split_once(" filtered out; finished in ")
        .expect("ordinary libtest summary reports filtered tests and elapsed time");
    let elapsed = elapsed
        .strip_suffix('s')
        .expect("ordinary libtest elapsed time is in seconds");
    assert!(
        filtered.parse::<usize>().is_ok(),
        "filtered test count: {filtered}"
    );
    assert!(elapsed.parse::<f64>().is_ok(), "elapsed time: {elapsed}");
    assert_eq!(
        stdout,
        format!("{ordinary_prefix}{filtered} filtered out; finished in {elapsed}s"),
        "the child exits after the ordinary libtest result without extra stdout"
    );
}

fn run_core_child(
    result_path: &std::path::Path,
    cwd: &std::path::Path,
    test_name: &str,
    altered_environment: bool,
) -> JsonValue {
    let mut command = Command::new(std::env::current_exe().expect("test executable path"));
    command
        .args(["--exact", test_name, "--nocapture", "--test-threads=1"])
        .current_dir(cwd)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if altered_environment {
        command.env_clear();
    }
    command
        .env(CHILD_RESULT, result_path)
        .env(CHILD_CWD, cwd)
        .env(
            CHILD_MODE,
            if altered_environment {
                "altered"
            } else {
                "baseline"
            },
        );
    if altered_environment {
        for index in 0..GENERATED_VARIABLES {
            command.env(
                format!("FSL_FR284_ENV_{index:03}"),
                format!("arbitrary-value-{index:03}"),
            );
        }
    }

    let output = command.output().expect("the child test harness exits");
    assert_harness_output(&output, test_name);
    serde_json::from_slice(&std::fs::read(result_path).expect("the child completed its test body"))
        .expect("the child outcome is JSON")
}

#[test]
#[trace("TC-768", "FR-284-AC-2", "FR-284-AC-3")]
fn core_chain_and_counterexample_replay_ignore_ambient_environment() {
    if let Some(result_path) = std::env::var_os(CHILD_RESULT) {
        let expected_cwd = std::env::var_os(CHILD_CWD).expect("the child cwd is supplied");
        assert_eq!(
            std::env::current_dir().unwrap(),
            std::path::PathBuf::from(expected_cwd)
        );
        match std::env::var(CHILD_MODE).as_deref() {
            Ok("baseline") => {}
            Ok("altered") => {
                assert!(
                    std::env::var_os("HOME").is_none(),
                    "HOME is unset in the altered-environment child"
                );
                for index in 0..GENERATED_VARIABLES {
                    let name = format!("FSL_FR284_ENV_{index:03}");
                    let value = format!("arbitrary-value-{index:03}");
                    assert_eq!(std::env::var_os(name), Some(value.into()));
                }
            }
            other => panic!("unexpected child mode: {other:?}"),
        }
        std::fs::write(result_path, serde_json::to_vec(&core_outcomes()).unwrap())
            .expect("the child result is recorded for the harness");
        return;
    }

    let directory = tempfile::tempdir().expect("temporary test directory");
    let empty_cwd = directory.path().join("empty-cwd");
    std::fs::create_dir(&empty_cwd).expect("empty cwd is created");
    assert_eq!(std::fs::read_dir(&empty_cwd).unwrap().count(), 0);
    let baseline_cwd = std::env::current_dir().expect("baseline cwd");
    let baseline_result_path = directory.path().join("baseline-outcome.json");
    let altered_result_path = directory.path().join("altered-outcome.json");
    let test_name =
        "qualified_core_environment::core_chain_and_counterexample_replay_ignore_ambient_environment";
    let baseline = run_core_child(&baseline_result_path, &baseline_cwd, test_name, false);
    let altered = run_core_child(&altered_result_path, &empty_cwd, test_name, true);
    assert_eq!(altered, baseline);
}
