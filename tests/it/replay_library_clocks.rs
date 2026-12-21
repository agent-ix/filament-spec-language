// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-640-AC-11: a replay recompiles a library whose clause uses a clock of
//! its own under the configuration the proving package records in its lock
//! `dependency_clock_selections`, and refuses when that record is missing,
//! holds an unused entry or holds an entry of the wrong kind.
use crate::command_harness::compile_file;
use fsl_foundation::SourceIdentity;
use fsl_package::{ClockSelectionCause, EmitRefusal};
use fsl_replay::{
    call_site, replay, CompileRefusal, DependencyEntryWire, DependencyInput, QualifiedName,
    ReplayLimits, ReplayPackage, ReplayRefusal, ReplayRequestWire, ReplayResult, ReplaySource,
    RequestTargetWire, StateEnvironment, SuppliedLibrary,
};
use fsl_replay_base::test_support::prelude::FixtureContext;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

const AUTHORITY: &str = "agent-ix";
const PROGRAM_ID: &str = "test:clocks-program";
const LIBRARY_ID: &str = "test:clocks-plant";
const LIBRARY: &str = "test/plant";
const PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     import \"test/plant\" as P;\n\
     function entry using v(): Boolean pure { true }\n";
const LIBRARY_HEAD: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     profile w = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
     record Reading { level: Int[0, 9]; }\n\
     function flag using v(): Boolean pure { true }\n";
const LIBRARY_CLAUSE: &str = "temporal Late using w over (r: Reading) clock \"lib-ms\" \
     on origin { eventually[0,5] holds(r.level > 0) }\n";
/// The program with a clause of its own on the library's clock `lib-ms`.
const SHARED: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     profile w = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
     import \"test/plant\" as P;\n\
     record ProgramReading { level: Int[0, 9]; }\n\
     function entry using v(): Boolean pure { true }\n\
     temporal Early using w over (r: ProgramReading) clock \"lib-ms\" \
     on origin { eventually[0,2] holds(r.level > 0) }\n";

fn source(file: &str, identity: &str) -> Value {
    json!({"file": file, "authority": AUTHORITY, "identity": identity,
        "document": "Clocks", "formal_revision": 1})
}

fn library_text() -> String {
    format!("{LIBRARY_HEAD}{LIBRARY_CLAUSE}")
}

/// The proving package `command::compile` writes for the program and the
/// library whose clause alone uses `lib-ms`.
fn proving_package(directory: &Path, program: &str) -> Vec<u8> {
    std::fs::write(directory.join("unit.native"), program).unwrap();
    std::fs::write(directory.join("plant.native"), library_text()).unwrap();
    let request = json!({"format": "native-compile/1", "request": {
        "models": [],
        "program": {"source": source("unit.native", PROGRAM_ID)},
        "libraries": [{"identity": LIBRARY, "source": source("plant.native", LIBRARY_ID)}],
        "clocks": {"lib-ms": {"kind": "timestamped_event", "timestamp_unit": "ms"}}}});
    let path = directory.join("compile.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let output = compile_file(&path);
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn canonical(package: &Value) -> ReplayPackage {
    let encoded = serde_json::to_vec(package).unwrap();
    let document = filament_canonical::read(&encoded, ReplayLimits::default().input_bytes).unwrap();
    let bytes = filament_canonical::to_vec(
        &document.root(),
        filament_canonical::Limits::new(ReplayLimits::default().input_bytes),
    )
    .unwrap();
    ReplayPackage::read(&bytes, ReplayLimits::default().input_bytes).unwrap()
}

/// A `function` replay of `entry` over `package`, with `test/plant` as the
/// one `dependencies` entry and no clock configuration in the request.
fn request(package: &Value, program: &str) -> ReplayRequestWire {
    let name = package["name"].as_str().expect("a package name").to_owned();
    let selected =
        QualifiedName::new(vec![filament_exact::Identifier::new("entry").unwrap()]).unwrap();
    // `call_site` emits with no clock selections, so the site is taken from
    // the same program over the library without its clause: the function's
    // key does not depend on the library's clauses, nor on the program's
    // own clauses.
    let dependencies = DependencyInput::new([SuppliedLibrary {
        identity: LIBRARY.to_owned(),
        source: SourceIdentity::new(AUTHORITY, LIBRARY_ID),
        path: "plant.native".to_owned(),
        bytes: LIBRARY_HEAD.as_bytes().to_vec(),
    }])
    .unwrap();
    let fixture = FixtureContext::new();
    let exec = fsl_replay_spine::route::route_exec(fixture.bounds());
    let located = call_site(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new(AUTHORITY, PROGRAM_ID),
        fsl_replay::CallSiteUnit::new(name, "unit.native", PROGRAM.as_bytes()),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &dependencies,
        &fsl_replay::RequestClocks::default(),
        &selected,
        &exec,
    )
    .expect("the program's call site resolves");
    let emitted: Value =
        serde_json::from_slice(&located.package).expect("call_site returns checked-package bytes");
    assert_eq!(located.package_id.as_str(), PROGRAM_ID);
    assert_eq!(emitted["name"], PROGRAM_ID);
    assert_eq!(
        located.package_id.as_str(),
        emitted["name"].as_str().unwrap()
    );
    let invocation = filament_semantic_value::value_path::InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    };
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: AUTHORITY.to_owned(),
        identity: "test:replay-library-clocks/observation".to_owned(),
    };
    let documents = crate::support::replay_source_documents::function_source_documents(
        &invocation,
        &observation,
    );
    ReplayRequestWire {
        certificate: None,
        package: canonical(package),
        profile_selections: Vec::new(),
        dependencies: vec![DependencyEntryWire {
            identity: LIBRARY.to_owned(),
            sources: vec![(AUTHORITY.to_owned(), LIBRARY_ID.to_owned())],
            refinement_internals: None,
        }],
        replay_target: RequestTargetWire::function(selected, located.site.declaration.clone()),
        source: ReplaySource::Input(Vec::new()),
        invocation: Some(invocation.clone()),
        observation: Some(observation),
        source_invocation: Some(invocation),
        obligation_identity: located.site.obligation_identity().clone(),
        backend: "fr-640-ac-11".to_owned(),
        state_environment: StateEnvironment::default(),
        value_limits: fsl_replay_base::limits::default_value_limits(),
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![
            (
                AUTHORITY.to_owned(),
                PROGRAM_ID.to_owned(),
                program.as_bytes().to_vec(),
            ),
            (
                AUTHORITY.to_owned(),
                LIBRARY_ID.to_owned(),
                library_text().into_bytes(),
            ),
        ],
        documents,
    }
}

fn clock_selection_cause(refusal: &CompileRefusal) -> Option<ClockSelectionCause> {
    match refusal {
        CompileRefusal::Dependency { refusal, .. } => clock_selection_cause(refusal),
        CompileRefusal::Emit(EmitRefusal::ClockSelection(refusal), _) => Some(refusal.cause),
        _ => None,
    }
}

fn refused(package: &Value, program: &str, cause: ClockSelectionCause, pointer: &str) {
    let wire = request(package, program);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let fixture = FixtureContext::new();
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let refusal = replay(fsl_replay::ReplayJob::new(
        fsl_replay::decode_replay_request(wire, ReplayLimits::default()),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        ReplayLimits::default(),
        &mut ctx,
        &mut output_owner,
        fixture.storage(),
    ))
    .expect_err("the recorded clocks do not serve the library");
    let (refusal, actual_pointer) = match refusal {
        ReplayRefusal::Recompile { refusal, pointer } => (refusal, pointer),
        other => panic!("a compile refusal: {other:?}"),
    };
    assert_eq!(clock_selection_cause(&refusal), Some(cause), "{refusal:?}");
    assert_eq!(actual_pointer.as_deref(), Some(pointer), "{refusal:?}");
    if cause == ClockSelectionCause::MissingClockSelection {
        assert!(format!("{refusal:?}").contains(LIBRARY), "{refusal:?}");
    }
}

#[trace(
    "TC-2213",
    "FR-640-AC-11",
    "FSpec-TC-1662",
    "FSpec-FR-323-AC-38",
    "FR-121-AC-12"
)]
#[test]
fn replay_recovers_a_library_only_clock_from_the_proving_package() {
    let directory = tempfile::tempdir().unwrap();
    let package: Value =
        serde_json::from_slice(&proving_package(directory.path(), PROGRAM)).unwrap();
    assert_eq!(
        package["lock"]["dependency_clock_selections"],
        json!([{"clock_name": "lib-ms",
            "clock": {"kind": "timestamped_event", "timestamp_unit": "ms"}}])
    );
    let wire = request(&package, PROGRAM);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let fixture = FixtureContext::new();
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let result = replay(fsl_replay::ReplayJob::new(
        fsl_replay::decode_replay_request(wire, ReplayLimits::default()),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        ReplayLimits::default(),
        &mut ctx,
        &mut output_owner,
        fixture.storage(),
    ))
    .expect("the library recompiles under the recorded clock");
    let ReplayResult::Input(input) = result else {
        panic!("an input replay");
    };
    assert_eq!(
        input.value(),
        Some(fsl_replay::EvaluatedValue::Boolean(true))
    );

    let mut missing = package.clone();
    missing["lock"]
        .as_object_mut()
        .unwrap()
        .remove("dependency_clock_selections");
    refused(
        &missing,
        PROGRAM,
        ClockSelectionCause::MissingClockSelection,
        "/package/lock/dependency_clock_selections",
    );

    let mut spare = package.clone();
    spare["lock"]["dependency_clock_selections"]
        .as_array_mut()
        .unwrap()
        .push(json!({"clock_name": "spare",
            "clock": {"kind": "timestamped_event", "timestamp_unit": "ms"}}));
    refused(
        &spare,
        PROGRAM,
        ClockSelectionCause::UnusedClockSelection,
        "/package/lock/dependency_clock_selections/1",
    );

    let mut wrong = package;
    wrong["lock"]["dependency_clock_selections"][0]["clock"] = json!({"kind": "fixed_sample",
        "epoch": {"kind": "integer", "decimal": "0"},
        "period": {"kind": "integer", "decimal": "1"}, "unit": "ms"});
    refused(
        &wrong,
        PROGRAM,
        ClockSelectionCause::ClockKindMismatch,
        "/package/lock/dependency_clock_selections/0/clock/kind",
    );

    // A library is served only from the lock member, never from a program
    // row of the same clock name.
    let directory = tempfile::tempdir().unwrap();
    let mut shared: Value =
        serde_json::from_slice(&proving_package(directory.path(), SHARED)).unwrap();
    shared["lock"]
        .as_object_mut()
        .unwrap()
        .remove("dependency_clock_selections");
    refused(
        &shared,
        SHARED,
        ClockSelectionCause::MissingClockSelection,
        "/package/lock/dependency_clock_selections",
    );
}
