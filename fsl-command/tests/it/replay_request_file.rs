// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-862 (TC-2443), FSpec FR-715 (FSpec TC-1750): `command::run` reads a
//! `native-replay/1` request file in FSpec FR-336's replay request encoding.
//! A replay reads its clock configurations from the proving package, so a
//! `clocks` member is refused at stage `request`, naming it.

use crate::command_harness::{compile_file, run_file, Output};
use filament_exact::ValueLimits;
use fsl_foundation::SourceIdentity;
use fsl_inspect::{render_outcome, RenderForm};
use fsl_replay::settle::replay_result_function_json;
use fsl_replay::{
    call_site, DependencyEntryWire, DependencyInput, QualifiedName, ReplayLimits, ReplayPackage,
    ReplayRequestWire, ReplaySource, RequestTargetWire, StateEnvironment, SuppliedLibrary,
};
use fsl_replay_base::test_support::{fixture_identifier, FixtureContext};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

fn write(directory: &Path, name: &str, request: &Value) -> PathBuf {
    let path = directory.join(name);
    std::fs::write(&path, serde_json::to_vec(request).unwrap()).unwrap();
    path
}

fn refusal(output: &Output) -> Value {
    assert!(output.stdout.is_empty(), "expected no result document");
    serde_json::from_slice(&output.stderr).expect("a refusal envelope")
}

/// A replay request object in FSpec FR-336's mapping, with `extra` merged
/// into it. Its members are well formed in shape; the refusals below are
/// decided before the package is admitted.
fn replay_request(extra: Value) -> Value {
    let mut request = json!({
        "profile_selections": [],
        "package": {},
        "dependencies": [],
        "replay_target": {"members": {"function": "entry"}},
        "source": {"kind": "input", "assignments": []},
        "obligation_identity": {"node_id": {}, "model": null, "ordinal": "0"},
        "backend": "fsl",
        "state_environment": [],
        "evaluation_bounds": {},
        "stage_limits": {},
        "supplied_limits": null,
        "object_environment": null,
        "declared_domains": [],
        "byte_provision": []
    });
    if let (Some(members), Some(added)) = (request.as_object_mut(), extra.as_object()) {
        for (name, value) in added {
            members.insert(name.clone(), value.clone());
        }
    }
    json!({"format": "native-replay/1", "request": request})
}

/// The request-stage refusal naming `member`, never the unknown-format
/// refusal a reader without the replay format gives.
fn assert_names(output: &Output, member: &str) {
    assert_eq!(output.status.code(), Some(20));
    let envelope = refusal(output);
    assert_eq!(envelope["stage"], "request", "{envelope}");
    assert_eq!(envelope["code"], "invalid-request", "{envelope}");
    assert!(
        envelope.to_string().contains(&format!("\"{member}\""))
            || envelope.to_string().contains(&format!("/{member}")),
        "the refusal names {member}: {envelope}"
    );
    assert!(
        !envelope.to_string().contains("native-replay/1 is not"),
        "a replay request is not an unknown format: {envelope}"
    );
}

/// FR-862-AC-1, FSpec FR-715-AC-1 (negative): a `clocks` member, an unknown
/// member and an empty request each refuse at stage `request`.
#[test]
#[trace("TC-2443", "FR-862-AC-1", "FSpec-TC-1750", "FSpec-FR-715-AC-1")]
fn a_replay_request_file_refuses_a_clocks_member() {
    let directory = tempfile::tempdir().unwrap();
    let clocks = replay_request(json!({"clocks": {"plant": {"kind": "timed", "unit": "ms"}}}));
    assert_names(
        &run_file(&write(directory.path(), "clocks.json", &clocks)),
        "clocks",
    );
    let extra = replay_request(json!({"extra": true}));
    assert_names(
        &run_file(&write(directory.path(), "extra.json", &extra)),
        "extra",
    );
    let empty = json!({"format": "native-replay/1", "request": {}});
    assert_names(
        &run_file(&write(directory.path(), "empty.json", &empty)),
        "profile_selections",
    );
}

const AUTHORITY: &str = "agent-ix";
const PROGRAM_ID: &str = "test:clocks-program";
const LIBRARY_ID: &str = "test:clocks-plant";
const LIBRARY: &str = "test/plant";
const PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     import \"test/plant\" as P;\n\
     function entry using v(): Boolean pure { P::flag() }\n";
/// A plain value program over the same library, without a library call.
const OWN_VALUE: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     import \"test/plant\" as P;\n\
     function entry using v(): Boolean pure { true }\n";
const LIBRARY_HEAD: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     profile w = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
     record Reading { level: Int[0, 9]; }\n\
     function flag using v(): Boolean pure { true }\n";
/// FR-640-AC-10's library clause, on a clock only the library uses.
const LIBRARY_CLAUSE: &str = "temporal Late using w over (r: Reading) clock \"lib-ms\" \
     on origin { eventually[0,5] holds(r.level > 0) }\n";

fn source(file: &str, identity: &str) -> Value {
    json!({"file": file, "authority": AUTHORITY, "identity": identity,
        "document": "Clocks", "formal_revision": 1})
}

fn function_source_documents(
    invocation: &fsl_replay::InvocationDocumentRef,
    observation: &filament_semantic_value::value_path::ObservationIdentity,
) -> Vec<Vec<u8>> {
    let mut documents =
        crate::support::replay_source_documents::function_source_documents(invocation, observation);
    let mut invocation_document: Value = serde_json::from_slice(&documents[0]).unwrap();
    invocation_document["result"] = json!(true);
    documents[0] = serde_json::to_vec(&invocation_document).unwrap();
    documents
}

/// One replay of `entry` over the package `command::compile` writes for
/// `program` and `library`, in both forms: the `native-replay/1` request
/// file and the in-process request the same members construct.
struct Fixture {
    directory: tempfile::TempDir,
    package: Value,
    program: &'static str,
    library: String,
}

impl Fixture {
    fn compile(program: &'static str, library: &str, clocks: Option<Value>) -> Self {
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join("unit.native"), program).unwrap();
        std::fs::write(directory.path().join("plant.native"), library).unwrap();
        let mut request = json!({
            "models": [],
            "program": {"source": source("unit.native", PROGRAM_ID)},
            "libraries": [{"identity": LIBRARY, "source": source("plant.native", LIBRARY_ID)}]});
        if let Some(clocks) = clocks {
            request["clocks"] = clocks;
        }
        let path = write(
            directory.path(),
            "compile.json",
            &json!({"format": "native-compile/1", "request": request}),
        );
        let output = compile_file(&path);
        assert_eq!(
            output.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        Self {
            package: serde_json::from_slice(&output.stdout).unwrap(),
            directory,
            program,
            library: library.to_owned(),
        }
    }

    /// The function call site of `entry`, derived without clock selections;
    /// the selected library clause does not affect this declaration key.
    fn site(&self) -> fsl_replay::CallSite<fsl_replay::FunctionSite> {
        let dependencies = DependencyInput::new([SuppliedLibrary {
            identity: LIBRARY.to_owned(),
            source: SourceIdentity::new(AUTHORITY, LIBRARY_ID),
            path: "plant.native".to_owned(),
            bytes: LIBRARY_HEAD.as_bytes().to_vec(),
        }])
        .unwrap();
        let context = FixtureContext::new();
        let site = call_site(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new(AUTHORITY, PROGRAM_ID),
            fsl_replay::CallSiteUnit::new(
                self.package["name"].as_str().unwrap().to_owned(),
                "unit.native",
                self.program.as_bytes(),
            ),
            fsl_replay::CallSiteInputs {
                packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
                dependencies: &dependencies,
                clocks: &fsl_replay::RequestClocks::default(),
            },
            &entry(),
            &context.exec(),
        )
        .expect("the program's call site resolves");
        let package: Value =
            serde_json::from_slice(&site.package).expect("call_site returns checked-package bytes");
        assert_eq!(site.package_id.as_str(), PROGRAM_ID);
        assert_eq!(package["name"], PROGRAM_ID);
        assert_eq!(site.package_id.as_str(), package["name"].as_str().unwrap());
        site
    }

    /// The `native-replay/1` request over `package`, in FSpec FR-336's
    /// mapping, with the sources in `byte_provision` files.
    fn request_file(&self, package: &Value, value_limits: ValueLimits) -> PathBuf {
        let site = self.site();
        let context = FixtureContext::new();
        let graph =
            fsl_replay::WireGraph::of_package_value(package, context.bounds(), context.storage())
                .expect("the checked package wire graph admits");
        let occurrence = &site.site.declaration;
        let obligation = site.site.obligation_identity();
        let invocation = filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        };
        let observation = filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "ix://test/observations/replay-request-file".to_owned(),
        };
        let source_documents = function_source_documents(&invocation, &observation);
        let invocation_path = self.directory.path().join("invocation.json");
        let snapshot_path = self.directory.path().join("snapshot.json");
        std::fs::write(&invocation_path, &source_documents[0]).unwrap();
        std::fs::write(&snapshot_path, &source_documents[1]).unwrap();
        let request = json!({
            "profile_selections": [],
            "package": package,
            "dependencies": [{"identity": LIBRARY,
                "sources": [{"authority": AUTHORITY, "identity": LIBRARY_ID}]}],
            "replay_target": {
                "members": {"function": "entry"},
                "arguments": false,
                "occurrence_key": {
                    "node_id": graph.wire_value(occurrence.node()).unwrap(),
                    "role": occurrence.origin().role().as_str(),
                    "ordinal": occurrence.origin().ordinal().to_string()},
                "over": null},
            "invocation": {
                "authority": invocation.authority,
                "identity": invocation.identity,
                "revision_namespace": invocation.revision_namespace,
                "revision": invocation.revision},
            "observation": {
                "authority": observation.authority,
                "identity": observation.identity},
            "source": {"kind": "input", "assignments": [], "invocation": {
                "authority": invocation.authority.clone(),
                "identity": invocation.identity.clone(),
                "revision_namespace": invocation.revision_namespace.clone(),
                "revision": invocation.revision.clone()}},
            "obligation_identity": {
                "node_id": graph.wire_value(obligation.node()).unwrap(),
                "model": null,
                "ordinal": obligation.ordinal()},
            "backend": "fr-862-ac-2",
            "state_environment": [],
            "evaluation_bounds": evaluation_bounds_json(value_limits),
            "stage_limits": {},
            "supplied_limits": null,
            "object_environment": null,
            "declared_domains": [],
            "byte_provision": [
                {"authority": AUTHORITY, "identity": PROGRAM_ID, "bytes_path": "unit.native"},
                {"authority": AUTHORITY, "identity": LIBRARY_ID, "bytes_path": "plant.native"},
                {"authority": invocation.authority, "identity": invocation.identity,
                    "bytes_path": "invocation.json"},
                {"authority": observation.authority, "identity": observation.identity,
                    "bytes_path": "snapshot.json"}]
        });
        write(
            self.directory.path(),
            "replay.json",
            &json!({"format": "native-replay/1", "request": request}),
        )
    }

    /// The same replay constructed in process (FR-640-AC-11's request).
    fn wire(&self, package: &Value) -> ReplayRequestWire {
        let site = self.site();
        let invocation = filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        };
        let observation = filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "ix://test/observations/replay-request-file".to_owned(),
        };
        ReplayRequestWire {
            certificate: None,
            package: canonical(package),
            profile_selections: Vec::new(),
            dependencies: vec![DependencyEntryWire {
                identity: LIBRARY.to_owned(),
                sources: vec![(AUTHORITY.to_owned(), LIBRARY_ID.to_owned())],
                refinement_internals: None,
            }],
            replay_target: RequestTargetWire::function(entry(), site.site.declaration.clone()),
            source: std::sync::Arc::new(ReplaySource::Input(Vec::new())),
            invocation: Some(invocation.clone()),
            observation: Some(observation.clone()),
            source_invocation: Some(invocation.clone()),
            obligation_identity: site.site.obligation_identity().clone(),
            backend: "fr-862-ac-2".to_owned(),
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
                    self.program.as_bytes().to_vec(),
                ),
                (
                    AUTHORITY.to_owned(),
                    LIBRARY_ID.to_owned(),
                    self.library.as_bytes().to_vec(),
                ),
            ],
            documents: function_source_documents(&invocation, &observation),
        }
    }

    /// Run the request file through `command::run`, check its result is the
    /// in-process replay's, and return that result row.
    fn assert_replays_as_in_process(&self) -> Value {
        let mut wire = self.wire(&self.package);
        wire.value_limits.text_scalars -= 1;
        let output = run_file(&self.request_file(&self.package, wire.value_limits));
        assert_eq!(
            output.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let document: Value = serde_json::from_slice(&output.stdout).unwrap();
        let expected = crate::support::replay_with_model_input(
            wire,
            ReplayLimits::default(),
        )
        .expect("the in-process replay settles");
        let context = FixtureContext::new();
        let wire_limits =
            fsl_foundation::identity_text::WireLimits::new(context.bounds(), context.storage());
        let expected: Value = serde_json::from_str(
            &replay_result_function_json(&expected, None, &wire_limits)
                .expect("the in-process replay result serializes"),
        )
        .unwrap();
        assert_eq!(document, json!({"results": [expected]}));
        document["results"][0].clone()
    }
}

fn evaluation_bounds_json(limits: ValueLimits) -> Value {
    json!({
        "value.integer_bits": limits.integer_bits.to_string(),
        "value.decimal_digits": limits.decimal_digits.to_string(),
        "value.scale_expansion": limits.scale_expansion.to_string(),
        "value.text_input_bytes": limits.text_input_bytes.to_string(),
        "value.text_scalars": limits.text_scalars.to_string(),
        "value.normalized_scalars": limits.normalized_scalars.to_string(),
        "value.unit_edges": limits.unit_edges.to_string(),
        "value.value_occurrences": limits.value_occurrences.to_string(),
    })
}

fn entry() -> QualifiedName {
    QualifiedName::new(vec![fixture_identifier("entry")]).expect("entry is a qualified name")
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

/// FR-862 (TC-2443): a complete FR-336 request read through `command::run`
/// replays to the value the in-process replay of the same members gives,
/// for a library whose clauses need no clock configuration.
#[test]
#[trace("TC-2443", "FR-121-AC-12", "FR-862-AC-2")]
fn a_replay_request_file_replays_as_the_in_process_request_does() {
    let row = Fixture::compile(OWN_VALUE, LIBRARY_HEAD, None).assert_replays_as_in_process();
    assert_eq!(row["arm"], "input", "{row}");
    assert!(row["settlement"].is_string(), "{row}");
}

/// Replay the predicate's declaration. An application occurrence would
/// instead ask whether the call completed, which it does even for false.
fn counterexample_request(directory: &Path) -> PathBuf {
    use fsl_replay::spine;
    let program = b"language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function entry using v(): Boolean pure { false }\n";
    let limits = fsl_replay::CallerLimits::default();
    let cancel = filament_exact::Cancel::new();
    let context = FixtureContext::new().with_cancel(cancel.clone());
    let parsed = spine::parse(
        &spine::ParseRequest {
            source: &SourceIdentity::new(AUTHORITY, PROGRAM_ID),
            path: "unit.native",
            bytes: program,
        },
        limits.spine.source,
        &cancel,
    )
    .expect("entry parses")
    .into_value();
    let models = spine::select(
        &parsed,
        &Default::default(),
        limits.spine.model,
        context.bounds(),
        context.storage(),
    )
    .expect("no model imports")
    .into_value();
    let checked = spine::check(
        &parsed,
        spine::UnitCheckOptions::new(
            PROGRAM_ID.to_owned(),
            &models,
            &DependencyInput::default(),
            limits.spine,
            context.bounds(),
            context.storage(),
        ),
    )
    .expect("entry checks")
    .into_value();
    let emitted = spine::package(&checked, limits.spine.package, &cancel)
        .expect("entry packages")
        .into_value();
    let exec = context.exec();
    let site =
        fsl_replay::locate_in_checked(&checked, PROGRAM_ID, &entry(), &exec).expect("entry site");
    let invocation = fsl_replay::InvocationDocumentRef {
        authority: "test".into(),
        identity: "ix://test/invocation".into(),
        revision_namespace: "test-revisions".into(),
        revision: "1".into(),
    };
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".into(),
        identity: "ix://test/pre".into(),
    };
    let mut documents = crate::support::replay_source_documents::function_source_documents(
        &invocation,
        &observation,
    );
    let mut call: Value = serde_json::from_slice(&documents[0]).unwrap();
    call["operation"] = json!("entry");
    call["self"] = Value::Null;
    call["result"] = json!(false);
    documents[0] = serde_json::to_vec(&call).unwrap();
    let wire = fsl_replay::PluginReplayContext::new(
        &checked,
        &emitted,
        &models,
        limits,
        fsl_replay::PluginReplayInvocation::new(
            invocation.clone(),
            invocation.clone(),
            observation.clone(),
            documents,
        ),
        &exec,
    )
    .expect("the replay context admits")
    .request(
        &site.declaration,
        &[],
        &fsl_replay::BackendId::new("fixture"),
        vec![],
        &exec,
    )
    .expect("entry's declaration is replayable");
    let occurrence = wire
        .replay_target
        .occurrence_key
        .as_ref()
        .expect("declaration");
    let obligation = &wire.obligation_identity;
    let graph = crate::read_wire_graph(wire.package.bytes());
    let package: Value = serde_json::from_slice(wire.package.bytes()).unwrap();
    let [(_, _, unit)] = wire.byte_provision.as_slice() else {
        panic!("one source")
    };
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    std::fs::write(directory.join("invocation.json"), &wire.documents[0]).unwrap();
    std::fs::write(directory.join("snapshot.json"), &wire.documents[1]).unwrap();
    let reference = json!({
        "authority": invocation.authority, "identity": invocation.identity,
        "revision_namespace": invocation.revision_namespace, "revision": invocation.revision,
    });
    let envelope = replay_request(json!({
        "package": package,
        "replay_target": {
            "members": {"function": "entry"}, "arguments": false, "over": null,
            "occurrence_key": {
                "node_id": graph.wire_value(occurrence.node()).unwrap(),
                "role": occurrence.origin().role().as_str(),
                "ordinal": occurrence.origin().ordinal().to_string()
            }
        },
        "invocation": reference,
        "observation": {"authority": observation.authority, "identity": observation.identity},
        "source": {"kind": "input", "assignments": [], "invocation": reference},
        "obligation_identity": {
            "node_id": graph.wire_value(obligation.node()).unwrap(),
            "model": null, "ordinal": obligation.ordinal()
        },
        "backend": wire.backend,
        "byte_provision": [
            {"authority": AUTHORITY, "identity": PROGRAM_ID, "bytes_path": "unit.native"},
            {"authority": invocation.authority, "identity": invocation.identity, "bytes_path": "invocation.json"},
            {"authority": observation.authority, "identity": observation.identity, "bytes_path": "snapshot.json"}
        ]
    }));
    write(directory, "replay.json", &envelope)
}

#[test]
#[trace("FR-862-AC-9", "FR-862-AC-16", "FR-865-AC-6")]
fn a_reproduced_input_counterexample_is_a_successful_replay() {
    let directory = tempfile::tempdir().unwrap();
    let path = counterexample_request(directory.path());
    let result = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    ))
    .expect("the command replays the predicate");
    let row = &result.value.as_value()["results"][0];
    assert_eq!(row["arm"], "input", "{row}");
    assert_eq!(row["value"], false, "{row}");
    let outcome = result.outcome.as_ref().expect("a replay outcome");
    assert_eq!(
        (
            row["settlement"].as_str(),
            row["category"].as_str(),
            outcome.category().as_str(),
            result.exit_code
        ),
        (
            Some("reproduced-without-witness"),
            Some("violation"),
            "success",
            0
        ),
        "{row}"
    );
    let sources = fsl_command::render_sources(result.sources());
    let render_context = fsl_replay::test_support::FixtureContext::new();
    let json = render_outcome(
        outcome,
        RenderForm::Json,
        &sources,
        fsl_replay::RenderLimits::default(),
        render_context.bounds(),
        render_context.storage(),
    )
    .expect("public JSON outcome renders");
    let document: Value = serde_json::from_slice(json.value().bytes()).unwrap();
    assert_eq!(document["category"], "success", "{document}");
    assert_eq!(document["result"]["results"][0], *row, "{document}");

    let text = render_outcome(
        outcome,
        RenderForm::Text,
        &sources,
        fsl_replay::RenderLimits::default(),
        render_context.bounds(),
        render_context.storage(),
    )
    .expect("public text outcome renders");
    let mut lines = text.value().as_str().lines();
    assert_eq!(
        lines.next(),
        Some("replay: success (exit 0) at stage replay")
    );
    assert!(
        lines.any(|line| line == "result 0: input reproduced-without-witness"),
        "{}",
        text.value().as_str()
    );
}

/// A controlled Witness request exercises the public reader and native
/// evaluator. Its transcript is authored test input, not a backend receipt.
fn controlled_witness_request(fixture: &Fixture) -> (PathBuf, Value) {
    let path = fixture.request_file(
        &fixture.package,
        fsl_replay_base::limits::default_value_limits(),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let invocation = request["request"]["source"]["invocation"].clone();
    request["request"]["source"] = json!({
        "kind":"witness", "transcript":"<<<assertion|entry|controlled-check|>>>",
        "invocation":invocation
    });
    (path, request)
}

#[test]
#[trace(
    "FR-862-AC-9",
    "FR-098-AC-2",
    "FR-098-AC-5",
    "FSpec-FR-197-AC-7",
    "FSpec-FR-197-AC-13"
)]
fn controlled_witness_requests_keep_agreement_and_disagreement_distinct() {
    for (value, settlement) in [
        (false, "reproduced-with-evaluated-witness"),
        (true, "inconclusive"),
    ] {
        let program: &'static str = if value {
            OWN_VALUE
        } else {
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             import \"test/plant\" as P;\n\
             function entry using v(): Boolean pure { false }\n"
        };
        let fixture = Fixture::compile(program, LIBRARY_HEAD, None);
        let (path, request) = controlled_witness_request(&fixture);
        std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
        let invocation_path = fixture.directory.path().join("invocation.json");
        let mut invocation: Value =
            serde_json::from_slice(&std::fs::read(&invocation_path).unwrap()).unwrap();
        invocation["result"] = json!(value);
        std::fs::write(invocation_path, serde_json::to_vec(&invocation).unwrap()).unwrap();
        let result = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
            &path,
            &mut crate::negotiation::Fr290,
        ))
        .expect("the controlled Witness request settles through native replay");
        let row = &result.value.as_value()["results"][0];
        assert_eq!(row["arm"], "witness", "{row}");
        assert_eq!(row["settlement"], settlement, "{row}");
        assert_eq!(row["value"], value, "{row}");
        assert_eq!(row["category"], if value { "success" } else { "violation" });
        assert!(
            row["record"].is_null(),
            "a function result has no decisive record: {row}"
        );
        if value {
            assert_eq!(
                row["disagreement"],
                json!({
                    "cause":"verdicts", "proved":"violation", "replayed":"success"
                })
            );
        } else {
            assert_eq!(result.exit_code, 10, "the violation retains its category");
        }
    }
}

#[test]
#[trace("FR-070-AC-2", "FR-071-AC-33", "FR-098-AC-4")]
fn controlled_witness_requests_refuse_malformed_and_substituted_sources() {
    let fixture = Fixture::compile(OWN_VALUE, LIBRARY_HEAD, None);
    let (path, request) = controlled_witness_request(&fixture);
    for transcript in [
        "not a witness",
        "<<<cover|entry|controlled-check|>>>",
        "<<<assertion|entry|first|>>><<<assertion|entry|second|>>>",
    ] {
        let mut malformed = request.clone();
        malformed["request"]["source"]["transcript"] = json!(transcript);
        std::fs::write(&path, serde_json::to_vec(&malformed).unwrap()).unwrap();
        let output = run_file(&path);
        assert_eq!(output.status.code(), Some(20));
        let refused = refusal(&output);
        assert_eq!(refused["stage"], "request", "{refused}");
        assert_eq!(refused["code"], "invalid-request", "{refused}");
        assert!(
            refused.to_string().contains("/source/transcript"),
            "{refused}"
        );
    }
    let mut substituted = request.clone();
    substituted["request"]["source"]["invocation"]["revision"] = json!("different-revision");
    std::fs::write(&path, serde_json::to_vec(&substituted).unwrap()).unwrap();
    let output = run_file(&path);
    assert_eq!(output.status.code(), Some(20));
    let refused = refusal(&output);
    assert!(
        refused.to_string().contains("/replay/invocation"),
        "{refused}"
    );

    let mut substituted = request.clone();
    substituted["request"]["replay_target"]["members"]["function"] = json!("missing");
    std::fs::write(&path, serde_json::to_vec(&substituted).unwrap()).unwrap();
    let error = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    ))
    .err()
    .expect("a substituted function cannot discharge the selected claim");
    let fsl_command::command::RunCause::Replay(failure) = &error.cause else {
        panic!("the request must reach replay's typed selection refusal: {error:?}");
    };
    let fsl_replay::ReplayRefusal::UnknownFunction { selection, .. } = &failure.refusal else {
        panic!("the missing selected function must be named: {failure:?}");
    };
    assert_eq!(selection.render_dotted(), "missing");

    let mut substituted = request;
    substituted["request"]["observation"]["identity"] = json!("different-observation");
    std::fs::write(&path, serde_json::to_vec(&substituted).unwrap()).unwrap();
    let output = run_file(&path);
    assert_eq!(output.status.code(), Some(20));
    let refused = refusal(&output);
    assert!(
        refused.to_string().contains("/replay/observation"),
        "{refused}"
    );
}

/// The closed request wire admits a real frame target, but generic replay
/// reads functions. A frame's separate typed family envelope is not inferred.
#[test]
#[trace("FR-071-AC-14", "FR-098-AC-21", "FSpec-FR-323-AC-18")]
fn a_source_checked_frame_request_requires_the_separate_frame_replay_entry() {
    #[path = "../../../examples/config-version/spine_unit.rs"]
    mod config_version;
    let directory = tempfile::tempdir().unwrap();
    let unit = config_version::unit_text();
    let identity = SourceIdentity::new("agent-ix", "test:frame-command-boundary");
    let models = crate::fixture_package_input([config_version::DOMAIN_PACKAGE.as_bytes()]).unwrap();
    let context = FixtureContext::new();
    let site = call_site(
        &fsl_cst::ParserContext::new(),
        identity.clone(),
        fsl_replay::CallSiteUnit::new(
            "frame-command-boundary".to_owned(),
            "unit.native",
            unit.as_bytes(),
        ),
        fsl_replay::CallSiteInputs {
            packages: &models,
            dependencies: &DependencyInput::default(),
            clocks: &fsl_replay::RequestClocks::default(),
        },
        &fsl_replay::OperationName {
            model: fixture_identifier("Config"),
            object: fixture_identifier("ConfigVersion"),
            operation: fixture_identifier("attemptUpdate"),
        },
        &context.exec(),
    )
    .expect("the real source and domain independently admit the selected operation frame");
    let package: Value = serde_json::from_slice(&site.package).unwrap();
    let (bounds, storage) = (context.bounds(), context.storage());
    let graph = fsl_replay::WireGraph::of_package_value(&package, bounds, storage).unwrap();
    let obligation = site.site.obligation_identity();
    std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
    std::fs::write(
        directory.path().join("model.json"),
        config_version::DOMAIN_PACKAGE,
    )
    .unwrap();
    let request = json!({
        "profile_selections":[], "package":package, "dependencies":[],
        "replay_target":{"members":{"frame_operation":{
            "object":site.site.frame_operation.object.render_dotted(),
            "operation":site.site.frame_operation.operation.as_str()
        }},"arguments":false,"occurrence_key":null,"over":null},
        "source":{"kind":"witness","transcript":"<<<assertion|frame|controlled-boundary|>>>"},
        "obligation_identity":{"node_id":graph.wire_value(obligation.node()).unwrap(),
            "model":obligation.model().map(|model| model.as_str()),"ordinal":obligation.ordinal()},
        "backend":"controlled-frame-boundary", "state_environment":[],
        "evaluation_bounds":{}, "stage_limits":{}, "supplied_limits":null,"object_environment":null,"declared_domains":[],
        "byte_provision":[
            {"authority":identity.authority,"identity":identity.identity,"bytes_path":"unit.native"},
            {"authority":"model","identity":config_version::PACKAGE_IDENTITY,"bytes_path":"model.json"}
        ]
    });
    let wire = fsl_command::replay_request::read::<fsl_command::command::RunCause>(
        &serde_json::to_vec(&request).unwrap(),
        ReplayLimits::default().input_bytes,
        context.bounds(),
        context.storage(),
        |path, _| Ok(std::fs::read(directory.path().join(path)).unwrap()),
        Vec::new(),
    )
    .expect("the closed frame request mapping decodes");
    let decoded = fsl_replay::decode_replay_request(wire, ReplayLimits::default())
        .expect("frame target and complete source provision admit independently");
    assert_eq!(
        decoded.replay_target().unwrap().member().unwrap(),
        fsl_replay::TargetMember::FrameOperation
    );
    let path = write(
        directory.path(),
        "frame.json",
        &json!({"format":"native-replay/1","request":request}),
    );
    let error = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    ))
    .err()
    .expect("generic replay cannot invent the frame-family envelope");
    let fsl_command::command::RunCause::Replay(failure) = &error.cause else {
        panic!("the frame mapping must reach the owning replay entry: {error:?}");
    };
    let fsl_replay::ReplayRefusal::WrongReplayTarget {
        target,
        entry,
        member,
    } = &failure.refusal
    else {
        panic!("the exact missing entry handoff is retained: {failure:?}");
    };
    assert_eq!(
        target.member().unwrap(),
        fsl_replay::TargetMember::FrameOperation
    );
    assert_eq!(*entry, fsl_replay::ReplayEntry::Replay);
    assert_eq!(*member, fsl_replay::TargetMember::Function);
    assert_eq!(failure.refusal.code().as_str(), "invalid_runtime_input");
    assert_eq!(failure.refusal.cause(), Some("unknown-member"));
}

/// FR-862-AC-2: FR-640-AC-11's replay of `entry`, read from a request file,
/// settles as the in-process replay does, and with the package's `lib-ms`
/// dependency clock selection removed refuses `missing-clock-selection`.
#[test]
#[trace("TC-2443", "FR-862-AC-2", "TC-2213", "FR-640-AC-11", "FR-121-AC-12")]
fn a_replay_request_file_replays_a_library_clock_from_the_package() {
    let fixture = Fixture::compile(
        PROGRAM,
        &format!("{LIBRARY_HEAD}{LIBRARY_CLAUSE}"),
        Some(json!({"lib-ms": {"kind": "timestamped_event", "timestamp_unit": "ms"}})),
    );
    let row = fixture.assert_replays_as_in_process();
    assert_eq!(row["settlement"], "inconclusive", "{row}");
    assert_eq!(
        row["disagreement"],
        json!({"cause": "verdicts", "proved": "violation", "replayed": "success"}),
        "{row}"
    );
    assert_eq!(row["value"], true, "{row}");
    let mut missing = fixture.package.clone();
    missing["lock"]
        .as_object_mut()
        .unwrap()
        .remove("dependency_clock_selections");
    let output = run_file(&fixture.request_file(
        &missing,
        fsl_replay_base::limits::default_value_limits(),
    ));
    assert_ne!(output.status.code(), Some(0));
    let envelope = refusal(&output).to_string();
    for named in ["missing-clock-selection", "lib-ms", LIBRARY] {
        assert!(envelope.contains(named), "names {named}: {envelope}");
    }
}

/// FR-286-AC-21: a replay's outcome document carries the `replayed` result,
/// each entry the `results` document's row.
#[test]
#[trace("TC-2963", "FR-286-AC-21", "FR-121-AC-12")]
fn a_replay_outcome_carries_and_renders_its_results() {
    let fixture = Fixture::compile(OWN_VALUE, LIBRARY_HEAD, None);
    let path = fixture.request_file(
        &fixture.package,
        fsl_replay_base::limits::default_value_limits(),
    );
    let result = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    ))
    .expect("replays");
    let rows = result.value.as_value()["results"].clone();
    let outcome = result.outcome.expect("an outcome document");
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&outcome).expect("serializes"),
    )
    .unwrap();
    assert_eq!(document["result"]["kind"], "replayed", "{document}");
    assert_eq!(document["result"]["results"], rows, "{document}");
}

/// A replay request's `evaluation.deadline_ms` entry is its deadline: zero
/// stops the run at intake, and a later one lets it finish.
#[test]
#[trace("TC-721", "FR-255-AC-24", "FSpec-FR-323-AC-8")]
fn the_requests_deadline_stage_limit_bounds_the_replay() {
    use filament_exact::{Cancel, CancelCause};
    use fsl_command::command::{run, RunRequest};
    let fixture = Fixture::compile(OWN_VALUE, LIBRARY_HEAD, None);
    let path = fixture.request_file(
        &fixture.package,
        fsl_replay_base::limits::default_value_limits(),
    );
    for (bound, expected) in [("0", Some(CancelCause::Deadline)), ("600000", None)] {
        let mut body: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        body["request"]["stage_limits"] = json!({"evaluation.deadline_ms": bound});
        std::fs::write(&path, body.to_string()).unwrap();
        let cancel = Cancel::new();
        let mut request = RunRequest::new(&path, crate::negotiation::fr290());
        request.cancel = Some(&cancel);
        let result = run(&mut request);
        assert_eq!(cancel.cause(), expected, "{bound}");
        match result {
            Ok(result) => {
                assert_eq!(expected, None);
                assert_eq!(result.exit_code, 0, "{}", result.value);
            }
            Err(error) => {
                assert_eq!(error.category().exit_code(), 22);
                assert_eq!(error.value().unwrap()["cause"], "deadline");
            }
        }
    }
}

#[test]
#[trace("FR-287-AC-15", "FR-276-AC-7")]
fn injected_deadline_stops_replay_after_admitting_real_source_and_event_inputs() {
    use filament_exact::{Cancel, CancelCause};
    use fsl_command::command::{run_with_test_clock, DeadlineCheckpoint, RunRequest};
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    };
    use std::time::Duration;
    let fixture = Fixture::compile(OWN_VALUE, LIBRARY_HEAD, None);
    let path = fixture.request_file(
        &fixture.package,
        fsl_replay_base::limits::default_value_limits(),
    );
    let run = |expire: bool| {
        let reached = Arc::new(AtomicBool::new(false));
        let observed = reached.clone();
        let cancel = Cancel::new();
        let mut request = RunRequest::new(&path, crate::negotiation::fr290());
        request.cancel = Some(&cancel);
        request.limits.deadline_ms = Some(100);
        let result = run_with_test_clock(
            &mut request,
            Arc::new(move |checkpoint| {
                if checkpoint == DeadlineCheckpoint::ReplayInput(2) {
                    observed.store(true, Ordering::Relaxed);
                }
                Duration::from_millis(if expire && observed.load(Ordering::Relaxed) {
                    100
                } else {
                    0
                })
            }),
        );
        assert!(
            reached.load(Ordering::Relaxed),
            "both real program sources admitted before the invocation byte provision"
        );
        assert_eq!(cancel.cause(), expire.then_some(CancelCause::Deadline));
        result
    };
    let control = run(false).unwrap();
    assert_eq!(control.exit_code, 0, "{}", control.value);
    let error = run(true).expect_err("a cancelled replay cannot publish a reproduced verdict");
    assert_eq!(error.category().exit_code(), 22);
    let envelope = error.value().unwrap();
    assert_eq!(envelope["code"], "cancelled", "{envelope}");
    assert_eq!(envelope["cause"], "deadline", "{envelope}");
    assert_eq!(envelope["stage"], "request", "{envelope}");
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document()).unwrap(),
    )
    .unwrap();
    assert_eq!(document["operation"], "replay", "{document}");
    assert_eq!(document["category"], "incomplete", "{document}");
    assert_eq!(
        document["diagnostics"][0]["cause"], "deadline",
        "{document}"
    );
    assert!(document["last_stage"].is_null(), "{document}");
    assert_eq!(
        document["diagnostics"][0]["locus"],
        json!({
            "kind":"input", "operand":path.to_string_lossy(), "member":"invocation.json", "pointer":"/byte_provision/2/bytes_path"
        }),
        "{document}"
    );
    assert!(document["result"].is_null(), "{document}");
    assert_eq!(document["items"], json!([]), "{document}");
}

/// FR-267-AC-27 (TC-3081): a replay package member refusal from
/// `command::run` is located in the caller's request document.
#[test]
#[trace("TC-3081", "FR-267-AC-27", "FR-121-AC-12")]
fn a_replay_package_member_refusal_uses_the_request_document_locus() {
    let fixture = Fixture::compile(OWN_VALUE, LIBRARY_HEAD, None);
    let path = fixture.request_file(
        &fixture.package,
        fsl_replay_base::limits::default_value_limits(),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let package = &mut request["request"]["package"];
    package
        .as_object_mut()
        .expect("the compiled package is an object")
        .remove("name");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let error = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    ))
    .expect_err("a request package without its name refuses");
    let outcome = error.outcome_document();
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&outcome).unwrap(),
    )
    .unwrap();
    let locus = &document["diagnostics"][0]["locus"];
    assert_eq!(locus["kind"], "document", "{document}");
    assert!(locus["path"].is_null(), "{document}");
    assert_eq!(locus["pointer"], "/package/name", "{document}");
    assert_eq!(locus["member"], "name", "{document}");
    assert!(locus["object"].is_null(), "{document}");

    let absent = fixture.directory.path().join("absent-replay.json");
    let error = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &absent,
        &mut crate::negotiation::Fr290,
    ))
    .expect_err("an absent request refuses");
    let outcome = error.outcome_document();
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&outcome).unwrap(),
    )
    .unwrap();
    assert!(document["diagnostics"][0]["locus"].is_null(), "{document}");
}

/// The `CommandLimits` an entry point refuses when it belongs to another
/// operation, before any work: the request path need not exist.
#[test]
#[trace("TC-721")]
fn an_entry_point_refuses_the_limits_of_another_operation() {
    use fsl_command::command::{CommandLimits, MonitorPreparationLimits, RunLimits};
    let absent = Path::new("absent-request.json");
    let monitor = CommandLimits::monitor(MonitorPreparationLimits {
        work: 1,
        storage: 1,
    });
    let error = fsl_command::command::analyze_with_limits(
        absent,
        RunLimits::default(),
        &CommandLimits::replay(),
        &mut crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    )
    .expect_err("analyze refuses replay limits");
    assert_eq!(
        error.cause.to_string(),
        "invalid analyze request member limits: the `analyze` operation was given the limits of the `replay` operation"
    );
    let error = fsl_command::command::replay_with_limits(
        absent,
        RunLimits::default(),
        &CommandLimits::analyze(),
    )
    .expect_err("replay refuses analyze limits");
    assert_eq!(
        error.cause.to_string(),
        "invalid clause request member limits: the `replay` operation was given the limits of the `analyze` operation",
    );
    let error = fsl_command::command::monitor(
        absent,
        std::iter::empty(),
        &mut |_| {},
        fsl_command::command::MonitorProviders {
            negotiate: &mut crate::negotiation::Fr290,
            providers: Vec::new(),
            options: &fsl_analyze::provider::ProviderOptions::default(),
        },
        RunLimits::default(),
        &CommandLimits::analyze(),
        &filament_exact::Cancel::new(),
    )
    .expect_err("monitor refuses analyze limits");
    assert_eq!(
        error.cause.to_string(),
        "invalid clause request member limits: the `monitor` operation was given the limits of the `analyze` operation",
    );
    let error = fsl_command::command::replay_with_limits(absent, RunLimits::default(), &monitor)
        .expect_err("replay refuses monitor limits");
    assert_eq!(
        error.cause.to_string(),
        "invalid clause request member limits: the `replay` operation was given the limits of the `monitor` operation",
    );
    let directory = tempfile::tempdir().unwrap();
    let other = write(
        directory.path(),
        "native-run.json",
        &json!({"format": "native-run/1", "request": {}}),
    );
    let error = fsl_command::command::replay_with_limits(
        &other,
        RunLimits::default(),
        &CommandLimits::replay(),
    )
    .expect_err("replay refuses a native-run/1 document");
    assert_eq!(
        error.cause.to_string(),
        "invalid request: format native-run/1 is not read by replay; replay reads native-replay/1",
    );
}

/// `replay_with_limits` reads the request, replays it, and applies the caller's
/// settings. The path reproduces the in-process result, `replay.input_bytes`
/// bounds both the raw package member and the aggregate replay input, and
/// stage limits reach recompilation and emission.
#[test]
#[trace("TC-721", "FR-121-AC-12", "FR-255-AC-24", "FR-255-AC-81")]
fn replay_with_limits_applies_the_callers_settings() {
    use filament_semantic_value::catalog::Category;
    use fsl_command::command::{CommandLimits, RunCause, RunLimits};
    use fsl_foundation::Setting;
    use fsl_replay::{OutcomeStage, ReplayRefusal, ReplayRequestRefusal};
    use serde_json::value::RawValue;

    let fixture = Fixture::compile(OWN_VALUE, LIBRARY_HEAD, None);
    let path = fixture.request_file(
        &fixture.package,
        fsl_replay_base::limits::default_value_limits(),
    );
    let request_bytes = std::fs::read(&path).unwrap();
    let envelope: BTreeMap<String, &RawValue> = serde_json::from_slice(&request_bytes).unwrap();
    let members: BTreeMap<String, &RawValue> =
        serde_json::from_str(envelope["request"].get()).unwrap();
    let compact_package = serde_json::to_vec(&fixture.package).unwrap();
    let raw_package = members["package"].get().as_bytes();
    assert_eq!(raw_package, compact_package.as_slice());
    let package_bytes = u64::try_from(compact_package.len()).unwrap();
    assert_eq!(package_bytes, 4140);
    let package = ReplayPackage::read(raw_package, package_bytes)
        .expect("the package reader admits the raw member at its exact size");
    assert_eq!(package.bytes(), raw_package);

    let settled = fsl_command::command::replay_with_limits(
        &path,
        RunLimits::default(),
        &CommandLimits::replay(),
    )
    .expect("the request replays");
    let expected = crate::support::replay_with_model_input(
        fixture.wire(&fixture.package),
        ReplayLimits::default(),
    )
    .unwrap();
    let context = FixtureContext::new();
    let wire_limits =
        fsl_foundation::identity_text::WireLimits::new(context.bounds(), context.storage());
    let expected: Value = serde_json::from_str(
        &replay_result_function_json(&expected, None, &wire_limits)
            .expect("the in-process replay result serializes"),
    )
    .unwrap();
    assert_eq!(settled.exit_code, 0);
    assert_eq!(settled.value.as_value(), &json!({"results": [expected]}));

    let mut reader = CommandLimits::replay();
    reader.set(Setting::ReplayInputBytes, package_bytes).unwrap();
    let error = fsl_command::command::replay_with_limits(&path, RunLimits::default(), &reader)
        .expect_err("package admission succeeds, but the aggregate replay input exceeds the bound");
    assert_eq!(error.category(), Category::Incomplete);
    let RunCause::Replay(failure) = &error.cause else {
        panic!(
            "expected a replay failure after package admission, got {}",
            error.cause
        );
    };
    assert_eq!(failure.outcome.last_stage(), Some(OutcomeStage::S8));
    let ReplayRefusal::Request(ReplayRequestRefusal::BoundExceeded(exceeded)) = &failure.refusal
    else {
        panic!(
            "expected a replay input byte limit, got {:?}",
            failure.refusal
        );
    };
    assert_eq!(exceeded.bound, package_bytes);
    assert!(exceeded.actual > u128::from(exceeded.bound), "{exceeded}");

    let one_under = package_bytes - 1;
    reader.set(Setting::ReplayInputBytes, one_under).unwrap();
    let error = fsl_command::command::replay_with_limits(&path, RunLimits::default(), &reader)
        .expect_err("one byte below the measured package size refuses the request");
    assert_eq!(error.category(), Category::Refusal);
    let RunCause::ReplayRequest(defect) = &error.cause else {
        panic!("expected a replay request defect, got {}", error.cause);
    };
    assert_eq!(defect.pointer(), "/package");
    assert_eq!(
        defect.message(),
        format!("input bytes limit exceeded: required {package_bytes}, bound {one_under}")
    );

    reader.set(Setting::ReplayInputBytes, 1).unwrap();
    let error = fsl_command::command::replay_with_limits(&path, RunLimits::default(), &reader)
        .expect_err("a one-byte reader bound refuses the request");
    assert_eq!(
        error.cause.to_string(),
        "invalid replay request: input bytes limit exceeded: required 4140, bound 1 at \"/package\""
    );

    let mut stage = CommandLimits::replay();
    stage.set(Setting::S1Tokens, 1).unwrap();
    let error = fsl_command::command::replay_with_limits(&path, RunLimits::default(), &stage)
        .expect_err("one token cannot recompile the program");
    let outcome = error.outcome_document();
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&outcome).unwrap(),
    )
    .unwrap();
    let diagnostic = &document["diagnostics"][0];
    assert_eq!(diagnostic["code"], "stage_limit_exceeded", "{document}");
    assert_eq!(diagnostic["cause"], "token-count-exceeded", "{document}");
    assert!(
        diagnostic["message"]
            .as_str()
            .unwrap()
            .contains("s1.tokens"),
        "{document}"
    );

    // The recompile emits the package under the caller's E4 bound.
    let mut emit = CommandLimits::replay();
    emit.set(Setting::EmitOutputBytes, 1)
        .expect("replay exposes the emit limit");
    let error = fsl_command::command::replay_with_limits(&path, RunLimits::default(), &emit)
        .expect_err("one byte cannot hold the recompiled package");
    let outcome = error.outcome_document();
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&outcome).unwrap(),
    )
    .unwrap();
    let diagnostic = &document["diagnostics"][0];
    assert_eq!(diagnostic["code"], "stage_limit_exceeded", "{document}");
    assert!(
        diagnostic["message"]
            .as_str()
            .unwrap()
            .contains("emit.output_bytes"),
        "{document}"
    );
}

/// FR-255-AC-33: a `native-replay/1` file run through `run` refuses a clocks
/// override and an output override, naming each.
#[test]
#[trace("FR-255-AC-33")]
fn a_replay_run_applies_or_refuses_each_override() {
    use fsl_command::command::{run, RequestOverrides};
    let fixture = Fixture::compile(OWN_VALUE, LIBRARY_HEAD, None);
    let path = fixture.request_file(
        &fixture.package,
        fsl_replay_base::limits::default_value_limits(),
    );
    let supplied = serde_json::value::RawValue::from_string("{}".to_owned()).unwrap();
    let output = fixture.directory.path().join("replayed.json");
    for (overrides, member) in [
        (
            RequestOverrides {
                clocks: Some(&supplied),
                ..Default::default()
            },
            "clocks override",
        ),
        (
            RequestOverrides {
                output: Some(&output),
                ..Default::default()
            },
            "output override",
        ),
    ] {
        let error = run(&mut fsl_command::command::RunRequest {
            overrides,
            ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
        })
        .expect_err("the override cannot be applied");
        let envelope = error.value().unwrap();
        assert_eq!(envelope["code"], "invalid-request", "{envelope}");
        assert!(
            envelope["message"].as_str().unwrap().contains(member),
            "{envelope}"
        );
    }
    assert!(!output.exists());
}

/// FR-255 Behavior 15: the caller's stage setting replaces the replay
/// request's `stage_limits` value, also when the caller names the published
/// default: one token cannot recompile the program, 100000 can.
#[test]
#[ix_trace_rs::trace("FR-255-AC-34")]
fn a_replay_run_applies_a_caller_setting_equal_to_the_default() {
    use fsl_command::command::{run, RequestOverrides};
    use fsl_foundation::Setting;
    let fixture = Fixture::compile(OWN_VALUE, LIBRARY_HEAD, None);
    let path = fixture.request_file(
        &fixture.package,
        fsl_replay_base::limits::default_value_limits(),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]["stage_limits"] = json!({"s1.tokens": "1"});
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();

    let error = run(&mut fsl_command::command::RunRequest {
        overrides: Default::default(),
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .expect_err("the request's one token cannot recompile the program");
    let envelope = error.value().unwrap();
    assert_eq!(envelope["code"], "stage_limit_exceeded", "{envelope}");

    let limits = BTreeMap::from([(Setting::S1Tokens, 100_000)]);
    let replayed = run(&mut fsl_command::command::RunRequest {
        overrides: RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .expect("the caller's value replaces the request's");
    assert_eq!(replayed.exit_code, 0, "{}", replayed.value);
}

/// FR-255-AC-52: a native replay opens no refinement system, so a caller
/// override or a request `stage_limits` entry `analysis.retained_bytes` is
/// refused naming it, and the request without it replays.
#[test]
#[trace("FR-255-AC-52")]
fn a_replay_run_refuses_analysis_retained_bytes() {
    use fsl_command::command::{run, RequestOverrides};
    use fsl_foundation::Setting;
    let fixture = Fixture::compile(OWN_VALUE, LIBRARY_HEAD, None);
    let path = fixture.request_file(
        &fixture.package,
        fsl_replay_base::limits::default_value_limits(),
    );
    let control = run(&mut fsl_command::command::RunRequest {
        overrides: Default::default(),
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .expect("the control replays");
    assert_eq!(control.exit_code, 0, "{}", control.value);

    let limits = BTreeMap::from([(Setting::AnalysisRetainedBytes, 1)]);
    let error = run(&mut fsl_command::command::RunRequest {
        overrides: RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .expect_err("the override cannot be applied");
    let envelope = error.value().unwrap();
    assert_eq!(envelope["code"], "invalid-request", "{envelope}");
    assert!(
        envelope.to_string().contains("analysis.retained_bytes"),
        "{envelope}"
    );

    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]["stage_limits"] = json!({"analysis.retained_bytes": "1"});
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let error = run(&mut fsl_command::command::RunRequest {
        overrides: Default::default(),
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .expect_err("the request entry cannot be applied");
    let envelope = error.value().unwrap();
    assert_eq!(envelope["code"], "invalid-request", "{envelope}");
    assert!(
        envelope.to_string().contains("unknown-member"),
        "{envelope}"
    );
    assert!(
        envelope.to_string().contains("analysis.retained_bytes"),
        "{envelope}"
    );
}

/// A `native-replay/1` request whose package member is not canonical JSON
/// (one byte inserted) refuses with the package refusal in words, never the
/// `Debug` structure of the reader's refusal.
#[test]
fn a_noncanonical_replay_package_refusal_message_names_the_reason() {
    let fixture = Fixture::compile(OWN_VALUE, LIBRARY_HEAD, None);
    let path = fixture.request_file(
        &fixture.package,
        fsl_replay_base::limits::default_value_limits(),
    );
    let text = String::from_utf8(std::fs::read(&path).unwrap()).unwrap();
    assert!(text.contains("\"package\":{\""), "{text}");
    std::fs::write(
        &path,
        text.replacen("\"package\":{\"", "\"package\":{ \"", 1),
    )
    .unwrap();
    let error = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    ))
    .expect_err("a noncanonical package refuses");
    let outcome = error.outcome_document();
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&outcome).unwrap(),
    )
    .unwrap();
    let message = document["diagnostics"][0]["message"]
        .as_str()
        .expect("a message");
    assert!(
        message.contains("the package bytes are not canonical JSON"),
        "{message}"
    );
    for leak in ["CheckedPackageRefusal", "NoncanonicalWire", "loci", "None"] {
        assert!(!message.contains(leak), "Debug text `{leak}`: {message}");
    }
}
