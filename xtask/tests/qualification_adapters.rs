// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public compile/run/replay qualification adapters, independent of catalog counts.

#[path = "qualification_adapters/runtime_specialized_block.rs"]
mod runtime_specialized_block;

#[path = "qualification_adapters/runtime_i11_contract.rs"]
mod runtime_i11_contract;

#[path = "qualification_adapters/runtime_authority_packet.rs"]
mod runtime_authority_packet;

#[path = "qualification_adapters/runtime_query_packet.rs"]
mod runtime_query_packet;

use fsl_replay::settle::replay_result_function_json;
use std::cell::Cell;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};

use ix_trace_rs::trace;
use serde_json::{json, Value};
use tempfile::TempDir;

#[path = "../../tests/support/replay_source_documents.rs"]
mod replay_source_documents;

fn fixture_output_owner() -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        work_units: 1_000_000,
        output_bytes: 16 * 1024 * 1024,
    })
}

const COUNTER: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction digits using v(x: Int[0,9], y: Int[0,9]): Integer pure { x * 10 + y }\n";
const FALSE: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction negative using v(x: Int[0,9]): Boolean pure { x < 0 }\n";

#[test]
#[trace("FSpec-FR-322-AC-667")]
fn published_checked_package_schema_accepts_typed_induction_body() {
    let schema: Value = serde_json::from_slice(
        filament_specification::published_file("proposals/checked-package-v2/schema.json")
            .expect("published checked-package schema"),
    )
    .expect("schema JSON");
    let validator = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .with_document("urn:filament:checked-package:v2".to_owned(), schema)
        .compile(&json!({"$ref":"urn:filament:checked-package:v2#/$defs/InductionBody"}))
        .expect("induction body definition resolves in the pinned schema");
    let reference = json!({
        "term": "reference",
        "target": {"package":"pkg", "path":["F", "step"], "ordinal":0}
    });
    let body = json!({
        "term":"aggregate",
        "members":[
            {"term":"binding", "name":"property", "value":reference},
            {"term":"binding", "name":"base", "value":reference},
            {"term":"binding", "name":"step", "value":reference},
            {"term":"binding", "name":"order", "value":reference}
        ]
    });
    assert!(validator.is_valid(&body), "{body}");

    let mut reordered = body.clone();
    reordered["members"].as_array_mut().unwrap().swap(0, 1);
    assert!(!validator.is_valid(&reordered), "{reordered}");
}

fn replay_with_packages(
    request: fsl_replay::ReplayRequestWire,
    limits: fsl_replay::ReplayLimits,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages =
        fsl_model_intake::package_input_from_documents(request.documents.iter().map(Vec::as_slice))
            .expect("qualification replay package inputs admit");
    fsl_replay::replay(fsl_replay::ReplayJob::new(
        fsl_replay::decode_replay_request(request, limits),
        &packages,
        limits,
        output_owner,
    ))
}

fn replay_source_strict_refusal_parity(
    case: &str,
    wire: fsl_replay::ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    supply: fsl_replay::HandoffSupply<'_>,
    cancel: &filament_exact::Cancel,
) -> fsl_replay::ReplayRefusal {
    replay_source_strict_refusal_parity_with_code(case, wire, packages, supply, cancel, None)
}

fn replay_source_strict_refusal_parity_with_code(
    case: &str,
    wire: fsl_replay::ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    supply: fsl_replay::HandoffSupply<'_>,
    cancel: &filament_exact::Cancel,
    expected_code: Option<fsl_foundation::Code>,
) -> fsl_replay::ReplayRefusal {
    let mut source_owner = fixture_output_owner();
    let source = fsl_replay::replay(fsl_replay::ReplayJob {
        cancel: Some(cancel),
        ..fsl_replay::ReplayJob::new(
            fsl_replay::decode_replay_request(wire.clone(), fsl_replay::ReplayLimits::default()),
            packages,
            fsl_replay::ReplayLimits::default(),
            &mut source_owner,
        )
    });
    let mut strict_owner = fixture_output_owner();
    let strict = fsl_replay::replay(fsl_replay::ReplayJob {
        route: fsl_replay::ReplayRoute::CheckedPackage(supply),
        cancel: Some(cancel),
        ..fsl_replay::ReplayJob::new(
            fsl_replay::decode_replay_request_package_route(
                wire,
                fsl_replay::ReplayLimits::default(),
            ),
            packages,
            fsl_replay::ReplayLimits::default(),
            &mut strict_owner,
        )
    });
    let (source, strict) = match (source, strict) {
        (Err(source), Err(strict)) => (source, strict),
        (source, strict) => panic!(
            "{case}: expected both routes to refuse; source_ok={}, strict_ok={}",
            source.is_ok(),
            strict.is_ok()
        ),
    };
    assert_eq!(source.code(), strict.code());
    assert_eq!(source.cause(), strict.cause());
    assert_eq!(source.pointer(), strict.pointer());
    if let Some(expected_code) = expected_code {
        assert_eq!(source.code(), expected_code, "{case}: source route");
        assert_eq!(strict.code(), expected_code, "{case}: strict route");
    }
    source
}

fn replay_source_strict_success_parity(
    wire: fsl_replay::ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    supply: fsl_replay::HandoffSupply<'_>,
) {
    let mut source_owner = fixture_output_owner();
    let source = fsl_replay::replay(fsl_replay::ReplayJob::new(
        fsl_replay::decode_replay_request(wire.clone(), fsl_replay::ReplayLimits::default()),
        packages,
        fsl_replay::ReplayLimits::default(),
        &mut source_owner,
    ))
    .expect("source replay succeeds with an identical repeat");
    let mut strict_owner = fixture_output_owner();
    let strict = fsl_replay::replay(fsl_replay::ReplayJob {
        route: fsl_replay::ReplayRoute::CheckedPackage(supply),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_replay::ReplayJob::new(
            fsl_replay::decode_replay_request_package_route(
                wire,
                fsl_replay::ReplayLimits::default(),
            ),
            packages,
            fsl_replay::ReplayLimits::default(),
            &mut strict_owner,
        )
    })
    .expect("strict replay succeeds with an identical repeat");
    let source: Value = serde_json::from_str(
        &replay_result_function_json(&source, Some(&mut source_owner)).unwrap(),
    )
    .unwrap();
    let strict: Value = serde_json::from_str(
        &replay_result_function_json(&strict, Some(&mut strict_owner)).unwrap(),
    )
    .unwrap();
    assert_eq!(source, strict);
}

fn replace_invocation_artifact(wire: &mut fsl_replay::ReplayRequestWire, bytes: Vec<u8>) {
    let selected = wire.source_invocation.as_ref().unwrap();
    let entry = wire
        .byte_provision
        .iter_mut()
        .find(|(authority, identity, _)| {
            authority == &selected.authority && identity == &selected.identity
        })
        .unwrap();
    entry.2 = bytes.clone();
    wire.documents[0] = bytes;
}

fn replace_snapshot_artifact(wire: &mut fsl_replay::ReplayRequestWire, bytes: Vec<u8>) {
    let selected = wire.observation.as_ref().unwrap();
    let entry = wire
        .byte_provision
        .iter_mut()
        .find(|(authority, identity, _)| {
            authority == &selected.authority && identity == &selected.identity
        })
        .unwrap();
    entry.2 = bytes.clone();
    wire.documents[1] = bytes;
}

fn remove_invocation_artifact(wire: &mut fsl_replay::ReplayRequestWire) {
    let selected = wire.source_invocation.as_ref().unwrap();
    wire.byte_provision.retain(|(authority, identity, _)| {
        authority != &selected.authority || identity != &selected.identity
    });
    wire.documents.remove(0);
}

fn remove_snapshot_artifact(wire: &mut fsl_replay::ReplayRequestWire) {
    let selected = wire.observation.as_ref().unwrap();
    wire.byte_provision.retain(|(authority, identity, _)| {
        authority != &selected.authority || identity != &selected.identity
    });
    wire.documents.remove(1);
}

/// Encoding failure retains its original error and the observed categories.
#[test]
#[trace("FR-350-AC-30")]
fn native_outcome_assessment_retains_canonical_failure_and_categories() {
    use filament_semantic_value::catalog::Category;
    use fsl_foundation::canonical_json::CanonicalJsonError;

    let value = json!({
        "category": "unsupported",
        "items": [{"category": "unsupported"}, {"category": "incomplete"}],
        "unsafe": 9_007_199_254_740_992_u64,
    });
    let (document, root, items) = fsl_qualification::qualify::assess_native_outcome(&value);
    assert!(matches!(
        document,
        Err(CanonicalJsonError::UnsafeInteger { pointer, value })
            if pointer == "/unsafe" && value == "9007199254740992"
    ));
    assert_eq!(root, Some(Category::Unsupported));
    assert_eq!(
        items,
        vec![Some(Category::Unsupported), Some(Category::Incomplete)]
    );
}

/// Canonical JSON that is not an outcome retains the independent read error.
#[test]
#[trace("FR-350-AC-30")]
fn native_outcome_assessment_retains_reader_failure_and_unknown_category() {
    use filament_semantic_value::catalog::Category;

    let value = json!({
        "category": "unsupported",
        "items": [{"category": "unsupported"}, {"category": "unknown-category"}],
    });
    let (document, root, items) = fsl_qualification::qualify::assess_native_outcome(&value);
    assert!(matches!(
        document,
        Ok(Err(fsl_replay::OutcomeReadError::Schema(_)))
    ));
    assert_eq!(root, Some(Category::Unsupported));
    assert_eq!(items, vec![Some(Category::Unsupported), None]);
}

#[test]
#[trace("FR-350-AC-30")]
fn native_outcome_assessment_preserves_fifty_thousand_deep_oracle_on_a_bounded_stack() {
    std::thread::Builder::new()
        .name("native-outcome-deep-oracle".to_owned())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            use filament_semantic_value::catalog::Category;
            use fsl_foundation::unique_json::{self, Deep};
            use fsl_replay::{
                BackendId, Operation, OutcomeDocument, OutcomeItem, RequestIndex, TerminalRecord,
                UnavailabilityCause,
            };

            let item = OutcomeItem::from_terminal(&mut TerminalRecord::unsupported(
                RequestIndex::new(0),
                BackendId::new("fsl-en-5"),
                UnavailabilityCause::SolverAbsent,
            ));
            let document = OutcomeDocument::new(Operation::Analyze, None, Category::Unsupported)
                .with_empty_analyze_members()
                .with_items(vec![item]);
            let shallow = fsl_command::outcome_format::outcome_document_bytes(&document)
                .expect("the public analyze outcome writes");
            fsl_replay::read_outcome_document(&shallow)
                .expect("the public shallow analyze outcome is a genuine native carrier");
            let mut oracle = unique_json::read(&shallow).expect("the shallow oracle is admitted");
            let mut nested = b"[".repeat(50_000);
            nested.push(b'0');
            nested.extend_from_slice(&b"]".repeat(50_000));
            oracle["result"] = unique_json::read(&nested)
                .expect("the result is bounded by its bytes, not a nesting ceiling")
                .into_inner();
            let original = Deep::text_of(&oracle).expect("the complete oracle writes iteratively");

            let (assessed, root, items) =
                fsl_qualification::qualify::assess_native_outcome(&oracle);
            let read = assessed.expect("canonical encoding of an existing deep tree is bounded");
            assert!(
                read.is_err(),
                "the strict owner reader cannot admit this deep result"
            );
            assert!(
                read.ok().is_none(),
                "an unreadable complete outcome is unassessable"
            );
            assert_eq!(root, Some(Category::Unsupported));
            assert_eq!(items, vec![Some(Category::Unsupported)]);
            assert_eq!(
                Deep::text_of(&oracle).expect("the borrowed oracle still writes iteratively"),
                original,
                "assessment leaves the entire authored oracle unchanged"
            );
            drop(oracle);
        })
        .expect("spawn the bounded-stack native outcome control")
        .join()
        .expect("native assessment, refusal and oracle release remain stack-bounded");
}

struct Fixture {
    _temp: TempDir,
    _fspec_temp: TempDir,
    corpus: PathBuf,
    fspec: PathBuf,
    value: Value,
    expected_output: Option<Vec<u8>>,
    native_replay: Option<fsl_replay::ReplayRequestWire>,
}

fn fspec_repository() -> TempDir {
    xtask::published_fspec::directory("proposals/")
}

/// A refusal whose applicability excludes the synthetic capability subject.
fn authored_refusal(subject: &str, operation: &str) -> Value {
    json!({"id":"V1-TOOL-004-authored-refusal", "capability_id":"V1-TOOL-004", "class":"refusal", "subject":{"consumer_type":subject,"operation":operation}, "applicability":{"consumer_types":["monitor"]}, "input":{"files":[{"kind":"source","path":"inputs/unit.native"}]}, "expected":{"disposition":"refusal","code":"invalid_syntax","cause":"unexpected-token"}})
}

impl Fixture {
    fn new(subject: &str, operation: &str, source: &str, expected: Value) -> Self {
        let temp = tempfile::tempdir().unwrap();
        let corpus = temp.path().join("corpus");
        let fspec_temp = fspec_repository();
        let fspec = fspec_temp.path().to_path_buf();
        fs::create_dir_all(corpus.join("inputs")).unwrap();
        for path in [
            "proposals/conformance-corpus-v1/schema.json",
            "proposals/checked-package-v2/schema.json",
        ] {
            assert!(filament_specification::published_file(path).is_some());
        }
        fs::write(corpus.join("inputs/unit.native"), source).unwrap();
        let published = fspec.join("proposals/conformance-corpus-v1/fixtures");
        let published_corpus: Value =
            serde_json::from_slice(&fs::read(published.join("complete-v1.json")).unwrap()).unwrap();
        let formatter_refusal = published_corpus["vectors"]
            .as_array()
            .unwrap()
            .iter()
            .find(|vector| vector["id"] == "V1-TOOL-004-refusal-format-invalid-syntax")
            .expect("the pinned corpus has the formatter refusal case")
            .clone();
        for file in formatter_refusal["input"]["files"].as_array().unwrap() {
            let path = file["path"].as_str().expect("published input path");
            let from = published.join(path);
            let to = corpus.join(path);
            fs::create_dir_all(to.parent().unwrap()).unwrap();
            fs::copy(from, to).unwrap();
        }
        let mut consumer_types = vec![subject];
        if subject != "tool" {
            consumer_types.push("tool");
        }
        let mut value = json!({
            "contract_version":"filament.conformance-corpus/v2",
            "vectors":[{"id":"V1-TOOL-004-operation", "capability_id":"V1-TOOL-004", "class":"positive", "subject":{"consumer_type":subject,"operation":operation}, "applicability":{"consumer_types":[subject]}, "input":{"files":[{"kind":"source","path":"inputs/unit.native"}]}, "expected":expected}],
            "results":[], "coverage":{"primary":[{"capability_id":"V1-TOOL-004","applicability":{"consumer_types":consumer_types,"semantic_profiles":["filament.value.complete/v1"]}}],"criteria_rollups":[],"consumer_rollups":[]}
        });
        value["vectors"]
            .as_array_mut()
            .unwrap()
            .push(formatter_refusal);
        Self {
            _temp: temp,
            _fspec_temp: fspec_temp,
            corpus,
            fspec,
            value,
            expected_output: None,
            native_replay: None,
        }
    }

    fn write(&self) {
        // The formatter refusal belongs to whichever capability the test
        // relabels the executed vector to.
        let mut value = self.value.clone();
        let capability = value["vectors"][0]["capability_id"].clone();
        for vector in value["vectors"].as_array_mut().unwrap() {
            if vector["id"] == "V1-TOOL-004-refusal-format-invalid-syntax" {
                vector["capability_id"] = capability.clone();
            }
        }
        fs::write(
            self.corpus.join("complete-v1.json"),
            serde_json_canonicalizer::to_vec(&value).unwrap(),
        )
        .unwrap();
    }

    fn file(&mut self, kind: &str, path: &str, bytes: &[u8]) {
        fs::write(self.corpus.join(path), bytes).unwrap();
        self.value["vectors"][0]["input"]["files"]
            .as_array_mut()
            .unwrap()
            .push(json!({"kind":kind,"path":path}));
    }

    fn execute(&self, extra: &[&str]) -> fsl_qualification::qualification::Execution {
        self.write();
        let mut args = vec![
            OsString::from("--corpus"),
            self.corpus.clone().into_os_string(),
        ];
        args.extend(extra.iter().map(OsString::from));
        qualify(&self.fspec, args).expect("the fixture corpus is valid")
    }

    fn execute_with_host(
        &self,
        extra: &[&str],
        host: &dyn fsl_qualification::qualify::NativeAnalysis,
    ) -> fsl_qualification::qualification::Execution {
        self.write();
        let mut operands = vec![
            OsString::from("--corpus"),
            self.corpus.clone().into_os_string(),
        ];
        operands.extend(extra.iter().map(OsString::from));
        fsl_qualification::qualify::execute_with_backends_and_analysis(
            &fsl_qualification::qualify::QualifyInputs {
                cancel: None,
                fspec: self.fspec.clone(),
                operands,
                matrix: None,
                parity: None,
                parity_count: Some(8),
            },
            &jit_backends(),
            Some(host),
        )
        .expect("the fixture corpus is valid")
    }

    fn run_call(&mut self, arguments: Value, accounting: Value) {
        self.file(
            "call",
            "inputs/call.json",
            &serde_json::to_vec(
                &json!({"function":"digits", "arguments":arguments,"accounting":accounting}),
            )
            .unwrap(),
        );
    }
}

struct RejectItems<'a>(&'a Cell<usize>);

impl fsl_analyze::analyze::document::Negotiate for RejectItems<'_> {
    fn negotiate(
        &self,
        _item: &fsl_analyze::analyze::ClaimItem,
        _candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::RouteDisposition,
        Option<fsl_analyze::analyze::DispositionDiagnostic>,
    ) {
        self.0.set(self.0.get() + 1);
        (fsl_route::routing::RouteDisposition::InvalidRequest, None)
    }
}

struct MonitorHost {
    calls: Cell<usize>,
    negotiations: Cell<usize>,
}

impl fsl_qualification::qualify::NativeAnalysis for MonitorHost {
    fn classify_expected(
        &self,
        _subject: &fsl_qualification::qualification::Subject,
        _expected: &fsl_qualification::qualification::Expected,
    ) -> Option<bool> {
        Some(false)
    }

    fn analyze(
        &self,
        _path: &Path,
        _limits: fsl_command::command::RunLimits,
        _caller: &fsl_command::command::CommandLimits,
        _cancel: &fsl_replay::Cancel,
    ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
        unreachable!("the native monitor fixture selects run")
    }

    fn run_specialized(
        &self,
        path: &Path,
        limits: fsl_command::command::RunLimits,
        overrides: &fsl_command::command::RequestOverrides<'_>,
        cancel: &fsl_replay::Cancel,
    ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
        self.calls.set(self.calls.get() + 1);
        fsl_command::command::run(&fsl_command::command::RunRequest {
            limits,
            overrides: *overrides,
            providers: Vec::new(),
            options: fsl_analyze::provider::ProviderOptions::default(),
            cancel: Some(cancel),
            execution_cancel: Some(cancel),
            ..fsl_command::command::RunRequest::new(path, &RejectItems(&self.negotiations))
        })
    }
}

/// Qualification as the command runs it, with few generated parity units,
/// because these tests assert nothing about them.
fn qualify(
    fspec: &Path,
    operands: Vec<OsString>,
) -> fsl_qualification::error::Result<fsl_qualification::qualification::Execution> {
    fsl_qualification::qualify::execute_with_backends(
        &fsl_qualification::qualify::QualifyInputs {
            cancel: None,
            fspec: fspec.to_path_buf(),
            operands,
            matrix: None,
            parity: None,
            parity_count: Some(8),
        },
        &jit_backends(),
    )
}

/// The backend entry `cargo xtask qualify` supplies.
fn jit_backends() -> [fsl_qualification::BackendEntry<'static>; 1] {
    [(
        filament_eval::ExecutionBackendChoice::Jit,
        &fsl_jit::Jit,
        Some(fsl_jit::coverage()),
    )]
}

fn report(execution: &fsl_qualification::qualification::Execution) -> Value {
    serde_json::from_str(&execution.outcome.stdout).unwrap()
}

const RUN002_UNIT: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t0 = "filament.temporal.event-position.false-extension/v1";
model M = "test/counter";
function Noop using v(): Boolean pure { true }
temporal Reach using t0 over (c: M::Counter) clock "model-steps" on origin {
    eventually[0,2] holds(c.value = 2)
}
temporal Short using t0 over (c: M::Counter) clock "model-steps" on origin {
    eventually[0,1] holds(c.value = 2)
}
"#;

fn run002_violation(upper: &str, prefix_len: usize) -> Value {
    json!({
        "category":"violation","stage":"evaluate",
        "temporal":{"counterexample":{
            "fairness":[],"initial_state":null,
            "interval":{"lower":"0","upper":upper},"kind":"formula","loop":[],
            "over_binding":null,
            "prefix":(0..prefix_len).map(|index|json!({"document":{"authority":"test","identity":format!("f-{index}")}})).collect::<Vec<_>>(),
            "trace":"observed","trace_position":0
        },"kind":"violated","position":0},
        "truth":false
    })
}

/// Hand-authored from FR-643/FR-644 and the RUN002 finite trace: the first
/// two prefixes retain snapshot identities, and the third record settles the
/// bounded witness or counterexample. This value is deliberately not read
/// from the operation under test.
fn run002_expected(clause: &str) -> Value {
    let (upper, last_position, final_category, settled_truth, basis, horizon, settle_position) =
        if clause == "Reach" {
            ("2", 2, "success", true, "decisive-witness", "2", "2")
        } else {
            (
                "1",
                1,
                "violation",
                false,
                "decisive-counterexample",
                "1",
                "0",
            )
        };
    let mut events = Vec::new();
    for position in 0..=last_position {
        let is_final = position == last_position;
        let disposition = if is_final && settled_truth {
            json!({"category":"success","stage":"evaluate","temporal":{"kind":"holds"},"truth":true})
        } else {
            run002_violation(upper, position as usize + 1)
        };
        let mut event = json!({
            "format":"filament.monitor-event/1","record":position,"position":position,
            "clause":clause,"settled":is_final,"category":if is_final { final_category } else { "violation" },
            "basis":"closed-scope","disposition":disposition
        });
        if is_final {
            event["settlement"] = json!({
                "step":(position + 1).to_string(),"trigger":"decided","basis":basis,
                "horizon":horizon,"position":settle_position
            });
        }
        events.push(event);
    }
    let final_event = events.last().unwrap();
    json!({
        "format":"filament.monitor-run/1","events":events,
        "summary":{
            "format":"filament.monitor-summary/1","records":3,"refused":0,
            "clauses":[{
                "clause":clause,"settled":true,"category":final_category,
                "basis":"closed-scope","disposition":final_event["disposition"],
                "settlement":final_event["settlement"]
            }]
        }
    })
}

fn run002_fixture(clause: &str) -> Fixture {
    let expected = json!({"disposition":"value","value":run002_expected(clause)});
    let mut fixture = Fixture::new("runtime", "run", RUN002_UNIT, expected);
    fixture.value["vectors"][0]["input"]["files"] = json!([]);
    fixture.file("source", "run-002.native", RUN002_UNIT.as_bytes());
    fixture.file(
        "model",
        "run-002-model.json",
        include_bytes!("../../fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json"),
    );
    fixture.file(
        "bytes",
        "run-002-records.jsonl",
        b"{\"observation\":\"s0\"}\n{\"observation\":\"s1\"}\n{\"observation\":\"s2\"}\n",
    );
    for (index, value) in [0, 1, 2].into_iter().enumerate() {
        let snapshot = json!({
            "format":"filament.state.snapshot/v1",
            "identity":{"authority":"test","identity":format!("f-{index}")},
            "observation":"current","model":{"identity":"test/counter"},
            "anchor":{"kind":"initialization","name":"start"},
            "populations":[{"population":"ix://test/counter/counters","complete":true,
                "objects":[{"key":"c1","type":"ix://test/counter/Counter",
                    "fields":{"value":{"integer":value.to_string()}}}]}]
        });
        fixture.file(
            "input",
            &format!("run-002-s{index}.json"),
            &serde_json::to_vec(&snapshot).unwrap(),
        );
    }
    let request = json!({"format":"native-monitor/1","request":{
        "program":{"source":{"file":"run-002.native","authority":"test","identity":"counter-monitor","document":"CounterMonitor","formal_revision":1}},
        "models":[{"format":"semantic-ir/2.0.0","source":{"file":"run-002-model.json","authority":"test","identity":"counter-model","document":"CounterModel","formal_revision":1}}],
        "clauses":[{"name":clause,"over":{"reference":{"population":"ix://test/counter/counters","key":"c1"}}}],
        "trace":{"kind":"finite"},
        "observations":{"s0":"run-002-s0.json","s1":"run-002-s1.json","s2":"run-002-s2.json"},
        "records":"run-002-records.jsonl"
    }});
    fixture.file(
        "input",
        "monitor.json",
        &serde_json::to_vec(&request).unwrap(),
    );
    let files = fixture.value["vectors"][0]["input"]["files"]
        .as_array_mut()
        .unwrap();
    let request_index = files
        .iter()
        .position(|file| file["path"] == "monitor.json")
        .unwrap();
    let request_file = files.remove(request_index);
    files.insert(0, request_file);
    fixture
}

fn run002_actual(execution: &fsl_qualification::qualification::Execution) -> Value {
    execution
        .outputs
        .get("V1-TOOL-004-operation")
        .and_then(|bytes| serde_json::from_slice(bytes).ok())
        .unwrap_or_else(|| report(execution)["capabilities"][0]["vectors"][0]["actual"].clone())
}

fn add_run002_provider_item(fixture: &Fixture) {
    let path = fixture.corpus.join("monitor.json");
    let mut request: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    request["request"]["items"] = json!([{"claim":"Reach"}, {"claim":"Short"}]);
    request["request"]["documents"] = json!([
        {"file":"run-002-s0.json"},
        {"file":"run-002-s1.json"},
        {"file":"run-002-s2.json"}
    ]);
    fs::write(path, serde_json::to_vec(&request).unwrap()).unwrap();
}

#[test]
#[trace(
    "FR-350-AC-32",
    "FR-350-AC-33",
    "FR-350-AC-34",
    "FR-350-AC-35",
    "FR-350-AC-36"
)]
fn native_monitor_batch_matches_independent_complete_run002_values() {
    for (clause, category, final_position) in [("Reach", "success", 2), ("Short", "violation", 1)] {
        let fixture = run002_fixture(clause);
        let host = MonitorHost {
            calls: Cell::new(0),
            negotiations: Cell::new(0),
        };
        let execution = fixture.execute_with_host(&[], &host);
        let expected = run002_expected(clause);
        let actual_bytes = execution
            .outputs
            .get("V1-TOOL-004-operation")
            .unwrap_or_else(|| {
                panic!(
                    "complete monitor doc missing; report={} outputs={:?}",
                    report(&execution),
                    execution.outputs.keys().collect::<Vec<_>>()
                )
            });
        let actual: Value = serde_json::from_slice(actual_bytes).unwrap();
        assert_eq!(actual, expected, "{clause}");
        assert!(actual.get("result").is_none(), "{actual}");
        assert_eq!(
            actual["events"][final_position]["category"], category,
            "{actual}"
        );
        assert_eq!(
            report(&execution)["capabilities"][0]["vector_counts"]["positive"]["outcomes"]
                ["passed"],
            1,
            "{}",
            report(&execution)
        );
        assert_eq!(host.calls.get(), 1);
        assert_eq!(
            host.negotiations.get(),
            0,
            "no provider items are negotiated"
        );
    }

    let mut fixture = run002_fixture("Reach");
    for (pointer, mutation) in [
        ("/events/0/disposition/truth", json!(true)),
        (
            "/events/2/settlement/basis",
            json!("decisive-counterexample"),
        ),
        ("/events/1/position", json!(9)),
        (
            "/events/1/disposition/temporal/counterexample/prefix/0/document/identity",
            json!("mutated"),
        ),
    ] {
        *fixture.value["vectors"][0]["expected"]["value"]
            .pointer_mut(pointer)
            .expect("the authored oracle member exists") = mutation;
        let host = MonitorHost {
            calls: Cell::new(0),
            negotiations: Cell::new(0),
        };
        let execution = fixture.execute_with_host(&[], &host);
        assert_eq!(
            report(&execution)["capabilities"][0]["vector_counts"]["positive"]["outcomes"]
                ["failed"],
            1,
            "{pointer}: {}",
            report(&execution)
        );
        assert_eq!(host.calls.get(), 1, "{pointer}");
    }
}

#[test]
#[trace("FR-350-AC-34", "FR-350-AC-36")]
fn native_monitor_preflight_requires_the_listed_closure_and_one_request() {
    let mut fixture = run002_fixture("Reach");
    let original_files = fixture.value["vectors"][0]["input"]["files"].clone();
    for missing in [
        "run-002.native",
        "run-002-model.json",
        "run-002-records.jsonl",
        "run-002-s1.json",
    ] {
        fixture.value["vectors"][0]["input"]["files"] = json!(original_files
            .as_array()
            .unwrap()
            .iter()
            .filter(|file| file["path"] != missing)
            .cloned()
            .collect::<Vec<_>>());
        let host = MonitorHost {
            calls: Cell::new(0),
            negotiations: Cell::new(0),
        };
        let execution = fixture.execute_with_host(&[], &host);
        assert_eq!(
            report(&execution)["capabilities"][0]["vectors"][0]["outcome"],
            "tool-failure",
            "unlisted {missing}"
        );
        assert_eq!(
            host.calls.get(),
            0,
            "unlisted {missing} refuses before execution"
        );
    }

    fixture.value["vectors"][0]["input"]["files"] = original_files.clone();
    let request_bytes = fs::read(fixture.corpus.join("monitor.json")).unwrap();
    fixture.file("input", "monitor-copy.json", &request_bytes);
    let duplicate_host = MonitorHost {
        calls: Cell::new(0),
        negotiations: Cell::new(0),
    };
    let duplicate = fixture.execute_with_host(&[], &duplicate_host);
    assert_eq!(
        report(&duplicate)["capabilities"][0]["vector_counts"]["positive"]["outcomes"]
            ["tool-failure"],
        1
    );
    assert_eq!(
        duplicate_host.calls.get(),
        0,
        "duplicate requests do not execute"
    );

    fixture.value["vectors"][0]["input"]["files"] = original_files.clone();
    fs::write(fixture.corpus.join("monitor.json"), b"{").unwrap();
    let malformed_host = MonitorHost {
        calls: Cell::new(0),
        negotiations: Cell::new(0),
    };
    let malformed = fixture.execute_with_host(&[], &malformed_host);
    assert_eq!(
        report(&malformed)["capabilities"][0]["vector_counts"]["positive"]["outcomes"]
            ["tool-failure"],
        1
    );
    assert_eq!(
        malformed_host.calls.get(),
        0,
        "malformed request does not execute"
    );
}

#[test]
#[trace("FR-350-AC-33", "FR-350-AC-36")]
fn native_monitor_provider_items_reach_the_host_and_are_written_to_the_summary() {
    let mut fixture = run002_fixture("Reach");
    add_run002_provider_item(&fixture);
    let host = MonitorHost {
        calls: Cell::new(0),
        negotiations: Cell::new(0),
    };
    let execution = fixture.execute_with_host(&[], &host);
    let actual = run002_actual(&execution);
    assert_eq!(host.calls.get(), 1);
    assert_eq!(
        host.negotiations.get(),
        2,
        "both provider items are negotiated"
    );
    assert_eq!(actual["format"], "filament.monitor-run/1", "{actual}");
    assert_eq!(
        actual["summary"]["items"].as_array().unwrap().len(),
        2,
        "{actual}"
    );
    for (index, item) in actual["summary"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
    {
        assert_eq!(item["request_index"], index, "{actual}");
        assert!(item["record"].is_object(), "{actual}");
    }
    assert!(actual["summary"]["registry"].is_array(), "{actual}");

    // This branch exercises only the comparator's provider-summary member;
    // the independent no-items RUN002 oracle is asserted above.
    fixture.value["vectors"][0]["expected"]["value"] = actual.clone();
    let matched_host = MonitorHost {
        calls: Cell::new(0),
        negotiations: Cell::new(0),
    };
    let matched = fixture.execute_with_host(&[], &matched_host);
    assert_eq!(
        report(&matched)["capabilities"][0]["vector_counts"]["positive"]["outcomes"]["passed"],
        1,
        "{}",
        report(&matched)
    );

    let mut changed_item = actual;
    changed_item["summary"]["items"][1]["record"]["diagnostic"]["cause"] =
        json!("mutated-summary-item");
    fixture.value["vectors"][0]["expected"]["value"] = changed_item;
    let changed_host = MonitorHost {
        calls: Cell::new(0),
        negotiations: Cell::new(0),
    };
    let changed = fixture.execute_with_host(&[], &changed_host);
    assert_eq!(
        report(&changed)["capabilities"][0]["vector_counts"]["positive"]["outcomes"]["failed"],
        1,
        "{}",
        report(&changed)
    );
}

#[test]
#[trace("FR-352-AC-1", "FR-352-AC-2", "FR-352-AC-3", "FR-351-AC-1")]
fn coverage_report_counts_executed_capabilities_and_orders_failure_details() {
    let expected = json!({"disposition":"value","value":{"kind":"completed","value":{"type":"integer","value":"12"}}});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, expected);
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({}),
    );
    let capability = fixture.value["coverage"]["primary"][0].clone();
    let vector = fixture.value["vectors"][0].clone();
    fixture.value["coverage"]["primary"] = Value::Array(
        ["CAP-D", "CAP-C", "CAP-B", "CAP-A"]
            .into_iter()
            .map(|id| {
                let mut row = capability.clone();
                row["capability_id"] = json!(id);
                row
            })
            .collect::<Vec<_>>(),
    );
    let mut vectors = Vec::new();
    let refusal = fixture.value["vectors"][1].clone();
    let mut refusal_capabilities = std::collections::BTreeSet::new();
    for (id, capability, value) in [
        ("z-failed", "CAP-B", "99"),
        ("c-passed", "CAP-C", "12"),
        ("a-failed", "CAP-B", "21"),
        ("b-passed", "CAP-A", "12"),
        ("a-passed", "CAP-A", "12"),
    ] {
        let mut row = vector.clone();
        row["id"] = json!(id);
        row["capability_id"] = json!(capability);
        row["expected"]["value"]["value"]["value"] = json!(value);
        vectors.push(row);
        if refusal_capabilities.insert(capability) {
            let mut refusal = refusal.clone();
            refusal["id"] = json!(format!("{capability}-refusal"));
            refusal["capability_id"] = json!(capability);
            vectors.push(refusal);
        }
    }
    // Each covered capability authors the refusal vector it requires, which
    // no subject selects (FSpec-FR-311-AC-5, FR-350-AC-48).
    for capability in ["CAP-A", "CAP-B", "CAP-C"] {
        let mut refusal = authored_refusal("runtime", "run");
        refusal["id"] = json!(format!("{capability}-authored-refusal"));
        refusal["capability_id"] = json!(capability);
        vectors.push(refusal);
    }
    fixture.value["vectors"] = json!(vectors);
    let first = fixture.execute(&[]);
    assert_eq!(first.outcome.code, 1, "{}", first.outcome.stdout);
    let actual = report(&first);
    assert_eq!(
        actual["counts"],
        json!({"passed":2,"failed":1,"tool-failure":0,"unsupported":0,"incomplete":0,"uncovered":1}),
        "CAP-A report: {:?}",
        actual["capabilities"][0]
    );
    assert_eq!(
        actual["coverage"],
        json!({"passed":2,"in_scope":4,"percent":50.0})
    );
    assert_eq!(actual["scope"], json!(["CAP-A", "CAP-B", "CAP-C", "CAP-D"]));
    let capabilities = actual["capabilities"].as_array().unwrap();
    assert_eq!(
        capabilities
            .iter()
            .map(|row| row["capability_id"].clone())
            .collect::<Vec<_>>(),
        json!(["CAP-A", "CAP-B", "CAP-C", "CAP-D"])
            .as_array()
            .unwrap()
            .clone()
    );
    assert!(capabilities[0].get("vectors").is_none());
    assert!(capabilities[2].get("vectors").is_none());
    assert_eq!(capabilities[3]["outcome"], "uncovered");
    let failed = &capabilities[1];
    assert_eq!(failed["outcome"], "failed");
    assert_eq!(failed["vectors"][0]["id"], "a-failed");
    assert_eq!(failed["vectors"][1]["id"], "z-failed");
    for (row, expected) in failed["vectors"]
        .as_array()
        .unwrap()
        .iter()
        .zip(["21", "99"])
    {
        assert_eq!(row["outcome"], "failed");
        assert_eq!(row["expected"]["value"]["value"]["value"], expected);
        assert_eq!(row["actual"]["value"]["value"], "12");
    }
    let second = fixture.execute(&[]);
    assert_eq!(first.outcome.stdout, second.outcome.stdout);
    let text = fixture.execute(&["--text"]);
    assert_eq!(text.outcome.code, 1);
    assert!(
        text.outcome.stdout.contains("coverage: 2/4 (50%)"),
        "{}",
        text.outcome.stdout
    );
    assert!(text.outcome.stdout.contains(
        "counts: passed=2 failed=1 tool-failure=0 unsupported=0 incomplete=0 uncovered=1"
    ));
    assert_eq!(actual["fsl_version"], filament_spec_language::VERSION);
}

#[test]
#[trace("FR-351-AC-2", "FR-351-AC-4", "FR-352-AC-5")]
fn coverage_report_scope_excludes_inapplicable_rows_and_deduplicates_selection() {
    let expected = json!({"disposition":"value","value":{"kind":"completed","value":{"type":"integer","value":"12"}}});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, expected);
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({}),
    );
    let capability = fixture.value["coverage"]["primary"][0].clone();
    let mut monitor = capability.clone();
    monitor["capability_id"] = json!("CAP-MONITOR");
    monitor["applicability"]["consumer_types"] = json!(["monitor"]);
    let mut unknown_profile = capability;
    unknown_profile["capability_id"] = json!("CAP-PROFILE");
    unknown_profile["applicability"]["consumer_types"] = json!(["language"]);
    unknown_profile["applicability"]["semantic_profiles"] = json!(["filament.profile.absent/v1"]);
    fixture.value["coverage"]["primary"]
        .as_array_mut()
        .unwrap()
        .extend([unknown_profile, monitor]);
    let default = fixture.execute(&[]);
    assert_eq!(report(&default)["scope"], json!(["V1-TOOL-004"]));
    let selected = fixture.execute(&["--capability", "V1-TOOL-004"]);
    let repeated = fixture.execute(&["--capability", "V1-TOOL-004", "--capability", "V1-TOOL-004"]);
    assert_eq!(selected.outcome.stdout, repeated.outcome.stdout);
    assert_eq!(selected.outputs, repeated.outputs);
    assert_eq!(selected.outputs.len(), 1);
    let monitor = fixture.execute(&["--capability", "CAP-MONITOR"]);
    assert_eq!(monitor.outcome.code, 1);
    assert!(monitor.outputs.is_empty());
    assert_eq!(report(&monitor)["scope"], json!(["CAP-MONITOR"]));
    assert_eq!(report(&monitor)["capabilities"][0]["outcome"], "uncovered");
    let counts = report(&monitor)["capabilities"][0]["vector_counts"].clone();
    assert_eq!(counts.as_object().unwrap().len(), 7);
    for class in counts.as_object().unwrap().values() {
        assert_eq!(class["selected"], 0);
        assert_eq!(class["executed"], 0);
        assert_eq!(class["unexecuted"], 0);
        assert!(class["outcomes"]
            .as_object()
            .unwrap()
            .values()
            .all(|count| count == 0));
    }
}

fn selected_class_counts(
    selected: usize,
    executed: usize,
    unexecuted: usize,
    outcomes: [usize; 5],
) -> Value {
    json!({
        "selected": selected, "executed": executed, "unexecuted": unexecuted,
        "outcomes": {"passed": outcomes[0], "failed": outcomes[1],
            "unsupported": outcomes[2], "incomplete": outcomes[3], "tool-failure": outcomes[4]}
    })
}

#[test]
#[trace("FR-352-AC-4", "FR-352-AC-5", "FR-352-AC-2")]
fn coverage_report_class_counts_keep_each_actual_settlement_and_authored_class() {
    let expected = json!({"disposition":"value","value":{"kind":"completed","value":{"type":"integer","value":"12"}}});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, expected);
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({}),
    );
    fixture.value["coverage"]["primary"][0]["applicability"]["consumer_types"] =
        json!(["runtime", "language"]);
    fs::write(fixture.corpus.join("inputs/zero.json"), br#"{"function":"digits","arguments":[{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}],"accounting":{"work_units":"0"}}"#).unwrap();
    let unsupported_source = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nprofile t = \"filament.temporal.event-position.false-extension/v1\";\nrecord Reading { level: Int[0,9]; }\ntemporal Watch using t over (r: Reading) clock \"events\" on origin { eventually holds(r.level = 2) }\n";
    fs::write(
        fixture.corpus.join("inputs/unsupported.native"),
        unsupported_source,
    )
    .unwrap();
    let mut passed = fixture.value["vectors"][0].clone();
    passed["id"] = json!("positive-pass");
    let mut failed = passed.clone();
    failed["id"] = json!("positive-fail");
    failed["expected"]["value"]["value"]["value"] = json!("99");
    let mut incomplete = passed.clone();
    incomplete["id"] = json!("positive-limit");
    incomplete["input"]["files"][1]["path"] = json!("inputs/zero.json");
    let mut refusal = passed.clone();
    refusal["id"] = json!("refusal-pass");
    refusal["class"] = json!("refusal");
    refusal["subject"] = json!({"consumer_type":"language", "operation":"compile"});
    refusal["applicability"]["consumer_types"] = json!(["language"]);
    refusal["input"]["files"] = json!([{"kind":"source", "path":"inputs/unsupported.native"}]);
    refusal["expected"] =
        json!({"disposition":"refusal", "code":"unsupported_construct", "cause":"expression-form"});
    let mut unsupported = refusal.clone();
    unsupported["id"] = json!("refusal-unsupported");
    unsupported["expected"] =
        json!({"disposition":"refusal", "code":"ill_typed", "cause":"type-mismatch"});
    let mut unreadable = passed.clone();
    unreadable["id"] = json!("refusal-unreadable");
    unreadable["class"] = json!("refusal");
    unreadable["input"]["files"][0]["path"] = json!("inputs/absent.native");
    fixture.value["vectors"] =
        json!([passed, failed, incomplete, refusal, unsupported, unreadable]);
    let execution = fixture.execute(&[]);
    assert_eq!(execution.outcome.code, 1);
    let actual = report(&execution);
    let capability = &actual["capabilities"][0];
    assert_eq!(capability["outcome"], "failed");
    assert_eq!(
        actual["coverage"],
        json!({"passed":0, "in_scope":1, "percent":0.0})
    );
    let counts = &capability["vector_counts"];
    assert_eq!(counts.as_object().unwrap().len(), 7);
    assert_eq!(
        counts["positive"],
        selected_class_counts(3, 2, 1, [1, 1, 0, 1, 0])
    );
    assert_eq!(
        counts["refusal"],
        selected_class_counts(3, 2, 1, [1, 0, 1, 0, 1])
    );
    for class in [
        "lower-boundary",
        "upper-boundary",
        "just-outside",
        "incomplete",
        "metamorphic",
    ] {
        assert_eq!(
            counts[class],
            selected_class_counts(0, 0, 0, [0; 5]),
            "{class}"
        );
    }
    let details = capability["vectors"].as_array().unwrap();
    assert_eq!(
        details
            .iter()
            .map(|row| (
                row["id"].as_str().unwrap(),
                row["outcome"].as_str().unwrap()
            ))
            .collect::<Vec<_>>(),
        vec![
            ("positive-fail", "failed"),
            ("positive-limit", "incomplete"),
            ("refusal-unreadable", "tool-failure"),
            ("refusal-unsupported", "unsupported")
        ]
    );
    assert_eq!(details[3]["actual"]["code"], "unsupported_construct");
    let text = fixture.execute(&["--text"]);
    assert!(text.outcome.stdout.contains("class positive: selected=3 executed=2 unexecuted=1 passed=1 failed=1 unsupported=0 incomplete=1 tool-failure=0"), "{}", text.outcome.stdout);
    assert!(text.outcome.stdout.contains("class refusal: selected=3 executed=2 unexecuted=1 passed=1 failed=0 unsupported=1 incomplete=0 tool-failure=1"));
    fixture.value["results"] = json!([{"subject":{"consumer_type":"runtime", "operation":"run"}, "run_id":"planted", "vector_id":"positive-limit", "outcome":"passed", "artifacts":[]}]);
    assert_eq!(
        report(&fixture.execute(&[]))["capabilities"][0]["vector_counts"],
        *counts
    );
}

#[test]
#[trace("FR-352-AC-6", "FR-350-AC-3")]
fn coverage_report_class_counts_distinguish_expected_limits_from_unexecuted_values() {
    // FR-090-AC-1 stops at the root function.call charge: zero consumed,
    // next charge one. FR-277-AC-3 and FR-286 retain its typed limit result;
    // this operation does not project that incomplete arm as a diagnostic.
    let limit = json!({"disposition":"value", "value":{"kind":"incomplete", "limit":{
        "kind":"work_units", "bound":"0", "counter":"1", "field":"work_units", "setting":"accounting.work_units"
    }}});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, limit);
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({"work_units":"0"}),
    );
    fixture.value["vectors"][0]["id"] = json!("expected-limit");
    fixture.value["vectors"][0]["class"] = json!("lower-boundary");
    let mut unexpected = fixture.value["vectors"][0].clone();
    unexpected["id"] = json!("unexpected-limit");
    unexpected["class"] = json!("positive");
    unexpected["expected"] = json!({"disposition":"value", "value":{"kind":"completed", "value":{"type":"integer", "value":"12"}}});
    let mut missing = unexpected.clone();
    missing["id"] = json!("unreadable-boundary");
    missing["class"] = json!("upper-boundary");
    missing["input"]["files"][0]["path"] = json!("inputs/absent.native");
    fixture.value["vectors"]
        .as_array_mut()
        .unwrap()
        .extend([unexpected, missing]);
    let actual = report(&fixture.execute(&[]));
    let counts = &actual["capabilities"][0]["vector_counts"];
    assert_eq!(
        counts["lower-boundary"],
        selected_class_counts(1, 1, 0, [1, 0, 0, 0, 0])
    );
    assert_eq!(
        counts["positive"],
        selected_class_counts(1, 0, 1, [0, 0, 0, 1, 0])
    );
    assert_eq!(
        counts["upper-boundary"],
        selected_class_counts(1, 0, 1, [0, 0, 0, 0, 1])
    );
    // The fixture's formatter refusal vector (FR-350-AC-48) is selected and passes.
    assert_eq!(
        counts["refusal"],
        selected_class_counts(1, 1, 0, [1, 0, 0, 0, 0])
    );
    for class in counts.as_object().unwrap().values() {
        let sum: u64 = class["outcomes"]
            .as_object()
            .unwrap()
            .values()
            .map(|value| value.as_u64().unwrap())
            .sum();
        assert_eq!(class["selected"], sum);
        assert_eq!(
            sum,
            class["executed"].as_u64().unwrap() + class["unexecuted"].as_u64().unwrap()
        );
    }
}

#[test]
#[trace("TC-875", "FR-350-AC-1", "FR-350-AC-8", "FR-350-AC-5")]
fn runtime_vectors_bind_positional_values_and_retain_real_outcome_bytes() {
    let expected = json!({"disposition":"value","value":{"kind":"completed","value":{"type":"integer","value":"12"}}});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, expected);
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({}),
    );
    let first = fixture.execute(&[]);
    assert_eq!(first.outcome.code, 0, "{}", first.outcome.stdout);
    let document: Value = serde_json::from_slice(&first.outputs["V1-TOOL-004-operation"]).unwrap();
    assert_eq!(document["result"]["value"]["value"], "12");
    assert_eq!(document["category"], "success");
    let second = fixture.execute(&[]);
    assert_eq!(first.outputs, second.outputs);
    assert_eq!(first.outcome.stdout, second.outcome.stdout);
    assert!(
        report(&first).get("outputs").is_none(),
        "operation bytes are not an invented FR-352 member"
    );

    fixture.value["vectors"][0]["expected"]["value"]["value"]["value"] = json!("21");
    let wrong = fixture.execute(&[]);
    assert_eq!(wrong.outcome.code, 1);
    assert_eq!(
        report(&wrong)["capabilities"][0]["vectors"][0]["actual"]["value"]["value"],
        "12"
    );
    assert!(
        wrong.outputs.is_empty(),
        "failed vectors have no passed output"
    );
}

/// FR-353-AC-2: a recorded `results` entry is only checked for its vector
/// reference. A planted `passed` entry for a vector that really fails does
/// not qualify it, and a capability with no vectors stays `uncovered`
/// whatever the corpus records: both runs are `not-qualified`, exit 1.
#[test]
#[trace("TC-880", "FR-353-AC-2")]
fn a_recorded_passing_result_does_not_qualify_a_failing_or_uncovered_capability() {
    let wrong = json!({"disposition":"value","value":{"kind":"completed","value":{"type":"integer","value":"99"}}});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, wrong);
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({}),
    );
    fixture.value["results"] = json!([{
        "subject": {"consumer_type": "runtime", "operation": "run"},
        "run_id": "self-attested",
        "vector_id": "V1-TOOL-004-operation",
        "outcome": "passed",
        "artifacts": ["inputs/unit.native"]
    }]);
    let failed = fixture.execute(&[]);
    assert_eq!(failed.outcome.code, 1, "{}", failed.outcome.stdout);
    let failed = report(&failed);
    assert_eq!(failed["verdict"], "not-qualified");
    assert_eq!(failed["capabilities"][0]["outcome"], "failed", "{failed}");

    // The same planted entry on a corpus whose second capability has no
    // vector: that capability is `uncovered`.
    let right = json!({"disposition":"value","value":{"kind":"completed","value":{"type":"integer","value":"12"}}});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, right);
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({}),
    );
    let mut second = fixture.value["coverage"]["primary"][0].clone();
    second["capability_id"] = json!("V1-TOOL-005");
    fixture.value["coverage"]["primary"]
        .as_array_mut()
        .unwrap()
        .push(second);
    fixture.value["results"] = json!([{
        "subject": {"consumer_type": "runtime", "operation": "run"},
        "run_id": "self-attested",
        "vector_id": "V1-TOOL-004-operation",
        "outcome": "passed",
        "artifacts": ["inputs/unit.native"]
    }]);
    let uncovered = fixture.execute(&[]);
    assert_eq!(uncovered.outcome.code, 1, "{}", uncovered.outcome.stdout);
    let uncovered = report(&uncovered);
    assert_eq!(uncovered["verdict"], "not-qualified");
    assert_eq!(uncovered["counts"]["uncovered"], 1, "{uncovered}");
}

#[test]
#[trace("TC-875", "FR-350-AC-3", "FR-350-AC-5")]
fn runtime_limits_remain_incomplete_and_are_fresh_for_siblings() {
    let expected = json!({"disposition":"value","value":{"kind":"completed","value":{"type":"integer","value":"12"}}});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, expected);
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({"work_units":"0"}),
    );
    let incomplete = fixture.execute(&[]);
    let actual = report(&incomplete);
    assert_eq!(
        actual["capabilities"][0]["outcome"], "incomplete",
        "{actual}"
    );
    let limit = &actual["capabilities"][0]["vectors"][0]["actual"]["limit"];
    assert!(
        limit.is_object(),
        "the public incomplete payload survives: {actual}"
    );
    let raised = fixture.execute(&["--limit", "accounting.work_units=100"]);
    assert_eq!(raised.outcome.code, 0, "{}", raised.outcome.stdout);
}

#[test]
#[trace("TC-875", "FR-350-AC-19")]
fn compiler_vectors_admit_the_actual_model_documents() {
    let source = include_str!("../../tests/fixtures/spine-model.native");
    let model = include_bytes!("../../tests/fixtures/spine-model.semantic-ir.json");
    let expected = fsl_replay::compile_package(fsl_replay::CompileRequest::new(
        fsl_replay::CompileUnit {
            source: fsl_foundation::SourceIdentity::new("agent-ix", "inputs/unit.native"),
            package_name: "qualification".into(),
            path: "inputs/unit.native",
            bytes: source.as_bytes(),
        },
        &fsl_model_intake::package_input([model.as_slice()]).expect("fixture model packages admit"),
        &fsl_replay::DependencyInput::default(),
        fsl_replay::StageLimits::default(),
        fsl_replay::ReplayLimits::default(),
    ))
    .expect("real model-backed compiler fixture");
    let mut fixture = Fixture::new(
        "language",
        "compile",
        source,
        json!({"disposition":"value","value":serde_json::from_slice::<Value>(expected.package().bytes()).unwrap()}),
    );
    fixture.file("model", "inputs/model.json", model);
    let admitted = fixture.execute(&[]);
    assert_eq!(admitted.outcome.code, 0, "{}", admitted.outcome.stdout);
    assert_eq!(
        admitted.outputs["V1-TOOL-004-operation"],
        expected.package().bytes()
    );
    fixture.value["vectors"][0]["input"]["files"]
        .as_array_mut()
        .unwrap()
        .retain(|file| file["kind"] != "model");
    let absent = fixture.execute(&[]);
    let result = report(&absent);
    assert_eq!(absent.outcome.code, 1);
    assert_eq!(
        result["capabilities"][0]["vectors"][0]["actual"]["code"], "missing_import",
        "{result}"
    );
}

/// FR-350-AC-2 (TC-875): a real dimension mismatch is distinct from a type
/// mismatch at the public compile boundary.
#[test]
#[trace("TC-875", "FR-350-AC-2")]
fn compiler_refusal_vectors_distinguish_unit_mismatch_from_type_mismatch() {
    let source = include_str!("../../fsl-conformance/cases/service-claim.native")
        .replace(
            "reward duration on Server::attempt = d;",
            "dimension Time; unit ms : Time = rational(1,1);\n\
             dimension Length; unit m : Length = rational(1,1);\n\
             reward duration on Server::attempt = d;\n\
             reward latency on Server::attempt = 1 ms;",
        )
        .replace(
            "quantile 0.95 of (accumulate duration from holds(s.phase = 1) until holds(s.phase = 2) within 10) <= 2",
            "quantile 0.95 of (accumulate latency from holds(s.phase = 1) until holds(s.phase = 2) within 10) <= 5 m",
        );
    let expected = json!({
        "disposition": "refusal",
        "code": "ill_typed",
        "cause": "unit-mismatch"
    });
    let mut fixture = Fixture::new("language", "compile", &source, expected);
    fixture.file(
        "model",
        "inputs/model.json",
        include_bytes!("../../fsl-conformance/cases/service-package.json"),
    );
    fixture.value["vectors"][0]["class"] = json!("refusal");
    // The capability also requires a positive vector (FSpec-FR-311-AC-5); the
    // test authors one that no subject selects.
    let mut positive = fixture.value["vectors"][0].clone();
    positive["id"] = json!("V1-TOOL-004-authored-positive");
    positive["class"] = json!("positive");
    positive["expected"] = json!({"disposition":"value", "value":null});
    positive["applicability"] = json!({"consumer_types":["monitor"]});
    fixture.value["vectors"]
        .as_array_mut()
        .unwrap()
        .push(positive);

    let passed = fixture.execute(&[]);
    let result = report(&passed);
    assert_eq!(passed.outcome.code, 0, "{}", passed.outcome.stdout);
    assert_eq!(result["capabilities"][0]["outcome"], "passed", "{result}");
    assert_eq!(result["counts"]["passed"], 1, "{result}");

    fixture.value["vectors"][0]["expected"]["cause"] = json!("type-mismatch");
    let mismatch = report(&fixture.execute(&[]));
    let vector = &mismatch["capabilities"][0]["vectors"][0];
    assert_eq!(vector["outcome"], "failed");
    assert_eq!(vector["expected"]["code"], "ill_typed");
    assert_eq!(vector["expected"]["cause"], "type-mismatch");
    assert_eq!(vector["actual"]["code"], "ill_typed");
    assert_eq!(vector["actual"]["cause"], "unit-mismatch");

    let admitted = source.replace("<= 5 m", "<= 5 ms");
    fs::write(fixture.corpus.join("inputs/unit.native"), admitted).unwrap();
    fixture.value["vectors"][0]["expected"]["cause"] = json!("unit-mismatch");
    let false_refusal = report(&fixture.execute(&[]));
    let vector = &false_refusal["capabilities"][0]["vectors"][0];
    assert_eq!(vector["outcome"], "failed");
    assert_eq!(vector["expected"]["disposition"], "refusal");
    assert!(
        vector["actual"].is_object(),
        "successful compile is retained"
    );
    assert!(vector["actual"]["code"].is_null(), "{vector}");
}

#[test]
#[trace("TC-875", "FR-350-AC-8")]
fn malformed_calls_and_excess_arguments_are_corpus_failures() {
    let mut fixture = Fixture::new(
        "runtime",
        "run",
        COUNTER,
        json!({"disposition":"value","value":null}),
    );
    fixture.run_call(json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"},{"kind":"integer","decimal":"3"}]), json!({}));
    let excess = fixture.execute(&[]);
    let actual = report(&excess);
    assert_eq!(
        actual["capabilities"][0]["outcome"], "tool-failure",
        "{actual}"
    );
    assert_eq!(
        actual["capabilities"][0]["vectors"][0]["actual"]["pointer"],
        "/arguments/2"
    );
    fs::write(
        fixture.corpus.join("inputs/call.json"),
        br#"{"function":"digits","arguments":[],"accounting":{},"unknown":0}"#,
    )
    .unwrap();
    let malformed = fixture.execute(&[]);
    assert_eq!(
        report(&malformed)["capabilities"][0]["vectors"][0]["actual"]["cause"],
        "corpus-decode"
    );
}

fn replay_fixture() -> Fixture {
    replay_fixture_source(FALSE)
}

fn replay_fixture_source(source: &str) -> Fixture {
    let selected = fsl_replay::call_site(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "inputs/unit.native"),
        fsl_replay::CallSiteUnit::new("qualification", "inputs/unit.native", source.as_bytes()),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &fsl_replay::DependencyInput::default(),
        &fsl_replay::RequestClocks::default(),
        &fsl_replay::QualifiedName::new(vec![fsl_replay::Identifier::new("negative").unwrap()])
            .unwrap(),
    )
    .unwrap();
    let native_request = fsl_replay::ReplayRequestWire {
        certificate: None,
        package: fsl_replay::ReplayPackage::read(
            &selected.package,
            fsl_replay::ReplayLimits::default().input_bytes,
        )
        .unwrap(),
        profile_selections: Vec::new(),
        dependencies: Vec::new(),
        replay_target: fsl_replay::RequestTargetWire::function(
            fsl_replay::QualifiedName::new(vec![fsl_replay::Identifier::new("negative").unwrap()])
                .unwrap(),
            selected.site.declaration.clone(),
        ),
        source: fsl_replay::ReplaySource::Input(vec![fsl_replay::CanonicalAssignment {
            parameter: selected.site.parameters[0].1.clone(),
            value: fsl_replay::WitnessValue::Integer(1),
        }]),
        invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "commits".to_owned(),
            revision: "a1".to_owned(),
        }),
        observation: Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "ix://test/observation".to_owned(),
        }),
        source_invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "commits".to_owned(),
            revision: "a1".to_owned(),
        }),
        obligation_identity: selected.site.obligation_identity().clone(),
        backend: "fixture".to_owned(),
        state_environment: fsl_replay::StateEnvironment::new(Vec::new()),
        accounting_limits: fsl_replay::AccountingLimits::default().0,
        stage_limits: Default::default(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![(
            "agent-ix".to_owned(),
            "inputs/unit.native".to_owned(),
            source.as_bytes().to_vec(),
        )],
        documents: Vec::new(),
    };
    replay_fixture_request(source, native_request)
}

fn kernel_replay_fixture_source(source: &str) -> Fixture {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    use fsl_replay::spine;

    let identity = fsl_foundation::SourceIdentity::new("agent-ix", "inputs/unit.native");
    let limits = fsl_replay::CallerLimits::default();
    let cancel = filament_exact::Cancel::new();
    let parsed = spine::parse_with_context(
        &spine::ParseRequest {
            source: &identity,
            path: "inputs/unit.native",
            bytes: source.as_bytes(),
        },
        limits.spine.source,
        &cancel,
        &qsl3309_parser_context,
    )
    .expect("the undefined function parses")
    .into_value();
    let models = spine::select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::default(),
        limits.spine.model,
        &cancel,
    )
    .expect("the function has no model imports")
    .into_value();
    let checked = spine::check(
        fsl_replay::spine::CheckSubject {
            parsed: &parsed,
            execution_points: Some(&spine::StateClauseExecutionPoints::default()),
        },
        fsl_replay::spine::UnitCheckOptions {
            check_mode: Some(filament_semantic_value::checking::CheckMode::Kernel),
            ..fsl_replay::spine::UnitCheckOptions::new(
                "qualification".to_owned(),
                &models,
                &fsl_replay::DependencyInput::default(),
                limits.spine,
                &cancel,
            )
        },
    )
    .expect("the function body checks under Kernel")
    .into_value();
    let emitted = spine::package(&checked, spine::PackageEmissionLimits::default(), &cancel)
        .expect("the Kernel-checked function packages")
        .into_value();
    let graph = checked.package().checker_record();
    let function = graph
        .checked()
        .functions()
        .callable("negative")
        .expect("the declared function");
    let parameter = graph
        .semantic_graph()
        .node(function.identity().clone())
        .and_then(|node| node.function_parameters())
        .expect("the checked function parameters")[0]
        .clone();
    let declaration = fsl_replay::OccurrenceKey::new(
        function.identity().clone(),
        fsl_replay::Origin::new(fsl_replay::Role::new("declaration"), 0),
    );
    let source_invocation = filament_semantic_value::value_path::InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "commits".to_owned(),
        revision: "a1".to_owned(),
    };
    let invocation = source_invocation.clone();
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "ix://test/observation".to_owned(),
    };
    let source_documents =
        replay_source_documents::function_source_documents(&source_invocation, &observation);
    let native_request = fsl_replay::PluginReplayContext::new(
        &checked,
        &emitted,
        &models,
        limits,
        fsl_replay::PluginReplayInvocation::new(
            source_invocation,
            invocation,
            observation,
            source_documents,
        ),
    )
    .request(
        &declaration,
        &[],
        &fsl_foundation::BackendId::new("fixture"),
        vec![fsl_replay::CanonicalAssignment {
            parameter,
            value: fsl_replay::WitnessValue::Integer(1),
        }],
    )
    .expect("the actual function declaration issues its replay request");
    replay_fixture_request(source, native_request)
}

fn replay_fixture_request(source: &str, native_request: fsl_replay::ReplayRequestWire) -> Fixture {
    let mut native_request = native_request;
    native_request.observation = Some(filament_semantic_value::value_path::ObservationIdentity {
        authority: "agent-ix".to_owned(),
        identity: "inputs/observation.native".to_owned(),
    });
    let mut fixture = Fixture::new(
        "runtime",
        "replay",
        source,
        json!({"disposition":"value","value":null}),
    );
    let graph = fsl_replay::WireGraph::read_package_bytes(native_request.package.bytes()).unwrap();
    let node = |key| graph.wire_value(key).unwrap();
    let declaration = native_request
        .replay_target
        .occurrence_key
        .as_ref()
        .unwrap();
    let fsl_replay::ReplaySource::Input(assignments) = &native_request.source else {
        panic!("the fixture starts with input assignments");
    };
    let limits = fsl_replay::AccountingLimits::default()
        .bounds()
        .into_iter()
        .map(|(setting, bound)| {
            (
                setting
                    .name()
                    .strip_prefix("accounting.")
                    .unwrap()
                    .to_owned(),
                json!(bound.to_string()),
            )
        })
        .collect::<serde_json::Map<_, _>>();
    let stage_limits = native_request
        .stage_limits
        .iter()
        .map(|(setting, bound)| (setting.clone(), json!(bound.to_string())))
        .collect::<serde_json::Map<_, _>>();
    let obligation = &native_request.obligation_identity;
    let invocation = native_request
        .invocation
        .as_ref()
        .expect("the function request selects an invocation")
        .clone();
    let source_invocation = native_request
        .source_invocation
        .as_ref()
        .expect("the input source independently selects the same invocation")
        .clone();
    let observation = native_request
        .observation
        .as_ref()
        .expect("the function request selects its observation identity")
        .clone();
    let invocation_bytes = serde_json::to_vec(&json!({
        "format":"filament.state.invocation/v1",
        "identity":{"authority":source_invocation.authority,"identity":source_invocation.identity},
        "context":"fixture","operation":"negative","self":null,
        "pre":{"identity":{"authority":observation.authority,"identity":observation.identity}}
    })).unwrap();
    let snapshot_bytes = serde_json::to_vec(&json!({
        "format":"filament.state.snapshot/v1",
        "identity":{"authority":observation.authority,"identity":observation.identity},
        "observation":"pre","populations":[]
    }))
    .unwrap();
    let request = json!({
        "package":serde_json::from_slice::<Value>(native_request.package.bytes()).unwrap(),"profile_selections":[],"dependencies":[],
        "replay_target":{"members":{"function":"negative"},"arguments":false,"occurrence_key":{"node_id":node(declaration.node()),"role":declaration.origin().role().as_str(),"ordinal":declaration.origin().ordinal().to_string()},"over":null},
        "invocation":{"authority":invocation.authority,"identity":invocation.identity,"revision_namespace":invocation.revision_namespace,"revision":invocation.revision},
        "observation":{"authority":observation.authority,"identity":observation.identity},
        "source":{"kind":"input","invocation":{"authority":source_invocation.authority,"identity":source_invocation.identity,"revision_namespace":source_invocation.revision_namespace,"revision":source_invocation.revision},"assignments":[{"parameter":node(&assignments[0].parameter),"value":{"kind":"integer","decimal":"1"}}]},"obligation_identity":{"node_id":node(obligation.node()),"model":obligation.model().map(|model|model.as_str()),"ordinal":obligation.ordinal()},"backend":"fixture", "state_environment":[],"accounting_limits":limits,"stage_limits":stage_limits,"supplied_limits":null,"object_environment":null,"declared_domains":[],"byte_provision":[{"authority":"agent-ix","identity":"inputs/unit.native","bytes_path":"inputs/bytes.native"},{"authority":source_invocation.authority,"identity":source_invocation.identity,"bytes_path":"inputs/invocation.native"},{"authority":observation.authority,"identity":observation.identity,"bytes_path":"inputs/observation.native"}]
    });
    native_request.byte_provision.push((
        source_invocation.authority.clone(),
        source_invocation.identity.clone(),
        invocation_bytes.clone(),
    ));
    native_request.byte_provision.push((
        observation.authority.clone(),
        observation.identity.clone(),
        snapshot_bytes.clone(),
    ));
    native_request.documents = vec![invocation_bytes.clone(), snapshot_bytes.clone()];
    assert_eq!(
        native_request.observation.as_ref().map(|observation| (
            observation.authority.as_str(),
            observation.identity.as_str(),
        )),
        Some(("agent-ix", "inputs/observation.native"))
    );
    let mut owner = fixture_output_owner();
    let native = replay_with_packages(
        native_request.clone(),
        fsl_replay::ReplayLimits::default(),
        &mut owner,
    )
    .expect("the actual public function replay completes");
    let fsl_replay::ReplayResult::Input(input) = &native else {
        panic!("an input replay");
    };
    if source == FALSE {
        assert_eq!(
            input.value(),
            Some(fsl_replay::EvaluatedValue::Boolean(false))
        );
    }
    let row: Value =
        serde_json::from_str(&replay_result_function_json(&native, Some(&mut owner)).unwrap())
            .unwrap();
    fixture.value["vectors"][0]["expected"] =
        json!({"disposition":"value", "value":{"results":[row]}});
    fixture.expected_output = Some(
        fsl_command::outcome_format::outcome_document_bytes(
            &fsl_replay::OutcomeDocument::from_replay_with_row(&native, row),
        )
        .unwrap(),
    );
    fixture.native_replay = Some(native_request);
    fixture.value["vectors"][0]["input"]["files"] = json!([]);
    fixture.file(
        "replay-request",
        "inputs/request.json",
        &serde_json::to_vec(&request).unwrap(),
    );
    fixture.file("bytes", "inputs/bytes.native", source.as_bytes());
    fixture.file("bytes", "inputs/invocation.native", &invocation_bytes);
    fixture.file("bytes", "inputs/observation.native", &snapshot_bytes);
    fixture
}

#[trace(
    "FSpec-FR-197-AC-24",
    "FSpec-FR-197-AC-25",
    "FSpec-FR-197-AC-26",
    "FSpec-FR-197-AC-27",
    "FSpec-FR-197-AC-28",
    "FSpec-FR-197-AC-29",
    "FSpec-FR-323-AC-51",
    "FSpec-FR-336-AC-21"
)]
#[test]
fn replay_strict_checked_package_matches_source_parameterized_nullary_and_refusal_routes() {
    const EMPTY_IDENTITIES: &[u8] = br#"{"format":"filament.checked-handoff.identities/8","model_aliases":[],"declarations":[],"fields":[],"source_records":[],"source_tuples":[],"source_unions":[],"source_enums":[],"source_objects":[],"source_operations":[],"model_enum_declarations":[],"model_enum_members":[],"model_enum_shapes":[],"model_tuples":[],"model_unions":[]}"#;
    let fixture = replay_fixture();
    let wire = fixture.native_replay.as_ref().unwrap().clone();
    let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let supply = fsl_replay::HandoffSupply {
        dependencies: &[],
        identities: EMPTY_IDENTITIES,
        equality: None,
        definition_catalog: &definition_catalog,
    };
    let compare_routes = |wire: fsl_replay::ReplayRequestWire| {
        let packages = fsl_model_intake::package_input_from_documents(
            wire.documents.iter().map(Vec::as_slice),
        )
        .expect("fixture domain-package documents admit");
        let mut source_owner = fixture_output_owner();
        let source = replay_with_packages(
            wire.clone(),
            fsl_replay::ReplayLimits::default(),
            &mut source_owner,
        )
        .expect("source replay completes");
        let mut strict_owner = fixture_output_owner();
        let strict = fsl_replay::replay(fsl_replay::ReplayJob {
            route: fsl_replay::ReplayRoute::CheckedPackage(supply),
            cancel: Some(&filament_exact::Cancel::new()),
            ..fsl_replay::ReplayJob::new(
                fsl_replay::decode_replay_request_package_route(
                    wire,
                    fsl_replay::ReplayLimits::default(),
                ),
                &packages,
                fsl_replay::ReplayLimits::default(),
                &mut strict_owner,
            )
        })
        .expect("strict checked-package replay completes");
        let source: Value = serde_json::from_str(
            &replay_result_function_json(&source, Some(&mut source_owner)).unwrap(),
        )
        .unwrap();
        let strict: Value = serde_json::from_str(
            &replay_result_function_json(&strict, Some(&mut strict_owner)).unwrap(),
        )
        .unwrap();
        assert_eq!(source, strict);
    };
    compare_routes(wire.clone());

    let nullary_source = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction negative using v(): Boolean pure { false }\n";
    let selected = fsl_replay::call_site(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "inputs/unit.native"),
        fsl_replay::CallSiteUnit::new(
            "qualification",
            "inputs/unit.native",
            nullary_source.as_bytes(),
        ),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &fsl_replay::DependencyInput::default(),
        &fsl_replay::RequestClocks::default(),
        &fsl_replay::QualifiedName::new(vec![fsl_replay::Identifier::new("negative").unwrap()])
            .unwrap(),
    )
    .unwrap();
    let mut nullary = wire.clone();
    nullary.package = fsl_replay::ReplayPackage::read(
        &selected.package,
        fsl_replay::ReplayLimits::default().input_bytes,
    )
    .unwrap();
    nullary.replay_target = fsl_replay::RequestTargetWire::function(
        fsl_replay::QualifiedName::new(vec![fsl_replay::Identifier::new("negative").unwrap()])
            .unwrap(),
        selected.site.declaration.clone(),
    );
    nullary.obligation_identity = selected.site.obligation_identity().clone();
    nullary.source = fsl_replay::ReplaySource::Input(Vec::new());
    if let Some((_, _, bytes)) =
        nullary
            .byte_provision
            .iter_mut()
            .find(|(authority, identity, _)| {
                authority == "agent-ix" && identity == "inputs/unit.native"
            })
    {
        *bytes = nullary_source.as_bytes().to_vec();
    }
    compare_routes(nullary);

    let mut wrong_claim = wire;
    let original = wrong_claim.replay_target.occurrence_key.as_ref().unwrap();
    wrong_claim.replay_target.occurrence_key = Some(fsl_replay::OccurrenceKey::new(
        original.node().clone(),
        fsl_replay::Origin::new(fsl_replay::Role::new("wrong-claim"), 1),
    ));
    let packages = fsl_model_intake::package_input_from_documents(
        wrong_claim.documents.iter().map(Vec::as_slice),
    )
    .unwrap();
    let mut source_owner = fixture_output_owner();
    let source = fsl_replay::replay(fsl_replay::ReplayJob::new(
        fsl_replay::decode_replay_request(wrong_claim.clone(), fsl_replay::ReplayLimits::default()),
        &packages,
        fsl_replay::ReplayLimits::default(),
        &mut source_owner,
    ))
    .unwrap_err();
    let mut strict_owner = fixture_output_owner();
    let strict = fsl_replay::replay(fsl_replay::ReplayJob {
        route: fsl_replay::ReplayRoute::CheckedPackage(supply),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_replay::ReplayJob::new(
            fsl_replay::decode_replay_request_package_route(
                wrong_claim,
                fsl_replay::ReplayLimits::default(),
            ),
            &packages,
            fsl_replay::ReplayLimits::default(),
            &mut strict_owner,
        )
    })
    .unwrap_err();
    assert_eq!(source.code(), strict.code());
    assert_eq!(source.cause(), strict.cause());
    assert_eq!(source.pointer(), strict.pointer());
}

#[test]
#[trace(
    "FSpec-FR-197-AC-24",
    "FSpec-FR-197-AC-25",
    "FSpec-FR-197-AC-26",
    "FSpec-FR-197-AC-27",
    "FSpec-FR-197-AC-28",
    "FSpec-FR-197-AC-29",
    "FSpec-FR-323-AC-51"
)]
fn replay_source_observation_uses_request_limits_owner_and_cancellation() {
    const EMPTY_IDENTITIES: &[u8] = br#"{"format":"filament.checked-handoff.identities/8","model_aliases":[],"declarations":[],"fields":[],"source_records":[],"source_tuples":[],"source_unions":[],"source_enums":[],"source_objects":[],"source_operations":[],"model_enum_declarations":[],"model_enum_members":[],"model_enum_shapes":[],"model_tuples":[],"model_unions":[]}"#;
    let fixture = replay_fixture();
    let mut malformed = fixture.native_replay.as_ref().unwrap().clone();
    replace_invocation_artifact(&mut malformed, b"not an invocation".to_vec());
    let packages = fsl_model_intake::package_input_from_documents(
        fixture
            .native_replay
            .as_ref()
            .unwrap()
            .documents
            .iter()
            .map(Vec::as_slice),
    )
    .unwrap();
    let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let supply = fsl_replay::HandoffSupply {
        dependencies: &[],
        identities: EMPTY_IDENTITIES,
        equality: None,
        definition_catalog: &definition_catalog,
    };

    let mut bounded = fixture.native_replay.as_ref().unwrap().clone();
    bounded
        .stage_limits
        .insert("observation.input_bytes".to_owned(), 1);
    for strict in [false, true] {
        let mut owner = fixture_output_owner();
        let refusal = if strict {
            fsl_replay::replay(fsl_replay::ReplayJob {
                route: fsl_replay::ReplayRoute::CheckedPackage(supply),
                cancel: Some(&filament_exact::Cancel::new()),
                ..fsl_replay::ReplayJob::new(
                    fsl_replay::decode_replay_request_package_route(
                        bounded.clone(),
                        fsl_replay::ReplayLimits::default(),
                    ),
                    &packages,
                    fsl_replay::ReplayLimits::default(),
                    &mut owner,
                )
            })
        } else {
            fsl_replay::replay(fsl_replay::ReplayJob {
                cancel: Some(&filament_exact::Cancel::new()),
                ..fsl_replay::ReplayJob::new(
                    fsl_replay::decode_replay_request(
                        bounded.clone(),
                        fsl_replay::ReplayLimits::default(),
                    ),
                    &packages,
                    fsl_replay::ReplayLimits::default(),
                    &mut owner,
                )
            })
        }
        .unwrap_err();
        assert!(matches!(refusal, fsl_replay::ReplayRefusal::Admission(_)));
        assert!(owner.work_units() > 0);
    }

    let cancel = filament_exact::Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    for strict in [false, true] {
        let mut owner = fixture_output_owner();
        let refusal = if strict {
            fsl_replay::replay(fsl_replay::ReplayJob {
                route: fsl_replay::ReplayRoute::CheckedPackage(supply),
                cancel: Some(&cancel),
                ..fsl_replay::ReplayJob::new(
                    fsl_replay::decode_replay_request_package_route(
                        malformed.clone(),
                        fsl_replay::ReplayLimits::default(),
                    ),
                    &packages,
                    fsl_replay::ReplayLimits::default(),
                    &mut owner,
                )
            })
        } else {
            fsl_replay::replay(fsl_replay::ReplayJob {
                cancel: Some(&cancel),
                ..fsl_replay::ReplayJob::new(
                    fsl_replay::decode_replay_request(
                        malformed.clone(),
                        fsl_replay::ReplayLimits::default(),
                    ),
                    &packages,
                    fsl_replay::ReplayLimits::default(),
                    &mut owner,
                )
            })
        }
        .unwrap_err();
        assert!(matches!(
            refusal,
            fsl_replay::ReplayRefusal::Cancelled(filament_exact::CancelCause::Requested)
        ));
        assert_eq!(owner.work_units(), 0);
    }

    for strict in [false, true] {
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 0,
                output_bytes: u64::MAX,
            },
        );
        let refusal = if strict {
            fsl_replay::replay(fsl_replay::ReplayJob {
                route: fsl_replay::ReplayRoute::CheckedPackage(supply),
                cancel: Some(&filament_exact::Cancel::new()),
                ..fsl_replay::ReplayJob::new(
                    fsl_replay::decode_replay_request_package_route(
                        malformed.clone(),
                        fsl_replay::ReplayLimits::default(),
                    ),
                    &packages,
                    fsl_replay::ReplayLimits::default(),
                    &mut owner,
                )
            })
        } else {
            fsl_replay::replay(fsl_replay::ReplayJob {
                cancel: Some(&filament_exact::Cancel::new()),
                ..fsl_replay::ReplayJob::new(
                    fsl_replay::decode_replay_request(
                        malformed.clone(),
                        fsl_replay::ReplayLimits::default(),
                    ),
                    &packages,
                    fsl_replay::ReplayLimits::default(),
                    &mut owner,
                )
            })
        }
        .unwrap_err();
        assert!(matches!(
            refusal,
            fsl_replay::ReplayRefusal::OutputAdmission(
                fsl_foundation::budget::OutputAdmissionFailure::Work { limit: 0, .. }
            )
        ));
        assert_eq!(owner.work_units(), 0);
    }
}

#[test]
#[trace(
    "FSpec-FR-197-AC-24",
    "FSpec-FR-197-AC-25",
    "FSpec-FR-197-AC-26",
    "FSpec-FR-197-AC-27",
    "FSpec-FR-197-AC-28",
    "FSpec-FR-197-AC-29",
    "FSpec-FR-323-AC-51"
)]
fn replay_observation_artifacts_are_kind_qualified_and_refusal_parity_holds() {
    const EMPTY_IDENTITIES: &[u8] = br#"{"format":"filament.checked-handoff.identities/8","model_aliases":[],"declarations":[],"fields":[],"source_records":[],"source_tuples":[],"source_unions":[],"source_enums":[],"source_objects":[],"source_operations":[],"model_enum_declarations":[],"model_enum_members":[],"model_enum_shapes":[],"model_tuples":[],"model_unions":[]}"#;
    let fixture = replay_fixture();
    let original = fixture.native_replay.as_ref().unwrap().clone();
    let packages = fsl_model_intake::package_input_from_documents(
        original.documents.iter().map(Vec::as_slice),
    )
    .unwrap();
    let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let supply = fsl_replay::HandoffSupply {
        dependencies: &[],
        identities: EMPTY_IDENTITIES,
        equality: None,
        definition_catalog: &definition_catalog,
    };

    let mut malformed = original.clone();
    replace_invocation_artifact(&mut malformed, b"not an invocation".to_vec());

    let mut wrong_kind = original.clone();
    replace_invocation_artifact(&mut wrong_kind, original.documents[1].clone());

    let mut wrong_role = original.clone();
    let mut snapshot: Value = serde_json::from_slice(&wrong_role.documents[1]).unwrap();
    snapshot["observation"] = json!("current");
    replace_snapshot_artifact(&mut wrong_role, serde_json::to_vec(&snapshot).unwrap());

    // Keep each altered document under the original caller-selected provision key.
    let mut wrong_header = original.clone();
    let mut invocation: Value = serde_json::from_slice(&wrong_header.documents[0]).unwrap();
    invocation["identity"]["identity"] = json!("another-invocation");
    replace_invocation_artifact(&mut wrong_header, serde_json::to_vec(&invocation).unwrap());

    let mut extra_revision = original.clone();
    let mut invocation: Value = serde_json::from_slice(&extra_revision.documents[0]).unwrap();
    invocation["identity"]["revision"] = json!("another-revision");
    replace_invocation_artifact(&mut extra_revision, serde_json::to_vec(&invocation).unwrap());

    let mut wrong_request_observation = original.clone();
    wrong_request_observation
        .observation
        .as_mut()
        .unwrap()
        .identity = "inputs/other.snapshot".to_owned();

    let mut changed_pre = original.clone();
    let mut invocation: Value = serde_json::from_slice(&changed_pre.documents[0]).unwrap();
    invocation["pre"]["identity"]["identity"] = json!("inputs/changed.snapshot");
    replace_invocation_artifact(&mut changed_pre, serde_json::to_vec(&invocation).unwrap());

    let mut missing_invocation = original.clone();
    remove_invocation_artifact(&mut missing_invocation);

    let mut missing_snapshot = original.clone();
    remove_snapshot_artifact(&mut missing_snapshot);

    for (case, wire) in [
        ("malformed invocation", malformed),
        ("wrong invocation kind", wrong_kind),
        ("wrong snapshot role", wrong_role),
        ("invocation header mismatch", wrong_header),
        ("extra invocation revision", extra_revision),
        ("request observation mismatch", wrong_request_observation),
        ("changed invocation pre reference", changed_pre),
    ] {
        let refusal = replay_source_strict_refusal_parity(
            case,
            wire,
            &packages,
            supply,
            &filament_exact::Cancel::new(),
        );
        assert!(matches!(
            &refusal,
            fsl_replay::ReplayRefusal::Request(_) | fsl_replay::ReplayRefusal::Admission(_)
        ));
        assert_eq!(refusal.pointer().as_deref(), Some("/replay/observation"));
        assert_eq!(refusal.cause(), Some("invalid-value"));
    }
    for (case, wire) in [
        ("missing invocation document", missing_invocation),
        ("missing referenced pre snapshot", missing_snapshot),
    ] {
        let refusal = replay_source_strict_refusal_parity_with_code(
            case,
            wire,
            &packages,
            supply,
            &filament_exact::Cancel::new(),
            Some(fsl_foundation::Code::InvalidRuntimeInput),
        );
        assert_eq!(refusal.pointer().as_deref(), Some("/replay/observation"));
        assert_eq!(refusal.cause(), Some("invalid-value"));
    }

    let selected = original.source_invocation.as_ref().unwrap().clone();
    let selected_observation = original.observation.as_ref().unwrap().clone();
    let invocation_bytes = original
        .byte_provision
        .iter()
        .find(|(authority, identity, _)| {
            authority == &selected.authority && identity == &selected.identity
        })
        .unwrap()
        .2
        .clone();
    let mut identical_repeat = original.clone();
    identical_repeat.byte_provision.push((
        selected.authority.clone(),
        selected.identity.clone(),
        invocation_bytes.clone(),
    ));
    replay_source_strict_success_parity(identical_repeat, &packages, supply);

    let mut wrong_kind_collision = original.clone();
    replace_invocation_artifact(&mut wrong_kind_collision, original.documents[1].clone());
    wrong_kind_collision
        .documents
        .push(invocation_bytes.clone());
    replay_source_strict_success_parity(wrong_kind_collision, &packages, supply);

    let snapshot_bytes = original.documents[1].clone();
    let mut identical_snapshot_repeat = original.clone();
    identical_snapshot_repeat
        .documents
        .push(snapshot_bytes.clone());
    identical_snapshot_repeat.byte_provision.push((
        selected_observation.authority.clone(),
        selected_observation.identity.clone(),
        snapshot_bytes.clone(),
    ));
    replay_source_strict_success_parity(identical_snapshot_repeat, &packages, supply);

    let mut conflicting_snapshot: Value = serde_json::from_slice(&snapshot_bytes).unwrap();
    conflicting_snapshot["repeat_marker"] = json!("conflict");
    let conflicting_snapshot_bytes = serde_json::to_vec(&conflicting_snapshot).unwrap();

    let mut conflicting_snapshot_documents = original.clone();
    conflicting_snapshot_documents
        .documents
        .push(conflicting_snapshot_bytes.clone());

    let mut conflicting_snapshot_provisions = original.clone();
    conflicting_snapshot_provisions.byte_provision.push((
        selected_observation.authority.clone(),
        selected_observation.identity.clone(),
        conflicting_snapshot_bytes.clone(),
    ));

    let mut conflicting_cross_provision = original.clone();
    conflicting_cross_provision
        .documents
        .push(conflicting_snapshot_bytes.clone());

    let mut conflicting_cross_document = original.clone();
    replace_snapshot_artifact(
        &mut conflicting_cross_document,
        conflicting_snapshot_bytes.clone(),
    );
    conflicting_cross_document.documents[1] = snapshot_bytes.clone();

    let mut conflicting_repeat = original;
    let mut conflict: Value = serde_json::from_slice(&invocation_bytes).unwrap();
    conflict["context"] = json!("different-context");
    conflicting_repeat.byte_provision.push((
        selected.authority.clone(),
        selected.identity.clone(),
        serde_json::to_vec(&conflict).unwrap(),
    ));
    let invocation_refusal = replay_source_strict_refusal_parity(
        "conflicting repeated invocation",
        conflicting_repeat,
        &packages,
        supply,
        &filament_exact::Cancel::new(),
    );
    let snapshot_refusals = [
        (
            "conflicting repeated snapshot documents",
            conflicting_snapshot_documents,
        ),
        (
            "conflicting repeated snapshot provisions",
            conflicting_snapshot_provisions,
        ),
        (
            "conflicting snapshot document after provision",
            conflicting_cross_provision,
        ),
        (
            "conflicting snapshot provision before document",
            conflicting_cross_document,
        ),
    ];
    for (case, wire) in snapshot_refusals {
        let refusal = replay_source_strict_refusal_parity(
            case,
            wire,
            &packages,
            supply,
            &filament_exact::Cancel::new(),
        );
        assert_eq!(
            refusal.code(),
            fsl_foundation::Code::IdentityContentConflict,
            "{case}"
        );
        assert_eq!(refusal.cause(), Some("invalid-value"), "{case}");
        assert_eq!(
            refusal.pointer().as_deref(),
            Some("/replay/observation"),
            "{case}"
        );
    }
    assert_eq!(
        invocation_refusal.code(),
        fsl_foundation::Code::IdentityContentConflict
    );
    assert_eq!(invocation_refusal.cause(), Some("invalid-value"));
    assert_eq!(
        invocation_refusal.pointer().as_deref(),
        Some("/replay/observation")
    );
}

#[test]
#[trace("TC-1325", "FR-350-AC-11", "FR-350-AC-12", "FR-350-AC-16")]
fn replay_vectors_decode_and_execute_without_a_source_file_kind() {
    let fixture = replay_fixture();
    let result = fixture.execute(&[]);
    let actual = report(&result);
    assert_eq!(result.outcome.code, 0, "{actual}");
    assert_eq!(
        result.outputs["V1-TOOL-004-operation"],
        *fixture.expected_output.as_ref().unwrap()
    );
    assert_eq!(result.outputs, fixture.execute(&[]).outputs);
}

#[test]
#[trace("TC-1325", "FR-350-AC-13", "FSpec-FR-336-AC-21")]
fn replay_request_maps_a_closed_object_environment_and_rejects_extra_identity_members() {
    let fixture = replay_fixture();
    let request_path = fixture.corpus.join("inputs/request.json");
    let mut request: Value = serde_json::from_slice(&fs::read(&request_path).unwrap()).unwrap();
    let object_environment = json!({
        "identity": {
            "authority": "agent-ix",
            "identity": "ix://fixture/environment"
        }
    });
    request["object_environment"] = object_environment.clone();
    fs::write(&request_path, serde_json::to_vec(&request).unwrap()).unwrap();

    let decoded = fsl_command::replay_request::read(
        &fs::read(&request_path).unwrap(),
        fsl_replay::ReplayLimits::default().input_bytes,
        |path, pointer| {
            match pointer {
                "/byte_provision/0/bytes_path" => assert_eq!(path, "inputs/bytes.native"),
                "/byte_provision/1/bytes_path" => assert_eq!(path, "inputs/invocation.native"),
                "/byte_provision/2/bytes_path" => assert_eq!(path, "inputs/observation.native"),
                _ => panic!("unexpected byte provision pointer {pointer}"),
            }
            Ok::<_, fsl_command::replay_request::RequestDefect>(
                fs::read(fixture.corpus.join(path)).unwrap(),
            )
        },
        Vec::new(),
    )
    .expect("the valid closed identity maps to a replay request");
    assert_eq!(
        decoded.observation.as_ref(),
        fixture.native_replay.as_ref().unwrap().observation.as_ref()
    );
    let native = fixture.native_replay.as_ref().unwrap();
    assert_eq!(decoded.byte_provision.len(), 3);
    assert_eq!(
        decoded.byte_provision[1].0,
        native.source_invocation.as_ref().unwrap().authority
    );
    assert_eq!(
        decoded.byte_provision[1].1,
        native.source_invocation.as_ref().unwrap().identity
    );
    assert_eq!(
        decoded.byte_provision[2].0,
        native.observation.as_ref().unwrap().authority
    );
    assert_eq!(
        decoded.byte_provision[2].1,
        native.observation.as_ref().unwrap().identity
    );
    assert_eq!(
        decoded
            .object_environment
            .as_ref()
            .expect("the object environment is retained")
            .to_value(),
        object_environment
    );

    request["object_environment"]["identity"]["revision"] = json!("r1");
    fs::write(&request_path, serde_json::to_vec(&request).unwrap()).unwrap();
    let rejected = fixture.execute(&[]);
    let rejected_report = report(&rejected);
    assert_eq!(rejected.outcome.code, 1, "{rejected_report}");
    let rejected_row = &rejected_report["capabilities"][0]["vectors"][0];
    assert_eq!(rejected_row["outcome"], "tool-failure");
    assert_eq!(rejected_row["actual"]["cause"], "corpus-decode");
    assert!(
        rejected_row["actual"]["pointer"]
            .as_str()
            .is_some_and(|pointer| pointer == "/object_environment"),
        "the extra member is attributed to the closed identity: {rejected_row}"
    );
}

#[test]
#[trace(
    "TC-1325",
    "FR-350-AC-14",
    "FR-350-AC-16",
    "FR-350-AC-17",
    "FR-350-AC-18"
)]
fn replay_corruption_is_an_attributed_tool_failure() {
    let fixture = replay_fixture();
    let path = fixture.corpus.join("inputs/request.json");
    let original: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    for (pointer, value, expected) in [
        ("/package", Value::Null, "/package"),
        (
            "/package/contract_version",
            json!("filament.checked-package/v1"),
            "/package/contract_version",
        ),
        (
            "/byte_provision/0/bytes_path",
            json!("../outside"),
            "/byte_provision/0/bytes_path",
        ),
        (
            "/stage_limits",
            json!({"depth":"1024"}),
            "/stage_limits/depth",
        ),
    ] {
        let mut mutated = original.clone();
        *mutated.pointer_mut(pointer).unwrap() = value;
        fs::write(&path, serde_json::to_vec(&mutated).unwrap()).unwrap();
        let result = report(&fixture.execute(&[]));
        let actual = &result["capabilities"][0]["vectors"][0]["actual"];
        assert_eq!(actual["cause"], "corpus-decode", "{pointer}: {result}");
        assert_eq!(actual["pointer"], expected, "{pointer}: {result}");
    }
}

#[test]
#[trace("TC-875", "FR-350-AC-3", "FR-350-AC-19")]
fn compiler_limits_preserve_the_stage_setting_and_refusal_partition() {
    let compiled = fsl_replay::compile_package(fsl_replay::CompileRequest::new(
        fsl_replay::CompileUnit {
            source: fsl_foundation::SourceIdentity::new("agent-ix", "inputs/unit.native"),
            package_name: "qualification".to_owned(),
            path: "inputs/unit.native",
            bytes: COUNTER.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &fsl_replay::DependencyInput::default(),
        fsl_replay::StageLimits::default(),
        fsl_replay::ReplayLimits::default(),
    ))
    .unwrap();
    let fixture = Fixture::new(
        "language",
        "compile",
        COUNTER,
        json!({"disposition":"value","value":serde_json::from_slice::<Value>(compiled.package().bytes()).unwrap()}),
    );
    let limited = report(&fixture.execute(&["--limit", "s3.nodes=0"]));
    assert_eq!(
        limited["capabilities"][0]["outcome"], "incomplete",
        "{limited}"
    );
    let actual = &limited["capabilities"][0]["vectors"][0]["actual"];
    assert_eq!(actual["code"], "stage_limit_exceeded");
    assert!(
        serde_json::to_string(actual).unwrap().contains("s3.nodes"),
        "the typed stage setting survives: {actual}"
    );
    assert_eq!(fixture.execute(&[]).outcome.code, 0);
    let exact = compiled.package().bytes().len();
    assert_eq!(
        fixture
            .execute(&["--limit", &format!("emit.output_bytes={exact}")])
            .outcome
            .code,
        0
    );
    let one_short_execution =
        fixture.execute(&["--limit", &format!("emit.output_bytes={}", exact - 1)]);
    assert!(one_short_execution.outputs.is_empty());
    let one_short = report(&one_short_execution);
    assert_eq!(
        one_short["capabilities"][0]["outcome"], "incomplete",
        "{one_short}"
    );
    assert_eq!(
        one_short["capabilities"][0]["vectors"][0]["actual"]["fields"]["setting"],
        "emit.output_bytes"
    );
    let mut runtime = Fixture::new(
        "runtime",
        "run",
        COUNTER,
        json!({"disposition":"value", "value":{"kind":"completed", "value":{"type":"integer", "value":"12"}}}),
    );
    runtime.run_call(
        json!([{"kind":"integer", "decimal":"1"},{"kind":"integer", "decimal":"2"}]),
        json!({}),
    );
    let runtime_limited =
        runtime.execute(&["--limit", &format!("emit.output_bytes={}", exact - 1)]);
    assert!(runtime_limited.outputs.is_empty());
    let runtime_limit = report(&runtime_limited);
    assert_eq!(
        runtime_limit["capabilities"][0]["outcome"], "incomplete",
        "{runtime_limit}"
    );
    assert_eq!(
        runtime_limit["capabilities"][0]["vectors"][0]["actual"]["fields"]["setting"],
        "emit.output_bytes"
    );
    assert_eq!(
        runtime
            .execute(&["--limit", &format!("emit.output_bytes={exact}")])
            .outcome
            .code,
        0
    );
    assert_eq!(runtime.execute(&[]).outcome.code, 0);
}

#[test]
#[trace("TC-875", "FR-350-AC-4", "FR-350-AC-5", "FR-350-AC-8")]
fn runtime_vector_failures_do_not_change_sibling_budgets_or_source_bytes() {
    let expected = json!({"disposition":"value","value":{"kind":"completed","value":{"type":"integer","value":"12"}}});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, expected);
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({}),
    );
    let required = (1..=100)
        .find(|bound| {
            fixture
                .execute(&["--limit", &format!("accounting.work_units={bound}")])
                .outcome
                .code
                == 0
        })
        .expect("the real call has a finite bound");
    let first = fixture.value["vectors"][0].clone();
    let mut sibling = first.clone();
    sibling["id"] = json!("V1-TOOL-004-sibling");
    let mut absent = first.clone();
    absent["id"] = json!("V1-TOOL-004-missing");
    absent["input"]["files"][0]["path"] = json!("inputs/missing.native");
    fixture.value["vectors"] = json!([first, absent, sibling]);
    let source = fs::read(fixture.corpus.join("inputs/unit.native")).unwrap();
    let limits = format!("accounting.work_units={required}");
    let result = fixture.execute(&["--limit", &limits]);
    let report_value = report(&result);
    assert_eq!(report_value["counts"]["tool-failure"], 1, "{report_value}");
    assert_eq!(
        result.outputs.len(),
        2,
        "both siblings receive the complete budget: {report_value}"
    );
    assert_eq!(
        result.outputs["V1-TOOL-004-operation"],
        result.outputs["V1-TOOL-004-sibling"]
    );
    fixture.value["vectors"].as_array_mut().unwrap().reverse();
    let reversed = fixture.execute(&["--limit", &limits]);
    assert_eq!(reversed.outputs, result.outputs);
    assert_eq!(reversed.outcome.stdout, result.outcome.stdout);
    assert_eq!(
        fs::read(fixture.corpus.join("inputs/unit.native")).unwrap(),
        source
    );
}

#[test]
#[trace("TC-875", "FR-350-AC-1", "FR-350-AC-5")]
fn another_consumers_open_operation_is_filtered_without_opening_its_input() {
    let expected = json!({"disposition":"value","value":{"kind":"completed","value":{"type":"integer","value":"12"}}});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, expected);
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({}),
    );
    let mut other = fixture.value["vectors"][0].clone();
    other["id"] = json!("V1-TOOL-004-monitor");
    other["subject"] = json!({"consumer_type":"monitor", "operation":"observe"});
    other["applicability"]["consumer_types"] = json!(["monitor"]);
    other["input"]["files"] = json!([{"kind":"input", "path":"inputs/not-opened.json"}]);
    fixture.value["vectors"].as_array_mut().unwrap().push(other);
    fixture.value["coverage"]["primary"][0]["applicability"]["consumer_types"] =
        json!(["runtime", "monitor"]);
    let executed = fixture.execute(&[]);
    assert_eq!(executed.outcome.code, 0, "{}", executed.outcome.stdout);
    assert_eq!(executed.outputs.len(), 1);
}

fn model_population_fixture() -> Fixture {
    let source = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel M = \"acme/orders\";\nfunction seen using v(p: Population<M::Gadget>[1], ok: Boolean): Boolean pure { ok }\n";
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .unwrap();
    model["constructs"].as_array_mut().unwrap().push(json!({
        "kind":{"module":"acme/orders", "name":"population"}, "moduleVersion":"1.0.0",
        "construct":{"identity":"none", "shape":"record", "members":{}, "meaning":"filament.meaning.model.population/v1"}
    }));
    model["populations"] = json!([{
        "identity":"ix://acme/orders/Fleet", "displayName":"Fleet", "kind":{"module":"acme/orders", "name":"population"},
        "members":["ix://acme/orders/Gadget"], "extent":"closed",
        "origin":{"generated":{"generatorIdentity":"ix://acme/orders/Fleet", "generatorVersion":"1.0.0", "inputIdentities":["ix://acme/orders/Fleet"]}}
    }]);
    let mut fixture = Fixture::new(
        "runtime",
        "run",
        source,
        json!({"disposition":"value", "value":{"kind":"completed", "value":{"type":"boolean", "value":true}}}),
    );
    fixture.file(
        "model",
        "inputs/model.json",
        &serde_json::to_vec(&model).unwrap(),
    );
    fixture.file("population", "inputs/population.json", &serde_json::to_vec(&json!({
        "format":"filament.state.snapshot/v1", "identity":{"authority":"fixture", "identity":"current"}, "observation":"current",
        "model":{"identity":"acme/orders"},
        "populations":[{"population":"ix://acme/orders/Fleet", "complete":true,
            "objects":[{"key":"g1", "type":"ix://acme/orders/Gadget", "fields":{"code":{"integer":"7"}}}]}]
    })).unwrap());
    fixture.file("call", "inputs/call.json", &serde_json::to_vec(&json!({
        "function":"seen", "arguments":[{"kind":"population", "name":"ix://acme/orders/Fleet"},{"kind":"boolean", "value":true}], "accounting":{}
    })).unwrap());
    fixture
}

#[test]
#[trace("TC-875", "FR-350-AC-8", "FR-350-AC-9")]
fn population_arguments_use_the_actual_admitted_model_binding() {
    let fixture = model_population_fixture();
    let result = fixture.execute(&[]);
    assert_eq!(result.outcome.code, 0, "{}", result.outcome.stdout);
    let call_path = fixture.corpus.join("inputs/call.json");
    let mut call: Value = serde_json::from_slice(&fs::read(&call_path).unwrap()).unwrap();
    call["arguments"][0]["name"] = json!("ix://foreign/Fleet");
    fs::write(&call_path, serde_json::to_vec(&call).unwrap()).unwrap();
    let refused = report(&fixture.execute(&[]));
    assert_eq!(
        refused["capabilities"][0]["outcome"], "incomplete",
        "{refused}"
    );
    assert_eq!(
        refused["capabilities"][0]["vectors"][0]["actual"]["cause"],
        "missing-required-artifact"
    );
}

#[test]
#[trace("TC-1325", "FR-350-AC-3", "FR-350-AC-10", "FR-350-AC-11")]
fn replay_pre_call_limits_keep_the_full_owner_context_and_zero_evaluation_charges() {
    let mut fixture = replay_fixture();
    let path = fixture.corpus.join("inputs/request.json");
    let mut request: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let supplied = filament_semantic_value::supplied_stop::SuppliedLimits::default()
        .with_admission_work_units(0);
    request["supplied_limits"] = json!({
        "admission_work_units":"0", "conversion_work_units":supplied.conversion_work_units().to_string(),
        "numeric_magnitude_bits":supplied.numeric_magnitude_bits().to_string()
    });
    fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let mut direct = fixture.native_replay.as_ref().unwrap().clone();
    direct.supplied_limits = Some(supplied);
    let mut owner = fixture_output_owner();
    let native =
        replay_with_packages(direct, fsl_replay::ReplayLimits::default(), &mut owner).unwrap();
    let stop = native
        .pre_call_limit()
        .expect("the native caller budget stops before evaluation");
    assert_eq!(
        stop.context.phase,
        filament_semantic_value::supplied_stop::SuppliedPhase::Admission
    );
    let expected: Value =
        serde_json::from_str(&replay_result_function_json(&native, Some(&mut owner)).unwrap())
            .unwrap();
    let mismatch = report(&fixture.execute(&[]));
    assert_eq!(
        mismatch["capabilities"][0]["outcome"], "incomplete",
        "{mismatch}"
    );
    let row = &mismatch["capabilities"][0]["vectors"][0]["actual"]["results"][0];
    assert_eq!(row["supplied"]["phase"], "admission");
    assert_eq!(row["supplied"]["consumed"], "0");
    assert_eq!(row["supplied"]["cause"]["kind"], "limit");
    assert_eq!(
        row["supplied"]["cause"]["field"],
        "supplied.admission_work_units"
    );
    assert_eq!(row["supplied"]["cause"]["limit"], "0");
    assert_eq!(row["charges"]["work_units"], "0");
    assert!(row["value"].is_null());
    assert!(
        row.get("limit").is_none(),
        "pre-call stops have no evaluated charge point"
    );
    fixture.value["vectors"][0]["expected"] =
        json!({"disposition":"value", "value":{"results":[expected]}});
    assert_eq!(
        fixture.execute(&[]).outcome.code,
        0,
        "an independently expected native limit matches"
    );
}

#[test]
#[trace("TC-1325", "FR-350-AC-3", "FR-350-AC-10")]
fn replay_evaluated_limits_retain_the_actual_named_charge_and_bound() {
    let fixture = replay_fixture();
    let limited = report(&fixture.execute(&["--limit", "accounting.work_units=1"]));
    assert_eq!(
        limited["capabilities"][0]["outcome"], "incomplete",
        "{limited}"
    );
    let row = &limited["capabilities"][0]["vectors"][0]["actual"]["results"][0];
    assert_eq!(row["limit"]["kind"], "work_units", "{row}");
    assert_eq!(row["limit"]["bound"], "1");
    assert_eq!(row["limit"]["setting"], "accounting.work_units");
    assert!(row["limit"]["charge_point"]
        .as_str()
        .is_some_and(|point| !point.is_empty()));
    assert!(row.get("supplied").is_none());
    assert!(row["value"].is_null());
}

#[test]
#[trace("TC-1325", "FR-350-AC-16")]
fn supplied_refinement_inputs_reach_the_semantic_owner() {
    let fixture = replay_fixture();
    let path = fixture.corpus.join("inputs/request.json");
    let mut request: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    request["package"]["lock"]["refinement_internals"] =
        json!([{"refinement":"NoSuchRefinement", "internal":["unit/hidden"]}]);
    fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let result = report(&fixture.execute(&[]));
    let actual = &result["capabilities"][0]["vectors"][0]["actual"];
    assert_eq!(actual["code"], "missing_declaration", "{result}");
    assert_eq!(actual["cause"], "missing-name", "{result}");
}

fn subset_population_fixture(redefined: bool) -> Fixture {
    let fixture = model_population_fixture();
    let source = fs::read_to_string(fixture.corpus.join("inputs/unit.native"))
        .unwrap()
        .replace("[1]", "[2]");
    fs::write(fixture.corpus.join("inputs/unit.native"), source).unwrap();
    let path = fixture.corpus.join("inputs/model.json");
    let mut model: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let template = model["types"][0]["fields"][0].clone();
    let field = |owner: &str, name: &str, many: bool, optional: bool| {
        let mut field = template.clone();
        field["identity"] = json!(format!("ix://acme/orders/{owner}/{name}"));
        field["name"] = json!(name);
        field["typeRef"] = json!("ix://acme/orders/Gadget");
        field["presence"] = json!(if optional { "optional" } else { "required" });
        field["multiplicity"] = json!({"lower":if many {0} else {1}, "upper":if many {2} else {1}, "ordered":many, "unique":false});
        field
    };
    model["types"][0]["fields"]
        .as_array_mut()
        .unwrap()
        .push(field("Widget", "allowed", true, false));
    let mut chosen = field("Gadget", "chosen", true, false);
    chosen["subsets"] = json!(["ix://acme/orders/Widget/allowed"]);
    let mut maybe = field("Gadget", "maybe", false, true);
    maybe["multiplicity"]["ordered"] = json!(true);
    maybe["subsets"] = json!(["ix://acme/orders/Widget/allowed"]);
    model["types"][1]["fields"] = json!([chosen, maybe]);
    if redefined {
        let mut allowed = field("Gadget", "allowed", true, false);
        allowed["redefines"] = json!("ix://acme/orders/Widget/allowed");
        model["types"][1]["fields"]
            .as_array_mut()
            .unwrap()
            .push(allowed);
    }
    fs::write(path, serde_json::to_vec(&model).unwrap()).unwrap();
    let reference = |key| json!({"reference":{"population":"ix://acme/orders/Fleet", "key":key}});
    let path = fixture.corpus.join("inputs/population.json");
    let mut snapshot: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    snapshot["populations"][0]["objects"] = json!([
        {"key":"g2", "type":"ix://acme/orders/Gadget", "fields":{"code":{"integer":"8"}, "allowed":{"sequence":[]}, "chosen":{"sequence":[]}, "maybe":{"absent":{}}}},
        {"key":"g1", "type":"ix://acme/orders/Gadget", "fields":{"code":{"integer":"7"}, "allowed":{"sequence":[reference("g1")]}, "chosen":{"sequence":[reference("g1")]}, "maybe":{"present":reference("g1")}}}
    ]);
    fs::write(path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
    fixture
}

#[test]
#[trace("TC-875", "FR-350-AC-8", "FR-350-AC-9")]
fn population_subsetting_retains_inherited_redefined_optional_and_collection_values() {
    for redefined in [false, true] {
        let fixture = subset_population_fixture(redefined);
        let passed = fixture.execute(&[]);
        assert_eq!(passed.outcome.code, 0, "{}", passed.outcome.stdout);
        let path = fixture.corpus.join("inputs/population.json");
        let original = fs::read(&path).unwrap();
        for field in ["chosen", "maybe"] {
            let mut snapshot: Value = serde_json::from_slice(&original).unwrap();
            let reference =
                json!({"reference":{"population":"ix://acme/orders/Fleet", "key":"g2"}});
            snapshot["populations"][0]["objects"][1]["fields"][field] = if field == "chosen" {
                json!({"sequence":[reference]})
            } else {
                json!({"present":reference})
            };
            fs::write(&path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
            let failed = report(&fixture.execute(&[]));
            assert_eq!(failed["capabilities"][0]["outcome"], "failed", "{failed}");
            assert_eq!(
                failed["capabilities"][0]["vectors"][0]["actual"]["cause"], "subsetting-violation",
                "{failed}"
            );
        }
        fs::write(&path, original).unwrap();
        assert_eq!(fixture.execute(&[]).outcome.code, 0);
        let limited = report(&fixture.execute(&["--limit", "admission.work_units=3"]));
        assert_eq!(
            limited["capabilities"][0]["outcome"], "incomplete",
            "{limited}"
        );
        assert_eq!(
            limited["capabilities"][0]["vectors"][0]["actual"]["fields"]["charge_point"],
            "binding.subset-value"
        );
        assert_eq!(
            fixture
                .execute(&["--limit", "admission.work_units=4"])
                .outcome
                .code,
            0
        );
        // Reusing a population for a second parameter keeps one cumulative
        // admission meter, even when its identical binding already exists.
        let source_path = fixture.corpus.join("inputs/unit.native");
        let source = fs::read_to_string(&source_path).unwrap().replace(
            "p: Population<M::Gadget>[2], ok",
            "p: Population<M::Gadget>[2], q: Population<M::Gadget>[2], ok",
        );
        fs::write(source_path, source).unwrap();
        let call_path = fixture.corpus.join("inputs/call.json");
        let mut call: Value = serde_json::from_slice(&fs::read(&call_path).unwrap()).unwrap();
        let population = call["arguments"][0].clone();
        call["arguments"]
            .as_array_mut()
            .unwrap()
            .insert(1, population);
        fs::write(call_path, serde_json::to_vec(&call).unwrap()).unwrap();
        assert_eq!(
            report(&fixture.execute(&["--limit", "admission.work_units=7"]))["capabilities"][0]
                ["outcome"],
            "incomplete"
        );
        assert_eq!(
            fixture
                .execute(&["--limit", "admission.work_units=8"])
                .outcome
                .code,
            0
        );
    }
}

fn use_witness(fixture: &mut Fixture) -> fsl_replay::ReplayResult {
    let request = fixture.native_replay.as_mut().unwrap();
    let fsl_replay::ReplaySource::Input(assignments) = &request.source else {
        panic!("input fixture")
    };
    let transcript = format!(
        "<<<assertion|qualification|negative|{}=1>>>",
        fsl_replay::witness_entry_name(&assignments[0].parameter).unwrap()
    );
    request.source =
        fsl_replay::ReplaySource::Witness(fsl_replay::Witness::parse(&transcript).unwrap());
    let mut owner = fixture_output_owner();
    let result = replay_with_packages(
        request.clone(),
        fsl_replay::ReplayLimits::default(),
        &mut owner,
    )
    .unwrap();
    let path = fixture.corpus.join("inputs/request.json");
    let mut wire: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let invocation = wire["source"]["invocation"].clone();
    wire["source"] = json!({"kind":"witness", "invocation":invocation, "transcript":transcript});
    fs::write(path, serde_json::to_vec(&wire).unwrap()).unwrap();
    let row: Value =
        serde_json::from_str(&replay_result_function_json(&result, Some(&mut owner)).unwrap())
            .unwrap();
    fixture.value["vectors"][0]["expected"] =
        json!({"disposition":"value", "value":{"results":[row]}});
    result
}

#[test]
#[trace(
    "TC-1325",
    "FR-350-AC-5",
    "FR-350-AC-10",
    "FR-350-AC-11",
    "FR-495-AC-3"
)]
fn genuine_witness_replay_retains_record_absence_regions_and_disagreement() {
    let mut fixture = replay_fixture();
    let native = use_witness(&mut fixture);
    let fsl_replay::ReplayResult::Witness(arm) = &native else {
        panic!("witness arm")
    };
    assert_eq!(
        arm.settlement(),
        fsl_replay::WitnessSettlement::ReproducedWithEvaluatedWitness
    );
    assert_eq!(
        arm.value(),
        Some(fsl_replay::EvaluatedValue::Boolean(false))
    );
    assert!(
        arm.record().is_none(),
        "ADR-031 SW-7 function calls have no decisive occurrence"
    );
    let row = fixture.value["vectors"][0]["expected"]["value"]["results"][0].clone();
    assert_eq!(row["arm"], "witness");
    assert!(row.as_object().unwrap().contains_key("record"));
    assert_eq!(row["record"], Value::Null);
    assert_eq!(row["resolved_regions"], json!([]));
    assert!(row.get("disagreement").is_none());
    let passed = fixture.execute(&[]);
    assert_eq!(passed.outcome.code, 0, "{}", passed.outcome.stdout);
    assert_eq!(
        passed.outputs["V1-TOOL-004-operation"],
        fsl_command::outcome_format::outcome_document_bytes(
            &fsl_replay::OutcomeDocument::from_replay_with_row(&native, row.clone())
        )
        .unwrap()
    );
    for (member, incorrect) in [
        ("record", json!({"invented":true})),
        ("resolved_regions", json!([{"invented":true}])),
        ("disagreement", json!({"kind":"no-value"})),
    ] {
        fixture.value["vectors"][0]["expected"]["value"]["results"][0] = row.clone();
        fixture.value["vectors"][0]["expected"]["value"]["results"][0][member] = incorrect;
        assert_eq!(
            report(&fixture.execute(&[]))["capabilities"][0]["outcome"],
            "failed"
        );
    }
    let true_source = FALSE.replace("x < 0", "x > 0");
    let mut true_fixture = replay_fixture_source(&true_source);
    let true_native = use_witness(&mut true_fixture);
    let fsl_replay::ReplayResult::Witness(true_arm) = true_native else {
        panic!("witness arm")
    };
    assert_eq!(
        true_arm.value(),
        Some(fsl_replay::EvaluatedValue::Boolean(true))
    );
    assert!(matches!(
        true_arm.disagreement(),
        Some(fsl_replay::DisagreementCause::Verdicts { .. })
    ));
    let true_row = &true_fixture.value["vectors"][0]["expected"]["value"]["results"][0];
    assert_eq!(
        true_row["disagreement"],
        json!({"cause":"verdicts", "proved":"violation", "replayed":"success"})
    );
    assert!(true_row.as_object().unwrap().contains_key("record"));
    assert_eq!(true_fixture.execute(&[]).outcome.code, 0);
    let undefined_source = FALSE.replace("x < 0", "10 mod (x - 1) > 0");
    let linked = fsl_replay::call_site(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "inputs/unit.native"),
        fsl_replay::CallSiteUnit::new(
            "qualification",
            "inputs/unit.native",
            undefined_source.as_bytes(),
        ),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &fsl_replay::DependencyInput::default(),
        &fsl_replay::RequestClocks::default(),
        &fsl_replay::QualifiedName::new(vec![fsl_replay::Identifier::new("negative").unwrap()])
            .unwrap(),
    )
    .expect_err("the public Linked facade refuses an unproved divisor");
    let fsl_replay::CallSiteRefusal::Compile {
        code,
        message,
        region,
        ..
    } = linked.as_ref()
    else {
        panic!("the unproved divisor is a compile refusal: {linked}");
    };
    assert_eq!(*code, fsl_foundation::Code::UndefinedExpression);
    assert_eq!(message.as_str(), "undefined_expression (unproved-nonzero)");
    let region = region
        .as_ref()
        .expect("the unproved operator has a source region");
    assert!(undefined_source
        [usize::try_from(region.start()).unwrap()..usize::try_from(region.end()).unwrap()]
        .contains("mod"));
    let mut undefined_fixture = kernel_replay_fixture_source(&undefined_source);
    let undefined_native = use_witness(&mut undefined_fixture);
    let fsl_replay::ReplayResult::Witness(undefined_arm) = undefined_native else {
        panic!("witness arm")
    };
    assert!(undefined_arm.value().is_none());
    assert!(
        !undefined_arm.resolved_regions().is_empty(),
        "the actual undefined operation retains its source"
    );
    let undefined_row = &undefined_fixture.value["vectors"][0]["expected"]["value"]["results"][0];
    assert!(!undefined_row["resolved_regions"]
        .as_array()
        .unwrap()
        .is_empty());
    let region = &undefined_arm.resolved_regions()[0];
    assert!(undefined_source
        [usize::try_from(region.start()).unwrap()..usize::try_from(region.end()).unwrap()]
        .contains("mod"));
    assert_eq!(undefined_row["resolved_regions"][0]["kind"], "region");
    assert_eq!(
        undefined_row["resolved_regions"][0]["start"],
        region.start()
    );
    assert_eq!(undefined_row["resolved_regions"][0]["end"], region.end());
    assert_eq!(undefined_row["disagreement"]["cause"], "no-value");
    assert_eq!(undefined_fixture.execute(&[]).outcome.code, 0);
}

#[test]
#[trace("TC-1325", "FR-350-AC-17")]
#[trace("TC-1325", "FSpec-FR-336-AC-8")]
fn replay_provision_paths_refuse_absent_unlisted_absolute_and_parent_traversal() {
    let fixture = replay_fixture();
    let path = fixture.corpus.join("inputs/request.json");
    let original: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    for replacement in [
        None,
        Some("inputs/unlisted.native"),
        Some("/tmp/outside.native"),
        Some("../outside.native"),
    ] {
        let mut request = original.clone();
        match replacement {
            Some(replacement) => request["byte_provision"][0]["bytes_path"] = json!(replacement),
            None => {
                request["byte_provision"][0]
                    .as_object_mut()
                    .unwrap()
                    .remove("bytes_path");
            }
        }
        fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
        let result = report(&fixture.execute(&[]));
        let actual = &result["capabilities"][0]["vectors"][0]["actual"];
        assert_eq!(
            actual["cause"], "corpus-decode",
            "{replacement:?}: {result}"
        );
        assert_eq!(
            actual["pointer"], "/byte_provision/0/bytes_path",
            "{replacement:?}: {result}"
        );
    }
}

#[test]
#[trace("TC-1325", "FR-350-AC-18")]
fn replay_stage_settings_keep_unknown_depth_distinct_from_accepted_input_bytes() {
    let fixture = replay_fixture();
    let path = fixture.corpus.join("inputs/request.json");
    let original: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let mut request = original.clone();
    request["stage_limits"] = json!({"depth":"1024"});
    fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let result = report(&fixture.execute(&[]));
    let actual = &result["capabilities"][0]["vectors"][0]["actual"];
    assert_eq!(actual["cause"], "corpus-decode", "{result}");
    assert_eq!(actual["pointer"], "/stage_limits/depth", "{result}");
    request["stage_limits"] = json!({"s1.input_bytes":"1048576"});
    fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let result = fixture.execute(&[]);
    assert_eq!(result.outcome.code, 0, "{}", report(&result));
    assert_eq!(
        result.outputs["V1-TOOL-004-operation"],
        *fixture.expected_output.as_ref().unwrap()
    );
}

#[test]
#[trace("TC-1325", "FR-350-AC-16")]
fn replay_corpus_keeps_noncanonical_package_bytes_for_the_native_reader() {
    let fixture = replay_fixture();
    let path = fixture.corpus.join("inputs/request.json");
    let mut bytes = fs::read(&path).unwrap();
    let marker = b"\"package\":{";
    let position = bytes
        .windows(marker.len())
        .position(|window| window == marker)
        .expect("the original package member");
    bytes.insert(position + marker.len(), b' ');
    fs::write(&path, &bytes).unwrap();
    let result = report(&fixture.execute(&[]));
    let actual = &result["capabilities"][0]["vectors"][0]["actual"];
    assert_eq!(
        actual["code"], "noncanonical_wire",
        "the corpus adapter must not repair the offered raw package: {result}"
    );
    assert_eq!(actual["locus"]["pointer"], "/package", "{result}");
    assert_ne!(actual["cause"], "corpus-decode", "{result}");
}

#[test]
#[trace("TC-1325", "FR-350-AC-16")]
fn absent_provision_authority_is_corpus_decode_without_path_inference() {
    let fixture = replay_fixture();
    let path = fixture.corpus.join("inputs/request.json");
    let mut request: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    request["byte_provision"][0]
        .as_object_mut()
        .unwrap()
        .remove("authority");
    fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let result = report(&fixture.execute(&[]));
    let actual = &result["capabilities"][0]["vectors"][0]["actual"];
    assert_eq!(actual["code"], "qualification_input", "{result}");
    assert_eq!(actual["cause"], "corpus-decode", "{result}");
    assert_eq!(actual["pointer"], "/byte_provision/0/authority", "{result}");
}

fn native_clause_fixture() -> Fixture {
    let source = "language \"ix:native\" edition \"1-draft\";\nprofile g = \"filament.state.graph/v1\";\nmodel M = \"qualification/items\";\ninvariant Cycle using g on M::Item at current { reaches(self, self, next) }\n";
    let expected = json!({"disposition":"value", "value": {
        "format":"filament-outcome/1", "operation":"monitor", "category":"success",
        "last_stage":"S6a", "artifacts":[], "diagnostics":[], "result":null,
        "items":[{"request_index":0, "clause":"Cycle", "category":"success",
            "result":"tested", "cause":null, "axes":{"activation":"active",
                "execution":"completed", "settlement":"closed-scope", "truth":"true"}}]
    }});
    let mut fixture = Fixture::new("runtime", "run", source, expected);
    fixture.file(
        "model",
        "inputs/model.native",
        br#"language "ix:native" edition "1-draft";
domain "qualification/items";
object Item identity (id) { id: Integer; next: Item?; }
population items: Item;
"#,
    );
    fixture.file("object-context", "inputs/current.json", &serde_json::to_vec(&json!({
        "format":"filament.state.snapshot/v1", "identity":{"authority":"agent-ix","identity":"qualification/current"},
        "observation":"current", "anchor":{"kind":"handler","name":"validate"},
        "model":{"identity":"qualification/items"}, "populations":[{
            "population":"ix://qualification/items/items", "complete":true,
            "objects":[{"key":"a", "type":"ix://qualification/items/Item", "fields":{
                "id":{"integer":"1"}, "next":{"present":{"reference":{"population":"ix://qualification/items/items","key":"a"}}}
            }}]
        }]
    })).unwrap());
    fixture.file("input", "inputs/run.json", &serde_json::to_vec(&json!({
        "format":"native-run/1", "request":{
            "models":[{"format":"native-model-unit/1", "source":{
                "authority":"agent-ix", "identity":"qualification/model", "document":"model", "formal_revision":1, "file":"model.native"
            }}], "program":{"source":{
                "authority":"agent-ix", "identity":"qualification/authored-unit", "document":"unit", "formal_revision":1, "file":"unit.native"
            }}, "clause":{
                "selection":{"clause":{"name":"Cycle", "observation":"current",
                    "self":{"population":"ix://qualification/items/items", "key":"a"},
                    "anchor":{"kind":"handler","name":"validate"}}},
                "observations":{"current":"current.json"}
            }
        }
    })).unwrap());
    fixture
}

#[test]
#[trace("FR-353-AC-6", "FR-567-AC-10")]
fn native_analysis_without_host_refuses_before_vector_input_is_read() {
    let fixture = Fixture::new(
        "runtime",
        "analyze",
        COUNTER,
        json!({"disposition":"value", "value":null}),
    );
    fixture.write();
    fs::remove_file(fixture.corpus.join("inputs/unit.native")).unwrap();
    for text in [false, true] {
        let mut operands = vec![
            OsString::from("--corpus"),
            fixture.corpus.clone().into_os_string(),
        ];
        if text {
            operands.push(OsString::from("--text"));
        }
        for result in [
            qualify(&fixture.fspec, operands.clone()),
            fsl_qualification::qualification::execute_with_fspec(&fixture.fspec, &operands),
        ] {
            let error = match result {
                Err(error) => error,
                Ok(execution) => panic!(
                    "missing host returned a report: {}",
                    execution.outcome.stdout
                ),
            };
            assert!(matches!(
                error,
                fsl_qualification::error::Error::QualificationHostRefusal {
                    cause: fsl_qualification::error::QualificationCause::MissingAnalysisHost,
                    locus: fsl_qualification::error::QualificationLocus::AnalysisHost,
                }
            ));
            assert_eq!(error.code(), fsl_qualification::error::Code::Qualification);
            assert_eq!(error.exit_code(), 2);
        }
    }
}

#[test]
#[trace("FR-350-AC-26")]
fn native_clause_envelope_matches_and_item_mutations_fail_with_null_result() {
    let mut fixture = native_clause_fixture();
    let success = fixture.execute(&[]);
    assert_eq!(
        report(&success)["counts"]["passed"],
        1,
        "{}",
        success.outcome.stdout
    );
    assert!(report(&success)["parts"]
        .as_array()
        .unwrap()
        .iter()
        .any(|part| part["part"] == "parity" && part["result"] == "passed"));
    let bytes = &success.outputs["V1-TOOL-004-operation"];
    let actual: Value = serde_json::from_slice(bytes).unwrap();
    assert_eq!(actual, fixture.value["vectors"][0]["expected"]["value"]);
    for (pointer, wrong) in [
        ("/items/0/axes/truth", json!("false")),
        ("/items/0/axes/settlement", json!("open")),
        ("/items/0/result", json!("violated")),
        ("/diagnostics", json!([{"code":"planted"}])),
        ("/artifacts", json!([{"identity":"planted-provenance"}])),
    ] {
        let mut expected = actual.clone();
        *expected.pointer_mut(pointer).unwrap() = wrong;
        fixture.value["vectors"][0]["expected"]["value"] = expected;
        let failed = fixture.execute(&[]);
        assert_eq!(
            failed.outcome.code, 1,
            "{pointer}: {}",
            failed.outcome.stdout
        );
        assert_eq!(
            report(&failed)["capabilities"][0]["vectors"][0]["outcome"],
            "failed"
        );
        assert_eq!(
            report(&failed)["capabilities"][0]["vectors"][0]["actual"],
            actual
        );
    }
}

#[test]
#[trace("FR-350-AC-26")]
fn native_clause_rejects_unlisted_missing_and_unsafe_dependencies() {
    for path in [
        "inputs/unit.native",
        "inputs/model.native",
        "inputs/current.json",
    ] {
        for missing in [false, true] {
            let mut fixture = native_clause_fixture();
            if missing {
                fs::remove_file(fixture.corpus.join(path)).unwrap();
            } else {
                fixture.value["vectors"][0]["input"]["files"]
                    .as_array_mut()
                    .unwrap()
                    .retain(|file| file["path"] != path);
            }
            let failed = fixture.execute(&[]);
            assert_eq!(
                report(&failed)["capabilities"][0]["vectors"][0]["outcome"],
                "tool-failure",
                "{path}: {}",
                failed.outcome.stdout
            );
            assert!(failed.outputs.is_empty());
        }
    }
    for path in ["../current.json", "/etc/hostname"] {
        let fixture = native_clause_fixture();
        let request_path = fixture.corpus.join("inputs/run.json");
        let mut request: Value = serde_json::from_slice(&fs::read(&request_path).unwrap()).unwrap();
        request["request"]["clause"]["observations"]["current"] = json!(path);
        fs::write(request_path, serde_json::to_vec(&request).unwrap()).unwrap();
        let failed = fixture.execute(&[]);
        assert_eq!(
            report(&failed)["capabilities"][0]["vectors"][0]["outcome"],
            "tool-failure",
            "{}",
            failed.outcome.stdout
        );
    }
}

#[test]
#[trace("FR-350-AC-26")]
fn native_clause_rejects_ambiguous_requests_and_preserves_caller_limits() {
    for call in [false, true] {
        let mut fixture = native_clause_fixture();
        if call {
            fixture.run_call(json!([]), json!({}));
        } else {
            let bytes = fs::read(fixture.corpus.join("inputs/run.json")).unwrap();
            fixture.file("input", "inputs/other.json", &bytes);
        }
        let failed = fixture.execute(&[]);
        assert_eq!(
            report(&failed)["capabilities"][0]["vectors"][0]["outcome"],
            "tool-failure",
            "{}",
            failed.outcome.stdout
        );
    }
    let fixture = native_clause_fixture();
    let limited = fixture.execute(&["--limit", "s3.nodes=0"]);
    assert_eq!(
        report(&limited)["capabilities"][0]["vectors"][0]["outcome"],
        "incomplete",
        "{}",
        limited.outcome.stdout
    );
    let actual = &report(&limited)["capabilities"][0]["vectors"][0]["actual"];
    assert_eq!(
        actual["items"][0]["cause"],
        json!({"code":"stage_limit_exceeded", "kind":"node-count-exceeded"}),
        "{actual}"
    );
}

#[test]
#[trace("FR-350-AC-26")]
fn native_request_excluded_families_refuse_before_loading_or_negotiation() {
    // `verification_plan`, `synthesis` and `model_based_test` select the
    // specialized-run route (FR-350-AC-37, FR-350-AC-42), not an excluded family.
    // `tl_lowering` has distinct intake (FR-350-AC-77/78); qualification-owned
    // controls check its mixed selectors and host-preflight precedence.
    for (member, value) in [
        ("items", json!([])),
        (
            "export",
            json!({"observer":"symbolic-transition-system/v1"}),
        ),
        ("requirements", json!({"backend":"not-a-backend"})),
        ("refinement_transfer", json!({})),
        ("export_evidence", json!({})),
        ("future_route", json!({})),
    ] {
        let fixture = native_clause_fixture();
        let path = fixture.corpus.join("inputs/run.json");
        let mut request: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        request["request"][member] = value;
        request["request"]["program"]["source"]["file"] = json!("unlisted.native");
        fs::write(path, serde_json::to_vec(&request).unwrap()).unwrap();
        let failed = fixture.execute(&[]);
        let actual = report(&failed)["capabilities"][0]["vectors"][0]["actual"].clone();
        assert_eq!(actual["cause"], "corpus-decode", "{actual}");
        assert_eq!(actual["pointer"], "/request", "{actual}");
        assert!(
            actual["message"]
                .as_str()
                .unwrap()
                .contains("without analysis requirements"),
            "{actual}"
        );
    }
}

#[test]
#[trace("FR-350-AC-26")]
fn native_function_request_compares_the_full_execute_envelope() {
    let expected = json!({"disposition":"value", "value":{
        "format":"filament-outcome/1", "operation":"execute", "category":"success",
        "last_stage":"S6a", "artifacts":[], "diagnostics":[], "items":[],
        "result":{"kind":"completed", "value":{"type":"integer", "value":"12"}}
    }});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, expected);
    fixture.file("input", "inputs/run.json", &serde_json::to_vec(&json!({
        "format":"native-run/1", "request":{
            "models":[], "program":{"source":{
                "authority":"agent-ix", "identity":"qualification/digits", "document":"unit", "formal_revision":1, "file":"unit.native"
            }}, "call":{"function":"digits", "arguments":[
                {"parameter":"y", "value":{"type":"integer", "value":"2"}},
                {"parameter":"x", "value":{"type":"integer", "value":"1"}}
            ]}
        }
    })).unwrap());
    let success = fixture.execute(&[]);
    assert_eq!(
        report(&success)["counts"]["passed"],
        1,
        "{}",
        success.outcome.stdout
    );
    assert!(report(&success)["parts"]
        .as_array()
        .unwrap()
        .iter()
        .any(|part| part["part"] == "parity" && part["result"] == "passed"));
    let actual: Value = serde_json::from_slice(&success.outputs["V1-TOOL-004-operation"]).unwrap();
    assert_eq!(actual, fixture.value["vectors"][0]["expected"]["value"]);
    let path = fixture.corpus.join("inputs/run.json");
    let mut request: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    request["request"]["call"]["requirements"] = json!([]);
    fs::write(path, serde_json::to_vec(&request).unwrap()).unwrap();
    let refused = fixture.execute(&[]);
    assert_eq!(
        report(&refused)["capabilities"][0]["vectors"][0]["outcome"],
        "tool-failure",
        "{}",
        refused.outcome.stdout
    );
    assert_eq!(
        report(&refused)["capabilities"][0]["vectors"][0]["actual"]["pointer"],
        "/request"
    );
}

#[test]
#[trace("FR-350-AC-26")]
fn native_function_diagnostics_keep_the_authored_source_identity() {
    let fixture = native_clause_fixture();
    let path = fixture.corpus.join("inputs/run.json");
    let mut request: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    request["request"].as_object_mut().unwrap().remove("clause");
    request["request"]["call"] = json!({"function":"digits", "arguments":[]});
    fs::write(path, serde_json::to_vec(&request).unwrap()).unwrap();
    fs::write(fixture.corpus.join("inputs/unit.native"),
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction digits using v(): Integer pure { }\n"
    ).unwrap();
    let failed = fixture.execute(&[]);
    let actual = report(&failed)["capabilities"][0]["vectors"][0]["actual"].clone();
    assert_eq!(actual["category"], "refusal", "{actual}");
    assert!(
        actual["diagnostics"]
            .to_string()
            .contains("qualification/authored-unit"),
        "{actual}"
    );
}

#[test]
#[trace("FR-350-AC-26")]
fn native_malformed_request_candidates_never_fall_back_to_legacy_calls() {
    let malformed = br#"{"format":"native-run/1","request":{},"request":{}}"#;
    let expected = json!({"disposition":"value","value":{"kind":"completed","value":{"type":"integer","value":"12"}}});
    let mut legacy = Fixture::new("runtime", "run", COUNTER, expected);
    legacy.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({}),
    );
    legacy.file("input", "inputs/malformed.json", malformed);
    let mut native = native_clause_fixture();
    native.file("input", "inputs/malformed.json", malformed);
    for fixture in [legacy, native] {
        let failed = fixture.execute(&[]);
        let vector = report(&failed)["capabilities"][0]["vectors"][0].clone();
        assert_eq!(vector["outcome"], "tool-failure", "{vector}");
        assert_eq!(vector["actual"]["cause"], "corpus-decode", "{vector}");
        assert_eq!(
            vector["actual"]["pointer"], "inputs/malformed.json",
            "{vector}"
        );
        assert!(failed.outputs.is_empty());
    }
}

#[test]
#[trace("FR-350-AC-26")]
fn native_request_mode_rejects_argv_and_package_dispatch_before_routing() {
    for verb in ["version", "check"] {
        let fixture = native_clause_fixture();
        let path = fixture.corpus.join("inputs/run.json");
        let mut request: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        request["argv"] = json!([verb]);
        fs::write(path, serde_json::to_vec(&request).unwrap()).unwrap();
        let failed = fixture.execute(&[]);
        let actual = report(&failed)["capabilities"][0]["vectors"][0]["actual"].clone();
        assert_eq!(actual["cause"], "corpus-decode", "{actual}");
        assert_eq!(actual["pointer"], "/request", "{actual}");
    }
    let fixture = native_clause_fixture();
    let path = fixture.corpus.join("inputs/run.json");
    let mut request: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    request["request"]
        .as_object_mut()
        .unwrap()
        .remove("program");
    request["request"]["package"] = json!({"directory":"/unlisted-handoff"});
    fs::write(path, serde_json::to_vec(&request).unwrap()).unwrap();
    let failed = fixture.execute(&[]);
    let actual = report(&failed)["capabilities"][0]["vectors"][0]["actual"].clone();
    assert_eq!(actual["cause"], "corpus-decode", "{actual}");
    assert_eq!(actual["pointer"], "/request", "{actual}");
}

#[test]
#[trace("FR-350-AC-26", "FR-563-AC-18")]
fn native_matching_refusal_envelope_uses_only_the_existing_parity_exception() {
    let envelope = json!({
        "format":"filament-outcome/1", "operation":"execute", "category":"refusal",
        "last_stage":"S6a", "items":[], "artifacts":[], "result":null,
        "diagnostics":[{"cause":null, "code":"missing_declaration", "details":{"function":"absent"},
            "locus":null, "message":"no function named absent is declared"}]
    });
    let expected = json!({"disposition":"value", "value":envelope});
    let mut fixture = Fixture::new("runtime", "run", COUNTER, expected.clone());
    let request = json!({"format":"native-run/1", "request":{
        "models":[], "program":{"source":{"file":"unit.native", "authority":"agent-ix",
            "identity":"qualification/refusal", "document":"unit", "formal_revision":1}},
        "call":{"function":"absent", "arguments":[]}
    }});
    fixture.file(
        "input",
        "inputs/run.json",
        &serde_json::to_vec(&request).unwrap(),
    );
    let parity_passed = |execution: &fsl_qualification::qualification::Execution| {
        report(execution)["parts"]
            .as_array()
            .unwrap()
            .iter()
            .any(|part| part["part"] == "parity" && part["result"] == "passed")
    };
    let matched = fixture.execute(&[]);
    assert_eq!(
        report(&matched)["counts"]["passed"],
        1,
        "{}",
        matched.outcome.stdout
    );
    let actual: Value = serde_json::from_slice(&matched.outputs["V1-TOOL-004-operation"]).unwrap();
    assert_eq!(actual, envelope);
    assert!(parity_passed(&matched), "{}", matched.outcome.stdout);

    fixture.value["vectors"][0]["expected"]["value"]["diagnostics"][0]["message"] =
        json!("different oracle");
    let mismatch = fixture.execute(&[]);
    assert_eq!(
        report(&mismatch)["capabilities"][0]["vectors"][0]["outcome"],
        "failed",
        "{}",
        mismatch.outcome.stdout
    );
    assert_eq!(
        report(&mismatch)["capabilities"][0]["vectors"][0]["actual"],
        envelope
    );
    for (member, wrong) in [("format", "ordinary-record/1"), ("category", "success")] {
        fixture.value["vectors"][0]["expected"] = expected.clone();
        fixture.value["vectors"][0]["expected"]["value"][member] = json!(wrong);
        let failed = fixture.execute(&[]);
        assert!(!parity_passed(&failed), "{}", failed.outcome.stdout);
    }

    let mut legacy = Fixture::new("runtime", "run", COUNTER, expected.clone());
    legacy.file(
        "call",
        "inputs/call.json",
        br#"{"function":"absent","arguments":[],"accounting":{}}"#,
    );
    let record_value = legacy.execute(&[]);
    assert!(
        !parity_passed(&record_value),
        "legacy records retain value semantics: {}",
        record_value.outcome.stdout
    );

    fixture.value["vectors"][0]["expected"] = expected;
    let mut unlisted = request;
    unlisted["request"]["program"]["source"]["file"] = json!("unlisted.native");
    fs::write(
        fixture.corpus.join("inputs/run.json"),
        serde_json::to_vec(&unlisted).unwrap(),
    )
    .unwrap();
    let non_excusable = fixture.execute(&[]);
    assert_eq!(report(&non_excusable)["counts"]["tool-failure"], 1);
    assert!(
        !parity_passed(&non_excusable),
        "{}",
        non_excusable.outcome.stdout
    );
}
