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

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};

use ix_trace_rs::trace;
use serde_json::{json, Value};
use tempfile::TempDir;

const COUNTER: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction digits using v(x: Int[0,9], y: Int[0,9]): Integer pure { x * 10 + y }\n";
const FALSE: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction negative using v(x: Int[0,9]): Boolean pure { x < 0 }\n";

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
    let (document, root, items) = xtask::qualify::assess_native_outcome(&value);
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
    let (document, root, items) = xtask::qualify::assess_native_outcome(&value);
    assert!(matches!(
        document,
        Ok(Err(fsl_replay::OutcomeReadError::Schema { .. }))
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
            use fsl_command::unique_json::{self, Deep};
            use fsl_replay::{
                BackendId, Operation, OutcomeDocument, OutcomeItem, RequestIndex, TerminalRecord,
                UnavailabilityCause,
            };

            let item = OutcomeItem::from_terminal(&TerminalRecord::unsupported(
                RequestIndex::new(0),
                BackendId::new("fsl-en-5"),
                UnavailabilityCause::SolverAbsent,
            ));
            let document = OutcomeDocument::new(Operation::Analyze, None, Category::Unsupported)
                .with_empty_analyze_members()
                .with_items(vec![item]);
            let shallow = document
                .to_bytes()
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

            let (assessed, root, items) = xtask::qualify::assess_native_outcome(&oracle);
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
        let value = json!({
            "contract_version":"filament.conformance-corpus/v1",
            "vectors":[{"id":"V1-TOOL-004-operation", "capability_id":"V1-TOOL-004", "class":"positive", "subject":{"consumer_type":subject,"operation":operation}, "applicability":{"consumer_types":[subject]}, "input":{"files":[{"kind":"source","path":"inputs/unit.native"}]}, "expected":expected}],
            "results":[], "coverage":{"primary":[{"capability_id":"V1-TOOL-004","applicability":{"consumer_types":[subject],"semantic_profiles":["filament.value.complete/v1"]}}],"criteria_rollups":[],"consumer_rollups":[]}
        });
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
        fs::write(
            self.corpus.join("complete-v1.json"),
            serde_json_canonicalizer::to_vec(&self.value).unwrap(),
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

    fn execute(&self, extra: &[&str]) -> xtask::qualification::Execution {
        self.write();
        let mut args = vec![
            OsString::from("--corpus"),
            self.corpus.clone().into_os_string(),
        ];
        args.extend(extra.iter().map(OsString::from));
        qualify(&self.fspec, args).expect("the fixture corpus is valid")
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

/// Qualification as the command runs it, with few generated parity units,
/// because these tests assert nothing about them.
fn qualify(
    fspec: &Path,
    operands: Vec<OsString>,
) -> xtask::error::Result<xtask::qualification::Execution> {
    xtask::qualify::execute(&xtask::qualify::QualifyInputs {
        fspec: fspec.to_path_buf(),
        operands,
        matrix: None,
        parity: None,
        parity_count: Some(8),
        inventory: None,
        policy_bindings: None,
    })
}

fn report(execution: &xtask::qualification::Execution) -> Value {
    serde_json::from_str(&execution.outcome.stdout).unwrap()
}

/// A structurally valid Required exception cannot target an ordinary oracle.
#[cfg(feature = "test-support")]
#[test]
#[trace("FR-350-AC-29", "FR-353-AC-8", "FSpec-FR-336-AC-14")]
fn required_policy_nonunsupported_target_refuses_before_vector_execution() {
    use filament_specification::{
        CapabilityClass, ConformancePolicyBinding, CorpusConsumerType, CorpusSubject, TicketKey,
        UnsupportedVectorPolicy,
    };

    const CORPUS: &str = "proposals/conformance-corpus-v1/fixtures/complete-v1.json";
    // The existing class-count fixture's real, unsupported finite-profile form.
    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nprofile t = \"filament.temporal.event-position.false-extension/v1\";\nrecord Reading { level: Int[0,9]; }\ntemporal Watch using t over (r: Reading) clock \"events\" on origin { eventually holds(r.level = 2) }\n";
    let mut fixture = Fixture::new(
        "language",
        "compile",
        SOURCE,
        json!({"disposition":"refusal", "code":"unsupported_construct", "cause":"expression-form"}),
    );
    let capability = filament_specification::V1_CAPABILITIES
        .iter()
        .find(|capability| capability.id == "V1-TEMP-001")
        .copied()
        .expect("the selected standard publishes the Required eventually capability");
    assert_eq!(capability.class, CapabilityClass::Required);

    // A real public compile establishes the baseline pair independently of
    // qualification policy, reports, parity and this test's oracle mutation.
    let compile = json!({"format":"native-compile/1", "request":{
        "models":[], "program":{"source":{
            "file":"inputs/unit.native", "authority":"fixture",
            "identity":"required-policy-source", "document":"RequiredPolicy",
            "formal_revision":1
        }}
    }});
    let compile_path = fixture.corpus.join("baseline-compile.json");
    fs::write(&compile_path, serde_json::to_vec(&compile).unwrap()).unwrap();
    let refusal = match fsl_command::command::compile_outcome(&compile_path) {
        Err(refusal) => refusal.value().expect("the public refusal serializes"),
        Ok(_) => panic!("the finite profile cannot admit this unbounded eventually form"),
    };
    assert_eq!(refusal["code"], "unsupported_construct", "{refusal}");
    assert_eq!(refusal["cause"], "expression-form", "{refusal}");
    assert!(
        fsl_foundation::diagnostic::Code::from_code("unsupported_construct")
            .unwrap()
            .is_unsupported()
    );

    // Put the fixture at the binding's exact repository-relative corpus path.
    fixture.corpus = fixture.fspec.join(CORPUS).parent().unwrap().to_path_buf();
    fs::create_dir_all(fixture.corpus.join("inputs")).unwrap();
    fs::write(fixture.corpus.join("inputs/unit.native"), SOURCE).unwrap();
    fixture.value["vectors"][0]["id"] = json!("required-unsupported");
    fixture.value["vectors"][0]["capability_id"] = json!(capability.id);
    fixture.value["vectors"][0]["class"] = json!("refusal");
    fixture.value["coverage"]["primary"][0]["capability_id"] = json!(capability.id);

    // Only the expected disposition changes: it is still closed schema data,
    // but the operation catalog classifies it as an ordinary typed refusal.
    fixture.value["vectors"][0]["expected"] =
        json!({"disposition":"refusal", "code":"ill_typed", "cause":"type-mismatch"});
    let schema: Value = serde_json::from_slice(
        filament_specification::published_file("proposals/conformance-corpus-v1/schema.json")
            .unwrap(),
    )
    .unwrap();
    let package: Value = serde_json::from_slice(
        filament_specification::published_file("proposals/checked-package-v2/schema.json").unwrap(),
    )
    .unwrap();
    let validator = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .with_document("urn:filament:checked-package:v2".to_owned(), package)
        .compile(&schema)
        .unwrap();
    assert!(
        validator.is_valid(&fixture.value),
        "the fixture must be well formed"
    );
    assert!(!fsl_foundation::diagnostic::Code::from_code("ill_typed")
        .unwrap()
        .is_unsupported());
    fixture.write();

    let inventory = [capability];
    let bindings = [ConformancePolicyBinding {
        corpus: CORPUS,
        vector_id: "required-unsupported",
        capability_id: capability.id,
        subject: CorpusSubject {
            consumer_type: CorpusConsumerType::Language,
            operation: "compile",
        },
        policy: UnsupportedVectorPolicy::RequiredException {
            ticket: TicketKey::parse("QSL-2049").unwrap(),
        },
    }];
    let interpreter = fsl_eval::execution::Interpreter;
    let result = xtask::qualify::execute(&xtask::qualify::QualifyInputs {
        fspec: fixture.fspec.clone(),
        operands: vec![
            "--corpus".into(),
            fixture.corpus.as_os_str().to_owned(),
            "--capability".into(),
            capability.id.into(),
        ],
        matrix: Some(Vec::new()),
        parity: Some(xtask::qualify::ParityTestOverride {
            reference: &interpreter,
            backends: Vec::new(),
        }),
        parity_count: Some(8),
        inventory: Some(&inventory),
        policy_bindings: Some(&bindings),
    });
    let error = match result {
        Err(error) => error,
        Ok(execution) => panic!(
            "non-unsupported policy target executed instead of refusing preflight: {}",
            execution.outcome.stdout
        ),
    };
    assert_eq!(error.code(), xtask::error::Code::Qualification);
    assert_eq!(error.exit_code(), 2);
    let diagnostic: Value = serde_json::from_str(&error.to_string())
        .expect("the policy preflight refusal retains its diagnostic assessment");
    assert_eq!(diagnostic["cause"], "non-unsupported-policy-target");
    assert_eq!(
        diagnostic["locus"],
        format!("{CORPUS}#required-unsupported")
    );
    assert!(diagnostic.get("assessment").is_some());
    assert!(diagnostic.get("verdict").is_none());
    assert!(diagnostic.get("coverage").is_none());
}

#[cfg(feature = "test-support")]
fn guard_fixture_execution(
    fixture: &Fixture,
    inventory: &[filament_specification::InventoryCapability<'_>],
    bindings: &[filament_specification::ConformancePolicyBinding<'_>],
    scope: &[&str],
) -> xtask::error::Result<xtask::qualification::Execution> {
    fixture.write();
    let mut operands = vec!["--corpus".into(), fixture.corpus.as_os_str().to_owned()];
    for capability in scope {
        operands.extend(["--capability".into(), (*capability).into()]);
    }
    let interpreter = fsl_eval::execution::Interpreter;
    xtask::qualify::execute(&xtask::qualify::QualifyInputs {
        fspec: fixture.fspec.clone(),
        operands,
        matrix: Some(Vec::new()),
        parity: Some(xtask::qualify::ParityTestOverride {
            reference: &interpreter,
            backends: Vec::new(),
        }),
        parity_count: Some(8),
        inventory: Some(inventory),
        policy_bindings: Some(bindings),
    })
}

#[cfg(feature = "test-support")]
#[test]
#[trace("FR-351-AC-5", "FR-352-AC-9", "FR-353-AC-9", "FR-350-AC-29")]
fn required_guard_exact_exception_keeps_gap_ticket_oracle_and_class_counts() {
    use filament_specification::{
        ConformancePolicyBinding, CorpusConsumerType, CorpusSubject, TicketKey,
        UnsupportedVectorPolicy,
    };
    const CORPUS: &str = "proposals/conformance-corpus-v1/fixtures/complete-v1.json";
    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nprofile t = \"filament.temporal.event-position.false-extension/v1\";\nrecord Reading { level: Int[0,9]; }\ntemporal Watch using t over (r: Reading) clock \"events\" on origin { eventually holds(r.level = 2) }\n";
    let capability = *filament_specification::V1_CAPABILITIES
        .iter()
        .find(|row| row.id == "V1-TEMP-001")
        .unwrap();
    assert_eq!(
        capability.class,
        filament_specification::CapabilityClass::Required
    );
    let mut fixture = Fixture::new(
        "language",
        "compile",
        SOURCE,
        json!({"disposition":"refusal", "code":"unsupported_construct", "cause":"expression-form"}),
    );
    fixture.corpus = fixture.fspec.join(CORPUS).parent().unwrap().to_path_buf();
    fs::create_dir_all(fixture.corpus.join("inputs")).unwrap();
    fs::write(fixture.corpus.join("inputs/unit.native"), SOURCE).unwrap();
    fixture.value["vectors"][0]["id"] = json!("required-unsupported");
    fixture.value["vectors"][0]["capability_id"] = json!(capability.id);
    fixture.value["vectors"][0]["class"] = json!("refusal");
    fixture.value["coverage"]["primary"][0]["capability_id"] = json!(capability.id);
    let inventory = [capability];
    let bindings = [ConformancePolicyBinding {
        corpus: CORPUS,
        vector_id: "required-unsupported",
        capability_id: capability.id,
        subject: CorpusSubject {
            consumer_type: CorpusConsumerType::Language,
            operation: "compile",
        },
        policy: UnsupportedVectorPolicy::RequiredException {
            ticket: TicketKey::parse("QSL-2049").unwrap(),
        },
    }];
    let first = guard_fixture_execution(&fixture, &inventory, &bindings, &[capability.id]).unwrap();
    let actual = report(&first);
    assert_eq!(first.outcome.code, 1, "{actual}");
    assert_eq!(actual["capabilities"][0]["outcome"], "unsupported");
    assert_eq!(actual["capabilities"][0]["vectors"][0]["outcome"], "passed");
    assert_eq!(
        actual["capabilities"][0]["vector_counts"]["refusal"],
        selected_class_counts(1, 1, 0, [1, 0, 0, 0, 0])
    );
    assert_eq!(
        actual["required_gaps"],
        json!([{"capability_id":capability.id,"vector_id":"required-unsupported","kind":"unserved-root","basis":"actual","item_index":null,"ticket":"QSL-2049"}])
    );
    assert_eq!(
        first.outcome.stdout,
        guard_fixture_execution(&fixture, &inventory, &bindings, &[capability.id])
            .unwrap()
            .outcome
            .stdout
    );
    let removed =
        report(&guard_fixture_execution(&fixture, &inventory, &[], &[capability.id]).unwrap());
    assert_eq!(removed["required_gaps"][0]["ticket"], Value::Null);
    assert_eq!(removed["capabilities"][0]["outcome"], "unsupported");
    fixture.value["vectors"][0]["expected"]["cause"] = json!("type-mismatch");
    let mutated = report(
        &guard_fixture_execution(&fixture, &inventory, &bindings, &[capability.id]).unwrap(),
    );
    assert_ne!(
        mutated["capabilities"][0]["vectors"][0]["outcome"],
        "passed"
    );
    assert_eq!(mutated["required_gaps"][0]["ticket"], Value::Null);
}

#[cfg(feature = "test-support")]
#[test]
#[trace("FR-351-AC-6", "FR-352-AC-7", "FR-353-AC-7", "FR-353-AC-8")]
fn required_guard_full_inventory_default_and_scoped_verdicts_keep_same_gap() {
    let mut fixture = Fixture::new(
        "runtime",
        "run",
        COUNTER,
        json!({"disposition":"value","value":{"kind":"completed","value":{"type":"integer","value":"12"}}}),
    );
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({}),
    );
    let inventory = ["V1-TOOL-004", "V1-TEMP-001"].map(|id| {
        *filament_specification::V1_CAPABILITIES
            .iter()
            .find(|row| row.id == id)
            .unwrap()
    });
    let default = guard_fixture_execution(&fixture, &inventory, &[], &[]).unwrap();
    let selected = guard_fixture_execution(&fixture, &inventory, &[], &["V1-TOOL-004"]).unwrap();
    let default_report = report(&default);
    let selected_report = report(&selected);
    assert_eq!(default.outcome.code, 1, "{default_report}");
    assert_eq!(selected.outcome.code, 0, "{selected_report}");
    assert_eq!(
        default_report["coverage"],
        json!({"passed":1,"in_scope":1,"percent":100.0})
    );
    assert_eq!(default_report["coverage"], selected_report["coverage"]);
    assert_eq!(
        default_report["full_inventory"],
        selected_report["full_inventory"]
    );
    assert_eq!(
        default_report["full_inventory"],
        json!({"status":"incomplete","gaps":[{"capability_id":"V1-TEMP-001","reason":"missing-primary","instance_path":"/coverage/primary"}]})
    );
    assert_eq!(
        default_report["parts"][0]["failures"],
        json!(["inventory/V1-TEMP-001/missing-primary"])
    );
    assert!(default_report.get("qualification").is_none());
    assert!(selected_report.get("qualification").is_none());
    fixture.value["coverage"]["primary"][0]["applicability"]
        .as_object_mut()
        .unwrap()
        .remove("consumer_types");
    let error = match guard_fixture_execution(&fixture, &inventory, &[], &["V1-TOOL-004"]) {
        Err(error) => error,
        Ok(_) => panic!("invalid applicability cannot execute"),
    };
    assert_eq!(error.exit_code(), 2);
    let refusal: Value = serde_json::from_str(&error.to_string()).unwrap();
    let gaps = refusal["assessment"]["full_inventory"]["gaps"]
        .as_array()
        .unwrap();
    assert!(gaps.iter().any(|gap| gap["capability_id"] == "V1-TOOL-004"
        && gap["reason"] == "invalid-applicability"
        && gap["instance_path"] == "/coverage/primary/0/applicability/consumer_types"));
    assert!(refusal.get("coverage").is_none());
    assert!(refusal.get("verdict").is_none());
}

#[cfg(feature = "test-support")]
#[test]
#[trace(
    "FR-350-AC-28",
    "FR-350-AC-30",
    "FR-351-AC-5",
    "FR-352-AC-8",
    "FR-353-AC-8"
)]
fn required_guard_unknown_expected_item_retains_non_first_known_gap_without_execution() {
    use filament_specification::{
        ConformancePolicyBinding, CorpusConsumerType, CorpusSubject, TicketKey,
        UnsupportedVectorPolicy,
    };
    const CORPUS: &str = "proposals/conformance-corpus-v1/fixtures/guard-native/complete-v1.json";
    let capability = *filament_specification::V1_CAPABILITIES
        .iter()
        .find(|row| row.id == "V1-TEMP-001")
        .unwrap();
    let mut fixture = native_clause_fixture();
    let original = fixture.corpus.clone();
    fixture.corpus = fixture.fspec.join(CORPUS).parent().unwrap().to_path_buf();
    for file in fixture.value["vectors"][0]["input"]["files"]
        .as_array()
        .unwrap()
    {
        let path = Path::new(file["path"].as_str().unwrap());
        fs::create_dir_all(fixture.corpus.join(path).parent().unwrap()).unwrap();
        fs::copy(original.join(path), fixture.corpus.join(path)).unwrap();
    }
    fixture.value["vectors"][0]["id"] = json!("known-and-unknown");
    fixture.value["vectors"][0]["capability_id"] = json!(capability.id);
    fixture.value["coverage"]["primary"][0]["capability_id"] = json!(capability.id);
    let items = fixture.value["vectors"][0]["expected"]["value"]["items"]
        .as_array_mut()
        .unwrap();
    let mut unsupported = items[0].clone();
    unsupported["category"] = json!("unsupported");
    let mut unknown = items[0].clone();
    unknown["category"] = json!("not-a-category");
    items.extend([unsupported, unknown]);
    let bindings = [ConformancePolicyBinding {
        corpus: CORPUS,
        vector_id: "known-and-unknown",
        capability_id: capability.id,
        subject: CorpusSubject {
            consumer_type: CorpusConsumerType::Runtime,
            operation: "run",
        },
        policy: UnsupportedVectorPolicy::RequiredException {
            ticket: TicketKey::parse("QSL-2049").unwrap(),
        },
    }];
    let error = match guard_fixture_execution(&fixture, &[capability], &bindings, &[capability.id])
    {
        Err(error) => error,
        Ok(_) => panic!("unknown expected native category must refuse preflight"),
    };
    let refusal: Value = serde_json::from_str(&error.to_string()).unwrap();
    assert_eq!(refusal["cause"], "unclassified-expected-outcome");
    assert_eq!(
        refusal["assessment"]["required_gaps"],
        json!([
            {"capability_id":capability.id,"vector_id":"known-and-unknown","kind":"unserved-item","basis":"expected","item_index":1,"ticket":"QSL-2049"},
            {"capability_id":capability.id,"vector_id":"known-and-unknown","kind":"unclassified-outcome","basis":"expected","item_index":2,"ticket":"QSL-2049"}
        ])
    );
    assert_eq!(error.exit_code(), 2);
    assert!(refusal.get("verdict").is_none());
    assert!(refusal.get("coverage").is_none());
}

#[cfg(feature = "test-support")]
#[test]
#[trace("FR-350-AC-28", "FR-350-AC-29", "FR-353-AC-8")]
fn required_guard_ordinary_value_lookalike_never_becomes_native_permission() {
    use filament_specification::{
        ConformancePolicyBinding, CorpusConsumerType, CorpusSubject, TicketKey,
        UnsupportedVectorPolicy,
    };
    const CORPUS: &str = "proposals/conformance-corpus-v1/fixtures/guard-value/complete-v1.json";
    let capability = *filament_specification::V1_CAPABILITIES
        .iter()
        .find(|row| row.id == "V1-TEMP-001")
        .unwrap();
    let mut fixture = Fixture::new(
        "runtime",
        "run",
        COUNTER,
        json!({"disposition":"value", "value":{
            "format":"filament-outcome/1", "category":"unsupported", "items":[{"category":"unsupported"}]
        }}),
    );
    fixture.run_call(
        json!([{"kind":"integer","decimal":"1"},{"kind":"integer","decimal":"2"}]),
        json!({}),
    );
    let original = fixture.corpus.clone();
    fixture.corpus = fixture.fspec.join(CORPUS).parent().unwrap().to_path_buf();
    fs::create_dir_all(fixture.corpus.join("inputs")).unwrap();
    fs::copy(
        original.join("inputs/unit.native"),
        fixture.corpus.join("inputs/unit.native"),
    )
    .unwrap();
    fs::copy(
        original.join("inputs/call.json"),
        fixture.corpus.join("inputs/call.json"),
    )
    .unwrap();
    fixture.value["vectors"][0]["capability_id"] = json!(capability.id);
    fixture.value["coverage"]["primary"][0]["capability_id"] = json!(capability.id);
    let bindings = [ConformancePolicyBinding {
        corpus: CORPUS,
        vector_id: "V1-TOOL-004-operation",
        capability_id: capability.id,
        subject: CorpusSubject {
            consumer_type: CorpusConsumerType::Runtime,
            operation: "run",
        },
        policy: UnsupportedVectorPolicy::RequiredException {
            ticket: TicketKey::parse("QSL-2049").unwrap(),
        },
    }];
    let error = match guard_fixture_execution(&fixture, &[capability], &bindings, &[capability.id])
    {
        Err(error) => error,
        Ok(_) => panic!("ordinary typed values cannot grant native unsupported permission"),
    };
    let refusal: Value = serde_json::from_str(&error.to_string()).unwrap();
    assert_eq!(refusal["cause"], "non-unsupported-policy-target");
    assert_eq!(refusal["assessment"]["required_gaps"], json!([]));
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
    }
    fixture.value["vectors"] = json!(vectors);
    let first = fixture.execute(&[]);
    assert_eq!(first.outcome.code, 1, "{}", first.outcome.stdout);
    let actual = report(&first);
    assert_eq!(
        actual["counts"],
        json!({"passed":2,"failed":1,"tool-failure":0,"unsupported":0,"incomplete":0,"uncovered":1})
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
            // Matched whole-unsupported refusal of a Required capability with
            // no exception: passed in the counts, retained as a Required gap.
            ("refusal-pass", "passed"),
            ("refusal-unreadable", "tool-failure"),
            ("refusal-unsupported", "unsupported")
        ]
    );
    assert!(
        actual["required_gaps"]
            .as_array()
            .unwrap()
            .iter()
            .any(|gap| gap["vector_id"] == "refusal-pass"
                && gap["kind"] == "unserved-root"
                && gap["ticket"].is_null()),
        "{}",
        actual["required_gaps"]
    );
    assert_eq!(details[4]["id"], "refusal-unsupported");
    assert_eq!(details[4]["actual"]["code"], "unsupported_construct");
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
    assert_eq!(counts["refusal"], selected_class_counts(0, 0, 0, [0; 5]));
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
    let expected = fsl_replay::compile_package(
        fsl_replay::CompileUnit {
            source: fsl_foundation::SourceIdentity::new("agent-ix", "inputs/unit.native"),
            package_name: "qualification".into(),
            path: "inputs/unit.native",
            bytes: source.as_bytes(),
        },
        [model.as_slice()],
        &fsl_replay::DependencyInput::default(),
        fsl_replay::StageLimits::default(),
        fsl_replay::ReplayLimits::default(),
    )
    .expect("real model-backed compiler fixture");
    let mut fixture = Fixture::new(
        "language",
        "compile",
        source,
        json!({"disposition":"value","value":serde_json::from_slice::<Value>(expected.bytes()).unwrap()}),
    );
    fixture.file("model", "inputs/model.json", model);
    let admitted = fixture.execute(&[]);
    assert_eq!(admitted.outcome.code, 0, "{}", admitted.outcome.stdout);
    assert_eq!(admitted.outputs["V1-TOOL-004-operation"], expected.bytes());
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
        [],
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
        invocation: Some(fsl_replay::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "commits".to_owned(),
            revision: "a1".to_owned(),
        }),
        source_invocation: Some(fsl_replay::InvocationDocumentRef {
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
        &fsl_semantics::model::intake::PackageInput::default(),
        limits.spine.model,
        &cancel,
    )
    .expect("the function has no model imports")
    .into_value();
    let checked = spine::check_with_execution_points_and_source_inputs(
        &parsed,
        "qualification".to_owned(),
        &spine::StateClauseExecutionPoints::default(),
        spine::SourceInputs {
            check_mode: Some(filament_semantic_value::checking::CheckMode::Kernel),
            ..Default::default()
        },
        &models,
        &fsl_replay::DependencyInput::default(),
        limits.spine,
        &cancel,
    )
    .expect("the function body checks under Kernel")
    .into_value();
    let emitted = spine::package(&checked, spine::PackageLimits::default(), &cancel)
        .expect("the Kernel-checked function packages")
        .into_value();
    let graph = checked.package().graph();
    let function = graph.callable("negative").expect("the declared function");
    let parameter = graph
        .semantic_graph()
        .node(function.identity.clone())
        .and_then(|node| node.function_parameters())
        .expect("the checked function parameters")[0]
        .clone();
    let declaration = fsl_replay::OccurrenceKey::new(
        function.identity,
        fsl_replay::Origin::new(fsl_replay::Role::new("declaration"), 0),
    );
    let native_request = fsl_replay::PluginReplayContext::new(
        &checked,
        &emitted,
        &models,
        limits,
        fsl_replay::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "commits".to_owned(),
            revision: "a1".to_owned(),
        },
        fsl_replay::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "commits".to_owned(),
            revision: "a1".to_owned(),
        },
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
    let mut fixture = Fixture::new(
        "runtime",
        "replay",
        source,
        json!({"disposition":"value","value":null}),
    );
    let graph = fsl_replay::WireGraph::of_package_bytes(native_request.package.bytes()).unwrap();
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
        .expect("the function request selects an invocation");
    let source_invocation = native_request
        .source_invocation
        .as_ref()
        .expect("the input source independently selects the same invocation");
    let request = json!({
        "package":serde_json::from_slice::<Value>(native_request.package.bytes()).unwrap(),"profile_selections":[],"dependencies":[],
        "replay_target":{"members":{"function":"negative"},"arguments":false,"occurrence_key":{"node_id":node(declaration.node()),"role":declaration.origin().role().as_str(),"ordinal":declaration.origin().ordinal().to_string()},"over":null},
        "invocation":{"authority":invocation.authority,"identity":invocation.identity,"revision_namespace":invocation.revision_namespace,"revision":invocation.revision},
        "source":{"kind":"input","invocation":{"authority":source_invocation.authority,"identity":source_invocation.identity,"revision_namespace":source_invocation.revision_namespace,"revision":source_invocation.revision},"assignments":[{"parameter":node(&assignments[0].parameter),"value":{"kind":"integer","decimal":"1"}}]},"obligation_identity":{"node_id":node(obligation.node()),"model":obligation.model().map(|model|model.as_str()),"ordinal":obligation.ordinal()},"backend":"fixture", "state_environment":[],"accounting_limits":limits,"stage_limits":stage_limits,"supplied_limits":null,"object_environment":null,"declared_domains":[],"byte_provision":[{"authority":"agent-ix","identity":"inputs/unit.native","bytes_path":"inputs/bytes.native"}]
    });
    let native = fsl_replay::replay(native_request.clone(), fsl_replay::ReplayLimits::default())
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
    let row: Value = serde_json::from_str(&native.to_function_json().unwrap()).unwrap();
    fixture.value["vectors"][0]["expected"] =
        json!({"disposition":"value", "value":{"results":[row]}});
    fixture.expected_output = Some(
        fsl_replay::OutcomeDocument::from_replay(&Ok(native))
            .to_bytes()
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
    fixture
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
#[trace("TC-1325", "FR-350-AC-13")]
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
            assert_eq!(pointer, "/byte_provision/0/bytes_path");
            assert_eq!(path, "inputs/bytes.native");
            Ok::<_, fsl_command::replay_request::RequestDefect>(
                fs::read(fixture.corpus.join(path)).unwrap(),
            )
        },
        Vec::new(),
    )
    .expect("the valid closed identity maps to a replay request");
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
    let compiled = fsl_replay::compile_package(
        fsl_replay::CompileUnit {
            source: fsl_foundation::SourceIdentity::new("agent-ix", "inputs/unit.native"),
            package_name: "qualification".to_owned(),
            path: "inputs/unit.native",
            bytes: COUNTER.as_bytes(),
        },
        [],
        &fsl_replay::DependencyInput::default(),
        fsl_replay::StageLimits::default(),
        fsl_replay::ReplayLimits::default(),
    )
    .unwrap();
    let fixture = Fixture::new(
        "language",
        "compile",
        COUNTER,
        json!({"disposition":"value","value":serde_json::from_slice::<Value>(compiled.bytes()).unwrap()}),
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
    let exact = compiled.bytes().len();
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
    let native = fsl_replay::replay(direct, fsl_replay::ReplayLimits::default()).unwrap();
    let stop = native
        .pre_call_limit()
        .expect("the native caller budget stops before evaluation");
    assert_eq!(
        stop.context.phase,
        filament_semantic_value::supplied_stop::SuppliedPhase::Admission
    );
    let expected: Value = serde_json::from_str(&native.to_function_json().unwrap()).unwrap();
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
    let result = fsl_replay::replay(request.clone(), fsl_replay::ReplayLimits::default()).unwrap();
    let path = fixture.corpus.join("inputs/request.json");
    let mut wire: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let invocation = wire["source"]["invocation"].clone();
    wire["source"] = json!({"kind":"witness", "invocation":invocation, "transcript":transcript});
    fs::write(path, serde_json::to_vec(&wire).unwrap()).unwrap();
    let row: Value = serde_json::from_str(&result.to_function_json().unwrap()).unwrap();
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
        fsl_replay::OutcomeDocument::from_replay(&Ok(native))
            .to_bytes()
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
        [],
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
            xtask::qualification::execute_with_fspec(&fixture.fspec, &operands),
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
                xtask::error::Error::QualificationHostRefusal {
                    cause: xtask::error::QualificationCause::MissingAnalysisHost,
                    locus: xtask::error::QualificationLocus::AnalysisHost,
                }
            ));
            assert_eq!(error.code(), xtask::error::Code::Qualification);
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
    assert!(
        report(&success)["parts"]
            .as_array()
            .unwrap()
            .iter()
            .any(|part| part["part"] == "parity" && part["result"] == "passed"),
        "{}",
        success.outcome.stdout
    );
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
    for (member, value) in [
        ("items", json!([])),
        ("verification_plan", json!({})),
        (
            "export",
            json!({"observer":"symbolic-transition-system/v1"}),
        ),
        ("requirements", json!({"backend":"not-a-backend"})),
        ("synthesis", json!({})),
        ("tl_lowering", json!({})),
        ("model_based_test", json!({})),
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
        // The three families the shared specialized-run selector names are a
        // selected Driver route, not an excluded analysis family: the run
        // refuses before any input is read because no host was supplied.
        if matches!(
            member,
            "model_based_test" | "verification_plan" | "synthesis"
        ) {
            fixture.write();
            let error = qualify(
                &fixture.fspec,
                vec![
                    OsString::from("--corpus"),
                    fixture.corpus.clone().into_os_string(),
                ],
            )
            .err()
            .unwrap_or_else(|| panic!("{member}: selected specialized route ran without a host"));
            assert!(
                matches!(
                    error,
                    xtask::error::Error::QualificationHostRefusal {
                        cause: xtask::error::QualificationCause::MissingAnalysisHost,
                        locus: xtask::error::QualificationLocus::AnalysisHost,
                    }
                ),
                "{member}: {error:?}"
            );
            continue;
        }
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
    assert!(
        report(&success)["parts"]
            .as_array()
            .unwrap()
            .iter()
            .any(|part| part["part"] == "parity" && part["result"] == "passed"),
        "{}",
        success.outcome.stdout
    );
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
    let parity_passed = |execution: &xtask::qualification::Execution| {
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
