// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete native corpus subjects and their independent expected values.

use std::cell::Cell;
use std::path::Path;

use fsl_command::command::{self, RequestOverrides, RunLimits};
use fsl_foundation::unique_json::Deep;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{Execution, InputFile, InputKind, Inputs};
use crate::qualification::{
    self, CapabilityOutcome, ConsumerType, Expected, Input, Operation, Subject, Vector,
    VectorApplicability, VectorOutcome,
};
use crate::qualify::NativeAnalysis;

#[derive(Default)]
struct Host(Cell<usize>);

impl NativeAnalysis for Host {
    fn classify_expected(&self, _: &Subject, _: &Expected) -> Option<bool> {
        Some(false)
    }
    fn analyze(
        &self,
        _: &Path,
        _: RunLimits,
        _: &command::CommandLimits,
        _: &fsl_replay::Cancel,
    ) -> Result<command::RunResult, Box<command::RunError>> {
        panic!("run subject")
    }
    fn run_specialized(
        &self,
        path: &Path,
        limits: RunLimits,
        overrides: &RequestOverrides<'_>,
        cancel: &fsl_replay::Cancel,
    ) -> Result<command::RunResult, Box<command::RunError>> {
        self.0.set(self.0.get() + 1);
        let no_analysis = super::native_run::NoAnalysis(Cell::new(false));
        command::run(&command::RunRequest {
            limits,
            overrides: *overrides,
            cancel: Some(cancel),
            execution_cancel: Some(cancel),
            ..command::RunRequest::new(path, &no_analysis)
        })
    }
}

fn vector(files: Vec<InputFile>, expected: Value) -> Vector {
    Vector {
        id: "native-subject".into(),
        capability_id: "native-subject".into(),
        class: "positive".into(),
        mutation_of: None,
        subject: Subject {
            consumer_type: ConsumerType::Runtime,
            operation: Operation::Run,
        },
        applicability: VectorApplicability {
            consumer_types: vec![ConsumerType::Runtime],
        },
        input: Input { files },
        expected: Expected::Value {
            value: Deep::new(expected),
        },
    }
}

fn comparison(vector: &Vector, result: Execution) -> (VectorOutcome, CapabilityOutcome) {
    let (report, _) = qualification::settle_execution(vector, Ok(result));
    (
        report.outcome,
        qualification::settle(&[(vector.id.clone(), report.outcome)]),
    )
}

fn schemas() -> (tempfile::TempDir, super::Schemas) {
    let root = crate::test_support::tempdir();
    let directory = root.path().join("proposals/checked-package-v2");
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(
        directory.join("schema.json"),
        filament_specification::published_file("proposals/checked-package-v2/schema.json").unwrap(),
    )
    .unwrap();
    let corpus = serde_json::from_slice(
        filament_specification::published_file("proposals/conformance-corpus-v1/schema.json")
            .unwrap(),
    )
    .unwrap();
    let schemas = super::Schemas::new(root.path(), &corpus).unwrap();
    (root, schemas)
}

fn lower_fixture(member: Value) -> (Vec<InputFile>, Vec<Vec<u8>>) {
    let source = br#"language "ix:native" edition "1-draft";
profile t = "filament.temporal.event-position.false-extension/v1";
record Sample { x: Int[0,2]; }
temporal Low using t over (s: Sample) clock "steps" on origin {
    always[0,3] holds(s.x <= 2)
}
"#;
    let request = json!({"format":"native-run/2","accounting_policy":"filament.value.accounting/v2","request":{
        "models":[],"program":{"source":{"file":"unit.native","authority":"test","identity":"lowering","document":"Lowering","formal_revision":1}},
        "clocks":{"steps":{"kind":"event_position","sequence_authority":"steps"}},
        "tl_lowering":member
    }});
    (
        vec![
            InputFile {
                kind: InputKind::Source,
                path: "unit.native".into(),
            },
            InputFile {
                kind: InputKind::Input,
                path: "request.json".into(),
            },
        ],
        vec![source.to_vec(), serde_json::to_vec(&request).unwrap()],
    )
}

fn inputs<'a>(files: &'a [InputFile], contents: &[Vec<u8>]) -> Inputs<'a> {
    Inputs {
        files: files.iter().zip(contents.iter().cloned()).collect(),
        unreadable_bytes: vec![],
    }
}

fn lowering_expected() -> Value {
    json!({"format":"native-tl-lowering-result/1","tl_lowering":{
        "clause":"Low","disposition":"supported","correspondence":"mltl.closed-trace/v1",
        "formula":"G[0,3] p0","atoms":{"p0":"holds(s.x <= 2)"},
        "classification":{"correspondence":"mltl.closed-trace/v1","fragment":"bounded-future"}
    }})
}

#[test]
#[trace("FR-350-AC-77", "FR-350-AC-78")]
fn lowering_complete_value_and_changed_expected_atom_settle_vector_and_capability() {
    let (files, contents) = lower_fixture(json!({"clause":"Low"}));
    let inputs = inputs(&files, &contents);
    let host = Host::default();
    let run = || {
        super::specialized_run::execute(
            &inputs,
            &files[1],
            &contents[1],
            &[],
            Some(&host),
            &fsl_replay::Cancel::new(),
        )
        .unwrap()
    };
    let expected = lowering_expected();
    let result = run();
    assert_eq!(&*result.actual, &expected);
    assert_eq!(
        result.bytes.as_ref().unwrap(),
        &fsl_foundation::canonical_json::encode_value(&expected).unwrap()
    );
    assert_eq!(
        comparison(&vector(vec![], expected.clone()), result),
        (VectorOutcome::Passed, CapabilityOutcome::Passed)
    );
    let mut changed = expected;
    changed["tl_lowering"]["atoms"]["p0"] = json!("holds(s.x <= 1)");
    assert_eq!(
        comparison(&vector(vec![], changed), run()),
        (VectorOutcome::Failed, CapabilityOutcome::Failed)
    );
}

#[test]
#[trace("FR-350-AC-77")]
fn lowering_unsupported_direction_is_the_original_complete_typed_record() {
    let (files, contents) =
        lower_fixture(json!({"clause":"Low","correspondence":"mltl.origin-complete-history/v1"}));
    let result = super::specialized_run::execute(
        &inputs(&files, &contents),
        &files[1],
        &contents[1],
        &[],
        Some(&Host::default()),
        &fsl_replay::Cancel::new(),
    )
    .unwrap();
    let expected = json!({"format":"native-tl-lowering-result/1","tl_lowering":{
        "clause":"Low","disposition":"unsupported","correspondence":"mltl.origin-complete-history/v1",
        "classified":"mltl.closed-trace/v1","dimensions":["direction"]
    }});
    assert_eq!(&*result.actual, &expected);
    assert_eq!(
        comparison(&vector(vec![], expected), result).0,
        VectorOutcome::Passed
    );
}

#[test]
#[trace("FR-350-AC-77")]
fn lowering_owner_error_retains_complete_public_execute_outcome_and_diagnostic() {
    let (files, contents) = lower_fixture(json!({"clause":"Missing"}));
    let host = Host::default();
    let run = || {
        super::specialized_run::execute(
            &inputs(&files, &contents),
            &files[1],
            &contents[1],
            &[],
            Some(&host),
            &fsl_replay::Cancel::new(),
        )
        .unwrap()
    };
    // execute_lowering maps its MissingName disposition to RunCause::TlClause;
    // RunError::outcome_document's public Execute form has no source locus or
    // details for this request-name error. Retain those explicit null members.
    // OutcomeDiagnostic::new has no catalog hint for missing_declaration/None;
    // its serializer consequently omits hint rather than writing a null value.
    let expected = json!({
        "format":"filament-outcome/2","accounting_policy":"filament.value.accounting/v2","operation":"execute","category":"refusal",
        "last_stage":null,"result":null,"items":[],"artifacts":[],
        "diagnostics":[{"cause":null,"code":"missing_declaration","details":null,
            "locus":null,
            "message":"missing_declaration/missing-name: tl_lowering.clause \"Missing\" names no temporal clause"}]
    });
    let actual = run();
    assert_eq!(
        host.0.get(),
        1,
        "the listed exclusive request reaches its owner"
    );
    assert_eq!(&*actual.actual, &expected);
    assert_eq!(
        actual.bytes.as_ref().unwrap(),
        &fsl_foundation::canonical_json::encode_value(&expected).unwrap()
    );
    assert_eq!(
        comparison(&vector(vec![], expected.clone()), actual),
        (VectorOutcome::Passed, CapabilityOutcome::Passed)
    );
    let mut changed = expected;
    changed["diagnostics"][0]["message"] = json!(
        "missing_declaration/missing-name: tl_lowering.clause \"Missinf\" names no temporal clause"
    );
    assert_eq!(
        comparison(&vector(vec![], changed), run()),
        (VectorOutcome::Failed, CapabilityOutcome::Failed)
    );
}

#[test]
#[trace("FR-350-AC-78", "FR-567-AC-14")]
fn readable_lowering_requires_host_despite_missing_listed_dependency() {
    let root = tempfile::tempdir().unwrap();
    let (files, contents) = lower_fixture(json!({"clause":"Low"}));
    std::fs::write(root.path().join("request.json"), &contents[1]).unwrap();
    let vector = vector(files, lowering_expected());
    assert!(Inputs::read(&vector, root.path()).is_err());
    assert!(super::specialized_run::requires_host(&vector, root.path()));
}

#[test]
#[cfg(feature = "test-support")]
#[trace("FR-350-AC-78", "FR-567-AC-14")]
fn lowering_missing_dependency_without_host_refuses_before_qualification_parts() {
    let fixture = crate::qualification::specialized_test_fixture::SpecializedFixture::new();
    let mut request = fixture.request();
    request["request"]
        .as_object_mut()
        .unwrap()
        .remove("synthesis");
    request["request"]["tl_lowering"] = json!({"clause":"Low"});
    let source = request["request"]["program"]["source"]["file"]
        .as_str()
        .unwrap();
    std::fs::remove_file(fixture.request_path().parent().unwrap().join(source)).unwrap();
    fixture.replace_request_bytes(&serde_json::to_vec(&request).unwrap());
    let error = match fixture.execute(None) {
        Err(error) => error,
        Ok(_) => panic!("no qualification part may run"),
    };
    assert!(matches!(
        error,
        crate::error::Error::QualificationHostRefusal {
            cause: crate::error::QualificationCause::MissingAnalysisHost,
            ..
        }
    ));
    assert_eq!(error.exit_code(), 2);
}

#[test]
#[trace("FR-350-AC-78")]
fn lowering_mixed_modes_and_unlisted_cross_evaluation_never_execute_host() {
    let (files, mut contents) = lower_fixture(json!({"clause":"Low"}));
    let host = Host::default();
    for selector in [
        "call",
        "clause",
        "synthesis",
        "verification_plan",
        "model_based_test",
        "package",
    ] {
        let mut request: Value = serde_json::from_slice(&contents[1]).unwrap();
        request["request"][selector] = json!({});
        let bytes = serde_json::to_vec(&request).unwrap();
        let failure = super::specialized_run::execute(
            &inputs(&files, &contents),
            &files[1],
            &bytes,
            &[],
            Some(&host),
            &fsl_replay::Cancel::new(),
        )
        .err()
        .unwrap();
        assert_eq!(failure.cause, Some("corpus-decode"), "{selector}");
        assert_eq!(failure.pointer, "/request", "{selector}");
        assert!(
            failure.message.contains("one exclusive"),
            "{selector}: {failure:?}"
        );
    }
    let mut request: Value = serde_json::from_slice(&contents[1]).unwrap();
    request["request"]["clause"] = json!({});
    request["request"]["program"]["source"]["file"] = json!("unlisted.native");
    let bytes = serde_json::to_vec(&request).unwrap();
    let failure = super::specialized_run::execute(
        &inputs(&files, &contents),
        &files[1],
        &bytes,
        &[],
        Some(&host),
        &fsl_replay::Cancel::new(),
    )
    .err()
    .unwrap();
    assert_eq!(failure.cause, Some("corpus-decode"));
    assert_eq!(failure.pointer, "/request");
    assert!(
        failure.message.contains("one exclusive"),
        "selector refusal precedes unlisted dependency: {failure:?}"
    );
    for path in ["unlisted.json", "../outside.json", "/outside.json"] {
        let (_, unlisted) =
            lower_fixture(json!({"clause":"Low","cross_evaluate":{"initial":path,"max_steps":1}}));
        contents[1] = unlisted[1].clone();
        let failure = super::specialized_run::execute(
            &inputs(&files, &contents),
            &files[1],
            &contents[1],
            &[],
            Some(&host),
            &fsl_replay::Cancel::new(),
        )
        .err()
        .unwrap();
        assert_eq!(failure.cause, Some("corpus-decode"), "{path}");
        assert_eq!(failure.pointer, "/request", "{path}");
        assert!(
            failure.message.contains(if path == "unlisted.json" {
                "unlisted input"
            } else {
                "not a safe relative path"
            }),
            "{path}: {failure:?}"
        );
    }
    assert_eq!(host.0.get(), 0);
}

#[test]
#[trace("FR-350-AC-35")]
fn original_fixed_command_batch_preserves_refused_record_and_complete_summary() {
    let (_fspec, schemas) = schemas();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/corpus_subjects/monitor");
    let names = [
        ("run-011.native", InputKind::Source),
        ("run-011-model.json", InputKind::Model),
        ("run-011-s0.json", InputKind::Input),
        ("run-011-s120-reversed.json", InputKind::Input),
        ("run-011-refusal-monitor.json", InputKind::Input),
        ("run-011-refusal-records.jsonl", InputKind::Input),
    ];
    let files = names
        .into_iter()
        .map(|(name, kind)| InputFile {
            kind,
            path: name.into(),
        })
        .collect::<Vec<_>>();
    let packet: Value =
        serde_json::from_slice(&std::fs::read(root.join("run-011-expected.json")).unwrap())
            .unwrap();
    let expected = packet["refusal"]["value"].clone();
    let test_vector = vector(files, expected.clone());
    let inputs = Inputs::read(&test_vector, &root).unwrap();
    let (file, bytes) = super::native_monitor::request(&inputs).unwrap().unwrap();
    let host = Host::default();
    assert_eq!(file.path, "run-011-refusal-monitor.json");
    assert!(!bytes.is_empty());
    let run = || {
        super::execute(
            &test_vector,
            &root,
            &fsl_replay::CallerLimits::default(),
            &[],
            &schemas,
            super::Dispatch {
                analysis: Some(&host),
                cancel: &fsl_replay::Cancel::new(),
            },
            &inputs,
        )
        .unwrap()
    };
    let actual = run();
    assert_eq!(
        &*actual.actual, &expected,
        "original captured complete command document"
    );
    assert_eq!(
        actual.bytes.as_ref().unwrap(),
        &fsl_foundation::canonical_json::encode_value(&expected).unwrap()
    );
    assert_eq!(actual.actual["events"][1]["record"], 1);
    assert_eq!(actual.actual["events"][1]["position"], 0);
    assert_eq!(actual.actual["events"][1]["category"], "refusal");
    assert_eq!(actual.actual["summary"]["records"], 2);
    assert_eq!(actual.actual["summary"]["refused"], 1);
    assert_eq!(comparison(&test_vector, actual).0, VectorOutcome::Passed);
    for pointer in [
        "/events/1/disposition/diagnostics/0/cause",
        "/summary/refused",
    ] {
        let mut changed = expected.clone();
        *changed.pointer_mut(pointer).unwrap() = if pointer == "/summary/refused" {
            json!(0)
        } else {
            json!("wrong-value-king")
        };
        assert_eq!(
            comparison(&vector(vec![], changed), run()),
            (VectorOutcome::Failed, CapabilityOutcome::Failed)
        );
    }
}

#[test]
#[trace("FR-350-AC-77", "FR-350-AC-78", "FR-350-AC-79", "FR-350-AC-80")]
fn original_lowering_and_state_plan_captures_compare_complete_values() {
    let (_fspec, schemas) = schemas();
    let root =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/corpus_subjects/cohort-c");
    let host = Host::default();
    for (name, selected, pointer, replacement) in [
        (
            "temp019",
            "temp019.native",
            "/tl_lowering/formula",
            json!("G[0,2] p0"),
        ),
        (
            "temp019-unsupported",
            "temp019.native",
            "/tl_lowering/classified",
            json!("mltl.online-prefix/v1"),
        ),
        (
            "run021",
            "run021.native",
            "/synthesis/plan/steps/2/operation",
            json!("doublf"),
        ),
        (
            "run021-refusal",
            "run021.native",
            "/diagnostics/0/cause",
            json!("missing-namf"),
        ),
    ] {
        let plan = name.starts_with("run021");
        let request_file = format!("{name}.json");
        let raw = std::fs::read(root.join("inputs").join(&request_file)).unwrap();
        let mut request: Value = serde_json::from_slice(&raw).unwrap();
        let mut provisions = vec![(
            InputKind::Source,
            selected.to_owned(),
            std::fs::read(root.join("inputs").join(selected)).unwrap(),
        )];
        if plan {
            assert_eq!(request["request"]["models"][0]["source"]["file"],
                "/Users/peter/dev/worktrees/QSL-4331/proposals/conformance-corpus-v1/fixtures/inputs/plan-counter.semantic-ir.json");
            // Only the staging path changes; authored model identity and all
            // immutable captured input/output files remain untouched.
            request["request"]["models"][0]["source"]["file"] =
                json!("plan-counter.semantic-ir.json");
            provisions.push((
                InputKind::Model,
                "plan-counter.semantic-ir.json".into(),
                std::fs::read(root.join("external/plan-counter.semantic-ir.json")).unwrap(),
            ));
            provisions.push((
                InputKind::Input,
                "run021-start.json".into(),
                std::fs::read(root.join("inputs/run021-start.json")).unwrap(),
            ));
        }
        provisions.push((
            InputKind::Input,
            request_file.clone(),
            serde_json::to_vec(&request).unwrap(),
        ));
        let files = provisions
            .iter()
            .map(|(kind, path, _)| InputFile {
                kind: *kind,
                path: path.clone(),
            })
            .collect::<Vec<_>>();
        let contents = provisions
            .into_iter()
            .map(|(_, _, bytes)| bytes)
            .collect::<Vec<_>>();
        let inputs = inputs(&files, &contents);
        let expected: Value = serde_json::from_slice(
            &std::fs::read(root.join("stdout").join(format!("qsl4331-{name}.out"))).unwrap(),
        )
        .unwrap();
        let test_vector = vector(vec![], expected.clone());
        let run = || {
            super::execute(
                &test_vector,
                &root,
                &fsl_replay::CallerLimits::default(),
                &[],
                &schemas,
                super::Dispatch {
                    analysis: Some(&host),
                    cancel: &fsl_replay::Cancel::new(),
                },
                &inputs,
            )
            .unwrap()
        };
        let result = run();
        assert_eq!(
            &*result.actual, &expected,
            "{name}: original independent capture"
        );
        assert_eq!(
            result.bytes.as_ref().unwrap(),
            &fsl_foundation::canonical_json::encode_value(&expected).unwrap()
        );
        assert_eq!(
            comparison(&vector(vec![], expected.clone()), result).0,
            VectorOutcome::Passed,
            "{name}"
        );
        let mut changed = expected;
        *changed.pointer_mut(pointer).unwrap() = replacement;
        assert_eq!(
            comparison(&vector(vec![], changed), run()),
            (VectorOutcome::Failed, CapabilityOutcome::Failed),
            "{name}: {pointer}"
        );
    }
}

#[test]
#[trace("FR-350-AC-80")]
fn genuine_hybrid_producer_retains_the_shared_plan_wrapper_and_changed_byte_fails() {
    let (_fspec, schemas) = schemas();
    let source=br#"language "ix:native" edition "1-draft";
profile p = "filament.temporal.infinite-trace/v1";
hybrid Tank using p {
    initial { mode Fill when { h = 0 }; }
    mode Fill invariant { h <= 10 } flow { h' = 1; }
      transition to Drain when { h >= 8 } reset { h = h };
    mode Drain invariant { h >= 0 } flow { h' = -2; }
}
type Lengths = Int[0,1];
synthesis Reach using p grammar Tank domain Lengths satisfies { Reach.final.mode = Tank::Mode::Drain };
"#;
    let request = json!({"format":"native-run/2","accounting_policy":"filament.value.accounting/v2","request":{"models":[],
        "program":{"source":{"file":"hybrid.native","authority":"test","identity":"hybrid-subject","document":"Hybrid","formal_revision":1}},
        "synthesis":{"declaration":"Reach","dwell_grid":{"type":"rational","numerator":"1","denominator":"1"}}}});
    let files = [
        InputFile {
            kind: InputKind::Source,
            path: "hybrid.native".into(),
        },
        InputFile {
            kind: InputKind::Input,
            path: "hybrid.json".into(),
        },
    ];
    let contents = [source.to_vec(), serde_json::to_vec(&request).unwrap()];
    let inputs = inputs(&files, &contents);
    let host = Host::default();
    let test_vector = vector(vec![], Value::Null);
    let run = || {
        super::execute(
            &test_vector,
            Path::new("."),
            &fsl_replay::CallerLimits::default(),
            &[],
            &schemas,
            super::Dispatch {
                analysis: Some(&host),
                cancel: &fsl_replay::Cancel::new(),
            },
            &inputs,
        )
        .unwrap()
    };
    // FSpec FR-819's no-candidate contract names temporal-satisfaction and
    // hybrid-dynamics. This producer uses elapsed and the FR-805 null members;
    // no hybrid validator or feasible-plan semantics are claimed here.
    let expected = json!({"synthesis":{
        "format":"filament.plan-outcome/v1","package":"hybrid-subject","declaration":"Reach","status":"unsupported",
        "objective":{"direction":"minimize","expression":"elapsed","value":null},
        "plan":null,"replay":null,"certificate":null,"certification":null,"bound":null,
        "explored":{"states":0,"work":0,"nan_objectives":0,"undefined_objectives":0},
        "limits":{"plan_search.max_certificate_entries":16777216,"plan_search.max_check_work":100000000,
            "plan_search.max_state_key_bytes":1048576,"plan_search.max_states":10000000,"plan_search.max_work":100000000},
        "cause":{"code":"unsupported_projection","cause":"unsupported-requested-capability",
            "capability":"temporal-satisfaction","dynamics":"hybrid-dynamics"}
    }});
    let result = run();
    assert_eq!(&*result.actual, &expected);
    assert_eq!(
        result.bytes.as_ref().unwrap(),
        &fsl_foundation::canonical_json::encode_value(&expected).unwrap()
    );
    assert_eq!(
        comparison(&vector(vec![], expected.clone()), result).0,
        VectorOutcome::Passed
    );
    let mut changed = expected;
    changed["synthesis"]["cause"]["capability"] = json!("temporal-satisfactioN");
    assert_eq!(
        comparison(&vector(vec![], changed), run()),
        (VectorOutcome::Failed, CapabilityOutcome::Failed)
    );
}
