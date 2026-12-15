// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete native corpus subjects and their independent expected values.

use std::cell::Cell;
use std::path::Path;

use fsl_command::command::{self, RequestOverrides, RunLimits};
use fsl_foundation::unique_json::Deep;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{Execution, InputFile, InputKind, Inputs};
use crate::qualification::{self, ConsumerType, Expected, Input, Operation, Subject, Vector,
    VectorApplicability, VectorOutcome, CapabilityOutcome};
use crate::qualify::NativeAnalysis;

#[derive(Default)]
struct Host(Cell<usize>);

impl NativeAnalysis for Host {
    fn classify_expected(&self, _: &Subject, _: &Expected) -> Option<bool> { Some(false) }
    fn analyze(&self, _: &Path, _: RunLimits, _: &command::CommandLimits, _: &fsl_replay::Cancel)
        -> Result<command::RunResult, Box<command::RunError>> { panic!("run subject") }
    fn run_specialized(&self, path: &Path, limits: RunLimits, overrides: &RequestOverrides<'_>, cancel: &fsl_replay::Cancel)
        -> Result<command::RunResult, Box<command::RunError>> {
        self.0.set(self.0.get() + 1);
        let no_analysis = super::native_run::NoAnalysis(Cell::new(false));
        command::run(&command::RunRequest {
            limits, overrides: *overrides, cancel: Some(cancel),
            ..command::RunRequest::new(path, &no_analysis)
        })
    }
}

fn vector(files: Vec<InputFile>, expected: Value) -> Vector {
    Vector {
        id: "native-subject".into(), capability_id: "native-subject".into(),
        class: "positive".into(), mutation_of: None,
        subject: Subject { consumer_type: ConsumerType::Runtime, operation: Operation::Run },
        applicability: VectorApplicability { consumer_types: vec![ConsumerType::Runtime] },
        input: Input { files }, expected: Expected::Value { value: Deep::new(expected) },
    }
}

fn comparison(vector: &Vector, result: Execution) -> (VectorOutcome, CapabilityOutcome) {
    let (report, _) = qualification::settle_execution(vector, Ok(result));
    (report.outcome, qualification::settle(&[(vector.id.clone(), report.outcome)]))
}

fn lower_fixture(member: Value) -> (Vec<InputFile>, Vec<Vec<u8>>) {
    let source = br#"language "ix:native" edition "1-draft";
profile t = "filament.temporal.event-position.false-extension/v1";
record Sample { x: Int[0,2]; }
temporal Low using t over (s: Sample) clock "steps" on origin {
    always[0,3] holds(s.x <= 2)
}
"#;
    let request = json!({"format":"native-run/1","request":{
        "models":[],"program":{"source":{"file":"unit.native","authority":"test","identity":"lowering"}},
        "tl_lowering":member
    }});
    (vec![InputFile {kind:InputKind::Source,path:"unit.native".into()},
        InputFile {kind:InputKind::Input,path:"request.json".into()}],
        vec![source.to_vec(),serde_json::to_vec(&request).unwrap()])
}

fn inputs<'a>(files: &'a [InputFile], contents: &[Vec<u8>]) -> Inputs<'a> {
    Inputs { files: files.iter().zip(contents.iter().cloned()).collect(), unreadable_bytes:vec![] }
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
    let run = || super::specialized_run::execute(&inputs, &files[1], &contents[1], &[], Some(&host)).unwrap();
    let expected = lowering_expected();
    let result = run();
    assert_eq!(&*result.actual, &expected);
    assert_eq!(result.bytes.as_ref().unwrap(), &fsl_foundation::canonical_json::encode_value(&expected).unwrap());
    assert_eq!(comparison(&vector(vec![],expected.clone()),result), (VectorOutcome::Passed, CapabilityOutcome::Passed));
    let mut changed = expected;
    changed["tl_lowering"]["atoms"]["p0"] = json!("holds(s.x <= 1)");
    assert_eq!(comparison(&vector(vec![],changed),run()), (VectorOutcome::Failed, CapabilityOutcome::Failed));
}

#[test]
#[trace("FR-350-AC-77")]
fn lowering_unsupported_direction_is_the_original_complete_typed_record() {
    let (files, contents) = lower_fixture(json!({"clause":"Low","correspondence":"mltl.origin-complete-history/v1"}));
    let result = super::specialized_run::execute(&inputs(&files,&contents),&files[1],&contents[1],&[],Some(&Host::default())).unwrap();
    let expected = json!({"format":"native-tl-lowering-result/1","tl_lowering":{
        "clause":"Low","disposition":"unsupported","correspondence":"mltl.origin-complete-history/v1",
        "classified":"mltl.closed-trace/v1","dimensions":["direction"]
    }});
    assert_eq!(&*result.actual,&expected);
    assert_eq!(comparison(&vector(vec![],expected),result).0,VectorOutcome::Passed);
}

#[test]
#[trace("FR-350-AC-78", "FR-567-AC-14")]
fn readable_lowering_requires_host_despite_missing_listed_dependency() {
    let root = tempfile::tempdir().unwrap();
    let (files,contents) = lower_fixture(json!({"clause":"Low"}));
    std::fs::write(root.path().join("request.json"),&contents[1]).unwrap();
    let vector = vector(files,lowering_expected());
    assert!(Inputs::read(&vector,root.path()).is_err());
    assert!(super::specialized_run::requires_host(&vector,root.path()));
}

#[test]
#[trace("FR-350-AC-78")]
fn lowering_mixed_modes_and_unlisted_cross_evaluation_never_execute_host() {
    let (files,mut contents) = lower_fixture(json!({"clause":"Low"}));
    let host=Host::default();
    for selector in ["call","clause","synthesis","verification_plan","model_based_test","package"] {
        let mut request:Value=serde_json::from_slice(&contents[1]).unwrap();
        request["request"][selector]=json!({});
        let bytes=serde_json::to_vec(&request).unwrap();
        assert!(super::specialized_run::execute(&inputs(&files,&contents),&files[1],&bytes,&[],Some(&host)).is_err());
    }
    let (_,unlisted)=lower_fixture(json!({"clause":"Low","cross_evaluate":{"initial":"unlisted.json","max_steps":1}}));
    contents[1]=unlisted[1].clone();
    assert!(super::specialized_run::execute(&inputs(&files,&contents),&files[1],&contents[1],&[],Some(&host)).is_err());
    assert_eq!(host.0.get(),0);
}
