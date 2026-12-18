// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual recording rows after native host validation and shared strict reading.

use fsl_foundation::unique_json::Deep;
use fsl_foundation::wire_format::WireFormat;
use fsl_replay::shared_wire::LocatedReason;
use fsl_replay::{OutcomeDocumentRead, OutcomeReadError, RecordingResultCause};
use ix_trace_rs::implements;
use serde::Serialize;
use serde_json::Value;

use super::{Execution, Failure, Inputs, Partition};

#[derive(Serialize)]
struct Projection<'a> {
    items: Vec<Item<'a>>,
}

#[derive(Serialize)]
#[serde(untagged)]
enum Item<'a> {
    Complete {
        request_index: &'a Value,
        claim_name: &'a str,
        recording: &'a Value,
        obligations: Vec<&'a Value>,
        instance_recovery: &'a Value,
    },
    Disposition {
        request_index: &'a Value,
        claim_name: &'a str,
        recording: &'a Value,
        obligations: Vec<&'a Value>,
        record: &'a Value,
    },
}

#[implements("FR-350-AC-73", "FR-350-AC-74", "FR-350-AC-75")]
#[implements("FR-350-AC-86")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    operands: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    let (file, bytes) = super::native_run::request(inputs, WireFormat::AnalyzeRequest)?
        .ok_or_else(|| Failure::decode("/input/files", "requires one native-analyze/2 request"))?;
    let execution =
        super::native_analyze::execute_recording(inputs, file, bytes, operands, analysis, cancel)?;
    let bytes = execution
        .bytes
        .as_deref()
        .ok_or_else(|| Failure::decode("", "native analysis returned no outcome bytes"))?;
    let projected = read_projection(bytes)?;
    if matches!(execution.partition, Partition::ToolFailure) {
        return Ok(execution);
    }
    Ok(Execution {
        actual: match projected {
            Some(value) => Deep::new(value),
            None => execution.actual,
        },
        bytes: execution.bytes,
        partition: Partition::Result,
    })
}

#[implements("FR-350-AC-74", "FR-350-AC-75")]
fn read_projection(bytes: &[u8]) -> Result<Option<Value>, Failure> {
    let outcome = fsl_replay::read_outcome_document(bytes).map_err(read_failure)?;
    if outcome.operation() != fsl_replay::Operation::Analyze {
        return Err(Failure::decode("/operation", "requires an analyze outcome"));
    }
    project(&outcome)
}

#[implements("FR-350-AC-74", "FR-350-AC-75")]
#[ix_trace_rs::string_edge]
fn project(outcome: &OutcomeDocumentRead) -> Result<Option<Value>, Failure> {
    let mut items = Vec::new();
    for (index, item) in outcome.items().iter().enumerate() {
        let Some(recording) = item.get("recording") else {
            continue;
        };
        let pointer = format!("/items/{index}");
        let request_index = item.get("request_index").ok_or_else(|| {
            Failure::decode(format!("{pointer}/request_index"), "missing request index")
        })?;
        let claim_name = super::text(&item["claim_name"], &format!("{pointer}/claim_name"))?;
        let rows = super::array(&item["obligations"], &format!("{pointer}/obligations"))?;
        let obligations = rows
            .iter()
            .filter(|row| {
                matches!(
                    row.pointer("/obligation/kind").and_then(Value::as_str),
                    Some("channel-premise" | "window" | "compensation")
                )
            })
            .collect();
        items.push(
            if let Some(instance_recovery) = item.get("instance_recovery") {
                Item::Complete {
                    request_index,
                    claim_name,
                    recording,
                    obligations,
                    instance_recovery,
                }
            } else {
                // The original shared reader alone admits the explicit authority
                // dispositions that omit summaries; absence is never repaired here.
                let record = item.get("record").ok_or_else(|| {
                    Failure::decode(format!("{pointer}/record"), "missing native disposition")
                })?;
                Item::Disposition {
                    request_index,
                    claim_name,
                    recording,
                    obligations,
                    record,
                }
            },
        );
    }
    if items.is_empty() {
        return Ok(None);
    }
    serde_json::to_value(Projection { items })
        .map(Some)
        .map_err(|error| Failure::decode("", error.to_string()))
}

#[implements("FR-350-AC-75")]
fn read_failure(error: OutcomeReadError) -> Failure {
    let message = error.to_string();
    let (cause, pointer) = match error {
        OutcomeReadError::Recording {
            cause,
            pointer,
            locus,
        } => (cause, format!("{locus}{pointer}")),
        OutcomeReadError::Schema(LocatedReason { at: pointer, .. })
        | OutcomeReadError::Member { path: pointer, .. } => {
            (RecordingResultCause::InvalidValue, pointer)
        }
        OutcomeReadError::Canonical(
            filament_canonical::ReadError::DuplicateName { pointer, .. }
            | filament_canonical::ReadError::NumberOutOfRange { pointer, .. },
        ) => (RecordingResultCause::InvalidValue, pointer),
        OutcomeReadError::Canonical(_)
        | OutcomeReadError::Encoding(_)
        | OutcomeReadError::SchemaDefinition(_)
        | OutcomeReadError::Diagnostics(_) => (RecordingResultCause::InvalidValue, String::new()),
    };
    Failure {
        code: "invalid_result",
        cause: Some(cause.as_str()),
        pointer,
        message,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qualification::{
        self, CapabilityOutcome, ConsumerType, Expected, Input, InputFile, InputKind, Operation,
        Subject, Vector, VectorApplicability, VectorOutcome,
    };
    use ix_trace_rs::trace;
    use serde_json::json;
    use std::path::Path;

    fn envelope(items: Vec<Value>) -> Vec<u8> {
        serde_json::to_vec(&json!({"format":"filament-outcome/2","accounting_policy":"filament.value.accounting/v2","operation":"analyze",
            "last_stage":null,"category":"success","items":items,
            "diagnostics":[],"artifacts":[],"result":null,
            "aggregate":{"status":"incomplete","gaps":[]},"registry":[]}))
        .unwrap()
    }
    fn window() -> Value {
        json!({"obligation":{"kind":"window","node":"Pay::Wait"},"verdict":"violated",
            "cause":"missing","basis":"observed","witness":[2]})
    }
    fn compensation() -> Value {
        json!({"obligation":{"kind":"compensation","node":"Pay::Effect"},"verdict":"violated",
            "cause":"unexpected","basis":"observed","witness":[0,1],
            "attempt_outcomes":[{"observation":1,"outcome":"successful"}],"violations":["retry-bound-exceeded"]})
    }
    fn channel() -> Value {
        json!({"obligation":{"kind":"channel-premise","node":"Pay::Inbox"},"verdict":"satisfied",
            "basis":"observed","witness":[]})
    }
    fn awaiting() -> Value {
        json!({"obligation":{"kind":"compensation","node":"Pay::Other"},"verdict":"pending",
            "basis":"observed","witness":[0],"attempt_outcomes":[],"awaiting":["commit"]})
    }
    fn control() -> Value {
        json!({"obligation":{"kind":"control","node":"Pay::Independent"},"verdict":"pending","basis":"observed"})
    }
    fn complete(index: u64, claim: &str, identity: &str, rows: Vec<Value>, key: u8) -> Value {
        json!({"request_index":index,"claim_name":claim,"category":"success","result":"refuted",
            "record":{"settled_by":"result","result":"refuted"},
            "accounting":{"request_index":index,"settled_by":"result"},
            "recording":{"authority":"test","identity":identity},
            "closure":{"state":"open","producer":"recording","premises":[]},
            "global":{"label":"inconclusive","basis":"recording","complete":false},
            "obligations":rows,"instance_recovery":[{"instance":{"authority":"test/workflow",
                "kind":"workflow-instance","identity":[key,255,128]},"outcome":"pending"}]})
    }
    fn input_rows() -> Vec<Value> {
        vec![
            window(),
            control(),
            compensation(),
            channel(),
            compensation(),
            awaiting(),
        ]
    }
    fn compare(expected: Value, actual: Value) -> (VectorOutcome, CapabilityOutcome) {
        let vector = Vector {
            id: "recording-projection".into(),
            capability_id: "recording-projection".into(),
            class: "positive".into(),
            mutation_of: None,
            subject: Subject {
                consumer_type: ConsumerType::Tool,
                operation: Operation::Other("recording-analysis".into()),
            },
            applicability: VectorApplicability {
                consumer_types: vec![ConsumerType::Tool],
            },
            input: Input { files: vec![] },
            expected: Expected::Value {
                value: Deep::new(expected),
            },
        };
        let (report, _) = qualification::settle_execution(
            &vector,
            Ok(Execution {
                actual: Deep::new(actual),
                bytes: None,
                partition: Partition::Result,
            }),
        );
        let capability = qualification::settle(&[(vector.id, report.outcome)]);
        (report.outcome, capability)
    }

    #[test]
    #[trace("FR-350-AC-74")]
    fn recording_adapter_projects_actual_order_equal_rows_and_presence_without_global_inference() {
        let independent = json!({"request_index":1,"claim_name":"Independent","category":"success",
            "record":{"settled_by":"result","result":"proved"},"accounting":{"request_index":1,"settled_by":"result"}});
        let bytes = envelope(vec![
            complete(0, "Pay", "selected-A", input_rows(), 0),
            independent,
            complete(2, "PayAgain", "selected-B", vec![channel()], 1),
        ]);
        let actual = read_projection(&bytes).unwrap().unwrap();
        let expected = json!({"items":[
            {"request_index":0,"claim_name":"Pay","recording":{"authority":"test","identity":"selected-A"},
                "obligations":[window(),compensation(),channel(),compensation(),awaiting()],
                "instance_recovery":[{"instance":{"authority":"test/workflow","kind":"workflow-instance","identity":[0,255,128]},"outcome":"pending"}]},
            {"request_index":2,"claim_name":"PayAgain","recording":{"authority":"test","identity":"selected-B"},
                "obligations":[channel()],"instance_recovery":[{"instance":{"authority":"test/workflow","kind":"workflow-instance","identity":[1,255,128]},"outcome":"pending"}]}]});
        assert_eq!(actual, expected);
        assert_eq!(
            compare(expected.clone(), actual.clone()),
            (VectorOutcome::Passed, CapabilityOutcome::Passed)
        );
        for change in 0..4 {
            let mut wrong = expected.clone();
            match change {
                0 => wrong["items"][0]["recording"]["identity"] = json!("another-document"),
                1 => {
                    wrong["items"][0]["obligations"][1]["attempt_outcomes"][0]["outcome"] =
                        json!("failed")
                }
                2 => wrong["items"][0]["obligations"]
                    .as_array_mut()
                    .unwrap()
                    .swap(0, 1),
                _ => wrong["items"][0]["instance_recovery"][0]["outcome"] = json!("recovered"),
            }
            assert_eq!(
                compare(wrong, actual.clone()),
                (VectorOutcome::Failed, CapabilityOutcome::Failed)
            );
        }
    }

    #[test]
    #[trace("FR-350-AC-75")]
    fn recording_adapter_strict_reader_precedes_filtering_and_never_repairs_missing_facts() {
        let error = read_projection(br#"{"items":[{"recording":{},"recording":{}}]}"#).unwrap_err();
        assert_eq!(error.pointer, "/items/0/recording");
        let original = complete(0, "Pay", "selected-A", input_rows(), 0);
        for (member, pointer) in [
            ("witness", "/items/0/obligations/2/witness"),
            (
                "attempt_outcomes",
                "/items/0/obligations/2/attempt_outcomes",
            ),
            ("instance_recovery", "/items/0/instance_recovery"),
        ] {
            let mut bad = original.clone();
            if member == "instance_recovery" {
                bad.as_object_mut().unwrap().remove(member);
            } else {
                bad["obligations"][2]
                    .as_object_mut()
                    .unwrap()
                    .remove(member);
            }
            let error = read_projection(&envelope(vec![bad])).unwrap_err();
            assert_eq!(
                (error.code, error.cause, error.pointer.as_str()),
                ("invalid_result", Some("missing-member"), pointer)
            );
        }
        let mut bad = original;
        bad["obligations"][1]["attempt_outcomes"] = json!([]);
        let error = read_projection(&envelope(vec![bad])).unwrap_err();
        assert_eq!(
            error.pointer, "/items/0/obligations/1/attempt_outcomes",
            "even a filtered-out row must pass the shared reader"
        );
    }

    #[test]
    #[trace("FR-350-AC-75")]
    fn recording_adapter_incomplete_keeps_actual_record_and_generic_refusal_stays_whole() {
        let mut item = complete(0, "Pay", "selected-A", input_rows(), 0);
        item.as_object_mut().unwrap().remove("instance_recovery");
        item.as_object_mut().unwrap().remove("global");
        item["result"] = json!("declined");
        item["cause"] = json!({"kind":"incomplete-input","code":"invalid_runtime_input"});
        item["diagnostic"] = json!({"code":"invalid_runtime_input","cause":"invalid-value","detail":{"activation":"unavailable"}});
        let record = json!({"settled_by":"disposition","result":"declined", "cause":{"kind":"incomplete-input","code":"invalid_runtime_input"},
            "diagnostic":{"code":"invalid_runtime_input","cause":"invalid-value","detail":{"activation":"unavailable"}}});
        item["record"] = record.clone();
        item["accounting"] = json!({"request_index":0,"settled_by":"disposition"});
        let actual = read_projection(&envelope(vec![item.clone()]))
            .unwrap()
            .unwrap();
        assert_eq!(
            actual,
            json!({"items":[{"request_index":0,"claim_name":"Pay",
            "recording":{"authority":"test","identity":"selected-A"},"obligations":[window(),compensation(),channel(),compensation(),awaiting()],"record":record}]})
        );
        item["cause"] = json!({"kind":"some-other-decline","code":"invalid_runtime_input"});
        item["record"]["cause"] = item["cause"].clone();
        assert!(
            read_projection(&envelope(vec![item])).is_err(),
            "generic decline never licenses absent summaries"
        );
        let refusal = json!({"request_index":0,"claim_name":"Pay","category":"refusal",
            "record":{"settled_by":"disposition","result":"declined","diagnostic":{"code":"invalid_runtime_input","cause":"missing-member","detail":{"member":"/execution_instance"}}},
            "accounting":{"request_index":0,"settled_by":"disposition"}});
        assert!(
            read_projection(&envelope(vec![refusal])).unwrap().is_none(),
            "native errors without payload retain original execution envelope"
        );
    }

    struct NeverHost;
    impl crate::qualify::NativeAnalysis for NeverHost {
        fn classify_expected(&self, _: &Subject, _: &Expected) -> Option<bool> {
            Some(false)
        }
        fn analyze(
            &self,
            _: &Path,
            _: fsl_command::command::RunLimits,
            _: &fsl_command::command::CommandLimits,
            _: &fsl_replay::Cancel,
        ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
            panic!("invalid listed inputs must never reach the original host")
        }
        fn run_specialized(
            &self,
            _: &Path,
            _: fsl_command::command::RunLimits,
            _: &fsl_command::command::RequestOverrides<'_>,
            _: &fsl_replay::Cancel,
        ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
            panic!("recording analysis must use the original analyze host")
        }
    }
    fn request(package: Option<&str>) -> Value {
        let mut value = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2","request":{"items":[{"claim":"Pay","kind":"global-conformance","recording":{"authority":"test","identity":"selected-A"}}]}});
        value["request"][if package.is_some() {
            "package"
        } else {
            "program"
        }] = match package {
            Some(directory) => json!({"directory":directory}),
            None => json!({"file":"program.fsl"}),
        };
        value
    }
    fn supplied<'a>(files: &'a [InputFile], bytes: &[Vec<u8>]) -> Inputs<'a> {
        Inputs {
            files: files
                .iter()
                .zip(bytes)
                .map(|(f, b)| (f, b.clone()))
                .collect(),
            unreadable_bytes: vec![],
        }
    }

    #[test]
    #[trace("FR-350-AC-73")]
    fn recording_adapter_reuses_listed_source_package_staging_and_refuses_unsafe_inputs_before_host(
    ) {
        for package in [false, true] {
            let request = serde_json::to_vec(&request(package.then_some("handoff"))).unwrap();
            let files = vec![
                InputFile {
                    kind: InputKind::Input,
                    path: "input/request.json".into(),
                },
                InputFile {
                    kind: InputKind::Bytes,
                    path: if package {
                        "input/handoff/checked-package.json".into()
                    } else {
                        "input/program.fsl".into()
                    },
                },
            ];
            let bytes = vec![request.clone(), b"original listed bytes".to_vec()];
            let inputs = supplied(&files, &bytes);
            let directory =
                super::super::listed_request_directory(&inputs, &files[0], &request, &[]).unwrap();
            assert_eq!(
                std::fs::read(directory.path().join(&files[1].path)).unwrap(),
                bytes[1]
            );
            let missing = supplied(&files[..1], &bytes[..1]);
            assert!(execute(&missing, &[], Some(&NeverHost), &fsl_replay::Cancel::new()).is_err());
            let duplicate_files = vec![
                InputFile {
                    kind: InputKind::Input,
                    path: "input/request.json".into(),
                },
                InputFile {
                    kind: InputKind::Bytes,
                    path: if package {
                        "input/handoff/checked-package.json".into()
                    } else {
                        "input/program.fsl".into()
                    },
                },
                InputFile {
                    kind: InputKind::Input,
                    path: "input/request.json".into(),
                },
            ];
            let mut duplicate_bytes = bytes.clone();
            duplicate_bytes.push(request);
            assert!(execute(
                &supplied(&duplicate_files, &duplicate_bytes),
                &[],
                Some(&NeverHost),
                &fsl_replay::Cancel::new()
            )
            .is_err());
        }
        for path in ["../handoff", "/absolute/handoff"] {
            let bytes = vec![serde_json::to_vec(&request(Some(path))).unwrap()];
            let files = vec![InputFile {
                kind: InputKind::Input,
                path: "request.json".into(),
            }];
            let error = execute(
                &supplied(&files, &bytes),
                &[],
                Some(&NeverHost),
                &fsl_replay::Cancel::new(),
            )
            .unwrap_err();
            assert_eq!(error.pointer, "/request/package/directory");
        }
        let bytes = vec![
            serde_json::to_vec(&request(None)).unwrap(),
            b"source".to_vec(),
        ];
        let files = vec![
            InputFile {
                kind: InputKind::Input,
                path: "request.json".into(),
            },
            InputFile {
                kind: InputKind::Source,
                path: "../program.fsl".into(),
            },
        ];
        assert!(execute(
            &supplied(&files, &bytes),
            &[],
            Some(&NeverHost),
            &fsl_replay::Cancel::new()
        )
        .is_err());
    }

    #[test]
    #[trace("FR-350-AC-73")]
    #[trace("FR-563-AC-21")]
    fn recording_adapter_requires_host_in_original_preflight_before_input_io() {
        let fspec = crate::test_support::published_files_dir("proposals/");
        let mut prepared = qualification::prepare(fspec.path(), &[]).unwrap();
        prepared.scope_ids = vec!["recording-adapter-test".into()];
        prepared.corpus.vectors = vec![Vector {
            id: "recording-preflight".into(),
            capability_id: "recording-adapter-test".into(),
            class: "positive".into(),
            mutation_of: None,
            subject: Subject {
                consumer_type: ConsumerType::Tool,
                operation: Operation::Other("recording-analysis".into()),
            },
            applicability: VectorApplicability {
                consumer_types: vec![ConsumerType::Tool],
            },
            input: Input {
                files: vec![InputFile {
                    kind: InputKind::Source,
                    path: "never-open.fsl".into(),
                }],
            },
            expected: Expected::Value {
                value: Deep::new(json!({"items":[]})),
            },
        }];
        assert!(matches!(
            qualification::require_analysis_host(
                &prepared,
                &qualification::ResolvedSelection::resolve(&prepared),
                None,
            ),
            Err(crate::error::Error::QualificationHostRefusal {
                cause: crate::error::QualificationCause::MissingAnalysisHost,
                locus: crate::error::QualificationLocus::AnalysisHost
            })
        ));
    }
}
