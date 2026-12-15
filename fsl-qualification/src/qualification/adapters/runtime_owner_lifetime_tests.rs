// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real native owner values remain borrowed through full vector settlement.

use std::fs;
use std::path::Path;

use fsl_foundation::unique_json;
use ix_trace_rs::trace;
use serde_json::Value;

use super::super::{
    settle_execution, ConsumerType, Expected, Input, Operation, Subject, Vector,
    VectorApplicability, VectorOutcome,
};
use super::{runtime_authority, runtime_query, InputFile, InputKind, Inputs};

fn supplied<R>(
    root: &Path,
    selected: &str,
    provisions: Vec<(InputKind, String)>,
    expected_path: &str,
    change: impl Fn(&str, &mut Vec<u8>),
    run: impl FnOnce(&Inputs<'_>, &InputFile, &[u8], &Vector) -> R,
) -> R {
    let files: Vec<_> = provisions
        .into_iter()
        .map(|(kind, path)| InputFile {
            kind,
            path: format!("inputs/{path}"),
        })
        .collect();
    let index = files
        .iter()
        .position(|file| file.path == format!("inputs/{selected}"))
        .unwrap();
    let inputs = Inputs {
        files: files
            .iter()
            .map(|file| {
                let relative = file.path.strip_prefix("inputs/").unwrap();
                let mut bytes = fs::read(root.join(relative)).unwrap();
                change(relative, &mut bytes);
                (file, bytes)
            })
            .collect(),
        unreadable_bytes: vec![],
    };
    let vector = Vector {
        id: "native-owner-lifetime".into(),
        capability_id: if selected == "fixture.json" {
            "V1-RUN-006"
        } else {
            "V1-RUN-007"
        }
        .into(),
        class: if selected == "fixture.json" {
            "refusal"
        } else {
            "positive"
        }
        .into(),
        mutation_of: None,
        subject: Subject {
            consumer_type: ConsumerType::Runtime,
            operation: Operation::Run,
        },
        applicability: VectorApplicability {
            consumer_types: vec![ConsumerType::Runtime],
        },
        input: Input { files: vec![] },
        expected: Expected::Value {
            value: unique_json::read(&fs::read(root.join(expected_path)).unwrap()).unwrap(),
        },
    };
    run(&inputs, &files[index], &inputs.files[index].1, &vector)
}

#[test]
#[trace("FR-1062-AC-3")]
fn native_authority_refusal_and_original_ledger_survive_full_report_and_projection_panic() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../fsl-conformance/tests/fixtures/runtime_authority_packet/negative-empty-progress");
    supplied(
        &root,
        "fixture.json",
        vec![
            (InputKind::Input, "fixture.json".into()),
            (InputKind::Source, "monitor.native".into()),
            (InputKind::Model, "model.semantic-ir.json".into()),
            (InputKind::Bytes, "progress.json".into()),
        ],
        "expected-observation.json",
        |_, _| {},
        |inputs, file, bytes, vector| {
            let mut compilation = fsl_replay::spine::SpineLimits::default();
            compilation.imports.work = 100_000_000;
            runtime_authority::with_settlement(
                inputs,
                file,
                bytes,
                &vector.expected,
                compilation,
                &fsl_replay::Cancel::new(),
                |execution, native, budget| {
                    let native = native.expect("the original native refusal is alive");
                    let Err(runtime_authority::OwnerRefusal::Authority(
                    crate::runtime_authority::PlanAuthorityQualificationError::ProgressAdmission(error)
                )) = native else { panic!("expected the actual independent progress-admission refusal") };
                    let budget = budget.expect("the original native budget is alive");
                    let stage = error.stage();
                    let charge = budget.consumed();
                    let read = budget.read_storage_consumed();
                    let (report, _) = settle_execution(vector, execution);
                    assert_eq!(report.outcome, VectorOutcome::Passed);
                    assert_eq!(error.stage(), stage);
                    assert_eq!(budget.consumed(), charge);
                    assert_eq!(budget.read_storage_consumed(), read);
                    let failed =
                        super::panic_to_tool(|| -> Result<super::Execution, super::Failure> {
                            panic!("bounded projection interruption after real native admission")
                        });
                    let (report, _) = settle_execution(vector, failed);
                    assert_eq!(report.outcome, VectorOutcome::ToolFailure);
                    assert_eq!(report.actual["cause"], "panic");
                    assert_eq!(error.stage(), stage);
                    assert_eq!(budget.consumed(), charge);
                    assert_eq!(budget.read_storage_consumed(), read);
                },
            );
        },
    );
}

fn query_fixture<R>(
    case: &str,
    lineage_suffix: &[u8],
    run: impl FnOnce(&Inputs<'_>, &InputFile, &[u8], &Vector) -> R,
) -> R {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../fsl-conformance/tests/fixtures/runtime_query_packet");
    let selected = format!("{case}-fixture.json");
    let manifest: Value =
        serde_json::from_slice(&fs::read(root.join("manifest.json")).unwrap()).unwrap();
    let files = manifest["files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|file| {
            let path = file["file"].as_str().unwrap().to_owned();
            (
                if path == selected {
                    InputKind::Input
                } else {
                    InputKind::Bytes
                },
                path,
            )
        })
        .collect();
    supplied(
        &root,
        &selected,
        files,
        &format!("{case}-query.expected.observation.json"),
        |path, bytes| {
            if path == format!("{case}-lineage.native.json") {
                bytes.extend_from_slice(lineage_suffix);
            }
        },
        run,
    )
}

#[test]
#[trace("FR-1060-AC-3", "FR-1063-AC-2", "FR-1063-AC-3")]
fn native_query_context_lineage_evaluation_and_usage_survive_full_report() {
    for case in ["first-window", "second-window", "snapshot"] {
        query_fixture(case, b"", |inputs, file, bytes, vector| {
            runtime_query::with_settlement(
                inputs,
                file,
                bytes,
                &vector.expected,
                |execution, native, context, lineage| {
                    let evaluation = native
                        .expect("original native evaluation")
                        .as_ref()
                        .expect("independent positive");
                    let context = context.expect("original native context");
                    let lineage = lineage.expect("original native lineage");
                    let original_bytes = evaluation.bytes().as_ptr();
                    let original_usage = evaluation.usage();
                    let original_lineage = lineage.document().bytes().as_ptr();
                    let records = context.history().qualified().records().len();
                    let (report, _) = settle_execution(vector, execution);
                    assert_eq!(report.outcome, VectorOutcome::Passed, "{case}");
                    assert_eq!(evaluation.bytes().as_ptr(), original_bytes);
                    assert_eq!(evaluation.usage(), original_usage);
                    assert_eq!(lineage.document().bytes().as_ptr(), original_lineage);
                    assert_eq!(context.history().qualified().records().len(), records);
                    assert_eq!(
                        report.actual["payload"]["identity"],
                        evaluation.identity().as_str()
                    );
                },
            );
        });
    }
}

#[test]
#[trace("FR-1060-AC-4", "FR-1063-AC-3")]
fn native_query_reader_refusal_and_context_survive_failed_full_comparison() {
    query_fixture("first-window", b" ", |inputs, file, bytes, vector| {
        runtime_query::with_settlement(
            inputs,
            file,
            bytes,
            &vector.expected,
            |execution, native, context, lineage| {
                let Err(runtime_query::QueryRefusal::LineageOrQuery(error)) =
                    native.expect("original owning refusal")
                else {
                    panic!("actual original lineage reader must refuse altered canonical bytes")
                };
                let context = context.expect("original admitted context survives refusal");
                assert!(lineage.is_none());
                let code = error.code();
                let usage = error.usage();
                let records = context.history().qualified().records().len();
                let (report, _) = settle_execution(vector, execution);
                assert_eq!(report.outcome, VectorOutcome::Failed);
                assert_eq!(report.actual["error"]["code"], code.as_str());
                assert_eq!(error.code(), code);
                assert_eq!(error.usage(), usage);
                assert_eq!(context.history().qualified().records().len(), records);
            },
        );
    });
}
