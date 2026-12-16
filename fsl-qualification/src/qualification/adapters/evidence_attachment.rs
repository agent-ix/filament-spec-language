// SPDX-License-Identifier: AGPL-3.0-or-later
//! Use the product attachment entry while the original recording owner is live.

use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use fsl_analyze::analyze::document::Negotiate;
use fsl_command::command::{self, RunLimits};
use fsl_command::evidence_attachment::{
    attach_evidence, AttachmentBudget, EvidenceAttachmentError,
};
use fsl_foundation::{
    budget::{OutputAdmission, OutputAdmissionLimits},
    diagnostic::Locus,
    source::provenance::RawSourceRef,
    wire_format::WireFormat,
    RequestIndex,
};
use fsl_route::{routing::RouteDisposition, CandidateOutcome};
use ix_trace_rs::implements;
use serde_json::json;

use super::{Execution, Failure, InputKind, Inputs, Partition};

struct LinkedRecording;

impl Negotiate for LinkedRecording {
    fn negotiate(
        &self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &CandidateOutcome,
    ) -> (
        RouteDisposition,
        Option<fsl_analyze::analyze::DispositionDiagnostic>,
    ) {
        if item.kind == filament_checked::model::capability::Capability::GlobalConformance {
            if let CandidateOutcome::Candidates(set) = candidates {
                if let [candidate] = set.candidates() {
                    return (RouteDisposition::Supported(candidate.clone()), None);
                }
            }
        }
        (RouteDisposition::Unsupported, None)
    }
}

#[implements("FR-350-AC-43", "FR-350-AC-86")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    overrides: &[String],
    limits: &fsl_replay::CallerLimits,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    let (request, bytes) = super::native_run::request(inputs, WireFormat::AnalyzeRequest)?
        .ok_or_else(|| {
            Failure::decode(
                "/input/files",
                "attachment requires an original native analyze request",
            )
        })?;
    let (file, graph) = inputs.one(InputKind::Bytes)?;
    let path = super::listed_request_directory(inputs, request, bytes, &[])?;
    let native_limits = super::native_analyze::command_limits(overrides)?;
    let source = RawSourceRef::new("qualification", file.path.as_str())
        .map_err(|error| Failure::decode(&file.path, error))?;
    let mut graph_budget = limits.spine.imports.native_join_budget();
    let mut output = OutputAdmission::new(OutputAdmissionLimits {
        work_units: limits.accounting.0.work_units,
        output_bytes: fsl_package_base::internal::emit_limit_values(&limits.spine.package.emit()).0,
    });
    command::with_analyze_execution(
        &path.path().join(&request.path),
        RunLimits::default(),
        &native_limits,
        &LinkedRecording,
        Vec::new(),
        &Default::default(),
        cancel,
        |execution| {
            let (reader, operation) = execution.into_parts();
            if reader.selection().requests().len() != 1 {
                return Err(Failure::decode(
                    "/request/items",
                    "attachment qualification requires one recording item",
                ));
            }
            let result = operation
                .execute()
                .map_err(|error| Failure::decode(&request.path, error))?;
            let original = reader
                .recording_attachment(&result, RequestIndex::new(0))
                .map_err(|error| Failure::decode(&request.path, error))?;
            let checked = attach_evidence(
                graph,
                &source,
                &[original],
                AttachmentBudget {
                    max_input_bytes: limits.replay.input_bytes,
                    graph: &mut graph_budget,
                    output: &mut output,
                    cancel,
                },
            );
            match checked {
                Ok(value) => {
                    let bytes = value.canonical_bytes().to_vec();
                    let actual = fsl_foundation::unique_json::read(&bytes)
                        .map_err(|message| Failure::decode(&file.path, message))?;
                    Ok(Execution {
                        actual,
                        bytes: Some(bytes),
                        partition: Partition::Result,
                    })
                }
                Err(EvidenceAttachmentError::Refused(error)) => {
                    Ok(refused(error.catalog_code(), error.member().as_str()))
                }
                Err(EvidenceAttachmentError::Unbound {
                    cause,
                    locus: Locus::Artifact { pointer, .. },
                }) => Ok(refused(cause.catalog_code(), pointer.as_str())),
                Err(error) => Err(Failure::decode(&file.path, error)),
            }
        },
    )
    .map_err(|error| Failure::decode(&request.path, error))?
}

fn refused(pair: CatalogCode, member: &str) -> Execution {
    Execution {
        actual: fsl_foundation::unique_json::Deep::new(json!({
            "code": pair.code(),
            "cause": pair.cause(),
            "details": { "member": member },
        })),
        bytes: None,
        partition: Partition::Result,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qualification::{ConsumerType, Operation};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-350-AC-43", "FSpec-FR-310-AC-5")]
    fn qualification_dispatches_original_recording_attachment() {
        macro_rules! fixture {
            ($file:literal) => {
                include_bytes!(concat!(
                    "../../../../fsl-command/src/command/analyze/persisted/fixtures/source/",
                    $file
                ))
                .as_slice()
            };
        }
        let graph = br#"{"edges":[{"from":{"kind":"run","name":"r"},"provenance":"test","relation":"evaluates","scope":"claim","to":{"kind":"run","name":"r"}}],"format":"evidence-attachment/1","nodes":[{"kind":"run","name":"r"}]}"#;
        let files = [
            (InputKind::Input, "analyze.json", fixture!("analyze.json")),
            (InputKind::Model, "model.json", fixture!("model.json")),
            (InputKind::Source, "program.fsl", fixture!("program.fsl")),
            (
                InputKind::Input,
                "recording.json",
                fixture!("recording.json"),
            ),
            (
                InputKind::Population,
                "snapshot-0.json",
                fixture!("snapshot-0.json"),
            ),
            (InputKind::Bytes, "attachment.json", graph.as_slice()),
        ]
        .map(|(kind, name, bytes)| {
            (
                super::super::InputFile {
                    kind,
                    path: name.into(),
                },
                bytes,
            )
        });
        let listed = files
            .iter()
            .map(|(file, bytes)| (file, bytes.to_vec()))
            .collect();
        let inputs = Inputs {
            files: listed,
            unreadable_bytes: Vec::new(),
        };
        let fspec = crate::test_support::published_files_dir("proposals/");
        let corpus = filament_specification::published_file(
            "proposals/conformance-corpus-v1/fixtures/complete-v1.json",
        )
        .unwrap();
        let schemas =
            super::super::Schemas::new(fspec.path(), &serde_json::from_slice(corpus).unwrap())
                .unwrap();
        let limits = [
            "i2.work_units=1000000000",
            "i2.native_join_storage=1000000000",
            "i2.read_storage_bytes=1000000000",
        ];
        let supplied = fsl_replay::CallerLimits::from_operands(limits).unwrap();
        let actual = super::super::library_subjects::execute(
            &inputs,
            ConsumerType::Tool,
            &Operation::Other("attach-evidence".into()),
            &limits.map(str::to_owned),
            super::super::Dispatch {
                analysis: None,
                cancel: &fsl_replay::Cancel::new(),
            },
            &schemas,
            &supplied,
        )
        .expect("the tool subject has a dispatch arm")
        .expect("original recording and product checker ran");
        assert_eq!(actual.actual["code"], "invalid_evidence_attachment");
        assert_eq!(actual.actual["cause"], "kind-mismatch");
        assert_eq!(actual.actual["details"]["member"], "/edges/0/to");
    }
}
