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
