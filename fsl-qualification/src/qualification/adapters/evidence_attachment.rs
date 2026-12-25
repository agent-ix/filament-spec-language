// SPDX-License-Identifier: AGPL-3.0-or-later
//! Use the product attachment entry while the original recording owner is live.

use filament_exact::{StorageBudget, StorageClass};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use fsl_analyze::analyze::document::Negotiate;
use fsl_command::command::{self, RunLimits};
use fsl_command::evidence_attachment::{
    attach_evidence, AttachmentBudget, ClaimAttachment, EvidenceAttachmentError, UnresolvedReason,
};
use fsl_foundation::{
    budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits},
    diagnostic::Locus,
    source::provenance::RawSourceRef,
    wire_format::WireFormat,
    RequestIndex,
};
use fsl_route::{routing::RouteDisposition, CandidateOutcome};
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

use super::{Execution, Failure, InputKind, Inputs, Partition};

struct LinkedRecording;

impl Negotiate for LinkedRecording {
    fn negotiate(
        &mut self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        if item.kind == filament_checked::model::capability::Capability::GlobalConformance {
            if let CandidateOutcome::Candidates(set) = candidates {
                if let [candidate] = set.candidates() {
                    return Ok((RouteDisposition::Supported(candidate.clone()), None));
                }
            }
        }
        Ok((RouteDisposition::Unsupported, None))
    }
}

/// Refuse attachment bytes past the caller's `emit.output_bytes`, the one
/// output cap of a product run.
#[implements("FR-350-AC-43", "FR-286-AC-5")]
fn output_cap(
    bound: u64,
    length: usize,
    path: &str,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<(), Failure> {
    use fsl_foundation::stop_record::{StopCause, StopRecord, StopUnit};
    let needed = filament_exact::length_amount(length);
    if needed <= bound {
        return Ok(());
    }
    let record = StopRecord::named_limit(
        StopCause::StorageLimit,
        fsl_foundation::Setting::EmitOutputBytes.name(),
        bound,
        u128::from(needed),
        StopUnit::Bytes,
    )
    .map_err(|error| Failure::decode(path, format!("{error}")))?;
    let mut failure = Failure::stopped(record, exec.bounds(), exec.builder())
        .unwrap_or_else(Failure::unclassified_kernel_stop);
    failure.pointer = path.to_owned();
    Err(failure)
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
    let bounds = fsl_replay_spine::route::route_bounds(limits.value, cancel);
    let exec = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let mut output = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: super::OUTPUT_PROJECTED_NODES,
    });
    command::with_analyze_execution(
        &path.path().join(&request.path),
        RunLimits::default(),
        &native_limits,
        &mut LinkedRecording,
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
                .recording_attachment(&result, RequestIndex::new(0), &bounds, exec.builder())
                .map_err(|error| Failure::decode(&request.path, error))?;
            let checked = attach_evidence(
                graph,
                source,
                &[original],
                AttachmentBudget {
                    max_input_bytes: limits.replay.input_bytes,
                    bounds: &bounds,
                    storage: exec.builder(),
                },
            );
            match checked {
                Ok(value) => {
                    let (claims, bytes) = value.into_parts();
                    output_cap(
                        limits.spine.package.emit().output_bytes,
                        bytes.len(),
                        &file.path,
                        &exec,
                    )?;
                    let storage = exec
                        .builder()
                        .reserve(0)
                        .map_err(|stop| super::kernel_stop_failure(&exec, stop))?;
                    let actual = Comparison {
                        output: &mut output,
                        exec: &exec,
                        path: &file.path,
                        storage,
                    }
                    .claims(claims)?;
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
                Err(EvidenceAttachmentError::GraphStop { stop, .. }) => {
                    Err(super::kernel_stop_failure(&exec, stop))
                }
                Err(error) => Err(Failure::decode(&file.path, error)),
            }
        },
    )
    .map_err(|error| match error.cause {
        fsl_command::command::RunCause::NativeStop(stop) => super::kernel_stop_failure(&exec, stop),
        cause => Failure::decode(&request.path, format!("{cause:?}")),
    })?
}

struct Comparison<'a, 'b> {
    output: &'a mut OutputAdmission,
    exec: &'a fsl_eval::context::EvalContext<'b>,
    path: &'a str,
    storage: filament_exact::StorageLease,
}

impl Comparison<'_, '_> {
    fn denied(&self, error: OutputAdmissionFailure) -> Failure {
        let pair = error.catalog_code();
        Failure {
            code: pair.code(),
            cause: Some(pair.cause()),
            pointer: self.path.to_owned(),
            message: format!("attachment comparison output: {error:?}"),
            stopped: None,
        }
    }

    fn admit(&mut self, projected_nodes: usize) -> Result<(), Failure> {
        self.exec
            .bounds()
            .poll()
            .map_err(|stop| super::kernel_stop_failure(self.exec, stop))?;
        let projected_nodes =
            u64::try_from(projected_nodes).map_err(|error| Failure::decode(self.path, error))?;
        self.output
            .admit_projected_nodes(projected_nodes)
            .map_err(|error| self.denied(error))
    }

    fn reserve_storage(&mut self, bytes: usize) -> Result<(), Failure> {
        let total = self
            .storage
            .bytes()
            .checked_add(filament_exact::length_amount(bytes))
            .ok_or_else(|| Failure::decode(self.path, "attachment comparison storage size"))?;
        self.storage
            .resize(total)
            .map_err(|stop| super::kernel_stop_failure(self.exec, stop))?;
        Ok(())
    }

    fn array(&mut self, entries: usize) -> Result<Vec<Value>, Failure> {
        let projected_nodes = entries
            .checked_add(1)
            .ok_or_else(|| Failure::decode(self.path, "attachment comparison array size"))?;
        let bytes = entries
            .checked_mul(std::mem::size_of::<Value>())
            .ok_or_else(|| Failure::decode(self.path, "attachment comparison array size"))?;
        self.admit(projected_nodes)?;
        self.reserve_storage(bytes)?;
        let mut output = Vec::new();
        output
            .try_reserve_exact(entries)
            .map_err(|error| Failure::decode(self.path, error))?;
        Ok(output)
    }

    fn text(&mut self, value: &'static str) -> Result<Value, Failure> {
        self.admit(1)?;
        self.reserve_storage(value.len())?;
        Ok(Value::String(value.to_owned()))
    }

    fn object<const N: usize>(
        &mut self,
        fields: [(&'static str, Value); N],
    ) -> Result<Value, Failure> {
        self.admit(N + 1)?;
        let bytes = fields
            .iter()
            .try_fold(
                N * std::mem::size_of::<(String, Value)>(),
                |bytes, (key, _)| bytes.checked_add(key.len()),
            )
            .ok_or_else(|| Failure::decode(self.path, "attachment comparison object size"))?;
        self.reserve_storage(bytes)?;
        Ok(Value::Object(Map::from_iter(
            fields.map(|(key, value)| (key.to_owned(), value)),
        )))
    }

    fn identity(&mut self, kind: &'static str, name: String) -> Result<Value, Failure> {
        let kind = self.text(kind)?;
        self.object([("kind", kind), ("name", Value::String(name))])
    }

    fn claims(
        &mut self,
        claims: Vec<ClaimAttachment>,
    ) -> Result<fsl_foundation::unique_json::Deep, Failure> {
        let mut entries = self.array(claims.len())?;
        for claim in claims {
            let entry = match claim {
                ClaimAttachment::Discharged {
                    claim,
                    decision,
                    evidence,
                } => {
                    let claim = self.identity("claim", claim.into_name())?;
                    let decision = self.identity("decision", decision.into_name())?;
                    let mut supporting = self.array(evidence.len())?;
                    for item in evidence {
                        supporting.push(self.identity("evidence", item.into_name())?);
                    }
                    let state = self.text("discharged")?;
                    self.object([
                        ("claim", claim),
                        ("decision", decision),
                        ("evidence", Value::Array(supporting)),
                        ("state", state),
                    ])?
                }
                ClaimAttachment::Unresolved { claim, reason } => {
                    let claim = self.identity("claim", claim.into_name())?;
                    let reason = self.text(match reason {
                        UnresolvedReason::NoIndependentEvidence => "no-independent-evidence",
                        UnresolvedReason::NoDecision => "no-decision",
                    })?;
                    let state = self.text("unresolved")?;
                    self.object([("claim", claim), ("reason", reason), ("state", state)])?
                }
            };
            entries.push(entry);
        }
        let format = self.text("evidence-attachment-result/1")?;
        let document = self.object([("claims", Value::Array(entries)), ("format", format)])?;
        self.admit(0)?;
        Ok(fsl_foundation::unique_json::Deep::new(document))
    }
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
    use fsl_foundation::{Setting, SettingLimits};
    use ix_trace_rs::trace;

    fn dispatch(graph: &[u8], output_limit: Option<u64>) -> Result<Execution, Failure> {
        macro_rules! fixture {
            ($file:literal) => {
                include_bytes!(concat!(
                    "../../../../fsl-command/src/command/analyze/persisted/fixtures/source/",
                    $file
                ))
                .as_slice()
            };
        }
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
            (InputKind::Bytes, "attachment.json", graph),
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
            "i2.native_join_storage=1000000000",
            "i2.read_storage_bytes=1000000000",
        ];
        let mut supplied = fsl_replay::CallerLimits::from_operands(limits).unwrap();
        if let Some(output_limit) = output_limit {
            assert!(supplied
                .spine
                .package
                .set_bound(Setting::EmitOutputBytes, output_limit));
        }
        super::super::library_subjects::execute(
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
    }

    #[test]
    #[trace("FR-350-AC-43", "FSpec-FR-310-AC-5")]
    fn qualification_dispatches_original_recording_attachment() {
        let graph = br#"{"edges":[{"from":{"kind":"run","name":"r"},"provenance":"test","relation":"evaluates","scope":"claim","to":{"kind":"run","name":"r"}}],"format":"evidence-attachment/1","nodes":[{"kind":"run","name":"r"}]}"#;
        let actual = dispatch(graph, None).expect("original recording and product checker ran");
        assert_eq!(actual.actual["code"], "invalid_evidence_attachment");
        assert_eq!(actual.actual["cause"], "kind-mismatch");
        assert_eq!(actual.actual["details"]["member"], "/edges/0/to");
    }

    #[test]
    #[trace("FR-350-AC-43", "FSpec-FR-310-AC-4")]
    fn qualification_dispatch_retains_canonical_attachment_and_funds_comparison() {
        let graph = br#"{"edges":[],"format":"evidence-attachment/1","nodes":[{"kind":"claim","name":"c"}]}"#;
        let wire = br#"{"claims":[{"claim":{"kind":"claim","name":"c"},"reason":"no-independent-evidence","state":"unresolved"}],"format":"evidence-attachment-result/1"}"#;
        let accepted = dispatch(graph, None).expect("bound recording dispatched");
        assert_eq!(accepted.bytes.as_deref(), Some(wire.as_slice()));
        assert_eq!(
            *accepted.actual,
            serde_json::from_slice::<Value>(wire).unwrap()
        );
        let product_limits = fsl_replay::CallerLimits::from_operands([])
            .expect("empty fixture operands retain published defaults");
        let product_bounds =
            fsl_replay_spine::route::route_bounds(product_limits.value, &fsl_replay::Cancel::new());
        let product_storage = StorageBudget::new(StorageClass::Builder, 1 << 20);
        let product = attach_evidence(
            graph,
            RawSourceRef::new("test", "attachment").unwrap(),
            &[],
            AttachmentBudget {
                max_input_bytes: 1024,
                bounds: &product_bounds,
                storage: &product_storage,
            },
        )
        .expect("the caller's bounded storage admits the attachment");
        assert_eq!(product.canonical_bytes(), wire);
        let denial = dispatch(graph, Some(product.canonical_bytes().len() as u64 - 1)).unwrap_err();
        assert!(denial.stopped.is_some(), "{denial:?}");
        assert_eq!(denial.pointer, "attachment.json");
    }
}
