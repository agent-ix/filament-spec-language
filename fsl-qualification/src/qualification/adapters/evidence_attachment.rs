// SPDX-License-Identifier: AGPL-3.0-or-later
//! Use the product attachment entry while the original recording owner is live.

use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use fsl_analyze::analyze::document::Negotiate;
use fsl_command::command::{self, RunLimits};
use fsl_command::evidence_attachment::{
    attach_evidence, AttachmentBudget, ClaimAttachment, EvidenceAttachmentError, UnresolvedReason,
};
use fsl_foundation::{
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
    let bounds = fsl_replay_spine::route::route_bounds(limits.value, cancel);
    let mut storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Workspace,
        limits.spine.evidence.max_memory,
    );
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
                source,
                &[original],
                AttachmentBudget {
                    max_input_bytes: limits.replay.input_bytes,
                    bounds: &bounds,
                    storage: &storage,
                },
            );
            match checked {
                Ok(value) => {
                    let (claims, bytes) = value.into_parts();
                    let actual = Comparison {
                        bounds: &bounds,
                        storage: &storage,
                        lease: None,
                        path: &file.path,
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
                    Err(Failure::unclassified_kernel_stop(stop))
                }
                Err(EvidenceAttachmentError::Cancelled(cause)) => Err(
                    Failure::unclassified_kernel_stop(filament_exact::Stop::Cancelled { cause }),
                ),
                Err(error) => Err(Failure::decode(&file.path, error)),
            }
        },
    )
    .map_err(|error| Failure::decode(&request.path, error))?
}

struct Comparison<'a> {
    bounds: &'a filament_exact::Bounds,
    storage: &'a filament_exact::StorageBudget,
    lease: Option<filament_exact::StorageLease>,
    path: &'a str,
}

impl Comparison<'_> {
    fn admit(&mut self, _traversal: usize, bytes: usize) -> Result<(), Failure> {
        self.bounds
            .poll()
            .map_err(Failure::unclassified_kernel_stop)?;
        let bytes = u64::try_from(bytes).map_err(|_| {
            Failure::unclassified_kernel_stop(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                },
            ))
        })?;
        if let Some(lease) = self.lease.as_mut() {
            let total = lease.bytes().checked_add(bytes).ok_or_else(|| {
                Failure::unclassified_kernel_stop(filament_exact::Stop::Physical(
                    filament_exact::PhysicalStop::Capacity {
                        requested: filament_exact::Needed::Unrepresentable,
                    },
                ))
            })?;
            lease
                .resize(total)
                .map_err(Failure::unclassified_kernel_stop)
        } else {
            self.lease = Some(
                self.storage
                    .reserve(bytes)
                    .map_err(Failure::unclassified_kernel_stop)?,
            );
            Ok(())
        }
    }

    fn array(&mut self, entries: usize) -> Result<Vec<Value>, Failure> {
        let bytes = entries
            .checked_mul(std::mem::size_of::<Value>())
            .ok_or_else(|| Failure::decode(self.path, "attachment comparison array size"))?;
        self.admit(entries, bytes)?;
        let mut output = Vec::new();
        output
            .try_reserve_exact(entries)
            .map_err(|error| Failure::decode(self.path, error))?;
        Ok(output)
    }

    fn text(&mut self, value: &'static str) -> Result<Value, Failure> {
        self.admit(value.len(), value.len())?;
        Ok(Value::String(value.to_owned()))
    }

    fn object<const N: usize>(
        &mut self,
        fields: [(&'static str, Value); N],
    ) -> Result<Value, Failure> {
        // Each closed object has at most four entries. Charge its field
        // slots and key text before constructing the comparison view.
        let keys = fields.iter().map(|(name, _)| name.len()).sum::<usize>();
        self.admit(N + keys, N * std::mem::size_of::<(String, Value)>() + keys)?;
        Ok(Value::Object(Map::from_iter(
            fields.map(|(key, value)| (key.to_owned(), value)),
        )))
    }

    fn identity(&mut self, kind: &'static str, name: String) -> Result<Value, Failure> {
        self.admit(0, name.len())?;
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
        self.bounds
            .poll()
            .map_err(Failure::unclassified_kernel_stop)?;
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
    use ix_trace_rs::trace;

    fn dispatch(graph: &[u8]) -> Result<Execution, Failure> {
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
            "i2.work_units=1000000000",
            "i2.native_join_storage=1000000000",
            "i2.read_storage_bytes=1000000000",
        ];
        let mut supplied = fsl_replay::CallerLimits::from_operands(limits).unwrap();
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
        let actual = dispatch(graph).expect("original recording and product checker ran");
        assert_eq!(actual.actual["code"], "invalid_evidence_attachment");
        assert_eq!(actual.actual["cause"], "kind-mismatch");
        assert_eq!(actual.actual["details"]["member"], "/edges/0/to");
    }

    #[test]
    #[trace("FR-350-AC-43", "FSpec-FR-310-AC-4")]
    fn qualification_dispatch_retains_canonical_attachment_and_funds_comparison() {
        let graph = br#"{"edges":[],"format":"evidence-attachment/1","nodes":[{"kind":"claim","name":"c"}]}"#;
        let wire = br#"{"claims":[{"claim":{"kind":"claim","name":"c"},"reason":"no-independent-evidence","state":"unresolved"}],"format":"evidence-attachment-result/1"}"#;
        let accepted = dispatch(graph).expect("bound recording dispatched");
        assert_eq!(accepted.bytes.as_deref(), Some(wire.as_slice()));
        assert_eq!(
            *accepted.actual,
            serde_json::from_slice::<Value>(wire).unwrap()
        );
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &fsl_replay::Cancel::new(),
        );
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            1 << 20,
        );
        let product = attach_evidence(
            graph,
            RawSourceRef::new("test", "attachment").unwrap(),
            &[],
            AttachmentBudget {
                max_input_bytes: 1024,
                bounds: &bounds,
                storage: &storage,
            },
        )
        .expect("bounded product attachment succeeds");
        assert_eq!(product.canonical_bytes(), wire);
    }
}
