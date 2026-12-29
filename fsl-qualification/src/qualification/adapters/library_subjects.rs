// SPDX-License-Identifier: AGPL-3.0-or-later
//! Library-level corpus subjects beyond the formatter, compiler and runtime
//! (QSL-4219). `SUBJECTS` is the one table that claims each pair and selects
//! its adapter, so admission and dispatch cannot drift apart.

use ix_trace_rs::implements;

use super::{Execution, Failure, Inputs, Partition};
use crate::qualification::{ConsumerType, Operation};

#[derive(Clone, Copy)]
pub(in crate::qualification) enum Adapter {
    Analyze,
    Prove,
    Export,
    ExportBindings,
    IncrementalMonitor,
    ReadResult,
    RefinementGate,
    QualifyCorpus,
    AttachEvidence,
    Lineage,
    View,
    ProtocolAnalysis,
    RecordingAnalysis,
    ParseCst,
    LinkedProtocol,
    LinkedAssembly,
    ProtocolRefinement,
    CompositionAnalysis,
    PlannerSettlement,
}

/// Subjects and their executable public adapters.
pub(in crate::qualification) const SUBJECTS: &[(ConsumerType, &str, Adapter)] = &[
    (
        ConsumerType::Runtime,
        "monitor",
        Adapter::IncrementalMonitor,
    ),
    (ConsumerType::Tool, "analyze", Adapter::Analyze),
    (ConsumerType::Tool, "prove", Adapter::Prove),
    (ConsumerType::Language, "export", Adapter::Export),
    (
        ConsumerType::Tool,
        "export-bindings",
        Adapter::ExportBindings,
    ),
    (ConsumerType::Tool, "read-result", Adapter::ReadResult),
    (
        ConsumerType::Tool,
        "refinement-gate",
        Adapter::RefinementGate,
    ),
    (ConsumerType::Tool, "qualify-corpus", Adapter::QualifyCorpus),
    (
        ConsumerType::Tool,
        "attach-evidence",
        Adapter::AttachEvidence,
    ),
    (ConsumerType::Tool, "lineage", Adapter::Lineage),
    (ConsumerType::Tool, "view", Adapter::View),
    (
        ConsumerType::Tool,
        "protocol-analysis",
        Adapter::ProtocolAnalysis,
    ),
    (
        ConsumerType::Tool,
        "recording-analysis",
        Adapter::RecordingAnalysis,
    ),
    (ConsumerType::Tool, "parse-cst", Adapter::ParseCst),
    (
        ConsumerType::Tool,
        "linked-protocol",
        Adapter::LinkedProtocol,
    ),
    (
        ConsumerType::Tool,
        "linked-assembly",
        Adapter::LinkedAssembly,
    ),
    (
        ConsumerType::Tool,
        "protocol-refinement",
        Adapter::ProtocolRefinement,
    ),
    (
        ConsumerType::Tool,
        "composition-analysis",
        Adapter::CompositionAnalysis,
    ),
    (
        ConsumerType::Tool,
        "planner-settlement",
        Adapter::PlannerSettlement,
    ),
];

/// Whether `(consumer, operation)` is executed by this module.
#[implements("FR-350-AC-43")]
pub(super) fn claims(consumer: ConsumerType, operation: &Operation) -> bool {
    SUBJECTS
        .iter()
        .any(|(kind, name, _)| *kind == consumer && *name == operation.as_str())
}

/// Execute one claimed pair, or `None` when this module does not own it.
#[implements(
    "FR-350-AC-43",
    "FR-350-AC-44",
    "FR-350-AC-45",
    "FR-350-AC-63",
    "FR-350-AC-64",
    "FR-350-AC-66",
    "FR-350-AC-67",
    "FR-350-AC-68",
    "FR-350-AC-73"
)]
#[implements("FR-350-AC-82", "FR-350-AC-86")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    consumer: ConsumerType,
    operation: &Operation,
    overrides: &[String],
    dispatch: super::Dispatch<'_>,
    schemas: &super::Schemas,
    limits: &fsl_replay::CallerLimits,
) -> Option<Result<Execution, Failure>> {
    let (_, _, adapter) = SUBJECTS
        .iter()
        .find(|(kind, name, _)| *kind == consumer && *name == operation.as_str())?;
    let super::Dispatch { analysis, cancel } = dispatch;
    Some(match adapter {
        Adapter::IncrementalMonitor => {
            super::incremental_monitor::execute(inputs, overrides, cancel)
        }
        Adapter::Analyze => analyze(inputs, overrides, analysis, cancel),
        Adapter::Prove => prove(inputs, overrides, cancel),
        Adapter::Export => super::export::execute(inputs, overrides, cancel),
        Adapter::ExportBindings => super::export_bindings::execute(inputs, limits, cancel),
        Adapter::ReadResult => super::read_result::execute(inputs),
        Adapter::RefinementGate => super::refinement_gate::request(inputs)
            .and_then(|(file, bytes)| super::refinement_gate::execute(inputs, file, bytes)),
        Adapter::QualifyCorpus => super::qualify_corpus::request(inputs)
            .and_then(|(file, bytes)| super::qualify_corpus::execute(inputs, file, bytes, schemas)),
        Adapter::AttachEvidence => {
            super::evidence_attachment::execute(inputs, overrides, limits, cancel)
        }
        Adapter::Lineage => super::decided_contracts::counterexample_lineage(inputs),
        Adapter::View => super::decided_contracts::view(inputs, cancel),
        Adapter::ProtocolAnalysis => {
            super::protocol_analysis::execute(inputs, overrides, analysis, cancel)
        }
        Adapter::ParseCst => super::parse_cst::execute(inputs, limits.spine.source),
        Adapter::LinkedProtocol => super::linked_protocol::execute(inputs, overrides, limits),
        Adapter::LinkedAssembly => {
            super::linked_protocol::execute_linked_assembly(inputs, overrides, limits)
        }
        Adapter::RecordingAnalysis => {
            super::recording_analysis::execute(inputs, overrides, analysis, cancel)
        }
        Adapter::ProtocolRefinement => {
            super::protocol_refinement::execute(inputs, overrides, analysis, cancel)
        }
        Adapter::CompositionAnalysis => {
            super::composition_analysis::execute(inputs, overrides, analysis, cancel)
        }
        Adapter::PlannerSettlement => {
            super::planner_settlement::execute(inputs, overrides, analysis, cancel)
        }
    })
}

/// `tool/analyze`: the native analyze route of AC-27, reached by a tool consumer.
#[implements("FR-350-AC-27", "FR-350-AC-43")]
#[implements("FR-350-AC-86")]
fn analyze(
    inputs: &Inputs<'_>,
    operands: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    let (file, bytes) = super::native_run::request(
        inputs,
        fsl_foundation::wire_format::WireFormat::AnalyzeRequest,
    )?
    .ok_or_else(|| {
        Failure::decode(
            "/input/files",
            "analyze requires one native-analyze/1 request",
        )
    })?;
    super::native_analyze::execute(inputs, file, bytes, operands, analysis, cancel)
}

/// Execute `fsl prove` through the library route the driver calls
/// (`fsl_command::command::prove_with_limits`). The request is exactly one
/// listed `native-prove/1` input (staged with the duplicate-path and
/// unlisted-reference checks of the other native adapters), or, when the
/// vector lists none, exactly one `source` file given to the route as the
/// request operand, as `fsl prove <file>` would. The actual value is the
/// settled outcome's first diagnostic, else its result, with the category's
/// exit code under `exit_code`. It is compared as a value
/// (`Partition::Result`), so a differing expected member settles the vector
/// `failed`, never `unsupported`. A route that negotiates claim items is
/// rejected, as in `native_run`: no disposition is simulated.
#[implements("FR-287-AC-15")]
#[implements("FR-350-AC-44")]
#[implements("FR-350-AC-86")]
fn prove(
    inputs: &Inputs<'_>,
    operands: &[String],
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    use fsl_command::command::{prove_with_limits, CommandLimits, RunLimits};
    let (directory, request_path) = match super::native_run::request(
        inputs,
        fsl_foundation::wire_format::WireFormat::ProveRequest,
    )? {
        Some((file, bytes)) => (
            super::listed_request_directory(inputs, file, bytes, &[])?,
            file.path.clone(),
        ),
        None => {
            let (source, _) = inputs.one(super::InputKind::Source)?;
            let directory = tempfile::tempdir()
                .map_err(|error| Failure::io("temporary directory", error.to_string()))?;
            let mut seen = std::collections::BTreeSet::new();
            for (listed, content) in &inputs.files {
                let relative = super::safe_input_path(&listed.path, "/input/files")?;
                if !seen.insert(relative.clone()) {
                    return Err(Failure::decode(
                        "/input/files",
                        "duplicate listed input path",
                    ));
                }
                let path = directory.path().join(relative);
                if let Some(parent) = path.parent() {
                    std::fs::create_dir_all(parent)
                        .map_err(|error| Failure::io(&listed.path, error.to_string()))?;
                }
                std::fs::write(path, content)
                    .map_err(|error| Failure::io(&listed.path, error.to_string()))?;
            }
            (directory, source.path.clone())
        }
    };
    let parsed = fsl_foundation::setting::parse_operands(operands.iter().map(String::as_str))
        .map_err(|error| Failure::decode("/limits", error.to_string()))?;
    let mut limits = CommandLimits::prove();
    for (setting, bound) in parsed {
        if !limits.exposes(setting) {
            continue;
        }
        limits
            .set(setting, bound)
            .map_err(|error| Failure::decode("/limits", error.to_string()))?;
    }
    let mut negotiation = ExplicitSingleCandidate;
    let result = prove_with_limits(
        &directory.path().join(&request_path),
        RunLimits::default(),
        &limits,
        &mut negotiation,
        cancel,
    );
    let encoded = match result {
        Ok(result) => result
            .outcome
            .to_bytes()
            .map_err(|error| Failure::decode("", error.to_string()))?,
        Err(error) => {
            let document = error.outcome_document();
            fsl_command::outcome_format::outcome_document_bytes(&document)
                .map_err(|error| Failure::decode("", error.to_string()))?
        }
    };
    let document: serde_json::Value =
        serde_json::from_slice(&encoded).map_err(|error| Failure::decode("", error.to_string()))?;
    Ok(Execution {
        actual: fsl_foundation::unique_json::Deep::new(document),
        bytes: Some(encoded),
        partition: Partition::Result,
    })
}

/// The prove corpus adapter admits only an explicitly named backend that is
/// the single candidate the public route computed for that request.
struct ExplicitSingleCandidate;

impl fsl_analyze::analyze::document::Negotiate for ExplicitSingleCandidate {
    #[implements("FR-350-AC-43")]
    fn negotiate(
        &mut self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        let (disposition, diagnostic) = match candidates {
            fsl_route::CandidateOutcome::Candidates(set) => {
                match (set.requested_backend(), set.candidates()) {
                    (Some(requested), [candidate])
                        if explicit_candidate_is_selected(Some(requested), set.candidates()) =>
                    {
                        (
                            fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                            None,
                        )
                    }
                    (_, []) => (
                        fsl_route::routing::RouteDisposition::Unsupported,
                        Some(fsl_analyze::analyze::DispositionDiagnostic {
                            code: fsl_route::NegotiationOutcome::UnsupportedRequestedCapability
                                .code(),
                            payload: fsl_analyze::analyze::Payload::Kind(item.kind),
                        }),
                    ),
                    _ => (
                        fsl_route::routing::RouteDisposition::InvalidRequest,
                        Some(fsl_analyze::analyze::DispositionDiagnostic::new(
                            fsl_route::NegotiationOutcome::AmbiguousBackend.code(),
                        )),
                    ),
                }
            }
            fsl_route::CandidateOutcome::UnknownBackend(backend) => (
                fsl_route::routing::RouteDisposition::InvalidRequest,
                Some(fsl_analyze::analyze::DispositionDiagnostic {
                    code: fsl_route::NegotiationOutcome::UnknownBackend.code(),
                    payload: fsl_analyze::analyze::Payload::Backend(backend.clone()),
                }),
            ),
        };
        Ok((disposition, diagnostic))
    }
}

fn explicit_candidate_is_selected(
    requested: Option<&fsl_foundation::BackendId>,
    candidates: &[fsl_route::Candidate],
) -> bool {
    matches!((requested, candidates), (Some(requested), [candidate]) if requested == candidate.id())
}

#[cfg(test)]
mod explicit_candidate_tests {
    use super::explicit_candidate_is_selected;
    use fsl_foundation::BackendId;
    use ix_trace_rs::trace;

    #[trace("FR-350-AC-43")]
    #[test]
    fn prove_qualification_selects_only_the_explicit_single_backend() {
        let requested = BackendId::new("value-checker");
        let matching = fsl_route::Candidate::new(requested.clone());
        let other = fsl_route::Candidate::new(BackendId::new("contract-checker"));
        assert!(explicit_candidate_is_selected(
            Some(&requested),
            std::slice::from_ref(&matching)
        ));
        assert!(!explicit_candidate_is_selected(
            None,
            std::slice::from_ref(&matching)
        ));
        assert!(!explicit_candidate_is_selected(Some(&requested), &[]));
        assert!(!explicit_candidate_is_selected(
            Some(&requested),
            &[matching, other]
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-350-AC-43")]
    fn claimed_pairs_are_unique_and_have_dispatch_arms() {
        let inputs = Inputs {
            files: Vec::new(),
            unreadable_bytes: Vec::new(),
        };
        let schemas = super::super::Schemas::new(
            &crate::test_support::published_files_dir("proposals/").path(),
            &serde_json::from_slice(
                filament_specification::published_file(
                    "proposals/conformance-corpus-v1/fixtures/complete-v1.json",
                )
                .expect("published corpus"),
            )
            .expect("corpus JSON"),
        )
        .expect("schemas");
        let mut seen = std::collections::BTreeSet::new();
        for &(consumer, operation, _) in SUBJECTS {
            assert!(
                seen.insert((format!("{consumer:?}"), operation)),
                "duplicate {consumer:?}/{operation}"
            );
            let operation =
                serde_json::from_value(serde_json::json!(operation)).expect("operation");
            assert!(
                execute(
                    &inputs,
                    consumer,
                    &operation,
                    &[],
                    super::super::Dispatch {
                        analysis: None,
                        cancel: &fsl_replay::Cancel::new(),
                    },
                    &schemas,
                    &fsl_replay::CallerLimits::default()
                )
                .is_some(),
                "claimed pair has an arm"
            );
        }
    }
}
