// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable document custody and the sole authoring publication path.

use std::sync::Arc;

use filament_exact::Cancel;
use fsl_cst::{CompleteDiagnostic, ParsedSource, SyntaxLimits};
use fsl_foundation::{
    diagnostic::StageFailure, selection::ProfileCatalog, Phase, Setting, SettingLimits, Source,
};
use fsl_replay::spine::{DependencyInput, PreparedPositionInputs, StateClauseExecutionPoints};
use fsl_replay::{CallerLimits, CompileRequest};
use fsl_replay_base::limits::{default_value_limits, CallerLimitsExt};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

use super::{
    AuthoringDocument, DocumentAnswer, DocumentBinding, DocumentFailure, DocumentPositionRequest,
    DocumentRequest, DocumentResult, DocumentRevision, DocumentSnapshot, FormatResponse,
    PositionAnswer, PositionResult,
};
use crate::complete::{CompleteParser, SourceEdit};

pub(super) struct Snapshot {
    pub source: Source,
    pub revision: DocumentRevision,
    parsed: SnapshotParse,
}

enum SnapshotParse {
    Ordinary(Result<ParsedSource, Box<CompleteDiagnostic>>),
    Prepared(Arc<PreparedPositionInputs>),
}

pub(super) struct CompilerInputs {
    pub catalog: ProfileCatalog,
    pub packages: ModelPackageInput,
    pub dependencies: DependencyInput,
    pub package_name: String,
    pub execution_points: Option<StateClauseExecutionPoints>,
    pub temporal_selections: Vec<fsl_package_base::TemporalClockSelection>,
    pub integer_division: Option<filament_checked::integer_division::AdmittedIntegerDivision>,
    pub limits: CallerLimits,
    pub cancel: Cancel,
}

impl AuthoringDocument {
    /// Open an admitted source through the existing process-owned parser.
    /// Parsing failures remain with the snapshot for a bound request to report.
    #[implements("FSpec-FR-302-AC-1", "FSpec-FR-303-AC-3")]
    pub fn open(parser: Arc<CompleteParser>, source: Source, limits: SyntaxLimits) -> Self {
        let parsed = parse_snapshot(&parser, source.clone(), limits);
        Self::with_snapshot(parser, source, SnapshotParse::Ordinary(parsed))
    }

    /// Open the exact command-prepared source and retain its original CST.
    #[implements("FSpec-FR-302-AC-1", "FSpec-FR-303-AC-3")]
    pub fn open_prepared(parser: Arc<CompleteParser>, inputs: Arc<PreparedPositionInputs>) -> Self {
        Self::with_snapshot(
            parser,
            inputs.source().clone(),
            SnapshotParse::Prepared(inputs),
        )
    }

    fn with_snapshot(parser: Arc<CompleteParser>, source: Source, parsed: SnapshotParse) -> Self {
        Self {
            parser,
            current: Arc::new(Snapshot {
                source,
                revision: DocumentRevision {
                    owner: Arc::new(()),
                    snapshot: Arc::new(()),
                },
                parsed,
            }),
        }
    }

    /// Capture the current source and immutable copies of the compiler inputs.
    /// The compile unit must name these exact bytes, labels and display path.
    /// Its borrowed unit is not retained, so this request can outlive later edits.
    #[implements("FSpec-FR-303-AC-2", "FSpec-FR-303-AC-3")]
    pub fn request(
        &self,
        profile: &str,
        catalog: &ProfileCatalog,
        compile: CompileRequest<'_>,
        cancel: &Cancel,
    ) -> DocumentRequest {
        let source = &self.current.source;
        let binding = DocumentBinding {
            source: compile.unit.source.clone(),
            revision: self.current.revision.clone(),
            profile: profile.to_owned(),
        };
        let admission = (compile.unit.source != *source.identity()
            || compile.unit.path != source.path()
            || compile.unit.bytes != source.text().as_bytes())
        .then(|| {
            fsl_cst::diagnostic::error_without_region(
                source,
                fsl_cst::CompleteCode::InvalidSourceMap,
                fsl_cst::CompleteCause::Host(fsl_cst::HostCause::RequestRevision),
                Phase::SourceMap,
                "authoring request does not name its owner's current source snapshot",
            )
        });
        let mut limits = CallerLimits::for_request(
            &compile.limits,
            default_value_limits(),
            compile.replay_limits,
        );
        // Compilation does not format; this operation also consumes the owner's
        // independent format setting, through the same typed limits setter.
        for (setting, value) in compile.limits.iter() {
            if setting == Setting::FormatOutputBytes {
                limits.set_bound(setting, value);
            }
        }
        DocumentRequest {
            parser: Arc::clone(&self.parser),
            snapshot: Arc::clone(&self.current),
            binding,
            admission,
            inputs: CompilerInputs {
                catalog: catalog.clone(),
                packages: compile.packages.clone(),
                dependencies: compile.dependencies.clone(),
                package_name: compile.unit.package_name,
                execution_points: compile.execution_points.cloned(),
                temporal_selections: compile.temporal_selections.to_vec(),
                integer_division: compile.integer_division.copied(),
                limits,
                cancel: cancel.clone(),
            },
        }
    }

    /// Read the current immutable source text.
    pub fn text(&self) -> &str {
        self.current.source.text()
    }

    /// Publish an answer only when its private owner/snapshot identity is current.
    #[implements("FSpec-FR-303-AC-3", "FR-001-AC-12")]
    pub fn receive<T>(&self, answer: DocumentAnswer<T>) -> DocumentResult<T> {
        if answer.binding.revision != self.current.revision {
            return DocumentResult::Stale {
                requested: answer.binding,
                current: self.current.revision.clone(),
            };
        }
        DocumentResult::Current {
            requested: answer.binding,
            outcome: answer.outcome,
        }
    }

    /// Seal a position in this exact source revision with its prepared inputs.
    #[implements("FSpec-FR-303-AC-3", "FSpec-FR-303-AC-4", "FSpec-FR-303-AC-5")]
    pub fn position_request(
        &self,
        inputs: Arc<PreparedPositionInputs>,
        byte_offset: usize,
    ) -> DocumentPositionRequest {
        let source = &self.current.source;
        let prepared = inputs.source();
        let admission = (prepared.identity() != source.identity()
            || prepared.path() != source.path()
            || prepared.text() != source.text())
        .then(|| {
            fsl_cst::diagnostic::error_without_region(
                source,
                fsl_cst::CompleteCode::InvalidSourceMap,
                fsl_cst::CompleteCause::Host(fsl_cst::HostCause::RequestRevision),
                Phase::SourceMap,
                "prepared position inputs do not name this source snapshot",
            )
        });
        DocumentPositionRequest {
            snapshot: Arc::clone(&self.current),
            inputs,
            byte_offset,
            admission,
        }
    }

    /// Publish an answer only when its private originating revision is current.
    #[implements("FSpec-FR-303-AC-3", "FR-001-AC-12")]
    pub fn receive_position<T>(&self, answer: PositionAnswer<T>) -> PositionResult<T> {
        if answer.binding.revision != self.current.revision {
            return PositionResult::Stale {
                requested: answer.binding,
                current: self.current.revision.clone(),
            };
        }
        PositionResult::Current {
            requested: answer.binding,
            outcome: answer.outcome,
        }
    }

    /// Apply intentionally authored raw edits against a retained request's origin.
    /// The request need not have been processed or received.
    /// Computed format batches are accepted only by `apply_format`.
    #[implements("FSpec-FR-302-AC-3", "FSpec-FR-303-AC-3", "FR-001-AC-12")]
    pub fn edit(
        &mut self,
        origin: &DocumentRequest,
        edits: &[SourceEdit],
        catalog: &ProfileCatalog,
        limits: SyntaxLimits,
    ) -> DocumentResult<DocumentBinding> {
        let expected = &origin.binding;
        if expected.revision != self.current.revision {
            return DocumentResult::Stale {
                requested: expected.clone(),
                current: self.current.revision.clone(),
            };
        }
        let outcome = match &origin.admission {
            Some(error) => Err(DocumentFailure::Cst(error.clone())),
            None => self.apply_edits(expected, edits, catalog, limits),
        };
        DocumentResult::Current {
            requested: expected.clone(),
            outcome,
        }
    }

    /// Consume a sealed formatting batch and recheck its origin at mutation.
    #[implements("FSpec-FR-303-AC-1", "FSpec-FR-303-AC-3")]
    pub fn apply_format(&mut self, response: FormatResponse) -> DocumentResult<DocumentBinding> {
        if response.binding.revision != self.current.revision {
            return DocumentResult::Stale {
                requested: response.binding,
                current: self.current.revision.clone(),
            };
        }
        let correspondence_holds = response.correspondence.iter().all(|entry| {
            self.current.source.slice(entry.original) == response.candidate.slice(entry.formatted)
        });
        let outcome = if correspondence_holds {
            self.apply_edits(
                &response.binding,
                &response.edits,
                &response.catalog,
                response.limits,
            )
        } else {
            Err(DocumentFailure::Cst(
                fsl_cst::diagnostic::error_without_region(
                    &self.current.source,
                    fsl_cst::CompleteCode::InvalidProjectionCorrespondence,
                    fsl_cst::CompleteCause::CorrespondenceLoss,
                    Phase::Format,
                    "format correspondence does not belong to the current source",
                ),
            ))
        };
        DocumentResult::Current {
            requested: response.binding,
            outcome,
        }
    }

    #[implements("FSpec-FR-302-AC-3", "FSpec-FR-303-AC-3", "FR-001-AC-12")]
    fn apply_edits(
        &mut self,
        expected: &DocumentBinding,
        edits: &[SourceEdit],
        catalog: &ProfileCatalog,
        limits: SyntaxLimits,
    ) -> Result<DocumentBinding, DocumentFailure> {
        let fallback;
        let parsed = match &self.current.parsed {
            SnapshotParse::Ordinary(parsed) => parsed
                .as_ref()
                .map_err(|error| DocumentFailure::Cst(error.clone()))?,
            SnapshotParse::Prepared(inputs) => match inputs.syntax() {
                Some(parsed) => parsed,
                None => {
                    fallback = parse_snapshot(&self.parser, self.current.source.clone(), limits)
                        .map_err(DocumentFailure::Cst)?;
                    &fallback
                }
            },
        };
        super::validate_binding(parsed, expected, catalog).map_err(DocumentFailure::Cst)?;
        let parsed = crate::complete::apply_edits_with_catalog(
            &self.parser,
            parsed,
            expected.source.clone(),
            edits,
            catalog,
            limits,
        )
        .map_err(DocumentFailure::Cst)?;
        let revision = DocumentRevision {
            owner: Arc::clone(&self.current.revision.owner),
            snapshot: Arc::new(()),
        };
        let binding = DocumentBinding {
            source: parsed.source().identity().clone(),
            revision: revision.clone(),
            profile: expected.profile.clone(),
        };
        self.current = Arc::new(Snapshot {
            source: parsed.source().clone(),
            revision,
            parsed: SnapshotParse::Ordinary(Ok(parsed)),
        });
        Ok(binding)
    }
}

fn parse_snapshot(
    parser: &CompleteParser,
    source: Source,
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    #[cfg(test)]
    OWNER_PARSER_RUNS.with(|runs| runs.set(runs.get() + 1));
    parser.context.parse_source(source, limits)
}

#[cfg(test)]
thread_local! {
    static OWNER_PARSER_RUNS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[implements("FSpec-FR-303-AC-2")]
pub(super) fn admit(request: &DocumentRequest) -> Result<ParsedSource, DocumentFailure> {
    if let Some(error) = &request.admission {
        return Err(DocumentFailure::Cst(error.clone()));
    }
    // Poll the actual shared owner handle; no caller-supplied cancellation flag.
    let _ = request.inputs.cancel.poll();
    if let Some(cause) = request.inputs.cancel.cause() {
        return Err(DocumentFailure::Compiler(Box::new(
            StageFailure::Cancelled(cause),
        )));
    }
    let parsed = parse(request, &request.snapshot.source)?;
    super::validate_binding(&parsed, &request.binding, &request.inputs.catalog)
        .map_err(DocumentFailure::Cst)?;
    Ok(parsed)
}

#[implements("FSpec-FR-303-AC-1", "FSpec-FR-303-AC-2")]
pub(super) fn parse(
    request: &DocumentRequest,
    source: &Source,
) -> Result<ParsedSource, DocumentFailure> {
    #[cfg(test)]
    OWNER_PARSER_RUNS.with(|runs| runs.set(runs.get() + 1));
    let result = request.parser.context.parse_with_cancel(
        source.identity().clone(),
        source.path(),
        source.text().as_bytes(),
        request.inputs.limits.spine.source,
        &request.inputs.cancel,
    );
    // A parser stop belongs to the original cancellation owner, including a
    // stop reached while recovering syntax, rather than to a CST error map.
    if let Some(cause) = request.inputs.cancel.cause() {
        return Err(DocumentFailure::Compiler(Box::new(
            StageFailure::Cancelled(cause),
        )));
    }
    result.map_err(DocumentFailure::Cst)
}

#[implements("FSpec-FR-303-AC-2")]
pub(super) fn analyze(request: &DocumentRequest) -> Result<DocumentSnapshot, DocumentFailure> {
    let parsed = admit(request)?;
    // Recoveries remain useful authoring diagnostics but never become a checked artifact.
    if parsed.is_admissible() {
        super::checking::checked(request, parsed.source())?;
    }
    super::syntax_snapshot(&parsed, request.binding.clone(), &request.inputs.catalog)
        .map_err(DocumentFailure::Cst)
}

#[implements("FSpec-FR-303-AC-1", "FR-003-AC-9")]
pub(super) fn format(request: &DocumentRequest) -> Result<FormatResponse, DocumentFailure> {
    let parsed = admit(request)?;
    let original = super::checking::emitted(request, parsed.source())?;
    let response = super::format_syntax(request, &parsed)?;
    let candidate = &response.candidate;
    let emitted = super::checking::emitted_formatted(request, candidate, &response.correspondence)
        .map_err(|failure| DocumentFailure::FormatCandidate {
            source: candidate.clone(),
            refusal: Box::new(failure),
        })?;
    if !super::checking::same_semantics(&original, &emitted)? {
        return Err(DocumentFailure::FormatCandidate {
            source: candidate.clone(),
            refusal: Box::new(DocumentFailure::Cst(
                fsl_cst::diagnostic::error_without_region(
                    candidate,
                    fsl_cst::CompleteCode::InvalidProjectionCorrespondence,
                    fsl_cst::CompleteCause::CorrespondenceLoss,
                    Phase::Format,
                    "formatted source changed the checked semantic package",
                ),
            )),
        });
    }
    Ok(response)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_foundation::SourceIdentity;
    use fsl_replay::{CompileUnit, ReplayLimits, StageLimits};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-TC-223", "FSpec-FR-303-AC-4")]
    fn a_fresh_prepared_owner_performs_no_root_parse_and_checks_once() {
        use fsl_command::command::{prepare_check_position, CheckExtensionInput, CheckInputs};
        use std::collections::BTreeMap;

        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("unsaved.native");
        let extension = directory.path().join("retention.json");
        let definition = serde_json::json!({
            "grammar_schema": {"productions": [
                {"keyword": "retention", "clauses": ["subject", "days"]}
            ]},
            "typed_node_schema": {"nodes": [
                {"keyword": "retention", "node_kind": "retention", "clauses": [
                    {"name": "subject", "type": "Text"},
                    {"name": "days", "type": "Int[1, 3650]"}
                ]}
            ]}
        });
        let overlays =
            BTreeMap::from([(extension.clone(), serde_json::to_vec(&definition).unwrap())]);
        let inputs = CheckInputs {
            extensions: vec![CheckExtensionInput {
                authority: "agent-ix".into(),
                identity: "ext.retention".into(),
                file: extension,
                depends_on: Vec::new(),
                capabilities: Vec::new(),
            }],
            ..CheckInputs::default()
        };
        let source = "language \"ix:native\" edition \"1-draft\";\n\
            profile p = \"filament.value.complete/v1\";\n\
            profile r = \"ext.retention\";\n\
            retention Audit { subject: \"audit\", days: 30 }\n\
            function f using p(x: Boolean): Boolean pure { x }";
        let cancel = Cancel::new();
        fsl_replay::spine::POSITION_UNIT_FINISHES.with(|finishes| finishes.set(0));
        let prepared = Arc::new(
            prepare_check_position(&path, &inputs, source.as_bytes(), &overlays, &cancel).unwrap(),
        );
        assert!(prepared.syntax().unwrap().is_admissible());
        assert_eq!(
            fsl_replay::spine::POSITION_UNIT_FINISHES.with(std::cell::Cell::get),
            0
        );
        OWNER_PARSER_RUNS.with(|runs| runs.set(0));
        let owner = AuthoringDocument::open_prepared(
            Arc::new(CompleteParser::new()),
            Arc::clone(&prepared),
        );
        let request = owner.position_request(prepared, source.rfind('x').unwrap());
        assert!(matches!(
            owner.receive_position(super::super::navigate_document(&request)),
            PositionResult::Current {
                outcome: Ok(super::super::NavigationAnswer::Bound { .. }),
                ..
            }
        ));
        assert_eq!(OWNER_PARSER_RUNS.with(std::cell::Cell::get), 0);
        assert_eq!(
            fsl_replay::spine::POSITION_UNIT_FINISHES.with(std::cell::Cell::get),
            1
        );
    }

    fn request(value: u8) -> (AuthoringDocument, DocumentRequest) {
        let text = format!("language \"ix:native\" edition \"1-draft\";profile p=\"filament.value.complete/v1\";function f using p():Integer pure{{{value}}}");
        let identity = SourceIdentity::new("test", "authoring-semantic-control");
        let source = fsl_cst::diagnostic::read_source(
            identity.clone(),
            "control.native",
            text.as_bytes(),
            SyntaxLimits::default().source_bytes,
        )
        .unwrap();
        let owner = AuthoringDocument::open(
            Arc::new(CompleteParser::new()),
            source,
            SyntaxLimits::default(),
        );
        let request = capture(&owner, "filament.value.complete/v1", &[]);
        (owner, request)
    }

    fn capture(
        owner: &AuthoringDocument,
        profile: &str,
        selections: &[fsl_package_base::TemporalClockSelection],
    ) -> DocumentRequest {
        capture_with_cancel(owner, profile, selections, &Cancel::new())
    }

    fn capture_with_cancel(
        owner: &AuthoringDocument,
        profile: &str,
        selections: &[fsl_package_base::TemporalClockSelection],
        cancel: &Cancel,
    ) -> DocumentRequest {
        let packages = ModelPackageInput::new();
        let dependencies = DependencyInput::default();
        let mut compile = CompileRequest::new(
            CompileUnit {
                source: owner.current.source.identity().clone(),
                package_name: "test/control".into(),
                path: owner.current.source.path(),
                bytes: owner.text().as_bytes(),
            },
            &packages,
            &dependencies,
            StageLimits::default(),
            ReplayLimits::default(),
        );
        compile.temporal_selections = selections;
        let catalog = ProfileCatalog::new([
            "filament.value.complete/v1",
            "filament.temporal.timestamped-event.finite-window/v1",
        ])
        .unwrap();
        owner.request(profile, &catalog, compile, cancel)
    }

    #[test]
    #[trace("FSpec-FR-303-AC-1", "FR-003-AC-9")]
    fn real_semantic_difference_is_rejected_and_second_format_has_no_edits() {
        let (mut owner, first) = request(1);
        let (_, different) = request(2);
        let left = super::super::checking::emitted(&first, &first.snapshot.source).unwrap();
        let right =
            super::super::checking::emitted(&different, &different.snapshot.source).unwrap();
        assert!(
            !super::super::checking::same_semantics(&left, &right).unwrap(),
            "same source identity and package name cannot hide a changed checked value"
        );
        let response = format(&first).unwrap();
        assert!(!response.edits.is_empty());
        assert!(matches!(
            owner.apply_format(response),
            DocumentResult::Current { outcome: Ok(_), .. }
        ));
        let second = capture(&owner, "filament.value.complete/v1", &[]);
        assert!(
            format(&second).unwrap().edits.is_empty(),
            "idempotence means no generated edits"
        );
    }

    #[test]
    #[trace("FSpec-FR-303-AC-1", "FR-003-AC-9")]
    fn configured_temporal_clock_retains_its_authority_across_moved_spans() {
        let text = "language \"ix:native\" edition \"1-draft\";profile v=\"filament.value.complete/v1\";profile t=\"filament.temporal.timestamped-event.finite-window/v1\";record Reading{level:Int[0,9];}temporal Seen using t over(r:Reading)clock \"plant-ms\" on origin{eventually[0,5] holds(r.level=2)}";
        let source = fsl_cst::diagnostic::read_source(
            SourceIdentity::new("test", "clock"),
            "clock.native",
            text.as_bytes(),
            SyntaxLimits::default().source_bytes,
        )
        .unwrap();
        let mut owner = AuthoringDocument::open(
            Arc::new(CompleteParser::new()),
            source,
            SyntaxLimits::default(),
        );
        let unselected = capture(
            &owner,
            "filament.temporal.timestamped-event.finite-window/v1",
            &[],
        );
        let checked =
            super::super::checking::checked(&unselected, &unselected.snapshot.source).unwrap();
        let graph = checked.package().checker_record();
        let selections = [fsl_package::temporal_clock_selection(
            graph.source().clone(),
            graph.temporal_clause_facts()[0].span(),
            filament_contract_model::ClockConfiguration::TimestampedEvent {
                timestamp_unit: "ms".into(),
            },
        )];
        let request = capture(
            &owner,
            "filament.temporal.timestamped-event.finite-window/v1",
            &selections,
        );
        let response = format(&request).unwrap();
        assert_ne!(response.candidate.text(), text);
        assert!(matches!(
            owner.apply_format(response),
            DocumentResult::Current { outcome: Ok(_), .. }
        ));
    }

    #[test]
    #[trace("FSpec-FR-303-AC-1")]
    fn candidate_parse_retains_the_original_cancellation_owner_and_candidate_source() {
        use std::sync::{
            atomic::{AtomicUsize, Ordering},
            OnceLock,
        };
        let (owner, first) = request(1);
        let parsed = admit(&first).unwrap();
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let held = Arc::downgrade(&slot);
        let polls = Arc::new(AtomicUsize::new(0));
        let count = Arc::clone(&polls);
        let cancel = Cancel::observing(move || {
            if count.fetch_add(1, Ordering::SeqCst) + 1 == 2 {
                held.upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(filament_exact::CancelCause::Requested);
            }
        });
        slot.set(cancel.clone()).unwrap();
        let origin = capture_with_cancel(&owner, "filament.value.complete/v1", &[], &cancel);
        let failure = super::super::format_syntax(&origin, &parsed).unwrap_err();
        let DocumentFailure::FormatCandidate { source, refusal } = failure else {
            panic!("candidate-only parser stop retains its bytes");
        };
        assert_ne!(source.text(), owner.text());
        assert_eq!(source.identity(), first.snapshot.source.identity());
        assert_eq!(source.path(), first.snapshot.source.path());
        assert_eq!(polls.load(Ordering::SeqCst), 2);
        assert!(
            matches!(*refusal, DocumentFailure::Compiler(failure) if matches!(*failure, StageFailure::Cancelled(filament_exact::CancelCause::Requested)))
        );
    }
}
