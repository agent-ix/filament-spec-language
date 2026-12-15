// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-026: construct typed JSON views of native outcomes and actual provenance.

mod run_report;
mod types;

use super::{IntakeLimitKind, RunCause, RunError, RunResult};
use crate::formal_source::FormalSource;
use fsl_foundation::source::SourceReadCause;
use fsl_foundation::Diagnostic;
use fsl_replay::spine::NativeRunResultError;
use ix_trace_rs::implements;
use serde_json::Value;

/// Immutable JSON produced from the typed native result schema.
/// Construction stays inside the output adapter; callers can inspect or serialize it.
#[derive(Debug, serde::Serialize)]
#[serde(transparent)]
pub struct NativeResult(
    NativeResultDocument,
    #[serde(skip)] Option<std::rc::Rc<()>>,
);

/// Storage allocated under the original read owner before computation begins.
/// Its unique preparation handle cannot be cloned or publicly constructed.
#[derive(Debug)]
pub(in crate::command) struct PreparedAnalyzeDocument(std::rc::Rc<OriginalAnalyzeDocument>);

/// The original produced JSON is immutable and shared only after its one move.
/// Native evidence remains on the separate protected typed completion.
#[derive(Debug)]
pub(in crate::command) struct OriginalAnalyzeDocument(Value);
impl OriginalAnalyzeDocument {
    pub(in crate::command) fn value(&self) -> &Value {
        &self.0
    }
}
impl PreparedAnalyzeDocument {
    pub(in crate::command) fn prepare(
        selection: &fsl_analyze::analyze::document::AnalyzeSelection<'_>,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<Self, fsl_replay::NativeProtocolPrefixRefusal> {
        selection.admit_recording_read(
            filament_contract_model::NativeJoinChargeKind::Storage,
            (std::mem::size_of::<OriginalAnalyzeDocument>() + 2 * std::mem::size_of::<usize>())
                as u128,
            locus,
        )?;
        // No result, terminal or proof is present during preparation.
        Ok(Self(std::rc::Rc::new(OriginalAnalyzeDocument(Value::Null))))
    }

    pub(in crate::command) fn finish(
        mut self,
        document: Value,
    ) -> std::rc::Rc<OriginalAnalyzeDocument> {
        // This preparation type exposes no handle or Clone implementation.
        std::rc::Rc::get_mut(&mut self.0)
            .expect("unshared private result preparation")
            .0 = document;
        self.0
    }
}
impl Drop for OriginalAnalyzeDocument {
    fn drop(&mut self) {
        fsl_foundation::node_wire::discard_node_json(std::mem::take(&mut self.0));
    }
}

#[derive(Debug)]
enum NativeResultDocument {
    Ordinary(Value),
    Original(std::rc::Rc<OriginalAnalyzeDocument>),
}
impl NativeResultDocument {
    fn value(&self) -> &Value {
        match self {
            Self::Ordinary(value) => value,
            Self::Original(value) => value.value(),
        }
    }
    // These two private mutations serve ordinary export/generated-flow adapters.
    // A protected recording result has no mutable document route.
    fn ordinary_mut(&mut self) -> &mut Value {
        match self {
            Self::Ordinary(value) => value,
            Self::Original(_) => {
                unreachable!("ordinary output adapter received protected recording output")
            }
        }
    }
}
impl serde::Serialize for NativeResultDocument {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde::Serialize::serialize(self.value(), serializer)
    }
}
impl Drop for NativeResultDocument {
    fn drop(&mut self) {
        if let Self::Ordinary(value) = self {
            fsl_foundation::node_wire::discard_node_json(std::mem::take(value));
        }
    }
}

impl NativeResult {
    fn ordinary(document: Value) -> Self {
        Self(NativeResultDocument::Ordinary(document), None)
    }
    /// The native result document's canonical RFC 8785 bytes.
    #[implements("FR-286-AC-26", "FR-286-AC-32")]
    pub fn to_bytes(&self) -> Result<Vec<u8>, fsl_foundation::canonical_json::CanonicalJsonError> {
        fsl_foundation::canonical_json::encode_value(self.as_value())
    }

    /// The in-process `check` command's native check outcome document.
    pub(super) fn check_document(document: Value) -> Self {
        Self::ordinary(document)
    }

    /// The `export` run result: FSpec FR-817's outcome as the `export` member.
    pub(super) fn export_document(document: Value) -> Self {
        Self::ordinary(document)
    }

    /// The FR-1038 plan run result: FSpec FR-824's outcome as the
    /// `verification_plan` member.
    #[implements("FR-1038-AC-1")]
    pub(super) fn plan_document(document: Value) -> Self {
        Self::ordinary(Value::Object(
            [("verification_plan".to_owned(), document)]
                .into_iter()
                .collect(),
        ))
    }

    /// The FR-621 `analyze` document, written by `fsl-analyze`.
    pub(super) fn analyze_document(document: Value) -> Self {
        Self::ordinary(document)
    }

    /// Mark generated flow items whose bounded tuple expansion stopped
    /// before analysis. The result remains the ordinary analyze document;
    /// only those item records and their aggregate gaps change.
    pub(super) fn mark_flow_items_incomplete(
        &mut self,
        claim_names: &std::collections::BTreeSet<String>,
    ) {
        self.1 = None;
        let document = self.0.ordinary_mut();
        let Some(items) = document.get_mut("items").and_then(Value::as_array_mut) else {
            return;
        };
        let mut stopped = std::collections::BTreeSet::new();
        for item in items {
            if !item
                .get("claim_name")
                .and_then(Value::as_str)
                .is_some_and(|name| claim_names.contains(name))
            {
                continue;
            }
            let Some(index) = item.get("request_index").and_then(Value::as_u64) else {
                continue;
            };
            stopped.insert(index);
            item["category"] = Value::String("incomplete".to_owned());
            let Some(record) = item.get_mut("record").and_then(Value::as_object_mut) else {
                continue;
            };
            let request_index = record.get("request_index").cloned();
            record.clear();
            if let Some(request_index) = request_index {
                record.insert("request_index".to_owned(), request_index);
            }
            record.insert("result".to_owned(), Value::String("incomplete".to_owned()));
            record.insert(
                "cause".to_owned(),
                serde_json::json!({"kind": "limit-reached"}),
            );
            record.insert(
                "category".to_owned(),
                Value::String("incomplete".to_owned()),
            );
        }
        if stopped.is_empty() {
            return;
        }
        if let Some(gaps) = document
            .pointer_mut("/aggregate/gaps")
            .and_then(Value::as_array_mut)
        {
            for gap in gaps {
                if gap
                    .get("request_index")
                    .and_then(Value::as_u64)
                    .is_some_and(|i| stopped.contains(&i))
                {
                    gap["result"] = Value::String("incomplete".to_owned());
                }
            }
        }
        document["category"] = Value::String("incomplete".to_owned());
    }

    /// The FR-644 `filament.monitor-run/1` document.
    pub(super) fn monitor_document(document: Value) -> Self {
        Self::ordinary(document)
    }

    /// The FR-931 `native-tl-lowering-result/1` document.
    pub(super) fn lowering_document(
        document: &fsl_analyze::tl_lowering_result::TlLoweringDocument,
    ) -> Result<Self, serde_json::Error> {
        serde_json::to_value(document).map(Self::ordinary)
    }

    /// The FR-1030 `native-refinement-transfer-result/1` document.
    pub(super) fn transfer_document(
        document: &super::wire::RefinementTransferDocument,
    ) -> Result<Self, serde_json::Error> {
        serde_json::to_value(document).map(Self::ordinary)
    }

    /// FR-1037's bounded synthesis outcome.
    pub(super) fn synthesis_document(document: Value) -> Self {
        Self::ordinary(document)
    }

    /// The FR-752 `native-model-based-test-result/1` document of a direct
    /// model-based test request.
    pub(super) fn model_based_test_document(
        document: &super::wire::ModelBasedTestDocument,
    ) -> Result<Self, serde_json::Error> {
        serde_json::to_value(document).map(Self::ordinary)
    }

    /// The FR-862 replay result: FR-323's `results` disposition.
    pub(super) fn replay_document(document: Value) -> Self {
        Self::ordinary(document)
    }

    /// The FR-651 result document for several independently settled items.
    pub(super) fn items_document(document: Value) -> Self {
        Self::ordinary(document)
    }

    /// Bind the immutable output only inside its original private computation.
    #[implements("FR-621-AC-42")]
    pub(in crate::command) fn analyze_document_bound(
        document: std::rc::Rc<OriginalAnalyzeDocument>,
        session: std::rc::Rc<()>,
    ) -> Self {
        Self(
            NativeResultDocument::Original(document),
            Some(session),
        )
    }

    #[implements("FR-621-AC-42")]
    pub(in crate::command) fn is_original_analyze_result(&self, session: &std::rc::Rc<()>) -> bool {
        self.1
            .as_ref()
            .is_some_and(|owner| std::rc::Rc::ptr_eq(owner, session))
    }

    /// Inspect the encoded observations without changing the admitted shape.
    pub fn as_value(&self) -> &Value {
        self.0.value()
    }
}

impl std::fmt::Display for NativeResult {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_value().fmt(formatter)
    }
}

fn diagnostic(value: &Diagnostic) -> types::Diagnostic<'_> {
    types::Diagnostic {
        phase: value.phase.as_str(),
        code: value.code.as_str(),
        message: &value.message,
        source: &value.source,
        path: &value.path,
        span: value.span,
        upstream: None,
        feature: None,
        declaration: None,
        profile: None,
        identity: value
            .identity_cause()
            .and_then(SourceReadCause::identity_fields),
    }
}

// The command envelope keeps the source path and span alongside the E4
// catalog fields. The outcome document carries its locus separately.
#[implements("FR-255-AC-1", "FR-255-AC-50")]
fn emission_fields(
    refusal: &fsl_replay::spine::CompileRefusal,
) -> Option<serde_json::Map<String, Value>> {
    if !refusal.limit()?.setting().is_emission_limit() {
        return None;
    }
    Some(
        refusal
            .fields()?
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value.into()))
            .collect(),
    )
}

#[implements("FR-026-AC-3")]
#[implements("FR-026-AC-4")]
#[implements("FR-267-AC-35")]
#[implements("FR-267-AC-36")]
#[implements("FR-267-AC-37")]
#[implements("FSpec-FR-806-AC-9")]
#[implements("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4")]
#[ix_trace_rs::string_edge]
#[implements("FR-286-AC-21", "FR-286-AC-43", "FR-286-AC-45")]
#[implements("FR-255-AC-68")]
#[implements("FR-255-AC-1", "FR-255-AC-50")]
pub(super) fn error(error: &RunError, artifact: bool) -> Result<Value, serde_json::Error> {
    // Reuse the operation owner's diagnostic for both command representations.
    let admission = match &error.cause {
        RunCause::PlanOutputAdmission(_)
        | RunCause::AnalyzeAccounting(_)
        | RunCause::AnalyzeRefused(_)
        | RunCause::ReplayOutput { .. }
        | RunCause::ClauseOutput(_)
            if error.cause.code() == fsl_foundation::Code::StageLimitExceeded =>
        {
            Some(error.outcome_document())
        }
        _ => None,
    };
    let owner_diagnostic = match &error.cause {
        RunCause::Replay(failure) if failure.refusal.output_admission_failure().is_some() => {
            failure.outcome.diagnostics().first()
        }
        _ => admission
            .as_ref()
            .and_then(|document| document.diagnostics().first()),
    };
    let (stage, details) = match &error.cause {
        RunCause::Io { path, error } => (
            types::Stage::File,
            types::Details::Io {
                path: path.to_string_lossy(),
                os_code: error.raw_os_error(),
            },
        ),
        RunCause::NativeConstruction {
            requested,
            location,
        } => (
            types::Stage::Native(fsl_foundation::Phase::Evaluate),
            types::Details::Object(fsl_replay::outcome::native_allocation_details(
                *requested,
                location.as_ref(),
            )),
        ),
        RunCause::NativeConstructionShared(source) => {
            let fsl_eval::simulation::model::ClauseOutcome::Allocation {
                requested,
                location,
            } = source.as_ref()
            else {
                return Err(serde::ser::Error::custom(
                    "the retained native construction source is not an allocation outcome",
                ));
            };
            (
                types::Stage::Native(fsl_foundation::Phase::Evaluate),
                types::Details::Object(fsl_replay::outcome::native_allocation_details(
                    *requested,
                    location.as_ref(),
                )),
            )
        }
        RunCause::NativeConstructionRetained(source) => {
            let fsl_eval::simulation::model::ClauseOutcome::Allocation {
                requested,
                location,
            } = &**source
            else {
                return Err(serde::ser::Error::custom(
                    "the retained plan source is not an allocation outcome",
                ));
            };
            (
                types::Stage::Native(fsl_foundation::Phase::Evaluate),
                types::Details::Object(fsl_replay::outcome::native_allocation_details(
                    *requested,
                    location.as_ref(),
                )),
            )
        }
        RunCause::ClauseOutput(_) if owner_diagnostic.is_some() => {
            (types::Stage::Output, types::Details::Empty {})
        }
        RunCause::ClauseOutput(_) if let Some(original) = error.cause.codec_failure() => {
            let diagnostic = fsl_replay::OutcomeDiagnostic::from_cause_codec_error(original);
            let mut diagnostic = serde_json::to_value(diagnostic)?;
            let details = match diagnostic
                .as_object_mut()
                .and_then(|members| members.remove("details"))
            {
                Some(serde_json::Value::Object(details)) => types::Details::Object(details),
                Some(serde_json::Value::Null) | None => types::Details::Empty {},
                Some(_) => {
                    return Err(serde::ser::Error::custom(
                        "the canonical codec diagnostic details must be an object or null",
                    ))
                }
            };
            (types::Stage::Output, details)
        }
        RunCause::PlanOutputAdmission(_) | RunCause::AnalyzeAccounting(_) => {
            (types::Stage::Request, types::Details::Empty {})
        }
        RunCause::Json(error) => (
            types::Stage::Request,
            types::Details::Json {
                line: error.line(),
                column: error.column(),
            },
        ),
        RunCause::Output(_) => (types::Stage::Output, types::Details::Empty {}),
        RunCause::RecordingResultRead(error) => (
            types::Stage::Output,
            types::Details::Object(super::recording_read_details(error)),
        ),
        RunCause::MissingMembers { .. } | RunCause::FormatNotRead { .. } => (
            types::Stage::Request,
            error
                .cause
                .request_details()
                .map_or(types::Details::Empty {}, types::Details::Object),
        ),
        RunCause::Limit(kind) => (
            types::Stage::Intake,
            match kind {
                IntakeLimitKind::FileBytes => types::Details::FileBytes {
                    limit: kind.as_str(),
                },
                IntakeLimitKind::RequestBytes { maximum } => types::Details::ConfiguredBytes {
                    limit: kind.as_str(),
                    maximum: *maximum,
                    option: "--request-bytes",
                },
                IntakeLimitKind::FixedRequestBytes { maximum } => types::Details::FixedBytes {
                    limit: kind.as_str(),
                    maximum: *maximum,
                },
                IntakeLimitKind::DependentBytes { maximum } => types::Details::ConfiguredBytes {
                    limit: kind.as_str(),
                    maximum: *maximum,
                    option: "--dependent-bytes",
                },
                IntakeLimitKind::FixedDependentBytes { maximum } => types::Details::FixedBytes {
                    limit: kind.as_str(),
                    maximum: *maximum,
                },
                IntakeLimitKind::SelectedFiles {
                    category,
                    requested,
                    remaining,
                    maximum,
                } => types::Details::FileCount {
                    limit: kind.as_str(),
                    category: category.as_str(),
                    requested: *requested,
                    remaining: *remaining,
                    maximum: *maximum,
                },
            },
        ),
        RunCause::ExportMapper { .. } | RunCause::ExportOutput { .. } => (
            types::Stage::Spine(fsl_replay::spine::SpineStage::Emit),
            types::Details::Empty {},
        ),
        RunCause::ExportRequest { path, .. }
        | RunCause::PlanRequest { path, .. }
        | RunCause::SynthesisRequest { path, .. }
        | RunCause::ModelBasedTestRequest { path, .. } => (
            types::Stage::Request,
            types::Details::Object(serde_json::Map::from_iter([(
                "path".to_owned(),
                Value::String(path.clone()),
            )])),
        ),
        RunCause::ExportProtocolRequest { path, .. } => (
            types::Stage::Request,
            types::Details::Object(serde_json::Map::from_iter([(
                "path".to_owned(),
                Value::String(path.clone()),
            )])),
        ),
        RunCause::RequiresDirectory { member } => (
            types::Stage::Request,
            types::Details::Object(serde_json::Map::from_iter([
                ("member".to_owned(), Value::String(member.clone())),
                ("requires".to_owned(), Value::String("directory".to_owned())),
            ])),
        ),
        RunCause::ClauseRequest { member, reason } if member == "/call/relationships/producer" => (
            types::Stage::Request,
            types::Details::Object(serde_json::Map::from_iter([
                ("path".to_owned(), Value::String(member.clone())),
                ("cause".to_owned(), Value::String(reason.clone())),
            ])),
        ),
        RunCause::MonitorTargetRequest { .. } => (
            types::Stage::Request,
            types::Details::Object(serde_json::Map::from_iter([(
                "path".to_owned(),
                Value::String("/request/target".to_owned()),
            )])),
        ),
        RunCause::ClauseRequest { member, .. } if member == "/request/target" => (
            types::Stage::Request,
            types::Details::Object(serde_json::Map::from_iter([(
                "path".to_owned(),
                Value::String(member.clone()),
            )])),
        ),
        RunCause::ClauseRequest { member, .. }
            if member.starts_with("/call/arguments/")
                || member == "/call/relationships"
                || member.starts_with("/call/relationships/")
                || member.starts_with("/call/snapshot/relationships/") =>
        {
            (
                types::Stage::Request,
                types::Details::Object(serde_json::Map::from_iter([(
                    "path".to_owned(),
                    Value::String(member.clone()),
                )])),
            )
        }
        RunCause::ClauseRequest { .. }
        | RunCause::ClocksGivenTwice
        | RunCause::OutputGivenTwice
        | RunCause::OverrideUnapplied { .. }
        | RunCause::OutputExists { .. }
        | RunCause::ExtractionRequiresRun => (types::Stage::Request, types::Details::Empty {}),
        RunCause::TransferSelection {
            stage,
            member,
            details,
            ..
        } => (
            types::Stage::SpineRun(stage),
            // FR-267: `details` is an object; a refusal with no context of
            // its own names its locus (FR-1031).
            types::Details::Object(if details.is_empty() {
                serde_json::Map::from_iter([("path".to_owned(), Value::String(member.clone()))])
            } else {
                details.clone()
            }),
        ),
        RunCause::ExtensionCatalog(_) | RunCause::UnknownExtensionCapability(_) => (
            types::Stage::Spine(fsl_replay::spine::SpineStage::Forms),
            types::Details::Empty {},
        ),
        RunCause::ExtractionPackageConflict => (types::Stage::Request, types::Details::Empty {}),
        RunCause::ExtractionClauseCount { actual } => (
            types::Stage::Request,
            types::Details::Object(serde_json::Map::from_iter([(
                "actual".to_owned(),
                serde_json::json!(actual),
            )])),
        ),
        #[cfg(feature = "filament-extraction")]
        RunCause::InvalidQuireContext { diagnostics } => (
            types::Stage::QuireContext,
            types::Details::Object(serde_json::Map::from_iter([(
                "diagnostics".to_owned(),
                serde_json::json!(diagnostics),
            )])),
        ),
        #[cfg(feature = "filament-extraction")]
        RunCause::ExtractionFailure { stage, details, .. } => (
            match stage {
                super::ExtractionFailureStage::Quire => types::Stage::Quire,
                super::ExtractionFailureStage::Selection => types::Stage::ExtractionSelection,
            },
            types::Details::Object(details.clone()),
        ),
        RunCause::ClauseOutput(_) => (types::Stage::Output, types::Details::Empty {}),
        RunCause::Identifier { diagnostic, .. } => (
            types::Stage::Request,
            types::Details::Identifier(diagnostic),
        ),
        RunCause::SynthesisSnapshot { file, record } => {
            let path = record
                .path
                .iter()
                .map(|step| match step {
                    fsl_semantics::model::observation::PathStep::Field(name) => {
                        serde_json::json!({"field": name})
                    }
                    fsl_semantics::model::observation::PathStep::Index(index) => {
                        serde_json::json!({"index": index})
                    }
                    fsl_semantics::model::observation::PathStep::OptionValue => {
                        serde_json::json!({"option": true})
                    }
                })
                .collect::<Vec<_>>();
            let kernel = record.kernel.as_ref().map(|cause| {
                use filament_exact::ConstructionCause;
                match cause {
                    ConstructionCause::MissingField => serde_json::json!({"cause": "missing-field"}),
                    ConstructionCause::UndeclaredField => serde_json::json!({"cause": "undeclared-field"}),
                    ConstructionCause::DuplicateField => serde_json::json!({"cause": "duplicate-field"}),
                    ConstructionCause::NullForRequiredField => serde_json::json!({"cause": "null-for-required-field"}),
                    ConstructionCause::WrongArity { declared, supplied } => serde_json::json!({"cause": "wrong-arity", "declared": declared, "supplied": supplied}),
                    ConstructionCause::TypeMismatch => serde_json::json!({"cause": "type-mismatch"}),
                    ConstructionCause::MissingAdmissionAuthority => serde_json::json!({"cause": "missing-admission-authority"}),
                    ConstructionCause::DuplicateMember => serde_json::json!({"cause": "duplicate-member"}),
                    ConstructionCause::UuidNoncanonical => serde_json::json!({"cause": "uuid-noncanonical"}),
                    ConstructionCause::TimestampNoncanonical => serde_json::json!({"cause": "timestamp-noncanonical"}),
                    ConstructionCause::TimestampOutOfDomain => serde_json::json!({"cause": "timestamp-out-of-domain"}),
                    ConstructionCause::PlaceIdNoncanonical => serde_json::json!({"cause": "place-id-noncanonical"}),
                }
            });
            (
                types::Stage::Request,
                types::Details::Object(serde_json::Map::from_iter([
                    ("file".to_owned(), serde_json::json!(file)),
                    ("document_path".to_owned(), serde_json::json!(path)),
                    (
                        "pointer".to_owned(),
                        serde_json::json!("/request/synthesis/initial"),
                    ),
                    ("fields".to_owned(), serde_json::json!(record.fields)),
                    ("kernel".to_owned(), serde_json::json!(kernel)),
                ])),
            )
        }
        RunCause::SynthesisUnsupported {
            diagnostic: native,
            feature,
            declaration,
            profile,
        } => {
            let mut projected = diagnostic(native);
            projected.feature = feature.as_deref();
            projected.declaration = declaration.as_deref();
            projected.profile = profile.as_deref();
            (
                types::Stage::Native(native.phase),
                types::Details::Native(projected),
            )
        }
        RunCause::Native(error) => (
            types::Stage::Native(error.phase),
            types::Details::Native(diagnostic(error)),
        ),
        RunCause::Source(error) => (
            types::Stage::Native(error.native.phase),
            types::Details::Native(diagnostic(&error.native)),
        ),
        RunCause::ModelUnit(error) => (
            types::Stage::Spine(fsl_replay::spine::SpineStage::Intake),
            types::Details::Native(diagnostic(&error.native)),
        ),
        RunCause::UnitIntake(refusal) => (
            types::Stage::Spine(fsl_replay::spine::SpineStage::Intake),
            types::Details::Object(serde_json::Map::from_iter([
                ("alias".to_owned(), serde_json::json!(refusal.alias)),
                ("identity".to_owned(), serde_json::json!(refusal.identity)),
            ])),
        ),
        RunCause::CallSite(_) | RunCause::ModelPackageInput(_) => (
            types::Stage::Spine(fsl_replay::spine::SpineStage::Intake),
            types::Details::Empty {},
        ),
        RunCause::CompleteSelection(_)
        | RunCause::Libraries(_)
        | RunCause::CompleteRunSelection(_)
        | RunCause::EmptyCompileProgram
        | RunCause::AnalyzeRequest { .. }
        | RunCause::ProveRequest { .. }
        | RunCause::AnalyzeMemory { .. }
        | RunCause::AnalyzeUniverse(_)
        | RunCause::AnalyzeNotYetImplemented { .. }
        | RunCause::AnalyzeAmbiguousTimedPrecondition { .. }
        | RunCause::AnalyzeAmbiguousTimedPostcondition { .. }
        | RunCause::AnalyzeRefused(_)
        | RunCause::AnalyzeEmission(_)
        | RunCause::MonitorRefused(_)
        | RunCause::IntegerDivisionLaw { .. }
        | RunCause::TlSubject(_) => (types::Stage::Request, types::Details::Empty {}),
        RunCause::TlCorrespondence { value } => (
            types::Stage::Request,
            types::Details::Object(serde_json::Map::from_iter([
                (
                    "member".to_owned(),
                    Value::String("tl_lowering.correspondence".to_owned()),
                ),
                ("value".to_owned(), Value::String(value.clone())),
            ])),
        ),
        RunCause::TlClause { name } => (
            types::Stage::Request,
            types::Details::Object(serde_json::Map::from_iter([
                (
                    "member".to_owned(),
                    Value::String("tl_lowering.clause".to_owned()),
                ),
                ("name".to_owned(), Value::String(name.clone())),
            ])),
        ),
        RunCause::AnalyzePackage { pointer, .. } => (
            types::Stage::Request,
            pointer
                .as_ref()
                .map_or(types::Details::Empty {}, |pointer| {
                    types::Details::Object(serde_json::Map::from_iter([(
                        "path".to_owned(),
                        Value::String(pointer.clone()),
                    )]))
                }),
        ),
        RunCause::AnalyzeComposition(refusal) => match refusal.native_limit() {
            Some(limit) => (
                types::Stage::PackageRead,
                types::Details::Object(super::package_read_limit_details(limit, None)),
            ),
            None => (
                types::Stage::Request,
                match refusal.as_ref() {
                    fsl_analyze::analyze::document::CompositionSettlementRefusal::Request(
                        refusal,
                    ) => types::Details::Object(serde_json::Map::from_iter([(
                        "path".to_owned(),
                        Value::String(refusal.pointer()),
                    )])),
                    _ => types::Details::Empty {},
                },
            ),
        },
        RunCause::PackageReadLimit { limit, pointer, .. } => (
            types::Stage::PackageRead,
            types::Details::Object(super::package_read_limit_details(limit, pointer.as_deref())),
        ),
        RunCause::TlFault(_) => (types::Stage::Output, types::Details::Empty {}),
        RunCause::AnalyzeFault | RunCause::MonitorFault => {
            (types::Stage::Output, types::Details::Empty {})
        }
        RunCause::ReplayRequest(_) | RunCause::ReplayBytes { .. } => {
            (types::Stage::Request, types::Details::Empty {})
        }
        RunCause::ReplayOutput { .. } => (types::Stage::Output, types::Details::Empty {}),
        RunCause::Replay(failure) => replay_failure_details(failure),
        RunCause::ItemsFault => (types::Stage::Output, types::Details::Empty {}),
        RunCause::Spine(failure) => (
            types::Stage::Spine(failure.refusal.stage()),
            match clock_selection_refusal(&failure.refusal) {
                Some(refusal) => {
                    let (cause, clock) =
                        fsl_package_base::internal::clock_selection_refusal_fields(refusal);
                    let declaration =
                        fsl_package_base::internal::clock_selection_refusal_declaration(refusal);
                    let (declaration_name, profile) = declaration.map_or((None, None), |at| {
                        let (name, profile) =
                            fsl_package_base::internal::clock_selection_declaration_fields(at);
                        (Some(name), Some(profile))
                    });
                    types::Details::ClockSelection {
                        cause: fsl_package_base::internal::clock_selection_cause_as_str(*cause),
                        clock,
                        declaration: declaration_name,
                        profile: profile.map(|profile| profile.identity()),
                        source: &failure.source,
                        path: &failure.path,
                        span: failure.span,
                    }
                }
                None => match failure.refusal.imported_check_origin() {
                    Some(Some((path, source_identity, span))) => types::Details::ImportedSpine {
                        path,
                        span,
                        source_identity,
                    },
                    Some(None) => types::Details::Empty {},
                    None => types::Details::Spine {
                        source: &failure.source,
                        path: &failure.path,
                        span: failure.span,
                        emission: emission_fields(&failure.refusal),
                    },
                },
            },
        ),
        RunCause::SpineInputLocus { failure, locus } => (
            types::Stage::Spine(failure.refusal.stage()),
            types::Details::SpineInputLocus {
                source: &failure.source,
                path: &failure.path,
                span: failure.span,
                locus,
            },
        ),
        RunCause::UnknownRequirementClaim { claim } => (
            types::Stage::SpineRun("call"),
            types::Details::Claim { claim },
        ),
        RunCause::TemporalCorrection(refusal) => (
            types::Stage::SpineRun("evaluate"),
            types::Details::Correction {
                cause: refusal.cause,
                member: refusal.member,
                observation: refusal.observation.as_deref(),
            },
        ),
        RunCause::SpineRun(refusal) => (
            // The command envelope uses the owning request for a stageless stop.
            refusal
                .stage()
                .map_or(types::Stage::Request, types::Stage::SpineRun),
            match refusal.as_ref() {
                fsl_replay::spine::RunRefusal::Compile(compile) => emission_fields(compile)
                    .map_or(types::Details::Empty {}, types::Details::Object),
                // FR-049-AC-2: the object and the attribute the call's entry
                // refused; no member of FR-286's closed `details` vocabulary.
                fsl_replay::spine::RunRefusal::ObjectEnvironment(record)
                    if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED =>
                {
                    types::Details::Object(
                        record
                            .fields
                            .iter()
                            .map(|(name, value)| {
                                ((*name).to_owned(), serde_json::Value::String(value.clone()))
                            })
                            .collect(),
                    )
                }
                fsl_replay::spine::RunRefusal::ObjectEnvironment(record) => {
                    types::Details::ObjectEnvironment {
                        object: record.fields.get("object").map(String::as_str),
                        field: record.fields.get("field").map(String::as_str),
                    }
                }
                // FR-286 "Diagnostic details": the one closed object the
                // outcome diagnostic carries too.
                other => other
                    .details()
                    .map_or(types::Details::Empty {}, types::Details::Object),
            },
        ),
    };
    let details = match (&error.recording_retained, details) {
        (Some(retained), types::Details::Object(fields)) if !retained.items().is_empty() => {
            types::Details::Recording {
                fields,
                recording: retained.items().as_slice(),
            }
        }
        (_, details) => details,
    };
    let mut failure = types::Failure {
        format: types::Format::RunResult,
        stage,
        code: error.cause.code().as_str(),
        cause: match &error.cause {
            _ if let Some(owner) = owner_diagnostic => owner.cause(),
            // FSpec FR-500 "One edition": every route's edition refusal has
            // this one cause, whichever layer found it.
            _ if error.cause.code() == fsl_foundation::Code::UnknownEdition => {
                Some("unsupported-selection")
            }
            RunCause::Native(diagnostic) => super::native_header_selection_cause(diagnostic.code),
            RunCause::AnalyzePackage { cause, .. } => cause.as_deref(),
            RunCause::RecordingResultRead(error) => super::recording_read_cause(error),
            RunCause::AnalyzeComposition(refusal) => match refusal.as_ref() {
                fsl_analyze::analyze::document::CompositionSettlementRefusal::NativeLimit {
                    limit,
                    ..
                } => Some(limit.kind().catalog_cause()),
                fsl_analyze::analyze::document::CompositionSettlementRefusal::Request(refusal) => {
                    Some(refusal.cause())
                }
                _ => None,
            },
            RunCause::PackageReadLimit { limit, .. } => Some(limit.kind().catalog_cause()),
            RunCause::AnalyzeEmission(cause) => cause.cause(),
            RunCause::Spine(failure) | RunCause::SpineInputLocus { failure, .. } => {
                failure.refusal.cause()
            }
            RunCause::Replay(failure) => {
                if replay_unknown_edition_details(&failure.refusal).is_some() {
                    Some("unsupported-selection")
                } else {
                    failure.refusal.cause()
                }
            }
            RunCause::SpineRun(refusal) => match refusal.as_ref() {
                fsl_replay::spine::RunRefusal::Unsupported(_)
                | fsl_replay::spine::RunRefusal::PrepareLimit(_)
                | fsl_replay::spine::RunRefusal::Cancelled(_) => refusal.execution_cause(),
                fsl_replay::spine::RunRefusal::Compile(refusal) => refusal.cause(),
                fsl_replay::spine::RunRefusal::Argument { defect, .. } => Some(defect.cause),
                fsl_replay::spine::RunRefusal::SourceNotSupplied { .. } => Some("missing-member"),
                fsl_replay::spine::RunRefusal::ObjectEnvironment(record) => {
                    Some(record.catalog.cause())
                }
                fsl_replay::spine::RunRefusal::UnsupportedResult { .. }
                | fsl_replay::spine::RunRefusal::UnsupportedParameter { .. } => {
                    Some("unsupported-feature")
                }
                fsl_replay::spine::RunRefusal::Fault(_) => Some("established-invariant-broken"),
                fsl_replay::spine::RunRefusal::Admission { refusal, .. } => match &refusal.cause {
                    fsl_semantics::model::normalize::ModelRefusalCause::ForeignUniverse {
                        ..
                    } => Some("foreign-universe"),
                    fsl_semantics::model::normalize::ModelRefusalCause::ForeignModelSelection {
                        ..
                    } => Some("foreign-model-selection"),
                    fsl_semantics::model::normalize::ModelRefusalCause::ForeignType { .. } => {
                        Some("foreign-type")
                    }
                    _ => None,
                },
                fsl_replay::spine::RunRefusal::DanglingReference { .. } => {
                    Some("absent-target-in-complete-population")
                }
                fsl_replay::spine::RunRefusal::Storage { failure, .. } => {
                    fsl_semantics::value::environment_stage::membership_failure_cause(failure)
                }
                _ => None,
            },
            RunCause::ExportRequest { cause, .. }
            | RunCause::PlanRequest { cause, .. }
            | RunCause::SynthesisRequest { cause, .. }
            | RunCause::ModelBasedTestRequest { cause, .. } => Some(*cause),
            RunCause::NativeConstruction { .. } => Some("allocation-failed"),
            RunCause::NativeConstructionShared(source) => match source.as_ref() {
                fsl_eval::simulation::model::ClauseOutcome::Allocation { .. } => {
                    Some("allocation-failed")
                }
                _ => Some("established-invariant-broken"),
            },
            RunCause::NativeConstructionRetained(source) => match &**source {
                fsl_eval::simulation::model::ClauseOutcome::Allocation { .. } => {
                    Some("allocation-failed")
                }
                _ => Some("established-invariant-broken"),
            },
            RunCause::ClauseOutput(_) if let Some(original) = error.cause.codec_failure() => {
                Some(original.catalog().1)
            }
            RunCause::SynthesisUnsupported { .. } => Some("not-yet-implemented"),
            RunCause::ExportOutput { .. } => Some("output-failure"),
            RunCause::TransferSelection { cause, .. } => Some(cause),
            RunCause::TemporalCorrection(_) => Some("invalid-value"),
            RunCause::ModelPackageInput(refusal) => Some(refusal.cause.as_str()),
            RunCause::UnitIntake(refusal) => refusal.cause.cause(),
            RunCause::TlCorrespondence { .. } | RunCause::IntegerDivisionLaw { .. } => {
                Some("unsupported-selection")
            }
            RunCause::TlClause { .. } => Some("missing-name"),
            RunCause::SynthesisSnapshot { record, .. } | RunCause::TlSubject(record) => {
                Some(record.catalog.cause())
            }
            RunCause::UnknownExtensionCapability(_) => Some("unknown-feature"),
            _ => None,
        },
        message: owner_diagnostic
            .map_or_else(|| error.to_string(), |owner| owner.message().to_owned()),
        details: owner_diagnostic
            .and_then(|owner| owner.details())
            .cloned()
            .map_or(details, types::Details::Object),
        basis: "unavailable",
    };
    // FR-267: the one `null` is an `unsupported_projection`/`unbounded-extent`
    // refusal at stage `check` with no imported-source context; the `/2` reader
    // allows that row `null` or the imported-source object, never `{}`.
    let null_row = failure.code == "unsupported_projection"
        && failure.cause == Some("unbounded-extent")
        && matches!(
            failure.stage,
            types::Stage::Spine(fsl_replay::spine::SpineStage::Check)
                | types::Stage::SpineRun("check")
        );
    if matches!(failure.details, types::Details::Empty {}) && null_row {
        failure.details = types::Details::Null;
    }
    if artifact {
        serde_json::to_value(types::ArtifactFailure {
            failure,
            status: if error.cause.is_incomplete() {
                types::ArtifactFailureStatus::Incomplete
            } else {
                types::ArtifactFailureStatus::Refused
            },
        })
    } else {
        serde_json::to_value(failure)
    }
}

#[implements(
    "FR-026-AC-3",
    "FR-026-AC-4",
    "FR-267-AC-35",
    "FR-267-AC-36",
    "FR-267-AC-37"
)]
#[ix_trace_rs::string_edge]
#[implements("FR-255-AC-1", "FR-255-AC-50")]
fn replay_failure_details(
    failure: &super::replay::ReplayFailure,
) -> (types::Stage, types::Details<'_>) {
    if let fsl_replay::ReplayRefusal::Recompile { refusal, .. }
    | fsl_replay::ReplayRefusal::RecompileWithProtocolResults { refusal, .. }
    | fsl_replay::ReplayRefusal::RefinementInternals { refusal, .. } = &failure.refusal
    {
        if let Some(details) = emission_fields(refusal) {
            return (
                types::Stage::Spine(refusal.stage()),
                types::Details::Object(details),
            );
        }
    }
    let stage = if replay_unknown_edition_details(&failure.refusal).is_some() {
        types::Stage::Native(fsl_foundation::Phase::Profile)
    } else {
        match &failure.refusal {
            fsl_replay::ReplayRefusal::Recompile { refusal, .. }
            | fsl_replay::ReplayRefusal::RecompileWithProtocolResults { refusal, .. } => {
                types::Stage::Spine(refusal.stage())
            }
            _ => types::Stage::Request,
        }
    };
    let details = replay_unknown_edition_details(&failure.refusal).map_or(
        types::Details::Empty {},
        |(phase, code, path)| {
            types::Details::Object(serde_json::Map::from_iter([
                ("phase".to_owned(), Value::String(phase)),
                ("code".to_owned(), Value::String(code)),
                ("path".to_owned(), Value::String(path)),
            ]))
        },
    );
    (stage, details)
}

/// The FR-286 `monitor` document of clause runs, which reach S6a. A run no
/// item can carry (an evaluator fault fails the whole request, FR-283)
/// settles internal-failure with no stage (FR-286 `last_stage`).
pub(super) fn monitor_outcome<'a>(
    runs: impl IntoIterator<Item = (&'a str, &'a fsl_replay::ClauseRunReport)>,
) -> fsl_replay::OutcomeDocument {
    use filament_semantic_value::catalog::Category;
    fsl_replay::OutcomeDocument::from_clause_runs(Some(fsl_replay::OutcomeStage::S6a), runs)
        .unwrap_or_else(|_| {
            fsl_replay::OutcomeDocument::new(
                fsl_replay::Operation::Monitor,
                None,
                Category::InternalFailure,
            )
        })
}

/// FR-267: expose the library's canonical clause report to the CLI adapter.
pub(super) fn clause_report(
    mut report: fsl_replay::ClauseRunReport,
    selection: &fsl_replay::spine::ClauseRunSelection,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> super::Result<RunResult> {
    project_clause_incomplete(&mut report, output_owner)?;
    settle_correction(&mut report, selection, output_owner)?;
    let bytes = fsl_replay::spine::write_clause_run_result_for_with_admission(
        &report,
        Some(selection),
        None,
        output_owner,
    )
    .map_err(RunCause::clause_output)?;
    clause_result(&report, selection, &bytes)
}

fn project_clause_incomplete(
    report: &mut fsl_replay::ClauseRunReport,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> super::Result<()> {
    let cause = match &mut report.disposition {
        fsl_replay::spine::ClauseDisposition::Evaluate(
            fsl_replay::spine::CallOutcome::FamilyIncomplete(cause),
        ) => Some(cause),
        fsl_replay::spine::ClauseDisposition::Temporal(
            fsl_replay::spine::TemporalVerdict::FamilyIncomplete(cause),
        ) => Some(cause.as_mut()),
        _ => None,
    };
    if let Some(cause) = cause {
        cause
            .project_fields(&mut |request| output_owner.admit_value_funding(request))
            .map_err(|failure| {
                use fsl_foundation::semantic_incomplete::IncompleteProjectionFailure;
                use filament_exact::ValueFundingError;
                let error = match failure {
                    IncompleteProjectionFailure::Pending => {
                        NativeRunResultError::IncompleteProjection(
                            fsl_foundation::semantic_incomplete::IncompleteProjectionState::Pending,
                        )
                    }
                    IncompleteProjectionFailure::Unavailable => {
                        NativeRunResultError::IncompleteProjection(
                            fsl_foundation::semantic_incomplete::IncompleteProjectionState::Unavailable,
                        )
                    }
                    IncompleteProjectionFailure::Funding(ValueFundingError::Policy(failure)) => {
                        NativeRunResultError::Witness(
                            fsl_replay::CauseCodecError::IncompleteProjectionAdmission(failure),
                        )
                    }
                    IncompleteProjectionFailure::Funding(ValueFundingError::Allocation {
                        requested,
                    }) => NativeRunResultError::Witness(
                        fsl_replay::CauseCodecError::IncompleteProjectionNative(
                            fsl_replay::IncompleteProjectionNativeFailure::Allocation {
                                requested,
                            },
                        ),
                    ),
                    IncompleteProjectionFailure::Funding(ValueFundingError::Capacity {
                        requested,
                    }) => NativeRunResultError::Witness(
                        fsl_replay::CauseCodecError::IncompleteProjectionNative(
                            fsl_replay::IncompleteProjectionNativeFailure::Capacity {
                                requested,
                            },
                        ),
                    ),
                };
                RunCause::clause_output(error)
            })?;
    }
    Ok(())
}

#[cfg(feature = "filament-extraction")]
#[implements("FR-267-AC-17")]
pub(super) fn clause_report_with_extraction(
    mut report: fsl_replay::ClauseRunReport,
    selection: &fsl_replay::spine::ClauseRunSelection,
    mut extraction: fsl_replay::spine::ExtractionRecord,
    map: &fsl_foundation::source_map::SourceMap,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> super::Result<RunResult> {
    project_clause_incomplete(&mut report, output_owner)?;
    settle_correction(&mut report, selection, output_owner)?;
    if let Some(regions) =
        extraction_original_regions(&report, selection, &extraction, map, output_owner)?
    {
        extraction.original_regions = Some(regions);
    }
    let bytes = fsl_replay::spine::write_clause_run_result_for_with_admission(
        &report,
        Some(selection),
        Some(extraction),
        output_owner,
    )
    .map_err(RunCause::clause_output)?;
    clause_result(&report, selection, &bytes)
}

/// FR-526: a timestamped run settles its correction relation before any
/// result document is written; a refused relation writes none.
#[implements("FR-526-AC-1", "FR-526-AC-3", "FSpec-FR-331-AC-87")]
fn settle_correction(
    report: &mut fsl_replay::ClauseRunReport,
    selection: &fsl_replay::spine::ClauseRunSelection,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> super::Result<()> {
    fsl_replay::spine::settle_run_correction(report, selection, output_owner).map_err(
        |failure| match failure {
            NativeRunResultError::Correction(refusal) => RunCause::TemporalCorrection(refusal),
            other => RunCause::clause_output(other),
        },
    )?;
    Ok(())
}

/// The command result of a written clause-run document.
fn clause_result(
    report: &fsl_replay::ClauseRunReport,
    selection: &fsl_replay::spine::ClauseRunSelection,
    bytes: &[u8],
) -> super::Result<RunResult> {
    let outcome = monitor_outcome(std::iter::once((&selection.clause_name()[..], report)));
    let value = serde_json::from_slice(bytes).map_err(RunCause::Output)?;
    Ok(RunResult {
        // FR-285: a finite-window `pending` exits 0 and `indeterminate` 11.
        exit_code: report.disposition.exit_code(),
        value: NativeResult::ordinary(value),
        outcome: Some(outcome),
        requirements: None,
        sources: crate::Sources::default(),
    })
}

#[cfg(feature = "filament-extraction")]
fn extraction_original_regions(
    report: &fsl_replay::ClauseRunReport,
    selection: &fsl_replay::spine::ClauseRunSelection,
    record: &fsl_replay::spine::ExtractionRecord,
    map: &fsl_foundation::source_map::SourceMap,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> super::Result<Option<Vec<fsl_replay::spine::ExtractionRegion>>> {
    let bytes = fsl_replay::spine::write_clause_run_result_for_with_admission(
        report,
        Some(selection),
        None,
        output_owner,
    )
    .map_err(RunCause::clause_output)?;
    let document: Value = serde_json::from_slice(&bytes).map_err(RunCause::Output)?;
    let Some(locus) = document.pointer("/disposition/refusal/locus").cloned() else {
        return Ok(None);
    };
    extraction_regions_for_locus(locus, record, map)
}

#[cfg(feature = "filament-extraction")]
#[implements("FR-267-AC-17")]
fn extraction_regions_for_locus(
    locus: Value,
    record: &fsl_replay::spine::ExtractionRecord,
    map: &fsl_foundation::source_map::SourceMap,
) -> super::Result<Option<Vec<fsl_replay::spine::ExtractionRegion>>> {
    use fsl_replay::spine::RefusalLocus;

    let decoded: RefusalLocus = serde_json::from_value(locus.clone()).map_err(RunCause::Output)?;
    let body = map.body();
    let span = match decoded {
        RefusalLocus::Region { source, start, end }
            if source.authority == body.identity().authority
                && source.identity == body.identity().identity =>
        {
            let (Ok(start), Ok(end)) = (usize::try_from(start), usize::try_from(end)) else {
                return Err(invalid_extraction_source_map(record, locus)?);
            };
            fsl_foundation::Span { start, end }
        }
        RefusalLocus::Located(fsl_replay::spine::Located::Native { file, span })
            if file == body.path() =>
        {
            fsl_foundation::Span {
                start: span.start.byte,
                end: span.end.byte,
            }
        }
        _ => return Ok(None),
    };
    let Some(regions) = map.map_regions(body, span) else {
        return Err(invalid_extraction_source_map(record, locus)?);
    };
    let original = map.original();
    let mapped = regions
        .into_iter()
        .map(|region| {
            let start = usize::try_from(region.start()).ok()?;
            let end = usize::try_from(region.end()).ok()?;
            let span = original.locate(fsl_foundation::Span { start, end })?;
            Some(fsl_replay::spine::ExtractionRegion {
                start: fsl_replay::spine::ExtractionPosition {
                    byte: span.start.byte as u64,
                    line: span.start.line as u64,
                    column: span.start.column as u64,
                },
                end: fsl_replay::spine::ExtractionPosition {
                    byte: span.end.byte as u64,
                    line: span.end.line as u64,
                    column: span.end.column as u64,
                },
            })
        })
        .collect::<Option<Vec<_>>>();
    match mapped.filter(|regions| !regions.is_empty()) {
        Some(regions) => Ok(Some(regions)),
        None => Err(invalid_extraction_source_map(record, locus)?),
    }
}

#[cfg(feature = "filament-extraction")]
#[implements("FR-267-AC-17")]
fn invalid_extraction_source_map(
    record: &fsl_replay::spine::ExtractionRecord,
    locus: Value,
) -> super::Result<RunCause> {
    let original = serde_json::Map::from_iter([
        (
            "authority".to_owned(),
            Value::String(record.original.authority.clone()),
        ),
        (
            "identity".to_owned(),
            Value::String(record.original.identity.clone()),
        ),
    ]);
    let body = serde_json::Map::from_iter([
        (
            "authority".to_owned(),
            Value::String(record.body.authority.clone()),
        ),
        (
            "identity".to_owned(),
            Value::String(record.body.identity.clone()),
        ),
    ]);
    let mut details = serde_json::Map::from_iter([
        ("original".to_owned(), Value::Object(original)),
        (
            "path".to_owned(),
            Value::String(record.original.path.clone()),
        ),
        ("body".to_owned(), Value::Object(body)),
        (
            "binding".to_owned(),
            serde_json::to_value(&record.binding).map_err(RunCause::Output)?,
        ),
        ("locus".to_owned(), locus),
    ]);
    details.insert(
        "outcome".to_owned(),
        serde_json::to_value(&record.outcome).map_err(RunCause::Output)?,
    );
    Ok(RunCause::ExtractionFailure {
        code: fsl_foundation::Code::InvalidSourceMap,
        stage: super::ExtractionFailureStage::Selection,
        details,
        message: "a body refusal span is outside the verified source map".to_owned(),
    })
}

/// FR-096/FR-100: `Evaluation.location`'s `origin`, rendered by kind.
fn spine_origin(origin: &filament_semantic_value::location::ExpressionOwner) -> types::SpineOrigin {
    match origin {
        filament_semantic_value::location::ExpressionOwner::Body { function, index } => {
            types::SpineOrigin::Body {
                function: function.clone(),
                index: *index,
            }
        }
        filament_semantic_value::location::ExpressionOwner::Measure { function, index } => {
            types::SpineOrigin::Measure {
                function: function.clone(),
                index: *index,
            }
        }
        filament_semantic_value::location::ExpressionOwner::Expression => {
            types::SpineOrigin::Expression
        }
        filament_semantic_value::location::ExpressionOwner::TypeDeclaration { name } => {
            types::SpineOrigin::TypeDeclaration { name: name.clone() }
        }
        filament_semantic_value::location::ExpressionOwner::StateClause { clause, index } => {
            types::SpineOrigin::StateClause {
                clause: clause.clone(),
                index: *index,
            }
        }
        filament_semantic_value::location::ExpressionOwner::ProtocolAttempt {
            protocol,
            attempt,
        } => types::SpineOrigin::ProtocolAttempt {
            protocol: *protocol,
            attempt: *attempt,
        },
        filament_semantic_value::location::ExpressionOwner::ModelOperationClause {
            operation,
            kind,
            position,
        } => types::SpineOrigin::ModelOperationClause {
            operation: operation.clone(),
            clause: match kind {
                filament_semantic_value::location::OperationClauseKind::Requires => "requires",
                filament_semantic_value::location::OperationClauseKind::Ensures => "ensures",
            },
            position: *position,
        },
    }
}

#[cfg(all(test, feature = "filament-extraction"))]
mod extraction_tests {
    use super::{extraction_regions_for_locus, RunCause};
    use crate::command::ExtractionFailureStage;
    use fsl_foundation::{Source, SourceIdentity};
    use ix_trace_rs::trace;
    use serde_json::json;

    fn verified_map() -> fsl_foundation::source_map::SourceMap {
        let markdown = "# Doc\n\n## Invariants\n\n### valid_clause\n```ix:native\nopaque\n```\n";
        let original = Source::read(
            SourceIdentity::new("agent-ix", "ix://agent-ix/spec"),
            "spec.md",
            markdown.as_bytes(),
            markdown.len(),
        )
        .unwrap();
        let context = fsl_source::clause_context("agent-ix/spec", &original).unwrap();
        fsl_source::extract(
            original,
            &context,
            fsl_source::SourceSelection {
                clause_id: "valid_clause".to_owned(),
                package: "agent-ix/spec".to_owned(),
                body: SourceIdentity::new("agent-ix", "body"),
            },
            fsl_source::SourceReadLimits::default(),
        )
        .unwrap()
        .map()
        .clone()
    }

    fn record() -> fsl_replay::spine::ExtractionRecord {
        serde_json::from_value(json!({
            "original": {"authority": "agent-ix", "identity": "ix://agent-ix/spec", "path": "spec.md", "bytes": []},
            "body": {"authority": "agent-ix", "identity": "body", "document": "Body", "bytes": []},
            "binding": {"clause": "valid_clause", "package": "agent-ix/spec"},
            "outcome": {"availability": {"state": "available", "lossy": false}, "clause_text": {}, "diagnostics": []},
            "map": {"region": {"start": 0, "end": 1}, "segments": [{"body_start": 0, "body_end": 1, "original_start": 0, "original_end": 1}]}
        }))
        .unwrap()
    }

    #[test]
    #[trace("FR-267-AC-17")]
    fn unmappable_body_locus_fails_closed_and_foreign_loci_remain_unmapped() {
        let map = verified_map();
        let record = record();
        let start = map.body().text().len() + 1;
        let body_locus = json!({
            "kind": "region",
            "source": {"authority": "agent-ix", "identity": "body"},
            "start": start,
            "end": start + 1
        });
        let error = extraction_regions_for_locus(body_locus.clone(), &record, &map)
            .expect_err("an out-of-map body span refuses");
        let RunCause::ExtractionFailure {
            code,
            stage,
            details,
            ..
        } = error
        else {
            panic!("expected extraction failure");
        };
        assert_eq!(code.as_str(), "invalid_source_map");
        assert!(matches!(stage, ExtractionFailureStage::Selection));
        assert_eq!(details["locus"], body_locus);

        let dependency_locus = json!({
            "kind": "region",
            "source": {"authority": "agent-ix", "identity": "ix://agent-ix/dependency"},
            "start": start,
            "end": start + 1
        });
        assert!(
            extraction_regions_for_locus(dependency_locus, &record, &map)
                .unwrap()
                .is_none()
        );
        let dependency_path_locus = json!({
            "kind": "located",
            "file": "dependency.native",
            "span": {
                "start": {"byte": 0, "line": 1, "column": 1},
                "end": {"byte": 1, "line": 1, "column": 2}
            }
        });
        assert!(
            extraction_regions_for_locus(dependency_path_locus, &record, &map)
                .unwrap()
                .is_none()
        );
    }
}

/// FR-096/FR-100: `Evaluation.location`, rendered as `{origin, path}`.
fn spine_location(
    location: &filament_semantic_value::location::ExpressionLocation,
) -> types::SpineLocation {
    types::SpineLocation {
        origin: spine_origin(&location.origin),
        path: location.path(),
    }
}

/// FR-096/FR-100: a record's resolved locus, rendered as
/// `{file, span}`.
fn spine_locus(locus: fsl_replay::spine::CallLocus) -> types::SpineLocus {
    types::SpineLocus {
        file: locus.file,
        span: locus.span,
    }
}

/// FR-100: render `spine-run-result/1`, the outcome mapping's stdout
/// document and FR-301 exit status, from `fsl_replay::spine::run`'s result.
#[implements("FR-100-AC-27")]
pub(super) fn spine_run_result(
    source: &FormalSource,
    function: &str,
    outcome: fsl_replay::spine::CallOutcome,
    backend: Option<filament_eval::ExecutionBackendChoice>,
    settled: Option<fsl_analyze::analyze::document::SettledRun>,
    output_admission: Option<fsl_foundation::budget::OutputAdmission>,
) -> super::Result<RunResult> {
    spine_run_result_for_source(
        source.source(),
        function,
        outcome,
        backend,
        settled,
        output_admission,
    )
}

#[implements("FR-100-AC-27")]
pub(super) fn spine_run_result_for_source(
    source: &fsl_foundation::Source,
    function: &str,
    outcome: fsl_replay::spine::CallOutcome,
    backend: Option<filament_eval::ExecutionBackendChoice>,
    settled: Option<fsl_analyze::analyze::document::SettledRun>,
    mut output_admission: Option<fsl_foundation::budget::OutputAdmission>,
) -> super::Result<RunResult> {
    let mut result = run_report::spine_run_document(
        RunEcho::Source(types::RunSource {
            identity: source.identity(),
            path: source.path(),
        }),
        function,
        outcome,
        backend,
        settled,
        output_admission.as_mut(),
    )?;
    result.sources = crate::Sources::from_sources([source.clone()]);
    Ok(result)
}

/// FR-1039 "Outputs": the run result of a call over a selected checked
/// package, equal to the source route's with the request's `package`
/// selection echoed where a source run names its program.
#[implements("FR-100-AC-27")]
pub(super) fn spine_run_result_for_package(
    package: &serde_json::Value,
    function: &str,
    outcome: fsl_replay::spine::CallOutcome,
    mut output_admission: Option<fsl_foundation::budget::OutputAdmission>,
) -> super::Result<RunResult> {
    run_report::spine_run_document(
        RunEcho::Package(package),
        function,
        outcome,
        None,
        None,
        output_admission.as_mut(),
    )
}

#[implements("FR-100-AC-27")]
pub(super) fn spine_run_result_for_package_with_items(
    package: &serde_json::Value,
    function: &str,
    outcome: fsl_replay::spine::CallOutcome,
    settled: Option<fsl_analyze::analyze::document::SettledRun>,
    mut output_admission: Option<fsl_foundation::budget::OutputAdmission>,
) -> super::Result<RunResult> {
    run_report::spine_run_document(
        RunEcho::Package(package),
        function,
        outcome,
        Some(filament_eval::ExecutionBackendChoice::Interpreter),
        settled,
        output_admission.as_mut(),
    )
}

/// What a run result names its run's selection by.
enum RunEcho<'a> {
    Source(types::RunSource<'a>),
    Package(&'a serde_json::Value),
}

/// FR-640: the clock-selection refusal `refusal` carries, the program's own
/// or one of a library unit it compiles with (FR-099).
#[implements("FR-356-AC-10")]
fn clock_selection_refusal(
    mut refusal: &fsl_replay::spine::CompileRefusal,
) -> Option<&fsl_replay::spine::ClockSelectionRefusal> {
    while let fsl_replay::spine::CompileRefusal::Dependency { refusal: inner, .. } = refusal {
        refusal = &**inner;
    }
    match refusal {
        fsl_replay::spine::CompileRefusal::Emit(
            fsl_replay::spine::EmitRefusal::ClockSelection(refusal),
            _,
        ) => Some(refusal.as_ref()),
        _ => None,
    }
}

/// FR-027's unknown-edition replay refusal keeps the profile diagnostic that
/// the strict native-result reader requires to identify the refusal.
#[implements("FR-267-AC-35")]
fn replay_unknown_edition_details(
    refusal: &fsl_replay::ReplayRefusal,
) -> Option<(String, String, String)> {
    #[implements("FR-356-AC-10")]
    fn diagnostic(
        mut refusal: &fsl_replay::spine::CompileRefusal,
    ) -> Option<&fsl_cst::CompleteDiagnostic> {
        while let fsl_replay::spine::CompileRefusal::Dependency { refusal: inner, .. } = refusal {
            refusal = &**inner;
        }
        match refusal {
            fsl_replay::spine::CompileRefusal::Source(diagnostic)
                if diagnostic.code == fsl_cst::CompleteCode::UnknownEdition =>
            {
                Some(diagnostic)
            }
            fsl_replay::spine::CompileRefusal::SourceDiagnostics { diagnostics } => diagnostics
                .iter()
                .find(|diagnostic| diagnostic.code == fsl_cst::CompleteCode::UnknownEdition),
            _ => None,
        }
    }

    let compile = match refusal {
        fsl_replay::ReplayRefusal::Recompile { refusal, .. }
        | fsl_replay::ReplayRefusal::RecompileWithProtocolResults { refusal, .. } => refusal,
        _ => return None,
    };
    let diagnostic = diagnostic(compile)?;
    Some((
        diagnostic.phase.as_str().to_owned(),
        diagnostic.code.as_str().to_owned(),
        diagnostic.path.clone(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::formal_source::FormalSource;
    use filament_contract_model as ir;
    use filament_semantic_value::catalog::Category;
    use fsl_foundation::SourceIdentity;
    use fsl_replay::spine::CallOutcome;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1038-AC-1", "FR-286-AC-26", "FR-356-AC-14")]
    fn plan_output_wraps_encodes_and_releases_deep_owned_json() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut document = Value::Null;
                for _ in 0..100_000 {
                    document = Value::Array(vec![document]);
                }
                let result = NativeResult::plan_document(document);
                let bytes = result
                    .to_bytes()
                    .expect("native output encodes its borrowed JSON");
                assert!(bytes.starts_with(b"{\"verification_plan\":[[["));
                assert_eq!(bytes.len(), 200_026);
                assert!(result.as_value().get("verification_plan").is_some());
            })
            .expect("small-stack worker starts")
            .join()
            .expect("wrapping, native encoding and normal cleanup complete");
    }

    #[test]
    #[trace("FR-255-AC-68")]
    fn projected_item_denials_keep_the_original_codec_classification_and_counters() {
        use fsl_foundation::budget::{
            OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits,
        };
        for bytes in [false, true] {
            let mut owner = OutputAdmission::new(OutputAdmissionLimits {
                work_units: 3,
                output_bytes: 5,
            });
            let failure = if bytes {
                owner.admit_output_bytes(4).unwrap();
                owner.admit_output_bytes(2).unwrap_err()
            } else {
                owner.admit_work(2).unwrap();
                owner.admit_work(2).unwrap_err()
            };
            let cause = super::super::analyze::analyze_document_cause(
                fsl_analyze::analyze::document::AnalyzeDocumentError::CauseCodec(
                    fsl_replay::CauseCodecError::OutputAdmission(failure),
                ),
            );
            let error = RunError {
                operation: fsl_replay::Operation::Analyze,
                recording_retained: None,
                cause,
                sources: crate::Sources::default(),
            };
            let Some(original) = error.cause.codec_failure() else {
                panic!("the original codec source must survive the command boundary");
            };
            let original_failure = original
                .output_admission_failure()
                .expect("original policy denial");
            let pointer = std::ptr::from_ref(original_failure);
            let (code, cause, setting, limit, consumed) = if bytes {
                assert!(matches!(
                    original_failure,
                    OutputAdmissionFailure::OutputBytes {
                        limit: 5,
                        consumed: 4,
                        requested: 2
                    }
                ));
                (
                    "stage_limit_exceeded",
                    "output-bytes-exceeded",
                    "emit.output_bytes",
                    5,
                    4,
                )
            } else {
                assert!(matches!(
                    original_failure,
                    OutputAdmissionFailure::Work {
                        limit: 3,
                        consumed: 2,
                        requested: 2
                    }
                ));
                (
                    "stage_limit_exceeded",
                    "work-budget-exceeded",
                    "accounting.work_units",
                    3,
                    2,
                )
            };
            assert_eq!(error.category(), Category::Incomplete);
            let rendered = super::error(&error, false).expect("canonical command output");
            assert_eq!(rendered["stage"], "output");
            assert_eq!(rendered["code"], code);
            assert_eq!(rendered["cause"], cause);
            assert_eq!(
                rendered["details"],
                serde_json::json!({
                    "setting": setting,
                    "kind": cause, "bound": limit.to_string(), "actual": (consumed + 2).to_string(),
                })
            );
            let document =
                crate::outcome_format::outcome_document_value(&error.outcome_document()).unwrap();
            assert!(document["last_stage"].is_null());
            assert_eq!(document["category"], "incomplete");
            assert_eq!(document["diagnostics"][0]["code"], code);
            assert_eq!(document["diagnostics"][0]["cause"], cause);
            assert_eq!(document["diagnostics"][0]["details"], rendered["details"]);
            let bytes =
                crate::outcome_format::outcome_document_bytes(&error.outcome_document()).unwrap();
            let read = fsl_replay::read_outcome_document(&bytes).expect("output owner wire");
            assert_eq!(read.diagnostics()[0]["details"], rendered["details"]);
            let Some(original) = error.cause.codec_failure() else {
                unreachable!()
            };
            assert!(std::ptr::eq(
                original.output_admission_failure().unwrap(),
                pointer
            ));
        }
    }

    #[test]
    #[trace("FR-255-AC-68")]
    fn output_owner_limits_agree_across_command_and_outcome_documents() {
        use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
        use fsl_replay::Operation;
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        let failure = owner.admit_work(1).unwrap_err();
        assert!(matches!(
            failure,
            fsl_foundation::budget::OutputAdmissionFailure::Work {
                limit: 0,
                consumed: 0,
                requested: 1
            }
        ));
        for (operation, cause) in [
            (
                Operation::Analyze,
                RunCause::AnalyzeRefused(Box::new(
                    fsl_analyze::analyze::AnalyzeRefusal::ModelSettlement(
                        fsl_replay::ModelCheckSettlementError::RunEndAdmission { failure },
                    ),
                )),
            ),
            (
                Operation::Analyze,
                RunCause::AnalyzeAccounting(
                    fsl_replay::outcome::accounting::AccountingError::OutputAdmission(failure),
                ),
            ),
            (
                Operation::Replay,
                RunCause::ReplayOutput {
                    error: Box::pin(fsl_replay::CauseCodecError::OutputAdmission(failure)),
                    row_position: 0,
                },
            ),
        ] {
            let error = RunError::new(operation, cause, crate::Sources::default());
            assert_eq!(error.category().exit_code(), 22);
            let command = error.value().unwrap();
            assert_eq!(command["code"], "stage_limit_exceeded", "{command}");
            assert_eq!(command["cause"], "work-budget-exceeded", "{command}");
            assert_eq!(
                command["details"],
                serde_json::json!({
                    "kind": "work-budget-exceeded", "setting": "accounting.work_units",
                    "bound": "0", "actual": "1",
                })
            );
            let bytes =
                crate::outcome_format::outcome_document_bytes(&error.outcome_document()).unwrap();
            let read = fsl_replay::read_outcome_document(&bytes).expect("closed stage-limit wire");
            let diagnostic = &read.diagnostics()[0];
            assert_eq!(diagnostic["details"], command["details"]);
            assert_eq!(diagnostic["message"], command["message"]);
            assert!(!diagnostic["message"].as_str().unwrap().contains("Work {"));
        }
    }

    #[test]
    #[trace("FR-286-AC-21")]
    fn malformed_codec_output_stays_an_output_failure_without_a_budget_or_native_request() {
        let failure = RunError {
            operation: fsl_replay::Operation::Analyze,
            recording_retained: None,
            cause: RunCause::clause_output(NativeRunResultError::Witness(
                fsl_replay::CauseCodecError::Shape("record"),
            )),
            sources: crate::Sources::default(),
        };
        assert_eq!(failure.category(), Category::InternalFailure);
        let rendered = error(&failure, false).unwrap();
        assert_eq!(rendered["code"], "output-failure");
        assert_eq!(rendered["cause"], "output-failure");
        assert_eq!(rendered["details"], serde_json::json!({}));
        let document =
            crate::outcome_format::outcome_document_value(&failure.outcome_document()).unwrap();
        assert!(document["last_stage"].is_null());
        assert_eq!(document["category"], "internal-failure");
        assert_eq!(document["diagnostics"][0]["code"], "output-failure");
        let Some(fsl_replay::CauseCodecError::Shape("record")) = failure.cause.codec_failure()
        else {
            panic!("the original malformed source is retained");
        };
    }

    fn formal_source() -> FormalSource {
        let source = fsl_foundation::Source::read(
            SourceIdentity {
                authority: "agent-ix".into(),
                identity: "test:spine-run".into(),
            },
            "program.native",
            b"",
            1,
        )
        .unwrap();
        let identity = ir::SourceIdentity::new(
            ir::SourceDocumentId::new("SpineRun").unwrap(),
            ir::SourceRevision::new(1).unwrap(),
        );
        FormalSource::new(source, identity)
    }

    /// FR-621-AC-17, FR-254-AC-17: a run whose result's node ids cannot be
    /// held names the emitter's own code and catalog cause: an emit limit its
    /// limit kind's, a clock-reading claim `not-yet-implemented`. A package
    /// that emitted no graph has no emitter cause to name.
    #[test]
    #[trace("TC-3154", "FR-621-AC-17", "TC-709", "FR-254-AC-17")]
    fn an_emission_stop_renders_the_emitters_code_and_cause() {
        use fsl_analyze::analyze::GraphUnavailable;
        let limit = fsl_package_base::EmitRefusal::OutputLimit(
            fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::EmitOutputBytes,
                1,
                2,
            ),
        );
        for (stop, code, cause) in [
            (
                GraphUnavailable::EmitRefused(Box::new(limit)),
                "stage_limit_exceeded",
                serde_json::json!("input-bytes-exceeded"),
            ),
            (
                GraphUnavailable::EmitRefused(Box::new(fsl_package::clock_claim_unnamed())),
                "unsupported_construct",
                serde_json::json!("not-yet-implemented"),
            ),
            (
                GraphUnavailable::NotEmitted,
                "invalid_package",
                serde_json::Value::Null,
            ),
        ] {
            let failed = RunError::new(
                fsl_replay::Operation::Analyze,
                RunCause::AnalyzeEmission(stop),
                crate::Sources::default(),
            );
            let document = error(&failed, false).expect("the failure serializes");
            assert_eq!(document["code"], code, "{document}");
            assert_eq!(document["cause"], cause, "{document}");
            // FR-286: the outcome document of the same stop names them too.
            let outcome = crate::outcome_format::outcome_document_value(&failed.outcome_document())
                .expect("the outcome is JSON");
            let diagnostic = &outcome["diagnostics"][0];
            assert_eq!(diagnostic["code"], code, "{outcome}");
            assert_eq!(diagnostic["cause"], cause, "{outcome}");
        }
    }

    /// Assert `spine_run_result`'s whole stdout document and exit code for
    /// an `Undefined` outcome carrying `reason`, isolated from any specific
    /// kernel or family origin (FR-100-AC-9, FND-006). The renderer
    /// (`fsl-command/src/command/output.rs`) does not distinguish where a `reason`
    /// string came from; `fsl_replay::spine::call::convert_outcome`'s own
    /// tests cover that distinction.
    fn assert_undefined_renders(reason: &'static str) {
        let source = formal_source();
        let result = spine_run_result(
            &source,
            "seven",
            CallOutcome::Undefined {
                reason,
                location: None,
            },
            Some(filament_eval::ExecutionBackendChoice::Interpreter),
            None,
            None,
        )
        .unwrap();
        assert_eq!(result.exit_code, 10, "{reason}");
        assert_eq!(
            result.value.as_value(),
            &serde_json::json!({
                "format": fsl_foundation::wire_format::WireFormat::SpineRunResult.as_str(),
                "source": {
                    "authority": "agent-ix",
                    "identity": "test:spine-run",
                    "path": "program.native",
                },
                "function": "seven",
                "backend": "interpreter",
                "outcome": {"kind": "undefined", "reason": reason},
            }),
            "{reason}"
        );
    }

    /// FR-100-AC-9 (TC-452 step 4): each kernel `Undefined` reason
    /// (`fsl_replay::outcome::label::kernel_undefined_reason`) renders
    /// `{"kind":"undefined","reason":...}` and exits 10, FR-285's code for
    /// undefined.
    #[test]
    #[trace("TC-452", "FR-100-AC-9", "TC-769", "FR-285-AC-4")]
    fn undefined_kernel_reasons_render_and_exit_10() {
        for reason in [
            "division-by-zero",
            "ieee-not-finite",
            "empty-reduction",
            "none-value",
            "sum-out-of-domain",
        ] {
            assert_undefined_renders(reason);
        }
    }

    /// FR-100-AC-9 (TC-452 step 4): each family `Undefined` reason
    /// (`filament_semantic_value::catalog::UndefinedReason::as_str`) renders
    /// `{"kind":"undefined","reason":...}` and exits 10, FR-285's code for
    /// undefined.
    #[test]
    #[trace("TC-452", "FR-100-AC-9", "TC-786", "FR-100-AC-11")]
    fn undefined_family_reasons_render_and_exit_10() {
        for reason in ["precondition-false", "absent-key"] {
            assert_undefined_renders(reason);
        }
    }

    /// FR-090-AC-21 (TC-227): incomplete allInstances coverage renders as
    /// undefined with its exact reason and exits 10. The structured `[T]`
    /// witness is asserted at the CheckedPackage boundary; CLI output carries
    /// the undefined reason only.
    #[test]
    #[trace("FR-090-AC-21", "TC-227")]
    fn incomplete_closure_undefined_renders_and_exits_10() {
        assert_undefined_renders("incomplete-closure");
    }

    fn render(outcome: CallOutcome) -> RunResult {
        spine_run_result(
            &formal_source(),
            "seven",
            outcome,
            Some(filament_eval::ExecutionBackendChoice::Interpreter),
            None,
            None,
        )
        .unwrap()
    }

    #[test]
    #[trace("FR-100-AC-24", "FR-1045-AC-5")]
    fn relationship_incomplete_and_limit_results_keep_their_wire_forms() {
        let reasons = vec![serde_json::json!({
            "code": "missing-relationship",
            "fields": {"required": "{\"declarationIdentity\":\"ix://test/R\"}"}
        })];
        let incomplete = render(CallOutcome::RelationshipIncomplete(reasons.clone()));
        assert_eq!(incomplete.exit_code, 22);
        assert_eq!(
            incomplete.value.as_value()["outcome"],
            serde_json::json!({"kind": "incomplete", "reasons": reasons})
        );
        assert!(
            incomplete.value.as_value()["outcome"]
                .get("stage")
                .is_none(),
            "{}",
            incomplete.value.as_value()
        );

        let limited = render(CallOutcome::RelationshipLimit("max_records"));
        assert_eq!(limited.exit_code, 22);
        assert_eq!(
            limited.value.as_value()["outcome"],
            serde_json::json!({"kind": "incomplete", "limit": "max_records"})
        );
        assert!(
            limited.value.as_value()["outcome"].get("stage").is_none(),
            "{}",
            limited.value.as_value()
        );
    }

    /// FR-100-AC-9 (TC-452 step 4, FND-013): a record refusal renders every
    /// FR-096 member and exits by its catalog code's mapping -- `resource_exhausted`
    /// (`insufficient-next-charge`'s own code) is incomplete, so it exits 22, not the
    /// kernel-refusal row's hardcoded 20.
    #[test]
    #[trace("TC-452", "FR-100-AC-9")]
    fn refused_record_renders_and_exits_by_its_code() {
        use fsl_replay::spine::CallRefusal;
        let fields = std::collections::BTreeMap::from([
            ("setting", "model.ancestor_steps".to_owned()),
            ("limit", "5".to_owned()),
            ("actual", "6".to_owned()),
        ]);
        let result = render(CallOutcome::Refused(CallRefusal::Record {
            code: filament_semantic_value::catalog::CatalogCode::new(
                "resource_exhausted",
                "insufficient-next-charge",
            ),
            fields: fields.clone(),
            locus: None,
            location: None,
        }));
        assert_eq!(result.exit_code, 22);
        assert_eq!(
            result.value.as_value()["outcome"],
            serde_json::json!({
                "kind": "refused",
                "code": "resource_exhausted",
                "cause": "insufficient-next-charge",
                "fields": fields,
            })
        );
    }

    /// FR-100-AC-9 (TC-452 step 4): a kernel `ForeignReference`
    /// record renders `foreign_reference`/`foreign-universe` with its
    /// `required`/`supplied` universes and exits 20, no longer the bare
    /// `{"kind":"refused"}` a kernel-no-record row renders. Goes through the
    /// real conversion (`kernel_refusal_record`) rather than a hand-built
    /// `CallRefusal::Record`. Each universe renders as its root type node.
    #[test]
    #[trace("TC-452", "FR-100-AC-9")]
    fn refused_foreign_reference_renders_record_and_exits_20() {
        use fsl_replay::spine::CallRefusal;
        let root = |name: &str| {
            filament_exact::NodeKey::new(
                "pkg",
                vec![filament_exact::PathSegment::Text(name.to_owned())],
                0,
            )
            .expect("a fixture root type key is well formed")
        };
        let (required, supplied) = (root("first"), root("second"));
        let record = fsl_foundation::diagnostic::kernel_refusal_record(
            &filament_exact::Refusal::ForeignReference {
                required: filament_exact::UniverseId::new(required.clone()),
                supplied: filament_exact::UniverseId::new(supplied.clone()),
            },
            None,
        )
        .expect("foreign_reference has a code");
        let result = render(CallOutcome::Refused(CallRefusal::Record {
            code: record.code(),
            fields: record.fields().clone(),
            locus: None,
            location: None,
        }));
        assert_eq!(result.exit_code, 20);
        assert_eq!(
            result.value.as_value()["outcome"],
            serde_json::json!({
                "kind": "refused",
                "code": "foreign_reference",
                "cause": "foreign-universe",
                "fields": {
                    "required": required.to_string(),
                    "supplied": supplied.to_string(),
                },
            })
        );
    }

    #[test]
    fn typed_admission_command_details_preserve_model_and_type_causes() {
        use filament_checked::key::DeclarationKey;
        use fsl_replay::spine::RunRefusal;
        use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};
        use fsl_semantics::model::refusal::OfferedSelection;

        let expected = filament_checked::model::domain_package::DomainPackageRef {
            identity: "test/orders".to_owned(),
        };
        let model = RunError::new(
            fsl_replay::Operation::Execute,
            RunCause::SpineRun(Box::new(RunRefusal::Admission {
                position: 2,
                refusal: ModelRefusal {
                    code: fsl_foundation::diagnostic::Code::ForeignReference,
                    cause: ModelRefusalCause::ForeignModelSelection {
                        actual: OfferedSelection::Document("foreign-model".to_owned()),
                        expected: expected.clone(),
                    },
                    detail: "foreign model".to_owned(),
                },
            })),
            crate::Sources::default(),
        );
        let model_value = error(&model, false).unwrap();
        assert_eq!(
            model_value["details"],
            serde_json::json!({
                "position": 2,
                "model_identity": "foreign-model",
                "expected": {
                    "identity": expected.identity,
                },
            })
        );

        let type_name = DeclarationKey {
            package: "test/orders".to_owned(),
            node: "foreign/W".to_owned(),
        };
        let type_refusal = RunError::new(
            fsl_replay::Operation::Execute,
            RunCause::SpineRun(Box::new(RunRefusal::Admission {
                position: 3,
                refusal: ModelRefusal {
                    code: fsl_foundation::diagnostic::Code::ForeignReference,
                    cause: ModelRefusalCause::ForeignType {
                        member: "w".to_owned(),
                        type_name: type_name.clone(),
                    },
                    detail: "foreign type".to_owned(),
                },
            })),
            crate::Sources::default(),
        );
        let type_value = error(&type_refusal, false).unwrap();
        assert_eq!(
            type_value["details"],
            serde_json::json!({
                "position": 3,
                "member": "w",
                "type": {"package": type_name.package, "node": type_name.node},
            })
        );
    }

    /// FR-100-AC-9 (TC-452 step 4, FND-013): a family refusal with no FR-096
    /// record carries its code and cause but no `fields`/`locus`.
    #[test]
    #[trace("TC-452", "FR-100-AC-9")]
    fn refused_family_with_no_record_renders_code_and_cause_only() {
        use fsl_replay::spine::CallRefusal;
        let result = render(CallOutcome::Refused(CallRefusal::Family {
            code: filament_semantic_value::catalog::CatalogCode::new("ill_typed", "type-mismatch"),
            location: None,
        }));
        assert_eq!(result.exit_code, 20);
        assert_eq!(
            result.value.as_value()["outcome"],
            serde_json::json!({"kind": "refused", "code": "ill_typed", "cause": "type-mismatch"})
        );
    }

    /// FR-090-AC-27: source call output retains owned semantic-incomplete
    /// strings and fields instead of narrowing them to a static catalog.
    #[test]
    #[trace("FR-090-AC-27")]
    fn family_incomplete_source_call_renders_owned_snapshot() {
        let observation_limits = fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 256,
            output_bytes: 4096,
        };
        let owner = fsl_foundation::budget::OutputAdmission::new(observation_limits);
        #[derive(Debug)]
        struct DynamicFields;

        impl filament_semantic_value::incomplete::IncompleteCoded for DynamicFields {
            fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
                filament_semantic_value::catalog::CatalogCode::new(
                    "unavailable_observation",
                    "missing-required-valuation",
                )
            }

            fn project_incomplete_fields(
                &self,
                output: &mut filament_semantic_value::catalog::projection::FieldFormatter<'_>,
            ) -> Result<Option<()>, filament_semantic_value::catalog::projection::ProjectionFailure>
            {
                output.text("dynamic-key", "field-value")?;
                Ok(Some(()))
            }
        }
        let outcome = CallOutcome::FamilyIncomplete(
            fsl_foundation::semantic_incomplete::SemanticIncomplete {
                code: "unavailable_observation".to_owned(),
                cause: "missing-required-valuation".to_owned(),
                fields: fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected,
                occurrence_index: Some(2),
                value_path: None,
                source: Some(Box::new(DynamicFields)),
            },
        );
        let result = spine_run_result(
            &formal_source(),
            "seven",
            outcome,
            Some(filament_eval::ExecutionBackendChoice::Interpreter),
            None,
            Some(owner),
        )
        .expect("the declared observation owner admits the original source projection");
        assert_eq!(
            result.value.as_value()["outcome"],
            serde_json::json!({
                "kind": "incomplete",
                "code": "unavailable_observation",
                "cause": "missing-required-valuation",
                "fields": {"dynamic-key": "field-value"},
                "occurrence_index": 2,
            })
        );
    }

    /// FR-100-AC-9 (TC-452 step 4, FND-013): every `location.origin` kind
    /// renders its kebab-case tag, including `type-declaration`.
    #[test]
    #[trace("TC-452", "FR-100-AC-9")]
    fn location_origin_kinds_render_kebab_case() {
        use filament_semantic_value::location::{
            ExpressionLocation as Location, ExpressionOwner as Origin,
        };
        use fsl_replay::spine::CallRefusal;
        let cases = [
            (
                Origin::Body {
                    function: "seven".to_owned(),
                    index: 0,
                },
                serde_json::json!({"kind": "body", "function": "seven", "index": 0}),
            ),
            (
                Origin::Measure {
                    function: "seven".to_owned(),
                    index: 1,
                },
                serde_json::json!({"kind": "measure", "function": "seven", "index": 1}),
            ),
            (
                Origin::Expression,
                serde_json::json!({"kind": "expression"}),
            ),
            (
                Origin::TypeDeclaration {
                    name: "Point".to_owned(),
                },
                serde_json::json!({"kind": "type-declaration", "name": "Point"}),
            ),
            (
                Origin::StateClause {
                    clause: "ParentOrder".to_owned(),
                    index: 0,
                },
                serde_json::json!({"kind": "state-clause", "clause": "ParentOrder", "index": 0}),
            ),
        ];
        for (origin, expected) in cases {
            let result = render(CallOutcome::Refused(CallRefusal::Family {
                code: filament_semantic_value::catalog::CatalogCode::new(
                    "ill_typed",
                    "type-mismatch",
                ),
                location: Some(Location::at(origin, &[2, 0])),
            }));
            assert_eq!(
                result.value.as_value()["outcome"]["location"],
                serde_json::json!({"origin": expected, "path": [2, 0]}),
                "{expected}"
            );
        }
    }

    /// FR-100-AC-9 (TC-452 step 4, FND-019): a record refusal's `locus`
    /// renders `{file, span}` exactly -- the TC-452 fixture-F
    /// values -- and `location` renders on both a record refusal and a
    /// family refusal.
    #[test]
    #[trace("TC-452", "FR-100-AC-9")]
    fn refused_locus_and_location_render() {
        use filament_semantic_value::location::{
            ExpressionLocation as Location, ExpressionOwner as Origin,
        };
        use fsl_replay::spine::{CallLocus, CallRefusal};
        let span = fsl_foundation::LocatedSpan {
            start: fsl_foundation::Position {
                byte: 225,
                line: 3,
                column: 54,
            },
            end: fsl_foundation::Position {
                byte: 226,
                line: 3,
                column: 55,
            },
        };
        let locus = CallLocus {
            file: "fixture.native".to_owned(),
            span,
        };
        let location = Location::at(
            Origin::Body {
                function: "f".to_owned(),
                index: 0,
            },
            &[1],
        );
        let fields = std::collections::BTreeMap::from([("binding", "people".to_owned())]);
        let expected_location = serde_json::json!({"origin": {"kind": "body", "function": "f", "index": 0}, "path": [1]});

        let record = render(CallOutcome::Refused(CallRefusal::Record {
            code: filament_semantic_value::catalog::CatalogCode::new(
                "invalid_runtime_input",
                "absent-key",
            ),
            fields: fields.clone(),
            locus: Some(locus),
            location: Some(location.clone()),
        }));
        assert_eq!(
            record.value.as_value()["outcome"],
            serde_json::json!({
                "kind": "refused",
                "code": "invalid_runtime_input",
                "cause": "absent-key",
                "fields": fields,
                "locus": {
                    "file": "fixture.native",
                    "span": {
                        "start": {"byte": 225, "line": 3, "column": 54},
                        "end": {"byte": 226, "line": 3, "column": 55},
                    },
                },
                "location": expected_location,
            })
        );

        let family = render(CallOutcome::Refused(CallRefusal::Family {
            code: filament_semantic_value::catalog::CatalogCode::new("ill_typed", "type-mismatch"),
            location: Some(location),
        }));
        assert_eq!(
            family.value.as_value()["outcome"],
            serde_json::json!({
                "kind": "refused",
                "code": "ill_typed",
                "cause": "type-mismatch",
                "location": expected_location,
            })
        );
    }

    #[trace("TC-470", "FR-096-AC-12")]
    #[test]
    fn a_report_combines_exit_codes_by_fr_301_severity() {
        for (pair, expected) in [
            ([30, 20], 30),
            ([30, 21], 30),
            ([30, 22], 30),
            ([20, 21], 20),
            ([21, 22], 21),
            ([20, 22], 20),
        ] {
            assert_eq!(Category::most_severe(pair), Some(expected));
            assert_eq!(
                Category::most_severe(pair.into_iter().rev()),
                Some(expected)
            );
        }
        assert_eq!(Category::most_severe(std::iter::empty()), None);
    }

    /// FR-267-AC-36: every command error a payload-free or simply built
    /// `RunCause` writes reads back through the strict `/2` reader as a
    /// command error whose `details` is an object. The table lists the
    /// causes that write no context of their own (`{}`) and the three whose
    /// context this requirement names.
    #[trace("TC-2602", "FR-267-AC-36")]
    #[test]
    fn every_buildable_run_cause_writes_a_readable_command_error() {
        let causes = [
            (RunCause::ClocksGivenTwice, serde_json::json!({})),
            (RunCause::OutputGivenTwice, serde_json::json!({})),
            (RunCause::ExtractionRequiresRun, serde_json::json!({})),
            (RunCause::ExtractionPackageConflict, serde_json::json!({})),
            (RunCause::EmptyCompileProgram, serde_json::json!({})),
            (RunCause::AnalyzeFault, serde_json::json!({})),
            (RunCause::MonitorFault, serde_json::json!({})),
            (RunCause::ItemsFault, serde_json::json!({})),
            (
                RunCause::TlFault("broken".to_owned()),
                serde_json::json!({}),
            ),
            (
                RunCause::ExtensionCatalog("x".to_owned()),
                serde_json::json!({}),
            ),
            (
                RunCause::UnknownExtensionCapability("x".to_owned()),
                serde_json::json!({}),
            ),
            (
                RunCause::OutputExists {
                    path: std::path::PathBuf::from("out.json"),
                },
                serde_json::json!({}),
            ),
            (
                RunCause::IntegerDivisionLaw {
                    member: "integer_division".to_owned(),
                    value: "round".to_owned(),
                },
                serde_json::json!({}),
            ),
            (
                RunCause::TlCorrespondence {
                    value: "mltl.closed-trace/v2".to_owned(),
                },
                serde_json::json!({
                    "member": "tl_lowering.correspondence",
                    "value": "mltl.closed-trace/v2"
                }),
            ),
            (
                RunCause::TlClause {
                    name: "Nothing".to_owned(),
                },
                serde_json::json!({"member": "tl_lowering.clause", "name": "Nothing"}),
            ),
        ];
        for (cause, details) in causes {
            let label = cause.to_string();
            let failure = RunError::new(
                fsl_replay::Operation::Execute,
                cause,
                crate::Sources::default(),
            );
            let document = error(&failure, false).expect("the command error writes");
            assert_eq!(document["details"], details, "{label}: {document}");
            let bytes = fsl_foundation::canonical_json::encode(&document).expect("canonical");
            assert!(
                matches!(
                    fsl_replay::spine::read_native_run_result(&bytes),
                    Ok(fsl_replay::spine::NativeRunResult::CommandError(_))
                ),
                "{label}: the /2 reader refuses {document}"
            );
        }
    }

    #[test]
    #[trace("FR-267-AC-35")]
    fn stage_call_errors_written_by_the_command_read_back() {
        let unsupported_helper = |parameter| {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::UnsupportedHelper(
                Box::new(
                    filament_semantic_value::supplied_stop::UnsupportedHelperStop {
                        context: filament_semantic_value::supplied_stop::SuppliedContext {
                            phase: filament_semantic_value::supplied_stop::SuppliedPhase::Admission,
                            parameter,
                            event: None,
                            locus: None,
                            consumed: 0,
                        },
                        family: filament_semantic_value::supplied_membership::UnsupportedHelperFamily::NumericDomain,
                    },
                ),
            )))
        };
        let object_environment =
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::ObjectEnvironment(
                Box::new(filament_semantic_value::admission::AdmissionRecord {
                    catalog: filament_semantic_value::catalog::CatalogCode::new(
                        "invalid_runtime_input",
                        "wrong-value-kind",
                    ),
                    fields: std::collections::BTreeMap::from([
                        ("object", "customer-7".to_owned()),
                        ("field", "address".to_owned()),
                    ]),
                    path: Vec::new(),
                    kernel: None,
                }),
            )));
        let replay_unknown_edition = || {
            use fsl_replay::spine;
            let dependencies = spine::DependencyInput::default();
            let call = spine::Call::new(
                "never-called".to_owned(),
                Vec::new(),
                spine::default_accounting(spine::DEFAULT_WORK_UNITS),
                filament_semantic_value::supplied_stop::SuppliedLimits::default(),
            );
            let spine::RunRefusal::Compile(refusal) = *spine::run(fsl_replay::RunRequest::new(
                fsl_replay::CompileUnit {
                    source: SourceIdentity::new("agent-ix", "ix://agent-ix/replay-source"),
                    package_name: "agent-ix/replay-source".to_owned(),
                    path: "program.native",
                    bytes: b"language \"ix:native\" edition \"future\";\n",
                },
                &fsl_semantics::model::intake::ModelPackageInput::default(),
                &dependencies,
                spine::SpineLimits::default(),
                &call,
                &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
                &filament_exact::Cancel::new(),
            ))
            .map(|execution| execution.outcome)
            .expect_err("the unknown edition refuses during recompile") else {
                panic!("unknown edition returns a compile refusal");
            };
            assert_eq!(refusal.code(), fsl_foundation::Code::UnknownEdition);
            RunCause::Replay(Box::new(crate::command::replay::ReplayFailure {
                refusal: fsl_replay::ReplayRefusal::Recompile {
                    refusal,
                    pointer: None,
                },
                outcome: fsl_replay::OutcomeDocument::new(
                    fsl_replay::Operation::Replay,
                    None,
                    Category::Refusal,
                ),
            }))
        };
        let causes = [
            (
                "argument defect",
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Argument {
                    position: 0,
                    defect: fsl_replay::spine::ArgumentDefect {
                        code: fsl_foundation::Code::InvalidRuntimeInput,
                        cause: "invalid-value",
                        path: String::new(),
                        unit_bound: None,
                    },
                })),
            ),
            (
                "source not supplied",
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::SourceNotSupplied {
                    reference: SourceIdentity::new("agent-ix", "ix://agent-ix/spec"),
                    clause: None,
                })),
            ),
            (
                "unknown requirement claim",
                RunCause::UnknownRequirementClaim {
                    claim: serde_json::json!({
                        "node": {"package": "example", "path": ["requirement"], "ordinal": 0},
                        "occurrence": {"role": "declaration", "ordinal": 0}
                    }),
                },
            ),
            (
                "unsupported helper with parameter",
                unsupported_helper(Some(0)),
            ),
            (
                "unsupported helper without parameter",
                unsupported_helper(None),
            ),
            ("object environment", object_environment),
            (
                "replay recompile with unknown edition",
                replay_unknown_edition(),
            ),
        ];
        let mut refused = Vec::new();
        for (label, cause) in causes {
            let failure = crate::command::RunError::new(
                fsl_replay::Operation::Execute,
                cause,
                crate::Sources::default(),
            );
            let document = error(&failure, false).expect("the command error writes");
            let bytes = serde_json::to_vec(&document).expect("JSON encoding");
            if let Err(read) = fsl_replay::spine::read_native_run_result(&bytes) {
                refused.push(format!("{label}: {read}: {document}"));
            }
            if label == "unknown requirement claim" {
                let mut malformed_claim = document.clone();
                malformed_claim["details"]["claim"]["occurrence"] = serde_json::json!(0);
                let bytes =
                    serde_json::to_vec(&malformed_claim).expect("malformed claim JSON encodes");
                assert!(
                    fsl_replay::spine::read_native_run_result(&bytes).is_err(),
                    "the strict reader rejects a non-FR-331 claim occurrence"
                );
            }
            let mut malformed_cause = document.clone();
            malformed_cause["cause"] = serde_json::json!("unexpected-cause");
            let bytes = serde_json::to_vec(&malformed_cause).expect("malformed cause JSON encodes");
            assert!(
                fsl_replay::spine::read_native_run_result(&bytes).is_err(),
                "{label}: the strict reader rejects a mismatched cause"
            );
            let mut malformed = document;
            malformed["details"]["extra"] = serde_json::json!(true);
            let bytes = serde_json::to_vec(&malformed).expect("malformed JSON encodes");
            assert!(
                fsl_replay::spine::read_native_run_result(&bytes).is_err(),
                "{label}: the strict reader rejects an extra details member"
            );
        }
        assert!(refused.is_empty(), "{}", refused.join("\n"));
    }

    #[test]
    #[trace("FR-255-AC-1", "FR-255-AC-50")]
    fn e4_limit_fields_survive_compile_and_replay_wrappers() {
        use fsl_foundation::{diagnostic::LimitExceeded, Setting};
        use fsl_package::{EmitRefusal, LinkRefusal};
        use fsl_replay::spine::{CompileRefusal, NestedRefusal, RunRefusal};
        use fsl_replay::{Operation, OutcomeDocument, ReplayRefusal};
        use fsl_semantics::library::LibraryName;

        let limit = || LimitExceeded::new(Setting::EmitUseLocationStorage, 9, 11);
        let emit = || EmitRefusal::UseLocationLimit {
            limit: limit(),
            locus: fsl_semantics::check::SourceUseLocus::Root(0),
            native_amount: 2,
            native_form: "use_locations.root",
        };
        let dependency = || CompileRefusal::Dependency {
            path: vec![LibraryName::new("lib/a".to_owned()).unwrap()],
            refusal: NestedRefusal::new(CompileRefusal::Link(LinkRefusal::DependencyEmission {
                identity: LibraryName::new("lib/b".to_owned()).unwrap(),
                refusal: Some(Box::new(emit())),
            })),
        };
        let replay = |refusal| {
            let outcome = OutcomeDocument::from_replay_refusal_at(&refusal, Some("replay.json"));
            RunCause::Replay(Box::new(crate::command::replay::ReplayFailure {
                refusal,
                outcome,
            }))
        };
        let run = |refusal| RunCause::SpineRun(Box::new(RunRefusal::Compile(Box::new(refusal))));
        let expected = serde_json::json!({
            "kind":"logical-storage-exceeded", "bound":"9", "actual":"11",
            "setting":"emit.use_location_storage"
        });
        let reached = dependency().causes()[0].limit.unwrap();
        assert_eq!(reached.name, "emit.use_location_storage");
        assert_eq!(reached.bound, 9);
        for cause in [
            run(CompileRefusal::Emit(emit(), None)),
            run(CompileRefusal::Limit(limit())),
            run(dependency()),
            replay(ReplayRefusal::Recompile {
                refusal: Box::new(dependency()),
                pointer: None,
            }),
            replay(ReplayRefusal::RecompileWithProtocolResults {
                refusal: Box::new(CompileRefusal::Link(LinkRefusal::SourceCapture(emit()))),
                protocol_results: Vec::new(),
                pointer: None,
            }),
            replay(ReplayRefusal::RefinementInternals {
                refusal: Box::new(CompileRefusal::Emit(emit(), None)),
                pointer: "/refinement_internals".to_owned(),
                protocol_results: None,
            }),
        ] {
            let operation = if matches!(cause, RunCause::Replay(_)) {
                Operation::Replay
            } else {
                Operation::Execute
            };
            let failure = RunError::new(operation, cause, crate::Sources::default());
            let rendered = failure.value().unwrap();
            assert_eq!(rendered["code"], "stage_limit_exceeded");
            assert_eq!(rendered["cause"], expected["kind"]);
            assert_eq!(rendered["stage"], "emit");
            assert_eq!(rendered["details"], expected);
            let bytes =
                crate::outcome_format::outcome_document_bytes(&failure.outcome_document()).unwrap();
            let read = fsl_replay::read_outcome_document(&bytes).expect("E4 outcome");
            assert_eq!(read.operation(), operation);
            let diagnostic = &read.diagnostics()[0];
            assert_eq!(diagnostic["details"], expected);
            assert_eq!(diagnostic["cause"], expected["kind"]);
            if let RunCause::Replay(failure) = &failure.cause {
                if matches!(failure.refusal, ReplayRefusal::RefinementInternals { .. }) {
                    assert_eq!(diagnostic["locus"]["path"], "replay.json");
                    assert_eq!(
                        diagnostic["locus"]["pointer"],
                        "/request/refinement_internals"
                    );
                }
            }
        }
    }

    /// FR-356-AC-10: a 100,000-link `Dependency` refusal chain is followed
    /// to its innermost clock refusal on a 512 KiB stack, and dropped there.
    #[trace("TC-3246", "FR-356-AC-10")]
    #[test]
    fn a_100000_link_dependency_chain_reaches_its_clock_refusal_on_a_small_stack() {
        let clock = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut refusal = fsl_replay::spine::CompileRefusal::Emit(
                    fsl_replay::spine::EmitRefusal::ClockSelection(Box::new(
                        fsl_replay::spine::ClockSelectionRefusal {
                            cause: fsl_package_base::ClockSelectionCause::UnusedClockSelection,
                            clock: "innermost".to_owned(),
                            declaration: None,
                            supplied: None,
                            unit: None,
                        },
                    )),
                    None,
                );
                for _ in 0..100_000 {
                    refusal = fsl_replay::spine::CompileRefusal::Dependency {
                        path: Vec::new(),
                        refusal: fsl_replay::spine::NestedRefusal::new(refusal),
                    };
                }
                clock_selection_refusal(&refusal).map(|found| found.clock.clone())
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        assert_eq!(clock.as_deref(), Some("innermost"));
    }
    fn recording_error_views(failure: &RunError) -> (Value, Value) {
        let legacy = error(failure, false).expect("original legacy output writer");
        let document = failure.outcome_document();
        let native = crate::outcome_format::outcome_document_value(&document).expect("native JSON");
        (legacy, native)
    }

    #[test]
    #[trace("FR-621-AC-35", "FR-621-AC-36", "FR-895-AC-57")]
    fn recording_reader_prefix_denial_keeps_original_chunk_consumption_and_source_in_both_writers()
    {
        use filament_contract_model::{
            NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
        };
        use filament_semantic_value::identity_limits::IdentityLimits;
        use std::{
            error::Error,
            sync::{Arc, Mutex},
        };
        for (kind, setting) in [
            (NativeJoinChargeKind::Work, "i2.work_units"),
            (NativeJoinChargeKind::Storage, "i2.native_join_storage"),
        ] {
            let original = (
                Arc::new(Mutex::new(NativeJoinBudget::new(10, 10))),
                IdentityLimits { input_bytes: 1_000 },
            );
            let cancel = filament_exact::Cancel::new();
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::PreparationOutput(7),
                form: "recording-original-owned-view",
            };
            fsl_replay::protocol_analysis::admit_recording_read_charge(
                &original, &cancel, kind, 7, locus,
            )
            .unwrap();
            let denied = fsl_replay::protocol_analysis::admit_recording_read_charge(
                &original, &cancel, kind, 4, locus,
            )
            .unwrap_err();
            cancel.cancel(filament_exact::CancelCause::Deadline);
            let later = fsl_replay::protocol_analysis::admit_recording_read_charge(
                &original,
                &cancel,
                kind,
                99,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(99),
                    form: "later",
                },
            )
            .unwrap_err();
            assert_eq!(
                later, denied,
                "the original first unpaid owner outranks later cancellation"
            );
            let failure = RunError::new(
                fsl_replay::Operation::Analyze,
                RunCause::RecordingResultRead(crate::command::AnalyzeReadError::NativePrefix(
                    denied,
                )),
                crate::Sources::default(),
            );
            let (legacy, native) = recording_error_views(&failure);
            assert_eq!(legacy["code"], "stage_limit_exceeded");
            assert_eq!(legacy["details"]["actual"], "4");
            assert_eq!(legacy["details"]["consumed"], "7");
            assert_eq!(legacy["details"]["bound"], "10");
            assert_eq!(legacy["details"]["setting"], setting);
            assert_eq!(legacy["details"]["native_form"], locus.form);
            assert_eq!(native["diagnostics"][0]["details"], legacy["details"]);
            let read = failure
                .cause
                .source()
                .unwrap()
                .downcast_ref::<crate::command::AnalyzeReadError>()
                .unwrap();
            let prefix = read
                .source()
                .unwrap()
                .downcast_ref::<fsl_replay::NativeProtocolPrefixRefusal>()
                .unwrap();
            let fsl_replay::NativeProtocolPrefixRefusal::Budget {
                denied,
                consumed,
                locus: actual_locus,
                ..
            } = prefix
            else {
                panic!("original budget failure")
            };
            assert_eq!(denied.amount, 4);
            assert_eq!(*actual_locus, Some(locus));
            assert_eq!(
                match kind {
                    NativeJoinChargeKind::Work => consumed.work,
                    NativeJoinChargeKind::Storage => consumed.storage,
                },
                7
            );
        }
    }

    #[test]
    #[trace("FR-621-AC-35", "FR-621-AC-36", "FR-895-AC-57")]
    fn recording_reader_prefix_nested_codec_limit_keeps_existing_limit_fields_without_native_counters(
    ) {
        use filament_semantic_value::identity_limits::IdentityLimits;
        use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
        use fsl_foundation::diagnostic::EncodingRefusal;
        for expansion in [false, true] {
            let canonical = filament_canonical::to_vec(
                &"original-owned-output",
                filament_canonical::Limits::new(1),
            )
            .unwrap_err();
            let native = EncodingRefusal::of(&canonical, IdentityLimits { input_bytes: 1 });
            let EncodingRefusal::Limit(expected) = &native else {
                panic!("real canonical byte limit")
            };
            let expected_details = crate::command::package_read_limit_details(expected, None);
            let key = ModelKeyError::Encoding(native);
            let prefix = if expansion {
                fsl_replay::NativeProtocolPrefixRefusal::Expansion(ModelKeyExpansionError::Key(key))
            } else {
                fsl_replay::NativeProtocolPrefixRefusal::Key(key)
            };
            let failure = RunError::new(
                fsl_replay::Operation::Analyze,
                RunCause::RecordingResultRead(crate::command::AnalyzeReadError::NativePrefix(
                    prefix,
                )),
                crate::Sources::default(),
            );
            let (legacy, native) = recording_error_views(&failure);
            assert_eq!(
                legacy["details"],
                serde_json::Value::Object(expected_details)
            );
            assert_eq!(legacy["details"]["setting"], "identity.input_bytes");
            assert!(legacy["details"].get("consumed").is_none());
            assert_eq!(native["diagnostics"][0]["details"], legacy["details"]);
        }
    }

    #[test]
    #[trace("FR-621-AC-34", "FR-621-AC-36")]
    fn recording_reader_error_preserves_escaped_pointer_outer_locus_and_sources_in_both_writers() {
        use std::error::Error;
        let entry = serde_json::json!({
            "recording":{"authority":"test","identity":"recording"},
            "closure":{"state":"closed","producer":"recording","premises":[]},
            "global":{"label":"refuted","basis":"recording","complete":false},
            "instance_recovery":[{"instance":{"authority":"runtime","kind":"workflow-instance","identity":[0,255,128]},"outcome":"pending"}],
            "obligations":[{"obligation":{"kind":"compensation","node":"P::Effect"},
                "verdict":"violated","cause":"missing","basis":"observed","witness":[],"attempt_outcomes":[],"bad~/member":true}]
        });
        let bytes=serde_json::to_vec(&serde_json::json!({"format":"filament-outcome/1","operation":"analyze","items":[entry]})).unwrap();
        let refusal = fsl_replay::read_outcome_document(&bytes)
            .expect_err("actual strict recording byte reader must refuse the unknown member");
        let fsl_replay::OutcomeReadError::Recording {
            cause,
            pointer,
            locus,
        } = &refusal
        else {
            panic!("must be the actual recording reader refusal");
        };
        assert_eq!(*cause, fsl_replay::RecordingResultCause::UnknownMember);
        assert_eq!(pointer, "/obligations/0/bad~0~1member");
        assert_eq!(locus, "/items/0");
        let source = formal_source().source().clone();
        let failure = RunError::new(
            fsl_replay::Operation::Analyze,
            RunCause::RecordingResultRead(refusal.into()),
            crate::Sources::from_sources([source.clone()]),
        );
        let (legacy, native) = recording_error_views(&failure);
        assert_eq!(legacy["stage"], "output");
        assert_eq!(legacy["code"], "invalid_result");
        assert_eq!(legacy["cause"], "unknown-member");
        assert_eq!(legacy["details"]["pointer"], "/obligations/0/bad~0~1member");
        assert_eq!(legacy["details"]["locus"], "/items/0");
        assert_eq!(native["diagnostics"][0]["code"], "invalid_result");
        assert_eq!(native["diagnostics"][0]["cause"], "unknown-member");
        assert_eq!(native["diagnostics"][0]["details"], legacy["details"]);
        assert_eq!(
            failure.sources().as_slice()[0].identity(),
            source.identity()
        );
        let run = failure
            .source()
            .unwrap()
            .downcast_ref::<RunCause>()
            .unwrap();
        let read = run
            .source()
            .unwrap()
            .downcast_ref::<crate::command::AnalyzeReadError>()
            .unwrap();
        assert!(read
            .source()
            .unwrap()
            .downcast_ref::<fsl_replay::OutcomeReadError>()
            .is_some());
    }

    #[test]
    #[trace("FR-531-AC-30", "FR-621-AC-35")]
    fn recording_reader_native_denial_keeps_original_stage_fields_and_source_in_both_writers() {
        use filament_contract_model::{
            NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
        };
        use std::error::Error;
        for (kind, paid, attempt, bound, actual, setting) in [
            (NativeJoinChargeKind::Work, 2, 2, "3", "4", "i2.work_units"),
            (
                NativeJoinChargeKind::Storage,
                3,
                5,
                "7",
                "8",
                "i2.native_join_storage",
            ),
        ] {
            let mut budget = NativeJoinBudget::new(3, 7);
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(4),
                form: "original-recording-read",
            };
            budget.accounted_charge(kind, paid, locus).unwrap();
            let denied = budget.accounted_charge(kind, attempt, locus).unwrap_err();
            budget
                .accounted_charge(
                    kind,
                    20,
                    NativeJoinLocus {
                        source: NativeJoinLocusSource::AdapterRow(9),
                        form: "later",
                    },
                )
                .unwrap_err();
            let row = fsl_package::NativeRowError::from_budget(&budget)
                .expect("real first unpaid request");
            let failure = RunError::new(
                fsl_replay::Operation::Analyze,
                RunCause::RecordingResultRead(crate::command::AnalyzeReadError::from(
                    fsl_package_base::NativeJoinFailure::Rows(row).with_budget(&budget),
                )),
                crate::Sources::default(),
            );
            let (legacy, native) = recording_error_views(&failure);
            assert_eq!(failure.category(), Category::Incomplete);
            assert_eq!(legacy["stage"], "output");
            assert_eq!(legacy["code"], "stage_limit_exceeded");
            assert_eq!(legacy["details"]["bound"], bound);
            assert_eq!(legacy["details"]["actual"], actual);
            assert_eq!(legacy["details"]["setting"], setting);
            assert_eq!(native["diagnostics"][0]["details"], legacy["details"]);
            let read = failure
                .source()
                .unwrap()
                .source()
                .unwrap()
                .downcast_ref::<crate::command::AnalyzeReadError>()
                .unwrap();
            let original = read
                .source()
                .unwrap()
                .downcast_ref::<fsl_package_base::NativeJoinFailure>()
                .unwrap();
            let fsl_package_base::NativeJoinFailure::Rows(original) = original.native() else {
                panic!("original row source");
            };
            assert_eq!(original.denied(), Some(denied));
            assert_eq!(original.locus(), Some(locus));
        }
    }

    #[test]
    #[trace("FR-620-AC-21", "FR-286-AC-42")]
    fn recording_reader_cancel_unsupported_and_internal_causes_keep_their_categories_in_both_writers(
    ) {
        for cause in [
            filament_exact::CancelCause::Requested,
            filament_exact::CancelCause::Deadline,
        ] {
            let cancel = filament_exact::Cancel::new();
            cancel.cancel(cause);
            let failure = RunError::new(
                fsl_replay::Operation::Analyze,
                RunCause::RecordingResultRead(crate::command::AnalyzeReadError::Cancelled(
                    cancel.cause().unwrap(),
                )),
                crate::Sources::default(),
            );
            let (legacy, native) = recording_error_views(&failure);
            assert_eq!(failure.category(), Category::Incomplete);
            assert_eq!(legacy["code"], "cancelled");
            assert_eq!(
                legacy["details"]["source"],
                match cause {
                    filament_exact::CancelCause::Requested => "requested",
                    filament_exact::CancelCause::Deadline => "deadline",
                }
            );
            assert_eq!(native["diagnostics"][0]["details"], legacy["details"]);
        }
        for (error, category, code) in [
            (
                crate::command::AnalyzeReadError::Unsupported("/original-recording-context"),
                Category::Unsupported,
                "unsupported_construct",
            ),
            (
                crate::command::AnalyzeReadError::Evaluation(
                    filament_semantic_value::catalog::InternalFault::new(
                        "recording-reader",
                        "original-owner-poison",
                    ),
                ),
                Category::InternalFailure,
                "runtime_invariant",
            ),
        ] {
            let failure = RunError::new(
                fsl_replay::Operation::Analyze,
                RunCause::RecordingResultRead(error),
                crate::Sources::default(),
            );
            let (legacy, native) = recording_error_views(&failure);
            assert_eq!(failure.category(), category);
            assert_eq!(legacy["stage"], "output");
            assert_eq!(legacy["code"], code);
            assert_eq!(native["diagnostics"][0]["code"], code);
            assert_eq!(native["diagnostics"][0]["details"], legacy["details"]);
        }
    }
}

#[cfg(test)]
mod recording_origin_tests {
    use super::NativeResult;
    use ix_trace_rs::trace;
    use std::rc::Rc;

    #[test]
    #[trace("FR-621-AC-42")]
    fn native_result_origin_is_private_and_never_serializes_or_accepts_a_foreign_session() {
        let original = Rc::new(());
        let foreign = Rc::new(());
        let value = serde_json::json!({"format":"filament-outcome/1","items":[]});
        let result = NativeResult::analyze_document_bound(
            Rc::new(super::OriginalAnalyzeDocument(value.clone())),
            original.clone(),
        );
        assert!(result.is_original_analyze_result(&original));
        assert!(!result.is_original_analyze_result(&foreign));
        assert_eq!(serde_json::to_value(&result).unwrap(), value);
        let ordinary = NativeResult::analyze_document(value);
        assert!(!ordinary.is_original_analyze_result(&original));
    }

    #[test]
    #[trace("FR-621-AC-42")]
    fn protected_result_and_original_session_share_one_immutable_document() {
        let original = Rc::new(());
        let document = Rc::new(super::OriginalAnalyzeDocument(
            serde_json::json!({"items":[]}),
        ));
        let result = NativeResult::analyze_document_bound(document.clone(), original.clone());
        assert!(std::ptr::eq(result.as_value(), document.value()));
        drop(result);
        assert_eq!(document.value()["items"], serde_json::json!([]));
    }
}
