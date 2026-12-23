// SPDX-License-Identifier: AGPL-3.0-or-later
//! One diagnostic of an outcome document or item, and the shared recording
//! forms of it.

use filament_semantic_value::location::ExpressionLocation;
use fsl_foundation::diagnostic::{Code, RequestKind};
use fsl_foundation::source::{SourceLabel, SourceReadCause};
use ix_trace_rs::implements;
use serde::Serialize;

use crate::outcome::call_record::CallRefusal;
use crate::outcome::call_site_refusal::CallSiteRefusal;
use crate::outcome::front_end_refusal::CompileRefusal;
use crate::outcome::hint;
use crate::outcome::label::Operation;
use crate::outcome::locus::{snapshot_admission_locus, OutcomeLocus};
use crate::outcome::recording_header::{RecordingHeaderDetail, RecordingHeaderScalar, FIELDS};
use crate::proof_result::SharedOutput;

/// The diagnostic a disposition-settled item carries: its catalog code and
/// cause, and its `detail` keyed by FR-272 payload names (FSpec FR-331).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ItemDiagnostic {
    pub(super) code: &'static str,
    /// The catalog cause; empty for a code FSpec FR-272 gives no cause
    /// (`malformed_wire`), which writes no `cause` member.
    #[serde(skip_serializing_if = "str::is_empty")]
    pub(super) cause: &'static str,
    pub(super) detail: ItemDiagnosticDetail,
}

// Existing ItemDiagnostic's wire stays one detail map. This private arm retains
// pre-funded recording metadata without creating a JSON Number after denial.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
#[doc(hidden)]
pub enum ItemDiagnosticDetail {
    Ordinary(serde_json::Map<String, serde_json::Value>),
    Recording(RecordingHeaderDetail),
    #[serde(serialize_with = "shared_recording_detail")]
    Shared(RecordingDiagnostic),
}

impl ItemDiagnostic {
    /// The original disposition code.
    pub fn code(&self) -> &str {
        self.code
    }
    /// The original disposition cause.
    pub fn cause(&self) -> &str {
        self.cause
    }
    /// The actual stored disposition detail members.
    pub fn detail(&self) -> &serde_json::Map<String, serde_json::Value> {
        static EMPTY: std::sync::OnceLock<serde_json::Map<String, serde_json::Value>> =
            std::sync::OnceLock::new();
        match &self.detail {
            ItemDiagnosticDetail::Ordinary(fields) => fields,
            ItemDiagnosticDetail::Recording(_) | ItemDiagnosticDetail::Shared(_) => {
                EMPTY.get_or_init(serde_json::Map::new)
            }
        }
    }
}

/// One prepared native Document diagnostic, shared by the original terminal
/// and every existing item/failure writer. This handle carries no evidence.
#[derive(Clone, Debug)]
pub struct RecordingDocumentDiagnostics(
    pub(super) std::sync::Arc<std::sync::OnceLock<Vec<OutcomeDiagnostic>>>,
);
impl RecordingDocumentDiagnostics {
    pub(crate) fn catalog(&self) -> filament_semantic_value::catalog::CatalogCode {
        let original = self.values().first().expect("one original diagnostic");
        original
            .recording
            .as_ref()
            .expect("original recording diagnostic")
            .catalog()
    }
}

/// Internal operations on [`RecordingDocumentDiagnostics`] used by higher replay layers.
#[doc(hidden)]
pub trait RecordingDocumentDiagnosticsExt: Sized {
    fn values(&self) -> &[OutcomeDiagnostic];
}

impl RecordingDocumentDiagnosticsExt for RecordingDocumentDiagnostics {
    fn values(&self) -> &[OutcomeDiagnostic] {
        self.0
            .get()
            .expect("only finalized document diagnostics are published")
    }
}
impl PartialEq for RecordingDocumentDiagnostics {
    fn eq(&self, other: &Self) -> bool {
        self.values() == other.values()
    }
}
impl Eq for RecordingDocumentDiagnostics {}

/// A funded original diagnostic shared by the terminal and item writers.
/// This is representation storage, not native evidence or a lifecycle marker.
#[derive(Clone, Debug)]
pub struct RecordingDiagnostic(pub(super) std::sync::Arc<std::sync::OnceLock<ItemDiagnostic>>);
impl PartialEq for RecordingDiagnostic {
    fn eq(&self, other: &Self) -> bool {
        self.item() == other.item()
    }
}
impl Eq for RecordingDiagnostic {}
impl RecordingDiagnostic {
    /// Return the catalog code and cause stored in this diagnostic.
    pub fn catalog(&self) -> filament_semantic_value::catalog::CatalogCode {
        filament_semantic_value::catalog::CatalogCode::new(self.item().code, self.item().cause)
    }
}

/// Internal operations on [`RecordingDiagnostic`] used by higher replay layers.
#[doc(hidden)]
pub trait RecordingDiagnosticExt: Sized {
    fn item(&self) -> &ItemDiagnostic;
    fn text(&self, field: &str) -> Option<&str>;
    fn shared_item(&self) -> ItemDiagnostic;
}

impl RecordingDiagnosticExt for RecordingDiagnostic {
    fn item(&self) -> &ItemDiagnostic {
        self.0
            .get()
            .expect("only finalized private diagnostic storage is published")
    }
    fn text(&self, field: &str) -> Option<&str> {
        let ItemDiagnosticDetail::Recording(detail) = &self.item().detail else {
            return None;
        };
        let at = FIELDS.iter().position(|name| *name == field)?;
        if detail.used & (1 << at) == 0 {
            return None;
        }
        match detail.values[at].scalar {
            RecordingHeaderScalar::Text => Some(detail.values[at].text.as_str()),
            RecordingHeaderScalar::Static(value) => Some(value),
            _ => None,
        }
    }
    fn shared_item(&self) -> ItemDiagnostic {
        ItemDiagnostic {
            code: self.item().code,
            cause: self.item().cause,
            detail: ItemDiagnosticDetail::Shared(self.clone()),
        }
    }
}
impl Serialize for RecordingDiagnostic {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.item().serialize(serializer)
    }
}

// Serialize only the original detail when sharing an existing diagnostic.
pub(super) fn shared_recording_detail<S: serde::Serializer>(
    value: &RecordingDiagnostic,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    value.item().detail.serialize(serializer)
}

/// One diagnostic: its typed cause, catalog code, locus and message.
/// A source blank-label refusal also retains the owner's typed label.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OutcomeDiagnostic {
    recording: Option<RecordingDiagnostic>,
    use_shared_recording_details: bool,
    cause: Option<Box<str>>,
    code: String,
    construct: Option<String>,
    declaration: Option<String>,
    /// FR-286 "Diagnostic details": `null`, or the closed object that locates
    /// the refusal inside the request and the call.
    details: Option<DiagnosticDetails>,
    /// FR-286's catalog hint for the diagnostic's code and cause.
    pub(super) hint: Option<&'static str>,
    label: Option<SourceLabel>,
    locus: Option<OutcomeLocus>,
    pub(super) message: String,
    profile: Option<String>,
    /// FR-286 "Missing selections": the kind of thing a
    /// `missing_import`/`missing-selection` diagnostic says is missing.
    pub(super) selection: Option<hint::MissingSelection>,
    text: Option<String>,
}

type DetailMap = serde_json::Map<String, serde_json::Value>;

#[derive(Debug)]
enum DiagnosticDetails {
    Owned(DetailMap),
    Shared(SharedOutput<DetailMap>),
}

impl DiagnosticDetails {
    fn members(&self) -> &DetailMap {
        match self {
            Self::Owned(details) => details,
            Self::Shared(details) => details.as_ref().as_ref(),
        }
    }
}

impl Clone for DiagnosticDetails {
    fn clone(&self) -> Self {
        match self {
            Self::Owned(details) => Self::Owned(details.clone()),
            Self::Shared(details) => Self::Shared(std::sync::Arc::clone(details)),
        }
    }
}

impl PartialEq for DiagnosticDetails {
    fn eq(&self, other: &Self) -> bool {
        self.members() == other.members()
    }
}

impl Eq for DiagnosticDetails {}

impl Serialize for OutcomeDiagnostic {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut output = serializer.serialize_map(None)?;
        output.serialize_entry("cause", &self.cause())?;
        output.serialize_entry("code", self.code())?;
        if let Some(value) = &self.construct {
            output.serialize_entry("construct", value)?;
        }
        if let Some(value) = &self.declaration {
            output.serialize_entry("declaration", value)?;
        }
        if self.use_shared_recording_details {
            let actual = self
                .recording
                .as_ref()
                .expect("shared details have their original diagnostic");
            output.serialize_entry("details", &actual.item().detail)?;
        } else {
            output.serialize_entry("details", &self.details())?;
        }
        if let Some(value) = &self.hint {
            output.serialize_entry("hint", value)?;
        }
        if let Some(value) = self.label {
            output.serialize_entry("label", value.as_str())?;
        }
        output.serialize_entry("locus", &self.locus)?;
        output.serialize_entry("message", &self.message)?;
        if let Some(value) = &self.profile {
            output.serialize_entry("profile", value)?;
        }
        if let Some(value) = &self.selection {
            output.serialize_entry("selection", value)?;
        }
        if let Some(value) = &self.text {
            output.serialize_entry("text", value)?;
        }
        output.end()
    }
}

impl OutcomeDiagnostic {
    /// The actual stored diagnostic detail members.
    pub fn details(&self) -> Option<&serde_json::Map<String, serde_json::Value>> {
        self.details.as_ref().map(DiagnosticDetails::members)
    }
    /// The original construct name.
    pub fn construct(&self) -> Option<&str> {
        self.construct.as_deref()
    }
    /// The original declaration name.
    pub fn declaration(&self) -> Option<&str> {
        self.declaration.as_deref()
    }
    /// The original profile name.
    pub fn profile(&self) -> Option<&str> {
        self.profile.as_deref()
    }
    /// The original diagnostic text.
    pub fn text(&self) -> Option<&str> {
        self.text.as_deref()
    }
    /// The original action hint.
    pub fn hint(&self) -> Option<&str> {
        self.hint
    }
    /// The original authored source label.
    pub fn source_label(&self) -> Option<SourceLabel> {
        self.label
    }
    /// The original missing-selection kind.
    pub fn selection(&self) -> Option<hint::MissingSelection> {
        self.selection
    }
    /// Project the original codec failure through its catalog pair and native
    /// detail helpers, borrowing its request-owner refusal without replacement.
    /// QSL-3899 requires this transport; no broader funding claim is made.
    #[implements("FR-286-AC-43")]
    #[implements("FR-255-AC-68")]
    pub fn from_cause_codec_error(error: &crate::result::CauseCodecError) -> Self {
        let (code, cause) = error.catalog();
        if let Some(failure) = error.output_admission_failure() {
            return Self::new(Some(cause), code.as_str(), None, "output admission")
                .with_output_admission_details(failure);
        }
        let diagnostic = Self::new(Some(cause), code.as_str(), None, error.to_string());
        if let Some(requested) = error.native_allocation_requested() {
            return diagnostic.with_details(Some(native_allocation_details(requested, None)));
        }
        diagnostic
    }

    /// Render the original request output owner's limit using the message
    /// as context. Shared by replay and analyze retention.
    /// The refused total can exceed u64 even though each charge fits.
    #[implements("FR-255-AC-68")]
    pub fn with_output_admission_details(
        mut self,
        failure: &fsl_foundation::budget::OutputAdmissionFailure,
    ) -> Self {
        use filament_semantic_value::catalog::CatalogCoded;
        self.message = format!("{}: {failure}", self.message);
        self.with_details(failure.catalog_fields().map(|fields| {
            fields
                .into_iter()
                .map(|(name, value)| (name.to_owned(), value.into()))
                .collect()
        }))
    }

    /// A diagnostic with the catalog `code` and its typed `cause` (the
    /// catalog's cause tag, where the code has one), raised at `locus`.
    pub fn new(
        cause: Option<&str>,
        code: impl Into<String>,
        locus: Option<OutcomeLocus>,
        message: impl Into<String>,
    ) -> Self {
        let code = code.into();
        let hint = Code::from_code(&code).and_then(|code| hint::hint_for(code, cause, None));
        Self {
            recording: None,
            use_shared_recording_details: false,
            cause: cause.map(Into::into),
            code,
            construct: None,
            declaration: None,
            hint,
            label: None,
            locus,
            message: message.into(),
            profile: None,
            selection: None,
            text: None,
            details: None,
        }
    }

    /// The original diagnostic of a refused selected snapshot admission,
    /// located in its population-relative document spelling.
    #[implements("FR-663-AC-3", "FR-663-AC-5")]
    pub fn from_snapshot_admission(
        record: &fsl_semantics::model::observation::AdmissionRecord,
        document: &fsl_semantics::model::observation::DocumentRef,
        path: Option<&str>,
        message: impl Into<String>,
    ) -> Self {
        Self::new(
            Some(record.catalog.cause()),
            record.catalog.code(),
            snapshot_admission_locus(record, document, path),
            message,
        )
    }

    /// Existing typed Document diagnostic with pre-funded shared native detail.
    /// `locus` and message are moved from the original producer's preparation;
    /// this constructor neither infers provenance nor allocates a detail map.
    #[implements("FR-990-AC-20")]
    pub fn from_recording_diagnostic(
        recording: RecordingDiagnostic,
        locus: OutcomeLocus,
        message: String,
    ) -> Self {
        let catalog = recording.catalog();
        let mut diagnostic = Self::new(None, String::new(), Some(locus), message);
        diagnostic.hint = Code::from_code(catalog.code())
            .and_then(|code| hint::hint_for(code, Some(catalog.cause()), None));
        diagnostic.recording = Some(recording);
        diagnostic.use_shared_recording_details = true;
        diagnostic
    }

    /// This diagnostic located at a caller-input position.
    #[must_use]
    pub fn with_locus(mut self, locus: Option<OutcomeLocus>) -> Self {
        self.locus = locus;
        self
    }

    /// This diagnostic with the source label a blank-label refusal names.
    #[must_use]
    pub fn with_source_label(mut self, label: Option<SourceLabel>) -> Self {
        self.label = label;
        self
    }

    /// This diagnostic with the kind of the missing thing (FR-286 "Missing
    /// selections") and the hint of that kind's catalog row. A `None` kind
    /// leaves the diagnostic as built, and so does a diagnostic that is not
    /// the `missing_import`/`missing-selection` pair, which alone carries a
    /// `selection`.
    #[must_use]
    pub fn with_selection(mut self, selection: Option<hint::MissingSelection>) -> Self {
        let pair = self.code == Code::MissingImport.as_str()
            && self.cause.as_deref() == Some("missing-selection");
        if let Some(kind) = selection.filter(|_| pair) {
            self.hint = hint::hint_for(
                Code::MissingImport,
                self.cause.as_deref(),
                Some(kind.as_str()),
            );
            self.selection = Some(kind);
        }
        self
    }

    /// This diagnostic with `details` (FR-286 "Diagnostic details"): the closed
    /// object that locates the refusal, never empty.
    #[must_use]
    pub fn with_details(
        mut self,
        details: Option<serde_json::Map<String, serde_json::Value>>,
    ) -> Self {
        self.use_shared_recording_details = false;
        self.details = details
            .filter(|members| !members.is_empty())
            .map(DiagnosticDetails::Owned);
        self
    }

    /// Retain details and their reservation through every published diagnostic.
    #[doc(hidden)]
    #[must_use]
    pub fn with_retained_details(mut self, details: SharedOutput<DetailMap>) -> Self {
        self.use_shared_recording_details = false;
        self.details = (!details.is_empty()).then_some(DiagnosticDetails::Shared(details));
        self
    }

    /// The diagnostic of a spine compile refusal: its catalog code, cause,
    /// region and message.
    #[implements("FR-255-AC-1", "FR-255-AC-50")]
    pub fn from_compile_refusal(refusal: &CompileRefusal) -> Self {
        if let CompileRefusal::Source(diagnostic) = refusal {
            return Self::project_source_diagnostic(diagnostic);
        }
        let mut diagnostic = Self::new(
            refusal.cause(),
            refusal.code().as_str(),
            refusal.region().map(OutcomeLocus::of_region),
            refusal.to_string(),
        );
        if refusal
            .limit()
            .is_some_and(|limit| limit.setting().is_emission_limit())
        {
            if let Some(stop) = refusal.stop_record() {
                let value =
                    serde_json::to_value(stop.wire(|location| {
                        serde_json::json!({
                            "node": format!("{:?}", location.node()),
                            "role": location.occurrence().role().as_str(),
                            "ordinal": location.occurrence().ordinal().to_string(),
                        })
                    }))
                        .expect("a StopRecord has a JSON wire representation");
                diagnostic = diagnostic.with_details(value.as_object().cloned());
            }
        }
        if let Some(origin) = refusal.unbounded_parameter_origin() {
            diagnostic.locus = origin.map(|origin| OutcomeLocus::ImportedLocated {
                file: origin.path.clone(),
                source_identity: origin.artifact.clone(),
                span: origin.span,
            });
        }
        if let CompileRefusal::Forms { failure, .. } = refusal {
            match &failure.cause {
                fsl_forms::FormsCause::NoDispatchEntry {
                    construct,
                    text,
                    declaration,
                    profile,
                    ..
                }
                | fsl_forms::FormsCause::UnrepresentedConstruct {
                    construct,
                    text,
                    declaration,
                    profile,
                    ..
                } => {
                    diagnostic.construct = Some(construct.as_str().to_owned());
                    diagnostic.text = Some(text.to_string());
                    diagnostic.declaration = declaration.as_deref().map(str::to_owned);
                    diagnostic.profile = profile.as_deref().map(str::to_owned);
                }
                _ => {}
            }
        }
        diagnostic.with_selection(refusal.selection())
    }

    fn for_operation(operation: Operation, refusal: &CompileRefusal, mut diagnostic: Self) -> Self {
        if operation == Operation::Replay && refusal.limit().is_some() {
            diagnostic.message = refusal.render_for(RequestKind::Replay);
        }
        diagnostic
    }

    /// The diagnostic of a refused call: its catalog code and cause, and
    /// the resolved region its record carries as locus.
    pub fn from_call_refusal(refusal: &CallRefusal) -> Self {
        let (CallRefusal::Record { code, .. } | CallRefusal::Family { code, .. }) = refusal;
        let locus = match refusal {
            CallRefusal::Record {
                locus: Some(locus), ..
            } => Some(OutcomeLocus::Located {
                file: locus.file.clone(),
                span: locus.span,
            }),
            CallRefusal::Record { locus: None, .. } | CallRefusal::Family { .. } => None,
        };
        let diagnostic = Self::new(Some(code.cause()), code.code(), locus, code.to_string());
        match refusal {
            CallRefusal::Record {
                code,
                fields,
                location,
                ..
            } if *code == fsl_foundation::diagnostic::ALLOCATION_FAILED => {
                let mut details: serde_json::Map<String, serde_json::Value> = fields
                    .iter()
                    .map(|(name, value)| {
                        ((*name).to_owned(), serde_json::Value::String(value.clone()))
                    })
                    .collect();
                if let Some(location) = location {
                    details.insert(
                        "location".to_owned(),
                        crate::result::expression_location_json(location),
                    );
                }
                diagnostic.with_details(Some(details))
            }
            _ => diagnostic,
        }
    }

    /// The diagnostic of a refused call site: its catalog code and cause, the
    /// kind of a missing selection and the refusal's message.
    pub fn from_call_site_refusal(refusal: &CallSiteRefusal) -> Self {
        Self::new(
            refusal.cause(),
            refusal.code().as_str(),
            None,
            refusal.to_string(),
        )
        .with_selection(refusal.selection())
    }

    /// The catalog code.
    pub fn code(&self) -> &str {
        self.recording
            .as_ref()
            .map_or(self.code.as_str(), |actual| actual.item().code)
    }

    /// The typed cause tag.
    pub fn cause(&self) -> Option<&str> {
        self.recording
            .as_ref()
            .map_or(self.cause.as_deref(), |actual| Some(actual.item().cause))
    }

    /// The diagnostic's typed position, when present.
    pub fn locus(&self) -> Option<&OutcomeLocus> {
        self.locus.as_ref()
    }

    /// The message.
    pub fn message(&self) -> &str {
        &self.message
    }
}

/// Internal operations on [`OutcomeDiagnostic`] used by higher replay layers.
#[doc(hidden)]
pub trait OutcomeDiagnosticExt: Sized {
    /// Project a source diagnostic without bytes or an admitted source.
    ///
    /// Retains the typed cause, optional region and human message. A blank
    /// label retains the source owner's exact label; other causes omit it.
    fn project_source_diagnostic(diagnostic: &fsl_cst::diagnostic::CompleteDiagnostic) -> Self;
    /// Project a compile refusal with the limit advice of the request the
    /// named operation takes: replay also names its `stage_limits` entry,
    /// every other operation only the CLI `--limit` option.
    fn from_compile_refusal_for_operation(operation: Operation, refusal: &CompileRefusal) -> Self;
    /// Project every retained compile diagnostic with the limit advice of
    /// the request the named operation takes.
    fn from_compile_refusal_diagnostics_for_operation(
        operation: Operation,
        refusal: &CompileRefusal,
    ) -> Vec<Self>;
}

impl OutcomeDiagnosticExt for OutcomeDiagnostic {
    fn project_source_diagnostic(diagnostic: &fsl_cst::diagnostic::CompleteDiagnostic) -> Self {
        let mut projected = Self::new(
            Some(diagnostic.cause.as_str()),
            diagnostic.code.as_str(),
            diagnostic.region.as_ref().map(OutcomeLocus::of_region),
            diagnostic.message.clone(),
        );
        projected.label = match diagnostic.cause.identity_cause() {
            Some(SourceReadCause::BlankLabel { label }) => Some(label),
            _ => None,
        };
        projected
    }
    fn from_compile_refusal_for_operation(operation: Operation, refusal: &CompileRefusal) -> Self {
        let diagnostic = Self::from_compile_refusal(refusal);
        Self::for_operation(operation, refusal, diagnostic)
    }
    fn from_compile_refusal_diagnostics_for_operation(
        operation: Operation,
        refusal: &CompileRefusal,
    ) -> Vec<Self> {
        refusal
            .outcome_diagnostics()
            .into_iter()
            .map(|diagnostic| Self::for_operation(operation, refusal, diagnostic))
            .collect()
    }
}

/// FR-286's physical native allocation payload, using the original expression
/// location codec without inventing source regions or configured limits.
#[implements("FR-286-AC-43")]
pub fn native_allocation_details(
    requested: usize,
    location: Option<&ExpressionLocation>,
) -> serde_json::Map<String, serde_json::Value> {
    let mut details = serde_json::Map::from_iter([(
        "requested".to_owned(),
        serde_json::Value::String(requested.to_string()),
    )]);
    if let Some(location) = location {
        details.insert(
            "location".to_owned(),
            crate::result::expression_location_json(location),
        );
    }
    details
}

/// Transfer the document writer's funded cell after it has been filled.
#[doc(hidden)]
pub fn prepared_document(
    cell: std::sync::Arc<std::sync::OnceLock<Vec<OutcomeDiagnostic>>>,
) -> RecordingDocumentDiagnostics {
    RecordingDocumentDiagnostics(cell)
}

/// Transfer the item writer's funded cell after it has been filled.
#[doc(hidden)]
pub fn prepared_item(
    cell: std::sync::Arc<std::sync::OnceLock<ItemDiagnostic>>,
) -> RecordingDiagnostic {
    RecordingDiagnostic(cell)
}

#[doc(hidden)]
pub fn item_diagnostic(
    code: &'static str,
    cause: &'static str,
    detail: ItemDiagnosticDetail,
) -> ItemDiagnostic {
    ItemDiagnostic {
        code,
        cause,
        detail,
    }
}
#[doc(hidden)]
pub fn item_parts(
    diagnostic: &ItemDiagnostic,
) -> (&'static str, &'static str, &ItemDiagnosticDetail) {
    (diagnostic.code, diagnostic.cause, &diagnostic.detail)
}
#[doc(hidden)]
pub fn set_message(diagnostic: &mut OutcomeDiagnostic, message: String) {
    diagnostic.message = message;
}
