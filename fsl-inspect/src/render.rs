// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-298: deterministic renderings of typed inspect values.

use alloc::{format, string::String, sync::Arc, vec::Vec};
use core::fmt;
use filament_exact::{Bounds, Stop, StorageBudget};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{
    diagnostic::{LimitExceeded, StageFailure, Staged},
    identity_text::{self, WireLimits},
    setting::Setting,
    source::{
        provenance::{PackageSourceMap, RawSourceRef, SourceRegion},
        Source,
    },
};
use fsl_replay::{Certification, OutcomeDocument, RenderLimits, ValueTextError};
use ix_trace_rs::implements;
use serde::Serialize;

mod result_value_text;

use crate::{
    CounterexampleView, InspectFailure, ModelCheckStateGraphView, OutcomeView, StateGraphView,
    TraceView, View,
};

const VIEW_FORMAT: &str = "filament.inspect-view/v1";
const LARGE_VALUE_BYTES: usize = 4096;
const VALUE_TEXT_FAULT: &str = "a counterexample value has no value text";

/// The requested output representation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RenderForm {
    /// The outcome document or typed view's JSON representation.
    Json,
    /// A deterministic human-readable representation.
    Text,
    /// A Graphviz directed graph for trace and state-graph views.
    Dot,
}

impl RenderForm {
    fn as_str(self) -> &'static str {
        match self {
            Self::Json => "json",
            Self::Text => "text",
            Self::Dot => "dot",
        }
    }
}

/// Why a render request cannot produce bytes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RenderCause {
    /// DOT is defined only for trace and state-graph views.
    UnsupportedForm {
        /// The typed view kind.
        view: &'static str,
        /// The requested form.
        form: &'static str,
    },
}

impl CatalogCoded for RenderCause {
    #[implements("FR-298-AC-5")]
    fn catalog_code(&self) -> CatalogCode {
        match self {
            Self::UnsupportedForm { .. } => {
                CatalogCode::new("invalid_render_context", "unsupported-render-form")
            }
        }
    }

    fn catalog_fields(&self) -> Option<alloc::collections::BTreeMap<&'static str, String>> {
        let Self::UnsupportedForm { view, form } = self;
        Some(alloc::collections::BTreeMap::from([
            ("view", String::from(*view)),
            ("form", String::from(*form)),
        ]))
    }
}

impl fmt::Display for RenderCause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedForm { view, form } => {
                write!(f, "{form} rendering is unsupported for the {view} view")
            }
        }
    }
}

/// Admitted source documents keyed by their own source reference.
///
/// The source collection can be empty:
///
/// ```
/// let sources = fsl_inspect::RenderSources::from_sources(Vec::new());
/// let _ = sources;
/// ```
///
/// Callers cannot choose a key:
///
/// ```compile_fail
/// let sources = fsl_inspect::RenderSources { sources: Vec::new() };
/// ```
///
/// Nor can a caller build one from a map of keys to sources:
///
/// ```compile_fail
/// let map = std::collections::BTreeMap::<String, fsl_foundation::source::Source>::new();
/// let sources = fsl_inspect::RenderSources::from(map);
/// ```
///
/// Nor insert a source under a key of their choosing:
///
/// ```compile_fail
/// fn insert(sources: &mut fsl_inspect::RenderSources, source: fsl_foundation::source::Source) {
///     sources.insert(String::from("key"), source);
/// }
/// ```
#[derive(Clone)]
pub struct RenderSources {
    sources: Vec<Source>,
    source_map: Option<Arc<PackageSourceMap>>,
    counterexample_operations: crate::CounterexampleOperations,
}

impl fmt::Debug for RenderSources {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RenderSources")
            .field("source_count", &self.sources.len())
            .finish()
    }
}

impl RenderSources {
    /// Build the source provision from admitted sources, retaining the first
    /// source for each source reference in input order.
    pub fn from_sources(sources: impl IntoIterator<Item = Source>) -> Self {
        let mut retained = Vec::new();
        for source in sources {
            if !retained
                .iter()
                .any(|item: &Source| item.reference() == source.reference())
            {
                retained.push(source);
            }
        }
        Self {
            sources: retained,
            source_map: None,
            counterexample_operations: crate::CounterexampleOperations::default(),
        }
    }

    /// Retain a shared admitted package source map for text witnesses.
    pub fn with_source_map(mut self, source_map: Arc<PackageSourceMap>) -> Self {
        self.source_map = Some(source_map);
        self
    }

    /// Retain checked signatures for text rendering of model counterexamples.
    pub fn with_counterexample_operations(
        mut self,
        operations: crate::CounterexampleOperations,
    ) -> Self {
        self.counterexample_operations = operations;
        self
    }

    /// Render a counterexample payload's ordered steps using available checked
    /// signatures. See [`crate::counterexample_lines`] for positional rendering.
    pub fn counterexample_lines(&self, value: &serde_json::Value) -> Option<Vec<String>> {
        crate::counterexample_text::lines_with_operations(value, &self.counterexample_operations)
    }

    fn get(&self, region: &SourceRegion) -> Option<&Source> {
        self.sources
            .iter()
            .find(|source| source.reference() == region.source())
    }
}

/// Complete rendered output. Failed renders return no partial value.
#[derive(Clone, Eq, PartialEq)]
pub struct Rendered {
    text: String,
}

impl fmt::Debug for Rendered {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Rendered")
            .field("byte_len", &self.text.len())
            .finish()
    }
}

impl Rendered {
    /// The complete UTF-8 output bytes.
    pub fn bytes(&self) -> &[u8] {
        self.text.as_bytes()
    }

    /// The rendered UTF-8 text.
    pub fn as_str(&self) -> &str {
        &self.text
    }
}

type Failure = InspectFailure<RenderCause>;
type Step = Result<(), Failure>;

fn fault(message: &'static str) -> Failure {
    Failure::Stage(crate::fault::render(message))
}

fn value_text_failure(error: ValueTextError) -> Failure {
    match error {
        ValueTextError::Canonical(_) => fault(VALUE_TEXT_FAULT),
        ValueTextError::Stopped(stop) => Failure::Stop(stop),
    }
}

/// The one place output is produced (FR-298 "Limits and cancellation"). A
/// unit is one line of text, one DOT statement or a whole JSON document. For
/// each unit the writer polls `Cancel`, formats the unit, charges its UTF-8
/// byte length against `render.output_bytes`, and only then appends it, so a
/// refused, limited or cancelled render stops before the next unit's work.
struct Writer<'a> {
    out: String,
    used: u128,
    bound: u64,
    charges: usize,
    wire: WireLimits<'a>,
    observe: &'a mut dyn FnMut(usize),
}

impl<'a> Writer<'a> {
    fn new(limits: RenderLimits, wire: WireLimits<'a>, observe: &'a mut dyn FnMut(usize)) -> Self {
        Self {
            out: String::new(),
            used: 0,
            bound: u64::try_from(limits.output_bytes).unwrap_or(u64::MAX),
            charges: 0,
            wire,
            observe,
        }
    }

    fn try_unit(&mut self, make: impl FnOnce() -> Result<String, Failure>) -> Step {
        if let Some(cause) = self.wire.bounds.cancel().cause() {
            return Err(Failure::Stage(StageFailure::Cancelled(cause)));
        }
        let unit = make()?;
        let attempted = self.used + unit.len() as u128;
        if attempted > u128::from(self.bound) {
            return Err(Failure::Stage(StageFailure::Limit(LimitExceeded::new(
                Setting::RenderOutputBytes,
                self.bound,
                attempted,
            ))));
        }
        self.used = attempted;
        self.charges += 1;
        (self.observe)(self.charges);
        self.out.push_str(&unit);
        Ok(())
    }

    fn unit(&mut self, make: impl FnOnce() -> String) -> Step {
        self.try_unit(|| Ok(make()))
    }

    fn finish(self) -> Staged<Rendered> {
        Staged::new(Rendered { text: self.out })
    }
}

fn unsupported(view: &'static str, form: RenderForm) -> Failure {
    Failure::Stage(StageFailure::Refused(RenderCause::UnsupportedForm {
        view,
        form: form.as_str(),
    }))
}

/// Render an outcome document as its authoritative FR-286 JSON or text.
pub fn render_outcome(
    document: &OutcomeDocument,
    form: RenderForm,
    sources: &RenderSources,
    limits: RenderLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Staged<Rendered>, Failure> {
    render_outcome_observed(
        document,
        form,
        sources,
        limits,
        WireLimits::new(bounds, storage),
        &mut |_| {},
    )
}

/// [`render_outcome`] reporting each output charge to `observe`.
fn render_outcome_observed(
    document: &OutcomeDocument,
    form: RenderForm,
    sources: &RenderSources,
    limits: RenderLimits,
    wire: WireLimits<'_>,
    observe: &mut dyn FnMut(usize),
) -> Result<Staged<Rendered>, Failure> {
    let mut writer = Writer::new(limits, wire, observe);
    match form {
        RenderForm::Json => writer.try_unit(|| {
            let projection = outcome_document_projection(document)?;
            outcome_document_json(&projection, document.completed_value())
        })?,
        RenderForm::Text => outcome_text(&mut writer, document, None, sources)?,
        RenderForm::Dot => return Err(unsupported("outcome", form)),
    }
    Ok(writer.finish())
}

/// Render a typed inspection view without parsing or feeding back rendered data.
///
/// `T` must be canonically encodable so that the JSON form names a transition
/// by its canonical identity rather than by its `Debug` text.
pub(crate) fn render_view<S, T, F>(
    view: &View<'_, S, T, F>,
    form: RenderForm,
    sources: &RenderSources,
    limits: RenderLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Staged<Rendered>, Failure>
where
    S: fmt::Debug,
    T: fmt::Debug + filament_canonical::Encode,
    F: fmt::Debug,
{
    render_view_observed(
        view,
        form,
        sources,
        limits,
        WireLimits::new(bounds, storage),
        &mut |_| {},
    )
}

/// [`render_view`] reporting each output charge to `observe`.
fn render_view_observed<S, T, F>(
    view: &View<'_, S, T, F>,
    form: RenderForm,
    sources: &RenderSources,
    limits: RenderLimits,
    wire: WireLimits<'_>,
    observe: &mut dyn FnMut(usize),
) -> Result<Staged<Rendered>, Failure>
where
    S: fmt::Debug,
    T: fmt::Debug + filament_canonical::Encode,
    F: fmt::Debug,
{
    let mut writer = Writer::new(limits, wire, observe);
    match (form, view) {
        (RenderForm::Json, _) => writer.try_unit(|| view_json(view, limits.output_bytes, &wire))?,
        (RenderForm::Text, _) => view_text(&mut writer, view, sources)?,
        (RenderForm::Dot, View::Trace(trace)) => trace_dot(&mut writer, trace)?,
        (RenderForm::Dot, View::StateGraph(graph)) => {
            retained_graph_dot(&mut writer, graph, limits.output_bytes)?
        }
        (RenderForm::Dot, View::ModelCheckStateGraph(graph)) => {
            model_check_graph_dot(&mut writer, graph)?
        }
        (RenderForm::Dot, View::Package(_)) => return Err(unsupported("package", form)),
        (RenderForm::Dot, View::Node(_)) => return Err(unsupported("node", form)),
        (RenderForm::Dot, View::Outcome(_)) => return Err(unsupported("outcome", form)),
        (RenderForm::Dot, View::Counterexample(_) | View::TraceCounterexample(_)) => {
            return Err(unsupported("counterexample", form));
        }
    }
    Ok(writer.finish())
}

/// A serde wire label (`snake_case` or `lowercase`) of a closed enum.
fn wire_label<T: Serialize>(value: &T) -> Result<String, Failure> {
    match serde_json::to_value(value) {
        Ok(serde_json::Value::String(label)) => Ok(label),
        _ => Err(fault("a label did not serialize as a string")),
    }
}

/// The word the text form of an outcome header names a stage by (FR-865
/// "Stage words"). A label outside the table is returned unchanged, so a
/// stage added to the document before it is added here still renders.
#[ix_trace_rs::string_edge]
pub fn stage_word(label: &str) -> String {
    match label {
        "S0" => "source",
        "S1" => "syntax",
        "S2" => "forms",
        "I1" => "intake",
        "I2" => "imports",
        "S3" => "checking",
        "S4" => "packaging",
        "S5" => "contract",
        "S6a" => "execution",
        "S6b" => "proof",
        "S6c" => "model-checking",
        "S7" => "witness",
        "S8" => "replay",
        other => other,
    }
    .to_owned()
}

/// The lines of a `packaged` compile result (FR-865): what was produced and
/// where it went, from the document's `package` member.
fn packaged_result_lines(result: &serde_json::Value) -> Result<Vec<String>, Failure> {
    let package = result
        .get("package")
        .ok_or_else(|| fault("packaged result has no package member"))?;
    let bytes = package
        .get("bytes")
        .and_then(serde_json::Value::as_u64)
        .ok_or_else(|| fault("packaged result has no byte count"))?;
    let output = package.get("output").and_then(serde_json::Value::as_str);
    let handoff = package.get("handoff").and_then(serde_json::Value::as_str);
    let mut lines = vec![format!("produced: checked package ({bytes} bytes)\n")];
    if let Some(output) = output {
        lines.push(format!("written to: {output}\n"));
    }
    if let Some(handoff) = handoff {
        lines.push(format!("handoff written to: {handoff}\n"));
    }
    if output.is_none() && handoff.is_none() {
        lines.push(
            "nothing written: no --output option, output member or handoff member was given\n"
                .to_owned(),
        );
    }
    Ok(lines)
}

/// The line that says where a refused snapshot is wrong: the population,
/// object key and member the cause's `fields` name, and every member missing
/// from that object.
fn cause_fields_line(cause: &serde_json::Value) -> Option<String> {
    let fields = cause.get("fields")?.as_object()?;
    let text = |name: &str| fields.get(name).and_then(serde_json::Value::as_str);
    let mut places = Vec::new();
    if let Some(population) = text("population") {
        places.push(format!("population {population}"));
    }
    if let Some(object) = text("object") {
        places.push(format!("object {object}"));
    }
    if let Some(machine) = text("machine") {
        places.push(format!("machine {machine}"));
    }
    match (text("missing"), text("member")) {
        (Some(missing), _) => places.push(format!("missing {missing}")),
        (None, Some(member)) => places.push(format!("member {member}")),
        (None, None) => {}
    }
    (!places.is_empty()).then(|| format!("  at: {}", places.join(", ")))
}

#[ix_trace_rs::string_edge]
#[implements("FR-865-AC-2")]
fn outcome_text(
    writer: &mut Writer<'_>,
    document: &OutcomeDocument,
    view: Option<&OutcomeView<'_>>,
    sources: &RenderSources,
) -> Step {
    if let Some(view) = view {
        // `inspect_outcome` yields one locus entry per diagnostic, in order.
        if view.loci.len() != document.diagnostics().len() {
            return Err(fault("outcome loci do not align with its diagnostics"));
        }
    }
    let projection = outcome_document_projection(document)?;
    let bytes = fsl_foundation::canonical_json::encode(&projection)
        .map_err(|_| fault("outcome JSON serialization failed"))?;
    let wire: serde_json::Value =
        serde_json::from_slice(&bytes).map_err(|_| fault("outcome JSON is not valid"))?;
    let operation = wire
        .get("operation")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| fault("outcome document has no operation"))?;
    let last_stage = wire.get("last_stage").and_then(serde_json::Value::as_str);
    writer.unit(|| {
        format!(
            "{operation}: {} (exit {}){}\n",
            document.category().as_str(),
            document.category().exit_code(),
            last_stage.map_or_else(String::new, |stage| format!(
                " at stage {}",
                stage_word(stage)
            ))
        )
    })?;
    for (index, diagnostic) in document.diagnostics().iter().enumerate() {
        let region = view
            .and_then(|view| view.loci.get(index))
            .and_then(|(_, regions)| regions.first())
            .cloned()
            .or_else(|| {
                diagnostic.locus().and_then(|locus| match locus {
                    fsl_replay::OutcomeLocus::Region { source, start, end } => {
                        SourceRegion::new(source.clone(), *start, *end).ok()
                    }
                    _ => None,
                })
            });
        writer.unit(|| {
            let prefix = region.map_or_else(
                || String::from("<no-source>"),
                |region| match sources
                    .get(&region)
                    .and_then(|source| source.render(&region).map(|span| (source, span)))
                {
                    Some((source, span)) => format!(
                        "{}:{}:{}",
                        source.path(),
                        span.start.line,
                        span.start.column
                    ),
                    None => format!(
                        "{}:{}-{}",
                        source_label(region.source()),
                        region.start(),
                        region.end()
                    ),
                },
            );
            format!(
                "{prefix}: {}: {}\n",
                diagnostic.code(),
                diagnostic.message()
            )
        })?;
        if let Some(cause) = diagnostic.cause() {
            writer.unit(|| format!("  cause: {cause}\n"))?;
        }
        if let Some(label) = wire
            .get("diagnostics")
            .and_then(|items| items.get(index))
            .and_then(|item| item.get("label"))
            .and_then(serde_json::Value::as_str)
        {
            writer.unit(|| format!("  label: {label}\n"))?;
        }
        if let Some(hint) = wire
            .get("diagnostics")
            .and_then(|items| items.get(index))
            .and_then(|item| item.get("hint"))
            .and_then(serde_json::Value::as_str)
        {
            writer.unit(|| format!("  hint: {hint}\n"))?;
        }
    }
    #[cfg(feature = "filament-extraction")]
    if let Some(report) = document.native_fences() {
        for (index, fence) in report.fences.iter().enumerate() {
            writer.unit(|| {
                format!(
                    "item {index}: checked ({}){} first-line {}\n",
                    fence.category.as_str(),
                    fence
                        .clause
                        .as_deref()
                        .map_or_else(String::new, |clause| format!(" clause {clause}")),
                    fence.first_line
                )
            })?;
            if let Some(actual) = fence.actual {
                writer.unit(|| format!("  actual: {actual}\n"))?;
            }
            for diagnostic in &fence.diagnostics {
                let diagnostic_wire = serde_json::to_value(&diagnostic.diagnostic)
                    .map_err(|_| fault("native-fence diagnostic serialization failed"))?;
                let region = diagnostic
                    .original_regions
                    .first()
                    .or_else(|| diagnostic.diagnostic.locus());
                writer.unit(|| {
                    format!(
                        "{}: {}: {}\n",
                        native_fence_locus_prefix(region),
                        diagnostic.diagnostic.code(),
                        diagnostic.diagnostic.message()
                    )
                })?;
                if let Some(cause) = diagnostic.diagnostic.cause() {
                    writer.unit(|| format!("  cause: {cause}\n"))?;
                }
                if let Some(label) = diagnostic_wire
                    .get("label")
                    .and_then(serde_json::Value::as_str)
                {
                    writer.unit(|| format!("  label: {label}\n"))?;
                }
                if let Some(hint) = diagnostic_wire
                    .get("hint")
                    .and_then(serde_json::Value::as_str)
                {
                    writer.unit(|| format!("  hint: {hint}\n"))?;
                }
            }
        }
    }
    for (index, item) in document.items().iter().enumerate() {
        writer.try_unit(|| {
            let item_wire = wire
                .get("items")
                .and_then(|items| items.get(index))
                .ok_or_else(|| fault("outcome item serialization failed"))?;
            let category = item_wire
                .get("category")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| fault("outcome item has no category"))?;
            let mut line = format!(
                "item {}: {} ({category})",
                item.request_index().get(),
                wire_label(&item.result())?
            );
            if let Some(clause) = item.clause() {
                line.push_str(&format!(" clause {clause}"));
            }
            if let Some(certification) = item.certification() {
                line.push_str(&format!(" {}", wire_label(&certification)?));
            }
            line.push('\n');
            Ok(line)
        })?;
        let item_wire = wire
            .get("items")
            .and_then(|items| items.get(index))
            .ok_or_else(|| fault("outcome item serialization failed"))?;
        if let Some(cause) = item_wire.get("cause").filter(|cause| !cause.is_null()) {
            let kind = cause
                .get("kind")
                .and_then(serde_json::Value::as_str)
                .unwrap_or("cause");
            let detail = cause
                .get("code")
                .or_else(|| cause.get("reason"))
                .or_else(|| cause.get("cause"))
                .and_then(serde_json::Value::as_str);
            let rendered =
                detail.map_or_else(|| kind.to_owned(), |detail| format!("{kind} ({detail})"));
            writer.unit(|| format!("  cause: {rendered}\n"))?;
            if let Some(line) = cause_fields_line(cause) {
                writer.unit(|| format!("{line}\n"))?;
            }
        }
        for key in ["counterexample", "trace"] {
            if let Some(value) = item_wire.get(key).filter(|value| !value.is_null()) {
                if let Some(lines) = (key == "counterexample")
                    .then(|| sources.counterexample_lines(value))
                    .flatten()
                {
                    for line in lines {
                        writer.unit(|| format!("{line}\n"))?;
                    }
                    continue;
                }
                writer.unit(|| format!("  {key}: {}\n", canonical_json(value)))?;
            }
        }
        if matches!(operation, "run" | "monitor")
            && item_wire.get("result").and_then(serde_json::Value::as_str) == Some("refuted")
        {
            if let Some(line) = item_wire
                .get("member_reads")
                .and_then(serde_json::Value::as_array)
                .and_then(|members| member_reads_line(members))
            {
                writer.unit(|| format!("{line}\n"))?;
            }
            if let Some(witness) = item_wire
                .get("witness")
                .filter(|witness| !witness.is_null())
            {
                if let Some(line) =
                    witness_line(witness, sources, &writer.wire).map_err(Failure::Stop)?
                {
                    writer.unit(|| format!("{line}\n"))?;
                }
            }
        }
    }
    if let Some(result) = wire.get("result").filter(|result| !result.is_null()) {
        let kind = result
            .get("kind")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| fault("outcome result has no kind"))?;
        if kind == "replayed" {
            for line in replay_result_lines(result)? {
                writer.unit(|| line)?;
            }
            return Ok(());
        }
        if kind == "packaged" {
            for line in packaged_result_lines(result)? {
                writer.unit(|| line)?;
            }
            return Ok(());
        }
        if kind == "exported" {
            if let Some(export) = result.get("export") {
                for line in export_result_lines(export)? {
                    writer.unit(|| line)?;
                }
                return Ok(());
            }
        }
        let mut members = result
            .as_object()
            .cloned()
            .ok_or_else(|| fault("outcome result is not an object"))?;
        members.remove("kind");
        // A completed value is read from the typed document: the parsed
        // projection above holds `null` in its place.
        let completed = document.completed_value();
        let suffix = if let Some(value) = completed {
            match result_value_text::value_text(value) {
                Some(text) => format!(" {text}"),
                None => format!(" {{\"value\":{}}}", canonical_text(value)?),
            }
        } else if members.is_empty() {
            String::new()
        } else {
            format!(" {}", canonical_json(&serde_json::Value::Object(members)))
        };
        writer.unit(|| format!("result: {kind}{suffix}\n"))?;
    }
    Ok(())
}

/// The `result` member of a completed call before its value is placed.
const COMPLETED_WITHOUT_VALUE: &str = r#"{"kind":"completed","value":null}"#;

/// The canonical text of `value`, written without recursion.
fn canonical_text(value: &serde_json::Value) -> Result<String, Failure> {
    let bytes = fsl_foundation::canonical_json::encode_value(value)
        .map_err(|_| fault("outcome JSON serialization failed"))?;
    String::from_utf8(bytes).map_err(|_| fault("outcome JSON is not UTF-8"))
}

/// The canonical JSON document of `projection`, with `completed` as its
/// completed value. The value is copied, encoded and dropped without
/// recursion.
fn outcome_document_json(
    projection: &OutcomeDocumentProjection,
    completed: Option<&serde_json::Value>,
) -> Result<String, Failure> {
    let mut document =
        serde_json::to_value(projection).map_err(|_| fault("outcome JSON serialization failed"))?;
    if let (Some(value), Some(slot)) = (completed, document.pointer_mut("/result/value")) {
        *slot = fsl_foundation::node_wire::clone_node_json(value);
    }
    let text = canonical_text(&document);
    fsl_foundation::node_wire::discard_node_json(document);
    text
}

/// Project plain replay outcome data into the inspection edge's ordered JSON shape.
fn outcome_document_projection(
    document: &OutcomeDocument,
) -> Result<OutcomeDocumentProjection, Failure> {
    let items = if let Some(items) = document.generate_items_data() {
        serde_json::value::to_raw_value(items)
    } else if let Some((items, _)) = document.requirement_items() {
        serde_json::value::to_raw_value(items)
    } else {
        #[cfg(feature = "filament-extraction")]
        if let Some(items) = document.filament_fence_items_data() {
            serde_json::value::to_raw_value(items)
        } else if let Some(items) = document.native_fence_items_data() {
            serde_json::value::to_raw_value(items)
        } else {
            serde_json::value::to_raw_value(document.items())
        }
        #[cfg(not(feature = "filament-extraction"))]
        {
            serde_json::value::to_raw_value(document.items())
        }
    }
    .map_err(|_| fault("outcome JSON serialization failed"))?;
    let diagnostics = serde_json::value::to_raw_value(document.diagnostics())
        .map_err(|_| fault("outcome JSON serialization failed"))?;
    // A completed value has no depth limit and the typed serializer
    // recurses, so its writer places the value itself.
    let result = if document.completed_value().is_some() {
        serde_json::value::RawValue::from_string(String::from(COMPLETED_WITHOUT_VALUE))
    } else {
        serde_json::value::to_raw_value(&document.result_data())
    }
    .map_err(|_| fault("outcome JSON serialization failed"))?;
    let (registry, aggregate) = if let Some((_, registry)) = document.requirement_items() {
        (Some(serde_json::value::to_raw_value(registry)), None)
    } else if let Some(registry) = document.generate_registry_data() {
        (
            Some(serde_json::value::to_raw_value(registry)),
            Some(serde_json::value::to_raw_value(
                document
                    .generate_aggregate_data()
                    .ok_or_else(|| fault("generated outcome has no aggregate"))?,
            )),
        )
    } else if document.empty_lifecycle_members() {
        (
            Some(serde_json::value::to_raw_value(&[(); 0])),
            Some(serde_json::value::to_raw_value(
                &serde_json::json!({ "status": "incomplete", "gaps": [] }),
            )),
        )
    } else {
        (None, None)
    };
    let registry = registry
        .transpose()
        .map_err(|_| fault("outcome JSON serialization failed"))?;
    let aggregate = aggregate
        .transpose()
        .map_err(|_| fault("outcome JSON serialization failed"))?;
    Ok(OutcomeDocumentProjection {
        format: fsl_replay::OUTCOME_FORMAT,
        operation: document.operation(),
        last_stage: document.last_stage(),
        category: document.category().as_str(),
        items,
        diagnostics,
        artifacts: [],
        result,
        registry,
        aggregate,
    })
}

/// The projection a view embeds, its completed value written in place.
fn outcome_view_projection(
    document: &OutcomeDocument,
) -> Result<OutcomeDocumentProjection, Failure> {
    let mut projection = outcome_document_projection(document)?;
    if let Some(value) = document.completed_value() {
        // A raw value is checked and written without recursion.
        projection.result = serde_json::value::RawValue::from_string(format!(
            r#"{{"kind":"completed","value":{}}}"#,
            canonical_text(value)?
        ))
        .map_err(|_| fault("outcome JSON serialization failed"))?;
    }
    Ok(projection)
}

#[cfg(feature = "filament-extraction")]
fn native_fence_locus_prefix(locus: Option<&fsl_replay::OutcomeLocus>) -> String {
    match locus {
        Some(fsl_replay::OutcomeLocus::Located { file, span }) => {
            format!("{}:{}:{}", file, span.start.line, span.start.column)
        }
        Some(fsl_replay::OutcomeLocus::ImportedLocated { file, span, .. }) => {
            format!("{}:{}:{}", file, span.start.line, span.start.column)
        }
        Some(fsl_replay::OutcomeLocus::Region { source, start, end }) => {
            format!("{}:{}-{}", source_label(source), start, end)
        }
        Some(_) | None => String::from("<no-source>"),
    }
}

/// The `witness:` line of a refuted clause with no separating comparison:
/// each member the clause read with its observed value.
fn member_reads_line(members: &[serde_json::Value]) -> Option<String> {
    let rendered: Vec<String> = members
        .iter()
        .filter_map(|read| {
            let member = read.get("member")?.as_str()?;
            let value = read.get("value")?;
            let typed = value
                .as_object()
                .filter(|object| object.len() == 1)
                .and_then(|object| object.values().next())
                .unwrap_or(value);
            let text = typed
                .as_str()
                .map_or_else(|| canonical_json(typed), str::to_owned);
            Some(format!("self.{member} = {text}"))
        })
        .collect();
    (!rendered.is_empty()).then(|| format!("  witness: {}", rendered.join(", ")))
}

/// The witness line of a refuted item: each operand value beside the source
/// spelling of the expression that produced it. A witness without ordered
/// operands (a quantifier witness) gets no line.
fn witness_line(
    witness: &serde_json::Value,
    sources: &RenderSources,
    wire: &WireLimits<'_>,
) -> Result<Option<String>, Stop> {
    let Some(operands) = witness
        .get("operands")
        .and_then(serde_json::Value::as_array)
        .filter(|operands| !operands.is_empty())
    else {
        return Ok(None);
    };
    let mut names = witness_operand_names(witness, sources, wire)?;
    // Names are paired with values by position, so a count mismatch means the
    // map describes some other shape: no operand is named.
    if names.len() != operands.len() {
        names = Vec::new();
    }
    let rendered = operands
        .iter()
        .take(8)
        .enumerate()
        .map(|(index, value)| {
            let name = names
                .get(index)
                .and_then(Option::as_deref)
                .map_or_else(|| format!("operand {}", index + 1), str::to_owned);
            format!("{name} = {}", witness_value_text(value))
        })
        .collect::<Vec<_>>()
        .join(", ");
    let omitted = operands.len().saturating_sub(8);
    Ok(Some(if omitted == 0 {
        format!("  witness: {rendered}")
    } else {
        format!("  witness: {rendered}, ... ({omitted} more)")
    }))
}

fn witness_value_text(value: &serde_json::Value) -> String {
    if let Some(decimal) = value.get("decimal").and_then(serde_json::Value::as_str) {
        return decimal.to_owned();
    }
    value
        .get("value")
        .map_or_else(|| canonical_json(value), canonical_json)
}

/// The source spelling of each operand of the deciding comparison, in operand
/// order; `None` for an operand whose spelling is not certain. Empty when the
/// comparison's shape or the source map is unavailable.
#[ix_trace_rs::string_edge]
fn witness_operand_names(
    witness: &serde_json::Value,
    sources: &RenderSources,
    wire: &WireLimits<'_>,
) -> Result<Vec<Option<String>>, Stop> {
    let Some(source_map) = sources.source_map.as_ref() else {
        return Ok(Vec::new());
    };
    let Some(deciding) = witness.get("deciding_comparison") else {
        return Ok(Vec::new());
    };
    let Some(node_text) = deciding.get("node_id").and_then(serde_json::Value::as_str) else {
        return Ok(Vec::new());
    };
    let comparison =
        fsl_foundation::node_wire::node_key_from_text(node_text, wire.bounds, wire.storage)?;
    // The comparison's own regions bound where an operand's spelling may be
    // read from, when the map knows them.
    let bound = match (
        deciding.get("role").and_then(serde_json::Value::as_str),
        deciding.get("ordinal").and_then(serde_json::Value::as_u64),
    ) {
        (Some(role), Some(ordinal)) => {
            let role = filament_exact::Role::construct(role.to_owned(), wire.bounds, wire.storage)?;
            let origin = filament_exact::Origin::construct(role, ordinal);
            let occurrence_node = fsl_foundation::node_wire::node_key_from_view(
                comparison.view(),
                wire.bounds,
                wire.storage,
            )?;
            source_map.regions(&OccurrenceKey::new(occurrence_node, origin))
        }
        _ => None,
    };
    operand_spellings(&comparison, wire, source_map, bound, &sources.sources)
}

fn operand_spellings(
    comparison: &filament_exact::NodeKey,
    wire: &WireLimits<'_>,
    source_map: &PackageSourceMap,
    bound: Option<&[SourceRegion]>,
    sources: &[Source],
) -> Result<Vec<Option<String>>, Stop> {
    let mut path = comparison.view().path();
    let (
        Some(filament_exact::PathSegmentView::Text("expression")),
        Some(filament_exact::PathSegmentView::Text("binary")),
    ) = (path.next(), path.next())
    else {
        return Ok(Vec::new());
    };
    let mut child_count = 0;
    let mut expressions: [Option<filament_exact::NodeKeyView<'_>>; 2] = [None, None];
    let mut expression_count = 0;
    for segment in path {
        wire.bounds.poll()?;
        match segment {
            filament_exact::PathSegmentView::Text(text) if text.starts_with("filament.op.") => {
                break
            }
            filament_exact::PathSegmentView::Text(_) => {}
            filament_exact::PathSegmentView::Node(node) => {
                if matches!(
                    node.path().next(),
                    Some(filament_exact::PathSegmentView::Text("expression"))
                ) {
                    let Some(slot) = expressions.get_mut(expression_count) else {
                        return Ok(Vec::new());
                    };
                    *slot = Some(node);
                    expression_count += 1;
                }
                child_count += 1;
            }
        }
    }
    let spelling = |operand: filament_exact::NodeKeyView<'_>| -> Result<Option<String>, Stop> {
        let key =
            fsl_foundation::node_wire::node_key_from_view(operand, wire.bounds, wire.storage)?;
        Ok(source_spelling(source_map, &key, bound, sources))
    };
    match expressions {
        [Some(left), Some(right)] => Ok(alloc::vec![spelling(left)?, spelling(right)?]),
        [Some(left), None] if child_count == 2 => Ok(alloc::vec![spelling(left)?, None]),
        [None, Some(right)] if child_count == 2 => Ok(alloc::vec![None, spelling(right)?]),
        _ => Ok(Vec::new()),
    }
}

/// The one spelling every occurrence of `node` agrees on, or `None` on any
/// doubt: no occurrence, differing spellings, or a region whose source is not
/// among `sources` or whose bytes cannot be read as text. With `bound` known,
/// only occurrences inside one of its regions count.
fn source_spelling(
    source_map: &PackageSourceMap,
    node: &filament_exact::NodeKey,
    bound: Option<&[SourceRegion]>,
    sources: &[Source],
) -> Option<String> {
    let mut spelling: Option<String> = None;
    for (_, regions) in source_map.occurrences(node) {
        for region in regions {
            if let Some(bound) = bound {
                if !bound.iter().any(|outer| {
                    outer.source() == region.source()
                        && outer.start() <= region.start()
                        && region.end() <= outer.end()
                }) {
                    continue;
                }
            }
            let source = sources
                .iter()
                .find(|source| source.reference() == region.source())?;
            let start = usize::try_from(region.start()).ok()?;
            let end = usize::try_from(region.end()).ok()?;
            let text = source.text().get(start..end)?;
            let region_spelling =
                truncate_spelling(&text.split_whitespace().collect::<Vec<_>>().join(" "));
            if region_spelling.is_empty()
                || spelling.as_ref().is_some_and(|s| s != &region_spelling)
            {
                return None;
            }
            spelling = Some(region_spelling);
        }
    }
    spelling
}

/// Cap a spelling at 60 characters, marking the cut.
fn truncate_spelling(spelling: &str) -> String {
    let mut chars = spelling.chars();
    let prefix: String = chars.by_ref().take(60).collect();
    if chars.next().is_some() {
        format!("{prefix}...")
    } else {
        prefix
    }
}

/// Text lines for an export result (FR-865-AC-7): the target, the bytes
/// written and the output path, or for an incomplete export the bytes
/// written and the limit reached.
fn export_result_lines(export: &serde_json::Value) -> Result<Vec<String>, Failure> {
    let text = |value: Option<&serde_json::Value>| {
        value.and_then(serde_json::Value::as_str).map(str::to_owned)
    };
    let written = export
        .get("output")
        .and_then(|output| output.get("bytes_written"))
        .and_then(serde_json::Value::as_u64)
        .unwrap_or(0);
    if export.get("status").and_then(serde_json::Value::as_str) == Some("incomplete") {
        let setting = text(export.get("cause").and_then(|cause| cause.get("setting")))
            .ok_or_else(|| fault("an incomplete export names no setting"))?;
        let bound = export
            .get("cause")
            .and_then(|cause| cause.get("value"))
            .and_then(serde_json::Value::as_u64)
            .ok_or_else(|| fault("an incomplete export names no bound"))?;
        return Ok(vec![
            format!("bytes written: {written}\n"),
            format!("limit reached: {setting} {bound}\n"),
        ]);
    }
    let family = text(export.get("target_family"))
        .ok_or_else(|| fault("an export names no target family"))?;
    let profile = text(export.get("mapping_profile_id"))
        .ok_or_else(|| fault("an export names no profile"))?;
    let path = text(export.get("output").and_then(|output| output.get("path")))
        .unwrap_or_else(|| "none".to_owned());
    Ok(vec![
        format!("target: {family} {profile}\n"),
        format!("bytes written: {written}\n"),
        format!("output: {path}\n"),
    ])
}

/// Text lines for the replay rows, with the typed document shape checked
/// before any output is charged or written.
fn replay_result_lines(result: &serde_json::Value) -> Result<Vec<String>, Failure> {
    let rows = result
        .get("results")
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| fault("replayed result has no results"))?;
    rows.iter()
        .enumerate()
        .map(|(index, row)| {
            let member = |name: &str| {
                row.get(name)
                    .and_then(serde_json::Value::as_str)
                    .ok_or_else(|| fault("replayed result row lacks arm or settlement"))
            };
            let (arm, settlement) = (member("arm")?, member("settlement")?);
            Ok(format!("result {index}: {arm} {settlement}\n"))
        })
        .collect()
}

fn canonical_json(value: &serde_json::Value) -> String {
    // serde_json's map representation orders keys, yielding stable compact JSON.
    value.to_string()
}

// ---- JSON ---------------------------------------------------------------

#[derive(Serialize)]
struct JsonView<'a> {
    format: &'static str,
    view: JsonViewBody<'a>,
}

#[derive(Serialize)]
#[serde(tag = "kind", content = "data", rename_all = "snake_case")]
enum JsonViewBody<'a> {
    Package(PackageJson<'a>),
    Node(NodeJson<'a>),
    Outcome(OutcomeJson<'a>),
    Counterexample(CounterexampleJson<'a>),
    #[serde(rename = "counterexample")]
    TraceCounterexample(&'a crate::counterexample_view::TraceCounterexampleView<'a>),
    Trace(TraceJson<'a>),
    StateGraph(SimulationGraphJson),
    ModelCheckStateGraph(ModelCheckGraphJson<'a>),
}

#[derive(Serialize)]
struct PackageJson<'a> {
    dependencies: Vec<&'a str>,
    model_selections: Vec<&'a str>,
    exports: Vec<NodeSummary<'a>>,
    requirements: Vec<RequirementJson<'a>>,
    capability_report: &'a [filament_contract_model::CheckedCapability],
}

#[derive(Serialize)]
struct NodeJson<'a> {
    node: NodeSummary<'a>,
    occurrences: Vec<OccurrenceJson<'a>>,
    requirements: Vec<RequirementJson<'a>>,
}

#[derive(Serialize)]
struct NodeSummary<'a> {
    key: String,
    tag: serde_json::Value,
    semantic_form: &'static str,
    semantic_type: Option<String>,
    declaration: Option<Vec<&'a str>>,
    owner: Option<serde_json::Value>,
}

#[derive(Serialize)]
struct OccurrenceKeyJson<'a> {
    node: String,
    role: &'a str,
    ordinal: u64,
}

#[derive(Serialize)]
struct RequirementJson<'a> {
    occurrence: OccurrenceKeyJson<'a>,
    owner: Option<&'a str>,
    extent_roots: Vec<String>,
}

#[derive(Serialize)]
struct OccurrenceJson<'a> {
    key: OccurrenceKeyJson<'a>,
    regions: Vec<RegionJson<'a>>,
}

#[derive(Serialize)]
struct RegionJson<'a> {
    source_authority: &'a str,
    source_identity: &'a str,
    start: u64,
    end: u64,
}

#[derive(Serialize)]
struct OutcomeJson<'a> {
    document: OutcomeDocumentProjection,
    loci: Vec<LocusJson<'a>>,
}

#[derive(Serialize)]
struct OutcomeDocumentProjection {
    format: &'static str,
    operation: fsl_replay::Operation,
    last_stage: Option<fsl_replay::OutcomeStage>,
    category: &'static str,
    items: Box<serde_json::value::RawValue>,
    diagnostics: Box<serde_json::value::RawValue>,
    artifacts: [(); 0],
    result: Box<serde_json::value::RawValue>,
    #[serde(skip_serializing_if = "Option::is_none")]
    registry: Option<Box<serde_json::value::RawValue>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    aggregate: Option<Box<serde_json::value::RawValue>>,
}

#[derive(Serialize)]
struct LocusJson<'a> {
    locus: &'a Option<fsl_replay::OutcomeLocus>,
    regions: Vec<RegionJson<'a>>,
}

#[derive(Serialize)]
struct CounterexampleJson<'a> {
    function: String,
    assignments: Vec<AssignmentJson<'a>>,
    certification: Option<&'static str>,
}

#[derive(Serialize)]
struct AssignmentJson<'a> {
    parameter: &'a str,
    declaration_order: usize,
    identity: String,
    value_text: String,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum ShapeJson {
    Finite { len: u64 },
    Lasso { prefix: u64, loop_len: u64 },
}

#[derive(Serialize)]
struct TraceJson<'a> {
    shape: ShapeJson,
    positions: Vec<TracePositionJson<'a>>,
    loop_start: Option<usize>,
    deciding_position: Option<usize>,
}

#[derive(Serialize)]
struct TracePositionJson<'a> {
    position: usize,
    authority: &'a str,
    identity: &'a str,
}

#[derive(Serialize)]
struct StatsJson {
    states: usize,
    transitions: usize,
    depth: usize,
}

#[derive(Serialize)]
struct CauseJson {
    code: &'static str,
    cause: &'static str,
}

#[derive(Serialize)]
struct SettingValueJson {
    setting: &'static str,
    value: usize,
}

#[derive(Serialize)]
struct CompletionJson {
    kind: &'static str,
    stats: StatsJson,
    horizon: Option<usize>,
    limit: Option<SettingValueJson>,
    cause: Option<CauseJson>,
}

#[derive(Serialize)]
struct SimulationStateJson {
    index: usize,
    key_hex: Option<String>,
    depth: usize,
    expanded: bool,
    findings: usize,
}

#[derive(Serialize)]
struct SimulationEdgeJson {
    source: usize,
    target: usize,
    transition_hex: String,
}

#[derive(Serialize)]
struct SimulationGraphJson {
    states: Vec<SimulationStateJson>,
    transitions: Vec<SimulationEdgeJson>,
    completion: CompletionJson,
    partial: bool,
}

#[derive(Serialize)]
struct ModelCheckNodeJson {
    index: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    key_hex: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    identity_hex: Option<String>,
    depth: u64,
}

#[derive(Serialize)]
struct ModelCheckEdgeJson<'a> {
    source: usize,
    target: usize,
    operation: &'a str,
    receiver: Option<&'a str>,
    arguments: &'a [String],
}

#[derive(Serialize)]
struct ModelCheckLimitJson {
    limit: &'static str,
    value: u64,
}

#[derive(Serialize)]
struct RunEndJson {
    kind: &'static str,
    cause: Option<&'static str>,
    limit: Option<ModelCheckLimitJson>,
}

#[derive(Serialize)]
struct OpenNodeJson {
    node: usize,
    cause: &'static str,
}

#[derive(Serialize)]
struct ModelCheckGraphJson<'a> {
    nodes: Vec<ModelCheckNodeJson>,
    edges: Vec<ModelCheckEdgeJson<'a>>,
    end: RunEndJson,
    open: Vec<OpenNodeJson>,
    partial: bool,
}

fn view_json<S, T, F>(
    view: &View<'_, S, T, F>,
    encode_limit: usize,
    wire: &WireLimits<'_>,
) -> Result<String, Failure>
where
    T: filament_canonical::Encode,
{
    let body = match view {
        View::Package(package) => JsonViewBody::Package(PackageJson {
            dependencies: package
                .dependencies
                .iter()
                .map(|(id, _)| id.as_str())
                .collect(),
            model_selections: package
                .model_selections
                .iter()
                .map(|entry| entry.identity.as_str())
                .collect(),
            exports: package
                .exports
                .iter()
                .map(|node| node_summary(node, wire))
                .collect::<Result<_, _>>()?,
            requirements: package
                .requirements
                .iter()
                .map(|(key, record)| requirement_json(key, record, wire))
                .collect::<Result<_, _>>()?,
            capability_report: package.capability_report,
        }),
        View::Node(node) => JsonViewBody::Node(NodeJson {
            node: node_summary(node.node, wire)?,
            occurrences: node
                .occurrences
                .iter()
                .map(|occurrence| {
                    Ok::<_, Failure>(OccurrenceJson {
                        key: occurrence_key_json(&occurrence.key, wire)?,
                        regions: occurrence.regions.iter().map(region_json).collect(),
                    })
                })
                .collect::<Result<_, _>>()?,
            requirements: node
                .requirements
                .iter()
                .map(|(key, record)| requirement_json(key, record, wire))
                .collect::<Result<_, _>>()?,
        }),
        View::Outcome(outcome) => JsonViewBody::Outcome(OutcomeJson {
            document: outcome_view_projection(outcome.document)?,
            loci: outcome
                .loci
                .iter()
                .map(|(locus, regions)| LocusJson {
                    locus,
                    regions: regions.iter().map(region_json).collect(),
                })
                .collect(),
        }),
        View::Counterexample(counterexample) => {
            JsonViewBody::Counterexample(counterexample_json(counterexample, wire)?)
        }
        View::TraceCounterexample(counterexample) => {
            JsonViewBody::TraceCounterexample(counterexample)
        }
        View::Trace(trace) => JsonViewBody::Trace(trace_json(trace)),
        View::StateGraph(graph) => {
            JsonViewBody::StateGraph(simulation_graph_json(graph, encode_limit)?)
        }
        View::ModelCheckStateGraph(graph) => {
            JsonViewBody::ModelCheckStateGraph(model_check_graph_json(graph))
        }
    };
    serde_json::to_string(&JsonView {
        format: VIEW_FORMAT,
        view: body,
    })
    .map_err(|_| fault("typed view JSON serialization failed"))
}

fn node_text(key: &filament_exact::NodeKey, wire: &WireLimits<'_>) -> Result<String, Failure> {
    identity_text::node_text(key, wire).map_err(Failure::Stop)
}

fn node_summary<'a>(
    node: &'a fsl_semantics::check::SemanticNode,
    wire: &WireLimits<'_>,
) -> Result<NodeSummary<'a>, Failure> {
    let value = |result: Result<serde_json::Value, serde_json::Error>| {
        result.map_err(|_| fault("a node field did not serialize"))
    };
    Ok(NodeSummary {
        key: node_text(&node.key(), wire)?,
        tag: value(serde_json::to_value(node.node_tag()))?,
        semantic_form: node.semantic_form(),
        semantic_type: node
            .semantic_type()
            .map(|key| node_text(&key, wire))
            .transpose()?,
        declaration: node
            .declaration()
            .map(|path| path.iter().map(|part| part.as_str()).collect()),
        owner: node
            .owner()
            .map(|owner| value(serde_json::to_value(owner)))
            .transpose()?,
    })
}

fn occurrence_key_json<'a>(
    key: &'a OccurrenceKey,
    wire: &WireLimits<'_>,
) -> Result<OccurrenceKeyJson<'a>, Failure> {
    Ok(OccurrenceKeyJson {
        node: node_text(key.node(), wire)?,
        role: key.origin().role().as_str(),
        ordinal: key.origin().ordinal(),
    })
}

fn requirement_json<'a>(
    key: &'a OccurrenceKey,
    record: &'a fsl_semantics::check::RequirementRecord,
    wire: &WireLimits<'_>,
) -> Result<RequirementJson<'a>, Failure> {
    Ok(RequirementJson {
        occurrence: occurrence_key_json(key, wire)?,
        owner: record.owner(),
        extent_roots: record
            .extent_roots()
            .iter()
            .map(|key| node_text(key, wire))
            .collect::<Result<_, _>>()?,
    })
}

fn requirement_line(
    key: &OccurrenceKey,
    record: &fsl_semantics::check::RequirementRecord,
    wire: &WireLimits<'_>,
) -> Result<String, Failure> {
    let row = requirement_json(key, record, wire)?;
    Ok(format!(
        "Requirement {} {}/{}: owner {:?}, extent roots {:?}\n",
        row.occurrence.node,
        row.occurrence.role,
        row.occurrence.ordinal,
        row.owner,
        row.extent_roots
    ))
}

fn region_json(region: &SourceRegion) -> RegionJson<'_> {
    RegionJson {
        source_authority: region.source().authority(),
        source_identity: region.source().identity(),
        start: region.start(),
        end: region.end(),
    }
}

#[implements("FR-298-AC-4")]
fn counterexample_json<'a>(
    view: &'a CounterexampleView<'_>,
    wire: &WireLimits<'_>,
) -> Result<CounterexampleJson<'a>, Failure> {
    Ok(CounterexampleJson {
        function: view.function.render_dotted(),
        assignments: view
            .assignments
            .iter()
            .map(|assignment| {
                Ok(AssignmentJson {
                    parameter: assignment.parameter,
                    declaration_order: assignment.declaration_order,
                    identity: node_text(assignment.identity, wire)?,
                    value_text: assignment
                        .value
                        .to_value_text(wire.bounds, wire.storage)
                        .map_err(value_text_failure)?,
                })
            })
            .collect::<Result<_, Failure>>()?,
        certification: view.certification.map(Certification::as_str),
    })
}

fn trace_json<'a>(view: &'a TraceView<'_>) -> TraceJson<'a> {
    TraceJson {
        shape: match view.shape {
            fsl_eval::temporal::TemporalTrace::Finite { len } => ShapeJson::Finite { len },
            fsl_eval::temporal::TemporalTrace::Lasso { prefix, loop_len } => {
                ShapeJson::Lasso { prefix, loop_len }
            }
        },
        positions: view
            .positions
            .iter()
            .map(|position| TracePositionJson {
                position: position.position,
                authority: &position.state.authority,
                identity: &position.state.identity,
            })
            .collect(),
        loop_start: view.loop_start,
        deciding_position: view.deciding_position,
    }
}

fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        text.push(char::from(HEX[usize::from(byte >> 4)]));
        text.push(char::from(HEX[usize::from(byte & 0x0f)]));
    }
    text
}

fn completion_json(outcome: &fsl_eval::simulation::Outcome) -> CompletionJson {
    use fsl_eval::simulation::Outcome;
    let stats = |stats: &fsl_eval::simulation::Stats| StatsJson {
        states: stats.states,
        transitions: stats.transitions,
        depth: stats.depth,
    };
    let cause = |cause: &CatalogCode| CauseJson {
        code: cause.code(),
        cause: cause.cause(),
    };
    let mut json = CompletionJson {
        kind: "",
        stats: StatsJson {
            states: 0,
            transitions: 0,
            depth: 0,
        },
        horizon: None,
        limit: None,
        cause: None,
    };
    match outcome {
        Outcome::Exhaustive(counts) => {
            json.kind = "exhaustive";
            json.stats = stats(counts);
        }
        Outcome::BoundReached {
            stats: counts,
            depth,
            ..
        } => {
            json.kind = "bound_reached";
            json.stats = stats(counts);
            json.horizon = Some(*depth);
        }
        Outcome::Bounded {
            stats: counts,
            limit,
            ..
        } => {
            json.kind = "bounded";
            json.stats = stats(counts);
            let value = match limit {
                fsl_eval::simulation::Limit::States(value)
                | fsl_eval::simulation::Limit::Transitions(value) => *value,
            };
            json.limit = Some(SettingValueJson {
                setting: limit.setting().name(),
                value,
            });
        }
        Outcome::Cancelled {
            stats: counts,
            cause: why,
            ..
        } => {
            json.kind = "cancelled";
            json.stats = stats(counts);
            json.cause = Some(cause(why));
        }
        Outcome::Stopped {
            stats: counts,
            cause: why,
            ..
        } => {
            json.kind = "stopped";
            json.stats = stats(counts);
            json.cause = Some(cause(why));
        }
    }
    json
}

fn simulation_graph_json<S, T, F>(
    view: &StateGraphView<'_, S, T, F>,
    encode_limit: usize,
) -> Result<SimulationGraphJson, Failure>
where
    T: filament_canonical::Encode,
{
    let limits = filament_canonical::Limits::new(u64::try_from(encode_limit).unwrap_or(u64::MAX));
    let mut transitions = Vec::with_capacity(view.transitions.len());
    for edge in &view.transitions {
        let transition = view
            .transition_identities
            .get(edge.transition)
            .ok_or_else(|| fault("an edge has an interned transition identity"))?;
        let bytes = filament_canonical::to_vec(transition, limits)
            .map_err(|_| fault("a transition identity has no canonical encoding"))?;
        transitions.push(SimulationEdgeJson {
            source: edge.source.index(),
            target: edge.target.index(),
            transition_hex: hex_bytes(&bytes),
        });
    }
    Ok(SimulationGraphJson {
        states: view
            .states
            .iter()
            .enumerate()
            .map(|(index, state)| SimulationStateJson {
                index,
                key_hex: state.key.as_deref().map(hex_bytes),
                depth: state.depth,
                expanded: state.expanded,
                findings: state.findings.len(),
            })
            .collect(),
        transitions,
        completion: completion_json(view.outcome),
        partial: view.partial,
    })
}

fn open_cause_label(cause: fsl_replay::OpenCause) -> &'static str {
    match cause {
        fsl_replay::OpenCause::MaxDepth => "max_depth",
        fsl_replay::OpenCause::ConstraintBoundary => "constraint_boundary",
        fsl_replay::OpenCause::UndecidedSuccessor => "undecided_successor",
        fsl_replay::OpenCause::NotExpanded => "not_expanded",
    }
}

fn model_check_graph_json<'a>(view: &'a ModelCheckStateGraphView<'_>) -> ModelCheckGraphJson<'a> {
    let end = match view.end {
        fsl_replay::RunEnd::Completed => RunEndJson {
            kind: "completed",
            cause: None,
            limit: None,
        },
        fsl_replay::RunEnd::Stopped(stop) => RunEndJson {
            kind: "stopped",
            cause: Some(stop.cause.as_str()),
            limit: stop
                .setting
                .zip(stop.bound)
                .map(|(limit, value)| ModelCheckLimitJson { limit, value }),
        },
        fsl_replay::RunEnd::StoppedShared { stop } => RunEndJson {
            kind: "stopped",
            cause: Some(stop.cause.as_str()),
            limit: stop
                .setting
                .zip(stop.bound)
                .map(|(limit, value)| ModelCheckLimitJson { limit, value }),
        },
        fsl_replay::RunEnd::Incomplete(_) | fsl_replay::RunEnd::IncompleteShared { .. } => {
            RunEndJson {
                kind: "incomplete",
                cause: None,
                limit: None,
            }
        }
    };
    ModelCheckGraphJson {
        nodes: view
            .states
            .iter()
            .enumerate()
            .map(|(index, node)| ModelCheckNodeJson {
                index,
                key_hex: node.key.as_ref().map(|key| hex_bytes(key.as_bytes())),
                identity_hex: node.identity.as_ref().map(|identity| hex_bytes(identity)),
                depth: node.depth,
            })
            .collect(),
        edges: view
            .transitions
            .iter()
            .map(|edge| {
                let transition = &view.transition_identities[edge.transition];
                ModelCheckEdgeJson {
                    source: edge.source.index(),
                    target: edge.target.index(),
                    operation: transition.operation(),
                    receiver: transition.receiver(),
                    arguments: transition.arguments(),
                }
            })
            .collect(),
        end,
        open: view
            .open
            .iter()
            .map(|(node, cause)| OpenNodeJson {
                node: node.index(),
                cause: open_cause_label(*cause),
            })
            .collect(),
        partial: view.partial,
    }
}

// ---- text ---------------------------------------------------------------

fn view_text<S, T, F>(
    writer: &mut Writer<'_>,
    view: &View<'_, S, T, F>,
    sources: &RenderSources,
) -> Step
where
    S: fmt::Debug,
    T: fmt::Debug,
    F: fmt::Debug,
{
    match view {
        View::Package(package) => {
            let wire = writer.wire;
            for (identity, _) in &package.dependencies {
                writer.unit(|| format!("Dependency: {}\n", identity.as_str()))?;
            }
            for selection in package.model_selections {
                writer.unit(|| format!("Model selection: {}\n", selection.identity))?;
            }
            for node in &package.exports {
                writer.try_unit(|| {
                    Ok(format!(
                        "Export: {} {} {:?}\n",
                        node_text(&node.key(), &wire)?,
                        node.semantic_form(),
                        node.declaration()
                    ))
                })?;
            }
            for (occurrence, record) in &package.requirements {
                writer.try_unit(|| requirement_line(occurrence, record, &wire))?;
            }
            for capability in package.capability_report {
                writer.unit(|| format!("Capability: {capability:?}\n"))?;
            }
            Ok(())
        }
        View::Node(node) => {
            let wire = writer.wire;
            writer.try_unit(|| {
                Ok(format!(
                    "Node {} ({:?}, {})\n",
                    node_text(&node.node.key(), &wire)?,
                    node.node.node_tag(),
                    node.node.semantic_form()
                ))
            })?;
            writer.try_unit(|| {
                let semantic_type = node
                    .node
                    .semantic_type()
                    .map(|key| node_text(&key, &wire))
                    .transpose()?;
                Ok(format!("Semantic type: {semantic_type:?}\n"))
            })?;
            writer.unit(|| format!("Declaration: {:?}\n", node.node.declaration()))?;
            for occurrence in &node.occurrences {
                writer.try_unit(|| {
                    let key = occurrence_key_json(&occurrence.key, &wire)?;
                    Ok(format!(
                        "Occurrence: {} {}/{}\n",
                        key.node, key.role, key.ordinal
                    ))
                })?;
                for region in occurrence.regions {
                    writer.unit(|| {
                        format!(
                            "  Region: {}:{}-{}\n",
                            source_label(region.source()),
                            region.start(),
                            region.end()
                        )
                    })?;
                }
            }
            for (occurrence, record) in &node.requirements {
                writer.try_unit(|| requirement_line(occurrence, record, &wire))?;
            }
            Ok(())
        }
        View::Outcome(outcome) => outcome_text(writer, outcome.document, Some(outcome), sources),
        View::Counterexample(counterexample) => counterexample_text(writer, counterexample),
        View::TraceCounterexample(counterexample) => {
            for line in crate::counterexample_text::view_lines(
                counterexample,
                &sources.counterexample_operations,
            ) {
                writer.unit(|| format!("{line}\n"))?;
            }
            Ok(())
        }
        View::Trace(trace) => trace_text(writer, trace),
        View::StateGraph(graph) => {
            writer.unit(|| format!("State graph (partial: {})\n", graph.partial))?;
            for state in &graph.states {
                writer.unit(|| format!("State: {state:?}\n"))?;
            }
            for transition in &graph.transitions {
                writer.unit(|| format!("Transition: {transition:?}\n"))?;
            }
            writer.unit(|| format!("Completion: {}\n", completion_json(graph.outcome).kind))
        }
        View::ModelCheckStateGraph(graph) => {
            writer.unit(|| format!("State graph (partial: {})\n", graph.partial))?;
            for state in &graph.states {
                writer.unit(|| format!("State: {state:?}\n"))?;
            }
            for transition in &graph.transitions {
                writer.unit(|| format!("Transition: {transition:?}\n"))?;
            }
            writer.unit(|| format!("Open frontier: {:?}\n", graph.open))?;
            writer.unit(|| format!("Completion: {:?}\n", graph.end))
        }
    }
}

#[implements("FR-298-AC-2", "FR-298-AC-10")]
fn counterexample_text(writer: &mut Writer<'_>, view: &CounterexampleView<'_>) -> Step {
    writer.unit(|| format!("Counterexample for {}\n", view.function.render_dotted()))?;
    writer.unit(|| String::from("Parameter | Value\n"))?;
    let mut assignments = view.assignments.iter().collect::<Vec<_>>();
    assignments.sort_by_key(|assignment| assignment.declaration_order);
    let wire = writer.wire;
    for assignment in assignments {
        writer.try_unit(|| {
            // Decide the descriptor from the length first, so a large witness
            // is never materialized. A value that does not encode counts as
            // `usize::MAX`: it is a fault, never a plausible descriptor.
            let length = assignment
                .value
                .value_text_len(wire.bounds, wire.storage)
                .map_err(Failure::Stop)?;
            let value = if length == usize::MAX {
                return Err(fault(VALUE_TEXT_FAULT));
            } else if length > LARGE_VALUE_BYTES {
                format!("[value: {length} bytes]")
            } else {
                assignment
                    .value
                    .to_value_text(wire.bounds, wire.storage)
                    .map_err(value_text_failure)?
            };
            Ok(format!("{} | {}\n", assignment.parameter, value))
        })?;
    }
    if let Some(certification) = view.certification {
        writer.unit(|| format!("Certification: {}\n", certification.as_str()))?;
    }
    Ok(())
}

fn trace_text(writer: &mut Writer<'_>, view: &TraceView<'_>) -> Step {
    for position in &view.positions {
        writer.unit(|| {
            let mut markers = Vec::new();
            if view.loop_start == Some(position.position) {
                markers.push("loop start");
            }
            if view.deciding_position == Some(position.position) {
                markers.push("deciding");
            }
            let suffix = if markers.is_empty() {
                String::new()
            } else {
                format!(" [{}]", markers.join(", "))
            };
            format!("{}: {:?}{suffix}\n", position.position, position.state)
        })?;
    }
    Ok(())
}

// ---- DOT ----------------------------------------------------------------

fn trace_dot(writer: &mut Writer<'_>, view: &TraceView<'_>) -> Step {
    writer.unit(|| String::from("digraph view {\n"))?;
    for position in &view.positions {
        writer.unit(|| {
            let label = format!("{}: {:?}", position.position, position.state);
            let shape = if view.deciding_position == Some(position.position) {
                ", shape=doublecircle"
            } else {
                ""
            };
            format!(
                "  n{} [label=\"{}\"{}];\n",
                position.position,
                dot_escape(&label),
                shape
            )
        })?;
        if position.position + 1 < view.positions.len() {
            writer.unit(|| format!("  n{} -> n{};\n", position.position, position.position + 1))?;
        }
    }
    let represented = view
        .shape
        .represented()
        .and_then(|count| usize::try_from(count).ok());
    let complete = represented == Some(view.positions.len());
    if let (Some(last), Some(loop_start), true) = (view.positions.last(), view.loop_start, complete)
    {
        writer.unit(|| format!("  n{} -> n{};\n", last.position, loop_start))?;
    } else if !complete {
        writer
            .unit(|| String::from("  // truncated: later positions and the loop edge omitted\n"))?;
    }
    writer.unit(|| String::from("}\n"))
}

fn retained_graph_dot<S, T, F>(
    writer: &mut Writer<'_>,
    view: &StateGraphView<'_, S, T, F>,
    encode_limit: usize,
) -> Step
where
    T: filament_canonical::Encode,
{
    // The labels are the JSON view's identities: the state key and the
    // canonical bytes of the transition.
    let graph = simulation_graph_json(view, encode_limit)?;
    writer.unit(|| String::from("digraph view {\n"))?;
    for state in &graph.states {
        writer.unit(|| {
            format!(
                "  n{} [label=\"{} depth {} findings {}\"];\n",
                state.index,
                state.key_hex.as_deref().unwrap_or("unkeyed"),
                state.depth,
                state.findings
            )
        })?;
    }
    for edge in &graph.transitions {
        writer.unit(|| {
            format!(
                "  n{} -> n{} [label=\"{}\"];\n",
                edge.source, edge.target, edge.transition_hex
            )
        })?;
    }
    writer.unit(|| String::from("}\n"))
}

fn model_check_graph_dot(writer: &mut Writer<'_>, view: &ModelCheckStateGraphView<'_>) -> Step {
    writer.unit(|| String::from("digraph view {\n"))?;
    for (index, state) in view.states.iter().enumerate() {
        writer.unit(|| {
            format!(
                "  n{index} [label=\"{}\"];\n",
                dot_escape(&format!("{:?}", state.key))
            )
        })?;
    }
    for edge in &view.transitions {
        let transition = &view.transition_identities[edge.transition];
        writer.unit(|| {
            format!(
                "  n{} -> n{} [label=\"{}\"];\n",
                edge.source.index(),
                edge.target.index(),
                dot_escape(&format!("{:?}", transition))
            )
        })?;
    }
    writer.unit(|| String::from("}\n"))
}

fn dot_escape(value: &str) -> String {
    value
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n")
        .replace('\r', "\\r")
}

fn source_label(source: &RawSourceRef) -> String {
    format!("{}/{}", source.authority(), source.identity())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        inspect_node, inspect_package, inspect_state_graph, tests::emitted_spine_package,
        AssignmentView, InspectLimits, NodeSelector, OutcomeView, TracePositionView,
    };
    use filament_exact::{Cancel, CancelCause};
    use filament_semantic_value::catalog::Category;
    use fsl_foundation::{diagnostic::LimitKind, source::SourceIdentity, Span};
    use fsl_replay::test_support::{
        fixture_bounds, fixture_identifier, fixture_key, fixture_storage, FixtureContext,
    };
    use ix_trace_rs::trace;

    const EXPECTED_JSON: &[&str] = &[
        r#"refusal: {"format":"filament.inspect-view/v1","view":{"kind":"outcome","data":{"document":{"format":"filament-outcome/1","operation":"analyze","last_stage":null,"category":"refusal","items":[],"diagnostics":[{"cause":null,"code":"ill_typed","details":null,"locus":{"kind":"region","source":{"authority":"tests","identity":"ref-inv"},"start":4,"end":5},"message":"bad value"}],"artifacts":[],"result":null},"loci":[{"locus":{"kind":"region","source":{"authority":"tests","identity":"ref-inv"},"start":4,"end":5},"regions":[{"source_authority":"tests","source_identity":"ref-inv","start":4,"end":5}]}]}}}"#,
        r#"proved: {"format":"filament.inspect-view/v1","view":{"kind":"outcome","data":{"document":{"format":"filament-outcome/1","operation":"prove","last_stage":null,"category":"success","items":[{"request_index":0,"record":{"settled_by":"result"},"result":"proved","cause":null,"basis":{"type":"inductive","depth":0},"certification":"trusted","accounting":{"request_index":0,"settled_by":"result"},"category":"success"},{"request_index":1,"record":{"settled_by":"result"},"result":"proved","cause":null,"basis":{"type":"bounded-proof","checks":1},"certification":"certified","accounting":{"request_index":1,"settled_by":"result"},"category":"success"},{"request_index":2,"record":{"settled_by":"result"},"result":"proved","cause":null,"basis":{"type":"exhaustive"},"certification":"uncertified","accounting":{"request_index":2,"settled_by":"result"},"category":"success"},{"request_index":3,"record":{"settled_by":"result"},"result":"failed","cause":null,"accounting":{"request_index":3,"settled_by":"result"},"category":"internal-failure"}],"diagnostics":[],"artifacts":[],"result":null},"loci":[]}}}"#,
        r#"counterexample: {"format":"filament.inspect-view/v1","view":{"kind":"counterexample","data":{"function":"module.check","assignments":[{"parameter":"p","declaration_order":0,"identity":"{\"ordinal\":0,\"package\":\"fixture\",\"path\":[\"x\"]}","value_text":"{\"type\":\"boolean\",\"value\":true}"}],"certification":"trusted"}}}"#,
        r#"lasso: {"format":"filament.inspect-view/v1","view":{"kind":"trace","data":{"shape":{"kind":"lasso","prefix":2,"loop_len":2},"positions":[{"position":0,"authority":"tests","identity":"s0"},{"position":1,"authority":"tests","identity":"s1"},{"position":2,"authority":"tests","identity":"s2"},{"position":3,"authority":"tests","identity":"s3"}],"loop_start":2,"deciding_position":1}}}"#,
        r#"graph: {"format":"filament.inspect-view/v1","view":{"kind":"state_graph","data":{"states":[{"index":0,"key_hex":"30","depth":0,"expanded":true,"findings":0},{"index":1,"key_hex":"31","depth":1,"expanded":true,"findings":0},{"index":2,"key_hex":"32","depth":2,"expanded":true,"findings":0}],"transitions":[{"source":0,"target":1,"transition_hex":"227374657022"},{"source":1,"target":2,"transition_hex":"227374657022"}],"completion":{"kind":"exhaustive","stats":{"states":3,"transitions":2,"depth":2},"horizon":null,"limit":null,"cause":null},"partial":false}}}"#,
    ];

    type V<'a> = View<'a, usize, String, usize>;
    type Doc = fsl_semantics::model::observation::DocumentRef;

    fn source_under(identity: &str, path: &str, text: &str) -> Source {
        Source::read_typed(
            SourceIdentity::new("tests", identity),
            path,
            text.as_bytes(),
            text.len(),
        )
        .unwrap_or_else(|_| panic!("fixture source is admitted"))
    }

    fn snapshot(identity: &str) -> Doc {
        Doc {
            authority: String::from("tests"),
            identity: String::from(identity),
        }
    }

    fn refusal_over(region: &SourceRegion, end: u64, message: &str) -> OutcomeDocument {
        OutcomeDocument::new(fsl_replay::Operation::Analyze, None, Category::Refusal)
            .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
                None,
                "ill_typed",
                Some(fsl_replay::OutcomeLocus::Region {
                    source: region.source().clone(),
                    start: region.start(),
                    end,
                }),
                message,
            )])
    }

    fn text_of(document: &OutcomeDocument, sources: &RenderSources) -> String {
        render_outcome(
            document,
            RenderForm::Text,
            sources,
            RenderLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("diagnostic renders")
        .value()
        .as_str()
        .to_owned()
    }

    fn json_of(document: &OutcomeDocument) -> serde_json::Value {
        let rendered = render_outcome(
            document,
            RenderForm::Json,
            &RenderSources::from_sources([]),
            RenderLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("outcome JSON renders");
        serde_json::from_slice(rendered.value().bytes()).expect("outcome JSON parses")
    }

    #[cfg(feature = "filament-extraction")]
    fn native_fence(
        document: &fsl_foundation::source::SourceIdentity,
        path: &str,
        clause: &str,
        first_line: usize,
        category: Category,
        diagnostics: Vec<fsl_replay::spine::NativeFenceDiagnostic>,
        actual: Option<usize>,
    ) -> fsl_replay::spine::NativeFenceResult {
        fsl_replay::spine::NativeFenceResult {
            document: document.clone(),
            path: path.to_owned(),
            clause: Some(clause.to_owned()),
            body: fsl_foundation::source::SourceIdentity::new("docs", format!("{path}#{clause}")),
            first_line,
            category,
            diagnostics,
            actual,
        }
    }

    #[cfg(feature = "filament-extraction")]
    fn native_fence_document(fences: Vec<fsl_replay::spine::NativeFenceResult>) -> OutcomeDocument {
        OutcomeDocument::from_native_fences(&fsl_replay::spine::NativeFenceReport { fences })
    }

    #[cfg(feature = "filament-extraction")]
    fn broken_fence() -> fsl_replay::spine::NativeFenceResult {
        use fsl_foundation::source::{SourceIdentity, SourceLabel};
        use fsl_replay::spine::{NativeFenceDiagnostic, NativeFenceUnit};

        let document = SourceIdentity::new("docs", "spec.md");
        let body = SourceIdentity::new("docs", "spec.md#Broken");
        let unit = NativeFenceUnit {
            document: document.clone(),
            path: String::from("spec.md"),
            clause: Some(String::from("Broken")),
            body: body.clone(),
        };
        let diagnostic = NativeFenceDiagnostic {
            unit,
            diagnostic: fsl_replay::OutcomeDiagnostic::new(
                Some("type-mismatch"),
                "ill_typed",
                Some(fsl_replay::OutcomeLocus::Region {
                    source: fsl_foundation::source::provenance::RawSourceRef::new(
                        "docs",
                        "spec.md#Broken",
                    )
                    .expect("valid test source identity"),
                    start: 0,
                    end: 1,
                }),
                "payload has the wrong type",
            )
            .with_source_label(Some(SourceLabel::Identity)),
            original_regions: vec![fsl_replay::OutcomeLocus::Located {
                file: String::from("spec.md"),
                span: fsl_foundation::LocatedSpan {
                    start: fsl_foundation::Position {
                        byte: 64,
                        line: 7,
                        column: 9,
                    },
                    end: fsl_foundation::Position {
                        byte: 65,
                        line: 7,
                        column: 10,
                    },
                },
            }],
        };
        native_fence(
            &document,
            "spec.md",
            "Broken",
            12,
            Category::Refusal,
            vec![diagnostic],
            None,
        )
    }

    fn render_default<S, T, F>(view: &View<'_, S, T, F>, form: RenderForm) -> Rendered
    where
        S: fmt::Debug,
        T: fmt::Debug + filament_canonical::Encode,
        F: fmt::Debug,
    {
        render_view(
            view,
            form,
            &RenderSources::from_sources([]),
            RenderLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("view renders")
        .into_value()
    }

    fn trace_view<'a>(
        states: &'a [Doc],
        shape: fsl_eval::temporal::TemporalTrace,
        loop_start: Option<usize>,
        deciding_position: Option<usize>,
    ) -> V<'a> {
        View::Trace(TraceView {
            shape,
            positions: states
                .iter()
                .enumerate()
                .map(|(position, state)| TracePositionView { position, state })
                .collect(),
            loop_start,
            deciding_position,
        })
    }

    fn lasso(states: &[Doc]) -> V<'_> {
        trace_view(
            states,
            fsl_eval::temporal::TemporalTrace::Lasso {
                prefix: 2,
                loop_len: 2,
            },
            Some(2),
            Some(1),
        )
    }

    fn four_states() -> [Doc; 4] {
        [
            snapshot("s0"),
            snapshot("s1"),
            snapshot("s2"),
            snapshot("s3"),
        ]
    }

    /// A chain `0 -> 1 -> ... -> n - 1`.
    struct Chain(usize);

    impl fsl_eval::simulation::TransitionSystem for Chain {
        type State = usize;
        type TransitionId = String;
        type Key = usize;
        type Finding = usize;

        type InitialError = std::convert::Infallible;

        fn initial_iter(
            &self,
        ) -> impl fsl_eval::simulation::InitialStream<Self::State, Self::InitialError> + '_
        {
            fsl_eval::simulation::Plain(std::iter::once(Ok(0)))
        }
        fn key(&self, state: &usize) -> usize {
            *state
        }
        fn successors(
            &self,
            state: &usize,
            _ctx: &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<
            fsl_eval::simulation::Expansion<String, usize, usize>,
            fsl_eval::simulation::ExpansionFailure,
        > {
            let successors = if state + 1 < self.0 {
                vec![(String::from("step"), state + 1)]
            } else {
                Vec::new()
            };
            Ok(fsl_eval::simulation::Expansion {
                successors,
                findings: Vec::new(),
            })
        }
    }

    impl fsl_analyze::model_check::RetainedTransitionSystem for Chain {
        type Reconstruction = usize;

        fn reconstruction(
            &self,
            state: &usize,
            _ctx: &fsl_eval::context::EvalContext<'_>,
        ) -> Result<usize, fsl_engine_kernel::model_check::graph::ReconstructionError> {
            Ok(*state)
        }

        fn restore(
            &self,
            reconstruction: &usize,
            _ctx: &fsl_eval::context::EvalContext<'_>,
        ) -> Result<usize, fsl_analyze::model_check::StateRebuildError> {
            Ok(*reconstruction)
        }
    }

    fn explore_chain(
        states: usize,
    ) -> fsl_analyze::model_check::GraphExploration<usize, String, usize, usize> {
        let bounds = fsl_replay_spine::route::test_bounds();
        let mut ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        fsl_analyze::model_check::retain(
            &Chain(states),
            fsl_eval::simulation::ExplorationLimits::default(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            None,
            || false,
            &mut ctx,
        )
        .expect("a chain has canonical identities")
    }

    fn all_entries() -> InspectLimits {
        InspectLimits {
            max_view_entries: 1_000_000,
        }
    }

    fn graph_view(
        exploration: &fsl_analyze::model_check::GraphExploration<usize, String, usize, usize>,
    ) -> V<'_> {
        inspect_state_graph(Some(exploration), all_entries(), &Cancel::new())
            .expect("the retained graph is inspectable")
            .into_value()
    }

    /// FR-297-AC-4: the typed view is exactly the retained simulation graph.
    #[trace("TC-782", "FR-297-AC-4")]
    #[test]
    fn state_graph_view_preserves_retained_states_and_transitions() {
        let exploration = explore_chain(3);
        let view = graph_view(&exploration);
        let View::StateGraph(view) = view else {
            panic!("a retained simulation graph gives a state-graph view");
        };
        assert_eq!(
            view.states
                .iter()
                .map(|state| state.key.clone())
                .collect::<Vec<_>>(),
            [
                Some(b"0".to_vec()),
                Some(b"1".to_vec()),
                Some(b"2".to_vec())
            ]
        );
        assert_eq!(
            view.states
                .iter()
                .map(|state| state.depth)
                .collect::<Vec<_>>(),
            [0, 1, 2]
        );
        assert_eq!(view.transitions.len(), 2);
        assert_eq!(
            view.transitions
                .iter()
                .map(|edge| (edge.source.index(), edge.target.index()))
                .collect::<Vec<_>>(),
            [(0, 1), (1, 2)]
        );
        assert!(view
            .transitions
            .iter()
            .all(|edge| view.transition_identities[edge.transition] == "step"));
        assert!(!view.partial);
    }

    fn proved_document() -> OutcomeDocument {
        use fsl_replay::{OutcomeItem, RequestIndex, TerminalRecord};
        let backend = || fsl_foundation::backend::BackendId::new("plugin");
        let item = |mut record: TerminalRecord| OutcomeItem::from_terminal(&mut record);
        OutcomeDocument::new(fsl_replay::Operation::Prove, None, Category::Success).with_items(
            vec![
                item(TerminalRecord::proved_by_provider(
                    RequestIndex::new(0),
                    backend(),
                    fsl_replay::Certification::Trusted,
                )),
                item(TerminalRecord::proved(RequestIndex::new(1), backend(), 1)),
                item(TerminalRecord::exhaustive(RequestIndex::new(2), backend())),
                item(TerminalRecord::failed(RequestIndex::new(3), backend())),
            ],
        )
    }

    #[trace("TC-783", "FR-298-AC-1", "FR-298-AC-6")]
    #[test]
    fn diagnostic_text_resolves_path_and_scalar_column_or_falls_back_to_the_reference() {
        let text_source = "a\r\néx\r\n";
        let input = source_under("ref-inv", "src/inv.fsl", text_source);
        let region = input
            .region(Span { start: 5, end: 6 })
            .expect("region starts after multibyte scalar");
        let document = refusal_over(&region, region.end(), "bad value");
        // CRLF advances one line, and the multibyte `é` occupies one scalar
        // column rather than two bytes.
        assert_eq!(
            text_of(&document, &RenderSources::from_sources([input.clone()])),
            "analyze: refusal (exit 20)\nsrc/inv.fsl:2:2: ill_typed: bad value\n"
        );

        let json = render_outcome(
            &document,
            RenderForm::Json,
            &RenderSources::from_sources([input.clone()]),
            RenderLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("JSON outcome renders");
        let json: serde_json::Value =
            serde_json::from_slice(json.value().bytes()).expect("outcome is JSON");
        assert_eq!(json["diagnostics"][0]["locus"]["start"], 5);
        assert_eq!(json["diagnostics"][0]["locus"]["end"], 6);
        assert!(json["diagnostics"][0]["locus"]["line"].is_null());
        assert!(json["diagnostics"][0]["locus"]["column"].is_null());

        let fallback_label = format!(
            "{}:{}-{}: ill_typed:",
            source_label(region.source()),
            region.start(),
            region.end()
        );
        let unrelated =
            RenderSources::from_sources([source_under("ref-other", "src/other.fsl", "zzz\n")]);
        for sources in [RenderSources::from_sources([]), unrelated] {
            let text = text_of(&document, &sources);
            assert!(text.contains(&fallback_label), "{text}");
            assert!(!text.contains("src/"), "{text}");
        }

        // The region's end exactly one byte past the source: unresolved.
        let past_end_by_one = u64::try_from(text_source.len()).unwrap() + 1;
        let past_end = refusal_over(&region, past_end_by_one, "bad range");
        let text = text_of(&past_end, &RenderSources::from_sources([input.clone()]));
        assert_eq!(
            text,
            format!(
                "analyze: refusal (exit 20)\n{}:{}-{past_end_by_one}: ill_typed: bad range\n",
                source_label(region.source()),
                region.start(),
            )
        );
        // The region's end exactly at the source's length still resolves.
        let at_end = refusal_over(&region, u64::try_from(text_source.len()).unwrap(), "edge");
        assert!(text_of(&at_end, &RenderSources::from_sources([input]))
            .contains("src/inv.fsl:2:2: ill_typed: edge"));
    }

    #[trace("TC-783", "FR-298-AC-11")]
    #[test]
    fn render_sources_hold_each_source_under_its_own_reference_and_keep_the_first() {
        let first = source_under("ref-a", "a.fsl", "alpha\n");
        let second = source_under("ref-b", "b.fsl", "beta\n");
        let region_a = first.region(Span { start: 0, end: 1 }).unwrap();
        let region_b = second.region(Span { start: 0, end: 1 }).unwrap();
        let sources = RenderSources::from_sources([first, second]);
        assert_eq!(
            text_of(&refusal_over(&region_a, 1, "m"), &sources),
            "analyze: refusal (exit 20)\na.fsl:1:1: ill_typed: m\n"
        );
        assert_eq!(
            text_of(&refusal_over(&region_b, 1, "m"), &sources),
            "analyze: refusal (exit 20)\nb.fsl:1:1: ill_typed: m\n"
        );

        let under_a = source_under("ref-same", "a.fsl", "same\n");
        let under_b = source_under("ref-same", "b.fsl", "same\n");
        let region = under_a.region(Span { start: 0, end: 1 }).unwrap();
        let sources = RenderSources::from_sources([under_a, under_b]);
        assert_eq!(
            text_of(&refusal_over(&region, 1, "m"), &sources),
            "analyze: refusal (exit 20)\na.fsl:1:1: ill_typed: m\n"
        );
    }

    #[trace("TC-783", "FR-298-AC-4")]
    #[test]
    fn outcome_json_is_the_existing_authoritative_document_bytes() {
        let document =
            OutcomeDocument::new(fsl_replay::Operation::Analyze, None, Category::Success);
        let rendered = render_outcome(
            &document,
            RenderForm::Json,
            &RenderSources::from_sources([]),
            RenderLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("outcome JSON renders");
        assert_eq!(
            rendered.value().bytes(),
            br#"{"artifacts":[],"category":"success","diagnostics":[],"format":"filament-outcome/1","items":[],"last_stage":null,"operation":"analyze","result":null}"#
        );
    }

    /// FR-298-AC-4 by variation: the same outcome rendered as text under two
    /// source sets reads differently (the path label changes), while its JSON
    /// is the same bytes both times and the document's own.
    #[trace("TC-783", "FR-298-AC-4")]
    #[test]
    fn outcome_json_does_not_change_when_the_text_rendering_does() {
        let under_a = source_under("ref-same", "a.fsl", "same\n");
        let under_b = source_under("ref-same", "b.fsl", "same\n");
        let region = under_a.region(Span { start: 0, end: 1 }).unwrap();
        let document = refusal_over(&region, 1, "m");
        let with_a = RenderSources::from_sources([under_a]);
        let with_b = RenderSources::from_sources([under_b]);
        assert_ne!(text_of(&document, &with_a), text_of(&document, &with_b));
        let json = |sources: &RenderSources| {
            render_outcome(
                &document,
                RenderForm::Json,
                sources,
                RenderLimits::default(),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("outcome JSON renders")
            .value()
            .bytes()
            .to_vec()
        };
        assert_eq!(json(&with_a), json(&with_b));
        let wire: serde_json::Value =
            serde_json::from_slice(&json(&with_a)).expect("outcome projection is JSON");
        assert_eq!(wire["format"], "filament-outcome/1");
        assert_eq!(wire["operation"], "analyze");
        assert_eq!(wire["category"], "refusal");
        assert_eq!(wire["diagnostics"][0]["message"], "m");
    }

    /// The JSON of every AC-1 to AC-3 outcome and view is pinned to exact
    /// bytes. Text and DOT are rendered from the same values first, so a JSON
    /// that began to depend on either renderer (or on `Debug` text) would
    /// change these bytes.
    #[trace("TC-783", "FR-298-AC-4")]
    #[test]
    fn json_bytes_of_every_outcome_and_view_are_pinned_independent_of_text_and_dot() {
        let input = source_under("ref-inv", "src/inv.fsl", "a\néx\n");
        let region = input.region(Span { start: 4, end: 5 }).unwrap();
        let refusal = refusal_over(&region, region.end(), "bad value");
        let proved = proved_document();
        let function = fsl_replay::QualifiedName::new(vec![
            fixture_identifier("module"),
            fixture_identifier("check"),
        ])
        .unwrap();
        let node = fixture_key(
            "fixture",
            vec![filament_exact::PathSegment::Text(String::from("x"))],
            0,
        );
        let value = fsl_replay::WitnessValue::Boolean(true);
        let states = four_states();
        let exploration = explore_chain(3);
        let views: Vec<(&str, V<'_>)> = vec![
            (
                "refusal",
                View::Outcome(OutcomeView {
                    document: &refusal,
                    loci: vec![(
                        refusal.diagnostics()[0].locus().cloned(),
                        vec![region.clone()],
                    )],
                }),
            ),
            (
                "proved",
                View::Outcome(OutcomeView {
                    document: &proved,
                    loci: Vec::new(),
                }),
            ),
            (
                "counterexample",
                View::Counterexample(CounterexampleView {
                    function: &function,
                    assignments: vec![AssignmentView {
                        parameter: "p",
                        declaration_order: 0,
                        identity: &node,
                        value: &value,
                    }],
                    certification: Some(fsl_replay::Certification::Trusted),
                }),
            ),
            ("lasso", lasso(&states)),
            ("graph", graph_view(&exploration)),
        ];
        let mut json = Vec::new();
        for (name, view) in &views {
            let before = render_default(view, RenderForm::Json);
            // Render the display forms between the two JSON renders.
            let text = render_default(view, RenderForm::Text);
            assert!(!text.as_str().is_empty());
            if *name == "counterexample" {
                assert!(text
                    .as_str()
                    .starts_with("Counterexample for module.check\n"));
            }
            if matches!(view, View::Trace(_) | View::StateGraph(_)) {
                assert!(!render_default(view, RenderForm::Dot).as_str().is_empty());
            }
            let after = render_default(view, RenderForm::Json);
            assert_eq!(before, after, "{name}");
            json.push(format!("{name}: {}", before.as_str()));
        }
        let expected = EXPECTED_JSON;
        assert_eq!(json.len(), expected.len());
        for (actual, expected) in json.iter().zip(expected) {
            assert_eq!(actual, expected);
        }
    }

    #[trace("TC-783", "FR-298-AC-2", "FR-298-AC-4")]
    #[test]
    fn certification_reads_the_same_in_json_and_text() {
        let function = fsl_replay::QualifiedName::new(vec![fixture_identifier("check")]).unwrap();
        let view: V<'_> = View::Counterexample(CounterexampleView {
            function: &function,
            assignments: Vec::new(),
            certification: Some(fsl_replay::Certification::Uncertified),
        });
        assert!(render_default(&view, RenderForm::Json)
            .as_str()
            .contains(r#""certification":"uncertified""#));
        assert!(render_default(&view, RenderForm::Text)
            .as_str()
            .contains("Certification: uncertified\n"));
    }

    #[trace("TC-783", "FR-298-AC-3", "FR-298-AC-5")]
    #[test]
    fn dot_refuses_package_node_outcome_and_counterexample_views_but_text_and_json_render() {
        let (package, emission) = emitted_spine_package();
        let package_view = inspect_package(
            &package,
            &emission,
            InspectLimits::default(),
            &Cancel::new(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the package is inspectable")
        .into_value();
        let seven = package
            .checker_record()
            .semantic_graph()
            .nodes()
            .find(|node| {
                node.declaration()
                    .is_some_and(|name| name.last().is_some_and(|part| part.as_str() == "seven"))
            })
            .expect("fixture declares seven")
            .key();
        let node_view = inspect_node(
            &package,
            &emission,
            &NodeSelector::Node(seven),
            InspectLimits::default(),
            &Cancel::new(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the node is inspectable")
        .into_value();
        let document =
            OutcomeDocument::new(fsl_replay::Operation::Analyze, None, Category::Success);
        let function = fsl_replay::QualifiedName::new(vec![fixture_identifier("check")]).unwrap();
        let outcome_view: View<'_> = View::Outcome(OutcomeView {
            document: &document,
            loci: Vec::new(),
        });
        let counterexample_view: View<'_> = View::Counterexample(CounterexampleView {
            function: &function,
            assignments: Vec::new(),
            certification: None,
        });
        for (view, kind) in [
            (&package_view, "package"),
            (&node_view, "node"),
            (&outcome_view, "outcome"),
            (&counterexample_view, "counterexample"),
        ] {
            let result = render_view(
                view,
                RenderForm::Dot,
                &RenderSources::from_sources([]),
                RenderLimits::default(),
                fixture_bounds(),
                fixture_storage(),
            );
            let Err(Failure::Stage(failure)) = result else {
                panic!("DOT for {kind} is refused with no bytes");
            };
            assert_eq!(failure.category(), Category::Refusal);
            assert_eq!(failure.category().exit_code(), 20);
            let StageFailure::Refused(cause) = failure else {
                panic!("DOT for {kind} is a typed refusal");
            };
            assert_eq!(
                cause,
                RenderCause::UnsupportedForm {
                    view: kind,
                    form: "dot",
                }
            );
            let code = cause.catalog_code();
            assert_eq!(
                code,
                CatalogCode::new("invalid_render_context", "unsupported-render-form")
            );
            let fields = cause.catalog_fields().expect("the cause carries payload");
            assert_eq!(fields["view"], kind);
            assert_eq!(fields["form"], "dot");
            for form in [RenderForm::Text, RenderForm::Json] {
                let rendered = render_view(
                    view,
                    form,
                    &RenderSources::from_sources([]),
                    RenderLimits::default(),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("text and JSON are not refused");
                assert!(!rendered.value().as_str().is_empty());
            }
        }
        // The package JSON is explicit: a formatted `Debug` string appears nowhere.
        let json = render_default(&package_view, RenderForm::Json);
        let parsed: serde_json::Value = serde_json::from_str(json.as_str()).unwrap();
        assert_eq!(parsed["format"], VIEW_FORMAT);
        assert_eq!(parsed["view"]["kind"], "package");
        assert!(parsed["view"]["data"]["model_selections"].is_array());
        assert!(parsed["view"]["data"]["capability_report"].is_array());
        assert!(!json.as_str().contains("RequirementRecord"));
        assert!(!json.as_str().contains("OccurrenceKey"));
        let node_json = render_default(&node_view, RenderForm::Json);
        assert!(!node_json.as_str().contains("OccurrenceKey"));
        assert!(!node_json.as_str().contains("Application"));
    }

    #[trace("TC-783", "FR-298-AC-3", "FR-298-AC-10")]
    #[test]
    fn state_graph_dot_has_one_node_per_state_and_one_edge_per_transition() {
        let exploration = explore_chain(4);
        let view = graph_view(&exploration);
        let first = render_default(&view, RenderForm::Dot);
        let text = first.as_str();
        assert_eq!(text.matches(" -> ").count(), 3);
        assert_eq!(
            text.matches(" [label=").count() - text.matches(" -> ").count(),
            4
        );
        assert!(text.contains("n0 -> n1") && text.contains("n2 -> n3"));
        assert_eq!(first, render_default(&view, RenderForm::Dot));
    }

    #[trace("TC-783", "FR-298-AC-10")]
    #[test]
    fn state_graph_text_names_completion_without_debug_formatting() {
        let exploration = explore_chain(3);
        let view = graph_view(&exploration);
        let rendered = render_default(&view, RenderForm::Text);
        let completion = rendered
            .as_str()
            .lines()
            .find(|line| line.starts_with("Completion:"))
            .expect("text rendering has a completion line");
        assert_eq!(completion, "Completion: exhaustive");
        assert!(!completion.contains('{'));
        assert!(!completion.contains("Exhaustive"));
    }

    #[trace("TC-783", "FR-298-AC-7", "FR-298-AC-10")]
    #[test]
    fn trace_dot_has_exact_lasso_edges_and_marks_the_deciding_position() {
        let states = four_states();
        let output = render_default(&lasso(&states), RenderForm::Dot);
        let text = output.as_str();
        assert_eq!(text.matches(" [label=").count(), 4);
        assert_eq!(text.matches(" -> ").count(), 4);
        for edge in ["n0 -> n1;", "n1 -> n2;", "n2 -> n3;", "n3 -> n2;"] {
            assert!(text.contains(edge), "{text}");
        }
        assert!(text.contains("n1 [label=\"1:") && text.contains("shape=doublecircle"));
        assert_eq!(text.matches("doublecircle").count(), 1);
        assert_eq!(output, render_default(&lasso(&states), RenderForm::Dot));

        let finite = trace_view(
            &states[..3],
            fsl_eval::temporal::TemporalTrace::Finite { len: 3 },
            None,
            None,
        );
        let output = render_default(&finite, RenderForm::Dot);
        assert_eq!(output.as_str().matches(" -> ").count(), 2);
        assert!(!output.as_str().contains("n2 ->"));
    }

    #[trace("TC-783", "FR-298-AC-2", "FR-298-AC-10")]
    #[test]
    fn trace_text_marks_loop_and_deciding_positions_in_order() {
        let states = [snapshot("s0"), snapshot("s1"), snapshot("s2")];
        let view = trace_view(
            &states,
            fsl_eval::temporal::TemporalTrace::Lasso {
                prefix: 1,
                loop_len: 2,
            },
            Some(1),
            Some(2),
        );
        let rendered = render_default(&view, RenderForm::Text);
        let lines: Vec<&str> = rendered.as_str().lines().collect();
        assert_eq!(lines.len(), 3);
        assert!(lines[0].starts_with("0: ") && !lines[0].contains('['));
        assert!(lines[1].starts_with("1: ") && lines[1].contains("[loop start]"));
        assert!(lines[2].starts_with("2: ") && lines[2].contains("[deciding]"));
        assert_eq!(rendered, render_default(&view, RenderForm::Text));
    }

    #[trace("TC-783", "FR-298-AC-2", "FR-298-AC-10")]
    #[test]
    fn counterexample_text_uses_parameter_declaration_order_and_bounds_bulk_values() {
        let function = fsl_replay::QualifiedName::new(vec![
            fixture_identifier("module"),
            fixture_identifier("check"),
        ])
        .unwrap();
        let node = |name: &str| {
            fixture_key(
                "fixture",
                vec![filament_exact::PathSegment::Text(String::from(name))],
                0,
            )
        };
        let (first, second) = (node("first"), node("second"));
        let big = fsl_replay::WitnessValue::Text("x".repeat(1_048_576));
        let small = fsl_replay::WitnessValue::Boolean(true);
        // Supplied in reverse of declaration order.
        let view: V<'_> = View::Counterexample(CounterexampleView {
            function: &function,
            assignments: vec![
                AssignmentView {
                    parameter: "second",
                    declaration_order: 1,
                    identity: &second,
                    value: &small,
                },
                AssignmentView {
                    parameter: "first",
                    declaration_order: 0,
                    identity: &first,
                    value: &big,
                },
            ],
            certification: Some(fsl_replay::Certification::Trusted),
        });
        let rendered = render_default(&view, RenderForm::Text);
        let text = rendered.as_str();
        assert!(text.find("first | [value: ").unwrap() < text.find("second | ").unwrap());
        assert!(text.contains("Certification: trusted"));
        assert!(text.len() < 1_024);
        assert_eq!(rendered, render_default(&view, RenderForm::Text));
    }

    fn two_node_model_check_graph() -> (
        Vec<fsl_analyze::model_check::GraphNode>,
        std::collections::BTreeMap<
            fsl_analyze::model_check::StateGraphNodeIndex,
            fsl_replay::OpenCause,
        >,
        fsl_replay::RunEnd,
    ) {
        let node = |key: &[u8], depth| fsl_analyze::model_check::GraphNode {
            key: Some(fsl_eval::simulation::StateKey::from_canonical_bytes(
                key.to_vec(),
            )),
            identity: None,
            depth,
            labels: Vec::new(),
        };
        (
            vec![node(b"{\"a\":1}", 0), node(b"{\"a\":2}", 1)],
            std::collections::BTreeMap::new(),
            fsl_replay::RunEnd::Stopped(
                fsl_replay::ModelCheckLimit::MaxStates.stop_record(2, None),
            ),
        )
    }

    // A `StateGraphNodeIndex` is only minted by the explorer, so these graphs carry
    // nodes and a stopped end but no edges or open frontier.
    #[trace("TC-783", "FR-298-AC-3", "FR-298-AC-10")]
    #[test]
    fn model_check_graph_json_and_dot_list_each_retained_node() {
        let (nodes, open, end) = two_node_model_check_graph();
        let view: V<'_> = View::ModelCheckStateGraph(ModelCheckStateGraphView {
            states: nodes.iter().collect(),
            transitions: Vec::new(),
            transition_identities: &[],
            open: &open,
            end: &end,
            partial: true,
        });
        let json = render_default(&view, RenderForm::Json);
        let parsed: serde_json::Value = serde_json::from_str(json.as_str()).unwrap();
        assert_eq!(parsed["view"]["kind"], "model_check_state_graph");
        let data = &parsed["view"]["data"];
        assert_eq!(data["nodes"].as_array().unwrap().len(), 2);
        assert_eq!(data["nodes"][1]["index"], 1);
        assert_eq!(data["nodes"][1]["depth"], 1);
        assert_eq!(data["nodes"][0]["key_hex"], hex_bytes(b"{\"a\":1}"));
        assert!(data["nodes"][0].get("identity_hex").is_none());
        assert_eq!(data["edges"].as_array().unwrap().len(), 0);
        assert_eq!(data["end"]["kind"], "stopped");
        assert_eq!(data["end"]["limit"]["value"], 2);
        assert_eq!(data["partial"], true);
        assert_eq!(json, render_default(&view, RenderForm::Json));

        let dot = render_default(&view, RenderForm::Dot);
        let text = dot.as_str();
        assert!(text.starts_with("digraph view {\n") && text.ends_with("}\n"));
        assert_eq!(text.matches(" [label=").count(), 2);
        assert!(text.contains("  n0 [label=") && text.contains("  n1 [label="));
        assert!(!text.contains(" -> "));
        assert_eq!(dot, render_default(&view, RenderForm::Dot));
    }

    #[trace("FR-126-AC-32", "TC-3244")]
    #[test]
    fn model_check_graph_fingerprint_json_labels_identity_without_a_canonical_key() {
        let (mut nodes, open, end) = two_node_model_check_graph();
        nodes[0].key = None;
        nodes[0].identity = Some(vec![0x01, 0xab]);
        let view: V<'_> = View::ModelCheckStateGraph(ModelCheckStateGraphView {
            states: nodes.iter().collect(),
            transitions: Vec::new(),
            transition_identities: &[],
            open: &open,
            end: &end,
            partial: true,
        });
        let json = render_default(&view, RenderForm::Json);
        let parsed: serde_json::Value = serde_json::from_str(json.as_str()).unwrap();
        let node = &parsed["view"]["data"]["nodes"][0];
        assert!(node.get("key_hex").is_none());
        assert_eq!(node["identity_hex"], "01ab");
    }

    #[trace("TC-783", "FR-298-AC-1", "FR-298-AC-6")]
    #[test]
    fn outcome_view_text_takes_its_region_from_the_aligned_locus_entry() {
        let input = source_under("ref-inv", "src/inv.fsl", "ab\ncd\n");
        let region = input.region(Span { start: 4, end: 5 }).unwrap();
        // The diagnostic's own locus is an occurrence; only the locus entry
        // carries the resolved region.
        let locus = fsl_replay::OutcomeLocus::Occurrence {
            occurrence: String::from("occ"),
        };
        let document =
            OutcomeDocument::new(fsl_replay::Operation::Analyze, None, Category::Refusal)
                .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
                    None,
                    "ill_typed",
                    Some(locus.clone()),
                    "bad",
                )]);
        let sources = RenderSources::from_sources([input]);
        let aligned: V<'_> = View::Outcome(OutcomeView {
            document: &document,
            loci: vec![(Some(locus.clone()), vec![region])],
        });
        let rendered = render_view(
            &aligned,
            RenderForm::Text,
            &sources,
            RenderLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("an aligned outcome view renders");
        assert_eq!(
            rendered.value().as_str(),
            "analyze: refusal (exit 20)\nsrc/inv.fsl:2:2: ill_typed: bad\n"
        );

        let misaligned: V<'_> = View::Outcome(OutcomeView {
            document: &document,
            loci: Vec::new(),
        });
        let failure = render_view(
            &misaligned,
            RenderForm::Text,
            &sources,
            RenderLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect_err("loci that do not align with the diagnostics are a fault");
        assert!(matches!(failure, Failure::Stage(StageFailure::Fault(_))));
    }

    #[trace("TC-783", "FR-298-AC-2", "FR-290-AC-4", "FR-1052-AC-18")]
    #[test]
    fn proved_item_text_shows_its_certification_beside_the_verdict_even_with_diagnostics() {
        let text = text_of(&proved_document(), &RenderSources::from_sources([]));
        assert!(
            text.contains("item 0: proved (success) trusted\n"),
            "{text}"
        );
        assert!(
            text.contains("item 1: proved (success) certified\n"),
            "{text}"
        );
        assert!(
            text.contains("item 2: proved (success) uncertified\n"),
            "{text}"
        );
        assert!(
            text.contains("item 3: failed (internal-failure)\n"),
            "{text}"
        );

        let with_diagnostic =
            proved_document().with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
                None,
                "ill_typed",
                None,
                "bad",
            )]);
        let text = text_of(&with_diagnostic, &RenderSources::from_sources([]));
        assert!(
            text.starts_with("prove: success (exit 0)\n<no-source>: ill_typed: bad\n"),
            "{text}"
        );
        assert!(
            text.contains("item 0: proved (success) trusted\n"),
            "{text}"
        );
    }

    #[trace("TC-783", "FR-298-AC-8")]
    #[test]
    fn output_bytes_bound_is_inclusive_and_refusal_returns_no_bytes_after_the_last_fitting_unit() {
        let states = four_states();
        let view = lasso(&states);
        let full = render_default(&view, RenderForm::Dot);
        let sources = RenderSources::from_sources([]);
        let exact = render_view(
            &view,
            RenderForm::Dot,
            &sources,
            RenderLimits {
                output_bytes: full.bytes().len(),
            },
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the exact bound admits every byte")
        .into_value();
        assert_eq!(exact, full);

        let total_units = full.as_str().lines().count();
        let mut charged = 0;
        let refusal = render_view_observed(
            &view,
            RenderForm::Dot,
            &sources,
            RenderLimits {
                output_bytes: full.bytes().len() - 1,
            },
            WireLimits::new(fixture_bounds(), fixture_storage()),
            &mut |charges| charged = charges,
        );
        let Err(Failure::Stage(failure)) = refusal else {
            panic!("one byte short refuses with no bytes");
        };
        assert_eq!(failure.category(), Category::Incomplete);
        assert_eq!(failure.category().exit_code(), 22);
        let StageFailure::Limit(limit) = failure else {
            panic!("the refusal is a limit");
        };
        assert_eq!(limit.kind(), LimitKind::InputBytes);
        assert_eq!(
            limit.catalog_code(),
            CatalogCode::new("stage_limit_exceeded", "input-bytes-exceeded")
        );
        assert_eq!(limit.setting(), Setting::RenderOutputBytes);
        assert_eq!(limit.setting().name(), "render.output_bytes");
        assert_eq!(limit.configured_bound(), full.bytes().len() as u64 - 1);
        assert_eq!(limit.actual(), full.bytes().len() as u128);
        // Every unit but the refused last one was charged; none after it.
        assert_eq!(charged, total_units - 1);
    }

    #[trace("TC-783", "FR-298-AC-9")]
    #[test]
    fn cancelling_from_a_second_thread_stops_render_view_at_its_next_charge() {
        let exploration = explore_chain(100_000);
        let view = graph_view(&exploration);
        let fixture = FixtureContext::new();
        let cancel = fixture.bounds().cancel();
        let (cancel_tx, cancel_rx) = std::sync::mpsc::channel::<()>();
        let (done_tx, done_rx) = std::sync::mpsc::channel::<()>();
        let mut observed = 0;
        let mut after_cancel = 0;
        let canceller = cancel;
        let result = std::thread::scope(|scope| {
            scope.spawn(move || {
                cancel_rx
                    .recv()
                    .expect("the observer asks for cancellation");
                canceller.cancel(CancelCause::Deadline);
                done_tx.send(()).expect("the observer waits for it");
            });
            render_view_observed(
                &view,
                RenderForm::Dot,
                &RenderSources::from_sources([]),
                RenderLimits::default(),
                WireLimits::new(fixture.bounds(), fixture.storage()),
                &mut |charges| {
                    observed = charges;
                    if cancel.cause().is_some() {
                        after_cancel += 1;
                    }
                    if charges == 1_000 {
                        cancel_tx.send(()).expect("the canceller is waiting");
                        done_rx.recv().expect("the canceller finished");
                    }
                },
            )
        });
        let Err(Failure::Stage(failure)) = result else {
            panic!("a cancelled render returns no bytes");
        };
        assert!(matches!(
            failure,
            StageFailure::Cancelled(CancelCause::Deadline)
        ));
        assert_eq!(failure.category().exit_code(), 22);
        assert_eq!(observed, 1_000);
        assert!(after_cancel <= 1);
    }

    #[trace("TC-783", "FR-298-AC-9")]
    #[test]
    fn a_handle_cancelled_before_render_returns_requested_before_the_first_charge() {
        let states = four_states();
        let exploration = explore_chain(3);
        let views = [lasso(&states), graph_view(&exploration)];
        for view in &views {
            for form in [RenderForm::Dot, RenderForm::Text, RenderForm::Json] {
                let fixture = FixtureContext::new();
                fixture.bounds().cancel().cancel(CancelCause::Requested);
                let mut charges = 0;
                let result = render_view_observed(
                    view,
                    form,
                    &RenderSources::from_sources([]),
                    RenderLimits::default(),
                    WireLimits::new(fixture.bounds(), fixture.storage()),
                    &mut |_| charges += 1,
                );
                assert!(matches!(
                    result,
                    Err(Failure::Stage(StageFailure::Cancelled(
                        CancelCause::Requested
                    )))
                ));
                assert_eq!(charges, 0);
            }
        }
        let fixture = FixtureContext::new();
        fixture.bounds().cancel().cancel(CancelCause::Requested);
        let document =
            OutcomeDocument::new(fsl_replay::Operation::Analyze, None, Category::Success);
        for form in [RenderForm::Json, RenderForm::Text] {
            assert!(matches!(
                render_outcome(
                    &document,
                    form,
                    &RenderSources::from_sources([]),
                    RenderLimits::default(),
                    fixture.bounds(),
                    fixture.storage(),
                ),
                Err(Failure::Stage(StageFailure::Cancelled(
                    CancelCause::Requested
                )))
            ));
        }
    }

    /// FR-865-AC-1 (TC-2455): the text of an outcome document opens with a
    /// header naming its operation, category, exit code and last stage, and
    /// each diagnostic with a cause is followed by its `cause` line.
    #[test]
    #[trace("TC-2455", "FR-865-AC-1")]
    fn text_outcome_names_operation_category_exit_stage_and_cause() {
        let refusal = OutcomeDocument::new(
            fsl_replay::Operation::Check,
            Some(fsl_replay::OutcomeStage::S3),
            Category::Refusal,
        )
        .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
            Some("type-mismatch"),
            "ill_typed",
            None,
            "bad value",
        )]);
        let text = text_of(&refusal, &RenderSources::from_sources([]));
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(
            lines.first(),
            Some(&"check: refusal (exit 20) at stage checking"),
            "{text}"
        );
        let diagnostic = lines
            .iter()
            .position(|line| line.contains("ill_typed: bad value"))
            .unwrap_or_else(|| panic!("no diagnostic line: {text}"));
        assert_eq!(
            lines.get(diagnostic + 1),
            Some(&"  cause: type-mismatch"),
            "{text}"
        );

        let packaged = OutcomeDocument::new(
            fsl_replay::Operation::Package,
            Some(fsl_replay::OutcomeStage::S4),
            Category::Success,
        );
        assert_eq!(
            text_of(&packaged, &RenderSources::from_sources([])),
            "package: success (exit 0) at stage packaging\n"
        );
    }

    /// FR-865-AC-8 (TC-3114): a catalog hint follows cause and label lines,
    /// while a diagnostic without a hint has no hint line.
    #[test]
    #[trace("TC-3114", "FR-865-AC-8")]
    fn text_outcome_writes_catalog_hints_and_omits_absent_hints() {
        let hinted = OutcomeDocument::new(
            fsl_replay::Operation::Check,
            Some(fsl_replay::OutcomeStage::S3),
            Category::Refusal,
        )
        .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
            Some("type-mismatch"),
            "ill_typed",
            None,
            "bad value",
        )]);
        let text = text_of(&hinted, &RenderSources::from_sources([]));
        let lines: Vec<&str> = text.lines().collect();
        assert!(lines.contains(&"  cause: type-mismatch"), "{text}");
        assert!(
            lines.contains(&"  hint: Give the expression a value of the required type."),
            "{text}"
        );
        let cause = lines
            .iter()
            .position(|line| *line == "  cause: type-mismatch")
            .expect("the cause is rendered");
        assert_eq!(
            lines.get(cause + 1),
            Some(&"  hint: Give the expression a value of the required type."),
            "{text}"
        );

        let unhinted = OutcomeDocument::new(fsl_replay::Operation::Check, None, Category::Refusal)
            .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
                None,
                "invalid-request",
                None,
                "invalid request",
            )]);
        let text = text_of(&unhinted, &RenderSources::from_sources([]));
        assert!(
            !text.lines().any(|line| line.starts_with("  hint:")),
            "{text}"
        );
    }

    #[cfg(feature = "filament-extraction")]
    #[test]
    #[trace("TC-2455", "FR-865-AC-25")]
    fn text_outcome_renders_native_fence_items_and_diagnostics_in_report_order() {
        use fsl_foundation::source::SourceIdentity;
        use fsl_replay::spine::{NativeFenceDiagnostic, NativeFenceUnit};

        let document_id = SourceIdentity::new("docs", "spec.md");
        let broken = broken_fence();
        let repeated_body = SourceIdentity::new("docs", "spec.md#Repeated");
        let repeated = native_fence(
            &document_id,
            "spec.md",
            "Repeated",
            20,
            Category::Refusal,
            vec![NativeFenceDiagnostic {
                unit: NativeFenceUnit {
                    document: document_id.clone(),
                    path: String::from("spec.md"),
                    clause: Some(String::from("Repeated")),
                    body: repeated_body,
                },
                diagnostic: fsl_replay::OutcomeDiagnostic::new(
                    None,
                    "invalid-request",
                    None,
                    "the clause heading names multiple fences",
                ),
                original_regions: Vec::new(),
            }],
            Some(2),
        );
        let document = native_fence_document(vec![
            native_fence(
                &document_id,
                "spec.md",
                "Healthy",
                4,
                Category::Success,
                Vec::new(),
                None,
            ),
            broken,
            repeated,
        ]);

        let text = text_of(&document, &RenderSources::from_sources([]));
        assert_eq!(
            text,
            concat!(
                "check: refusal (exit 20) at stage packaging\n",
                "item 0: checked (success) clause Healthy first-line 4\n",
                "item 1: checked (refusal) clause Broken first-line 12\n",
                "spec.md:7:9: ill_typed: payload has the wrong type\n",
                "  cause: type-mismatch\n",
                "  label: identity\n",
                "  hint: Give the expression a value of the required type.\n",
                "item 2: checked (refusal) clause Repeated first-line 20\n",
                "  actual: 2\n",
                "<no-source>: invalid-request: the clause heading names multiple fences\n",
            )
        );
    }

    #[cfg(feature = "filament-extraction")]
    #[test]
    #[trace("TC-783", "FR-298-AC-12")]
    fn native_fence_text_output_limit_fails_on_the_final_hint_line() {
        let document = native_fence_document(vec![broken_fence()]);
        let sources = RenderSources::from_sources([]);
        let complete = render_outcome(
            &document,
            RenderForm::Text,
            &sources,
            RenderLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the default output bound admits a fence result")
        .value()
        .as_str()
        .to_owned();
        assert!(
            complete.ends_with("  hint: Give the expression a value of the required type.\n"),
            "{complete}"
        );

        let byte_count = complete.len();
        let mut charged = 0;
        let failure = render_outcome_observed(
            &document,
            RenderForm::Text,
            &sources,
            RenderLimits {
                output_bytes: byte_count - 1,
            },
            WireLimits::new(fixture_bounds(), fixture_storage()),
            &mut |charges| charged = charges,
        )
        .expect_err("one byte below the complete output refuses without a partial result");
        let Failure::Stage(failure) = failure else {
            panic!("the final hint line exceeds the render stage limit");
        };
        assert_eq!(failure.category(), Category::Incomplete);
        assert_eq!(failure.category().exit_code(), 22);
        let StageFailure::Limit(limit) = failure else {
            panic!("the final hint line exceeds the render byte limit");
        };
        assert_eq!(limit.kind(), LimitKind::InputBytes);
        assert_eq!(limit.setting(), Setting::RenderOutputBytes);
        assert_eq!(limit.setting().name(), "render.output_bytes");
        assert_eq!(limit.configured_bound(), byte_count as u64 - 1);
        assert_eq!(limit.actual(), byte_count as u128);
        assert_eq!(charged, complete.lines().count() - 1);

        let exact = render_outcome(
            &document,
            RenderForm::Text,
            &sources,
            RenderLimits {
                output_bytes: byte_count,
            },
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the exact byte bound admits every line")
        .value()
        .as_str()
        .to_owned();
        assert_eq!(exact, complete);
    }

    #[test]
    #[trace("TC-2455", "FR-865-AC-2")]
    fn text_outcome_renders_monitor_item_category_clause_and_inner_cause() {
        let document = OutcomeDocument::settled(
            fsl_replay::Operation::Monitor,
            Some(fsl_replay::OutcomeStage::S6c),
            vec![fsl_replay::OutcomeItem::undefined_evaluation(
                fsl_foundation::RequestIndex::new(0),
                "position 1",
                "division-by-zero",
            )],
        );
        let text = text_of(&document, &RenderSources::from_sources([]));
        assert!(
            text.contains("monitor: violation (exit 10) at stage model-checking"),
            "{text}"
        );
        assert!(text.contains("item 0: refuted (violation)"), "{text}");
        assert!(
            text.contains("  cause: undefined-evaluation (division-by-zero)"),
            "{text}"
        );
    }

    include!("render_tests.rs");
}
