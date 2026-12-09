// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-298: deterministic renderings of typed inspect values.

use alloc::{format, string::String, sync::Arc, vec::Vec};
use core::fmt;
use filament_exact::Cancel;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{
    diagnostic::{LimitExceeded, StageFailure, Staged},
    setting::Setting,
    source::{
        provenance::{PackageSourceMap, RawSourceRef, SourceRegion},
        Source,
    },
};
use fsl_replay::{Certification, OutcomeDocument, RenderLimits};
use ix_trace_rs::implements;
use serde::Serialize;

use crate::fault::render as fault;
use crate::{
    CounterexampleView, ModelCheckStateGraphView, OutcomeView, StateGraphView, TraceView, View,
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
        }
    }

    /// Retain a shared admitted package source map for text witnesses.
    pub fn with_source_map(mut self, source_map: Arc<PackageSourceMap>) -> Self {
        self.source_map = Some(source_map);
        self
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

type Failure = StageFailure<RenderCause>;
type Step = Result<(), Failure>;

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
    cancel: &'a Cancel,
    observe: &'a mut dyn FnMut(usize),
}

impl<'a> Writer<'a> {
    fn new(limits: RenderLimits, cancel: &'a Cancel, observe: &'a mut dyn FnMut(usize)) -> Self {
        Self {
            out: String::new(),
            used: 0,
            bound: u64::try_from(limits.output_bytes).unwrap_or(u64::MAX),
            charges: 0,
            cancel,
            observe,
        }
    }

    fn try_unit(&mut self, make: impl FnOnce() -> Result<String, Failure>) -> Step {
        if let Some(cause) = self.cancel.cause() {
            return Err(StageFailure::Cancelled(cause));
        }
        let unit = make()?;
        let attempted = self.used + unit.len() as u128;
        if attempted > u128::from(self.bound) {
            return Err(StageFailure::Limit(LimitExceeded::new(
                Setting::RenderOutputBytes,
                self.bound,
                attempted,
            )));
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
    StageFailure::Refused(RenderCause::UnsupportedForm {
        view,
        form: form.as_str(),
    })
}

/// Render an outcome document as its authoritative FR-286 JSON or text.
pub fn render_outcome(
    document: &OutcomeDocument,
    form: RenderForm,
    sources: &RenderSources,
    limits: RenderLimits,
    cancel: &Cancel,
) -> Result<Staged<Rendered>, Failure> {
    render_outcome_observed(document, form, sources, limits, cancel, &mut |_| {})
}

/// [`render_outcome`] reporting each output charge to `observe`.
fn render_outcome_observed(
    document: &OutcomeDocument,
    form: RenderForm,
    sources: &RenderSources,
    limits: RenderLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(usize),
) -> Result<Staged<Rendered>, Failure> {
    let mut writer = Writer::new(limits, cancel, observe);
    match form {
        RenderForm::Json => writer.try_unit(|| {
            let bytes = document
                .to_bytes()
                .map_err(|_| fault("outcome JSON serialization failed"))?;
            String::from_utf8(bytes).map_err(|_| fault("outcome JSON is not UTF-8"))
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
pub fn render_view<S, T, F>(
    view: &View<'_, S, T, F>,
    form: RenderForm,
    sources: &RenderSources,
    limits: RenderLimits,
    cancel: &Cancel,
) -> Result<Staged<Rendered>, Failure>
where
    S: fmt::Debug,
    T: fmt::Debug + filament_canonical::Encode,
    F: fmt::Debug,
{
    render_view_observed(view, form, sources, limits, cancel, &mut |_| {})
}

/// [`render_view`] reporting each output charge to `observe`.
fn render_view_observed<S, T, F>(
    view: &View<'_, S, T, F>,
    form: RenderForm,
    sources: &RenderSources,
    limits: RenderLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(usize),
) -> Result<Staged<Rendered>, Failure>
where
    S: fmt::Debug,
    T: fmt::Debug + filament_canonical::Encode,
    F: fmt::Debug,
{
    let mut writer = Writer::new(limits, cancel, observe);
    match (form, view) {
        (RenderForm::Json, _) => writer.try_unit(|| view_json(view, limits.output_bytes))?,
        (RenderForm::Text, _) => view_text(&mut writer, view, sources)?,
        (RenderForm::Dot, View::Trace(trace)) => trace_dot(&mut writer, trace)?,
        (RenderForm::Dot, View::StateGraph(graph)) => retained_graph_dot(&mut writer, graph)?,
        (RenderForm::Dot, View::ModelCheckStateGraph(graph)) => {
            model_check_graph_dot(&mut writer, graph)?
        }
        (RenderForm::Dot, View::Package(_)) => return Err(unsupported("package", form)),
        (RenderForm::Dot, View::Node(_)) => return Err(unsupported("node", form)),
        (RenderForm::Dot, View::Outcome(_)) => return Err(unsupported("outcome", form)),
        (RenderForm::Dot, View::Counterexample(_)) => {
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

#[ix_trace_rs::string_edge]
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
    let wire: serde_json::Value = serde_json::from_slice(
        &document
            .to_bytes()
            .map_err(|_| fault("outcome JSON serialization failed"))?,
    )
    .map_err(|_| fault("outcome JSON is not valid"))?;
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
        }
        for key in ["counterexample", "trace"] {
            if let Some(value) = item_wire.get(key).filter(|value| !value.is_null()) {
                writer.unit(|| format!("  {key}: {}\n", canonical_json(value)))?;
            }
        }
        if matches!(operation, "run" | "monitor")
            && item_wire.get("result").and_then(serde_json::Value::as_str) == Some("refuted")
        {
            if let Some(witness) = item_wire
                .get("witness")
                .filter(|witness| !witness.is_null())
            {
                if let Some(line) = witness_line(witness, sources) {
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
        let suffix = if members.is_empty() {
            String::new()
        } else {
            format!(" {}", canonical_json(&serde_json::Value::Object(members)))
        };
        writer.unit(|| format!("result: {kind}{suffix}\n"))?;
    }
    Ok(())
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

/// The witness line of a refuted item: each operand value beside the source
/// spelling of the expression that produced it. A witness without ordered
/// operands (a quantifier witness) gets no line.
fn witness_line(witness: &serde_json::Value, sources: &RenderSources) -> Option<String> {
    let operands = witness
        .get("operands")
        .and_then(serde_json::Value::as_array)
        .filter(|operands| !operands.is_empty())?;
    let mut names = witness_operand_names(witness, sources);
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
    Some(if omitted == 0 {
        format!("  witness: {rendered}")
    } else {
        format!("  witness: {rendered}, ... ({omitted} more)")
    })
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
) -> Vec<Option<String>> {
    let Some(source_map) = sources.source_map.as_ref() else {
        return Vec::new();
    };
    let Some(deciding) = witness.get("deciding_comparison") else {
        return Vec::new();
    };
    let Some(node_text) = deciding.get("node_id").and_then(serde_json::Value::as_str) else {
        return Vec::new();
    };
    let Ok(comparison) = fsl_foundation::node_wire::node_key_from_text(node_text) else {
        return Vec::new();
    };
    // The comparison's own regions bound where an operand's spelling may be
    // read from, when the map knows them.
    let bound = match (
        deciding.get("role").and_then(serde_json::Value::as_str),
        deciding.get("ordinal").and_then(serde_json::Value::as_u64),
    ) {
        (Some(role), Some(ordinal)) => source_map.regions(&OccurrenceKey::new(
            comparison.clone(),
            filament_exact::Origin::new(filament_exact::Role::new(role), ordinal),
        )),
        _ => None,
    };
    let mut segments = comparison.path().into_iter();
    if !matches!(segments.next(), Some(filament_exact::PathSegment::Text(text)) if text == "expression")
        || !matches!(segments.next(), Some(filament_exact::PathSegment::Text(text)) if text == "binary")
    {
        return Vec::new();
    }
    let mut child_nodes = Vec::new();
    for segment in segments {
        match segment {
            filament_exact::PathSegment::Text(text) if text.starts_with("filament.op.") => {
                break;
            }
            filament_exact::PathSegment::Node(node) => child_nodes.push(node),
            filament_exact::PathSegment::Text(_) => {}
        }
    }
    let expression_count = child_nodes
        .iter()
        .filter(|node| is_expression_node(node))
        .count();
    let operands: Vec<Option<filament_exact::NodeKey>> = if expression_count == 2 {
        child_nodes
            .into_iter()
            .filter(is_expression_node)
            .map(Some)
            .collect()
    } else if expression_count == 1 && child_nodes.len() == 2 {
        child_nodes
            .into_iter()
            .map(|node| is_expression_node(&node).then_some(node))
            .collect()
    } else {
        return Vec::new();
    };
    operands
        .into_iter()
        .map(|node| {
            node.and_then(|node| source_spelling(source_map, &node, bound, &sources.sources))
        })
        .collect()
}

fn is_expression_node(node: &filament_exact::NodeKey) -> bool {
    matches!(
        node.path().into_iter().next(),
        Some(filament_exact::PathSegment::Text(text)) if text == "expression"
    )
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
    document: &'a OutcomeDocument,
    loci: Vec<LocusJson<'a>>,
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

fn view_json<S, T, F>(view: &View<'_, S, T, F>, encode_limit: usize) -> Result<String, Failure>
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
                .map(|node| node_summary(node))
                .collect::<Result<_, _>>()?,
            requirements: package
                .requirements
                .iter()
                .map(|(key, record)| requirement_json(key, record))
                .collect(),
            capability_report: package.capability_report,
        }),
        View::Node(node) => JsonViewBody::Node(NodeJson {
            node: node_summary(node.node)?,
            occurrences: node
                .occurrences
                .iter()
                .map(|occurrence| OccurrenceJson {
                    key: occurrence_key_json(&occurrence.key),
                    regions: occurrence.regions.iter().map(region_json).collect(),
                })
                .collect(),
            requirements: node
                .requirements
                .iter()
                .map(|(key, record)| requirement_json(key, record))
                .collect(),
        }),
        View::Outcome(outcome) => JsonViewBody::Outcome(OutcomeJson {
            document: outcome.document,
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
            JsonViewBody::Counterexample(counterexample_json(counterexample)?)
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

fn node_summary(node: &fsl_semantics::check::SemanticNode) -> Result<NodeSummary<'_>, Failure> {
    let value = |result: Result<serde_json::Value, serde_json::Error>| {
        result.map_err(|_| fault("a node field did not serialize"))
    };
    Ok(NodeSummary {
        key: node.key().to_string(),
        tag: value(serde_json::to_value(node.node_tag()))?,
        semantic_form: node.semantic_form(),
        semantic_type: node.semantic_type().map(|key| key.to_string()),
        declaration: node
            .declaration()
            .map(|path| path.iter().map(|part| part.as_str()).collect()),
        owner: node
            .owner()
            .map(|owner| value(serde_json::to_value(owner)))
            .transpose()?,
    })
}

fn occurrence_key_json(
    key: &filament_semantic_value::provenance::OccurrenceKey,
) -> OccurrenceKeyJson<'_> {
    OccurrenceKeyJson {
        node: key.node().to_string(),
        role: key.origin().role().as_str(),
        ordinal: key.origin().ordinal(),
    }
}

fn requirement_json<'a>(
    key: &'a filament_semantic_value::provenance::OccurrenceKey,
    record: &'a fsl_semantics::check::RequirementRecord,
) -> RequirementJson<'a> {
    RequirementJson {
        occurrence: occurrence_key_json(key),
        owner: record.owner(),
        extent_roots: record
            .extent_roots()
            .iter()
            .map(ToString::to_string)
            .collect(),
    }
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
                    identity: assignment.identity.to_string(),
                    value_text: assignment
                        .value
                        .to_value_text()
                        .map_err(|_| fault(VALUE_TEXT_FAULT))?,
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
                key_hex: state.key.map(hex_bytes),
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
        fsl_replay::RunEnd::Stopped { cause, limit } => RunEndJson {
            kind: "stopped",
            cause: Some(cause.as_str()),
            limit: limit.as_ref().map(|reached| ModelCheckLimitJson {
                limit: reached.limit.as_str(),
                value: reached.value,
            }),
        },
        fsl_replay::RunEnd::StoppedShared { cause, limit } => RunEndJson {
            kind: "stopped",
            cause: Some(cause.as_str()),
            limit: limit.as_ref().map(|reached| ModelCheckLimitJson {
                limit: reached.limit.as_str(),
                value: reached.value,
            }),
        },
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
            for (identity, _) in &package.dependencies {
                writer.unit(|| format!("Dependency: {}\n", identity.as_str()))?;
            }
            for selection in package.model_selections {
                writer.unit(|| format!("Model selection: {}\n", selection.identity))?;
            }
            for node in &package.exports {
                writer.unit(|| {
                    format!(
                        "Export: {} {} {:?}\n",
                        node.key(),
                        node.semantic_form(),
                        node.declaration()
                    )
                })?;
            }
            for (occurrence, record) in &package.requirements {
                writer.unit(|| format!("Requirement {occurrence:?}: {record:?}\n"))?;
            }
            for capability in package.capability_report {
                writer.unit(|| format!("Capability: {capability:?}\n"))?;
            }
            Ok(())
        }
        View::Node(node) => {
            writer.unit(|| {
                format!(
                    "Node {} ({:?}, {})\n",
                    node.node.key(),
                    node.node.node_tag(),
                    node.node.semantic_form()
                )
            })?;
            writer.unit(|| format!("Semantic type: {:?}\n", node.node.semantic_type()))?;
            writer.unit(|| format!("Declaration: {:?}\n", node.node.declaration()))?;
            for occurrence in &node.occurrences {
                writer.unit(|| format!("Occurrence: {:?}\n", occurrence.key))?;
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
                writer.unit(|| format!("Requirement {occurrence:?}: {record:?}\n"))?;
            }
            Ok(())
        }
        View::Outcome(outcome) => outcome_text(writer, outcome.document, Some(outcome), sources),
        View::Counterexample(counterexample) => counterexample_text(writer, counterexample),
        View::Trace(trace) => trace_text(writer, trace),
        View::StateGraph(graph) => {
            writer.unit(|| format!("State graph (partial: {})\n", graph.partial))?;
            for state in &graph.states {
                writer.unit(|| format!("State: {state:?}\n"))?;
            }
            for transition in &graph.transitions {
                writer.unit(|| format!("Transition: {transition:?}\n"))?;
            }
            writer.unit(|| format!("Completion: {:?}\n", graph.outcome))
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
    for assignment in assignments {
        writer.try_unit(|| {
            // Decide the descriptor from the length first, so a large witness
            // is never materialized. A value that does not encode counts as
            // `usize::MAX`: it is a fault, never a plausible descriptor.
            let length = assignment.value.value_text_len();
            let value = if length == usize::MAX {
                return Err(fault(VALUE_TEXT_FAULT));
            } else if length > LARGE_VALUE_BYTES {
                format!("[value: {length} bytes]")
            } else {
                assignment
                    .value
                    .to_value_text()
                    .map_err(|_| fault(VALUE_TEXT_FAULT))?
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
    if let (Some(last), Some(loop_start)) = (view.positions.last(), view.loop_start) {
        writer.unit(|| format!("  n{} -> n{};\n", last.position, loop_start))?;
    }
    writer.unit(|| String::from("}\n"))
}

fn retained_graph_dot<S, T, F>(writer: &mut Writer<'_>, view: &StateGraphView<'_, S, T, F>) -> Step
where
    S: fmt::Debug,
    T: fmt::Debug,
    F: fmt::Debug,
{
    writer.unit(|| String::from("digraph view {\n"))?;
    for (index, state) in view.states.iter().enumerate() {
        writer.unit(|| {
            format!(
                "  n{index} [label=\"{}\"];\n",
                dot_escape(&format!("{state:?}"))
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

include!("render_tests.rs");
