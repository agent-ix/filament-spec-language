// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1068: FSpec FR-304's view query over a typed subject.
//!
//! A query builds one typed view under a finite `bound`, renders it, and
//! reports the entries the bound left out. The bound is applied while the
//! view is built; it is a query parameter and stays distinct from the
//! resource limits `inspect.max_view_entries` and `render.output_bytes`.

use alloc::{
    collections::BTreeMap,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;
use core::num::NonZeroU64;

use filament_exact::{Cancel, NodeKey};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{
    diagnostic::{StageFailure, Staged},
    source::provenance::SourceRegion,
};
use fsl_package::CheckedPackage;
use fsl_package_base::Emission;
use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::{json, Value};

use crate::render::RenderFailure;
use crate::result_views::{
    counterexample_view, model_check_graph_view, outcome_view, state_graph_view, trace_view,
};
use crate::{
    check_cancel, node_view, package_view, render_view, EntryBudget, InspectCause, InspectLimits,
    NodeSelector, RenderCause, RenderForm, RenderSources, Rendered, View,
};

/// The wire identity of the format a `view-request/1` document asks for.
pub(crate) const REQUEST_FORMAT: &str = "view-request/1";
/// The wire identity of a query's result document.
pub(crate) const RESULT_FORMAT: &str = "view-result/1";
/// The one renderer profile views serialize under.
pub(crate) const RENDERER_PROFILE: &str = "filament.inspect-view/v1";

/// One entry the bound left out of a view: the frontier.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OmittedEntry {
    /// A named collection entry of the view.
    Named {
        /// The entry's collection (for example `dependency` or `position`).
        kind: &'static str,
        /// The entry's identity.
        name: String,
    },
    /// A source region of an occurrence.
    Region {
        /// The occurrence the region belongs to.
        occurrence: String,
        /// The region.
        region: SourceRegion,
    },
}

impl OmittedEntry {
    pub(crate) fn named(kind: &'static str, name: impl Into<String>) -> Self {
        Self::Named {
            kind,
            name: name.into(),
        }
    }

    pub(crate) fn region(occurrence: String, region: &SourceRegion) -> Self {
        Self::Region {
            occurrence,
            region: region.clone(),
        }
    }

    fn document(&self) -> Value {
        match self {
            Self::Named { kind, name } => json!({"kind": kind, "name": name}),
            Self::Region { occurrence, region } => json!({
                "kind": "region",
                "occurrence": occurrence,
                "source": region.source(),
                "start": region.start(),
                "end": region.end(),
            }),
        }
    }
}

/// The producing operation's typed value to query. The view kind is the
/// variant, so an incompatible subject and view kind cannot be constructed.
pub enum QuerySubject<'a, S = (), T = (), F = (), R = ()> {
    /// A checked package.
    Package {
        /// The checked package.
        package: &'a CheckedPackage,
        /// Its emission metadata and source map.
        emission: &'a Emission,
    },
    /// One node of a checked package.
    Node {
        /// The checked package.
        package: &'a CheckedPackage,
        /// Its emission metadata and source map.
        emission: &'a Emission,
        /// The node or occurrence to view.
        root: NodeSelector,
    },
    /// A terminal outcome.
    Outcome {
        /// The typed terminal document.
        document: &'a fsl_replay::OutcomeDocument,
        /// The occurrence key of each diagnostic's locus, in order.
        occurrence_keys: &'a [Option<OccurrenceKey>],
        /// The emission that resolves occurrence loci.
        emission: Option<&'a Emission>,
    },
    /// A scalar counterexample.
    Counterexample {
        /// The function's name.
        function: &'a fsl_replay::QualifiedName,
        /// The checked function signature.
        site: &'a fsl_replay::FunctionSite,
        /// The assignments.
        assignments: &'a [fsl_replay::CanonicalAssignment],
        /// The producer's certification label.
        certification: Option<fsl_replay::Certification>,
    },
    /// A finite trace or lasso.
    Trace {
        /// The trace shape.
        shape: fsl_eval::temporal::TemporalTrace,
        /// The state at each position.
        states: &'a [fsl_semantics::model::observation::DocumentRef],
        /// The deciding position.
        deciding: Option<fsl_eval::temporal::TemporalPosition>,
    },
    /// A graph retained by a simulation or exploration; `None` when the
    /// producer retained none.
    StateGraph(Option<&'a fsl_analyze::model_check::GraphExploration<S, T, F, R>>),
    /// A graph retained by an EN-1 model-check run.
    ModelCheckStateGraph(Option<&'a fsl_analyze::model_check::StateGraphRun>),
}

impl<S, T, F, R> QuerySubject<'_, S, T, F, R> {
    /// The wire name of the view kind this subject selects.
    pub(crate) const fn view_name(&self) -> &'static str {
        match self {
            Self::Package { .. } => "package",
            Self::Node { .. } => "node",
            Self::Outcome { .. } => "outcome",
            Self::Counterexample { .. } => "counterexample",
            Self::Trace { .. } => "trace",
            Self::StateGraph(_) | Self::ModelCheckStateGraph(_) => "state-graph",
        }
    }
}

/// The query's parameters.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ViewQueryOptions {
    /// The most collection entries the view keeps.
    pub bound: NonZeroU64,
    /// The rendered form.
    pub form: RenderForm,
}

/// The occurrences of one node and their regions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OccurrenceRegions {
    /// The occurrence.
    pub occurrence: OccurrenceKey,
    /// Its regions in stored order.
    pub regions: Vec<SourceRegion>,
}

/// A query's result (`view-result/1`).
#[derive(Debug)]
pub struct ViewResult {
    /// Whether the bound left nothing out.
    pub complete: bool,
    /// The rendered view.
    pub rendered: Rendered,
    /// The source regions of each displayed node, keyed by its identity.
    pub regions: BTreeMap<NodeKey, Vec<OccurrenceRegions>>,
    /// The entries the bound left out, in the order they were met.
    pub omitted: Vec<OmittedEntry>,
}

impl ViewResult {
    /// The `view-result/1` document.
    pub fn document(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Value, filament_exact::Stop> {
        let regions: serde_json::Map<String, Value> =
            self.regions
                .iter()
                .map(|(node, occurrences)| -> Result<_, filament_exact::Stop> {
                    let node_text =
                        fsl_foundation::node_wire::node_key_to_text(node, bounds, storage)?;
                    let occurrences = occurrences
                    .iter()
                    .map(|entry| -> Result<_, filament_exact::Stop> {
                        let occurrence_node = fsl_foundation::node_wire::node_key_to_text(
                            entry.occurrence.node(), bounds, storage,
                        )?;
                        let occurrence = occurrence_text(
                            occurrence_node.as_str(),
                            entry.occurrence.origin().role().as_str(),
                            entry.occurrence.origin().ordinal(),
                            storage,
                        )?;
                        Ok(json!({
                            "occurrence": occurrence,
                            "regions": entry.regions.iter().map(region_value).collect::<Vec<_>>(),
                        }))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                    Ok((node_text.as_str().to_owned(), Value::Array(occurrences)))
                })
                .collect::<Result<_, _>>()?;
        Ok(json!({
            "format": RESULT_FORMAT,
            "complete": self.complete,
            "rendered": self.rendered.as_str(),
            "regions": regions,
            "omitted": self.omitted.iter().map(OmittedEntry::document).collect::<Vec<_>>(),
        }))
    }

    /// The `view-result/1` document as compact JSON bytes.
    #[cfg(test)]
    pub(crate) fn to_bytes(&self) -> Result<Vec<u8>, serde_json::Error> {
        let fixture = fsl_replay::test_support::prelude::FixtureContext::new();
        serde_json::to_vec(
            &self
                .document(fixture.bounds(), fixture.storage())
                .expect("fixture view document is admissible"),
        )
    }
}

fn occurrence_text(
    node: &str,
    role: &str,
    ordinal: u64,
    storage: &filament_exact::StorageBudget,
) -> Result<String, filament_exact::Stop> {
    use core::fmt::Write as _;

    let capacity = node
        .len()
        .checked_add(role.len())
        .and_then(|length| length.checked_add(32))
        .ok_or(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            },
        ))?;
    let _lease = storage.reserve(filament_exact::length_amount(capacity))?;
    let mut text = String::new();
    text.try_reserve_exact(capacity).map_err(|_| {
        filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: capacity,
        })
    })?;
    write!(&mut text, "({}, {}, {})", node, role, ordinal)
        .expect("writing a bounded occurrence identity to String succeeds");
    Ok(text)
}

fn region_value(region: &SourceRegion) -> Value {
    json!({
        "source_authority": region.source().authority(),
        "source_identity": region.source().identity(),
        "start": region.start(),
        "end": region.end(),
    })
}

/// Why a query cannot produce its view.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum QueryCause {
    /// Building the typed view refused.
    Inspect(InspectCause),
    /// Rendering the view refused.
    Render(RenderCause),
}

/// A query error that preserves bounded kernel stops.
pub enum QueryFailure {
    Stage(StageFailure<QueryCause>),
    Stopped(filament_exact::Stop),
}

impl From<StageFailure<QueryCause>> for QueryFailure {
    fn from(failure: StageFailure<QueryCause>) -> Self {
        Self::Stage(failure)
    }
}

impl CatalogCoded for QueryCause {
    fn catalog_code(&self) -> CatalogCode {
        match self {
            Self::Inspect(cause) => cause.catalog_code(),
            Self::Render(cause) => cause.catalog_code(),
        }
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        match self {
            Self::Inspect(cause) => cause.catalog_fields(),
            Self::Render(cause) => cause.catalog_fields(),
        }
    }
}

impl fmt::Display for QueryCause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Inspect(cause) => cause.fmt(f),
            Self::Render(cause) => cause.fmt(f),
        }
    }
}

fn lift<C>(
    failure: StageFailure<C>,
    wrap: impl FnOnce(C) -> QueryCause,
) -> StageFailure<QueryCause> {
    match failure {
        StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, ()) => {
            StageFailure::Limit(limit)
        }
        StageFailure::Refused(cause) => StageFailure::Refused(wrap(cause)),
        StageFailure::RefusedWithPayload(cause, ()) => StageFailure::Refused(wrap(*cause)),
        StageFailure::Cancelled(cause) => StageFailure::Cancelled(cause),
        StageFailure::Fault(fault) => StageFailure::Fault(fault),
    }
}

/// The source regions of every occurrence of `node`, from the package map.
fn node_regions(emission: &Emission, node: &NodeKey) -> Vec<OccurrenceRegions> {
    Emission::source_map(emission)
        .occurrences(node)
        .map(|(occurrence, regions)| OccurrenceRegions {
            occurrence: occurrence.clone(),
            regions: regions.to_vec(),
        })
        .collect()
}

/// Query one typed subject: build its view under `options.bound`, render it
/// in `options.form`, and return the view's frontier.
///
/// # Errors
///
/// A refusal names the view and its cause. Reaching `limits` or
/// `render_limits` is `StageFailure::Limit` with no view or bytes, distinct
/// from a bound that leaves entries out (`complete: false`).
#[implements(
    "FSpec-FR-304-AC-4",
    "FSpec-FR-304-AC-5",
    "FSpec-FR-304-AC-6",
    "FR-1068-AC-1"
)]
pub fn query_view<'a, S, T, F, R>(
    subject: QuerySubject<'a, S, T, F, R>,
    options: &ViewQueryOptions,
    sources: &RenderSources,
    limits: InspectLimits,
    render_limits: fsl_replay::RenderLimits,
    cancel: &Cancel,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Staged<ViewResult>, QueryFailure>
where
    S: fmt::Debug,
    T: fmt::Debug + filament_canonical::Encode,
    F: fmt::Debug,
{
    check_cancel(cancel)
        .map_err(|failure| QueryFailure::Stage(lift(failure, QueryCause::Inspect)))?;
    if let Some(cause) = unsupported_form(subject.view_name(), options.form) {
        return Err(QueryFailure::Stage(StageFailure::Refused(
            QueryCause::Render(cause),
        )));
    }
    let mut budget = EntryBudget::bounded(limits, options.bound.get());
    let mut regions = BTreeMap::new();
    let inspect = |failure| lift(failure, QueryCause::Inspect);
    let view: View<'a, S, T, F> = match subject {
        QuerySubject::Package { package, emission } => {
            let view = package_view(package, emission, &mut budget, cancel, bounds, storage)
                .map_err(|failure| match failure {
                    crate::InspectViewFailure::Stage(failure) => {
                        QueryFailure::Stage(inspect(failure))
                    }
                    crate::InspectViewFailure::Stopped(stop) => QueryFailure::Stopped(stop),
                })?;
            for node in &view.exports {
                let key = node.key();
                let occurrences = node_regions(emission, &key);
                regions.insert(key, occurrences);
            }
            View::Package(view)
        }
        QuerySubject::Node {
            package,
            emission,
            root,
        } => {
            let view = node_view(
                package,
                emission,
                &root,
                &mut budget,
                cancel,
                bounds,
                storage,
            )
            .map_err(|failure| match failure {
                crate::InspectViewFailure::Stage(failure) => QueryFailure::Stage(inspect(failure)),
                crate::InspectViewFailure::Stopped(stop) => QueryFailure::Stopped(stop),
            })?;
            regions.insert(
                view.node.key(),
                view.occurrences
                    .iter()
                    .map(|occurrence| OccurrenceRegions {
                        occurrence: occurrence.key.clone(),
                        regions: occurrence.regions.to_vec(),
                    })
                    .collect(),
            );
            View::Node(view)
        }
        QuerySubject::Outcome {
            document,
            occurrence_keys,
            emission,
        } => View::Outcome(
            outcome_view(
                document,
                occurrence_keys,
                emission,
                &mut budget,
                cancel,
                bounds,
                storage,
            )
            .map_err(|failure| match failure {
                crate::result_views::OutcomeViewFailure::Stage(failure) => {
                    QueryFailure::Stage(inspect(failure))
                }
                crate::result_views::OutcomeViewFailure::Stop(stop) => QueryFailure::Stopped(stop),
            })?,
        ),
        QuerySubject::Counterexample {
            function,
            site,
            assignments,
            certification,
        } => View::Counterexample(
            counterexample_view(
                function,
                site,
                assignments,
                certification,
                &mut budget,
                cancel,
            )
            .map_err(inspect)?,
        ),
        QuerySubject::Trace {
            shape,
            states,
            deciding,
        } => {
            View::Trace(trace_view(shape, states, deciding, &mut budget, cancel).map_err(inspect)?)
        }
        QuerySubject::StateGraph(graph) => {
            View::StateGraph(state_graph_view(graph, &mut budget, cancel).map_err(inspect)?)
        }
        QuerySubject::ModelCheckStateGraph(run) => View::ModelCheckStateGraph(
            model_check_graph_view(run, &mut budget, cancel).map_err(inspect)?,
        ),
    };
    let omitted = budget.into_omitted();
    let rendered = render_view(
        &view,
        options.form,
        sources,
        render_limits,
        cancel,
        bounds,
        storage,
    )
    .map_err(|failure| match failure {
        RenderFailure::Stage(failure) => QueryFailure::Stage(lift(failure, QueryCause::Render)),
        RenderFailure::Stopped(stop) => QueryFailure::Stopped(stop),
    })?
    .into_value();
    Ok(Staged::new(ViewResult {
        complete: omitted.is_empty(),
        rendered,
        regions,
        omitted,
    }))
}

/// The refusal for a form the view kind has no rendering of, before any work.
fn unsupported_form(view: &'static str, form: RenderForm) -> Option<RenderCause> {
    (form == RenderForm::Dot && !matches!(view, "trace" | "state-graph"))
        .then_some(RenderCause::UnsupportedForm { view, form: "dot" })
}

/// The member of a `view-request/1` document a refusal points at, and why.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ViewRequestCause {
    /// The `view` member names none of the six view kinds.
    UnknownViewKind,
    /// The `package` or `subject` member names nothing the package holds.
    UnknownViewSubject,
    /// The `bound` member is not a positive integer.
    InvalidBound,
}

impl ViewRequestCause {
    /// The cause's wire spelling.
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::UnknownViewKind => "unknown-view-kind",
            Self::UnknownViewSubject => "unknown-view-subject",
            Self::InvalidBound => "invalid-bound",
        }
    }
}

/// Why a `view-request/1` document is not a query.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ViewDocumentError {
    /// The document is not a well-formed `view-request/1`.
    Malformed {
        /// The JSON Pointer of the member, empty for the document.
        pointer: String,
        /// What is wrong.
        reason: String,
    },
    /// A well-formed document refused as `invalid_view_request`.
    Invalid {
        /// The closed cause.
        cause: ViewRequestCause,
        /// The member's JSON Pointer.
        member: &'static str,
        /// The member's value.
        value: Value,
    },
    /// A `traversal`, `filter` or `projection` that is not null. V1 defines
    /// only the default for each (FSpec gap G4).
    NonDefaultSelector {
        /// The member's JSON Pointer.
        member: &'static str,
    },
    /// Bounded node identity lookup stopped.
    Stopped(filament_exact::Stop),
    /// The document asks for a form its view kind has no rendering of.
    Render(RenderCause),
    /// The document names a result kind, which a document cannot carry the
    /// typed value of (FR-297 Inputs).
    Incompatible(InspectCause),
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Renderer {
    form: String,
    profile: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Wire {
    format: String,
    package: Value,
    view: String,
    subject: Value,
    #[serde(default)]
    traversal: Value,
    #[serde(default)]
    filter: Value,
    #[serde(default)]
    projection: Value,
    bound: Value,
    renderer: Renderer,
}

/// The six view kinds a document may name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DocumentView {
    Package,
    Node,
    Outcome,
    Counterexample,
    Trace,
    StateGraph,
}

impl DocumentView {
    const fn name(self) -> &'static str {
        match self {
            Self::Package => "package",
            Self::Node => "node",
            Self::Outcome => "outcome",
            Self::Counterexample => "counterexample",
            Self::Trace => "trace",
            Self::StateGraph => "state-graph",
        }
    }
}

/// A read `view-request/1` document, not yet bound to a package.
#[derive(Clone, Debug)]
pub struct ViewDocument {
    package: Value,
    view: DocumentView,
    subject: Value,
    options: ViewQueryOptions,
}

/// A document bound to the checked package it queries.
pub struct BoundQuery<'a> {
    /// The typed subject.
    pub subject: QuerySubject<'a>,
    /// The query parameters.
    pub options: ViewQueryOptions,
}

impl ViewDocument {
    /// Read a `view-request/1` document.
    ///
    /// # Errors
    ///
    /// [`ViewDocumentError::Malformed`] for a document that is not well
    /// formed, [`ViewDocumentError::Invalid`] for an unknown view kind or a
    /// bound that is not a positive integer, and
    /// [`ViewDocumentError::NonDefaultSelector`] for a selector member that
    /// is not null.
    #[implements("FSpec-FR-304-AC-4", "FSpec-FR-304-AC-5", "FR-1068-AC-4")]
    #[ix_trace_rs::string_edge]
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ViewDocumentError> {
        let malformed = |pointer: &str, reason: &str| ViewDocumentError::Malformed {
            pointer: pointer.to_owned(),
            reason: reason.to_owned(),
        };
        fsl_foundation::unique_json::read(bytes).map_err(|message| {
            ViewDocumentError::Malformed {
                pointer: String::new(),
                reason: message.to_string(),
            }
        })?;
        let wire: Wire =
            serde_json::from_slice(bytes).map_err(|error| ViewDocumentError::Malformed {
                pointer: String::new(),
                reason: error.to_string(),
            })?;
        if wire.format != REQUEST_FORMAT {
            return Err(malformed("", "expected view-request/1"));
        }
        let view = match wire.view.as_str() {
            "package" => DocumentView::Package,
            "node" => DocumentView::Node,
            "outcome" => DocumentView::Outcome,
            "counterexample" => DocumentView::Counterexample,
            "trace" => DocumentView::Trace,
            "state-graph" => DocumentView::StateGraph,
            _ => {
                return Err(ViewDocumentError::Invalid {
                    cause: ViewRequestCause::UnknownViewKind,
                    member: "/view",
                    value: json!(wire.view),
                })
            }
        };
        let Some(bound) = wire.bound.as_u64().and_then(NonZeroU64::new) else {
            return Err(ViewDocumentError::Invalid {
                cause: ViewRequestCause::InvalidBound,
                member: "/bound",
                value: wire.bound,
            });
        };
        for (member, selector) in [
            ("/traversal", &wire.traversal),
            ("/filter", &wire.filter),
            ("/projection", &wire.projection),
        ] {
            if !selector.is_null() {
                return Err(ViewDocumentError::NonDefaultSelector { member });
            }
        }
        if wire.renderer.profile != RENDERER_PROFILE {
            return Err(malformed(
                "/renderer/profile",
                "the renderer profile must match the fsl-inspect view format",
            ));
        }
        let form = match wire.renderer.form.as_str() {
            "json" => RenderForm::Json,
            "text" => RenderForm::Text,
            "dot" => RenderForm::Dot,
            _ => {
                return Err(malformed(
                    "/renderer/form",
                    "renderer form is outside the closed set",
                ))
            }
        };
        Ok(Self {
            package: wire.package,
            view,
            subject: wire.subject,
            options: ViewQueryOptions { bound, form },
        })
    }

    /// Bind the document to the checked package it queries, named
    /// `package_id` by the caller's corpus or request.
    ///
    /// A document supplies a package or node subject only. A node subject is
    /// the checked `NodeKey`'s canonical text, as the package view exposes it
    /// in `exports[].key` (FSpec gap G3). A document naming a result kind is
    /// refused `incompatible-selection`, naming the view, because a document
    /// cannot carry the producing operation's typed value.
    ///
    /// # Errors
    ///
    /// [`ViewDocumentError::Invalid`] for an unknown package or subject,
    /// [`ViewDocumentError::Render`] for a form the view has no rendering
    /// of, and [`ViewDocumentError::Incompatible`] for a result kind.
    #[implements(
        "FSpec-FR-304-AC-4",
        "FSpec-FR-304-AC-5",
        "FR-297-AC-9",
        "FR-1068-AC-4"
    )]
    #[ix_trace_rs::string_edge]
    pub fn bind<'a>(
        &self,
        package_id: &str,
        package: &'a CheckedPackage,
        emission: &'a Emission,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BoundQuery<'a>, ViewDocumentError> {
        if let Some(cause) = unsupported_form(self.view.name(), self.options.form) {
            return Err(ViewDocumentError::Render(cause));
        }
        let unknown = |member: &'static str, value: &Value| ViewDocumentError::Invalid {
            cause: ViewRequestCause::UnknownViewSubject,
            member,
            value: value.clone(),
        };
        if self.package != json!(package_id) {
            return Err(unknown("/package", &self.package));
        }
        let subject = match self.view {
            DocumentView::Package => {
                if self.subject != self.package {
                    return Err(unknown("/subject", &self.subject));
                }
                QuerySubject::Package { package, emission }
            }
            view => {
                let wanted = self.subject.as_str().unwrap_or_default();
                let mut selected = None;
                for node in package.checker_record().semantic_graph().nodes() {
                    let text =
                        fsl_foundation::node_wire::node_key_to_text(&node.key(), bounds, storage)
                            .map_err(ViewDocumentError::Stopped)?;
                    if text.as_str() == wanted {
                        selected = Some(node);
                        break;
                    }
                }
                let node = selected.ok_or_else(|| unknown("/subject", &self.subject))?;
                match view {
                    DocumentView::Node => QuerySubject::Node {
                        package,
                        emission,
                        root: NodeSelector::Node(node.key()),
                    },
                    _ => {
                        return Err(ViewDocumentError::Incompatible(
                            InspectCause::IncompatibleSelection {
                                selector: view.name().to_owned(),
                            },
                        ))
                    }
                }
            }
        };
        Ok(BoundQuery {
            subject,
            options: self.options,
        })
    }
}

#[cfg(test)]
#[path = "query_tests.rs"]
mod tests;
