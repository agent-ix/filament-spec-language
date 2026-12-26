// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! FR-297 typed views over checked package and result data.
//!
//! Inspection only projects values produced by the compiler or an engine. It
//! does not parse rendered text, read package bytes, rerun a producer, or
//! confer package authority on a selector.

use alloc::{string::String, vec::Vec};
use core::fmt;
use filament_contract_model::CheckedNodeId;
use filament_exact::{Cancel, NodeKey};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use filament_semantic_value::provenance::OccurrenceKey;
#[cfg(test)]
use fsl_foundation::diagnostic::Staged;
use fsl_foundation::{
    diagnostic::{LimitExceeded, StageFailure},
    setting::Setting,
    source::provenance::{SourceRegion, UnresolvedOccurrence},
};
use fsl_package::CheckedPackage;
use fsl_package_base::Emission;
use fsl_semantics::check::{RequirementRecord, SemanticNode};
use ix_trace_rs::implements;
use query::OmittedEntry;

extern crate alloc;

/// FR-286: the typed refusal pairs produced by inspection.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[
    fsl_foundation::diagnostic::CatalogCode::new("inspection_refused", "unknown-node"),
    fsl_foundation::diagnostic::CatalogCode::new("inspection_refused", "unknown-occurrence"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "inspection_refused",
        "source-correspondence-unresolved",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("inspection_refused", "incompatible-selection"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "inspection_refused",
        "unavailable-retained-content",
    ),
    fsl_foundation::diagnostic::CatalogCode::new(
        "invalid_render_context",
        "unsupported-render-form",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "input-bytes-exceeded"),
];

/// The inspection operation's cumulative materialized-entry limit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InspectLimits {
    /// Maximum number of selected collection entries in one view.
    pub max_view_entries: u64,
}

impl Default for InspectLimits {
    fn default() -> Self {
        Self {
            max_view_entries: 10_000_000,
        }
    }
}

impl From<&fsl_replay::CallerLimits> for InspectLimits {
    fn from(limits: &fsl_replay::CallerLimits) -> Self {
        Self {
            max_view_entries: limits.inspect_max_view_entries,
        }
    }
}

/// Why an inspection request cannot produce its selected typed view.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InspectCause {
    /// The selected checked package has no node with this key.
    UnknownNode {
        /// The node selector that was not in the checked package.
        selector: String,
    },
    /// The node exists but the requested role and ordinal are absent.
    UnknownOccurrence {
        /// The occurrence selector that was not in the checked package map.
        selector: String,
    },
    /// The input and requested view do not have a compatible typed pairing.
    IncompatibleSelection {
        /// The requested view selector.
        selector: String,
    },
    /// No retained state graph was supplied by its producer.
    UnavailableRetainedContent,
    /// The checked node has no source correspondence in the associated map.
    SourceCorrespondence {
        /// The node or occurrence selector that did not resolve.
        selector: String,
    },
}

/// An inspection refusal or a bounded operation stop.
#[derive(Debug)]
pub enum InspectFailure<C = InspectCause> {
    /// The inspection stage refused or reached its entry limit.
    Stage(StageFailure<C>),
    /// A bounded identity or value operation stopped.
    Stop(filament_exact::Stop),
}

impl<C> From<StageFailure<C>> for InspectFailure<C> {
    fn from(failure: StageFailure<C>) -> Self {
        Self::Stage(failure)
    }
}

impl<C> From<filament_exact::Stop> for InspectFailure<C> {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stop(stop)
    }
}

pub(crate) fn node_selector_text(
    key: &NodeKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<String, filament_exact::Stop> {
    Ok(
        fsl_foundation::node_wire::node_key_to_text(key, bounds, storage)?
            .as_str()
            .into(),
    )
}

impl CatalogCoded for InspectCause {
    fn catalog_code(&self) -> CatalogCode {
        match self {
            Self::UnknownNode { .. } => CatalogCode::new("inspection_refused", "unknown-node"),
            Self::UnknownOccurrence { .. } => {
                CatalogCode::new("inspection_refused", "unknown-occurrence")
            }
            Self::SourceCorrespondence { .. } => {
                CatalogCode::new("inspection_refused", "source-correspondence-unresolved")
            }
            Self::IncompatibleSelection { .. } => {
                CatalogCode::new("inspection_refused", "incompatible-selection")
            }
            Self::UnavailableRetainedContent => {
                CatalogCode::new("inspection_refused", "unavailable-retained-content")
            }
        }
    }

    fn catalog_fields(&self) -> Option<alloc::collections::BTreeMap<&'static str, String>> {
        let mut fields = alloc::collections::BTreeMap::new();
        match self {
            Self::UnavailableRetainedContent => {}
            Self::IncompatibleSelection { selector } => {
                fields.insert("selector", selector.clone());
            }
            Self::UnknownNode { selector }
            | Self::UnknownOccurrence { selector }
            | Self::SourceCorrespondence { selector } => {
                fields.insert("selector", selector.clone());
            }
        }
        Some(fields)
    }
}

impl fmt::Display for InspectCause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IncompatibleSelection { selector } => {
                write!(f, "input is incompatible with the {selector} view")
            }
            Self::UnavailableRetainedContent => f.write_str("the producer retained no state graph"),
            Self::UnknownNode { selector } => write!(f, "unknown node {selector}"),
            Self::UnknownOccurrence { selector } => write!(f, "unknown occurrence {selector}"),
            Self::SourceCorrespondence { selector } => {
                write!(f, "source correspondence for {selector} is unavailable")
            }
        }
    }
}

/// A package-scoped node selector. Printed names are deliberately absent.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NodeSelector {
    /// Select the checked node identity.
    Node(NodeKey),
    /// Select one mapped occurrence by its checked identity, role and ordinal.
    Occurrence(OccurrenceKey),
}

/// A source-map occurrence and all regions in their stored order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OccurrenceView<'a> {
    /// The occurrence identity.
    pub key: OccurrenceKey,
    /// The occurrence's regions, preserving order and multiplicity.
    pub regions: &'a [SourceRegion],
}

/// A node projected from a checked package.
#[derive(Clone, Debug)]
pub(crate) struct NodeView<'a> {
    /// The checked semantic node.
    pub node: &'a SemanticNode,
    /// All mapped source occurrences, separately keyed.
    pub occurrences: Vec<OccurrenceView<'a>>,
    /// Requirement records attached to the node's mapped occurrences.
    pub requirements: Vec<(&'a OccurrenceKey, &'a RequirementRecord)>,
}

/// A typed view of the checked package and its own emitted metadata.
#[derive(Clone, Debug)]
pub(crate) struct PackageView<'a> {
    /// Dependency closure, by library name in ascending order.
    pub dependencies: Vec<(fsl_semantics::library::LibraryName, &'a CheckedPackage)>,
    /// Selected domain models, in checked declaration order.
    pub model_selections: &'a [filament_checked::model::domain_package::DomainPackageRef],
    /// Exported declaration nodes from the checked semantic graph.
    pub exports: Vec<&'a SemanticNode>,
    /// Per-item requirement records retained by S3.
    pub requirements: Vec<(&'a OccurrenceKey, &'a RequirementRecord)>,
    /// The exact typed v2 capability report retained by the emitter.
    pub capability_report: &'a [filament_contract_model::CheckedCapability],
}

/// A successful inspection result. The variants retain their owning types.
#[derive(Debug)]
pub(crate) enum View<'a, S = (), T = (), F = ()> {
    /// A checked package view.
    Package(PackageView<'a>),
    /// A checked node view.
    Node(NodeView<'a>),
    /// A terminal outcome.
    Outcome(OutcomeView<'a>),
    /// A scalar counterexample.
    Counterexample(CounterexampleView<'a>),
    TraceCounterexample(counterexample_view::TraceCounterexampleView<'a>),
    /// A finite trace or lasso.
    Trace(TraceView<'a>),
    /// A retained state graph.
    StateGraph(StateGraphView<'a, S, T, F>),
    /// A model-check state graph and its completion status.
    ModelCheckStateGraph(ModelCheckStateGraphView<'a>),
}

pub mod query;
mod result_views;
#[cfg(test)]
pub(crate) use result_views::{inspect_outcome, inspect_state_graph};
#[cfg(test)]
pub(crate) use result_views::{AssignmentView, TracePositionView};
pub(crate) use result_views::{
    CounterexampleView, ModelCheckStateGraphView, OutcomeView, StateGraphView, TraceView,
};

mod fault;
mod counterexample_operations;
mod counterexample_text;
mod counterexample_view;
pub use counterexample_operations::CounterexampleOperations;
pub use counterexample_text::counterexample_lines;
mod render;
pub(crate) use render::render_view;
pub use render::{render_outcome, stage_word, RenderCause, RenderForm, RenderSources, Rendered};

/// Inspect a checked package, using the package's typed emission metadata.
#[cfg(test)]
pub(crate) fn inspect_package<'a>(
    package: &'a CheckedPackage,
    emission: &'a Emission,
    limits: InspectLimits,
    cancel: &Cancel,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Staged<View<'a>>, InspectFailure<InspectCause>> {
    let mut budget = EntryBudget::new(limits);
    package_view(package, emission, &mut budget, cancel, bounds, storage)
        .map(|view| Staged::new(View::Package(view)))
}

/// The package view, past-the-bound entries of `budget` left out and recorded.
pub(crate) fn package_view<'a>(
    package: &'a CheckedPackage,
    emission: &'a Emission,
    budget: &mut EntryBudget,
    cancel: &Cancel,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<PackageView<'a>, InspectFailure<InspectCause>> {
    check_cancel(cancel)?;
    let mut dependencies = Vec::new();
    for (identity, dependency) in package.dependencies() {
        if budget.admit(cancel, || {
            OmittedEntry::named("dependency", identity.to_string())
        })? {
            dependencies.push((identity.clone(), dependency.as_ref()));
        }
    }
    let graph = package.checker_record();
    let mut kept_models = 0;
    for model in graph.checked().model_selections() {
        if budget.admit(cancel, || {
            OmittedEntry::named("model-selection", model.identity.clone())
        })? {
            kept_models += 1;
        }
    }
    let mut exports = Vec::new();
    for node in graph.semantic_graph().nodes() {
        let node_text = node_selector_text(&node.key(), bounds, storage)?;
        if node.declaration().is_some()
            && budget.admit(cancel, || OmittedEntry::named("node", node_text))?
        {
            exports.push(node);
        }
    }
    let mut requirements = Vec::new();
    for (key, record) in graph.requirements() {
        let key_text = key.render(bounds, storage)?;
        if budget.admit(cancel, || OmittedEntry::named("requirement", key_text))? {
            requirements.push((key, record));
        }
    }
    let mut kept_capabilities = 0;
    for capability in Emission::capability_report(emission) {
        if budget.admit(cancel, || {
            OmittedEntry::named("capability", capability.feature.to_string())
        })? {
            kept_capabilities += 1;
        }
    }
    Ok(PackageView {
        dependencies,
        model_selections: &graph.checked().model_selections()[..kept_models],
        exports,
        requirements,
        capability_report: &Emission::capability_report(emission)[..kept_capabilities],
    })
}

/// Inspect one checked node or source occurrence without reparsing source.
#[cfg(test)]
pub(crate) fn inspect_node<'a>(
    package: &'a CheckedPackage,
    emission: &'a Emission,
    selector: &NodeSelector,
    limits: InspectLimits,
    cancel: &Cancel,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Staged<View<'a>>, InspectFailure<InspectCause>> {
    let mut budget = EntryBudget::new(limits);
    node_view(
        package,
        emission,
        selector,
        &mut budget,
        cancel,
        bounds,
        storage,
    )
    .map(|view| Staged::new(View::Node(view)))
}

/// Keep one occurrence and its regions that `budget` admits, and record the
/// rest as the frontier.
fn take_occurrence<'a>(
    key: &OccurrenceKey,
    regions: &'a [SourceRegion],
    budget: &mut EntryBudget,
    cancel: &Cancel,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<OccurrenceView<'a>>, InspectFailure<InspectCause>> {
    let node_text = fsl_foundation::node_wire::node_key_to_text(key.node(), bounds, storage)?;
    let key_text = alloc::format!(
        "({}, {}, {})",
        node_text.as_str(),
        key.origin().role().as_str(),
        key.origin().ordinal(),
    );
    let kept = budget.admit(cancel, || OmittedEntry::named("occurrence", key_text))?;
    let mut kept_regions = 0;
    for region in regions {
        let omitted = OmittedEntry::region(
            alloc::format!(
                "({}, {}, {})",
                node_text.as_str(),
                key.origin().role().as_str(),
                key.origin().ordinal(),
            ),
            region,
        );
        let admitted = budget.admit(cancel, || omitted)?;
        if kept && admitted {
            kept_regions += 1;
        }
    }
    Ok(kept.then(|| OccurrenceView {
        key: key.clone(),
        regions: &regions[..kept_regions],
    }))
}

/// The node view, past-the-bound entries of `budget` left out and recorded.
pub(crate) fn node_view<'a>(
    package: &'a CheckedPackage,
    emission: &'a Emission,
    selector: &NodeSelector,
    budget: &mut EntryBudget,
    cancel: &Cancel,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<NodeView<'a>, InspectFailure<InspectCause>> {
    node_view_with_source_map(
        package,
        emission,
        Emission::source_map(emission),
        selector,
        budget,
        cancel,
        bounds,
        storage,
    )
}

#[implements("FR-297-AC-5")]
fn node_view_with_source_map<'a>(
    package: &'a CheckedPackage,
    emission: &'a Emission,
    source_map: &'a fsl_foundation::source::provenance::PackageSourceMap,
    selector: &NodeSelector,
    budget: &mut EntryBudget,
    cancel: &Cancel,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<NodeView<'a>, InspectFailure<InspectCause>> {
    check_cancel(cancel)?;
    let graph = package.checker_record();
    let (node_key, selected_occurrence) = match selector {
        NodeSelector::Node(key) => (key, None),
        NodeSelector::Occurrence(key) => (key.node(), Some(key)),
    };
    let node_text = node_selector_text(node_key, bounds, storage)?;
    let owned_node =
        fsl_foundation::node_wire::node_key_from_view(node_key.view(), bounds, storage)?;
    let Some(node) = graph.semantic_graph().node(owned_node) else {
        return Err(StageFailure::Refused(InspectCause::UnknownNode {
            selector: node_text,
        })
        .into());
    };
    let mut omitted_match = false;
    for omitted in emission.omitted() {
        if id_names_key(&omitted.node, node_key, bounds, storage)? {
            omitted_match = true;
            break;
        }
    }
    if omitted_match {
        return Err(StageFailure::Refused(InspectCause::SourceCorrespondence {
            selector: node_text.clone(),
        })
        .into());
    }
    let mut occurrences = Vec::new();
    match selected_occurrence {
        Some(key) => match source_map.regions(key) {
            Some(regions) => {
                occurrences.extend(take_occurrence(
                    key, regions, budget, cancel, bounds, storage,
                )?);
            }
            None => {
                let cause = if source_map.occurrences(node_key).next().is_some() {
                    InspectCause::UnknownOccurrence {
                        selector: key.render(bounds, storage)?,
                    }
                } else {
                    InspectCause::SourceCorrespondence {
                        selector: key.render(bounds, storage)?,
                    }
                };
                return Err(StageFailure::Refused(cause).into());
            }
        },
        None => {
            let mut found = false;
            for (key, regions) in source_map.occurrences(node_key) {
                found = true;
                occurrences.extend(take_occurrence(
                    key, regions, budget, cancel, bounds, storage,
                )?);
            }
            if !found {
                return Err(StageFailure::Refused(InspectCause::SourceCorrespondence {
                    selector: node_text,
                })
                .into());
            }
        }
    }
    let selected = occurrences
        .iter()
        .map(|occurrence| occurrence.key.clone())
        .collect::<alloc::collections::BTreeSet<_>>();
    let mut requirements = Vec::new();
    for (key, record) in graph.requirements() {
        let key_text = key.render(bounds, storage)?;
        if selected.contains(key)
            && budget.admit_uncharged(|| OmittedEntry::named("requirement", key_text))
        {
            requirements.push((key, record));
        }
    }
    Ok(NodeView {
        node,
        occurrences,
        requirements,
    })
}

pub(crate) fn check_cancel<C>(cancel: &Cancel) -> Result<(), StageFailure<C>> {
    if let Some(cause) = cancel.cause() {
        Err(StageFailure::Cancelled(cause))
    } else {
        Ok(())
    }
}

/// The cumulative entry budget of one view. It always enforces the resource
/// limit (`inspect.max_view_entries`); a query's `bound` is a second, soft
/// counter that leaves later entries out of the view and records them as the
/// frontier instead of stopping.
pub(crate) struct EntryBudget {
    bound: u64,
    used: u64,
    frontier: Option<Frontier>,
}

struct Frontier {
    bound: u64,
    kept: u64,
    omitted: Vec<OmittedEntry>,
}

impl EntryBudget {
    pub(crate) fn new(limits: InspectLimits) -> Self {
        Self {
            bound: limits.max_view_entries,
            used: 0,
            frontier: None,
        }
    }

    /// A budget that keeps at most `bound` entries and records the rest.
    pub(crate) fn bounded(limits: InspectLimits, bound: u64) -> Self {
        Self {
            frontier: Some(Frontier {
                bound,
                kept: 0,
                omitted: Vec::new(),
            }),
            ..Self::new(limits)
        }
    }

    pub(crate) fn charge<C>(&mut self, cancel: &Cancel) -> Result<(), StageFailure<C>> {
        if let Some(cause) = cancel.cause() {
            return Err(StageFailure::Cancelled(cause));
        }
        let next = u128::from(self.used) + 1;
        if next > u128::from(self.bound) {
            return Err(StageFailure::Limit(LimitExceeded::new(
                Setting::InspectMaxViewEntries,
                self.bound,
                next,
            )));
        }
        self.used += 1;
        Ok(())
    }

    /// Charge one entry against the resource limit, then report whether the
    /// query's bound keeps it. An entry past the bound is charged and its
    /// identity, from `omit`, joins the frontier.
    pub(crate) fn admit<C>(
        &mut self,
        cancel: &Cancel,
        omit: impl FnOnce() -> OmittedEntry,
    ) -> Result<bool, StageFailure<C>> {
        self.charge(cancel)?;
        Ok(self.admit_uncharged(omit))
    }

    /// Report whether the query's bound keeps an entry the resource limit
    /// does not count.
    pub(crate) fn admit_uncharged(&mut self, omit: impl FnOnce() -> OmittedEntry) -> bool {
        match &mut self.frontier {
            None => true,
            Some(frontier) if frontier.kept < frontier.bound => {
                frontier.kept += 1;
                true
            }
            Some(frontier) => {
                frontier.omitted.push(omit());
                false
            }
        }
    }

    /// The entries the bound left out, in the order they were met.
    pub(crate) fn into_omitted(self) -> Vec<OmittedEntry> {
        self.frontier
            .map(|frontier| frontier.omitted)
            .unwrap_or_default()
    }
}

/// Convert a source-map lookup failure without changing its identity.
pub fn unresolved_cause(error: UnresolvedOccurrence, selector: &str) -> InspectCause {
    match error {
        UnresolvedOccurrence::UnknownNode(_) => InspectCause::UnknownNode {
            selector: selector.into(),
        },
        UnresolvedOccurrence::UnknownOccurrence(_) => InspectCause::UnknownOccurrence {
            selector: selector.into(),
        },
    }
}

/// Whether the omitted node's structural id `id` (it is in no graph, so it
/// holds no index segment) names the same node as `key`.
fn id_names_key(
    id: &CheckedNodeId,
    key: &NodeKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<bool, filament_exact::Stop> {
    match fsl_package_base::wire_id::structural_key(id, bounds, storage) {
        Ok(named) => Ok(named == *key),
        Err(fsl_package_base::wire_id::WireIdError::Stopped(stop)) => Err(stop),
        Err(_) => Ok(false),
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::{
        inspect_node, inspect_outcome, inspect_package, node_view_with_source_map, EntryBudget,
        InspectCause, InspectLimits, NodeSelector, View,
    };
    use filament_exact::{Cancel, CancelCause, Location, NodeKey, Origin, Role};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_foundation::{diagnostic::StageFailure, setting::Setting};
    use fsl_semantics::check::PackageDeclarations;
    use ix_trace_rs::trace;

    fn fixture_node(name: &str) -> NodeKey {
        NodeKey::construct(
            "fixture".to_owned(),
            vec![filament_exact::PathSegment::Text(name.to_owned())],
            0,
            fsl_replay::test_support::fixture_bounds(),
            fsl_replay::test_support::fixture_storage(),
        )
        .expect("a fixture node key is admitted")
    }

    pub(crate) fn emitted_spine_package() -> (
        fsl_package::CheckedPackage,
        alloc::sync::Arc<fsl_package_base::Emission>,
    ) {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        const FIXTURE: &[u8] = include_bytes!("../../tests/fixtures/spine-compile.native");
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("agent-ix", "test:inspect"),
            "program.native",
            FIXTURE,
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 admits the checked-package fixture");
        assert_eq!(parsed.diagnostics(), []);
        let raw = parsed.source().reference().clone();
        let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the checked-package fixture");
        let fixture = fsl_replay::test_support::prelude::FixtureContext::new();
        let graph = PackageDeclarations::assemble(
            raw,
            "checked-package-fixture".into(),
            unit,
            fsl_semantics::model::intake::SelectedModels::default(),
            Vec::new(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the fixture assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the fixture checks");
        let package = fsl_package::CheckedPackage::link(graph);
        let emission = fsl_package::emit(
            &package,
            &fsl_package::EmitRequest::new(fsl_package_base::EmitLimits::new(1 << 32)),
        )
        .expect("the fixture emits");
        assert!(emission.omitted().is_empty());
        (package, emission)
    }

    #[trace("TC-782", "FR-297-AC-1")]
    #[test]
    fn package_view_preserves_package_metadata() {
        let (package, emission) = emitted_spine_package();
        let fixture = fsl_replay::test_support::prelude::FixtureContext::new();
        let result = inspect_package(
            &package,
            &emission,
            InspectLimits::default(),
            &Cancel::new(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("a checked package with its own emission is inspectable");
        let View::Package(view) = result.value() else {
            panic!("package request gives package view");
        };
        assert_eq!(view.dependencies.len(), package.dependencies().len());
        assert_eq!(view.model_selections, package.checked().model_selections());
        assert_eq!(
            view.exports.len(),
            package
                .checker_record()
                .semantic_graph()
                .nodes()
                .filter(|node| node.declaration().is_some())
                .count()
        );
        assert_eq!(
            view.requirements.len(),
            package.checker_record().requirements().len()
        );
        assert_eq!(
            view.capability_report,
            fsl_package_base::Emission::capability_report(&emission)
        );
        let selected_entries = (view.dependencies.len()
            + view.model_selections.len()
            + view.exports.len()
            + view.requirements.len()
            + view.capability_report.len()) as u64;
        assert!(selected_entries > 0);
        assert!(inspect_package(
            &package,
            &emission,
            InspectLimits {
                max_view_entries: selected_entries,
            },
            &Cancel::new(),
            fixture.bounds(),
            fixture.storage(),
        )
        .is_ok());
        assert!(matches!(
            inspect_package(
                &package,
                &emission,
                InspectLimits {
                    max_view_entries: selected_entries - 1,
                },
                &Cancel::new(),
                fixture.bounds(),
                fixture.storage(),
            ),
            Err(super::InspectFailure::Stage(StageFailure::Limit(limit)))
                if limit.setting() == Setting::InspectMaxViewEntries
                    && limit.configured_bound() == selected_entries - 1
                    && limit.actual() == u128::from(selected_entries)
        ));
    }

    #[trace("TC-782", "FR-297-AC-2", "FR-297-AC-5")]
    #[test]
    fn node_view_uses_checked_identity_and_unknown_node_refusal_is_typed() {
        let (package, emission) = emitted_spine_package();
        let fixture = fsl_replay::test_support::prelude::FixtureContext::new();
        let node = package
            .checker_record()
            .semantic_graph()
            .nodes()
            .find(|node| {
                node.declaration()
                    .is_some_and(|name| name.last().is_some_and(|part| part.as_str() == "seven"))
            })
            .expect("fixture declares seven");
        let node_key = node.key();
        let result = inspect_node(
            &package,
            &emission,
            &NodeSelector::Node(node_key.clone()),
            InspectLimits::default(),
            &Cancel::new(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("a checked node with emitted correspondence is inspectable");
        let View::Node(view) = result.value() else {
            panic!("node request gives node view");
        };
        assert_eq!(view.node.key(), node_key);
        assert!(!view.occurrences.is_empty());
        assert!(view
            .occurrences
            .iter()
            .all(|occurrence| !occurrence.regions.is_empty()));
        assert!(view
            .occurrences
            .iter()
            .all(|occurrence| occurrence.key.node() == &node_key));
        let selected_entries = view
            .occurrences
            .iter()
            .map(|occurrence| 1 + occurrence.regions.len())
            .sum::<usize>() as u64;
        assert!(inspect_node(
            &package,
            &emission,
            &NodeSelector::Node(node_key.clone()),
            InspectLimits {
                max_view_entries: selected_entries,
            },
            &Cancel::new(),
            fixture.bounds(),
            fixture.storage(),
        )
        .is_ok());
        assert!(matches!(
            inspect_node(
                &package,
                &emission,
                &NodeSelector::Node(node_key.clone()),
                InspectLimits {
                    max_view_entries: selected_entries - 1,
                },
                &Cancel::new(),
                fixture.bounds(),
                fixture.storage(),
            ),
            Err(super::InspectFailure::Stage(StageFailure::Limit(limit)))
                if limit.setting() == Setting::InspectMaxViewEntries
                    && limit.actual() == u128::from(selected_entries)
        ));

        let absent = fixture_node("absent");
        let refusal = inspect_node(
            &package,
            &emission,
            &NodeSelector::Node(absent.clone()),
            InspectLimits::default(),
            &Cancel::new(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect_err("unknown checked identity refuses");
        let absent_text = super::node_selector_text(&absent, fixture.bounds(), fixture.storage())
            .expect("fixture identity text is bounded");
        assert!(matches!(
            refusal,
            super::InspectFailure::Stage(StageFailure::Refused(InspectCause::UnknownNode { selector }))
                if selector == absent_text
        ));

        let absent_occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
            node_key.clone(),
            Origin::construct(
                Role::construct("missing-role".into(), fixture.bounds(), fixture.storage())
                    .expect("fixture role is bounded"),
                0,
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("fixture origin is bounded"),
        );
        let refusal = inspect_node(
            &package,
            &emission,
            &NodeSelector::Occurrence(absent_occurrence),
            InspectLimits::default(),
            &Cancel::new(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect_err("absent occurrence on a known node refuses separately");
        assert!(matches!(
            refusal,
            super::InspectFailure::Stage(StageFailure::Refused(
                InspectCause::UnknownOccurrence { .. }
            ))
        ));
    }

    /// FR-297-AC-5: selecting a node preserves all its mapped occurrences;
    /// selecting one occurrence returns only its regions in source-map order.
    #[trace("TC-782", "FR-297-AC-5")]
    #[test]
    fn node_and_occurrence_selections_preserve_mapped_regions() {
        let (package, emission) = emitted_spine_package();
        let fixture = fsl_replay::test_support::prelude::FixtureContext::new();
        let graph = package.checker_record().semantic_graph();
        let node_key = graph
            .nodes()
            .find(|node| {
                node.declaration()
                    .is_some_and(|name| name.last().is_some_and(|part| part.as_str() == "seven"))
            })
            .expect("fixture declares seven")
            .key();
        let raw =
            fsl_foundation::source::provenance::RawSourceRef::new("tests", "multi-region").unwrap();
        let region = |start, end| {
            fsl_foundation::source::provenance::SourceRegion::new(raw.clone(), start, end).unwrap()
        };
        let repeated = region(1, 4);
        let first = filament_semantic_value::provenance::OccurrenceKey::new(
            node_key.clone(),
            Origin::construct(
                Role::construct("primary".into(), fixture.bounds(), fixture.storage())
                    .expect("fixture role is bounded"),
                0,
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("fixture origin is bounded"),
        );
        let second = filament_semantic_value::provenance::OccurrenceKey::new(
            node_key.clone(),
            Origin::construct(
                Role::construct("secondary".into(), fixture.bounds(), fixture.storage())
                    .expect("fixture role is bounded"),
                1,
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("fixture origin is bounded"),
        );
        let expected_regions = [repeated.clone(), repeated.clone()];
        let second_regions = [region(6, 10)];
        let source_map = fsl_foundation::source::provenance::PackageSourceMap::from_entries([
            (first.clone(), expected_regions.to_vec()),
            (second.clone(), second_regions.to_vec()),
        ])
        .expect("the synthetic source map has distinct occurrences");

        let mut budget = EntryBudget::new(InspectLimits::default());
        let all = node_view_with_source_map(
            &package,
            &emission,
            &source_map,
            &NodeSelector::Node(node_key.clone()),
            &mut budget,
            &Cancel::new(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("node selection is inspectable");
        assert_eq!(all.occurrences.len(), 2);
        assert_eq!(all.occurrences[0].key, first);
        assert_eq!(all.occurrences[0].regions, expected_regions.as_slice());
        assert_eq!(all.occurrences[1].key, second);
        assert_eq!(all.occurrences[1].regions, second_regions.as_slice());

        let mut budget = EntryBudget::new(InspectLimits::default());
        let one = node_view_with_source_map(
            &package,
            &emission,
            &source_map,
            &NodeSelector::Occurrence(first.clone()),
            &mut budget,
            &Cancel::new(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("occurrence selection is inspectable");
        assert_eq!(one.occurrences.len(), 1);
        assert_eq!(one.occurrences[0].key, first);
        assert_eq!(one.occurrences[0].regions, expected_regions.as_slice());

        for absent in [
            filament_semantic_value::provenance::OccurrenceKey::new(
                node_key.clone(),
                Origin::construct(
                    Role::construct("missing-role".into(), fixture.bounds(), fixture.storage())
                        .expect("fixture role is bounded"),
                    0,
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("fixture origin is bounded"),
            ),
            filament_semantic_value::provenance::OccurrenceKey::new(
                node_key.clone(),
                Origin::construct(
                    Role::construct("primary".into(), fixture.bounds(), fixture.storage())
                        .expect("fixture role is bounded"),
                    u64::MAX,
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("fixture origin is bounded"),
            ),
        ] {
            let mut budget = EntryBudget::new(InspectLimits::default());
            assert!(matches!(
                node_view_with_source_map(
                    &package,
                    &emission,
                    &source_map,
                    &NodeSelector::Occurrence(absent),
                    &mut budget,
                    &Cancel::new(),
                    fixture.bounds(),
                    fixture.storage(),
                ),
                Err(super::InspectFailure::Stage(StageFailure::Refused(
                    InspectCause::UnknownOccurrence { .. }
                )))
            ));
        }
    }

    #[trace("TC-782", "FR-297-AC-4", "FR-297-AC-6")]
    #[test]
    fn outcome_occurrence_locus_resolves_through_its_emission_map() {
        let (package, emission) = emitted_spine_package();
        let fixture = fsl_replay::test_support::prelude::FixtureContext::new();
        let node = package
            .checker_record()
            .semantic_graph()
            .nodes()
            .find(|node| node.declaration().is_some())
            .expect("fixture has a declared node");
        let key = emission
            .source_map()
            .occurrences(&node.key())
            .next()
            .expect("the declaration has a mapped occurrence")
            .0
            .clone();
        let location = Location::construct(
            node.key(),
            key.origin().clone(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("fixture location is bounded");
        let locus = fsl_foundation::diagnostic::Locus::Occurrence(location);
        let diagnostic = fsl_replay::OutcomeDiagnostic::new(
            None,
            "inspection_fixture",
            Some(
                fsl_replay::OutcomeLocus::of(&locus, fixture.bounds(), fixture.storage())
                    .expect("fixture occurrence locus text is bounded"),
            ),
            "fixture",
        );
        let document = fsl_replay::OutcomeDocument::new(
            fsl_replay::Operation::Analyze,
            None,
            filament_semantic_value::catalog::Category::Success,
        )
        .with_diagnostics(vec![diagnostic]);
        let result = inspect_outcome(
            &document,
            &[Some(key.clone())],
            Some(&emission),
            InspectLimits::default(),
            &Cancel::new(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the occurrence resolves through the associated emission");
        let View::Outcome(view) = result.value() else {
            panic!("outcome request gives outcome view");
        };
        assert_eq!(view.loci[0].0, document.diagnostics()[0].locus().cloned());
        assert_eq!(
            view.loci[0].1,
            fsl_package_base::Emission::source_map(&emission)
                .regions(&key)
                .unwrap()
        );

        assert!(matches!(
            inspect_outcome(
                &document,
                &[Some(
                    filament_semantic_value::provenance::OccurrenceKey::new(
                        fixture_node("absent"),
                        key.origin().clone(),
                    )
                )],
                Some(&emission),
                InspectLimits::default(),
                &Cancel::new(),
                fixture.bounds(),
                fixture.storage(),
            ),
            Err(super::InspectFailure::Stage(StageFailure::Refused(
                InspectCause::IncompatibleSelection { .. }
            )))
        ));
    }

    /// FR-297-AC-8: terminal outcome inspection keeps the source document's
    /// disposition, record data, catalog diagnostics and trust basis intact.
    #[trace("TC-782", "FR-297-AC-8")]
    #[test]
    fn terminal_outcome_views_preserve_each_terminal_record() {
        use fsl_foundation::stop_record::{StopCause, StopRecord};
        use fsl_replay::{
            IncompleteCause, Operation, OutcomeDiagnostic, OutcomeDocument, OutcomeItem,
            RequestIndex, TerminalRecord, UnavailabilityCause,
        };
        let fixture = fsl_replay::test_support::prelude::FixtureContext::new();

        let backend = || fsl_foundation::BackendId::new("fixture");
        let terminal = |mut record: TerminalRecord| OutcomeItem::from_terminal(&mut record);
        let documents = [
            OutcomeDocument::new(
                Operation::Check,
                None,
                filament_semantic_value::catalog::Category::Refusal,
            )
            .with_diagnostics(vec![OutcomeDiagnostic::new(
                Some("type-mismatch"),
                "ill_typed",
                Some(fsl_replay::OutcomeLocus::Region {
                    source: fsl_foundation::source::provenance::RawSourceRef::new(
                        "tests", "terminal",
                    )
                    .unwrap(),
                    start: 2,
                    end: 5,
                }),
                "bad type",
            )]),
            OutcomeDocument::new(
                Operation::Prove,
                None,
                filament_semantic_value::catalog::Category::Incomplete,
            )
            .with_items(vec![terminal(TerminalRecord::incomplete(
                RequestIndex::new(0),
                backend(),
                IncompleteCause::Stopped {
                    stop: Box::new(StopRecord {
                        cause: StopCause::Deadline,
                        setting: Some("deadline"),
                        bound: None,
                        needed: None,
                        location: None,
                        call_stack: Vec::new(),
                        position: None,
                        steps: None,
                    }),
                },
            ))]),
            OutcomeDocument::new(
                Operation::Prove,
                None,
                filament_semantic_value::catalog::Category::Unsupported,
            )
            .with_items(vec![terminal(TerminalRecord::unsupported(
                RequestIndex::new(0),
                backend(),
                UnavailabilityCause::BackendAbsent,
            ))]),
            OutcomeDocument::new(
                Operation::Prove,
                None,
                filament_semantic_value::catalog::Category::Success,
            )
            .with_items(vec![terminal(TerminalRecord::proved_by_provider(
                RequestIndex::new(0),
                backend(),
                fsl_replay::Certification::Trusted,
            ))]),
        ];

        for document in documents {
            let occurrence_keys = vec![None; document.diagnostics().len()];
            let result = inspect_outcome(
                &document,
                &occurrence_keys,
                None,
                InspectLimits::default(),
                &Cancel::new(),
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("a terminal record can be inspected");
            let View::Outcome(view) = result.value() else {
                panic!("outcome request returns an outcome view");
            };
            assert!(core::ptr::eq(view.document, &document));
            assert_eq!(view.document.category(), document.category());
        }
    }

    #[trace("TC-1168", "FR-297-AC-10")]
    #[test]
    fn entry_limit_accepts_exact_and_refuses_one_over_with_inspection_setting() {
        let cancel = Cancel::new();
        let mut exact = EntryBudget::new(InspectLimits {
            max_view_entries: 2,
        });
        exact.charge::<()>(&cancel).unwrap();
        exact.charge::<()>(&cancel).unwrap();
        assert!(
            matches!(exact.charge::<()>(&cancel), Err(StageFailure::Limit(limit))
            if limit.setting() == Setting::InspectMaxViewEntries
                && limit.configured_bound() == 2
                && limit.actual() == 3)
        );
    }

    #[trace("TC-1168", "FR-297-AC-10")]
    #[test]
    fn zero_limit_accepts_empty_and_refuses_first_entry() {
        let cancel = Cancel::new();
        let configured = fsl_replay::CallerLimits::from_operands(["inspect.max_view_entries=0"])
            .expect("the settings operation accepts the inspection setting");
        assert_eq!(InspectLimits::from(&configured).max_view_entries, 0);
        let mut zero = EntryBudget::new(InspectLimits {
            max_view_entries: 0,
        });
        assert!(
            matches!(zero.charge::<()>(&cancel), Err(StageFailure::Limit(limit))
            if limit.configured_bound() == 0 && limit.actual() == 1)
        );
    }

    #[trace("TC-1168", "FR-297-AC-10")]
    #[test]
    fn precancelled_handle_stops_entry_charging() {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let mut budget = EntryBudget::new(InspectLimits::default());
        assert!(matches!(
            budget.charge::<()>(&cancel),
            Err(StageFailure::Cancelled(_))
        ));
    }
}
