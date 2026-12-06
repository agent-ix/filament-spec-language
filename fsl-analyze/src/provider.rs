// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-280's in-process provider boundary over the same admitted analyze request.

use crate::analyze::{
    analyze_bound, AnalyzeLimits, AnalyzeRefusal, Engines, ItemCounterexample, NegotiatedItem,
    SourceProvision, SubjectBinding,
};
use filament_exact::Cancel;
use filament_semantic_value::catalog::CatalogCode;
use fsl_foundation::diagnostic::{Code, StageFailure};
use fsl_package::CheckedPackage;
use fsl_replay::CertificationPolicy;
use fsl_replay::ToolFailure;
use fsl_replay::{DeclineCode, ProofRefusalCause, TerminalRecord};
pub use fsl_replay::{
    HybridAnswer, HybridProvider, HybridSolveRequest, HybridVerdict, OptionRefusal,
    UnsupportedConstruct,
};
use std::collections::BTreeMap;

use filament_exact::NodeKey;
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, ProofBound};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::{EmitLimits, EmittedPackage};
use fsl_replay::planner::{interface_mismatch, InterfaceMismatch};
use fsl_replay::value_check::{Selection, ValueTarget};
use fsl_replay::{Certification, InconclusiveCause, Value};
use fsl_route::request::{ExtentClassification, ItemKind, RequirementItem};
use fsl_route::{BackendDescriptor, CandidateOutcome, ProviderOrigin, Registry};
use fsl_semantics::check::wire_id::WireGraph;
use fsl_semantics::check::Capability;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

use crate::analyze::{AnalyzeItem, Engine, EngineReport, Refusal};
use crate::claim_family::claim_family;
use crate::value_check::{
    confirm_reported, manifest, ValueCounterexample, ValueRefusal, ValueReport,
};

/// Records and reproduced counterexamples for one provider request.
#[derive(Debug)]
pub struct ProviderResults {
    /// One terminal record per requested item, in input order.
    pub records: Vec<TerminalRecord>,
    /// Exactly one reproduced counterexample for each refuted record.
    pub counterexamples: Vec<ItemCounterexample>,
    /// Diagnostics admitted from provider results, associated with their item indices.
    pub diagnostics: Vec<(RequestIndex, fsl_replay::OutcomeDiagnostic)>,
    /// One request-scoped output owner shared by repeated document projections.
    output_admission: std::cell::RefCell<fsl_foundation::budget::OutputAdmission>,
}

impl ProviderResults {
    /// Project the requested original terminal item under this request's
    /// existing output owner. An absent request index returns `None`.
    ///
    /// # Errors
    /// Preserves the canonical item projection or output-admission refusal.
    #[implements("FR-286-AC-14")]
    pub fn item(
        &mut self,
        index: RequestIndex,
    ) -> Result<Option<fsl_replay::OutcomeItem>, fsl_replay::OutcomeItemError> {
        let Some(record) = self
            .records
            .iter_mut()
            .find(|record| record.request_index() == index)
        else {
            return Ok(None);
        };
        let mut output_admission = self.output_admission.borrow_mut();
        crate::analyze::analyze_item(record, &self.counterexamples, &mut output_admission).map(Some)
    }

    /// The FR-286 document of these results: the one [`crate::analyze::analyze_document`]
    /// writes for the same records.
    ///
    /// # Errors
    ///
    /// As [`crate::analyze::analyze_document`].
    pub fn document(
        &mut self,
    ) -> Result<fsl_replay::OutcomeDocument, fsl_replay::OutcomeItemError> {
        let mut output_admission = self.output_admission.borrow_mut();
        crate::analyze::analyze_document(
            &mut self.records,
            &self.counterexamples,
            &mut output_admission,
        )
        .map(|document| {
            document.with_diagnostics(self.diagnostics.iter().map(|(_, d)| d.clone()).collect())
        })
    }
}

/// Run the caller's negotiated items over its checked package, source bytes
/// and subject binding. This boundary chooses no engine and reads no file.
#[allow(
    clippy::too_many_arguments,
    reason = "the public boundary takes the checked subject, its items, the engines and the caller's limits, cancellation and certification policy"
)]
#[implements("FSpec-FR-520-AC-11")]
pub fn run(
    package: &CheckedPackage,
    binding: &SubjectBinding<'_>,
    provision: &SourceProvision,
    items: &[NegotiatedItem],
    engines: &Engines,
    limits: &AnalyzeLimits,
    cancel: &Cancel,
    certification: CertificationPolicy,
) -> ProviderResults {
    let run = crate::analyze::RunInput::source(package);
    match analyze_bound(
        run,
        binding,
        provision,
        items,
        &std::collections::BTreeMap::new(),
        crate::analyze::AnalyzeExecution {
            engines,
            limits,
            cancel,
            certification,
            source_read: None,
            subjects: None,
        },
    ) {
        Ok(staged) => {
            let outcome = staged.into_value();
            ProviderResults {
                records: outcome.records,
                counterexamples: outcome.counterexamples,
                diagnostics: outcome.diagnostics,
                output_admission: std::cell::RefCell::new(
                    fsl_foundation::budget::OutputAdmission::new(
                        fsl_foundation::budget::OutputAdmissionLimits {
                            work_units: limits.accounting.work_units,
                            output_bytes: limits.emit.output_bytes,
                        },
                    ),
                ),
            }
        }
        Err(failure) => {
            let (cause, diagnostic) = match failure {
                StageFailure::Refused(AnalyzeRefusal::EffectDecision(refusal)) => (
                    Some(ProofRefusalCause::InvalidInput),
                    CatalogCode::new("invalid_runtime_input", refusal.cause().as_str()),
                ),
                StageFailure::Refused(AnalyzeRefusal::DiagnosticGrantRequired { .. }) => (
                    Some(ProofRefusalCause::InvalidInput),
                    CatalogCode::new("invalid_runtime_input", "missing-member"),
                ),
                StageFailure::Refused(AnalyzeRefusal::Provision(refusal)) => (
                    Some(ProofRefusalCause::IncompleteInput),
                    refusal.catalog_code(),
                ),
                StageFailure::Refused(AnalyzeRefusal::Package(refusal)) => (
                    Some(if refusal.code == Code::ResourceExhausted {
                        ProofRefusalCause::IncompleteInput
                    } else {
                        ProofRefusalCause::InvalidInput
                    }),
                    CatalogCode::new(refusal.code.as_str(), refusal.catalog_cause()),
                ),
                StageFailure::Refused(
                    AnalyzeRefusal::Binding(failure) | AnalyzeRefusal::Document(failure),
                ) => match failure {
                    fsl_semantics::model::observation::AdmissionFailure::Refused(record) => {
                        (Some(ProofRefusalCause::InvalidInput), record.catalog)
                    }
                    fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                        (Some(ProofRefusalCause::IncompleteInput), record.catalog)
                    }
                    fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
                        (None, fault.catalog_code())
                    }
                },
                _ => (
                    None,
                    CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                ),
            };
            let records = items
                .iter()
                .map(|item| match cause {
                    Some(cause) => TerminalRecord::disposition_declined(
                        item.item.request_index,
                        cause,
                        DeclineCode::Fsl(
                            Code::from_code(diagnostic.code()).unwrap_or(Code::RuntimeInvariant),
                        ),
                        diagnostic,
                    ),
                    None => TerminalRecord::disposition_failed(item.item.request_index, diagnostic),
                })
                .collect();
            ProviderResults {
                records,
                counterexamples: Vec::new(),
                diagnostics: Vec::new(),
                output_admission: std::cell::RefCell::new(
                    fsl_foundation::budget::OutputAdmission::new(
                        fsl_foundation::budget::OutputAdmissionLimits {
                            work_units: limits.accounting.work_units,
                            output_bytes: limits.emit.output_bytes,
                        },
                    ),
                ),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The external provider arm (FR-281 "External provider arm").
//
// A registered decision procedure outside FSL decides a `value-validity`
// item over unbounded mathematical `Integer` operands, which no in-process
// engine decides (FR-495). `analyze` owns routing, negotiation and the routed
// items (FR-635, FSpec FR-711), so it also builds the FSpec FR-331 request a
// provider decides ([`ProviderRequest`]): after every item is routed and
// negotiated, one request per backend carries the package bytes of the
// unit's own S4 emission as the strict reader admitted them back, the items
// routed to that backend, the negotiated manifest entry and the caller's
// FSpec FR-462 limits. A process provider's caller only transports it.
//
// The provider's verdict is the provider's. FSL settles a `proved` verdict as
// `proved` (`uncertified` for a linked provider, `trusted` for a plugin) and
// an `unknown` verdict as `inconclusive`, but a `refuted` verdict is only a
// candidate violation: the counterexample is replayed through the native
// evaluator at its own integers, and the item settles `refuted` only when the
// replay reproduces the violation. Every type here is FSL's own, so FSL
// depends on no CG crate for the seam (FR-280).
// ---------------------------------------------------------------------------

/// The FSpec FR-462 limits of one provider's runs, by the names and with
/// the defaults FR-287 gives `--provider-limit`. The caller resolves them
/// once for the run as [`ProviderOptions`]; every request the run sends
/// carries them. `deadline_ms` binds every provider, as the
/// FR-331 request's `deadline_ms`; the other six are transport limits of a
/// process plugin, which a linked provider ignores.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProviderLimits {
    /// The maximum frame length, in either direction, in bytes.
    pub max_frame_bytes: u64,
    /// The maximum total frame bytes of one plugin run, both directions.
    pub max_total_bytes: u64,
    /// The provider deadline, in milliseconds (FR-331 `request.deadline_ms`).
    pub deadline_ms: u64,
    /// The grace period after `cancel` before the host ends the process, in
    /// milliseconds.
    pub grace_ms: u64,
    /// The standard-error bytes captured from the plugin.
    pub max_stderr_bytes: u64,
    /// The process memory limit, in bytes, where the platform provides one.
    pub max_memory_bytes: u64,
    /// The process CPU-time limit, in milliseconds, where the platform
    /// provides one.
    pub max_cpu_ms: u64,
}

impl ProviderLimits {
    /// The largest value a limit takes: the FR-331 count range.
    pub const MAX_VALUE: u64 = 9_007_199_254_740_991;

    /// The limit FR-287 names `name`, for the caller to set; `None` for a
    /// name FR-287 does not give.
    #[ix_trace_rs::string_edge]
    pub fn named_mut(&mut self, name: &str) -> Option<&mut u64> {
        match name {
            "max_frame_bytes" => Some(&mut self.max_frame_bytes),
            "max_total_bytes" => Some(&mut self.max_total_bytes),
            "deadline_ms" => Some(&mut self.deadline_ms),
            "grace_ms" => Some(&mut self.grace_ms),
            "max_stderr_bytes" => Some(&mut self.max_stderr_bytes),
            "max_memory_bytes" => Some(&mut self.max_memory_bytes),
            "max_cpu_ms" => Some(&mut self.max_cpu_ms),
            _ => None,
        }
    }
}

/// The provider options of one provider-routing run (FR-964): its FSpec
/// FR-462 limits, by FR-287's names and defaults. Every provider-routing
/// entry takes one and every `ProviderRequest` the run builds carries its
/// limits.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ProviderOptions {
    /// The run's FSpec FR-462 limits.
    pub provider_limits: ProviderLimits,
    /// The registry the run starts from, before the caller's providers
    /// register beside it.
    pub engine_set: EngineSet,
}

/// The registry a provider-routing run starts from (FR-964).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum EngineSet {
    /// FSL's linked engines, `Engines::fsl()`: EN-1 and EN-6 advertise
    /// `temporal-satisfaction`, so an infinite-trace item has a candidate.
    #[default]
    Linked,
    /// No preloaded engine: the registry holds exactly the caller's providers.
    /// With none, an infinite-trace item has no candidate and settles
    /// `unsupported`, naming `temporal-satisfaction` (FR-332).
    Empty,
}

impl Default for ProviderLimits {
    /// FR-287's defaults: a 64 MiB frame, 1 GiB per run, a ten-minute
    /// deadline, five seconds of grace, 1 MiB of standard error, 4 GiB of
    /// memory and ten minutes of CPU time.
    fn default() -> Self {
        Self {
            max_frame_bytes: 67_108_864,
            max_total_bytes: 1_073_741_824,
            deadline_ms: 600_000,
            grace_ms: 5_000,
            max_stderr_bytes: 1_048_576,
            max_memory_bytes: 4_294_967_296,
            max_cpu_ms: 600_000,
        }
    }
}

/// The v2 bytes of the package a provider request carries and the name they
/// declare: those of the unit's own S4 emission that the strict reader admitted
/// back, or, on the package route, the admitted bytes the request selected.
#[derive(Clone, Copy, Debug)]
pub struct PackageBytes<'r> {
    bytes: &'r [u8],
    name: &'r str,
}

impl<'r> PackageBytes<'r> {
    fn of(emitted: &'r EmittedPackage) -> Self {
        Self {
            bytes: emitted.bytes(),
            name: emitted.name(),
        }
    }

    /// The package's `filament.checked-package/v2` bytes.
    pub const fn bytes(&self) -> &'r [u8] {
        self.bytes
    }

    /// The package name these bytes declare.
    pub const fn name(&self) -> &'r str {
        self.name
    }
}

/// A package the package route holds only as its admitted bytes (FR-850,
/// FR-940), with its dependency closure: all a provider request is built from
/// when no checked package exists.
#[derive(Debug)]
pub(crate) struct AdmittedPackage {
    /// The package name its bytes declare.
    pub(crate) name: String,
    /// The admitted v2 bytes.
    pub(crate) bytes: Vec<u8>,
    /// The dependency closure by identity, each after its own dependencies.
    pub(crate) dependencies: Vec<fsl_replay::HybridProcessDependency>,
}

/// The package a provider item's request is built from.
#[derive(Clone)]
enum WorkPackage<'a> {
    /// The checked package of the source route: its bytes are emitted and
    /// admitted back when the request is built.
    Checked(&'a CheckedPackage),
    /// The admitted bytes of the package route.
    Admitted(std::sync::Arc<AdmittedPackage>),
}

impl WorkPackage<'_> {
    /// Whether `other` is the same package, so one request carries both.
    fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Checked(left), Self::Checked(right)) => std::ptr::eq(*left, *right),
            (Self::Admitted(left), Self::Admitted(right)) => std::sync::Arc::ptr_eq(left, right),
            (Self::Checked(_), Self::Admitted(_)) | (Self::Admitted(_), Self::Checked(_)) => false,
        }
    }
}

/// The FSpec FR-331 provider request `analyze` builds for the items it
/// negotiated to one external provider (FR-635 "How a process provider runs
/// an item"). It is a typed mirror of FR-331's `request` member and
/// serializes to exactly that member: the package's v2 bytes as `package`,
/// the caller's `deadline_ms`, and the routed items, each at its zero-based
/// position in this request, with the routed backend among its candidates
/// and `backend` only when the analyze request named one. Beside the wire
/// members it holds the registry snapshot and the negotiated manifest entry
/// within it, the whole FR-462
/// limit set, and each item's claim target: what a linked provider reads to
/// build its query, and what a reported counterexample is replayed at.
pub struct ProviderRequest<'r> {
    package: PackageBytes<'r>,
    items: Vec<RequirementItem>,
    targets: Vec<ProviderTarget<'r>>,
    manifest: Vec<&'r BackendDescriptor>,
    descriptor: &'r BackendDescriptor,
    limits: ProviderLimits,
    /// The node graph of `package`, which writes each node as the
    /// document-held id those bytes give it (FSpec FR-322 "Operand index
    /// segments").
    graph: WireGraph,
    /// The package's dependency closure, each after the dependencies it
    /// imports (FSpec FR-331 `request.dependencies`).
    dependencies: Vec<fsl_replay::HybridProcessDependency>,
}

impl<'r> ProviderRequest<'r> {
    /// The package's dependency closure by identity with each package's v2
    /// bytes, empty when it imports nothing.
    pub fn dependencies(&self) -> &[fsl_replay::HybridProcessDependency] {
        &self.dependencies
    }

    /// The package's v2 bytes: those of the unit's own S4 emission that the
    /// strict reader admitted back (FR-331 `request.package`).
    pub fn package(&self) -> PackageBytes<'r> {
        self.package
    }

    /// The routed request items, in request order (FR-331 `request.items`),
    /// each at its position in this request; [`Self::targets`] keeps their
    /// order, and `analyze` joins each verdict back to its own item by it.
    pub fn items(&self) -> &[RequirementItem] {
        &self.items
    }

    /// The claim target of each item, in [`Self::items`] order.
    pub fn targets(&self) -> &[ProviderTarget<'r>] {
        &self.targets
    }

    /// The registry snapshot the items were negotiated against: every
    /// registered backend's descriptor, linked and external (FR-331
    /// `manifest`). [`Self::descriptor`] is one of them.
    pub fn manifest(&self) -> &[&'r BackendDescriptor] {
        &self.manifest
    }

    /// The negotiated manifest entry: the descriptor of the backend every
    /// item was negotiated to.
    pub fn descriptor(&self) -> &'r BackendDescriptor {
        self.descriptor
    }

    /// The backend every item was negotiated to.
    pub fn backend(&self) -> &'r BackendId {
        self.descriptor.id()
    }

    /// The caller's FSpec FR-462 limits for this provider.
    pub fn limits(&self) -> ProviderLimits {
        self.limits
    }

    /// The provider deadline: FR-331 `request.deadline_ms`.
    pub fn deadline_ms(&self) -> u64 {
        self.limits.deadline_ms
    }
}

/// The typed claim target paired with an FR-331 provider request item.
pub enum ProviderTarget<'r> {
    /// An authored temporal clause over its original model subject and request selection.
    Temporal(&'r TemporalTarget<'r>),
    /// A composition: its derived premise slot keys travel with the item
    /// (FSpec FR-348-AC-3). There is nothing to replay for it.
    Composition(&'r CompositionTarget),
    /// A value-validity target whose counterexample is replayed by the value
    /// evaluator.
    Value(&'r ValueTarget<'r>),
    /// An operation-contract claim selected by FR-485.
    Contract(&'r fsl_replay::contract_check::ContractClaim),
}

/// The checked clause target and original native selection of a temporal provider item.
/// The clause arm owns model construction and replay; these are its original inputs.
pub struct TemporalTarget<'a> {
    subject: crate::analyze::ClauseSubject<'a>,
    item: crate::analyze::ClaimItem,
    selection: crate::analyze::document::SubjectSelection,
}

impl<'a> TemporalTarget<'a> {
    #[implements("FR-968-AC-5")]
    pub(crate) fn new(
        subject: crate::analyze::ClauseSubject<'a>,
        item: crate::analyze::ClaimItem,
        selection: crate::analyze::document::SubjectSelection,
    ) -> Result<Self, Refusal> {
        if let Some(refusal) = subject.configuration_refusal() {
            return Err(refusal);
        }
        if matches!(&item.form, Some(crate::analyze::ItemForm::Temporal(form))
            if !form.reductions.is_empty() || form.pending_reductions.is_some())
        {
            // This boundary has no reduced temporal certificate/replay settlement.
            // Refuse the selected obligation before dispatch rather than erase its reductions.
            return Err(Refusal::Unsupported(CatalogCode::new(
                "unsupported_construct",
                "not-yet-implemented",
            )));
        }
        Ok(Self {
            subject,
            item,
            selection,
        })
    }

    /// The linked clause arm's original checked source, binding, limits and replay owner.
    pub fn subject(&self) -> &crate::analyze::ClauseSubject<'a> {
        &self.subject
    }

    /// The original typed requested item, including its temporal limits and fairness.
    pub fn item(&self) -> &crate::analyze::ClaimItem {
        &self.item
    }

    /// The original initial-state and universe document selections, including both labels.
    pub fn selection(&self) -> &crate::analyze::document::SubjectSelection {
        &self.selection
    }
}

/// The members of a `composition` provider item beside its claim (FSpec
/// FR-331 `premises`): the derived premise slots, each `{role, key}`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompositionTarget {
    claim: OccurrenceKey,
    premises: Vec<serde_json::Value>,
    assumptions: Vec<Vec<usize>>,
    components: fsl_semantics::check::ComponentPackages,
    declared_mismatch: Option<InterfaceMismatch>,
}

impl CompositionTarget {
    /// The composition at `claim` over the derived `premises` and the
    /// derived `assumptions` beside them, whose slots' node ids index the
    /// graphs `components` names.
    pub fn new(
        claim: OccurrenceKey,
        premises: Vec<serde_json::Value>,
        assumptions: Vec<Vec<usize>>,
        components: fsl_semantics::check::ComponentPackages,
    ) -> Self {
        Self {
            claim,
            premises,
            assumptions,
            components,
            declared_mismatch: None,
        }
    }

    /// Carries the mismatch independently derived from the admitted package
    /// declaration to verdict settlement.
    pub(crate) fn with_declared_mismatch(
        mut self,
        declared_mismatch: Option<InterfaceMismatch>,
    ) -> Self {
        self.declared_mismatch = declared_mismatch;
        self
    }

    /// The derived `assumptions`: one array per `component-guarantee` entry
    /// of the premises, in order, of the premise indices of the peer entries
    /// it assumes.
    pub fn assumptions(&self) -> &[Vec<usize>] {
        &self.assumptions
    }

    /// The packages whose graphs the ids of the premise slots index.
    pub fn components(&self) -> &fsl_semantics::check::ComponentPackages {
        &self.components
    }

    /// The composition's claim occurrence.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.claim
    }

    /// The derived premise slots, each `{role, key}`.
    pub fn premises(&self) -> &[serde_json::Value] {
        &self.premises
    }
}

impl ProviderTarget<'_> {
    /// The exact occurrence named by the paired provider request item.
    #[implements("FR-968-AC-5")]
    pub fn claim(&self) -> &OccurrenceKey {
        match self {
            Self::Temporal(target) => &target.item.claim,
            Self::Value(target) => target.claim(),
            Self::Contract(target) => target.claim(),
            Self::Composition(target) => target.claim(),
        }
    }
}

impl serde::Serialize for ProviderRequest<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use base64::Engine as _;
        use serde::ser::{Error as _, SerializeMap as _};
        let component_graphs: BTreeMap<String, WireGraph> = self
            .dependencies
            .iter()
            .filter_map(|dependency| {
                Some((
                    dependency.identity.clone(),
                    WireGraph::of_package_bytes(&dependency.package).ok()?,
                ))
            })
            .collect();
        let items = self
            .items
            .iter()
            .zip(&self.targets)
            .map(|(item, target)| request_item_wire(&self.graph, &component_graphs, item, target))
            .collect::<Result<Vec<_>, _>>()
            .map_err(S::Error::custom)?;
        let mut dependencies: Vec<&fsl_replay::HybridProcessDependency> =
            self.dependencies.iter().collect();
        dependencies.sort_by(|left, right| left.identity.as_bytes().cmp(right.identity.as_bytes()));
        let dependencies: Vec<serde_json::Value> = dependencies
            .into_iter()
            .map(|dependency| {
                serde_json::json!({
                    "identity": dependency.identity,
                    "package": base64::engine::general_purpose::URL_SAFE_NO_PAD
                        .encode(&dependency.package),
                })
            })
            .collect();
        let mut map = serializer.serialize_map(Some(3 + usize::from(!dependencies.is_empty())))?;
        map.serialize_entry(
            "package",
            &base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(self.package.bytes()),
        )?;
        if !dependencies.is_empty() {
            map.serialize_entry("dependencies", &dependencies)?;
        }
        map.serialize_entry("deadline_ms", &self.limits.deadline_ms)?;
        map.serialize_entry("items", &items)?;
        map.end()
    }
}

/// `node`'s FR-331 `NodeId`: the document-held id the package's bytes,
/// whose node graph is `graph`, give it, each operand an index segment.
fn node_wire(graph: &WireGraph, node: &NodeKey) -> Result<serde_json::Value, serde_json::Error> {
    use serde::ser::Error as _;
    graph
        .wire_value(node)
        .map_err(|error| serde_json::Error::custom(error.to_string()))
}

/// `key`'s FR-331 `DomainKey`.
fn domain_key_wire(
    graph: &WireGraph,
    key: &DomainKey,
) -> Result<serde_json::Value, serde_json::Error> {
    domain_key_wire_with(key, &|node| node_wire(graph, node))
}

#[implements("FSpec-FR-491-AC-11")]
fn domain_key_wire_with(
    key: &DomainKey,
    node: &impl Fn(&NodeKey) -> Result<serde_json::Value, serde_json::Error>,
) -> Result<serde_json::Value, serde_json::Error> {
    Ok(match key {
        DomainKey::Node { node: key, path } => {
            serde_json::json!({"type": "node", "node": node(key)?, "path": path})
        }
        DomainKey::Population {
            member_type,
            ordinal,
        } => serde_json::json!({
            "type": "population",
            "member_type": node(member_type)?,
            "ordinal": ordinal,
        }),
    })
}

/// Encode the original unbounded domains, using the route's node identity form.
#[implements("FSpec-FR-491-AC-11")]
pub(crate) fn unbounded_extent_wire<'a>(
    domains: impl IntoIterator<Item = (&'a DomainKey, DomainKind)>,
    finite_bound_available: bool,
    node: impl Fn(&NodeKey) -> Result<serde_json::Value, serde_json::Error>,
) -> Result<serde_json::Value, serde_json::Error> {
    let domains = domains
        .into_iter()
        .map(|(key, kind)| {
            Ok(serde_json::json!({
                "domain": domain_key_wire_with(key, &node)?,
                "kind": kind.to_wire(),
            }))
        })
        .collect::<Result<Vec<_>, serde_json::Error>>()?;
    Ok(serde_json::json!({
        "classification": "unbounded",
        "domains": domains,
        "finite_bound_available": finite_bound_available,
    }))
}

/// `bound`'s FR-331 `ProofBound`.
fn proof_bound_wire(
    graph: &WireGraph,
    bound: &ProofBound,
) -> Result<serde_json::Value, serde_json::Error> {
    use serde::ser::Error as _;
    let finite = match bound.bound() {
        FiniteBound::Cardinality { maximum } => {
            serde_json::json!({"type": "cardinality", "maximum": maximum})
        }
        FiniteBound::IntegerRange(interval) => serde_json::json!({
            "type": "integer-range",
            "lower": interval.lower().to_string(),
            "upper": interval.upper().to_string(),
        }),
        FiniteBound::Depth { maximum } => {
            serde_json::json!({"type": "depth", "maximum": maximum.get()})
        }
        FiniteBound::Variants { .. } => {
            return Err(serde_json::Error::custom(
                "a variants bound is a harness bound, never an FR-331 substitution",
            ));
        }
    };
    Ok(serde_json::json!({
        "domain": domain_key_wire(graph, bound.domain())?,
        "kind": bound.kind().map(DomainKind::to_wire),
        "bound": finite,
    }))
}

/// One routed item as FR-331 `RequestItem`. `request_index` is the item's
/// position in this request; `backend` is written only when the analyze
/// request named one, since the named backend is part of request identity
/// (FR-331 "Identity and validation").
#[implements("FR-1044-AC-11")]
#[implements("FR-968-AC-5")]
fn request_item_wire(
    graph: &WireGraph,
    components: &BTreeMap<String, WireGraph>,
    item: &RequirementItem,
    target: &ProviderTarget<'_>,
) -> Result<serde_json::Value, serde_json::Error> {
    use serde::ser::Error as _;
    let origin = item.occurrence().origin();
    let extent = match item.extent() {
        ExtentClassification::Bounded => serde_json::json!({
            "classification": "bounded",
            "bounds": item
                .proof_bounds()
                .iter()
                .map(|bound| proof_bound_wire(graph, bound))
                .collect::<Result<Vec<_>, _>>()?,
        }),
        ExtentClassification::Unbounded {
            finite_bound_available,
        } => unbounded_extent_wire(
            item.unbounded().iter().map(|(key, kind)| (key, *kind)),
            finite_bound_available,
            |node| node_wire(graph, node),
        )?,
    };
    let named = match item.candidates() {
        CandidateOutcome::Candidates(set) => set.requested_backend(),
        CandidateOutcome::UnknownBackend(backend) => Some(backend),
    };
    let candidates = match item.candidates() {
        CandidateOutcome::Candidates(set) => serde_json::json!({
            "type": "set",
            "backends": set
                .candidates()
                .iter()
                .map(|candidate| candidate.id().as_str())
                .collect::<Vec<_>>(),
        }),
        CandidateOutcome::UnknownBackend(backend) => {
            serde_json::json!({"type": "unknown-backend", "backend": backend.as_str()})
        }
    };
    let index = u64::try_from(item.index().get())
        .map_err(|_| serde_json::Error::custom("a request index outside the FR-331 count range"))?;
    let mut wire = serde_json::json!({
        "request_index": index,
        "kind": item.kind().to_wire(),
        "claim": {
            "node": node_wire(graph, item.node())?,
            "occurrence": {"role": origin.role().as_str(), "ordinal": origin.ordinal()},
        },
        "extent": extent,
        "candidates": candidates,
    });
    if let Some(members) = wire.as_object_mut() {
        if let Some(named) = named {
            members.insert("backend".to_owned(), serde_json::json!(named.as_str()));
        }
        if !item.options().is_empty() {
            members.insert("options".to_owned(), serde_json::json!(item.options()));
        }
        if let ProviderTarget::Temporal(target) = target {
            let original = target.item.request_item_wire(&target.selection)?;
            let temporal = original.get("temporal").ok_or_else(|| {
                serde_json::Error::custom(
                    "a temporal provider target has no temporal request member",
                )
            })?;
            members.insert("temporal".to_owned(), temporal.clone());
        }
        if let ProviderTarget::Composition(composition) = target {
            members.insert(
                "premises".to_owned(),
                serde_json::Value::Array(component_premises(
                    components,
                    composition.components(),
                    composition.premises(),
                    composition.assumptions(),
                )?),
            );
            members.insert(
                "assumptions".to_owned(),
                serde_json::json!(composition.assumptions()),
            );
        }
    }
    Ok(wire)
}

/// What a provider reports for one item. Only `Refuted` carries evidence,
/// and FSL replays it before it counts (FR-281 "External provider arm").
#[derive(Clone, Debug)]
pub enum ProviderVerdict {
    /// The provider established that the claim holds for every assignment.
    Proved,
    /// The provider refuted a `composition` item by a declared interface
    /// mismatch (FSpec FR-331 `interface-mismatch`). FSL admits it only when
    /// it equals the first mismatch the checked declaration gives.
    Mismatch(InterfaceMismatch),
    /// The provider reports an assignment of the claim's parameters, in
    /// parameter order, at which the claim is violated.
    Refuted {
        /// The reported assignment.
        counterexample: Vec<Value>,
    },
    /// The provider refuted an `operation-contract` item with an FSpec
    /// FR-485 `contract-counterexample`. FSL replays it by FSpec FR-485
    /// "Replay" before it counts: a bound one settles `inconclusive` with
    /// cause `replay-refused`, one the replay does not reproduce
    /// `inconclusive` with cause `replay-parity`.
    RefutedContract {
        /// The reported counterexample, as the FSpec FR-485 document the
        /// provider wrote: FSL replays it from its state records.
        counterexample: Box<fsl_replay::contract_check::ContractCounterexampleDocument>,
    },
    /// The provider refuted the claim, but its counterexample cannot be
    /// mapped to an assignment of the claim's parameters (FR-290
    /// "Behavior"). It carries the typed reason in place of assignments,
    /// never both and never provider text; FSL settles the item
    /// `inconclusive`/`replay-parity` without replay.
    RefutedUnusable {
        /// Why the counterexample is unusable.
        reason: UnusableCounterexample,
    },
    /// The provider exceeded one of FR-287's transport or process limits.
    Failed {
        /// The FR-287 setting that was exceeded.
        limit: ProviderLimit,
        /// The typed FR-331/FR-462 failure cause.
        cause: ToolFailure,
    },
    /// A process died without enough evidence to attribute its death to a
    /// particular resource limit. This never invents a measured limit breach.
    ProcessFailed {
        /// The observed process failure: `Crash` or `NonzeroExit`.
        cause: ToolFailure,
    },
    /// The provider neither proved nor refuted the claim.
    Unknown,
}

/// The typed owner input a provider supplies when its terminal is a refusal.
/// FSL selects the terminal and associates it with the routed native item.
#[derive(Debug)]
pub enum ProviderPluginInput {
    /// An owner-validated terminal value and its owner diagnostic, when one is present.
    Terminal {
        /// The shared typed terminal value; no wire `Value` is reinterpreted here.
        value: Box<fsl_replay::TerminalValue>,
        /// The owner-validated item diagnostic.
        diagnostic: Option<Box<fsl_replay::OutcomeDiagnostic>>,
    },
    /// An owner diagnostic reported beside the ordinary verdict.
    Diagnostic(Box<fsl_replay::OutcomeDiagnostic>),
    /// A refusal returned by the plugin result owner reader.
    ResultRefusal {
        /// The typed reader refusal.
        refusal: fsl_replay::PluginResultRefusal,
        /// The index in the provider's result array.
        result_index: usize,
        /// The spelling or JSON kind received by the reader.
        received: String,
    },
    /// A refusal returned by the planner's result-entry owner reader.
    EntryRefusal {
        /// The typed reader refusal.
        refusal: fsl_replay::planner::ResultEntryRefusal,
        /// The received result spelling.
        received: String,
    },
}

/// One provider answer in provider-local request order, carrying the existing
/// verdict, typed plugin input and shared accounting core together.
#[derive(Debug)]
pub struct ProviderAnswer {
    verdict: ProviderVerdict,
    plugin: Option<ProviderPluginInput>,
    accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
}

impl ProviderAnswer {
    /// Build an ordinary verdict answer at the provider-local request index.
    pub fn new(
        local_request_index: RequestIndex,
        verdict: ProviderVerdict,
    ) -> Result<Self, fsl_replay::outcome::accounting::AccountingError> {
        Ok(Self {
            verdict,
            plugin: None,
            accounting: fsl_replay::outcome::accounting::AccountingRecord::new(
                local_request_index,
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            )?,
        })
    }

    /// Attach the typed owner input associated with this answer.
    #[must_use]
    pub fn with_plugin_input(mut self, plugin: ProviderPluginInput) -> Self {
        self.plugin = Some(plugin);
        self
    }

    /// Replace the default accounting record with the provider-local record.
    #[must_use]
    pub fn with_accounting(
        mut self,
        accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
    ) -> Self {
        self.accounting = accounting;
        self
    }
}

/// Why a refuted provider verdict's counterexample cannot be mapped to an
/// assignment of the claim's parameters: FR-290's closed reason set. The
/// variants are declared in FR-290's classification priority, highest first,
/// so `Ord` selects the reason when several defects apply.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum UnusableCounterexample {
    /// The package graph cannot be read to map assignment ids.
    PackageGraphUnreadable,
    /// An assigned node id does not resolve in the package graph.
    NodeIdUnresolved,
    /// An assignment names a node that is not a parameter of the claim.
    AssignmentNotClaimParameter,
    /// A parameter of the claim has no assignment.
    ClaimParameterUnassigned,
    /// An assignment value has the wrong kind for its claim parameter.
    ParameterValueKindMismatch,
}

impl UnusableCounterexample {
    /// The reason's spelling in an item diagnostic's `reason` member.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PackageGraphUnreadable => "package-graph-unreadable",
            Self::NodeIdUnresolved => "node-id-unresolved",
            Self::AssignmentNotClaimParameter => "assignment-not-claim-parameter",
            Self::ClaimParameterUnassigned => "claim-parameter-unassigned",
            Self::ParameterValueKindMismatch => "parameter-value-kind-mismatch",
        }
    }

    /// The reason a spelling names, or `None` for any other text.
    #[must_use]
    pub fn from_spelling(spelling: &str) -> Option<Self> {
        [
            Self::PackageGraphUnreadable,
            Self::NodeIdUnresolved,
            Self::AssignmentNotClaimParameter,
            Self::ClaimParameterUnassigned,
            Self::ParameterValueKindMismatch,
        ]
        .into_iter()
        .find(|reason| reason.as_str() == spelling)
    }

    /// The reason FR-290 selects when every one of `defects` applies: the
    /// first in its declared order. `None` when there is no defect.
    #[must_use]
    pub fn select(defects: impl IntoIterator<Item = Self>) -> Option<Self> {
        defects.into_iter().min()
    }

    /// The FR-290 item diagnostic `{"code":"invalid_result","cause":
    /// "invalid-value","reason":R}` this reason writes (FR-621 `diagnostics`).
    #[must_use]
    pub fn item_diagnostic(self) -> serde_json::Value {
        serde_json::json!({
            "code": "invalid_result",
            "cause": "invalid-value",
            "reason": self.as_str(),
        })
    }
}

/// The FR-287 provider limits that settle an item as failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProviderLimit {
    /// `max_frame_bytes`.
    MaxFrameBytes,
    /// `max_total_bytes`.
    MaxTotalBytes,
    /// `max_memory_bytes`, enforced by the process host.
    MaxMemoryBytes,
    /// `max_cpu_ms`, enforced by the process host.
    MaxCpuMs,
}

impl ProviderLimit {
    /// The FR-287 setting name reported by this limit.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MaxFrameBytes => "max_frame_bytes",
            Self::MaxTotalBytes => "max_total_bytes",
            Self::MaxMemoryBytes => "max_memory_bytes",
            Self::MaxCpuMs => "max_cpu_ms",
        }
    }

    fn matches(self, cause: ToolFailure) -> bool {
        matches!(
            (self, cause),
            (Self::MaxFrameBytes, ToolFailure::FrameLength { .. })
                | (Self::MaxTotalBytes, ToolFailure::TotalBytes { .. })
                | (
                    Self::MaxMemoryBytes,
                    ToolFailure::Crash | ToolFailure::NonzeroExit
                )
                | (Self::MaxCpuMs, ToolFailure::Crash)
        )
    }
}

/// A decision procedure outside FSL for items of its registered capability
/// kinds (FR-968).
pub trait ExternalProvider: std::fmt::Debug + Send + Sync {
    /// Decide every item of `request`, stopping early when `cancel` fires:
    /// one answer per item, in [`ProviderRequest::items`] order. An item
    /// with no answer, and every item of a list of another length, settles
    /// as [`ProviderVerdict::Unknown`].
    fn settle(&self, request: &ProviderRequest<'_>, cancel: &Cancel) -> Vec<ProviderAnswer>;
}

/// Why an external provider descriptor cannot be registered.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProviderRegistrationCause {
    /// The descriptor advertises no `(kind, mode)` pair.
    #[error("absent-kind")]
    AbsentKind,
    /// The descriptor advertises value validity only for bounded operands.
    #[error("value-validity-not-unbounded (modes: {modes:?})")]
    ValueValidityNotUnbounded {
        /// The FR-290 wire spellings advertised for `value-validity`.
        modes: Vec<String>,
    },
}

/// `Engine::external` could not register a provider descriptor.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{backend:?}: {cause}")]
pub struct ProviderRegistrationRefusal {
    /// The descriptor's `BackendId`.
    pub backend: BackendId,
    /// The descriptor rule that prevented registration.
    pub cause: ProviderRegistrationCause,
}

/// What the arm reports for one provider item.
pub(crate) enum ProviderReport {
    /// A normal provider settlement with an owner diagnostic that must not
    /// change the selected terminal.
    Reported {
        /// The underlying FSL provider settlement.
        report: Box<ProviderReport>,
        /// The diagnostic reported beside the terminal.
        diagnostic: fsl_replay::OutcomeDiagnostic,
    },
    /// An owner-validated terminal and its item diagnostic.
    Admitted {
        /// The typed terminal selected by the owner reader.
        record: Box<TerminalRecord>,
        /// The owner diagnostic associated with this item.
        diagnostic: Option<Box<fsl_replay::OutcomeDiagnostic>>,
    },
    /// A provider outcome together with its admitted, provider-local accounting.
    Accounted {
        /// The FSL-selected provider settlement.
        report: Box<ProviderReport>,
        /// The shared accounting record, moved from the answer without cloning.
        accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
    },
    /// The provider proved the claim.
    Proved,
    /// The provider could not decide the claim.
    Unknown,
    /// The provider's assignment-shaped counterexample could not be replayed
    /// as an operation-contract counterexample.
    ReplayParity,
    /// The provider's refutation carried an unusable counterexample, which
    /// FSL settles as [`ProviderReport::ReplayParity`] does and explains.
    Unusable(UnusableCounterexample),
    /// The provider's counterexample is for an item with no replay.
    ReplayRefused(fsl_foundation::Code),
    /// The provider transport failed while enforcing a typed byte limit.
    Failed(ToolFailure),
    /// The provider's counterexample, confirmed by replay or not.
    Replayed(ValueReport),
    /// The provider's contract counterexample, read by FSpec FR-485 "Replay".
    Contract(crate::contract_check::ContractReport),
    /// A composition's interface mismatch the checked declaration gives.
    Mismatch(InterfaceMismatch),
}

/// Keep a terminal and its owner diagnostic together through item settlement.
#[implements("FR-281-AC-27")]
pub(crate) fn admitted_owner_result(
    record: TerminalRecord,
    diagnostic: Option<fsl_replay::OutcomeDiagnostic>,
) -> ProviderReport {
    ProviderReport::Admitted {
        record: Box::new(record),
        diagnostic: diagnostic.map(Box::new),
    }
}

/// Settle a refusal from the plugin result reader without translating its
/// typed cause or rebuilding its diagnostic.
#[implements("FR-281-AC-27")]
pub(crate) fn plugin_result_refusal(
    refusal: fsl_replay::PluginResultRefusal,
    request_index: RequestIndex,
    backend: BackendId,
    result_index: usize,
    received: &str,
) -> ProviderReport {
    let diagnostic = refusal.diagnostic(result_index, received);
    let record = refusal.record(request_index, backend);
    admitted_owner_result(record, Some(diagnostic))
}

/// Settle a refusal from the planner's typed result-entry reader.
#[implements("FR-281-AC-27")]
pub(crate) fn plugin_entry_refusal(
    refusal: fsl_replay::planner::ResultEntryRefusal,
    request_index: RequestIndex,
    backend: BackendId,
    received: &str,
) -> ProviderReport {
    let diagnostic = fsl_replay::OutcomeDiagnostic::new(
        Some(refusal.cause.as_str()),
        refusal.cause.code(),
        None,
        format!(
            "result item {}: document_pointer `{}`, received `{received}`",
            refusal.item_index, refusal.pointer
        ),
    );
    admitted_owner_result(
        TerminalRecord::failed(request_index, backend),
        Some(diagnostic),
    )
}

/// The counterexample a settled provider item keeps.
pub(crate) enum ProviderCounterexample {
    /// A replayed violating assignment.
    Assignments(Box<ValueCounterexample>),
    /// A replayed operation-contract counterexample with its wire spelling.
    Contract(crate::analyze::Spelled<fsl_replay::contract_check::ContractCounterexample>),
    /// A composition's declared interface mismatch.
    Mismatch(Box<InterfaceMismatch>),
    /// Why an unusable provider counterexample could not be replayed.
    Unusable(UnusableCounterexample),
}

/// The provider outcome after FSL has selected its terminal, preserving the
/// owner diagnostic and moved accounting record for the item adapter.
pub(crate) struct SettledProviderItem {
    pub(crate) record: TerminalRecord,
    pub(crate) counterexample: Option<ProviderCounterexample>,
    pub(crate) diagnostic: Option<fsl_replay::OutcomeDiagnostic>,
    pub(crate) accounting:
        Option<fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>>,
}

pub(crate) fn settle_report(
    mut report: ProviderReport,
    index: RequestIndex,
    backend: BackendId,
    origin: ProviderOrigin,
) -> SettledProviderItem {
    let mut diagnostic = None;
    let mut accounting = None;
    loop {
        match report {
            ProviderReport::Accounted {
                report: inner,
                accounting: found,
            } => {
                accounting = Some(found);
                report = *inner;
            }
            ProviderReport::Reported {
                report: inner,
                diagnostic: found,
            } => {
                diagnostic = Some(found);
                report = *inner;
            }
            ProviderReport::Admitted {
                record,
                diagnostic: found,
            } => {
                diagnostic = found.map(|diagnostic| *diagnostic).or(diagnostic);
                return SettledProviderItem {
                    record: *record,
                    counterexample: None,
                    diagnostic,
                    accounting,
                };
            }
            base => {
                let (record, counterexample) = settle_record(base, index, backend, origin);
                return SettledProviderItem {
                    record,
                    counterexample,
                    diagnostic,
                    accounting,
                };
            }
        }
    }
}

/// The FSpec FR-331 request item of the `value-validity` item at `claim`,
/// at the analyze request's `index`, with its candidates under the
/// registry of `registrations` for the request's `named` backend: the
/// item of `claim`'s requirement record, or, for a `Boolean` value clause,
/// which has no record, the clause's own item over its function's
/// parameter domains (FSpec FR-290, FR-484 "Forms"). `None` when `claim`
/// is neither, or the registrations do not form a registry.
pub fn routed_item<'d>(
    package: &CheckedPackage,
    registrations: impl IntoIterator<Item = &'d BackendDescriptor>,
    index: RequestIndex,
    claim: &OccurrenceKey,
    named: Option<&BackendId>,
) -> Option<RequirementItem> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        registry.register(descriptor.clone()).ok()?;
    }
    let record = fsl_route::request::items_from_requirements(
        package.graph().requirements(),
        &registry,
        named,
    )
    .into_iter()
    .find(|item| item.occurrence() == claim && item.kind() == Capability::ValueValidity);
    if let Some(record) = record {
        return Some(record.at_index(index));
    }
    let extent = crate::analyze::document::boolean_value_clause_extent(package, claim)?;
    let result_bound = package
        .graph()
        .semantic_graph()
        .node(claim.node().clone())?
        .semantic_type()?;
    Some(RequirementItem::value_clause(
        index,
        claim.clone(),
        &extent,
        result_bound,
        registry.candidates(Capability::ValueValidity, named),
    ))
}

/// The FR-331 request item of the Boolean value clause at `claim` over a
/// package held only as its admitted bytes: [`routed_item`]'s clause item
/// from the `extent` of the function's parameters and the `result_bound`
/// the package's rows give, with the same candidates. `None` when the
/// registrations do not form a registry.
pub(crate) fn routed_package_clause_item<'d>(
    registrations: impl IntoIterator<Item = &'d BackendDescriptor>,
    index: RequestIndex,
    claim: &OccurrenceKey,
    (extent, result_bound): (&fsl_semantics::family::ClaimExtent, NodeKey),
    named: Option<&BackendId>,
) -> Option<RequirementItem> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        registry.register(descriptor.clone()).ok()?;
    }
    Some(RequirementItem::value_clause(
        index,
        claim.clone(),
        extent,
        result_bound,
        registry.candidates(Capability::ValueValidity, named),
    ))
}

/// The admitted requirement of an authored temporal clause and its actual candidates.
#[implements("FR-968-AC-5")]
pub(crate) fn routed_temporal_item<'d>(
    package: &CheckedPackage,
    registrations: impl IntoIterator<Item = &'d BackendDescriptor>,
    index: RequestIndex,
    claim: &OccurrenceKey,
    named: Option<&BackendId>,
    candidates: &CandidateOutcome,
) -> Option<RequirementItem> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        registry.register(descriptor.clone()).ok()?;
    }
    fsl_route::request::items_from_requirements(package.graph().requirements(), &registry, named)
        .into_iter()
        .find(|item| item.occurrence() == claim && item.kind() == Capability::TemporalSatisfaction)
        .map(|item| RequirementItem::from_parts(item.at_index(index).parts(), candidates.clone()))
}

/// The FR-331 request item for an operation-contract claim, with candidates
/// computed from the current provider registrations (FR-968).
pub(crate) fn routed_contract_item<'d>(
    package: &CheckedPackage,
    registrations: impl IntoIterator<Item = &'d BackendDescriptor>,
    index: RequestIndex,
    claim: &OccurrenceKey,
    named: Option<&BackendId>,
) -> Option<RequirementItem> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        registry.register(descriptor.clone()).ok()?;
    }
    let record = fsl_route::request::items_from_requirements(
        package.graph().requirements(),
        &registry,
        named,
    )
    .into_iter()
    .find(|item| item.occurrence() == claim && item.kind() == Capability::OperationContract);
    if let Some(record) = record {
        return Some(record.at_index(index));
    }
    let extent = crate::analyze::document::boolean_value_clause_extent(package, claim)?;
    let result_bound = package
        .graph()
        .semantic_graph()
        .node(claim.node().clone())?
        .semantic_type()?
        .clone();
    Some(RequirementItem::operation_contract_clause(
        index,
        claim.clone(),
        &extent,
        result_bound,
        registry.candidates(Capability::OperationContract, named),
    ))
}

/// What a provider item is settled from: the members its request is built
/// from and the target its verdict is replayed at.
pub struct ProviderItemInput<'a> {
    /// The checked package the claim belongs to.
    pub package: &'a CheckedPackage,
    /// The domain packages the package's model selections bind (FR-056),
    /// which the strict reader admits the package's bytes against.
    pub packages: &'a ModelPackageInput,
    /// The claim occurrence the item settles.
    pub claim: &'a OccurrenceKey,
    /// The item's FSpec FR-331 request item ([`routed_item`]).
    pub routed: Option<RequirementItem>,
    /// The ceiling on the package's emission.
    pub emit: EmitLimits,
    /// The strict reader's ceilings on the package read back.
    pub read: fsl_package::V2ReadLimits,
    /// The claim's target.
    pub selection: Result<ValueTarget<'a>, Selection>,
}

/// A provider item's members, held by its [`AnalyzeItem`] until
/// [`settle_items`] sends its request.
pub(crate) struct ProviderWork<'a> {
    package: WorkPackage<'a>,
    shared: Option<Shared<'a>>,
    packages: &'a ModelPackageInput,
    routed: Option<RequirementItem>,
    emit: EmitLimits,
    read: fsl_package::V2ReadLimits,
    selection: ProviderSelection<'a>,
}

/// The selected target retained until an external provider's verdict settles.
enum ProviderSelection<'a> {
    Temporal(Result<Box<TemporalTarget<'a>>, Refusal>),
    Composition(CompositionTarget),
    Value(Result<Box<ValueTarget<'a>>, Selection>),
    Contract(
        Result<
            Box<crate::contract_check::ContractRequest<'a>>,
            fsl_replay::contract_check::ContractSelection,
        >,
    ),
}

impl ProviderSelection<'_> {
    #[implements("FR-968-AC-5")]
    fn is_err(&self) -> bool {
        match self {
            Self::Temporal(selection) => selection.is_err(),
            Self::Composition(_) => false,
            Self::Value(selection) => selection.is_err(),
            Self::Contract(selection) => selection.is_err(),
        }
    }

    #[implements("FR-968-AC-5")]
    fn target(&self) -> Option<ProviderTarget<'_>> {
        match self {
            Self::Temporal(Ok(target)) => Some(ProviderTarget::Temporal(target)),
            Self::Temporal(Err(_)) => None,
            Self::Composition(target) => Some(ProviderTarget::Composition(target)),
            Self::Value(Ok(target)) => Some(ProviderTarget::Value(target)),
            Self::Contract(Ok(request)) => Some(ProviderTarget::Contract(&request.claim)),
            Self::Value(Err(_)) | Self::Contract(Err(_)) => None,
        }
    }
}

/// The `value-validity` item at `input.claim` that `backend`, an engine
/// built by `Engine::external`, decides, in the `unbounded` mode. Nothing
/// is sent while the item is built: [`crate::analyze::analyze_items`] sends
/// one request per backend after every item is routed and negotiated. A
/// package whose bytes do not emit or are not admitted back settles the
/// item `unsupported` with no request sent (FSpec FR-331-AC-33).
pub fn provider_item<'a>(
    index: RequestIndex,
    backend: &BackendId,
    input: ProviderItemInput<'a>,
) -> AnalyzeItem<'a> {
    provider_item_over(index, backend, input, None)
}

/// [`provider_item`] over the run's one strict read of its package, when the
/// run holds it.
pub(crate) fn provider_item_over<'a>(
    index: RequestIndex,
    backend: &BackendId,
    input: ProviderItemInput<'a>,
    shared: Option<Shared<'a>>,
) -> AnalyzeItem<'a> {
    let family = claim_family(input.package, ItemKind::Formula, input.claim);
    AnalyzeItem::new_with_provider(
        index,
        family,
        Capability::ValueValidity,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Checked(input.package),
            shared,
            packages: input.packages,
            routed: input.routed,
            emit: input.emit,
            read: input.read,
            selection: ProviderSelection::Value(input.selection.map(Box::new)),
        },
    )
}

/// The `value-validity` item at `claim` over a package the package route
/// holds only as its admitted bytes, which `backend` decides in the
/// `unbounded` mode: [`provider_item_over`] without a checked package. The
/// request carries the admitted bytes and `dependencies`; `family` is the
/// claim's declaration family the caller read from the package.
pub(crate) fn package_provider_item<'a>(
    index: RequestIndex,
    backend: &BackendId,
    admitted: std::sync::Arc<AdmittedPackage>,
    input: PackageProviderInput<'a>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_provider(
        index,
        input.family,
        Capability::ValueValidity,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Admitted(admitted),
            shared: None,
            packages: input.packages,
            routed: input.routed,
            emit: input.emit,
            read: input.read,
            selection: ProviderSelection::Value(Ok(Box::new(input.target))),
        },
    )
}

/// The package route's `composition` item at its admitted package bytes,
/// with the derived target and routed request. No source package is needed.
#[implements("FR-940-AC-64")]
pub(crate) fn package_composition_provider_item<'a>(
    index: RequestIndex,
    backend: &BackendId,
    admitted: std::sync::Arc<AdmittedPackage>,
    input: PackageCompositionProviderInput<'a>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_provider(
        index,
        input.family,
        Capability::Composition,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Admitted(admitted),
            shared: None,
            packages: input.packages,
            routed: input.routed,
            emit: input.emit,
            read: input.read,
            selection: ProviderSelection::Composition(input.target),
        },
    )
}

/// What [`package_composition_provider_item`] builds an item from.
pub(crate) struct PackageCompositionProviderInput<'a> {
    pub(crate) family: Option<fsl_semantics::check::DeclarationFamily>,
    pub(crate) packages: &'a ModelPackageInput,
    pub(crate) routed: Option<RequirementItem>,
    pub(crate) emit: EmitLimits,
    pub(crate) read: fsl_package::V2ReadLimits,
    pub(crate) target: CompositionTarget,
}

/// What [`package_provider_item`] builds an item from.
pub(crate) struct PackageProviderInput<'a> {
    pub(crate) family: Option<fsl_semantics::check::DeclarationFamily>,
    pub(crate) packages: &'a ModelPackageInput,
    pub(crate) routed: Option<RequirementItem>,
    pub(crate) emit: EmitLimits,
    pub(crate) read: fsl_package::V2ReadLimits,
    pub(crate) target: ValueTarget<'a>,
}

/// An `operation-contract` item at `claim` for an external provider. The
/// provider request is emitted only after negotiation (FR-968).
#[allow(
    clippy::too_many_arguments,
    reason = "provider negotiation binds request identity, source package, claim selection, and emission limits"
)]
pub(crate) fn contract_provider_item_over<'a>(
    index: RequestIndex,
    backend: &BackendId,
    package: &'a CheckedPackage,
    packages: &'a ModelPackageInput,
    routed: Option<RequirementItem>,
    (emit, read): (EmitLimits, fsl_package::V2ReadLimits),
    selection: Result<
        crate::contract_check::ContractRequest<'a>,
        fsl_replay::contract_check::ContractSelection,
    >,
    shared: Option<Shared<'a>>,
    claim: &OccurrenceKey,
) -> AnalyzeItem<'a> {
    let family = claim_family(package, ItemKind::Formula, claim);
    AnalyzeItem::new_with_provider(
        index,
        family,
        Capability::OperationContract,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Checked(package),
            shared,
            packages,
            routed,
            emit,
            read,
            selection: ProviderSelection::Contract(selection.map(Box::new)),
        },
    )
}

/// The existing external-provider work for a selected authored temporal clause.
#[implements("FR-968-AC-5")]
#[allow(
    clippy::too_many_arguments,
    reason = "bind the original package, admitted read and temporal target to one existing provider work item"
)]
pub(crate) fn temporal_provider_item_over<'a>(
    index: RequestIndex,
    backend: &BackendId,
    package: &'a CheckedPackage,
    packages: &'a ModelPackageInput,
    routed: Option<RequirementItem>,
    (emit, read): (EmitLimits, fsl_package::V2ReadLimits),
    selection: Result<TemporalTarget<'a>, Refusal>,
    shared: Option<Shared<'a>>,
    claim: &OccurrenceKey,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_provider(
        index,
        claim_family(package, ItemKind::Formula, claim),
        Capability::TemporalSatisfaction,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Checked(package),
            shared,
            packages,
            routed,
            emit,
            read,
            selection: ProviderSelection::Temporal(selection.map(Box::new)),
        },
    )
}

/// The `composition` item at `target` for an external provider (FSpec
/// FR-348-AC-3). The provider request is emitted only after negotiation, and
/// carries the derived `premises` and the item's `options`.
pub(crate) fn composition_provider_item_over<'a>(
    index: RequestIndex,
    backend: &BackendId,
    package: &'a CheckedPackage,
    packages: &'a ModelPackageInput,
    (routed, emit, read): (
        Option<RequirementItem>,
        EmitLimits,
        fsl_package::V2ReadLimits,
    ),
    target: CompositionTarget,
    shared: Option<Shared<'a>>,
) -> AnalyzeItem<'a> {
    let family = claim_family(package, ItemKind::Formula, target.claim());
    AnalyzeItem::new_with_provider(
        index,
        family,
        Capability::Composition,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Checked(package),
            shared,
            packages,
            routed,
            emit,
            read,
            selection: ProviderSelection::Composition(target),
        },
    )
}

/// The FR-331 request item of the `composition` claim at `claim`, with
/// candidates computed from the current provider registrations and the
/// item's `options`.
pub(crate) fn routed_composition_item<'d>(
    registrations: impl IntoIterator<Item = &'d BackendDescriptor>,
    index: RequestIndex,
    claim: &OccurrenceKey,
    named: Option<&BackendId>,
) -> Option<RequirementItem> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        registry.register(descriptor.clone()).ok()?;
    }
    Some(RequirementItem::composition_clause(
        index,
        claim.clone(),
        registry.candidates(Capability::Composition, named),
    ))
}

/// Each provider item's verdict, or the refusal it settles with when no
/// request carried it, by request index.
pub(crate) type Settled = BTreeMap<RequestIndex, Result<ProviderAnswer, Refusal>>;

/// The package bytes of `package`'s own S4 emission, as the strict reader
/// admitted them back against `packages` (FR-940 "Inputs": the source
/// route's `AdmittedPackageRead`); `None` when they do not emit or are not
/// admitted.
pub(crate) fn admitted_bytes(
    package: &CheckedPackage,
    packages: &ModelPackageInput,
    emit: EmitLimits,
    limits: fsl_package::V2ReadLimits,
) -> Result<EmittedPackage, NotAdmitted> {
    let read = read_package(package, packages, emit, limits)?;
    Ok(read.emission().package().clone())
}

/// Why a compiled package has no admitted read.
pub(crate) enum NotAdmitted {
    /// The strict reader refused the package it was given back: the typed
    /// refusal, with the reader's code, cause and pointer.
    Refused(fsl_package::PackageAdmissionRefusal),
    /// The strict reader's admitted allocation was refused by the host.
    HostAllocationFailed(filament_contract_model::CheckedPackageHostAllocationFailed),
    /// The package did not emit, or the read failed for a reason that is no
    /// admission refusal: the emitter's own refusal when it named one.
    Other(Option<Box<fsl_package::EmitRefusal>>),
}

/// `package` emitted and read back through the strict reader against
/// `packages`.
pub(crate) fn read_package<'p>(
    package: &'p CheckedPackage,
    packages: &ModelPackageInput,
    emit: EmitLimits,
    limits: fsl_package::V2ReadLimits,
) -> Result<fsl_package::AdmittedPackageRead<'p>, NotAdmitted> {
    read_package_with_temporal_selections(package, packages, emit, limits, &[])
}

/// Read the source package under its checked acquisition's clock selections.
#[implements("FR-940-AC-21", "FR-621-AC-31")]
pub(crate) fn read_package_with_temporal_selections<'p>(
    package: &'p CheckedPackage,
    packages: &ModelPackageInput,
    emit: EmitLimits,
    limits: fsl_package::V2ReadLimits,
    selections: &[fsl_package::TemporalClockSelection],
) -> Result<fsl_package::AdmittedPackageRead<'p>, NotAdmitted> {
    read_package_with_graph(package, packages, emit, limits, selections).0
}

/// Read the source acquisition once, retaining its canonical graph if only
/// configured temporal clock selections prevent emission from completing.
#[implements("FR-940-AC-21", "FR-621-AC-31")]
pub(crate) fn read_package_with_graph<'p>(
    package: &'p CheckedPackage,
    packages: &ModelPackageInput,
    emit: EmitLimits,
    limits: fsl_package::V2ReadLimits,
    selections: &[fsl_package::TemporalClockSelection],
) -> (
    Result<fsl_package::AdmittedPackageRead<'p>, NotAdmitted>,
    Option<fsl_package::EmissionGraph>,
) {
    let Ok(identity) = LibraryName::new(package.graph().package_name()) else {
        return (Err(NotAdmitted::Other(None)), None);
    };
    let emission = match emit_selected_for_analysis(package, selections, emit) {
        fsl_package::AnalysisEmission::Complete(emission) => emission,
        fsl_package::AnalysisEmission::GraphOnly { graph, refusal } => {
            return (
                Err(NotAdmitted::Other(Some(Box::new(refusal)))),
                Some(graph),
            );
        }
        fsl_package::AnalysisEmission::Refused(refusal) => {
            return (Err(NotAdmitted::Other(Some(Box::new(refusal)))), None);
        }
    };
    let read = fsl_package::read_evaluation_emission(
        package,
        &emission,
        identity,
        packages,
        limits,
        emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .map_err(|refusal| {
        let typed = fsl_package::PackageAdmissionRefusal::of_import_view(&refusal, None);
        // A missing import names its identity from the exact bytes refused
        // by the read, under the same clock selections.
        let typed = match typed {
            Some(typed) if typed.code == Code::MissingImport => {
                fsl_package::PackageAdmissionRefusal::of_import_view(
                    &refusal,
                    Some(emission.package().bytes()),
                )
            }
            other => other,
        };
        typed.map_or_else(
            || {
                NotAdmitted::Other(match &refusal {
                    fsl_package::ImportViewRefusal::Emission { refusal, .. } => refusal.clone(),
                    _ => None,
                })
            },
            |typed| match typed.reader_failure.as_deref() {
                Some(fsl_package::PackageAdmissionReaderFailure::HostAllocationFailed(failure)) => {
                    NotAdmitted::HostAllocationFailed(*failure)
                }
                Some(_) | None => NotAdmitted::Refused(typed),
            },
        )
    });
    (read, None)
}

/// The one strict read of a run's package, borrowed by every item that
/// needs the admitted package or its bytes.
#[derive(Clone, Copy)]
pub(crate) struct Shared<'r> {
    /// The package as the strict reader admitted it, with what it was read
    /// from and under.
    pub(crate) read: fsl_package::SourceRead<'r>,
    /// The bytes that were read.
    pub(crate) emitted: &'r EmittedPackage,
}

impl<'r> Shared<'r> {
    /// The borrow of `read`, which was read against `domain_packages` and
    /// whose bytes were emitted under `selections`.
    pub(crate) fn of(
        read: &'r fsl_package::AdmittedPackageRead<'_>,
        domain_packages: &'r ModelPackageInput,
        selections: &'r [fsl_package::TemporalClockSelection],
    ) -> Self {
        Self {
            read: fsl_package::SourceRead::new(read, domain_packages, selections),
            emitted: read.emission().package(),
        }
    }
}

/// The provider items of one backend over one package, in request order.
type Group<'g, 'w> = (
    &'g Engine,
    &'g WorkPackage<'w>,
    Vec<(RequestIndex, &'g ProviderWork<'w>)>,
);

/// Send one FSpec FR-331 request to each external provider that `items`
/// route to, after routing and negotiation (FR-635), and return each item's
/// answer. Nothing is sent once `cancel` has fired: `run` settles every
/// item of a cancelled handle `incomplete`.
pub(crate) fn settle_items(
    engines: &Engines,
    items: &[AnalyzeItem<'_>],
    cancel: &Cancel,
) -> Settled {
    let mut settled = Settled::new();
    if cancel.cause().is_some() {
        return settled;
    }
    // The items of each backend and package, in request order.
    let mut groups: Vec<Group<'_, '_>> = Vec::new();
    for (engine, index, work) in items.iter().filter_map(|item| item.provider_route(engines)) {
        if work.selection.is_err() {
            continue;
        }
        let same = |group: &&mut (&Engine, &WorkPackage<'_>, _)| {
            group.0.id() == engine.id() && group.1.same(&work.package)
        };
        match groups.iter_mut().find(same) {
            Some(group) => group.2.push((index, work)),
            None => groups.push((engine, &work.package, vec![(index, work)])),
        }
    }
    for (engine, package, members) in groups {
        let Some(provider) = engine.provider() else {
            continue;
        };
        let mut routed = Vec::new();
        let mut targets = Vec::new();
        let mut indices = Vec::new();
        for (index, work) in &members {
            match (&work.routed, work.selection.target()) {
                (Some(item), Some(target)) => {
                    routed.push(item.at_index(RequestIndex::new(routed.len())));
                    targets.push(target);
                    indices.push(*index);
                }
                _ => {
                    settled.insert(
                        *index,
                        Err(Refusal::Failed(
                            InternalFault::new("external-provider", "routed-request-item")
                                .catalog_code(),
                        )),
                    );
                }
            }
        }
        if routed.is_empty() {
            continue;
        }
        let Some((_, first)) = members.first() else {
            continue;
        };
        let owned;
        let (bytes, dependencies) = match package {
            WorkPackage::Admitted(admitted) => (
                PackageBytes {
                    bytes: &admitted.bytes,
                    name: &admitted.name,
                },
                Some(admitted.dependencies.clone()),
            ),
            WorkPackage::Checked(package) => {
                let bytes = match first.shared {
                    Some(shared) => PackageBytes::of(shared.emitted),
                    None => match admitted_bytes(package, first.packages, first.emit, first.read) {
                        Ok(bytes) => {
                            owned = bytes;
                            PackageBytes::of(&owned)
                        }
                        Err(_) => {
                            for index in indices {
                                settled.insert(index, Err(Refusal::NotEmitted));
                            }
                            continue;
                        }
                    },
                };
                (
                    bytes,
                    crate::analyze::dependency_packages(package, first.emit),
                )
            }
        };
        let Ok(graph) = WireGraph::of_package_bytes(bytes.bytes()) else {
            for index in indices {
                settled.insert(index, Err(Refusal::NotEmitted));
            }
            continue;
        };
        let Some(dependencies) = dependencies else {
            for index in indices {
                settled.insert(index, Err(Refusal::NotEmitted));
            }
            continue;
        };
        let request = ProviderRequest {
            dependencies,
            graph,
            package: bytes,
            items: routed,
            targets,
            manifest: engines.registrations().collect(),
            descriptor: engine.descriptor(),
            limits: engines.options().provider_limits,
        };
        let answers = provider.settle(&request, cancel);
        let complete = answers.len() == indices.len();
        let mut answers = answers.into_iter();
        for (local_position, index) in indices.into_iter().enumerate() {
            let local_index = RequestIndex::new(local_position);
            let answer = match answers.next().filter(|_| complete) {
                Some(answer) => answer,
                None => match ProviderAnswer::new(local_index, ProviderVerdict::Unknown) {
                    Ok(answer) => answer,
                    Err(_) => {
                        settled.insert(
                            index,
                            Err(Refusal::Failed(CatalogCode::new(
                                "invalid_result",
                                "invalid-value",
                            ))),
                        );
                        continue;
                    }
                },
            };
            if answer
                .accounting
                .validate_identity(
                    local_index,
                    fsl_replay::outcome::accounting::AccountingSettlement::Result,
                )
                .is_err()
            {
                settled.insert(
                    index,
                    Err(Refusal::Failed(CatalogCode::new(
                        "invalid_result",
                        "invalid-value",
                    ))),
                );
                continue;
            }
            let refusal_index = match answer.plugin.as_ref() {
                Some(ProviderPluginInput::ResultRefusal { result_index, .. }) => {
                    Some(*result_index)
                }
                Some(ProviderPluginInput::EntryRefusal { refusal, .. }) => Some(refusal.item_index),
                Some(ProviderPluginInput::Terminal { .. } | ProviderPluginInput::Diagnostic(_))
                | None => None,
            };
            if refusal_index.is_some_and(|refusal_index| refusal_index != local_position) {
                settled.insert(
                    index,
                    Err(Refusal::Failed(CatalogCode::new(
                        "invalid_result",
                        "invalid-value",
                    ))),
                );
                continue;
            }
            let mut answer = answer;
            if answer.accounting.rebind(index).is_err() {
                settled.insert(
                    index,
                    Err(Refusal::Failed(CatalogCode::new(
                        "invalid_result",
                        "invalid-value",
                    ))),
                );
                continue;
            }
            settled.insert(index, Ok(answer));
        }
    }
    settled
}

/// Settle a provider item from its answer: a refusal of its target first,
/// then the refusal its request settled, then the verdict, whose
/// counterexample is replayed before it is anything but a candidate.
#[implements("FR-1044-AC-14", "FR-281-AC-27")]
#[implements("FR-968-AC-5")]
pub(crate) fn finish(
    work: ProviderWork<'_>,
    settled: Option<Result<ProviderAnswer, Refusal>>,
    cancel: &Cancel,
    engine: &Engine,
) -> EngineReport {
    let composition = matches!(work.selection, ProviderSelection::Composition(_));
    let declared = match &work.selection {
        ProviderSelection::Composition(target) => match &work.package {
            WorkPackage::Checked(package) => package
                .graph()
                .compositions()
                .iter()
                .find(|composition| composition.node() == target.claim().node())
                .and_then(interface_mismatch),
            WorkPackage::Admitted(_) => target.declared_mismatch.clone(),
        },
        _ => None,
    };
    let mut contract = None;
    let target = match work.selection {
        ProviderSelection::Temporal(Ok(_)) => None,
        ProviderSelection::Temporal(Err(refusal)) => return EngineReport::Refused(refusal),
        ProviderSelection::Value(Ok(target)) => Some(*target),
        ProviderSelection::Value(Err(Selection::NoForm))
        | ProviderSelection::Contract(Err(fsl_replay::contract_check::ContractSelection::NoForm)) =>
        {
            return EngineReport::Refused(crate::value_check::invalid_input());
        }
        ProviderSelection::Value(Err(Selection::MissingNode))
        | ProviderSelection::Contract(Err(
            fsl_replay::contract_check::ContractSelection::MissingNode
            | fsl_replay::contract_check::ContractSelection::Unbound(_),
        )) => return EngineReport::Refused(crate::value_check::incomplete_input()),
        ProviderSelection::Value(Err(Selection::Fault(fault)))
        | ProviderSelection::Contract(Err(fsl_replay::contract_check::ContractSelection::Fault(
            fault,
        ))) => return EngineReport::Refused(Refusal::Failed(fault.catalog_code())),
        // A contract and a composition have no value target to replay a
        // counterexample at: a `refuted` verdict is never accepted for them.
        ProviderSelection::Contract(Ok(request)) => {
            contract = Some(*request);
            None
        }
        ProviderSelection::Composition(_) => None,
    };
    let answer = match settled {
        Some(Ok(answer)) => answer,
        Some(Err(refusal)) => return EngineReport::Refused(refusal),
        None => {
            return EngineReport::Refused(Refusal::Failed(
                InternalFault::new("external-provider", "engine-holds-provider").catalog_code(),
            ));
        }
    };
    let index = match work.routed.as_ref() {
        Some(item) => item.index(),
        None => {
            return EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                "invalid_result",
                "invalid-value",
            )));
        }
    };
    let verdict = answer.verdict;
    let accounting = answer.accounting;
    if let Some(plugin) = answer.plugin {
        return match plugin {
            ProviderPluginInput::Terminal { value, diagnostic } => {
                match settle_plugin_terminal(
                    *value,
                    diagnostic.map(|diagnostic| *diagnostic),
                    index,
                    engine.id().clone(),
                ) {
                    Ok(report) => account_report(report, accounting),
                    Err(refusal) => EngineReport::Refused(refusal),
                }
            }
            ProviderPluginInput::Diagnostic(diagnostic) => {
                match finish_supported(
                    verdict,
                    cancel,
                    engine,
                    target,
                    contract,
                    declared,
                    composition,
                ) {
                    EngineReport::Provider(report) => account_report(
                        ProviderReport::Reported {
                            report,
                            diagnostic: *diagnostic,
                        },
                        accounting,
                    ),
                    refusal => refusal,
                }
            }
            input @ (ProviderPluginInput::ResultRefusal { .. }
            | ProviderPluginInput::EntryRefusal { .. }) => {
                match settle_plugin_input(input, index, engine.id().clone()) {
                    Ok(report) => account_report(report, accounting),
                    Err(refusal) => EngineReport::Refused(refusal),
                }
            }
        };
    }
    account_engine_report(
        finish_supported(
            verdict,
            cancel,
            engine,
            target,
            contract,
            declared,
            composition,
        ),
        accounting,
    )
}

fn account_report(
    report: ProviderReport,
    accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
) -> EngineReport {
    EngineReport::Provider(Box::new(ProviderReport::Accounted {
        report: Box::new(report),
        accounting,
    }))
}

fn account_engine_report(
    report: EngineReport,
    accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
) -> EngineReport {
    match report {
        EngineReport::Provider(report) => {
            EngineReport::Provider(Box::new(ProviderReport::Accounted { report, accounting }))
        }
        refusal => refusal,
    }
}

/// Settle owner-validated plugin input using FSL's routed item identity and
/// terminal constructors. No wire value or diagnostic is reconstructed.
#[implements("FR-281-AC-27")]
fn settle_plugin_terminal(
    value: fsl_replay::TerminalValue,
    diagnostic: Option<fsl_replay::OutcomeDiagnostic>,
    index: RequestIndex,
    backend: BackendId,
) -> Result<ProviderReport, Refusal> {
    if matches!(
        value.native_value(),
        fsl_replay::TerminalValue::Declined { .. }
    ) && diagnostic.is_none()
    {
        return Err(Refusal::Failed(
            InternalFault::new("external-provider", "decline-diagnostic-missing").catalog_code(),
        ));
    }
    let record = TerminalRecord::from_plugin_refusal_value(index, backend, value).map_err(
        |(_original, _refusal)| {
            Refusal::Failed(
                InternalFault::new("external-provider", "plugin-terminal-not-a-refusal")
                    .catalog_code(),
            )
        },
    )?;
    Ok(admitted_owner_result(record, diagnostic))
}

fn settle_plugin_input(
    plugin: ProviderPluginInput,
    index: RequestIndex,
    backend: BackendId,
) -> Result<ProviderReport, Refusal> {
    match plugin {
        ProviderPluginInput::ResultRefusal {
            refusal,
            result_index,
            received,
        } => Ok(plugin_result_refusal(
            refusal,
            index,
            backend,
            result_index,
            &received,
        )),
        ProviderPluginInput::EntryRefusal { refusal, received } => {
            Ok(plugin_entry_refusal(refusal, index, backend, &received))
        }
        ProviderPluginInput::Terminal { .. } | ProviderPluginInput::Diagnostic(_) => {
            unreachable!(
                "terminal and diagnostic-only plugin inputs are settled by their own paths"
            )
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn finish_supported(
    verdict: ProviderVerdict,
    cancel: &Cancel,
    engine: &Engine,
    target: Option<ValueTarget>,
    contract: Option<crate::contract_check::ContractRequest<'_>>,
    declared: Option<InterfaceMismatch>,
    composition: bool,
) -> EngineReport {
    let budget = engine
        .max_cases()
        .unwrap_or(manifest::DEFAULT_MAX_CASES)
        .get();
    match target {
        Some(target) => report(&target, verdict, cancel, budget),
        None => match verdict {
            ProviderVerdict::Proved => EngineReport::Provider(Box::new(ProviderReport::Proved)),
            ProviderVerdict::Unknown => EngineReport::Provider(Box::new(ProviderReport::Unknown)),
            ProviderVerdict::Failed { limit, cause } if limit.matches(cause) => {
                EngineReport::Provider(Box::new(ProviderReport::Failed(cause)))
            }
            ProviderVerdict::Failed { .. } => EngineReport::Refused(Refusal::Failed(
                InternalFault::new("external-provider", "limit-cause-mismatch").catalog_code(),
            )),
            ProviderVerdict::ProcessFailed { cause } => process_failure(cause),
            // FSpec FR-331-AC-63: a well-formed `interface-mismatch` is
            // admitted only when it equals the first mismatch the declaration
            // gives; any other is the reader's `invalid_result`.
            ProviderVerdict::Mismatch(claimed) if declared.as_ref() == Some(&claimed) => {
                EngineReport::Provider(Box::new(ProviderReport::Mismatch(claimed)))
            }
            ProviderVerdict::Mismatch(_) => {
                let mut detail = serde_json::Map::new();
                detail.insert("pointer".to_owned(), "/counterexample".into());
                EngineReport::Refused(Refusal::failed_with_detail(
                    CatalogCode::new("invalid_result", "invalid-value"),
                    detail,
                ))
            }
            // A composition has no replay: its counterexample is not
            // replayable (FSpec FR-290 "Replay context").
            ProviderVerdict::Refuted { .. } if composition => EngineReport::Provider(Box::new(
                ProviderReport::ReplayRefused(fsl_foundation::Code::UnknownRequiredFeature),
            )),
            ProviderVerdict::Refuted { .. } => {
                EngineReport::Provider(Box::new(ProviderReport::ReplayParity))
            }
            ProviderVerdict::RefutedContract { counterexample } => match contract {
                Some(request) => read_contract(request, &counterexample),
                // A `contract-counterexample` belongs to an `operation-contract`
                // item only (FR-968 "Verdicts").
                None => EngineReport::Provider(Box::new(ProviderReport::ReplayParity)),
            },
            ProviderVerdict::RefutedUnusable { reason } => {
                EngineReport::Provider(Box::new(ProviderReport::Unusable(reason)))
            }
        },
    }
}

/// The provider's verdict as the arm's report: a counterexample is replayed
/// before it is anything but a candidate.
fn report(
    target: &ValueTarget<'_>,
    verdict: ProviderVerdict,
    cancel: &Cancel,
    budget: u64,
) -> EngineReport {
    let counterexample = match verdict {
        ProviderVerdict::Proved => return EngineReport::Provider(Box::new(ProviderReport::Proved)),
        // An interface mismatch answers a `composition` item, whose target
        // is never a value target.
        ProviderVerdict::Mismatch(_) => {
            return EngineReport::Refused(crate::value_check::invalid_input());
        }
        ProviderVerdict::Unknown => {
            return EngineReport::Provider(Box::new(ProviderReport::Unknown));
        }
        ProviderVerdict::Failed { limit, cause } => {
            if !limit.matches(cause) {
                return EngineReport::Refused(Refusal::Failed(
                    InternalFault::new("external-provider", "limit-cause-mismatch").catalog_code(),
                ));
            }
            return EngineReport::Provider(Box::new(ProviderReport::Failed(cause)));
        }
        ProviderVerdict::ProcessFailed { cause } => return process_failure(cause),
        ProviderVerdict::Refuted { counterexample } => counterexample,
        // A contract counterexample answers no value item.
        ProviderVerdict::RefutedContract { .. } => {
            return EngineReport::Provider(Box::new(ProviderReport::ReplayParity));
        }
        // FR-290: an unusable counterexample is settled without replay.
        ProviderVerdict::RefutedUnusable { reason } => {
            return EngineReport::Provider(Box::new(ProviderReport::Unusable(reason)));
        }
    };
    let parameters = target.parameters().iter().map(|p| p.wire()).collect();
    let claim = target.claim().clone();
    let replayed = |report| EngineReport::Provider(Box::new(ProviderReport::Replayed(report)));
    match confirm_reported(target, &counterexample, cancel, budget) {
        Ok((outcome, _)) => replayed(ValueReport::Found(outcome, parameters, claim)),
        Err(ValueRefusal::Unsupported(form, reason)) => {
            replayed(ValueReport::Unsupported(form, reason))
        }
        Err(ValueRefusal::Fault(fault)) => {
            EngineReport::Refused(Refusal::Failed(fault.catalog_code()))
        }
        // `confirm_reported` replays at the reported integers and never
        // asks for a bound.
        Err(ValueRefusal::RequiresBound) => EngineReport::Refused(Refusal::Failed(
            InternalFault::new("external-provider", "replay-needs-no-bound").catalog_code(),
        )),
    }
}

fn process_failure(cause: ToolFailure) -> EngineReport {
    match cause {
        ToolFailure::Crash | ToolFailure::NonzeroExit => {
            EngineReport::Provider(Box::new(ProviderReport::Failed(cause)))
        }
        _ => EngineReport::Refused(Refusal::Failed(
            InternalFault::new("external-provider", "process-cause-mismatch").catalog_code(),
        )),
    }
}

/// The certification of a provider's proof (FSpec FR-331, FR-354): a linked
/// first-party provider is `uncertified`, a plugin process `trusted`.
fn certification(origin: ProviderOrigin) -> Certification {
    match origin {
        ProviderOrigin::Linked => Certification::Uncertified,
        ProviderOrigin::Process => Certification::Trusted,
    }
}

/// The `inconclusive`/`replay-parity` record of a provider refutation FSL
/// cannot confirm by replay.
fn replay_parity_record(index: RequestIndex, backend: BackendId) -> TerminalRecord {
    TerminalRecord::inconclusive(
        index,
        backend,
        InconclusiveCause::ReplayParity(fsl_replay::DisagreementCause::Verdicts {
            proved: fsl_replay::Verdict::from_category(
                filament_semantic_value::catalog::Category::Violation,
            ),
            replayed: fsl_replay::Verdict::from_category(
                filament_semantic_value::catalog::Category::Success,
            ),
        }),
    )
}

/// Settle the arm's report as the item's FR-331 terminal record, with the
/// counterexample a `refuted` item keeps.
pub(crate) fn settle_record(
    report: ProviderReport,
    index: RequestIndex,
    backend: BackendId,
    origin: ProviderOrigin,
) -> (TerminalRecord, Option<ProviderCounterexample>) {
    match report {
        ProviderReport::Accounted { report, .. } | ProviderReport::Reported { report, .. } => {
            settle_record(*report, index, backend, origin)
        }
        ProviderReport::Admitted { record, .. } => (*record, None),
        ProviderReport::Proved => (
            TerminalRecord::proved_by_provider(index, backend, certification(origin)),
            None,
        ),
        ProviderReport::Unknown => (
            TerminalRecord::inconclusive(
                index,
                backend,
                InconclusiveCause::SolverInconclusive {
                    trace: None,
                    replay: None,
                },
            ),
            None,
        ),
        ProviderReport::ReplayParity => (replay_parity_record(index, backend), None),
        ProviderReport::Unusable(reason) => (
            replay_parity_record(index, backend),
            Some(ProviderCounterexample::Unusable(reason)),
        ),
        ProviderReport::ReplayRefused(code) => (
            TerminalRecord::inconclusive(index, backend, InconclusiveCause::ReplayRefused(code)),
            None,
        ),
        ProviderReport::Failed(cause) => (TerminalRecord::tool_failed(index, backend, cause), None),
        ProviderReport::Replayed(report) => {
            let (record, found) = crate::value_check::settle(report, index, backend);
            (
                record,
                found.map(|found| ProviderCounterexample::Assignments(Box::new(found))),
            )
        }
        ProviderReport::Mismatch(found) => (
            TerminalRecord::refuted_by_interface_mismatch(index, backend),
            Some(ProviderCounterexample::Mismatch(Box::new(found))),
        ),
        ProviderReport::Contract(report) => {
            let (record, found) = crate::contract_check::settle(report, index, backend);
            (
                record,
                found.map(|(found, wire)| {
                    ProviderCounterexample::Contract(crate::analyze::Spelled {
                        found: Box::new(found),
                        wire,
                    })
                }),
            )
        }
    }
}

/// FSpec FR-322 "Scope": `premises` with the ids of each `component-guarantee`
/// key written against the graph of that slot's component package, which the
/// request's `dependencies` carry. Assumptions remain the slot indices
/// derived from this composition's declaration.
#[ix_trace_rs::string_edge]
#[implements("FR-1044-AC-11", "FR-1044-AC-15")]
fn component_premises(
    graphs: &BTreeMap<String, WireGraph>,
    packages: &fsl_semantics::check::ComponentPackages,
    premises: &[serde_json::Value],
    assumptions: &[Vec<usize>],
) -> Result<Vec<serde_json::Value>, serde_json::Error> {
    use fsl_semantics::check::wire_id::{component_key_held, key_subject_package};
    use serde::ser::Error as _;
    let mut assumed = assumptions.iter();
    premises
        .iter()
        .map(|premise| {
            let mut premise = premise.clone();
            if premise["role"] != "component-guarantee" {
                return Ok(premise);
            }
            let key = premise["key"].clone();
            let graph = key_subject_package(&key)
                .filter(|package| packages.holds_package(package))
                .and_then(|package| graphs.get(package))
                .ok_or_else(|| {
                    serde_json::Error::custom("a component-guarantee key names no dependency")
                })?;
            let expected = assumed.next().ok_or_else(|| {
                serde_json::Error::custom("a component guarantee has no derived assumption vector")
            })?;
            premise["key"] =
                component_key_held(graph, &key, expected).map_err(serde_json::Error::custom)?;
            Ok(premise)
        })
        .collect()
}

/// A provider's `contract-counterexample` read by FSpec FR-485 "Replay"
/// over the item's own subject: a reproduced violation settles `refuted`, a
/// bound one `replay-refused`, any other `replay-parity` (FR-968 "Verdicts").
#[implements("FR-262-AC-14")]
fn read_contract(
    request: crate::contract_check::ContractRequest<'_>,
    received: &fsl_replay::contract_check::ContractCounterexampleDocument,
) -> EngineReport {
    use crate::contract_check::ContractRefusal;
    use crate::contract_check::{read_received, ContractOutcome, ContractReport, ReceivedContract};
    let found = |outcome| EngineReport::Provider(Box::new(ProviderReport::Contract(outcome)));
    match read_received(request, received) {
        Ok(ReceivedContract::Reproduced(reproduced, wire)) => found(ContractReport::Found(
            ContractOutcome::Refuted(reproduced, wire),
        )),
        Ok(ReceivedContract::NotReproduced) => {
            EngineReport::Provider(Box::new(ProviderReport::ReplayParity))
        }
        Ok(ReceivedContract::ReplayRefused) => EngineReport::Provider(Box::new(
            ProviderReport::ReplayRefused(fsl_foundation::Code::UnsupportedProjection),
        )),
        Err(ContractRefusal::Unsupported(form, reason)) => {
            found(ContractReport::Unsupported(form, reason))
        }
        Err(ContractRefusal::CrossModelState(form, models)) => {
            found(ContractReport::CrossModelState(form, models))
        }
        Err(ContractRefusal::Expansion(stop)) => {
            EngineReport::Refused(crate::analyze::items::native_construction(stop))
        }
        Err(ContractRefusal::Admission) => EngineReport::Refused(Refusal::Failed(
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
        )),
        Err(ContractRefusal::Fault(fault)) => {
            EngineReport::Refused(Refusal::Failed(fault.catalog_code()))
        }
    }
}

/// Emit `package`'s source with its clock selections. A package linked from a
/// prepared source owner is an explicit independent operation: it supplies a
/// new caller-owned E4 budget, borrows the retained source captures, and pays its
/// own traversal. A completed remembered emission is still reused.
pub(crate) fn emit_selected(
    package: &CheckedPackage,
    selections: &[fsl_package::TemporalClockSelection],
    limits: EmitLimits,
) -> Result<fsl_package::Emission, fsl_package::EmitRefusal> {
    if !package.has_original_source_operation() {
        return fsl_package::emit_checked_with_temporal_selections(package, selections, limits);
    }
    if selections.is_empty() && package.remembered_emission().is_some() {
        return fsl_package::emit_checked(package, limits);
    }
    let cancel = Cancel::new();
    let mut owner = fsl_package::UseEmissionBudget::new(limits, &cancel);
    let mut operation = package.source_emission_operation(&mut owner)?;
    operation.emit_with_temporal_selections(selections, limits)
}

/// The analysis pass of [`emit_selected`], over an explicit independent owner.
pub(crate) fn emit_selected_for_analysis(
    package: &CheckedPackage,
    selections: &[fsl_package::TemporalClockSelection],
    limits: EmitLimits,
) -> fsl_package::AnalysisEmission {
    if !package.has_original_source_operation() {
        return fsl_package::emit_checked_for_analysis(package, selections, limits);
    }
    let cancel = Cancel::new();
    let mut owner = fsl_package::UseEmissionBudget::new(limits, &cancel);
    // Bind the result so the operation's borrow of `owner` ends before `owner` drops (E0597).
    let emission = match package.source_emission_operation(&mut owner) {
        Ok(mut operation) => operation.emit_for_analysis(selections, limits),
        Err(refusal) => fsl_package::AnalysisEmission::Refused(refusal),
    };
    emission
}

#[cfg(test)]
mod item_projection_tests {
    use super::*;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_replay::{Certification, ItemLabel, OutcomeItemError, ProofBasis};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-286-AC-14")]
    fn provider_item_spends_one_request_owner_and_preserves_denial() {
        let results = |bytes| ProviderResults {
            records: vec![TerminalRecord::proved(
                RequestIndex::new(0),
                BackendId::new("provider-fixture"),
                1,
            )],
            counterexamples: vec![],
            diagnostics: vec![],
            output_admission: std::cell::RefCell::new(OutputAdmission::new(
                OutputAdmissionLimits {
                    work_units: 100_000,
                    output_bytes: bytes,
                },
            )),
        };
        let mut probe = results(100_000);
        let item = probe.item(RequestIndex::new(0)).unwrap().unwrap();
        assert_eq!(item.request_index(), RequestIndex::new(0));
        assert_eq!(item.result(), ItemLabel::Proved);
        assert_eq!(item.certification(), Some(Certification::Certified));
        let cost = probe.output_admission.borrow().output_bytes();
        assert!(cost > 0);

        let mut exact = results(cost);
        assert!(exact.item(RequestIndex::new(99)).unwrap().is_none());
        assert_eq!(exact.output_admission.borrow().output_bytes(), 0);
        let first = exact.item(RequestIndex::new(0)).unwrap().unwrap();
        assert_eq!(first.result(), ItemLabel::Proved);
        assert_eq!(exact.output_admission.borrow().output_bytes(), cost);
        for _ in 0..2 {
            let failure = exact.item(RequestIndex::new(0)).unwrap_err();
            assert!(matches!(failure,
                OutcomeItemError::CauseProjection(fsl_replay::CauseCodecError::OutputAdmission(
                    OutputAdmissionFailure::OutputBytes { limit, consumed, requested }
                )) if limit == cost && consumed == cost && requested > 0
            ));
            assert_eq!(exact.output_admission.borrow().output_bytes(), cost);
            assert_eq!(exact.records[0].request_index(), RequestIndex::new(0));
            assert!(matches!(
                exact.records[0].value().proof_basis(),
                Some(ProofBasis::Checks { success_checks: 1 })
            ));
            assert_eq!(
                exact.records[0].value().certification(),
                Some(Certification::Certified)
            );
        }
    }
}
