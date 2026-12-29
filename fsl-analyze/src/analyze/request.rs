// SPDX-License-Identifier: AGPL-3.0-or-later
//! The operation-owned request boundary shared by analyze and the provider.

pub(crate) use fsl_engine_protocol::protocol_analysis::recording_request::RecordingCompensationLimits;
use fsl_semantics::check::capability_applies_to_declaration;
use std::collections::BTreeMap;
use std::sync::Arc;

use filament_checked::model::capability::Capability;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_route::request::{ExtentClassification, ItemKind};
use fsl_route::{Candidate, EvidenceKind, Mode};
use ix_trace_rs::implements;

use super::{AnalyzePhaseObserver, AnalyzeRouteObserver, DispositionDiagnostic};
use fsl_replay_base::source_provision::SourceProvision;

fn route_cache_owner(limits: &super::AnalyzeLimits) -> filament_exact::StorageBudget {
    let setting = fsl_foundation::Setting::StorageCacheBytes;
    fsl_foundation::cache::cache_owner(
        limits
            .engines
            .get(setting)
            .unwrap_or_else(|| setting.default_bound().unwrap_or(0)),
    )
}

/// A source named by the package was absent from its provision.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("missing source {authority}:{identity}")]
pub struct ProvisionRefusal {
    /// The missing source's declared authority.
    pub authority: String,
    /// The missing source's declared identity.
    pub identity: String,
}

impl ProvisionRefusal {
    /// FR-098's missing-selection refusal.
    pub const fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        filament_semantic_value::catalog::CatalogCode::new("missing_import", "missing-selection")
    }
}

/// How a `global-conformance` item assesses its recording (FR-896).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum AssessmentMode {
    /// The whole recording at once.
    #[default]
    Batch,
    /// One observation at a time, in causal order, with every prefix.
    Incremental,
}

impl AssessmentMode {
    /// The request word.
    pub fn word(self) -> &'static str {
        match self {
            Self::Batch => "batch",
            Self::Incremental => "incremental",
        }
    }
}

/// Common options of one requested claim.
#[derive(Clone, Debug, Default)]
pub struct ItemOptions {
    /// Complete aggregate success requires this item.
    pub required: bool,
    /// Optional finite assignment/case budget of the native check arms.
    pub max_cases: Option<std::num::NonZeroU64>,
    /// EN-6's search-pass and checker work bound, `zone_check.max_check_work`.
    pub max_check_work: Option<std::num::NonZeroU64>,
    /// A schedulability item's `max_states`: EN-6's symbolic states.
    pub max_states: Option<std::num::NonZeroU64>,
    /// A schedulability item's `max_transitions`: EN-6's symbolic edges.
    pub max_transitions: Option<std::num::NonZeroU64>,
    /// The provisioned document a `finite-replay` item replays.
    pub trace: Option<fsl_semantics::model::observation::DocumentRef>,
    /// The provisioned FR-739 finite trace population for a finite hyper item.
    pub traces: Option<fsl_semantics::model::observation::DocumentRef>,
    /// The provisioned FR-737 execution assessed by `global-conformance`.
    pub recording: Option<fsl_semantics::model::observation::DocumentRef>,
    /// The caller's original object-root wire value for a recording claim.
    pub assessed_root: Option<serde_json::Value>,
    /// The checked root draft consumed by the recording producer.
    pub assessed_root_draft: Option<fsl_replay::protocol_analysis::AssessedRootDraft>,
    /// The explicitly selected origin workflow key (FSpec FR-520-AC-22).
    pub execution_instance: Option<fsl_foundation::WorkflowInstanceKey>,
    /// The unadmitted on-each workflow selection (FSpec FR-520-AC-23).
    pub workflow_bindings:
        Option<crate::protocol_analysis::recording_workflow_bindings::RecordingWorkflowBindings>,
    /// The caller's activated role population for a recording assessment.
    pub population: Option<serde_json::Value>,
    /// How the recording is assessed, when the item names a mode.
    pub assessment: Option<AssessmentMode>,
    /// The named backend's options (FSpec FR-196, FR-331 `options`),
    /// each one the backend publishes (FR-967); empty when none are given.
    pub backend_options: std::collections::BTreeMap<String, String>,
    /// Prove-only authored input and request context used for diagnostics,
    /// path resolution after routing, and request echoes.
    #[doc(hidden)]
    pub prove_authored_options: Option<ProveOptionContext>,
    /// Input item index owning the authored prove options.
    #[doc(hidden)]
    pub prove_pointer_index: Option<usize>,
    /// Protocol-analysis request settings, for `local-projection` and
    /// `realizability` (FR-636).
    pub protocol_analysis: Option<ProtocolAnalysisSelection>,
}

/// Non-wire data owned by a prove request item and carried through expansion.
#[derive(Clone, Debug, Default)]
pub struct ProveOptionContext {
    /// The exact authored map; `None` preserves an omitted request member.
    pub authored_options: Option<std::collections::BTreeMap<String, String>>,
    /// Directory against which a selected Kani or Verus path is resolved.
    pub request_dir: Option<std::path::PathBuf>,
}

/// The request members of one local-projection or realizability item.
#[derive(Clone, Debug)]
pub struct ProtocolAnalysisSelection {
    /// The required profile word (FR-575).
    pub profile: String,
    /// The required path bound (ADR-036 PA-14).
    pub max_depth: u64,
    /// The required local-history bound, used by realizability (PA-14).
    pub max_history: Option<u64>,
    /// The role selected by `options.role`, for projection.
    pub role: Option<String>,
    /// The claim's explicitly supplied assessed root (FR-574).
    pub assessed_root: Option<serde_json::Value>,
    /// The validated checked-object root consumed by the engine.
    pub assessed_root_draft: fsl_replay::protocol_analysis::AssessedRootDraft,
    /// The protocol subject selected by `temporal.subject.protocol`.
    pub protocol: Option<ProtocolBinding>,
    /// The admitted role-knowledge premise, preserving unstated and empty.
    pub role_knowledge: Option<Option<std::collections::BTreeSet<String>>>,
    /// The admitted environment premise, preserving unstated and empty.
    pub environment: Option<Option<std::collections::BTreeSet<String>>>,
}

/// One claim occurrence and its kind-specific, subject-free settings.
pub struct ClaimItem {
    /// The original request index.
    pub request_index: RequestIndex,
    /// The checked claim occurrence; resolved against the operation's package.
    pub claim: OccurrenceKey,
    /// The requested capability.
    pub kind: Capability,
    /// The caller's extent classification, independent of proof bounds.
    pub extent: ExtentClassification,
    /// A caller-named backend, when present.
    pub backend: Option<BackendId>,
    /// The candidate set computed by the caller.
    pub candidates: Vec<Candidate>,
    /// Common request settings.
    pub options: ItemOptions,
    /// The capability's own request settings.
    pub form: Option<ItemForm>,
}

/// A requested key does not identify a checked claim of the requested kind.
#[derive(Debug, thiserror::Error)]
pub enum ClaimRefusal {
    /// No checked claim matches this complete occurrence key.
    #[error("unknown checked claim")]
    UnknownClaim,
    /// Admitting the checked claim stopped under the route context.
    #[error("checked claim admission stopped: {0:?}")]
    Stopped(filament_exact::Stop),
}

impl ClaimItem {
    pub(super) fn temporal_kind(&self) -> ItemKind {
        match &self.form {
            Some(ItemForm::Temporal(form)) => form.item_kind,
            _ => ItemKind::Formula,
        }
    }

    /// Resolve a claim against its owning checked package before configuring it.
    ///
    /// # Errors
    /// Returns [`ClaimRefusal::UnknownClaim`] for an absent node, a different
    /// occurrence, or a claim to which `kind` does not apply.
    pub fn new(
        package: &fsl_package::CheckedPackage,
        request_index: RequestIndex,
        claim: OccurrenceKey,
        kind: Capability,
        extent: ExtentClassification,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ClaimRefusal> {
        let graph = package.checker_record();
        let family = crate::claim_family::claim_family(package, ItemKind::Formula, &claim);
        // A task-set claim's node is minted beside the semantic graph
        // (FSpec FR-482), so its occurrence is the checked claim's own.
        let mut occurrences = graph
            .occurrences(bounds, storage)
            .map_err(ClaimRefusal::Stopped)?;
        let graph_occurs =
            occurrences.any(|(node, origin, _)| node == *claim.node() && origin == *claim.origin());
        let mut schedule_occurs = false;
        for checked in graph.checked().task_sets().claims() {
            if fsl_semantics::source::schedule_claim_occurrence(checked, bounds, storage)
                .map_err(ClaimRefusal::Stopped)?
                .as_ref()
                == Some(&claim)
            {
                schedule_occurs = true;
                break;
            }
        }
        let occurs = graph_occurs || schedule_occurs;
        let wrong_authored_occurrence = names_other_occurrence(graph, &claim)
            || graph
                .finite_hyper_clauses()
                .iter()
                .find(|clause| clause.identity() == Some(claim.node()))
                .and_then(|clause| clause.occurrence())
                .is_some_and(|occurrence| occurrence != &claim);
        if !occurs
            || wrong_authored_occurrence
            || family.is_none_or(|family| !capability_applies_to_declaration(kind, family))
        {
            return Err(ClaimRefusal::UnknownClaim);
        }
        let form = if kind == Capability::TemporalSatisfaction {
            graph
                .finite_hyper_clauses()
                .iter()
                .find(|clause| clause.identity() == Some(claim.node()))
                .map(|clause| clause.checked_copy(bounds, storage))
                .transpose()
                .map_err(ClaimRefusal::Stopped)?
                .map(FiniteHyperItem::from)
                .map(ItemForm::FiniteHyper)
        } else {
            None
        };
        Ok(Self {
            request_index,
            claim: claim.clone(),
            kind,
            extent,
            backend: None,
            candidates: Vec::new(),
            options: ItemOptions::default(),
            form,
        })
    }
}

/// The request form of a kind that has one.
#[allow(
    clippy::large_enum_variant,
    reason = "a public request form built by value at many call sites; boxing is an API change"
)]
pub enum ItemForm {
    /// An authored temporal clause.
    Temporal(TemporalItem),
    /// An exact or statistical probabilistic claim.
    Probabilistic(ProbabilisticItem),
    /// A hybrid-dynamics request; only an engine implementing this form runs it.
    Hybrid(HybridItem),
    /// A checked FR-898 clause over a request-supplied finite trace population.
    FiniteHyper(FiniteHyperItem),
    /// A component composition and its derived premise slots (FSL FR-1044).
    Composition(CompositionItem),
}

/// A `composition` item's request members beside its claim's.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompositionItem {
    /// The derived premise slots, each `{role, key}` (FSpec FR-331
    /// `premises`).
    pub premises: Vec<serde_json::Value>,
    /// The derived `assumptions` (FSpec FR-331, FR-491 "Assumption
    /// binding"): one array per `component-guarantee` entry of `premises`,
    /// in `premises` order, of the `premises` indices of the peer entries it
    /// assumes.
    pub assumptions: Vec<Vec<usize>>,
    /// The package of each `components` entry and of the component of each
    /// guarantee clause: the graphs the ids of the slots index (FSpec FR-322
    /// "Scope").
    pub components: fsl_semantics::check::ComponentPackages,
}

/// The checked finite-hyper clause selected by a temporal-satisfaction item.
pub struct FiniteHyperItem {
    /// The checked clause whose body is evaluated over the selected traces.
    pub clause: fsl_semantics::check::CheckedFiniteHyperClause,
    /// The caller's original file spelling, absent for bytes-only provisions.
    pub population_path: Option<Arc<str>>,
}

impl From<fsl_semantics::check::CheckedFiniteHyperClause> for FiniteHyperItem {
    #[implements("FSpec-FR-520-AC-15")]
    fn from(clause: fsl_semantics::check::CheckedFiniteHyperClause) -> Self {
        Self {
            clause,
            population_path: None,
        }
    }
}

/// Hybrid item settings kept distinct from temporal and probabilistic forms.
#[derive(Debug, Default)]
pub struct HybridItem {
    /// The item's proof bounds (FR-750). A hybrid claim's request item names
    /// no subject to substitute them into (FR-447 writes `domains` for an
    /// unbounded claim only), so document resolution leaves this empty and
    /// the provider request does not carry it.
    pub proof_bounds: Vec<fsl_foundation::bound::ProofBound>,
    /// The item's `hybrid.limits` (FR-750): a member left unset takes the
    /// serving descriptor's published bound.
    pub limits: fsl_replay::SolverBudget,
    /// The item's FSpec FR-331 `options`.
    pub options: std::collections::BTreeMap<String, String>,
}

/// Temporal request settings, with no separately supplied model subject.
pub struct TemporalItem {
    /// The proof-bound substitution of the subject.
    pub proof_bounds: Vec<fsl_foundation::bound::ProofBound>,
    /// Formula or derived temporal item.
    pub item_kind: ItemKind,
    /// The abstract subject selected by a refinement item.
    pub abstract_subject: Option<fsl_route::request::AbstractSubject>,
    /// The original admitted native selection of the abstract protocol.
    pub abstract_protocol_selection: Option<super::document::ProtocolSelection>,
    /// The same declaration-owned binding used by checking and replay.
    pub abstract_protocol_binding: Option<fsl_replay::ProtocolBindingData>,
    /// A refinement item's abstract initial snapshots (FR-630); the
    /// concrete subject's when absent.
    pub abstract_initial: Option<Vec<fsl_semantics::model::observation::DocumentRef>>,
    /// The resolved fairness constraints of the checked clause.
    pub fairness: Vec<filament_semantic_value::fairness::FairnessConstraint>,
    /// A requested stutter-closure premise, when supplied.
    pub stutter_closure: Option<bool>,
    /// The search horizon; no horizon when absent.
    pub max_depth: Option<usize>,
    /// The model search and automaton budgets.
    pub limits: fsl_replay::ModelCheckLimits,
    /// Model-check budgets explicitly supplied by the caller.
    pub requested_limits: Vec<fsl_replay::ModelCheckLimit>,
    /// Explicit EN-6 liveness product and certificate checker work bound.
    pub max_check_work: Option<std::num::NonZeroU64>,
    /// The most successor candidates one expansion enumerates.
    pub max_candidates: u64,
    /// The qualified checker's SMT encoding budgets.
    pub smt_encoding: Option<fsl_replay::SmtEncodingLimits>,
    /// The linked SMT item's explicit deterministic query step limit.
    pub smt_max_solver_steps: Option<std::num::NonZeroU64>,
    /// The linked SMT item's explicit query wall-clock limit in seconds.
    pub smt_max_solver_time: Option<std::num::NonZeroU64>,
    /// The reductions the caller selected.
    pub reductions: fsl_route::reductions::Reductions,
    /// The checked node key of the selected state constraint. The request
    /// echo writes this key on the wire while model checking reads its name.
    pub constraint_node_key: Option<filament_exact::NodeKey>,
    /// The most live clocks one timed state holds (FSpec FR-415); the
    /// published default when absent.
    pub max_clocks: Option<std::num::NonZeroU64>,
    /// The request's `reductions` member as written, until it is admitted over
    /// the unit's declarations (FR-623).
    pub pending_reductions: Option<serde_json::Value>,
    /// The witness walks per initial state of a `possible` claim (FSpec
    /// FR-392); the published default when absent.
    pub witness_samples: Option<u64>,
    /// The witness-sampling seed; the published default when absent.
    pub seed: Option<u64>,
    /// FSL FR-1033: the protocol subject the item is decided over; the model
    /// subject when absent.
    pub protocol: Option<ProtocolBinding>,
    /// FR-225's `max_store_buffer`; EN-1's default when absent.
    pub max_store_buffer: Option<u64>,
    /// FR-225's `max_messages`; EN-1's default when absent.
    pub max_messages: Option<u64>,
    /// The most live instances one activation holds (FSpec FR-428); EN-1's
    /// default when absent.
    pub max_live_instances: Option<u64>,
    /// The recording-mode compensation limits (FSpec FR-059, FR-636).
    pub recording_compensation_limits: RecordingCompensationLimits,
}

impl TemporalItem {
    /// Copy request settings while admitting every proof-bound value under
    /// the route's value and storage limits.
    pub(crate) fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            proof_bounds: self
                .proof_bounds
                .iter()
                .map(|bound| bound.checked_copy(bounds, storage))
                .collect::<Result<Vec<_>, _>>()?,
            item_kind: self.item_kind,
            abstract_subject: self.abstract_subject.clone(),
            abstract_protocol_selection: self.abstract_protocol_selection.clone(),
            abstract_protocol_binding: self.abstract_protocol_binding.clone(),
            abstract_initial: self.abstract_initial.clone(),
            fairness: self.fairness.clone(),
            stutter_closure: self.stutter_closure,
            max_depth: self.max_depth,
            limits: self.limits,
            requested_limits: self.requested_limits.clone(),
            max_check_work: self.max_check_work,
            max_candidates: self.max_candidates,
            smt_encoding: self.smt_encoding,
            smt_max_solver_steps: self.smt_max_solver_steps,
            smt_max_solver_time: self.smt_max_solver_time,
            reductions: self.reductions.clone(),
            constraint_node_key: self.constraint_node_key.clone(),
            max_clocks: self.max_clocks,
            pending_reductions: self.pending_reductions.clone(),
            witness_samples: self.witness_samples,
            seed: self.seed,
            protocol: self.protocol.clone(),
            max_store_buffer: self.max_store_buffer,
            max_messages: self.max_messages,
            max_live_instances: self.max_live_instances,
            recording_compensation_limits: self.recording_compensation_limits.clone(),
        })
    }
}

/// FSL FR-1033: a protocol subject as a request binds it (FSpec FR-433's
/// `protocol-subject` spelling), with the request's memory selection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolBinding {
    /// The declared name of the protocol clause.
    pub protocol: String,
    /// The `over` object as its population identity and key; `None` when the
    /// request gives none.
    pub over: Option<(String, String)>,
    /// Each static role's binding.
    pub roles: Vec<fsl_eval::model_subject::RoleBinding>,
    /// Typed Quire RoleAssignment provenance for roles selected by the caller.
    /// These records are not authority claims and do not alter FSL semantics.
    pub quire_assignments: Vec<QuireRoleAssignmentBinding>,
    /// Each symbolic capacity's binding.
    pub capacities: Vec<fsl_eval::model_subject::CapacityBinding>,
    /// The request's `memory` selection (FR-219).
    pub memory: Vec<fsl_eval::simulation::protocol::MemorySelection>,
    /// The effective model of each outermost `parallel`, by scoped path.
    pub effective: Vec<(String, filament_semantic_value::memory::MemoryModelName)>,
}

/// One Quire RoleAssignment carried beside its FSL role binding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuireRoleAssignmentBinding {
    /// The checked FSL role this provenance accompanies.
    pub role: String,
    /// The expected RoleSpec supplied independently of the assignment.
    pub expected_role_spec: super::document::QuireIdentity,
    /// The selected scope supplied independently of the assignment.
    pub selected_scope: super::document::QuireIdentity,
    /// The already-resolved Quire inputs and PLAT-1864 classification.
    pub assignment: super::document::QuireRoleAssignmentSelection,
}

impl Default for TemporalItem {
    fn default() -> Self {
        Self {
            proof_bounds: Vec::new(),
            item_kind: ItemKind::Formula,
            abstract_subject: None,
            abstract_protocol_selection: None,
            abstract_protocol_binding: None,
            abstract_initial: None,
            fairness: Vec::new(),
            stutter_closure: None,
            max_depth: None,
            limits: fsl_replay::ModelCheckLimits::default(),
            requested_limits: Vec::new(),
            max_check_work: None,
            max_candidates: super::DEFAULT_CLAUSE_MAX_CANDIDATES,
            smt_encoding: None,
            smt_max_solver_steps: None,
            smt_max_solver_time: None,
            reductions: fsl_route::reductions::Reductions::default(),
            constraint_node_key: None,
            max_clocks: None,
            pending_reductions: None,
            witness_samples: None,
            seed: None,
            protocol: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            recording_compensation_limits: RecordingCompensationLimits::default(),
        }
    }
}

/// The settings of one probabilistic claim, never its model subject.
#[derive(Clone)]
pub struct ProbabilisticItem {
    /// Exact or statistical evidence requested.
    pub evidence: EvidenceKind,
    /// The matching engine budgets.
    pub limits: ProbabilisticLimits,
    /// Statistical method; absent for exact evidence.
    pub method: Option<fsl_replay::statistical::StatisticalMethod>,
    /// Statistical seed; absent for exact evidence.
    pub seed: Option<u64>,
    /// Statistical sampler; absent for exact evidence.
    pub sampler: Option<filament_semantic_value::selection::DefinitionRef>,
    /// Maximum sampled witnesses retained.
    pub max_witnesses: Option<u32>,
    /// Number of workers requested for a statistical run (FR-331), when set.
    pub workers: Option<std::num::NonZeroU32>,
    /// Declared statistical symmetries.
    pub symmetry: Vec<fsl_route::reductions::SymmetryDeclaration>,
    /// Timed statistical sampling settings.
    pub timed_sampling: Option<fsl_replay::statistical::TimedSampling>,
}

/// Kind-specific probabilistic budgets; the evidence and budget must agree.
#[derive(Clone, Copy)]
pub enum ProbabilisticLimits {
    /// Statistical sampling limits.
    Statistical(fsl_replay::statistical::StatisticalLimits),
    /// Exact product/solver/checker limits.
    Exact(crate::exact_probabilistic::ExactProbLimits),
}

impl ProbabilisticLimits {
    /// `sampling` with the caller's `statistical.max_sample_steps` in place of
    /// the item's own or the published value.
    #[must_use]
    pub fn timed_under(
        mut sampling: fsl_replay::statistical::TimedSampling,
        engines: &super::EngineBounds,
    ) -> fsl_replay::statistical::TimedSampling {
        if let Some(bound) = engines.get(fsl_foundation::Setting::StatisticalMaxSampleSteps) {
            sampling.max_sample_steps = bound;
        }
        sampling
    }

    /// These limits with each bound the caller set replacing the item's own
    /// or the published value (FR-255 "Lifecycle caller-limit coverage"):
    /// `exact_prob.*` for an exact run,
    /// `statistical.*` for a statistical one. A bound the item also states is
    /// refused before this runs, so no bound is overridden here.
    #[must_use]
    #[implements("FR-255-AC-49")]
    pub fn under(self, engines: &super::EngineBounds) -> Self {
        use fsl_foundation::Setting as S;
        let narrow = |bound: u64| usize::try_from(bound).unwrap_or(usize::MAX);
        let narrow32 = |bound: u64| u32::try_from(bound).unwrap_or(u32::MAX);
        match self {
            Self::Statistical(mut limits) => {
                if let Some(bound) = engines.get(S::StatisticalMaxSamples) {
                    limits.max_samples = bound;
                }
                if let Some(bound) = engines.get(S::StatisticalMaxDraws) {
                    limits.max_draws = bound;
                }
                if let Some(bound) = engines.get(S::StatisticalMaxCycleSteps) {
                    limits.max_cycle_steps = bound;
                }
                Self::Statistical(limits)
            }
            Self::Exact(mut limits) => {
                if let Some(bound) = engines.get(S::CertificateCheckMaxCertificateBytes) {
                    limits.document.bytes = bound;
                }
                if let Some(bound) = engines.get(S::CertificateCheckMaxWorkingBytes) {
                    limits.document.storage_bytes = bound;
                }
                if let Some(bound) = engines.get(S::ExactProbMaxStates) {
                    limits.model.limits.max_states = narrow(bound);
                }
                if let Some(bound) = engines.get(S::ExactProbMaxTransitions) {
                    limits.model.limits.max_transitions = narrow(bound);
                }
                if let Some(bound) = engines.get(S::ExactProbMaxAutomatonStates) {
                    limits.model.max_automaton_states = bound;
                }
                if let Some(bound) = engines.get(S::ExactProbMaxIterations) {
                    limits.max_iterations = bound;
                }
                if let Some(bound) = engines.get(S::ExactProbPrecisionBits) {
                    limits.precision_bits = narrow32(bound);
                }
                if let Some(bound) = engines.get(S::ExactProbMaxPrecisionBits) {
                    limits.max_precision_bits = narrow32(bound);
                }
                if let Some(bound) = engines.get(S::ExactProbMaxRationalBits) {
                    limits.max_rational_bits = bound;
                }
                if let Some(bound) = engines.get(S::ExactProbMaxPolicyIterations) {
                    limits.max_policy_iterations = bound;
                }
                if let Some(bound) = engines.get(S::ExactProbMaxWitnessPaths) {
                    limits.max_witness_paths = bound;
                }
                if let Some(bound) = engines.get(S::ExactProbMaxStateEdgeVisits) {
                    limits.max_state_edge_visits = bound;
                }
                if let Some(bound) = engines.get(S::ExactProbMaxClocks) {
                    limits.max_clocks = bound;
                }
                if let Some(bound) = engines.get(S::ExactProbMaxClockScale) {
                    limits.max_clock_scale = bound;
                }
                if let Some(bound) = engines.get(S::ExactProbMaxClockCap) {
                    limits.max_clock_cap = bound;
                }
                Self::Exact(limits)
            }
        }
    }
}

/// A claim with the disposition and diagnostic supplied by negotiation.
pub struct NegotiatedItem {
    /// The typed requested item.
    pub item: ClaimItem,
    /// The caller's negotiated disposition.
    pub disposition: fsl_route::routing::RouteDisposition,
    /// The disposition's catalog diagnostic.
    pub diagnostic: Option<DispositionDiagnostic>,
}

/// The resolved original invariant item for which a supplied closure may be
/// admitted. Its limits are the item limits selected by the normal analyzer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SuppliedModelClosureSelection {
    /// The one request item to check.
    pub request_index: RequestIndex,
    /// Checker ceilings resolved from the same item form used by EN-1.
    pub check_limits: fsl_replay::ModelCheckLimits,
}

/// Optional checker-only ceilings from the supplied closure sidecar.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SuppliedModelClosureLimits {
    /// A tighter state-row and checker-state ceiling.
    pub check_states: Option<u64>,
    /// A tighter transition-row and checker-transition ceiling.
    pub check_transitions: Option<u64>,
}

impl SuppliedModelClosureSelection {
    /// Intersect sidecar ceilings with the original resolved item limits.
    #[must_use]
    pub fn effective_limits(
        self,
        supplied: SuppliedModelClosureLimits,
    ) -> fsl_replay::ModelCheckLimits {
        let mut limits = self.check_limits;
        if let Some(check_states) = supplied.check_states {
            limits.limits.max_states = limits
                .limits
                .max_states
                .min(usize::try_from(check_states).unwrap_or(usize::MAX));
        }
        if let Some(check_transitions) = supplied.check_transitions {
            limits.limits.max_transitions = limits
                .limits
                .max_transitions
                .min(usize::try_from(check_transitions).unwrap_or(usize::MAX));
        }
        limits
    }
}

/// An explicit native closure operation paired with the original analyzer selection.
#[derive(Clone, Copy)]
pub(crate) struct NativeModelClosure<'a> {
    pub(crate) selection: SuppliedModelClosureSelection,
    pub(crate) operation: NativeClosureOperation<'a>,
    pub(crate) limits: SuppliedModelClosureLimits,
}

#[derive(Clone, Copy)]
pub(crate) enum NativeClosureOperation<'a> {
    Check(&'a fsl_replay::ClosureCertificate),
    Emit(&'a std::cell::Cell<Option<fsl_replay::ClosureCertificate>>),
}
/// Analyze negotiated items using only the admitted package, subject and supplied bytes.
///
/// # Errors
/// Returns the shared binding or missing-provision refusal before any item runs.
#[implements("FR-255-AC-71", "FR-276-AC-1", "FR-276-AC-7")]
pub fn analyze(
    package: &fsl_package::CheckedPackage,
    request: &super::AnalyzeRequest<'_>,
    engines: &super::Engines,
    limits: &super::AnalyzeLimits,
    cancel: &filament_exact::Cancel,
) -> Result<
    fsl_foundation::diagnostic::Staged<super::AnalyzeOutcome>,
    fsl_foundation::diagnostic::StageFailure<super::AnalyzeRefusal>,
> {
    // The request is decoded, so its items are open: a cancellation settles
    // each one, and no engine runs.
    if let Some(cause) = cancel.cause() {
        return Ok(interrupted(request, limits, cause));
    }
    limits
        .engines
        .admit_smt_bounds()
        .map_err(fsl_foundation::diagnostic::StageFailure::Refused)?;
    let mut analysis = super::RunInput::source(package);
    analysis.invocation = request.invocation.clone();
    limits
        .engines
        .admit_spill(
            request.items.iter().filter_map(|entry| {
                entry.disposition.target().map(|target| {
                    (
                        &entry.item,
                        std::slice::from_ref(target),
                        !request.binding.initial.is_empty(),
                    )
                })
            }),
            |claim| super::EngineBounds::source_invariant(package, claim),
        )
        .map_err(fsl_foundation::diagnostic::StageFailure::Refused)?;
    let settled = analyze_bound(
        analysis,
        &request.binding,
        &request.provision,
        &request.items,
        &BTreeMap::new(),
        AnalyzeExecution {
            engines,
            limits,
            cancel,
            certification: request.certification,
            source_read: None,
            source_catalog: None,
            checkpoint: &|_| None,
        },
    );
    match settled {
        Err(fsl_foundation::diagnostic::StageFailure::Cancelled(cause)) => {
            Ok(interrupted(request, limits, cause))
        }
        settled => settled,
    }
}

fn supplied_model_closure_selection(
    package: &fsl_package::CheckedPackage,
    requested: &[NegotiatedItem],
    engines: &super::Engines,
    limits: &super::AnalyzeLimits,
) -> Result<SuppliedModelClosureSelection, super::SuppliedClosureIneligible> {
    if requested.is_empty() {
        return Err(super::SuppliedClosureIneligible::MissingRequestIndex);
    }
    if requested.len() != 1 {
        return Err(super::SuppliedClosureIneligible::MultipleRequestItems);
    }
    let Some(negotiated) = requested.first() else {
        return Err(super::SuppliedClosureIneligible::MissingRequestIndex);
    };
    let item = &negotiated.item;
    let native_en1 =
        negotiated.disposition.target().is_some_and(|backend| {
            backend.id().as_str() == crate::model_check::manifest::BACKEND_ID
        }) && engines
            .get(crate::model_check::manifest::BACKEND_ID)
            .is_some_and(|engine| engine.provider().is_none());
    if item.kind != Capability::OperationContract || !native_en1 {
        return Err(super::SuppliedClosureIneligible::NotNativeEn1Invariant);
    }
    if !super::invariant_item::selects_invariant(package, &item.claim) {
        return Err(super::SuppliedClosureIneligible::NotCheckedInvariant);
    }
    let default_form;
    let form = match &item.form {
        Some(ItemForm::Temporal(form)) => form,
        Some(
            ItemForm::FiniteHyper(_)
            | ItemForm::Probabilistic(_)
            | ItemForm::Hybrid(_)
            | ItemForm::Composition(_),
        )
        | None => {
            default_form = limits.engines.temporal_item();
            &default_form
        }
    };
    Ok(SuppliedModelClosureSelection {
        request_index: item.request_index,
        check_limits: form.limits,
    })
}

/// `request` stopped by `cause` before its items ran: one `incomplete` record
/// per item. The outcome writes under a handle of its own, since the run's has
/// tripped.
#[implements("FR-276-AC-1", "FR-276-AC-7")]
fn interrupted(
    request: &super::AnalyzeRequest<'_>,
    limits: &super::AnalyzeLimits,
    cause: filament_exact::CancelCause,
) -> fsl_foundation::diagnostic::Staged<super::AnalyzeOutcome> {
    fsl_foundation::diagnostic::Staged::new(super::AnalyzeOutcome {
        route_root: limits.route_root(&filament_exact::Cancel::new()),
        recording_settlements: Vec::new(),
        shared_recording_outputs: BTreeMap::new(),
        records: request
            .items
            .iter()
            .map(|negotiated| {
                fsl_replay::TerminalRecord::open_item_stopped(
                    negotiated.item.request_index,
                    super::interrupted_record(cause),
                )
            })
            .collect(),
        precomputed_outcomes: BTreeMap::new(),
        diagnostic_items: Vec::new(),
        counterexamples: Vec::new(),
        diagnostics: Vec::new(),
        aggregate: Ok(super::Aggregate::Attainable),
        details: Vec::new(),
        item_diagnostics: BTreeMap::new(),
        protocol_conformance: BTreeMap::new(),
        closed_form: Default::default(),
        graphs: super::DocumentGraphs::default(),
        output_admission: std::cell::RefCell::new(fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: limits.subject.emit.projected_nodes,
            },
        )),
    })
}

/// [`analyze`] over `analysis`, where an item of `components` is analyzed
/// over its own checked package (FR-1044: a clause of a component of a
/// composition) instead of the run's.
#[implements("FR-281-AC-9", "FR-281-AC-20", "FR-621-AC-31", "FR-620-AC-17")]
#[implements("FSpec-FR-520-AC-11")]
#[implements("FSpec-FR-520-AC-12")]
pub(crate) fn analyze_bound<'a>(
    analysis: super::RunInput<'a>,
    binding: &super::SubjectBinding<'_>,
    provision: &SourceProvision,
    requested: &[NegotiatedItem],
    components: &BTreeMap<RequestIndex, Arc<fsl_package::CheckedPackage>>,
    execution: AnalyzeExecution<'_>,
) -> Result<
    fsl_foundation::diagnostic::Staged<super::AnalyzeOutcome>,
    fsl_foundation::diagnostic::StageFailure<super::AnalyzeRefusal>,
> {
    with_analyze_bound(
        analysis,
        binding,
        provision,
        requested,
        components,
        execution,
        |_, _, _, _, execute| execute(None, None, None),
    )?
}

#[implements("FR-620-AC-21")]
#[implements("FR-620-AC-19")]
#[implements("FR-620-AC-22")]
#[implements("FR-286-AC-40", "FR-940-AC-61")]
#[implements("FR-621-AC-17", "FR-621-AC-42")]
#[implements("FR-507-AC-1", "FR-627-AC-4")]
pub(crate) fn with_analyze_bound<'a, R>(
    mut analysis: super::RunInput<'a>,
    binding: &super::SubjectBinding<'_>,
    provision: &SourceProvision,
    requested: &[NegotiatedItem],
    components: &BTreeMap<RequestIndex, Arc<fsl_package::CheckedPackage>>,
    execution: AnalyzeExecution<'_>,
    visit: impl FnOnce(
        Option<&fsl_package::AdmittedPackageRead<'_>>,
        &dyn crate::provider::SourceAuthoredInductionHandoff,
        fsl_eval::simulation::model::ModelCheckInput<'a>,
        Result<SuppliedModelClosureSelection, super::SuppliedClosureIneligible>,
        Box<
            dyn for<'closure> FnOnce(
                    Option<AnalyzeRouteObserver<'_>>,
                    Option<AnalyzePhaseObserver<'_>>,
                    Option<NativeModelClosure<'closure>>,
                ) -> Result<
                    fsl_foundation::diagnostic::Staged<super::AnalyzeOutcome>,
                    fsl_foundation::diagnostic::StageFailure<super::AnalyzeRefusal>,
                > + '_,
        >,
    ) -> R,
) -> Result<R, fsl_foundation::diagnostic::StageFailure<super::AnalyzeRefusal>> {
    let AnalyzeExecution {
        engines,
        limits,
        cancel,
        certification,
        source_read,
        source_catalog,
        checkpoint,
    } = execution;
    use fsl_foundation::diagnostic::{StageFailure, Staged};
    check_invocation_requirements(&analysis, binding, requested).map_err(StageFailure::Refused)?;
    let root = limits.route_root(cancel);
    let mut exec = root.exec();
    let (reference_budget, reference_identity) = match analysis.model.reference_budget() {
        Some((budget, identity)) => (std::sync::Arc::clone(budget), identity),
        None => (
            std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
                exec.bounds(),
                exec.builder(),
            )),
            super::reference_output::identity_limits(limits),
        ),
    };
    // FR-255-AC-75: every model system and worker of the request, the
    // components' included, reserves its optional caches on one owner.
    let cache = route_cache_owner(limits);
    analysis.model = analysis
        .model
        .with_reference_budget(reference_budget.clone(), reference_identity)
        .with_cache_owner(cache.clone());
    let package = analysis.package;
    let supplied_selection = supplied_model_closure_selection(package, requested, engines, limits);
    // The compiled package is read back through the strict reader once,
    // before the binding is admitted and before any item runs: a reader
    // refusal (a domain package the binding leaves out, among them) is this
    // typed refusal and never a fault of a later step, and the items share
    // the one read. A package that does not emit has no read, and its items
    // settle as they do without one.
    let mut own_refusal = None;
    let selections = super::clause_item::clock_selections(package, provision);
    let (read, retained) = source_read.unwrap_or_else(|| {
        crate::provider::read_package_with_graph(
            package,
            binding.packages,
            limits.subject.emit,
            limits.read,
            &selections,
            cancel,
        )
    });
    let read = match read {
        Ok(read) => Some(read),
        Err(crate::provider::NotAdmitted::Refused(refusal)) => {
            return Err(StageFailure::Refused(super::AnalyzeRefusal::Package(
                refusal,
            )));
        }
        Err(crate::provider::NotAdmitted::Stopped(stop)) => {
            return Err(stop.into_stage());
        }
        Err(crate::provider::NotAdmitted::EmitterCancelled(cause)) => {
            return Err(fsl_foundation::diagnostic::StageFailure::Refused(
                super::AnalyzeRefusal::Emission(super::GraphUnavailable::EmitRefused(Box::new(
                    fsl_package::EmitRefusal::Cancelled { cause },
                ))),
            ));
        }
        Err(crate::provider::NotAdmitted::Other(refusal)) => {
            own_refusal = refusal;
            None
        }
    };
    // The run's own route: model normalization and the shared subject
    // admission run under the request's bounds and cancel.
    analysis
        .model
        .prepare_normalized_models(
            binding.packages,
            limits.subject.normalization,
            exec.bounds(),
            exec.builder(),
        )
        .map_err(binding_stage)?;
    // Continuation users share the original prepared owners and route bounds.
    let source_input = analysis.model.clone();
    let input = &analysis.model;
    let simulation = simulation(input, binding, limits);
    let probability_only = !requested.is_empty()
        && requested.iter().all(|requested| {
            requested.item.kind == Capability::ProbabilisticSatisfaction
                && matches!(&requested.item.form, Some(ItemForm::Probabilistic(_)))
        });
    // Probability items admit reward work against their own scopes. Other
    // requests retain the ordinary shared binding preflight, including rewards.
    let admission = if probability_only {
        fsl_eval::simulation::model::ModelSystem::validate_probability_binding(
            simulation, &mut exec,
        )
    } else {
        fsl_eval::simulation::model::ModelSystem::new(simulation, &mut exec).map(|_| ())
    };
    admission.map_err(binding_stage)?;
    check_provision(package, provision)
        .map_err(|failure| StageFailure::Refused(super::AnalyzeRefusal::Provision(failure)))?;
    // The live thunk initializes the pair before provider execution. The
    // joined view borrows the supply, which precedes it in scope so it drops last.
    let original_sidecars = std::sync::OnceLock::new();
    let original_bare = std::sync::OnceLock::<fsl_package::BarePackage<'_>>::new();
    let authored_induction_handoff = RetainedSourceHandoff {
        sidecars: &original_sidecars,
        bare: &original_bare,
    };
    let shared = read.as_ref().map(|read| {
        crate::provider::Shared::of(
            read,
            binding.packages,
            &selections,
            &authored_induction_handoff,
        )
    });
    let read_graph = |bytes: &[u8]| {
        use fsl_package_base::wire_id::BoundedWireGraphError;
        match super::DocumentGraphs::of_bytes(
            bytes,
            super::reference_output::identity_limits(limits),
            exec.bounds(),
            exec.builder(),
        ) {
            Ok(graph) => Ok(Ok(graph)),
            Err(BoundedWireGraphError::Graph(error)) => {
                Ok(Err(super::GraphUnavailable::Unreadable(error.to_string())))
            }
            Err(BoundedWireGraphError::Stop(stop)) => Err(StageFailure::Stopped(stop)),
        }
    };
    let mut unavailable_nodes = BTreeMap::new();
    let own = match (&read, retained) {
        (Some(read), _) => read_graph(read.emission().package().bytes())?,
        (None, Some(retained)) => {
            let (graph, unavailable) = fsl_package_base::EmissionGraph::into_parts(retained);
            unavailable_nodes.insert(
                None,
                unavailable
                    .into_iter()
                    .map(|(node, cause)| {
                        (node, super::GraphUnavailable::EmitRefused(Box::new(cause)))
                    })
                    .collect(),
            );
            Ok(graph)
        }
        (None, None) => Err(super::GraphUnavailable::of_not_admitted(own_refusal)),
    };
    let mut dependency_graphs = BTreeMap::new();
    for dependency in package.dependencies().values().chain(components.values()) {
        let name = dependency.checked().package_name().to_owned();
        if dependency_graphs.contains_key(&name) {
            continue;
        }
        let (read, retained) = crate::provider::read_package_with_graph(
            dependency,
            binding.packages,
            limits.subject.emit,
            limits.read,
            &[],
            cancel,
        );
        let graph = match read {
            Ok(read) => read_graph(read.emission().package().bytes())?,
            Err(crate::provider::NotAdmitted::Refused(refusal)) => {
                return Err(StageFailure::Refused(super::AnalyzeRefusal::Package(
                    refusal,
                )));
            }
            Err(crate::provider::NotAdmitted::Stopped(stop)) => {
                return Err(stop.into_stage());
            }
            Err(crate::provider::NotAdmitted::EmitterCancelled(cause)) => {
                return Err(fsl_foundation::diagnostic::StageFailure::Refused(
                    super::AnalyzeRefusal::Emission(super::GraphUnavailable::EmitRefused(
                        Box::new(fsl_package::EmitRefusal::Cancelled { cause }),
                    )),
                ));
            }
            Err(crate::provider::NotAdmitted::Other(refusal)) => match retained {
                Some(retained) => {
                    let (graph, unavailable) =
                        fsl_package_base::EmissionGraph::into_parts(retained);
                    unavailable_nodes.insert(
                        Some(name.clone()),
                        unavailable
                            .into_iter()
                            .map(|(node, cause)| {
                                (node, super::GraphUnavailable::EmitRefused(Box::new(cause)))
                            })
                            .collect(),
                    );
                    Ok(graph)
                }
                None => Err(super::GraphUnavailable::of_not_admitted(refusal)),
            },
        };
        dependency_graphs.insert(name, graph);
    }
    // Graph availability is checked only when an item's result needs its
    // indices; a missing graph of a component does not stop a sibling item.
    // The run's own items borrow that one read for their root lookups
    // (FR-940 "A refused read of the compiled package").
    let invocation = analysis.invocation.clone();
    let mut own_run: super::RunInput<'_> = analysis;
    own_run.model.source_read = shared.map(|shared| shared.read);
    own_run.model = own_run
        .model
        .with_claim_expansions(binding.packages, binding.snapshots);
    // Items over one component share its input, so its expansions too.
    let mut component_models = BTreeMap::new();
    let component_runs: BTreeMap<RequestIndex, super::RunInput<'_>> = components
        .iter()
        .map(|(index, package)| {
            let mut input = super::RunInput::source(package);
            input.invocation = invocation.clone();
            input.model = component_models
                .entry(Arc::as_ptr(package))
                .or_insert_with(|| {
                    input
                        .model
                        .with_reference_budget(reference_budget.clone(), reference_identity)
                        .with_cache_owner(cache.clone())
                        .with_claim_expansions(binding.packages, binding.snapshots)
                })
                .clone();
            (*index, input)
        })
        .collect();
    let items = requested
        .iter()
        .map(|item| {
            let (analysis, shared) = match component_runs.get(&item.item.request_index) {
                Some(component) => (component, None),
                None => (&own_run, shared),
            };
            let evidence = WorkEvidence {
                analysis,
                binding,
                provision,
                negotiated: item,
            };
            work(evidence, engines, limits, shared, cancel, None)
        })
        .collect::<Vec<_>>();
    let requirements = items
        .iter()
        .map(super::AnalyzeItem::requirement)
        .collect::<Vec<_>>();
    let execute = |observer: Option<AnalyzeRouteObserver<'_>>,
                   phases: Option<AnalyzePhaseObserver<'_>>,
                   supplied: Option<NativeModelClosure<'_>>| {
        let mut items = items;
        if let Some(supplied) = supplied {
            let resolved = supplied_selection
                .map_err(super::AnalyzeRefusal::SuppliedClosureIneligible)
                .map_err(StageFailure::Refused)?;
            if resolved != supplied.selection {
                return Err(StageFailure::Refused(
                    super::AnalyzeRefusal::SuppliedClosureIneligible(
                        super::SuppliedClosureIneligible::NotCheckedInvariant,
                    ),
                ));
            }
            let index = supplied.selection.request_index;
            let Some(item_position) = items.iter().position(|item| item.request_index() == index)
            else {
                return Err(StageFailure::Refused(
                    super::AnalyzeRefusal::SuppliedClosureIneligible(
                        super::SuppliedClosureIneligible::MissingRequestIndex,
                    ),
                ));
            };
            let Some(requested_item) = requested
                .iter()
                .find(|item| item.item.request_index == index)
            else {
                return Err(StageFailure::Refused(
                    super::AnalyzeRefusal::SuppliedClosureIneligible(
                        super::SuppliedClosureIneligible::MissingRequestIndex,
                    ),
                ));
            };
            let (analysis, shared) = match component_runs.get(&index) {
                Some(component) => (component, None),
                None => (&own_run, shared),
            };
            let replacement = work(
                WorkEvidence {
                    analysis,
                    binding,
                    provision,
                    negotiated: requested_item,
                },
                engines,
                limits,
                shared,
                cancel,
                Some(supplied),
            );
            items[item_position] = replacement;
        }
        let preparation = super::AnalyzePhase::Preparation.begin(phases);
        let route_root = limits.route_root(cancel);
        let mut exec = route_root.exec();
        if let Some((read, catalog)) = read.as_ref().zip(source_catalog).filter(|_| {
            cancel.cause().is_none()
                && items
                    .iter()
                    .filter_map(|item| item.provider_route(engines))
                    .any(|(engine, _, work)| work.needs_source_authored_induction_handoff(engine))
        }) {
            let storage = limits.read.native_join_owner();
            let supply = fsl_package::source_supply(read, exec.bounds(), &storage)
                .map_err(authored_supply_failure)?;
            let equality = supply
                .equality_bytes(read, exec.bounds(), &storage)
                .map_err(authored_supply_failure)?;
            let sidecars = original_sidecars.get_or_init(|| SourceHandoffSidecars {
                supply,
                equality,
                catalog,
            });
            let bare = sidecars
                .supply
                .bare(read, exec.bounds(), &storage)
                .map_err(authored_join_failure)?
                .with_canonical_bytes(read.canonical_bytes());
            original_bare.get_or_init(|| bare);
        }
        let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        drop(preparation);
        let mut settled = super::analyze_items_with_diagnostics_and_checkpoint(
            engines,
            items,
            cancel,
            &exec,
            certification,
            limits.diagnostics,
            &mut output_admission,
            checkpoint,
            observer,
            phases,
        )
        .map_err(StageFailure::Refused)?;
        let aggregate = super::aggregate(&requirements, &settled);
        let details = settled.iter_mut().map(super::ItemDetail::of).collect();
        let shared_recording_outputs = settled
            .iter()
            .filter_map(|record| {
                record
                    .recording_owner
                    .as_ref()
                    .map(|owner| owner.publication.clone())
                    .or_else(|| record.shared_recording_output.clone())
                    .map(|output| (record.request_index, output))
            })
            .collect();
        let protocol_conformance = settled
            .iter_mut()
            .filter_map(|record| {
                record
                    .protocol_conformance
                    .take()
                    .map(|output| (record.request_index, *output))
            })
            .collect();
        let closed_form = settled
            .iter_mut()
            .filter_map(|record| {
                record
                    .closed_form
                    .take()
                    .map(|outcome| (record.request_index, *outcome))
            })
            .collect();
        let item_diagnostics = settled
            .iter()
            .filter(|record| !record.item_diagnostics.is_empty())
            .map(|record| (record.request_index, record.item_diagnostics.clone()))
            .collect();
        let diagnostics = settled
            .iter()
            .filter_map(|record| {
                record
                    .provider_diagnostic
                    .clone()
                    .map(|d| (record.request_index, *d))
            })
            .collect();
        let diagnostic_items = if limits.diagnostics.is_some() {
            settled
                .iter()
                .map(super::AnalyzeRecord::diagnostic_context)
                .collect()
        } else {
            Vec::new()
        };
        let (records, counterexamples, recording_settlements, precomputed_outcomes) =
            super::split_records_over_retaining_with_precomputed(settled, Some(package), &exec);
        drop(exec);
        Ok(Staged::new(super::AnalyzeOutcome {
            route_root: root,
            recording_settlements,
            shared_recording_outputs,
            records,
            precomputed_outcomes,
            diagnostic_items,
            counterexamples,
            diagnostics,
            aggregate,
            details,
            item_diagnostics,
            protocol_conformance,
            closed_form,
            graphs: super::DocumentGraphs {
                own,
                dependencies: dependency_graphs,
                unavailable_nodes,
            },
            output_admission: std::cell::RefCell::new(output_admission),
        }))
    };
    Ok(visit(
        read.as_ref(),
        &authored_induction_handoff,
        source_input,
        supplied_selection,
        Box::new(execute),
    ))
}

#[implements("FR-620-AC-21", "FR-620-AC-19", "FR-620-AC-22")]
#[implements("FR-286-AC-40", "FR-940-AC-61", "FR-621-AC-17", "FR-621-AC-42")]
#[implements("FR-507-AC-1", "FR-627-AC-4")]
fn check_invocation_requirements(
    analysis: &super::RunInput<'_>,
    binding: &super::SubjectBinding<'_>,
    requested: &[NegotiatedItem],
) -> Result<(), super::AnalyzeRefusal> {
    let needs_invocation = requested.iter().any(|requested| {
        let family = super::claim_item_family(analysis.package, &requested.item);
        super::claim_requires_function_invocation(&analysis.model, binding, &requested.item, family)
    });
    match (needs_invocation, analysis.invocation.as_ref()) {
        (true, None) => return Err(super::AnalyzeRefusal::InvocationRequired),
        (true, Some(reference)) if !reference.is_named() => {
            return Err(super::AnalyzeRefusal::InvocationInvalid);
        }
        _ => {}
    }
    match (needs_invocation, analysis.source_observation.as_ref()) {
        (true, None) => return Err(super::AnalyzeRefusal::SourceObservationRequired),
        (true, Some(reference))
            if reference.authority.is_empty() || reference.identity.is_empty() =>
        {
            return Err(super::AnalyzeRefusal::SourceObservationInvalid);
        }
        _ => {}
    }
    Ok(())
}

pub(crate) struct AnalyzeExecution<'a> {
    pub(crate) engines: &'a super::Engines,
    pub(crate) limits: &'a super::AnalyzeLimits,
    pub(crate) cancel: &'a filament_exact::Cancel,
    pub(crate) certification: fsl_replay::CertificationPolicy,
    pub(crate) checkpoint: super::ItemCheckpoint<'a>,
    /// The original acquisition when document reduction admission needed it
    /// before negotiation; no reader or allowance is restarted for execution.
    pub(crate) source_read: Option<(
        Result<fsl_package::AdmittedPackageRead<'a>, crate::provider::NotAdmitted>,
        Option<fsl_package_base::EmissionGraph>,
    )>,
    /// The original source request's definition catalog, when supplied.
    pub(crate) source_catalog: Option<&'a fsl_semantics::library::bundle::DefinitionCatalog>,
}

struct SourceHandoffSidecars<'a> {
    supply: fsl_package::SourceSupply,
    equality: Vec<u8>,
    catalog: &'a fsl_semantics::library::bundle::DefinitionCatalog,
}

struct RetainedSourceHandoff<'a, 's> {
    sidecars: &'a std::sync::OnceLock<SourceHandoffSidecars<'s>>,
    bare: &'a std::sync::OnceLock<fsl_package::BarePackage<'s>>,
}

impl crate::provider::SourceAuthoredInductionHandoff for RetainedSourceHandoff<'_, '_> {
    fn handoff(&self) -> Option<crate::provider::AuthoredInductionHandoff<'_>> {
        let bare = self.bare.get()?;
        let sidecars = self.sidecars.get()?;
        Some((
            bare,
            fsl_replay::HandoffSupply {
                dependencies: sidecars.supply.dependencies(),
                identities: sidecars.supply.identity_bytes(),
                equality: Some(&sidecars.equality),
                definition_catalog: sidecars.catalog,
            },
        ))
    }
}

fn authored_supply_failure(
    failure: fsl_package::SourceSupplyRefusal,
) -> fsl_foundation::diagnostic::StageFailure<super::AnalyzeRefusal> {
    match failure {
        fsl_package::SourceSupplyRefusal::Native(failure) => {
            authored_join_failure(fsl_package_base::DependencyJoinRefusal::Native(failure))
        }
        fsl_package::SourceSupplyRefusal::Incomplete(_) => authored_package_failure(None, None),
    }
}

fn authored_join_failure(
    failure: fsl_package_base::DependencyJoinRefusal,
) -> fsl_foundation::diagnostic::StageFailure<super::AnalyzeRefusal> {
    match failure {
        fsl_package_base::DependencyJoinRefusal::Native(failure) => match failure.into_stop() {
            Ok(stop) => fsl_foundation::diagnostic::StageFailure::Stopped(stop),
            Err(failure) => authored_package_failure(failure.limit().cloned(), None),
        },
        fsl_package_base::DependencyJoinRefusal::Name { package } => {
            authored_package_failure(None, Some(package))
        }
    }
}

fn authored_package_failure(
    limit: Option<fsl_foundation::diagnostic::LimitExceeded>,
    identity: Option<String>,
) -> fsl_foundation::diagnostic::StageFailure<super::AnalyzeRefusal> {
    use fsl_foundation::diagnostic::{Code, StageFailure};
    StageFailure::Refused(super::AnalyzeRefusal::Package(
        fsl_package::PackageAdmissionRefusal {
            code: if limit.is_some() {
                Code::StageLimitExceeded
            } else {
                Code::InvalidPackage
            },
            limit: limit.map(Box::new),
            identity,
            cause: None,
            pointer: None,
            reader_failure: None,
        },
    ))
}

/// The request's failure for a subject admission that did not complete: a stop
/// of the request's bounds or cancel is that stop, never a refusal of the
/// binding.
#[implements("FR-276-AC-7", "FR-286-AC-5")]
fn binding_stage(
    failure: fsl_semantics::model::observation::AdmissionFailure,
) -> fsl_foundation::diagnostic::StageFailure<super::AnalyzeRefusal> {
    use fsl_foundation::diagnostic::StageFailure;
    use fsl_semantics::model::observation::AdmissionFailure;
    match failure {
        AdmissionFailure::Stopped(stop) => StageFailure::Stopped(stop),
        AdmissionFailure::Recorded(record) => {
            match fsl_foundation::stop_record::interruption(&record) {
                Some(cause) => StageFailure::Cancelled(cause),
                None => StageFailure::Refused(super::AnalyzeRefusal::Binding(
                    AdmissionFailure::Recorded(record),
                )),
            }
        }
        failure => StageFailure::Refused(super::AnalyzeRefusal::Binding(failure)),
    }
}

#[implements("FR-281-AC-20")]
fn check_provision(
    package: &fsl_package::CheckedPackage,
    provision: &SourceProvision,
) -> Result<(), ProvisionRefusal> {
    let mut pending = vec![package];
    let mut visited = std::collections::BTreeSet::new();
    while let Some(package) = pending.pop() {
        if !visited.insert(package.checked().package_name()) {
            continue;
        }
        for source in package.checker_record().sources() {
            if provision.get(source).is_none() {
                return Err(ProvisionRefusal {
                    authority: source.authority().to_owned(),
                    identity: source.identity().to_owned(),
                });
            }
        }
        pending.extend(
            package
                .dependencies()
                .values()
                .map(std::convert::AsRef::as_ref),
        );
    }
    Ok(())
}

/// The package's dependency closure as a process hybrid request carries it
/// (FSpec FR-331 "Package bytes", FSL FR-635): each package by identity with
/// its v2 bytes, each after the dependencies it imports; `None` when one
/// does not emit.
pub(crate) fn dependency_packages(
    package: &fsl_package::CheckedPackage,
    emit: fsl_package_base::EmitLimits,
) -> Option<Vec<fsl_replay::HybridProcessDependency>> {
    let mut closure: Vec<fsl_replay::HybridProcessDependency> = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    add_dependencies(package, package, emit, &mut seen, &mut closure)?;
    Some(closure)
}

/// `package`'s dependencies after their own, each once, with the bytes `root`
/// linked each at.
///
/// A depth-first walk on an explicit stack: each open package keeps the
/// dependencies it has still to visit and the identity it was reached by,
/// and a package's bytes are pushed when its last dependency is done, so a
/// dependency chain of any length uses constant native stack.
#[implements("FR-640-AC-17")]
fn add_dependencies(
    root: &fsl_package::CheckedPackage,
    package: &fsl_package::CheckedPackage,
    emit: fsl_package_base::EmitLimits,
    seen: &mut std::collections::BTreeSet<String>,
    closure: &mut Vec<fsl_replay::HybridProcessDependency>,
) -> Option<()> {
    let mut open = vec![(package.dependencies().iter(), None)];
    while let Some((dependencies, _)) = open.last_mut() {
        if let Some((identity, dependency)) = dependencies.next() {
            if seen.insert(identity.to_string()) {
                open.push((dependency.dependencies().iter(), Some(identity)));
            }
            continue;
        }
        let Some((_, Some(identity))) = open.pop() else {
            continue;
        };
        let emission =
            fsl_package::emit(root, &fsl_package::EmitRequest::new(emit).linked(identity))?.ok()?;
        closure.push(fsl_replay::HybridProcessDependency {
            identity: identity.to_string(),
            package: emission.package().bytes().to_vec(),
        });
    }
    Some(())
}

pub(crate) fn simulation<'a>(
    input: &fsl_eval::simulation::model::ModelCheckInput<'a>,
    binding: &super::SubjectBinding<'a>,
    limits: &super::AnalyzeLimits,
) -> fsl_eval::simulation::model::ModelSimulationRequest<'a> {
    fsl_eval::simulation::model::ModelSimulationRequest {
        input: input.clone().with_session_limits(limits.evaluation),
        packages: binding.packages,
        snapshots: binding.snapshots,
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        limits: limits.subject,
    }
}

/// The expansion bound of a probability item whose caller names none
/// (FR-255).
const PROBABILITY_MAX_CANDIDATES: u64 = 1_000_000;

/// [`simulation`] for a probability item of either engine: the caller's
/// `expansion.max_candidates`, else the item's own default.
#[implements("FR-255-AC-23")]
pub(crate) fn probability_simulation<'a>(
    input: &fsl_eval::simulation::model::ModelCheckInput<'a>,
    binding: &'a super::SubjectBinding<'a>,
    limits: &super::AnalyzeLimits,
) -> fsl_eval::simulation::model::ModelSimulationRequest<'a> {
    let mut request = simulation(input, binding, limits);
    request.limits.expansion.max_candidates = limits
        .engines
        .get(fsl_foundation::Setting::ExpansionMaxCandidates)
        .unwrap_or(PROBABILITY_MAX_CANDIDATES);
    request
}

enum ProbabilityWork<'a> {
    Exact(crate::exact_probabilistic::ProductRequest<'a>),
    Statistical(crate::statistical::StatisticalRequest<'a>),
}

fn probability_work<'a>(
    analysis: &'a super::RunInput<'a>,
    binding: &'a super::SubjectBinding<'a>,
    occurrence: &OccurrenceKey,
    form: &ProbabilisticItem,
    limits: &super::AnalyzeLimits,
) -> Option<ProbabilityWork<'a>> {
    let simulation = probability_simulation(&analysis.model, binding, limits);
    let graph = analysis.package.checker_record();
    let claim = graph
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .zip(graph.probabilistic_facts().claims())
        .find(|(claim, _)| claim.occurrence() == Some(occurrence))
        .map(|(claim, facts)| fsl_replay::ClaimRef::new(claim, facts));
    match (claim, form.evidence, form.limits.under(&limits.engines)) {
        (Some(claim), EvidenceKind::Exact, ProbabilisticLimits::Exact(exact)) => Some(
            ProbabilityWork::Exact(crate::exact_probabilistic::ProductRequest {
                subject: fsl_eval::model_subject::ModelSubject {
                    simulation,
                    proof_bounds: Vec::new(),
                },
                claim,
                limits: exact,
            }),
        ),
        (Some(claim), EvidenceKind::Statistical, ProbabilisticLimits::Statistical(statistical)) => {
            match (form.method, form.seed, &form.sampler) {
                (Some(method), Some(seed), Some(sampler)) => Some(ProbabilityWork::Statistical(
                    crate::statistical::StatisticalRequest {
                        subject: fsl_eval::model_subject::ModelSubject {
                            simulation,
                            proof_bounds: Vec::new(),
                        },
                        claim,
                        method,
                        seed,
                        workers: form.workers.map_or(1, |workers| workers.get() as usize),
                        sampler: sampler.clone(),
                        limits: statistical,
                        max_witnesses: form
                            .max_witnesses
                            .unwrap_or(crate::statistical::DEFAULT_MAX_WITNESSES),
                        symmetry: form.symmetry.clone(),
                        timed_sampling: ProbabilisticLimits::timed_under(
                            form.timed_sampling.unwrap_or_default(),
                            &limits.engines,
                        ),
                    },
                )),
                _ => None,
            }
        }
        _ => None,
    }
}

fn checked_v2_package(
    shared: Option<crate::provider::Shared<'_>>,
) -> Option<Box<filament_contract_model::CheckedPackageV2>> {
    shared.map(|shared| Box::new(shared.read.admitted().clone()))
}

/// The role of `protocol` named `name`. Only a role of that protocol
/// resolves, so a channel, record or other declaration that shares the
/// role's name is never taken for it (FR-570).
fn protocol_role_named(
    package: &filament_contract_model::CheckedPackageV2,
    protocol: &filament_contract_model::CheckedNodeId,
    name: &str,
) -> Option<filament_contract_model::CheckedNodeId> {
    let view = fsl_package::protocol_view::protocol_view(package, protocol).ok()?;
    view.roles().iter().find_map(|id| {
        package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| &node.node_id == *id)
            .and_then(|node| node.declaration.as_ref())
            .filter(|declaration| {
                declaration.qualified_name.last().map(|segment| &**segment) == Some(name)
            })
            .map(|_| (*id).clone())
    })
}

fn protocol_analysis_work<'a>(
    analysis: &'a super::RunInput<'a>,
    binding: &super::SubjectBinding<'a>,
    item: &super::ClaimItem,
    limits: &super::AnalyzeLimits,
    shared: Option<crate::provider::Shared<'a>>,
) -> super::AnalyzeItem<'a> {
    let Some(package) = checked_v2_package(shared) else {
        return super::AnalyzeItem::unadapted(
            item.request_index,
            item.kind,
            Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        );
    };
    protocol_analysis_item(
        package,
        &analysis.model,
        analysis.package.checked().package_name(),
        binding,
        item,
        limits,
    )
}

/// Build either route's native protocol-analysis item from its admitted package.
#[implements("FR-636-AC-8")]
#[ix_trace_rs::string_edge]
pub(super) fn protocol_analysis_item<'a>(
    v2: Box<filament_contract_model::CheckedPackageV2>,
    model_input: &fsl_eval::simulation::model::ModelCheckInput<'a>,
    package_name: &str,
    binding: &super::SubjectBinding<'a>,
    item: &super::ClaimItem,
    limits: &super::AnalyzeLimits,
) -> super::AnalyzeItem<'a> {
    let Some(selection) = item.options.protocol_analysis.as_ref() else {
        return super::AnalyzeItem::unadapted(
            item.request_index,
            item.kind,
            Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        );
    };
    let Some(protocol_binding) = selection.protocol.as_ref() else {
        return super::AnalyzeItem::unadapted(
            item.request_index,
            item.kind,
            Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        );
    };
    let Some(over) = protocol_binding.over.as_ref() else {
        return super::AnalyzeItem::unadapted(
            item.request_index,
            item.kind,
            Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        );
    };
    let Some(protocol_node) = v2
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            &*node.semantic_form == filament_contract_model::ProtocolForm::ProtocolClause.as_wire()
                && node.declaration.as_ref().is_some_and(|declaration| {
                    declaration
                        .qualified_name
                        .iter()
                        .map(|segment| &**segment)
                        .eq(protocol_binding.protocol.split("::"))
                })
        })
        .map(|node| node.node_id.clone())
    else {
        return super::AnalyzeItem::unadapted(
            item.request_index,
            item.kind,
            Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        );
    };
    let definition_key = Some(format!(
        "ix://{}/{}",
        package_name, protocol_binding.protocol
    ));
    let root = selection.assessed_root_draft.clone();
    if item.kind == Capability::LocalProjection {
        let Some(role_name) = selection.role.as_deref() else {
            return super::AnalyzeItem::unadapted(
                item.request_index,
                item.kind,
                Some(filament_checked::model::capability::DeclarationFamily::Protocol),
            );
        };
        // Route an unresolved name through the adapter's existing
        // `UnknownRole` invalid-value settlement. The protocol node is a
        // valid checked identity that cannot be one of its roles.
        let role = protocol_role_named(&v2, &protocol_node, role_name)
            .unwrap_or_else(|| protocol_node.clone());
        let request = crate::protocol_analysis::ProjectionRequest {
            protocol: protocol_node,
            definition_key,
            role,
            profile: Some(selection.profile.clone()),
            bounds: Some(fsl_replay::protocol_analysis::ProjectionBoundsDraft {
                max_depth: Some(selection.max_depth),
            }),
            assessed_root: Some(root),
            budget: fsl_replay::protocol_analysis::RunBudget::default(),
        };
        return crate::protocol_analysis::projection_item_owned(
            item.request_index,
            v2,
            request,
            limits.value,
        );
    }
    let over = super::protocol_item::over_instance(binding, over);
    let Ok(subject) = super::protocol_item::subject_of(
        model_input,
        binding,
        limits,
        super::DEFAULT_CLAUSE_MAX_CANDIDATES,
        protocol_binding,
        &over,
    ) else {
        return super::AnalyzeItem::unadapted(
            item.request_index,
            item.kind,
            Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        );
    };
    let request = crate::protocol_analysis::RealizabilityRequest {
        protocol: protocol_node,
        subject,
        definition_key,
        strategy_profile: Some(selection.profile.clone()),
        role_knowledge: selection.role_knowledge.clone(),
        environment: selection.environment.clone(),
        bounds: Some(fsl_replay::protocol_analysis::BoundsDraft {
            max_depth: Some(selection.max_depth),
            max_history: selection.max_history,
        }),
        assessed_root: Some(root),
        budget: fsl_replay::protocol_analysis::RunBudget::default(),
    };
    crate::protocol_analysis::realizability_item_owned(
        item.request_index,
        v2,
        request,
        limits.value,
    )
}

/// Retained request evidence used to build one negotiated work item.
struct WorkEvidence<'a> {
    analysis: &'a super::RunInput<'a>,
    binding: &'a super::SubjectBinding<'a>,
    provision: &'a SourceProvision,
    negotiated: &'a NegotiatedItem,
}

#[implements("FSpec-FR-348-AC-3")]
#[implements("FSpec-FR-290-AC-14")]
#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-55")]
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-520-AC-11")]
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
#[implements("FR-940-AC-67")]
#[implements("FR-1051-AC-43")]
#[implements("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
#[implements("FR-941-AC-15")]
fn work<'source: 'item, 'item, 'closure: 'item>(
    evidence: WorkEvidence<'source>,
    engines: &super::Engines,
    limits: &super::AnalyzeLimits,
    shared: Option<crate::provider::Shared<'source>>,
    cancel: &filament_exact::Cancel,
    supplied: Option<NativeModelClosure<'closure>>,
) -> super::AnalyzeItem<'item> {
    let WorkEvidence {
        analysis,
        binding,
        provision,
        negotiated,
    } = evidence;
    let (package, input) = (analysis.package, &analysis.model);
    let root = limits.route_root(cancel);
    let mut exec = root.exec();
    use super::AnalyzeItem;
    let item = &negotiated.item;
    let smt_engine = negotiated
        .disposition
        .target()
        .and_then(|candidate| engines.get(candidate.id()))
        .filter(|engine| {
            item.backend.as_ref() == Some(engine.id())
                && engine.provider().is_some()
                && engine.descriptor().origin() == fsl_route::ProviderOrigin::Linked
                && !engine.descriptor().obligation_forms().is_empty()
        });
    let temporal_kind = item.temporal_kind();
    let family = if item.kind == Capability::GlobalConformance {
        Some(filament_checked::model::capability::DeclarationFamily::Protocol)
    } else {
        crate::claim_family::claim_family(package, temporal_kind, &item.claim)
    };
    let wrong_occurrence = names_other_occurrence(package.checker_record(), &item.claim);
    let family = if wrong_occurrence { None } else { family };
    let induction = super::document::induction::applies(package, item);
    if induction {
        if let Some(refusal) = super::document::induction::refusal(engines, negotiated, family) {
            return refusal;
        }
    }
    let absent = || AnalyzeItem::unadapted(item.request_index, item.kind, family);
    let stopped = |stop, backend: &str| {
        AnalyzeItem::new_with_output_admission(
            item.request_index,
            item.kind,
            family,
            Mode::Bounded,
            backend,
            move |_, _, _, _, _| {
                Ok(super::EngineReport::Refused(
                    super::items::kernel_stop_refusal(stop),
                ))
            },
        )
        .report_only()
    };
    let stopped_record = |stop: fsl_foundation::stop_record::StopRecord, backend: &str| {
        AnalyzeItem::new_with_output_admission(
            item.request_index,
            item.kind,
            family,
            Mode::Bounded,
            backend,
            move |_, _, _, _, _| {
                Ok(super::EngineReport::Refused(
                    super::items::kernel_stop_refusal(stop),
                ))
            },
        )
        .report_only()
    };
    // FR-243: an item naming `options.method` `digital-clocks` negotiated to
    // EN-1's digital-clock route; every other timed item is EN-6's.
    let digital = item
        .options
        .backend_options
        .get(crate::zone_check::manifest::METHOD)
        .is_some_and(|method| method == crate::model_check::manifest::METHOD_DIGITAL_CLOCKS);
    let mut built = match &item.form {
        Some(ItemForm::FiniteHyper(form)) if item.kind == Capability::TemporalSatisfaction => {
            super::finite_hyper_item::item(analysis, binding, item, form, limits)
        }
        Some(ItemForm::Temporal(_))
            if matches!(
                item.kind,
                Capability::LocalProjection | Capability::Realizability
            ) =>
        {
            protocol_analysis_work(analysis, binding, item, limits, shared)
        }
        Some(ItemForm::Temporal(_form)) if item.kind == Capability::GlobalConformance => {
            if _form.item_kind == ItemKind::DeadlockFreedom {
                super::protocol_item::protocol_clause_item(
                    analysis,
                    binding,
                    *limits,
                    provision,
                    &item.claim,
                    item.request_index,
                    _form,
                )
                .unwrap_or_else(absent)
            } else {
                let protocol = package.checked().protocols().iter().find(|protocol| {
                    package
                        .checked()
                        .protocol_node_keys(protocol.name())
                        .and_then(|keys| keys.clause())
                        == Some(item.claim.node())
                });
                match protocol {
                    Some(protocol) => {
                        let missing_role = if item.options.recording.is_some() {
                            None
                        } else {
                            let selected_model_packages: std::collections::BTreeSet<&str> = binding
                                .universes
                                .iter()
                                .map(|universe| universe.population.package.as_str())
                                .collect();
                            protocol.roles().iter().find(|role| {
                                role.context().as_ref().is_some_and(|context| {
                                    !selected_model_packages.contains(context.original().package())
                                })
                            })
                        };
                        if let Some(role) = missing_role {
                            crate::protocol_analysis::conformance::missing_role_item(
                                item.request_index,
                                role.name(),
                            )
                        } else {
                            let recording = item
                                .options
                                .recording
                                .as_ref()
                                .and_then(|reference| binding.snapshots.get(reference));
                            let recording_identity = item.options.recording.as_ref().cloned();
                            if item.options.recording.is_some() {
                                let subject = match crate::protocol_analysis::conformance::recording_subject(
                                    input, binding, limits, _form,
                                ) {
                                    Ok(subject) => subject,
                                    Err(refusal) => return crate::protocol_analysis::conformance::recording_subject_refusal(
                                        item.request_index, refusal,
                                    ),
                                };
                                crate::protocol_analysis::conformance::global_recording_item(
                                    item.request_index,
                                    package,
                                    protocol.name().to_owned(),
                                    _form.protocol.as_ref().map_or_else(Vec::new, |binding| {
                                        binding.capacities.clone()
                                    }),
                                    subject,
                                    recording_identity,
                                    recording.map(Vec::as_slice),
                                    item.options.population.clone(),
                                    item.options.assessment == Some(AssessmentMode::Incremental),
                                    limits.replay,
                                    _form.recording_compensation_limits,
                                    item.options.execution_instance.clone(),
                                    item.options.workflow_bindings.clone(),
                                    _form.max_messages,
                                    _form.max_live_instances,
                                    item.options.assessed_root_draft.as_ref(),
                                    limits.value,
                                )
                            } else {
                                crate::protocol_analysis::conformance::global_behavior_item(
                                    item.request_index,
                                    item.kind,
                                    analysis,
                                    binding.clone(),
                                    *limits,
                                    protocol,
                                    _form,
                                )
                            }
                        }
                    }
                    None => absent(),
                }
            }
        }
        Some(ItemForm::Temporal(form))
            if item.kind == Capability::TemporalSatisfaction
                && package
                    .checked()
                    .hyper_clauses()
                    .iter()
                    .any(|clause| clause.occurrence() == Some(&item.claim)) =>
        {
            if let Some(engine) = smt_engine {
                crate::provider::hyper_smt_item(
                    analysis,
                    (item, engine.id()),
                    binding,
                    engines,
                    (limits, shared),
                )
            } else {
                super::hyper_route::hyper_item(
                    analysis,
                    binding,
                    *limits,
                    provision,
                    &item.claim,
                    item.request_index,
                    form,
                )
            }
            .unwrap_or_else(absent)
        }
        Some(ItemForm::Temporal(form))
            if item.kind == Capability::TemporalSatisfaction
                && package
                    .checked()
                    .step_relations()
                    .iter()
                    .any(|relation| relation.occurrence() == Some(&item.claim)) =>
        {
            super::hyper_route::relation_item(
                analysis,
                binding,
                *limits,
                &item.claim,
                item.request_index,
                form,
                shared,
                cancel,
            )
            .unwrap_or_else(absent)
        }
        Some(ItemForm::Temporal(form))
            if item.kind == Capability::TemporalSatisfaction
                && super::document::is_state_graph(package, &item.claim) =>
        {
            super::state_graph_item::state_graph_item(
                analysis,
                binding,
                *limits,
                provision,
                &item.claim,
                item.request_index,
                form,
                digital.then_some(crate::model_check::manifest::METHOD_DIGITAL_CLOCKS),
            )
            .unwrap_or_else(absent)
        }
        Some(ItemForm::Temporal(form))
            if item.kind == Capability::TemporalSatisfaction
                && matches!(form.item_kind, ItemKind::Formula | ItemKind::Refinement)
                && !super::document::timed(package)
                && super::refinement_item::refinement_at(package, &item.claim).is_some() =>
        {
            if let Some(engine) = smt_engine {
                crate::provider::refinement_smt_item(
                    (package, item, engine.id()),
                    binding,
                    engines,
                    (limits, shared),
                )
            } else {
                super::refinement_item::refinement_item(
                    analysis,
                    binding,
                    *limits,
                    &item.claim,
                    item.request_index,
                    form,
                )
            }
            .unwrap_or_else(absent)
        }
        Some(ItemForm::Temporal(form))
            if item.kind == Capability::TemporalSatisfaction && form.protocol.is_some() =>
        {
            super::protocol_item::protocol_clause_item(
                analysis,
                binding,
                *limits,
                provision,
                &item.claim,
                item.request_index,
                form,
            )
            .unwrap_or_else(absent)
        }
        Some(ItemForm::Temporal(form))
            if item.kind == Capability::TemporalSatisfaction
                && matches!(
                    form.item_kind,
                    ItemKind::DeadlockFreedom | ItemKind::TimeLockFreedom
                ) =>
        {
            if super::document::timed(package) {
                super::timed_item::zone_derived_item(
                    analysis,
                    binding,
                    *limits,
                    provision,
                    &item.claim,
                    item.request_index,
                    form,
                )
                .unwrap_or_else(absent)
            } else if form.item_kind == ItemKind::DeadlockFreedom {
                match super::derived_item::deadlock_item(
                    analysis,
                    binding,
                    *limits,
                    provision,
                    &item.claim,
                    item.request_index,
                    form,
                    &exec,
                ) {
                    Ok(Some(item)) => item,
                    Ok(None) => absent(),
                    Err(stop) => stopped(stop, crate::model_check::manifest::BACKEND_ID),
                }
            } else {
                absent()
            }
        }
        Some(ItemForm::Temporal(form))
            if item.kind == Capability::TemporalSatisfaction
                && form.item_kind == ItemKind::Formula
                && super::document::claim_timed(package, &item.claim, binding) =>
        {
            if digital {
                super::digital_item::digital_clause_item(
                    analysis,
                    binding,
                    *limits,
                    provision,
                    &item.claim,
                    item.request_index,
                    form,
                )
                .unwrap_or_else(absent)
            } else {
                super::timed_item::zone_clause_item(
                    analysis,
                    binding,
                    *limits,
                    provision,
                    &item.claim,
                    item.request_index,
                    form,
                )
                .unwrap_or_else(absent)
            }
        }
        Some(ItemForm::Temporal(form)) if item.kind == Capability::TemporalSatisfaction => {
            let proof_bounds = match form
                .proof_bounds
                .iter()
                .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
                .collect::<Result<Vec<_>, _>>()
            {
                Ok(bounds) => bounds,
                Err(stop) => {
                    return AnalyzeItem::new_with_output_admission(
                        item.request_index,
                        item.kind,
                        family,
                        Mode::Bounded,
                        crate::model_check::manifest::BACKEND_ID,
                        move |_, _, _, _, _| {
                            Ok(super::EngineReport::Refused(
                                super::items::kernel_stop_refusal(stop),
                            ))
                        },
                    )
                    .report_only()
                }
            };
            match super::ClauseSubject::from_provision(
                analysis,
                binding.clone(),
                *limits,
                provision,
                &item.claim,
                super::ClauseExplorationLimits {
                    limits: form.limits.limits,
                    max_depth: form.max_depth,
                    max_candidates: form.max_candidates,
                },
                proof_bounds,
            ) {
                Ok(subject) => {
                    if let Some(engine) = smt_engine {
                        crate::provider::temporal_smt_item(
                            package,
                            item,
                            subject,
                            engine,
                            binding,
                            engines,
                            (limits, shared),
                        )
                        .unwrap_or_else(absent)
                    } else {
                        match form.checked_copy(exec.bounds(), exec.builder()) {
                            Ok(form) => subject.configured(form).item(item.request_index),
                            Err(stop) => stopped(stop, crate::model_check::manifest::BACKEND_ID),
                        }
                    }
                }
                Err(_) => absent(),
            }
        }
        Some(ItemForm::Hybrid(form)) if item.kind == Capability::TemporalSatisfaction => {
            super::hybrid_item::hybrid_item(
                package,
                item.request_index,
                &item.claim,
                form,
                *limits,
                limits.deadline,
                engines.options().provider_limits,
                engines.manifest_wire(),
                item.candidates
                    .iter()
                    .map(|candidate| candidate.id().clone())
                    .collect(),
                super::hybrid_item::Spelling {
                    packages: binding.packages,
                    emit: limits.subject.emit,
                    read: limits.read,
                    shared,
                },
            )
            .unwrap_or_else(absent)
        }
        Some(ItemForm::Probabilistic(form))
            if item.kind == Capability::ProbabilisticSatisfaction =>
        {
            match probability_work(analysis, binding, &item.claim, form, limits) {
                Some(ProbabilityWork::Exact(request)) => {
                    super::exact_probabilistic_item(item.request_index, request, limits.value)
                }
                Some(ProbabilityWork::Statistical(request)) => {
                    super::statistical_item(item.request_index, request, limits.value)
                }
                None => absent(),
            }
        }
        None if item.kind == Capability::ValueValidity => {
            let root = limits.route_root(cancel);
            let mut exec = root.exec();
            let select = |name: &str| {
                fsl_replay::value_check::ValueTarget::select(
                    package,
                    name,
                    &item.claim,
                    exec.bounds(),
                    exec.builder(),
                )
            };
            let selection = match super::document::induction::clause_owner(package, &item.claim) {
                Some(owner) => select(owner),
                None => {
                    let mut selected = None;
                    for name in package
                        .checker_record()
                        .semantic_graph()
                        .nodes()
                        .filter_map(|node| node.declaration())
                        .filter_map(|name| name.last())
                    {
                        match select(name.as_str()) {
                            Ok(target) => {
                                selected = Some(Ok(target));
                                break;
                            }
                            Err(fsl_replay::value_check::ValueCheckSelection::Stopped(stop)) => {
                                return stopped_record(
                                    stop,
                                    crate::value_check::manifest::BACKEND_ID,
                                );
                            }
                            Err(_) => {}
                        }
                    }
                    selected.unwrap_or(Err(fsl_replay::value_check::ValueCheckSelection::NoForm))
                }
            };
            if let Some(backend) = negotiated.disposition.target().filter(|backend| {
                engines
                    .get(backend.id())
                    .is_some_and(|engine| engine.provider().is_some())
            }) {
                let routed = match crate::provider::routed_item(
                    package,
                    engines.registrations(),
                    item.request_index,
                    &item.claim,
                    item.backend.as_ref(),
                    exec.bounds(),
                    exec.builder(),
                ) {
                    Ok(routed) => routed
                        .map(|routed| routed.with_options(item.options.backend_options.clone())),
                    Err(stop) => return stopped(stop, backend.id().as_str()),
                };
                crate::provider::provider_item_over(
                    item.request_index,
                    backend.id(),
                    crate::provider::ProviderItemInput {
                        package,
                        packages: binding.packages,
                        claim: &item.claim,
                        routed,
                        emit: limits.subject.emit,
                        read: limits.read,
                        selection,
                        value: limits.value,
                    },
                    shared,
                    item.options.max_cases,
                    crate::provider::induction_check_limits(&limits.engines),
                    limits.engines.smt_run_limits(),
                )
            } else {
                let selection = selection.map(|target| crate::value_check::ValueRequest {
                    target: crate::value_check::NativeValueTarget::new(target),
                    max_cases: item.options.max_cases,
                    reported: None,
                });
                super::value_item(
                    item.request_index,
                    package,
                    &item.claim,
                    selection,
                    limits.value,
                )
            }
        }
        None if item.kind == Capability::FiniteReplay => {
            let protocol = package.checked().protocols().iter().find(|protocol| {
                package
                    .checked()
                    .protocol_node_keys(protocol.name())
                    .and_then(|keys| keys.clause())
                    == Some(item.claim.node())
            });
            match protocol {
                Some(protocol) => {
                    let root = limits.route_root(cancel);
                    let exec = root.exec();
                    let trace = crate::protocol_analysis::finite_replay::admit_trace(
                        &exec,
                        binding,
                        item.options.trace.as_ref(),
                    );
                    crate::protocol_analysis::finite_replay_item(
                        item.request_index,
                        analysis,
                        binding,
                        *limits,
                        provision,
                        protocol,
                        trace,
                    )
                }
                None => absent(),
            }
        }
        // FR-489's tie-break routed an invariant over the request's model
        // subject to EN-1 (FR-625, FR-951).
        _ if item.kind == Capability::OperationContract
            && negotiated.disposition.target().is_some_and(|backend| {
                backend.id().as_str() == crate::model_check::manifest::BACKEND_ID
            }) =>
        {
            let default_form;
            let form = match &item.form {
                Some(ItemForm::Temporal(form)) => form,
                Some(
                    ItemForm::FiniteHyper(_)
                    | ItemForm::Probabilistic(_)
                    | ItemForm::Hybrid(_)
                    | ItemForm::Composition(_),
                )
                | None => {
                    default_form = limits.engines.temporal_item();
                    &default_form
                }
            };
            match super::invariant_item::invariant_item(
                analysis,
                binding,
                *limits,
                provision,
                &item.claim,
                item.request_index,
                form,
                &exec,
                supplied,
            ) {
                Ok(Some(item)) => item,
                Ok(None) => absent(),
                Err(stop) => stopped(stop, crate::model_check::manifest::BACKEND_ID),
            }
        }
        None if let Some(backend) = negotiated.disposition.target().filter(|backend| {
            item.kind == Capability::OperationContract
                && engines
                    .get(backend.id())
                    .is_some_and(|engine| engine.provider().is_some())
        }) =>
        {
            let routed = match crate::provider::routed_contract_item(
                package,
                engines.registrations(),
                item.request_index,
                &item.claim,
                item.backend.as_ref(),
                exec.bounds(),
                exec.builder(),
            ) {
                Ok(routed) => {
                    routed.map(|routed| routed.with_options(item.options.backend_options.clone()))
                }
                Err(stop) => return stopped(stop, backend.id().as_str()),
            };
            let selected = match fsl_engine_kernel::contract_selection::select_contract(
                package,
                &item.claim,
                exec.bounds(),
                exec.builder(),
            ) {
                Ok(selection) => selection,
                Err(stop) => return stopped(stop, backend.id().as_str()),
            };
            let selection = selected.map(|claim| {
                    let abstract_subject = match (claim.subject(), item.form.as_ref()) {
                        (
                            fsl_replay::contract_check::ContractSubject::Simulation { .. },
                            Some(ItemForm::Temporal(form)),
                        ) => Some(crate::contract_check::AbstractSubject {
                            package,
                            initial: form.abstract_initial.clone().unwrap_or_default(),
                        }),
                        _ => None,
                    };
                    let contract_input = (crate::contract_check::refusal(&claim)
                        == Some(
                            fsl_replay::contract_check::ContractCheckUnsupported::NoContractLevelReading,
                        ))
                    .then_some(crate::contract_check::ContractInput::NotStepSimulatable);
                    crate::contract_check::ContractRequest {
                        package: Some(package),
                        input: contract_input,
                        claim,
                        subject: simulation(input, binding, limits),
                        abstract_subject,
                        max_cases: item.options.max_cases,
                    }
                });
            crate::provider::contract_provider_item_over(
                item.request_index,
                backend.id(),
                package,
                binding.packages,
                routed,
                (limits.subject.emit, limits.read),
                selection,
                shared,
                &item.claim,
                &binding.universe_selectors,
                limits.value,
            )
        }
        Some(ItemForm::Temporal(_)) | None if item.kind == Capability::OperationContract => {
            let selected = match fsl_engine_kernel::contract_selection::select_contract(
                package,
                &item.claim,
                exec.bounds(),
                exec.builder(),
            ) {
                Ok(selection) => selection,
                Err(stop) => return stopped(stop, crate::contract_check::manifest::BACKEND_ID),
            };
            let selection = selected.map(|claim| {
                    let abstract_subject = match (claim.subject(), item.form.as_ref()) {
                        (
                            fsl_replay::contract_check::ContractSubject::Simulation { .. },
                            Some(ItemForm::Temporal(form)),
                        ) => Some(crate::contract_check::AbstractSubject {
                            package,
                            initial: form.abstract_initial.clone().unwrap_or_default(),
                        }),
                        _ => None,
                    };
                    let contract_input = (crate::contract_check::refusal(&claim)
                        == Some(
                            fsl_replay::contract_check::ContractCheckUnsupported::NoContractLevelReading,
                        ))
                    .then_some(crate::contract_check::ContractInput::NotStepSimulatable);
                    crate::contract_check::ContractRequest {
                        package: Some(package),
                        input: contract_input,
                        claim,
                        subject: simulation(input, binding, limits),
                        abstract_subject,
                        max_cases: item.options.max_cases,
                    }
                });
            super::contract_item(
                item.request_index,
                package,
                &item.claim,
                selection,
                &binding.universe_selectors,
                limits.value,
            )
        }
        None if item.kind == Capability::Schedulability => {
            if negotiated.disposition.target().is_some_and(|backend| {
                backend.id().as_str() == crate::zone_check::manifest::BACKEND_ID
            }) {
                super::task_product_item::item(analysis, binding, *limits, item, cancel)
                    .unwrap_or_else(absent)
            } else {
                super::schedule_item::schedule_item(
                    package,
                    item.request_index,
                    &item.claim,
                    limits
                        .engines
                        .get(fsl_foundation::Setting::ScheduleMaxDemandPoints)
                        .unwrap_or(crate::schedulability::DEFAULT_MAX_DEMAND_POINTS),
                    *limits,
                    &exec,
                )
                .unwrap_or_else(absent)
            }
        }
        Some(ItemForm::Composition(form)) if item.kind == Capability::Composition => {
            // FSpec FR-348-AC-3: a composition negotiated to a registered
            // provider is sent to it with its derived premises; FSL registers
            // no composition engine of its own.
            let provider = negotiated.disposition.target().filter(|backend| {
                engines
                    .get(backend.id())
                    .is_some_and(|engine| engine.provider().is_some())
            });
            match provider {
                Some(backend) => {
                    let routed = match crate::provider::routed_composition_item(
                        engines.registrations(),
                        item.request_index,
                        &item.claim,
                        item.backend.as_ref(),
                        exec.bounds(),
                        exec.builder(),
                    ) {
                        Ok(routed) => routed.map(|routed| {
                            routed.with_options(item.options.backend_options.clone())
                        }),
                        Err(stop) => return stopped(stop, backend.id().as_str()),
                    };
                    crate::provider::composition_provider_item_over(
                        item.request_index,
                        backend.id(),
                        package,
                        binding.packages,
                        (routed, limits.subject.emit, limits.read),
                        crate::provider::CompositionTarget::new(
                            item.claim.clone(),
                            form.premises.clone(),
                            form.assumptions.clone(),
                            form.components.clone(),
                        ),
                        shared,
                    )
                }
                None => absent(),
            }
        }
        _ => absent(),
    };
    let selected_contract = if item.kind == Capability::OperationContract {
        match fsl_engine_kernel::contract_selection::select_contract(
            package,
            &item.claim,
            exec.bounds(),
            exec.builder(),
        ) {
            Ok(selection) => Some(selection),
            Err(stop) => return stopped(stop, crate::contract_check::manifest::BACKEND_ID),
        }
    } else {
        None
    };
    let expected = match &item.form {
        _ if matches!(
            item.kind,
            Capability::LocalProjection | Capability::Realizability
        ) =>
        {
            Some(crate::protocol_analysis::manifest::BACKEND_ID)
        }
        _ if item.kind == Capability::GlobalConformance => {
            Some(crate::protocol_analysis::manifest::BACKEND_ID)
        }
        Some(ItemForm::Temporal(_))
            if item.kind == Capability::OperationContract
                && selected_contract.as_ref().is_some_and(|selection| {
                    selection.as_ref().is_ok_and(|claim| {
                        claim.form() == fsl_replay::contract_check::ContractForm::Simulation
                            || crate::contract_check::refusal(&claim)
                                == Some(fsl_replay::contract_check::ContractCheckUnsupported::NoContractLevelReading)
                    })
                }) =>
        {
            Some(crate::contract_check::manifest::BACKEND_ID)
        }
        Some(ItemForm::Temporal(_)) if super::document::is_state_graph(package, &item.claim) => {
            Some(if super::document::timed(package) && !digital {
                crate::zone_check::manifest::BACKEND_ID
            } else {
                crate::model_check::manifest::BACKEND_ID
            })
        }
        Some(ItemForm::Temporal(form))
            if digital
                && form.item_kind == ItemKind::Formula
                && super::document::claim_timed(package, &item.claim, binding) =>
        {
            Some(crate::model_check::manifest::BACKEND_ID)
        }
        Some(ItemForm::Temporal(form))
            if if form.item_kind == ItemKind::Formula {
                super::document::claim_timed(package, &item.claim, binding)
            } else {
                super::document::timed(package)
            } =>
        {
            Some(crate::zone_check::manifest::BACKEND_ID)
        }
        Some(ItemForm::Temporal(_)) => Some(crate::model_check::manifest::BACKEND_ID),
        Some(ItemForm::FiniteHyper(_)) => Some(crate::model_check::manifest::BACKEND_ID),
        Some(ItemForm::Probabilistic(form)) => match form.evidence {
            EvidenceKind::Exact => Some(crate::exact_probabilistic::manifest::BACKEND_ID),
            EvidenceKind::Statistical => Some(crate::statistical::manifest::BACKEND_ID),
        },
        Some(ItemForm::Hybrid(_) | ItemForm::Composition(_)) => None,
        None if item.kind == Capability::Schedulability => {
            negotiated.disposition.target().map(|backend| {
                if backend.id().as_str() == crate::zone_check::manifest::BACKEND_ID {
                    crate::zone_check::manifest::BACKEND_ID
                } else {
                    crate::schedulability::manifest::BACKEND_ID
                }
            })
        }
        None => None,
    };
    if let (Some(expected), fsl_route::routing::RouteDisposition::Supported(candidate)) =
        (expected, &negotiated.disposition)
    {
        if candidate.id().as_str() != expected
            && !matches!(built.work, Some(super::ItemWork::Provider(_)))
        {
            built.diagnostic_grant_required = false;
            let unsupported_smt =
                smt_engine.is_some() && item.kind == Capability::TemporalSatisfaction;
            built.work = Some(super::ItemWork::ReportOnly(Box::new(
                move |_, _, _, _, _, _| {
                    let refusal = if unsupported_smt {
                        crate::provider::unsupported_temporal_smt_form(temporal_kind.to_wire())
                    } else {
                        super::Refusal::Unsupported(
                            fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                        )
                    };
                    Ok(super::EngineReport::Refused(refusal))
                },
            )));
        }
    }
    built.kind = item.kind;
    built.family = family;
    built.claim = Some(item.claim.clone());
    // EN-6 decides over the subject's universes alone (FR-239): it advertises
    // the bounded mode, and an item it runs is read in it. EN-7 decides a
    // task set in closed form, which has no bound to ask for, so a
    // schedulability item is read in the `unbounded` mode it advertises
    // (FR-247).
    let zone = match &item.form {
        Some(ItemForm::Temporal(form)) if form.item_kind == ItemKind::Formula => {
            super::document::claim_timed(package, &item.claim, binding)
        }
        Some(ItemForm::Temporal(_)) => super::document::timed(package),
        _ => false,
    };
    built.mode = match item.extent {
        _ if induction => fsl_route::Mode::Unbounded,
        _ if zone => fsl_route::Mode::Bounded,
        _ if item.kind == Capability::Schedulability
            && negotiated.disposition.target().is_some_and(|backend| {
                backend.id().as_str() == crate::zone_check::manifest::BACKEND_ID
            }) =>
        {
            fsl_route::Mode::Bounded
        }
        _ if item.kind == Capability::Schedulability => fsl_route::Mode::Unbounded,
        ExtentClassification::Bounded => fsl_route::Mode::Bounded,
        ExtentClassification::Unbounded { .. } => fsl_route::Mode::Unbounded,
    };
    if matches!(&item.form, Some(ItemForm::Hybrid(_))) {
        built = built.hybrid();
    }
    let bound_name = match operation_contract_unbounded_name(
        package,
        &item.claim,
        exec.bounds(),
        exec.builder(),
    ) {
        Ok(name) => name,
        Err(stop) => return stopped(stop, crate::contract_check::manifest::BACKEND_ID),
    };
    built = contract_checker_bound(built, item, bound_name, &negotiated.disposition);
    built.required(item.options.required).disposed(
        negotiated.disposition.clone(),
        negotiated.diagnostic.clone(),
    )
}

/// The one decision both routes take for an operation-contract item the
/// negotiation routed to the contract checker. The checker advertises only
/// `bounded` (FSpec FR-483): the item is read in that mode, and one whose
/// extent is still unbounded asks for a bound it was not given, so the engine
/// refuses `RequiresBound` and the settlement reads the request's
/// `finite_bound_available` (FSpec FR-290-AC-14, FSL FR-940). Only this
/// checker's refusal reads the extent bit; any other engine's `RequiresBound`
/// keeps its own disposition.
#[implements("FR-104-AC-20")]
#[ix_trace_rs::string_edge]
pub(super) fn contract_checker_bound<'a>(
    mut built: super::AnalyzeItem<'a>,
    item: &ClaimItem,
    name: Option<String>,
    disposition: &fsl_route::routing::RouteDisposition,
) -> super::AnalyzeItem<'a> {
    let target = item.kind == Capability::OperationContract
        && disposition.target().is_some_and(|backend| {
            backend.id().as_str() == crate::contract_check::manifest::BACKEND_ID
        });
    if !target {
        return built;
    }
    let finite_bound_available = match item.extent {
        ExtentClassification::Bounded => name.is_some(),
        ExtentClassification::Unbounded {
            finite_bound_available,
        } => finite_bound_available,
    };
    if finite_bound_available || matches!(item.extent, ExtentClassification::Unbounded { .. }) {
        built.work = Some(super::ItemWork::ReportOnly(Box::new(
            move |_, _, _, _, _, _| {
                Ok(super::EngineReport::Refused(
                    super::Refusal::OperationContractRequiresBound {
                        finite_bound_available,
                        name,
                    },
                ))
            },
        )));
    }
    built.mode = fsl_route::Mode::Bounded;
    built.operation_contract_extent(item.kind, item.extent)
}

/// The source spelling of the first unbounded integer input named by a state
/// clause. Integer parameters are direct roots; integer fields are retained
/// by the checked body as `self.field` attributes. This is diagnostic context
/// only: the request's extent remains authoritative for refusal precedence.
#[implements("FR-104-AC-20")]
fn operation_contract_unbounded_name(
    package: &fsl_package::CheckedPackage,
    claim: &OccurrenceKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<String>, filament_exact::Stop> {
    use filament_checked::NodeKind;
    use filament_semantic_value::bound::DomainKey;
    use fsl_foundation::bound::DomainKind;
    use fsl_semantics::source::NodeWalk;
    let integer_domains = package
        .checker_record()
        .requirements()
        .get_kind(claim, Capability::OperationContract)
        .and_then(|record| match record.requirements().extent() {
            fsl_semantics::family::ClaimExtent::Bounded => Some(Vec::new()),
            fsl_semantics::family::ClaimExtent::Unbounded(domains) => Some(
                domains
                    .iter()
                    .filter_map(|(key, kind)| (kind == DomainKind::Integer).then_some(key.clone()))
                    .collect::<Vec<_>>(),
            ),
        });
    let Some(integer_domains) = integer_domains else {
        return Ok(None);
    };
    let Some(clause) = package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| *clause.identity() == *claim.node() && clause.claim() == claim.origin())
    else {
        return Ok(None);
    };
    let Some(semantic_node) = package
        .checker_record()
        .semantic_graph()
        .node(clause.identity().clone())
    else {
        return Ok(None);
    };
    let lowered_parameters = match semantic_node.body() {
        fsl_semantics::check::BodyTerm::Application(application) => {
            let Some(fsl_semantics::check::MemberTerm::Group(group)) =
                application.arguments.first()
            else {
                return Ok(None);
            };
            group
                .members
                .iter()
                .filter_map(|member| match member {
                    fsl_semantics::check::GroupMember::Leaf(
                        fsl_semantics::check::LeafTerm::Reference { target },
                    ) => target.admitted().cloned(),
                    _ => None,
                })
                .collect::<Vec<_>>()
        }
        _ => return Ok(None),
    };
    let parameter_name =
        clause
            .parameters()
            .iter()
            .zip(lowered_parameters)
            .find_map(|((name, value_type), key)| {
                if !matches!(value_type, filament_exact::ValueType::Integer) {
                    return None;
                }
                let is_unbounded_input = integer_domains.iter().any(|domain| {
                matches!(domain, DomainKey::Node { node, path } if *node == key && path.is_empty())
            });
                is_unbounded_input.then(|| name.clone())
            });
    if parameter_name.is_some() {
        return Ok(parameter_name);
    }

    // The effective operation contract reads its selected clause, each
    // precondition admitted for this operation candidate (including inherited
    // declarations), and invariants on the receiver's type and ancestors.
    // Include pure predicates called from those bodies, recursively, so an
    // unread field elsewhere in the model never supplies a misleading remedy.
    let types = package.checked().scope().types();
    let operation = clause.operation();
    let receiver = clause.context().clone();
    let mut effective_clauses = Vec::new();
    for candidate in package.checked().state_clauses() {
        let same_clause =
            candidate.identity() == clause.identity() && candidate.claim() == clause.claim();
        let inherited_invariant = candidate.is_invariant()
            && types.conforms(&receiver, candidate.context(), bounds, storage)?;
        let inherited_precondition = if candidate.kind()
            == filament_semantic_value::temporal::StateClauseKind::Precondition
        {
            if let (Some(effective), Some(selected)) = (candidate.operation(), operation) {
                effective.declaration().name() == selected.declaration().name()
                    && types.conforms(
                        selected.declaring(),
                        effective.declaring(),
                        bounds,
                        storage,
                    )?
            } else {
                false
            }
        } else {
            false
        };
        if same_clause || inherited_invariant || inherited_precondition {
            effective_clauses.push(candidate);
        }
    }
    let functions = package.checked().functions();
    let mut pending = effective_clauses
        .into_iter()
        .map(|candidate| candidate.body().root())
        .collect::<Vec<_>>();
    let mut visited_functions = std::collections::BTreeSet::new();
    while let Some(root) = pending.pop() {
        for node in std::iter::once(root).chain(root.descendants()) {
            match node.kind() {
                NodeKind::Attribute { field, .. }
                    if node.value_type() == &filament_exact::ValueType::Integer =>
                {
                    if let Some(object_type) = types.object_type(field.owner.clone()) {
                        if object_type.attributes().iter().any(|attribute| {
                            attribute.name() == field.name
                                && attribute.value_type() == &filament_exact::ValueType::Integer
                        }) {
                            let alias = package
                                .checker_record()
                                .selected_model_views()
                                .iter()
                                .find_map(|(alias, view)| {
                                    view.type_identities()
                                        .keys()
                                        .any(|key| {
                                            key.package == field.owner.original().package()
                                                && key.node == field.owner.original().node()
                                        })
                                        .then_some(alias.as_str())
                                });
                            let segment = fsl_semantics::model::intake::type_identity_segment(
                                field.owner.original().package(),
                                field.owner.original().node(),
                            )
                            .map(str::to_owned)
                            .unwrap_or_else(|| object_type.name().to_string());
                            let type_name = alias.map_or_else(
                                || segment.clone(),
                                |alias| format!("{alias}::{segment}"),
                            );
                            return Ok(Some(format!("{type_name}.{}", field.name)));
                        }
                    }
                }
                NodeKind::Call { function, .. } | NodeKind::ImportedCall { function, .. } => {
                    if visited_functions.insert(*function) {
                        if let Some(function) = functions.function_state(*function) {
                            pending.push(function.body());
                        }
                    }
                }
                _ => {}
            }
        }
    }
    Ok(None)
}

/// FR-940 "Claim occurrence ordinals": whether `claim` names a node an
/// authored temporal clause or probabilistic claim declares, at an
/// occurrence none of that node's declarations owns. Structurally equal
/// declarations share one node, so the whole key (node, `claim`, ordinal)
/// is matched against every declaration of the node, never the first.
fn names_other_occurrence(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    claim: &OccurrenceKey,
) -> bool {
    let temporal = || {
        graph
            .checked()
            .temporal_clauses()
            .iter()
            .filter(|clause| clause.identity() == claim.node())
    };
    let probabilistic = || {
        graph
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .filter_map(|checked| checked.occurrence())
            .filter(|checked| checked.node() == claim.node())
    };
    (temporal().next().is_some() && !temporal().any(|clause| clause.claim() == claim.origin()))
        || (probabilistic().next().is_some() && !probabilistic().any(|checked| checked == claim))
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::SourceProvision;
    use fsl_foundation::source::provenance::RawSourceRef;

    /// Observe the real requests consumed by the probability adapter before
    /// engine execution; this covers only the finite local default.
    #[trace("FR-741-AC-6", "FR-255-AC-23")]
    #[test]
    fn both_probability_requests_use_the_finite_local_candidate_default() {
        use fsl_replay::spine::{check, parse, select, DependencyInput, ParseRequest, SpineLimits};

        let model = include_bytes!(
            "../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json"
        );
        let root = crate::test_context::TestRoot::new();
        let mut context = root.exec();
        let packages = fsl_model_intake::package_input(
            [model.as_slice()],
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let text = format!(
            "{}\nprobabilistic Delivered using ev on M over (m: M::Msg) under Even on origin \
             with alpha 0.01, beta 0.01, indifference 0.05 \
             {{ probability >= 0.9 [ eventually[0,2] holds(m.delivered) ] }}",
            include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native")
                .replace(
                    "profile inf = \"filament.temporal.infinite-trace/v1\";",
                    "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
                 profile ev = \"filament.temporal.event-position.false-extension/v1\";"
                )
        );
        let source = fsl_foundation::SourceIdentity::new("test", "probability-default");
        let cancel = filament_exact::Cancel::new();
        let spine = SpineLimits::default();
        let parsed = parse(
            &ParseRequest {
                source: &source,
                path: "probability-default.native",
                bytes: text.as_bytes(),
            },
            spine.source,
            &cancel,
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value();
        let models = select(
            &parsed,
            &packages,
            spine.model,
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value();
        let checked = check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "probability-default".to_owned(),
                &models,
                &DependencyInput::default(),
                spine,
                context.bounds(),
                context.builder(),
            ),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value();
        let analysis = super::super::RunInput::source(checked.package());
        let snapshot = include_bytes!(
            "../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json"
        );
        let reference = fsl_semantics::model::observation::document_reference(snapshot)
            .expect("the Link snapshot names itself");
        let snapshots = std::collections::BTreeMap::from([(reference, snapshot.to_vec())]);
        let binding = super::super::document::SubjectSelection::default_over(&snapshots)
            .binding(&packages, &snapshots);
        let limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        let preflight = super::simulation(&analysis.model, &binding, &limits);
        assert_eq!(preflight.limits.expansion.max_candidates, 200_000);
        fsl_eval::simulation::model::ModelSystem::new(preflight, &mut context)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let mut named = limits;
        named
            .engines
            .set(fsl_foundation::Setting::ExpansionMaxCandidates, 7);
        let supplied = super::probability_simulation(&analysis.model, &binding, &named);
        assert_eq!(supplied.limits.expansion.max_candidates, 7);
        let claim = analysis
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .first()
            .expect("the checked Delivered claim");
        let occurrence = claim
            .occurrence()
            .expect("the authored claim has an occurrence");
        for evidence in [
            fsl_route::EvidenceKind::Exact,
            fsl_route::EvidenceKind::Statistical,
        ] {
            let form = super::ProbabilisticItem {
                evidence,
                limits: match evidence {
                    fsl_route::EvidenceKind::Exact => {
                        super::ProbabilisticLimits::Exact(Default::default())
                    }
                    fsl_route::EvidenceKind::Statistical => {
                        super::ProbabilisticLimits::Statistical(Default::default())
                    }
                },
                method: Some(fsl_replay::statistical::StatisticalMethod::Okamoto),
                seed: Some(7),
                sampler: Some(
                    filament_semantic_value::selection::DefinitionRef::new(
                        "agent-ix",
                        "filament.simulation.sampler/v1",
                    )
                    .expect("the native sampler identity"),
                ),
                max_witnesses: None,
                workers: std::num::NonZeroU32::new(4),
                symmetry: Vec::new(),
                timed_sampling: None,
            };
            let work = super::probability_work(&analysis, &binding, occurrence, &form, &limits)
                .unwrap_or_else(|| panic!("the fixture has a probabilistic claim"));
            let simulation = match (evidence, work) {
                (fsl_route::EvidenceKind::Exact, super::ProbabilityWork::Exact(request)) => {
                    assert_eq!(request.claim.claim().occurrence(), Some(occurrence));
                    request.subject.simulation
                }
                (
                    fsl_route::EvidenceKind::Statistical,
                    super::ProbabilityWork::Statistical(request),
                ) => {
                    assert_eq!(request.claim.claim().occurrence(), Some(occurrence));
                    request.subject.simulation
                }
                _ => panic!("the adapter must construct the requested evidence kind"),
            };
            assert_eq!(simulation.limits.expansion.max_candidates, 1_000_000);
        }
    }

    /// The analyzer request adapter forwards both extent bit values from
    /// `ClaimItem` to the item whose engine refusal is later settled.
    #[trace("FSpec-TC-950", "FSpec-FR-290-AC-14", "TC-845", "FR-335-AC-2")]
    #[test]
    fn request_work_forwards_operation_contract_finite_bound_availability() {
        use fsl_replay::spine::{check, parse, select, DependencyInput, ParseRequest, SpineLimits};

        let model = include_bytes!(
            "../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json"
        );
        let root = crate::test_context::TestRoot::new();
        let mut context = root.exec();
        let packages = fsl_model_intake::package_input(
            [model.as_slice()],
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let text = format!(
            "{}\nprobabilistic Delivered using ev on M over (m: M::Msg) under Even on origin \
             with alpha 0.01, beta 0.01, indifference 0.05 \
             {{ probability >= 0.9 [ eventually[0,2] holds(m.delivered) ] }}",
            include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native")
                .replace(
                    "profile inf = \"filament.temporal.infinite-trace/v1\";",
                    "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
                 profile ev = \"filament.temporal.event-position.false-extension/v1\";"
                )
        );
        let source = fsl_foundation::SourceIdentity::new("test", "operation-contract-extent");
        let cancel = filament_exact::Cancel::new();
        let spine = SpineLimits::default();
        let parsed = parse(
            &ParseRequest {
                source: &source,
                path: "operation-contract-extent.native",
                bytes: text.as_bytes(),
            },
            spine.source,
            &cancel,
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value();
        let models = select(
            &parsed,
            &packages,
            spine.model,
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value();
        let checked = check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "operation-contract-extent".to_owned(),
                &models,
                &DependencyInput::default(),
                spine,
                context.bounds(),
                context.builder(),
            ),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value();
        let analysis = super::super::RunInput::source(checked.package());
        let snapshots = fsl_semantics::model::observation::DocumentProvision::default();
        let binding = super::super::SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &packages,
            snapshots: &snapshots,
            initial: Vec::new(),
            universes: Vec::new(),
        };
        let claim = analysis
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .first()
            .and_then(|claim| claim.occurrence())
            .expect("the Link package has an authored occurrence")
            .clone();
        let engines = super::super::Engines::fsl().expect("the linked engines register");
        let sources = SourceProvision::default();
        let limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        for backend in [
            crate::contract_check::manifest::BACKEND_ID,
            crate::model_check::manifest::BACKEND_ID,
        ] {
            let candidate = fsl_route::Candidate::new(fsl_foundation::BackendId::new(backend));
            for finite_bound_available in [false, true] {
                let negotiated = super::NegotiatedItem {
                    item: super::ClaimItem {
                        request_index: fsl_foundation::RequestIndex::new(0),
                        claim: claim.clone(),
                        kind: filament_checked::model::capability::Capability::OperationContract,
                        extent: fsl_route::request::ExtentClassification::Unbounded {
                            finite_bound_available,
                        },
                        backend: Some(candidate.id().clone()),
                        candidates: vec![candidate.clone()],
                        options: super::ItemOptions::default(),
                        form: None,
                    },
                    disposition: fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                    diagnostic: None,
                };
                let built = super::work(
                    super::WorkEvidence {
                        analysis: &analysis,
                        binding: &binding,
                        provision: &sources,
                        negotiated: &negotiated,
                    },
                    &engines,
                    &limits,
                    None,
                    &filament_exact::Cancel::new(),
                    None,
                );
                if backend == crate::contract_check::manifest::BACKEND_ID {
                    assert_eq!(
                        built.operation_contract_finite_bound_available,
                        Some(finite_bound_available),
                    );
                    assert_eq!(built.mode, fsl_route::Mode::Bounded);
                    let Some(super::super::ItemWork::ReportOnly(refuse)) = built.work else {
                        panic!("the contract checker's unbounded item carries a refusal");
                    };
                    let engine = engines
                        .get(candidate.id())
                        .expect("the contract checker is registered");
                    assert!(matches!(
                        refuse(
                            &filament_exact::Cancel::new(),
                            engine,
                            Some(&claim),
                            None,
                            &mut output_owner,
                            None,
                        ),
                        Ok(super::super::EngineReport::Refused(
                            super::super::Refusal::OperationContractRequiresBound {
                                finite_bound_available: named,
                                ..
                            }
                        )) if named == finite_bound_available
                    ));
                } else {
                    // Another target's refusal keeps its own disposition.
                    assert_eq!(built.operation_contract_finite_bound_available, None);
                }
            }
        }
    }

    #[trace("TC-2804", "FR-992-AC-1")]
    #[test]
    fn source_provision_entries_are_in_label_order() {
        let mut provision = SourceProvision::default();
        let z = RawSourceRef::new("b", "z").expect("valid source label");
        let a = RawSourceRef::new("a", "a").expect("valid source label");
        provision.insert(&z, b"z".to_vec());
        provision.insert(&a, b"a".to_vec());

        let entries: Vec<_> = provision.entries().collect();
        assert_eq!(entries, vec![("a", "a", &b"a"[..]), ("b", "z", &b"z"[..])]);
    }
}

#[cfg(test)]
mod caller_limit_tests {
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;

    use super::ProbabilisticLimits;
    use crate::analyze::EngineBounds;

    fn under(setting: Setting, bound: u64, limits: ProbabilisticLimits) -> ProbabilisticLimits {
        let mut engines = EngineBounds::default();
        assert!(engines.set(setting, bound), "{setting}");
        limits.under(&engines)
    }

    /// Each `exact_prob.*` caller setting replaces exactly its own bound of
    /// the exact limits and no other (FR-255 "Lifecycle caller-limit
    /// coverage"); the source and package routes share this decision.
    #[trace("FR-255-AC-24")]
    #[test]
    fn each_exact_prob_setting_changes_only_its_bound() {
        use crate::exact_probabilistic::ExactProbLimits;
        let base = ExactProbLimits::default();
        type ExactLimitReader = fn(&ExactProbLimits) -> u64;
        let rows: [(Setting, ExactLimitReader); 13] = [
            (Setting::ExactProbMaxStates, |l| {
                l.model.limits.max_states as u64
            }),
            (Setting::ExactProbMaxTransitions, |l| {
                l.model.limits.max_transitions as u64
            }),
            (Setting::ExactProbMaxAutomatonStates, |l| {
                l.model.max_automaton_states
            }),
            (Setting::ExactProbMaxIterations, |l| l.max_iterations),
            (Setting::ExactProbPrecisionBits, |l| {
                u64::from(l.precision_bits)
            }),
            (Setting::ExactProbMaxPrecisionBits, |l| {
                u64::from(l.max_precision_bits)
            }),
            (Setting::ExactProbMaxRationalBits, |l| l.max_rational_bits),
            (Setting::ExactProbMaxPolicyIterations, |l| {
                l.max_policy_iterations
            }),
            (Setting::ExactProbMaxWitnessPaths, |l| l.max_witness_paths),
            (Setting::ExactProbMaxStateEdgeVisits, |l| {
                l.max_state_edge_visits
            }),
            (Setting::ExactProbMaxClocks, |l| l.max_clocks),
            (Setting::ExactProbMaxClockScale, |l| l.max_clock_scale),
            (Setting::ExactProbMaxClockCap, |l| l.max_clock_cap),
        ];
        for (setting, read) in rows {
            let bound = 7;
            let ProbabilisticLimits::Exact(changed) =
                under(setting, bound, ProbabilisticLimits::Exact(base))
            else {
                panic!("{setting}: evidence kind changed");
            };
            assert_eq!(read(&changed), bound, "{setting}");
            for (other, other_read) in rows {
                if other != setting {
                    assert_eq!(
                        other_read(&changed),
                        other_read(&base),
                        "{setting} moved {other}"
                    );
                }
            }
        }
    }

    /// Each `statistical.*` caller setting replaces exactly its own bound.
    #[trace("FR-255-AC-24")]
    #[test]
    fn each_statistical_setting_changes_only_its_bound() {
        use fsl_replay::statistical::{StatisticalLimits, TimedSampling};
        let base = StatisticalLimits::default();
        type StatisticalLimitReader = fn(&StatisticalLimits) -> u64;
        let rows: [(Setting, StatisticalLimitReader); 3] = [
            (Setting::StatisticalMaxSamples, |l| l.max_samples),
            (Setting::StatisticalMaxDraws, |l| l.max_draws),
            (Setting::StatisticalMaxCycleSteps, |l| l.max_cycle_steps),
        ];
        for (setting, read) in rows {
            let ProbabilisticLimits::Statistical(changed) =
                under(setting, 7, ProbabilisticLimits::Statistical(base))
            else {
                panic!("{setting}: evidence kind changed");
            };
            assert_eq!(read(&changed), 7, "{setting}");
            for (other, other_read) in rows {
                if other != setting {
                    assert_eq!(
                        other_read(&changed),
                        other_read(&base),
                        "{setting} moved {other}"
                    );
                }
            }
        }
        let mut engines = EngineBounds::default();
        let sampling = TimedSampling::default();
        assert_eq!(
            ProbabilisticLimits::timed_under(sampling, &engines),
            sampling
        );
        assert!(engines.set(Setting::StatisticalMaxSampleSteps, 7));
        let changed = ProbabilisticLimits::timed_under(sampling, &engines);
        assert_eq!(changed.max_sample_steps, 7);
        assert_eq!(changed.q, sampling.q);
    }

    /// `certificate_check.max_rank` is accepted and carried with the caller's
    /// engine bounds (FR-255 "Lifecycle caller-limit coverage").
    #[trace("FR-255-AC-24")]
    #[test]
    fn certificate_max_rank_is_accepted_and_carried() {
        let mut engines = EngineBounds::default();
        assert_eq!(engines.get(Setting::CertificateCheckMaxRank), None);
        assert!(engines.set(Setting::CertificateCheckMaxRank, 5));
        assert_eq!(engines.get(Setting::CertificateCheckMaxRank), Some(5));
        assert!(!engines.is_empty());
    }
}

/// The dependency-closure walk against the recursive body it replaces, and
/// on a chain longer than that body survives on a small stack.
#[cfg(test)]
mod dependency_walk_tests {
    use std::collections::BTreeSet;
    use std::sync::Arc;

    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_foundation::SourceIdentity;
    use fsl_package::{CheckedPackage, EmitLimits, Import};
    use fsl_semantics::check::PackageDeclarations;
    use fsl_semantics::library::LibraryName;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::intake::admit_unit;
    use ix_trace_rs::trace;

    use super::add_dependencies;

    /// The recursive body [`add_dependencies`] replaces, kept as its oracle.
    fn add_dependencies_recursive(
        root: &CheckedPackage,
        package: &CheckedPackage,
        emit: EmitLimits,
        seen: &mut BTreeSet<String>,
        closure: &mut Vec<fsl_replay::HybridProcessDependency>,
    ) -> Option<()> {
        for (identity, dependency) in package.dependencies() {
            if !seen.insert(identity.to_string()) {
                continue;
            }
            add_dependencies_recursive(root, dependency, emit, seen, closure)?;
            let emission =
                fsl_package::emit(root, &fsl_package::EmitRequest::new(emit).linked(identity))?
                    .ok()?;
            closure.push(fsl_replay::HybridProcessDependency {
                identity: identity.to_string(),
                package: emission.package().bytes().to_vec(),
            });
        }
        Some(())
    }

    /// The closure as `(identity, bytes)` pairs, or `None`.
    type Closure = Option<Vec<(String, Vec<u8>)>>;

    fn walked(root: &CheckedPackage, emit: EmitLimits) -> Closure {
        let mut closure = Vec::new();
        add_dependencies(root, root, emit, &mut BTreeSet::new(), &mut closure)?;
        Some(pairs(closure))
    }

    fn recursive(root: &CheckedPackage, emit: EmitLimits) -> Closure {
        let mut closure = Vec::new();
        add_dependencies_recursive(root, root, emit, &mut BTreeSet::new(), &mut closure)?;
        Some(pairs(closure))
    }

    fn pairs(closure: Vec<fsl_replay::HybridProcessDependency>) -> Vec<(String, Vec<u8>)> {
        closure
            .into_iter()
            .map(|dependency| (dependency.identity, dependency.package))
            .collect()
    }

    const LINK: u64 = 1 << 32;

    /// The package `name`, a one-function library, linked with `imports`.
    fn library(name: &str, imports: &[(String, Arc<CheckedPackage>)]) -> Arc<CheckedPackage> {
        let text = "language \"ix:native\" edition \"1-draft\";\n\
                    profile v = \"filament.value.complete/v1\";\n\
                    function noop using v(): Boolean pure { true }\n";
        let context = fsl_cst::ParserContext::new();
        let parsed = fsl_cst::parse(
            &context,
            SourceIdentity::new("test", name),
            "library.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 reads the library");
        let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the library");
        let root = crate::test_context::TestRoot::new();
        let context = root.exec();
        let no_packages = fsl_model_intake::package_input(
            Vec::<&[u8]>::new(),
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let models = admit_unit(
            &unit.selections().models,
            &no_packages,
            ModelNormalizationLimits::default(),
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let graph = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            name.to_owned(),
            unit,
            models,
            Vec::new(),
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let imports = imports
            .iter()
            .map(|(identity, package)| Import {
                identity: LibraryName::new(identity.as_str()).expect("a library identity"),
                package: Arc::clone(package),
            })
            .collect();
        Arc::new(
            fsl_package::link_with(graph, imports, EmitLimits::new(LINK))
                .expect("the library links"),
        )
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
        }
    }

    /// FR-640-AC-17: on random import graphs, diamonds and shared imports
    /// among them, the walk emits each dependency once, after its own
    /// dependencies, with the same bytes and in the same order as the
    /// recursive body; under an emission limit too small for any dependency
    /// both give no closure.
    #[trace("FR-640-AC-17", "TC-902")]
    #[test]
    fn the_closure_walk_matches_the_recursive_body() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut shared = 0;
        for round in 0..12 {
            let mut packages: Vec<(String, Arc<CheckedPackage>)> = Vec::new();
            for index in 0..1 + rng.below(6) {
                let imports: Vec<_> = packages
                    .iter()
                    .filter(|_| rng.below(2) == 0)
                    .cloned()
                    .collect();
                let name = format!("test/r{round}p{index}");
                let package = library(&name, &imports);
                packages.push((name, package));
            }
            let root = library(&format!("test/r{round}root"), &packages);
            let expected = recursive(&root, EmitLimits::new(LINK));
            assert_eq!(walked(&root, EmitLimits::new(LINK)), expected);
            let listed = expected.as_ref().map_or(0, Vec::len);
            assert_eq!(listed, packages.len(), "each dependency once");
            shared += usize::from(
                packages
                    .iter()
                    .any(|(_, package)| !package.dependencies().is_empty()),
            );
            assert_eq!(
                walked(&root, EmitLimits::new(1)),
                recursive(&root, EmitLimits::new(1))
            );
        }
        assert!(shared > 3, "the graphs share imports: {shared}");

        // A diamond: the shared import is emitted once, before both
        // importers, and the importers in identity order.
        let bottom = library("test/d", &[]);
        let left = library("test/b", &[("test/d".to_owned(), Arc::clone(&bottom))]);
        let right = library("test/c", &[("test/d".to_owned(), Arc::clone(&bottom))]);
        let top = library(
            "test/a",
            &[("test/b".to_owned(), left), ("test/c".to_owned(), right)],
        );
        let order: Vec<String> = walked(&top, EmitLimits::new(LINK))
            .expect("the diamond emits")
            .into_iter()
            .map(|(identity, _)| identity)
            .collect();
        assert_eq!(order, ["test/d", "test/b", "test/c"]);
    }

    /// How long the dependency chain of the deep test is. Every link of a
    /// chain checks its own source and emits a closure that names every
    /// package below it, so building the chain is quadratic in its length;
    /// 1,500 links is past what the recursive body survives on 512 KiB.
    const CHAIN: usize = 1_500;

    /// FR-640-AC-17: a 1,500-link dependency chain's closure is built on a
    /// 512 KiB stack, innermost dependency first.
    #[trace("FR-640-AC-17", "TC-902")]
    #[test]
    fn a_long_dependency_chain_closes_on_a_small_stack() {
        let mut chain: Vec<(String, Arc<CheckedPackage>)> = Vec::new();
        for link in 0..CHAIN {
            let name = format!("test/chain{link}");
            let package = library(&name, &chain[chain.len().saturating_sub(1)..]);
            chain.push((name, package));
        }
        let (_, top) = chain.pop().expect("the chain has links");
        let closure = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || walked(&top, EmitLimits::new(LINK)))
            .expect("the thread starts")
            .join()
            .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
            .expect("the chain emits");
        assert_eq!(closure.len(), CHAIN - 1);
        assert_eq!(closure[0].0, "test/chain0");
        assert_eq!(closure[CHAIN - 2].0, format!("test/chain{}", CHAIN - 2));
    }
}
