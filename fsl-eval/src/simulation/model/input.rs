// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531, FR-940: [`ModelCheckInput`], what a model check reads of a
//! checked package, and the two routes that build it.
//!
//! A model check reads the package's declarations as tables (types,
//! operations, model selections, timed and probabilistic models, state
//! clauses, terminals) and evaluates its checked forms through one
//! [`ModelEvaluator`]. The source route builds the input from the source
//! package's `CheckedGraph` ([`ModelCheckInput::source`], FR-531). The package
//! route builds it once from a [`BarePackage`]'s admitted nodes
//! ([`PackageModelInput::of_bounded`], FR-940); it never builds a `CheckedGraph`, and
//! a node whose package form is not read yet refuses the input with a typed
//! [`PendingPackageForm`]. Unavailable optional source-model facts remain
//! typed beside their dependent declarations; independent items retain the
//! available prepared owners.

mod dense_data;
#[cfg(test)]
mod dense_limits_tests;
mod imported;
mod package_preparation;
mod plan;
#[cfg(test)]
mod policy_tests;
mod prepared_facts;
mod refinement_history;
mod source_models;
mod task_selection;
mod value_worlds;
use filament_checked::model::probabilistic::{
    CheckedProbabilisticModel, CheckedProbabilisticModel as SourceProbabilisticModel, CheckedReward,
};
use filament_checked::model::protocol::{CheckedProtocol, CheckedProtocolNodeKeys};
pub use prepared_facts::PreparedTimedSource;
use source_models::UnavailableSourceModels;
use std::collections::{BTreeMap, BTreeSet};

use crate::context::EvalContext;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::observation::Observation;
use filament_checked::model::operation::{OperationDeclaration, OperationTable};
use filament_checked::model::refinement::CheckedRow;
use filament_checked::model::temporal::{CheckedTemporalClause, FormulaNodeId};
use filament_contract_model::CheckedNodeId;
use filament_eval::{CallFailure, Evaluation};
use filament_exact::{
    Bounds, EffectiveId, NodeKey, ObjectReference, Stop, StorageBudget, Value, ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::stop_record::StopRecord;
use fsl_semantics::model::observation::AdmissionFailure;

/// Preserve a real poisoned owner as an invariant; never recover its contents.
#[implements("FR-752-AC-25", "FR-752-AC-26")]
pub(in crate::simulation::model) fn poisoned_input_lock<T>(
    lock: &'static str,
    original: std::sync::PoisonError<T>,
) -> InternalFault {
    InternalFault::new("model-input", "original-input-lock-is-available").with_named(vec![
        ("lock", lock.to_owned()),
        ("source", original.to_string()),
    ])
}
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package_base::CheckedPackage;
use fsl_package_read::model_input_form::UnreadModelForm;
use fsl_package_read::source_read::{PackageTerminalDeclaration, TerminalResolveRefusal};
use fsl_package_read::{BarePackage, ClauseBinder};
use fsl_semantics::model::domain_package::DomainPackage;
use fsl_semantics::model::footprint::{
    derive_atom_reads, derive_attempt_footprint_fallback_with_reference_literals,
    derive_constraint_reads, derive_footprint, derive_guard_reads, derive_node_reads,
    derive_selected_footprint_with_reference_literals, derive_slot_reads, reference_literals_of,
    FootprintDerivationError, FootprintRefusal, ReferenceLiterals, SymbolicFootprint,
    SymbolicLocation,
};
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{AdmittedObservations, ModelSelections};
use fsl_semantics::model::state::StateModel;

use filament_checked::model::state_graph::StatePredicate;
use filament_checked::CheckedBody;
use filament_checked::CheckedNode;
// Remaining evaluator families are migrated in their own batches; their FSL
// source adapters stay checker-owned until those projections are wired.
use filament_checked::model::scope::{CheckedEnumBinding, CheckedVariantType};
use filament_checked::model::state_clause::CheckedStateClause;
use filament_checked::model::state_graph::PredicateRole;
use filament_checked::model::terminal::CheckedTerminalPredicate;
use filament_checked::model::timed::CheckedClockWritten;
use filament_checked::model::timed::CheckedTimeSourceRef;
use filament_checked::model::timed::CheckedTimedModel;
use fsl_semantics::source::package_probabilistic_model;
use ix_trace_rs::implements;

/// Inputs for evaluating one authenticated probabilistic predicate.
pub struct ProbabilityPredicateInput<'a, 'b> {
    /// The authenticated claim occurrence.
    pub claim: &'a OccurrenceKey,
    /// The checked predicate node.
    pub predicate: &'a NodeKey,
    /// The package's admitted type environment.
    pub types: &'a TypeEnvironment,
    /// The admitted object environment.
    pub objects: &'a ObjectEnvironment,
    /// The selected `over` value, if the claim has one.
    pub over: Option<ObjectReference>,
    /// Further values bound by the predicate occurrence.
    pub further: Vec<Value>,
    /// The route's evaluation context.
    pub ctx: &'a mut EvalContext<'b>,
}

use crate::value::{
    CheckedPackageEvaluation, ClauseEvaluation, ClauseSetEvaluation, PostField, PostTargets,
    ProtocolSlot, ProtocolSlotEvaluation, ProtocolSupply, WrittenCollection,
};
use fsl_foundation::QualifiedName;

/// The reads a body derivation reports, and the reference literals the body
/// names, which the subject's bindings turn into membership reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BodyReads {
    /// The symbolic locations read.
    pub reads: BTreeSet<SymbolicLocation>,
    /// The (object type, identity) of each reference literal of the body.
    pub literals: Vec<(EffectiveId, Vec<u8>)>,
}

/// Why the admitted constraint of a protocol node has no read footprint.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProtocolNodeReadError {
    /// The original selection or projection refusal, including its locus.
    #[error("protocol constraint projection failed: {0:?}")]
    Selection(Box<fsl_package_read::BareSelectionFailure>),
    /// A projected expression has no footprint rule.
    #[error(transparent)]
    Footprint(#[from] FootprintDerivationError),
    /// The kernel returned a non-stop catalogued refusal during projection.
    #[error("protocol constraint projection fault: {0}")]
    Fault(filament_semantic_value::catalog::CatalogCode),
}

impl From<FootprintRefusal> for ProtocolNodeReadError {
    fn from(refusal: FootprintRefusal) -> Self {
        Self::Footprint(refusal.into())
    }
}

impl From<StopRecord> for ProtocolNodeReadError {
    fn from(stop: StopRecord) -> Self {
        Self::Footprint(FootprintDerivationError::Stopped(stop))
    }
}

impl From<Stop> for ProtocolNodeReadError {
    fn from(stop: Stop) -> Self {
        match crate::simulation::ExpansionFailure::from_stop(stop) {
            crate::simulation::ExpansionFailure::Stopped(record) => Self::from(record),
            crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Self::Footprint(FootprintDerivationError::Allocation { requested_bytes })
            }
            failure @ (crate::simulation::ExpansionFailure::Fault(_)
            | crate::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                Self::Fault(failure.catalog_code())
            }
        }
    }
}

impl From<crate::simulation::ExpansionFailure> for ProtocolNodeReadError {
    fn from(failure: crate::simulation::ExpansionFailure) -> Self {
        match failure {
            crate::simulation::ExpansionFailure::Stopped(stop) => Self::from(stop),
            crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Self::Footprint(FootprintDerivationError::Allocation { requested_bytes })
            }
            failure @ (crate::simulation::ExpansionFailure::Fault(_)
            | crate::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                Self::Fault(failure.catalog_code())
            }
        }
    }
}

impl From<fsl_package_read::BareSelectionFailure> for ProtocolNodeReadError {
    fn from(failure: fsl_package_read::BareSelectionFailure) -> Self {
        Self::Selection(Box::new(failure))
    }
}

/// One state clause as a model check reads it: its name, node, context,
/// operation and observation (FR-107, FR-120 "Contract clauses").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateClauseEntry {
    /// The clause's declared name.
    pub name: String,
    /// The clause's node identity.
    pub identity: NodeKey,
    /// The declaration's `claim` occurrence of the node.
    pub claim: filament_exact::Origin,
    /// The object type the clause constrains.
    pub context: EffectiveId,
    /// The declaring type and name of the operation the clause belongs to;
    /// `None` for an invariant.
    pub operation: Option<(EffectiveId, String)>,
    /// Which state the clause observes: an invariant the current state, a
    /// precondition the pre-state, a postcondition the post-state.
    pub observation: Observation,
    /// Whether the clause is an `invariant` (and no `constraint`).
    pub invariant: bool,
}

/// One `terminal` declaration as a model check reads it (FR-411, FR-940).
/// The model is named by its source alias on the source route and by the
/// package identity of its selection on the package route.
#[derive(Clone, Debug)]
pub struct ModelTerminal<'a> {
    /// The model, by selection identity.
    pub model: super::TerminalModel,
    /// The declaration's `temporal`/`terminal` node.
    pub node: filament_exact::NodeKey,
    /// The declaration.
    pub declaration: ModelTerminalDeclaration<'a>,
}

/// A [`ModelTerminal`]'s declaration.
#[derive(Clone, Copy, Debug)]
pub enum ModelTerminalDeclaration<'a> {
    /// Every terminal state is intended.
    Any,
    /// A terminal state is intended when the predicate holds at it.
    When(TerminalWhen<'a>),
}

/// A `terminal when` predicate in the form its route reads.
#[derive(Clone, Copy)]
pub enum TerminalWhen<'a> {
    /// The source route's checked body.
    Source(&'a CheckedTerminalPredicate),
    /// The package route's projected condition.
    Package(&'a fsl_package_read::BareTerminalPredicate),
}

impl std::fmt::Debug for TerminalWhen<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Source(_) => f.write_str("TerminalWhen::Source"),
            Self::Package(_) => f.write_str("TerminalWhen::Package"),
        }
    }
}

impl TerminalWhen<'_> {
    /// Where the predicate's body is: the source route's checked body, the
    /// package route's projection of the condition node.
    fn location(self) -> Option<filament_semantic_value::location::ExpressionLocation> {
        match self {
            Self::Source(predicate) => Some(predicate.body().location().clone()),
            Self::Package(predicate) => {
                let projection = predicate.projection();
                projection.location(projection.root()).cloned()
            }
        }
    }

    /// The object type `self` ranges over, when the predicate names one.
    pub fn context(&self) -> Option<&EffectiveId> {
        match self {
            Self::Source(predicate) => match predicate.parameters().first() {
                Some((_, ValueType::Reference(context))) => Some(context),
                _ => None,
            },
            Self::Package(predicate) => predicate.reads_self().then(|| predicate.context()),
        }
    }
}

/// What a model check reads of a checked package (FR-531, FR-940): the
/// declaration tables and the evaluator of its checked forms.
#[derive(Clone)]
pub struct ModelCheckInput<'a> {
    /// The package's type environment.
    pub types: &'a TypeEnvironment,
    /// The package's variant types, which a value's canonical form names.
    pub variant_types: &'a [CheckedVariantType],
    /// The package's enumerations, which a value's canonical form names.
    pub enums: &'a [CheckedEnumBinding],
    /// The package's model enumerations read from its rows, which a value's
    /// canonical form names when it holds no `variant_types`.
    pub enum_members: Option<&'a filament_semantic_value::enumeration::EnumMemberIndex>,
    /// The operations each object type declares.
    pub operations: &'a OperationTable,
    /// The domain packages the package selects, ascending by identity
    /// (FR-533).
    pub model_selections: &'a [DomainPackageRef],
    /// The source packages the unit's own `object` declarations build
    /// (FR-569), which have no document.
    pub source_packages: &'a [DomainPackage],
    /// The timed model of each time source, in time-source order (FR-230).
    pub timed_models: &'a [CheckedTimedModel],
    package_clock_size_places: &'a [NodeKey],
    task_sets: &'a [filament_checked::model::task::CheckedTaskSets],
    /// The authenticated declaration table of the clock places, which a
    /// `Reference<Clock>` identity is validated and enumerated against;
    /// `None` when the route supplies no table.
    pub clock_declarations:
        Option<&'a fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable>,
    /// The model time sources (FR-230).
    pub time_sources: &'a [CheckedTimeSourceRef],
    /// The `random`, `reward` and `workload` declarations (FR-185).
    pub probabilistic: &'a CheckedProbabilisticModel,
    /// The admitted claims and region records, with source reward bodies on
    /// the source route. Package claims are projected from admitted nodes;
    /// package reward bodies are read from provider projections instead.
    pub source_probabilistic: Option<&'a SourceProbabilisticModel>,
    /// The state clauses, in the package's order.
    pub state_clauses: Vec<StateClauseEntry>,
    /// The `terminal` declarations (FR-411), or the refusal of their
    /// resolution, which the model system reports when it is built.
    pub terminals: Result<Vec<ModelTerminal<'a>>, TerminalResolveRefusal>,
    /// The rewards of the package route's `reward` nodes, projected once;
    /// `None` on the source route, which evaluates its checked rewards.
    pub read_rewards: Option<&'a PackageRewards>,
    /// The evaluator of the package's checked forms.
    pub evaluator: &'a dyn ModelEvaluator,
    /// Optional compiler injected for complete finite-model preparation.
    native_kernel_compiler: Option<std::sync::Arc<dyn super::NativeKernelCompiler>>,
    native_probe: Option<std::sync::Arc<dyn NativeExecutionProbe>>,
    /// Whether independent certificate checking and replay are requested.
    independent_evidence: bool,
    /// The source package the tables were read from; `None` on the package
    /// route.
    pub source: Option<&'a CheckedPackage>,
    /// The admitted package the tables were read from on the package route;
    /// `None` on the source route (FR-940).
    pub admitted: Option<&'a filament_contract_model::CheckedPackageV2>,
    /// On the source route, the run's strict read of [`Self::source`]'s own
    /// emission, which a root lookup borrows; `None` where the run holds no
    /// such read.
    pub source_read: Option<fsl_package_read::source_read::SourceRead<'a>>,
    normalized_models: Option<std::sync::Arc<Vec<fsl_semantics::model::intake::NormalizedModel>>>,
    reference_budget: Option<ReferenceBudget>,
    /// Retain the constructor's owner so replay can reject mixed public tables.
    package_owner: Option<&'a PackageModelInput<'a>>,
    /// The run's `storage.cache_bytes` owner, shared by every clone of this
    /// input and every model system built from one.
    cache: filament_exact::StorageBudget,
    /// The request's live-evaluation ceiling for model-check state clauses.
    pub(crate) session_limits: filament_eval::SessionLimits,
    /// The expansions the claims of one request keep for each other, shared by
    /// every clone of this input; `None` where each system expands alone.
    pub(super) claim_expansions: Option<super::claim_expansions::ClaimExpansions<'a>>,
    #[cfg(feature = "engine-probe")]
    pub(super) work_observer: Option<std::sync::Arc<dyn super::probe::ModelWorkObserver>>,
}

/// A protocol definition in the form the selected analysis route reads.
/// Package definitions borrow only the admitted V2 nodes; they do not
/// reconstruct a source checked graph.
pub enum ProtocolDefinition<'a> {
    /// The source route's checked semantic form.
    Source(&'a CheckedProtocol),
    /// The package route's typed protocol-node form.
    Package(Box<fsl_package_read::protocol_view::ProtocolExecutionView<'a>>),
}

/// Route resources shared by reference input and replay.
#[derive(Debug)]
pub struct ReferenceExecution {
    bounds: Bounds,
    storage: StorageBudget,
}

impl ReferenceExecution {
    /// Share the originating route's bounds and storage owner.
    pub fn new(bounds: &Bounds, storage: &StorageBudget) -> Self {
        Self {
            bounds: bounds.clone(),
            storage: storage.clone(),
        }
    }

    /// Original cancellation and value bounds.
    pub fn bounds(&self) -> &Bounds {
        &self.bounds
    }

    /// Original live storage owner.
    pub fn storage(&self) -> &StorageBudget {
        &self.storage
    }
}

/// The original invocation's execution resources and identity ceiling.
pub type ReferenceBudget = (
    std::sync::Arc<ReferenceExecution>,
    filament_semantic_value::identity_limits::IdentityLimits,
);

/// Request-local instrumentation. Observations cannot select an engine or change its result.
pub trait NativeExecutionProbe: Send + Sync + std::fmt::Debug {
    /// Start of the metered route selection and preparation.
    fn preparing(&self);
    /// Resolved route, checked work and retained code/table bytes for this attempt.
    fn prepared(&self, route: &str, visits: u64, bytes: u64);
    /// Physical steps and materializations for diagnostics only.
    fn expanded(&self, steps: u64, successors: usize);
    /// One packed parent expanded, including duplicate successors.
    fn scalar_expanded(&self, _successors: u64) {}
    /// One compiled pure state predicate evaluated.
    fn scalar_observed(&self) {}
    /// A checked scalar plan is ready, after label and key validation.
    fn scalar_ready(&self, _actions: u32, _key_bits: u32) {}
    /// Actual action positions tested, including disabled guards.
    fn scalar_attempts(&self, _positions: u32) {}
    /// Actual exact membership lookups, including initial rows and duplicates.
    fn scalar_probes(&self, _count: u64) {}
    /// Entered a transition identity encoder (cache hits excluded).
    fn transition_serialized(&self) {}
    /// Entered the packed model row decoder.
    fn row_unpacked(&self) {}
    /// Actual C3 operation execution. Direct writes and compiled candidate
    /// filters both count as compiled. Preparation alone never calls this.
    fn borrowed_operation(&self, _compiled: bool) {}
    /// A completed prepared scan needed bounded replay before publishing its
    /// remaining candidates. Candidate charges still belong to the first scan.
    fn borrowed_reselection(&self) {}
    /// Actual C4 predicate execution, distinct from preparation coverage.
    fn borrowed_predicate(&self, _compiled: bool) {}
}

impl<'a> ModelCheckInput<'a> {
    /// Attach diagnostics to the producer request.
    #[must_use]
    pub fn with_native_probe(mut self, probe: std::sync::Arc<dyn NativeExecutionProbe>) -> Self {
        self.native_probe = Some(probe);
        self
    }

    /// Diagnostics supplied by this request's caller.
    pub fn native_probe(&self) -> Option<&dyn NativeExecutionProbe> {
        self.native_probe.as_deref()
    }

    pub(super) fn row_probe(&self) -> Option<std::sync::Weak<dyn NativeExecutionProbe>> {
        self.native_probe.as_ref().map(std::sync::Arc::downgrade)
    }

    /// The ordinary invariant provider has no timed or terminal interpreter.
    /// An empty request clock selection alone does not establish this.
    #[must_use]
    pub fn permits_untimed_native_invariant(&self) -> bool {
        self.permits_untimed_row_product()
            && matches!(&self.terminals, Ok(entries) if entries.is_empty())
    }

    pub(super) fn permits_untimed_row_product(&self) -> bool {
        self.timed_models.is_empty()
            && self.task_sets.iter().all(|sets| {
                sets.task_sets().is_empty()
                    && sets.claims().is_empty()
                    && sets.releases().is_empty()
            })
            && self.probabilistic.random_parameters().is_empty()
            && self.probabilistic.rewards().is_empty()
            && self.probabilistic.read_rewards().is_empty()
            && self.probabilistic.workloads().is_empty()
            && self.probabilistic.delays().is_empty()
            && self.time_sources.is_empty()
            && self.clock_size_places().next().is_none()
    }

    /// The exact occurrence must be the sole current-state invariant.
    pub fn matches_native_invariant(
        &self,
        name: &str,
        node: &NodeKey,
        claim: &filament_exact::Origin,
    ) -> bool {
        let mut entries = self.state_clauses.iter().filter(|c| c.operation.is_none());
        entries.next().is_some_and(|c| {
            c.invariant
                && c.name == name
                && &c.identity == node
                && &c.claim == claim
                && matches!(c.observation, Observation::Current)
        }) && entries.next().is_none()
    }

    /// Inject the compiler used to prepare this admitted model's native
    /// successor provider. The compiler receives only the system's exported
    /// checked IR and cannot replace EN-1 settlement or replay.
    #[must_use]
    pub fn with_native_kernel_compiler(
        mut self,
        compiler: std::sync::Arc<dyn super::NativeKernelCompiler>,
    ) -> Self {
        self.native_kernel_compiler = Some(compiler);
        self
    }

    /// The optional provider compiler selected by the caller.
    #[must_use]
    pub fn native_kernel_compiler(
        &self,
    ) -> Option<&std::sync::Arc<dyn super::NativeKernelCompiler>> {
        self.native_kernel_compiler.as_ref()
    }

    /// Whether this checked model has any task-set declarations. Native
    /// state enumeration currently rejects task semantics as a whole.
    #[must_use]
    pub fn has_task_semantics(&self) -> bool {
        !self.task_sets.is_empty()
    }

    /// Whether independent evidence was explicitly requested for this run.
    #[must_use]
    pub const fn independent_evidence_requested(&self) -> bool {
        self.independent_evidence
    }

    /// Select independent certificate checking and counterexample replay.
    #[must_use]
    pub fn with_independent_evidence(mut self, requested: bool) -> Self {
        self.independent_evidence = requested;
        self
    }

    /// Use the caller's live-occurrence ceiling for state-clause evaluation.
    #[must_use]
    pub fn with_session_limits(mut self, limits: filament_eval::SessionLimits) -> Self {
        self.session_limits = limits;
        self
    }

    /// The live-occurrence ceiling used by state-clause evaluation.
    #[must_use]
    pub const fn session_limits(&self) -> filament_eval::SessionLimits {
        self.session_limits
    }

    /// Resolve an authored model alias on the source route or an admitted
    /// model identity on either route. Package hyper aliases are resolved by
    /// their clause's authenticated subject mapping before this lookup.
    #[implements("FR-173-AC-6", "FR-940-AC-76")]
    pub fn model_identity(&self, model: &str) -> Option<&str> {
        self.source
            .and_then(|package| package.checked().model_package_identity(model))
            .or_else(|| {
                self.model_selections
                    .iter()
                    .find(|selection| selection.identity == model)
                    .map(|selection| selection.identity.as_str())
            })
    }

    /// The original checked identity of a selectable current-state constraint.
    pub fn constraint_node(&self, name: &str) -> Option<NodeKey> {
        self.state_clauses
            .iter()
            .find(|clause| clause.name == name && !clause.invariant && clause.operation.is_none())
            .map(|clause| clause.identity.clone())
    }

    /// Carry the invocation's original execution resources and identity ceiling
    /// to every runtime cloned from this input. Resource metadata grants no
    /// declaration or evaluator authority.
    #[must_use]
    #[implements("FR-752-AC-24")]
    pub fn with_reference_budget(
        mut self,
        budget: std::sync::Arc<ReferenceExecution>,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Self {
        self.reference_budget = Some((budget, identity));
        self
    }

    /// The original execution resources and identity policy supplied by the operation.
    pub fn reference_budget(
        &self,
    ) -> Option<(
        &std::sync::Arc<ReferenceExecution>,
        filament_semantic_value::identity_limits::IdentityLimits,
    )> {
        self.reference_budget
            .as_ref()
            .map(|(budget, identity)| (budget, *identity))
    }

    /// Reserve the optional caches of every model system built from this
    /// input, and of the engine runs over them, against `owner`: the run's
    /// one `storage.cache_bytes` owner, which every clone of the input shares.
    #[must_use]
    #[implements("FR-255-AC-75")]
    pub fn with_cache_owner(mut self, owner: filament_exact::StorageBudget) -> Self {
        self.cache = owner;
        self
    }

    /// The run's cache owner (`storage.cache_bytes`).
    pub fn cache_owner(&self) -> &filament_exact::StorageBudget {
        &self.cache
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn operation_identity_limits(
        &self,
    ) -> filament_semantic_value::identity_limits::IdentityLimits {
        self.reference_budget()
            .map_or_else(super::identity_limits, |(_, identity)| identity)
    }

    /// Attach the caller's untimed model-check work probe to every system
    /// constructed from this input. Ordinary builds have no observer field.
    #[cfg(feature = "engine-probe")]
    pub fn with_work_observer(
        mut self,
        observer: std::sync::Arc<dyn super::probe::ModelWorkObserver>,
    ) -> Self {
        self.work_observer = Some(observer);
        self
    }

    /// The source route's input (FR-531): every table read from the source
    /// package's `CheckedGraph`, and the package itself as the evaluator.
    #[implements("FR-940-AC-61")]
    #[implements("FR-752-AC-24")]
    pub fn source(package: &'a CheckedPackage) -> Self {
        let graph = package.checked();
        let scope = graph.scope();
        Self {
            types: scope.types(),
            variant_types: scope.variant_types(),
            enums: scope.enums(),
            enum_members: None,
            operations: scope.operations(),
            model_selections: graph.model_selections(),
            source_packages: CheckedPackage::source_packages(package),
            timed_models: graph.timed_models(),
            package_clock_size_places: &[],
            task_sets: std::slice::from_ref(graph.task_sets()),
            clock_declarations: Some(package.clock_declaration_table()),
            time_sources: graph.time_sources(),
            probabilistic: graph.probabilistic_model(),
            source_probabilistic: Some(graph.probabilistic_model()),
            state_clauses: graph
                .state_clauses()
                .iter()
                .map(|clause| StateClauseEntry {
                    name: clause.name().to_owned(),
                    identity: clause.identity().clone(),
                    claim: clause.claim().clone(),
                    context: clause.context().clone(),
                    operation: clause.operation().map(|operation| {
                        (
                            operation.declaring().clone(),
                            operation.declaration().name().to_owned(),
                        )
                    }),
                    observation: clause.observation(),
                    invariant: clause.kind()
                        == filament_semantic_value::temporal::StateClauseKind::Invariant,
                })
                .collect(),
            terminals: fsl_package_read::source_read::resolve_terminals(package).map(|terminals| {
                terminals
                    .into_iter()
                    .map(|terminal| ModelTerminal {
                        model: super::TerminalModel::new(terminal.package, terminal.model)
                            .with_ordinal(terminal.ordinal),
                        node: terminal.node.clone(),
                        declaration: match terminal.declaration {
                            PackageTerminalDeclaration::Any => ModelTerminalDeclaration::Any,
                            PackageTerminalDeclaration::When(predicate) => {
                                ModelTerminalDeclaration::When(TerminalWhen::Source(predicate))
                            }
                        },
                    })
                    .collect()
            }),
            read_rewards: None,
            evaluator: package,
            native_kernel_compiler: None,
            native_probe: None,
            independent_evidence: true,
            source: Some(package),
            admitted: None,
            source_read: None,
            normalized_models: None,
            reference_budget: None,
            package_owner: None,
            cache: fsl_foundation::cache::default_cache_owner(),
            session_limits: filament_eval::SessionLimits::default(),
            claim_expansions: None,
            #[cfg(feature = "engine-probe")]
            work_observer: None,
        }
    }

    /// FR-411, FR-940: the model of the `terminal when` predicate whose body
    /// is at `locus`, on either route: the source route's checked body, the
    /// package route's projection of the condition node, both located under
    /// the declaration's `terminal N predicate` site.
    ///
    /// # Errors
    ///
    /// [`TerminalResolveRefusal`] when the terminal nodes did not resolve.
    pub fn terminal_at(
        &self,
        locus: &filament_semantic_value::location::ExpressionLocation,
    ) -> Result<Option<super::TerminalModel>, TerminalResolveRefusal> {
        let terminals = self.terminals.as_ref().map_err(Clone::clone)?;
        Ok(terminals.iter().find_map(|terminal| {
            let ModelTerminalDeclaration::When(when) = terminal.declaration else {
                return None;
            };
            (when.location().as_ref() == Some(locus)).then(|| terminal.model.clone())
        }))
    }

    /// Where the `terminal when` predicate of the declaration `model` is.
    pub(super) fn terminal_location(
        &self,
        model: &super::TerminalModel,
    ) -> Option<filament_semantic_value::location::ExpressionLocation> {
        self.terminals
            .as_ref()
            .ok()?
            .iter()
            .filter(|terminal| terminal.model == *model)
            .find_map(|terminal| match terminal.declaration {
                ModelTerminalDeclaration::When(when) => when.location(),
                ModelTerminalDeclaration::Any => None,
            })
    }

    /// FR-411 "Deadlock-freedom verdict join": each declared terminal's node
    /// key, by its model's selection identity, on either route.
    pub fn terminal_keys(&self) -> filament_checked::model::terminal::TerminalKeys {
        filament_checked::model::terminal::TerminalKeys::of(
            self.terminals
                .as_ref()
                .map(Vec::as_slice)
                .unwrap_or_default()
                .iter()
                .map(|terminal| {
                    (
                        (
                            terminal.model.identity().to_owned(),
                            terminal.model.ordinal(),
                        ),
                        terminal.node.clone(),
                    )
                }),
        )
    }

    /// FR-940: resolve a protocol through this input's selected route, keeping
    /// source checked forms and package node forms distinct.
    pub fn protocol_definition(&self, name: &str) -> Option<ProtocolDefinition<'_>> {
        self.evaluator
            .protocol(name)
            .map(ProtocolDefinition::Source)
            .or_else(|| {
                self.evaluator
                    .package_protocol(name)
                    .map(|form| ProtocolDefinition::Package(Box::new(form)))
            })
    }

    /// Whether this input's selected protocol definition activates `on each`.
    /// The package counterpart reads the admitted trigger, retaining the same
    /// instance-bound rules as a source definition without rebuilding its form.
    #[implements("FR-1048-AC-5")]
    pub fn protocol_activates_on_each(&self, definition: &ProtocolDefinition<'_>) -> bool {
        match definition {
            ProtocolDefinition::Source(protocol) => {
                crate::simulation::protocol::activates_on_each(protocol)
            }
            ProtocolDefinition::Package(form) => self
                .admitted_package()
                .and_then(|package| {
                    fsl_package_read::protocol_view::clause_activation_trigger(
                        package,
                        form.protocol.clause(),
                    )
                    .ok()
                })
                .is_some_and(|trigger| trigger.is_some()),
        }
    }

    /// The packages an admission of this package's observations
    /// re-normalizes: [`Self::model_selections`] and [`Self::source_packages`].
    #[implements("FR-940-AC-61")]
    pub fn model_inputs(&self) -> ModelSelections<'a> {
        let selections = ModelSelections::new(self.model_selections, self.source_packages);
        match self.clock_declarations {
            Some(table) => selections.with_clock_declaration_table(table),
            None => selections,
        }
    }

    /// Prepare once before cloning an input for scoped systems or probability
    /// workers. A source input needs no prebuilt owner or strict emission.
    ///
    /// # Errors
    /// Preserves the ordinary normalization and original owner refusal, and
    /// the kernel stop of the preparation under `bounds` and `storage`.
    #[implements("FR-940-AC-61")]
    pub fn prepare_normalized_models(
        &mut self,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(), fsl_semantics::model::observation::AdmissionFailure> {
        if self.normalized_models.is_none() {
            self.normalized_models = Some(StateModel::prepare_normalized_models(
                self.model_inputs(),
                packages,
                limits,
                bounds,
                storage,
            )?);
        }
        Ok(())
    }

    /// The same original owners shared by systems built from this input.
    #[implements("FR-940-AC-61")]
    pub fn normalized_models(
        &self,
    ) -> Option<&std::sync::Arc<Vec<fsl_semantics::model::intake::NormalizedModel>>> {
        self.normalized_models.as_ref()
    }

    /// The timed model of the model alias `model`; `None` when several
    /// packages are timed under it, which the alias alone does not name
    /// (FR-480 "Selections and imports"; see [`Self::timed_model_in`]).
    pub fn timed_model(&self, model: &str) -> Option<&'a CheckedTimedModel> {
        let mut found = self
            .timed_models
            .iter()
            .filter(|timed| timed.model() == model);
        let only = found.next()?;
        found.next().is_none().then_some(only)
    }

    /// The timed model of the model alias `model` on the package
    /// `package`.
    pub fn timed_model_in(&self, model: &str, package: &str) -> Option<&'a CheckedTimedModel> {
        self.timed_models
            .iter()
            .find(|timed| timed.model() == model && timed.model_node().package() == package)
    }

    /// The source package, for an engine that has no package form yet
    /// (the SMT encoding); `None` on the package route.
    pub fn source_package(&self) -> Option<&'a CheckedPackage> {
        self.source
    }

    /// Checked places selected by a consuming size application on this route.
    pub(super) fn clock_size_places(&self) -> impl Iterator<Item = &'a NodeKey> + '_ {
        self.source_package()
            .into_iter()
            .flat_map(CheckedPackage::clock_size_places)
            .chain(self.package_clock_size_places)
    }

    /// The original operation anchor and whether its frame has an implementation binding.
    ///
    /// # Errors
    /// A selected operation whose admitted owner facts cannot be read, or the
    /// kernel stop of reading them under `bounds` and `storage`.
    #[implements("FR-940-AC-28")]
    pub fn contract_operation(
        &self,
        declaring: &EffectiveId,
        name: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<(NodeKey, bool)>, AdmissionFailure> {
        let fault = || {
            AdmissionFailure::Fault(InternalFault::new(
                "contract-check",
                "operation-owner-is-admitted",
            ))
        };
        // A cancelled lookup stops even when the operation it names is absent.
        bounds.poll().map_err(AdmissionFailure::from)?;
        if let Some(package) = self.source_package() {
            let Some((package, frame)) = std::iter::once(package)
                .chain(package.dependencies().values().map(std::sync::Arc::as_ref))
                .find_map(|package| {
                    package
                        .checked()
                        .operation_frames()
                        .iter()
                        .find(|frame| {
                            frame.operation().declaring() == declaring
                                && frame.operation().declaration().name() == name
                        })
                        .map(|frame| (package, frame))
                })
            else {
                return Ok(None);
            };
            let checked = package.checked();
            let key = filament_checked::model::operation::OperationKey {
                declaring: checked
                    .object_type_key(declaring)
                    .cloned()
                    .ok_or_else(fault)?,
                operation: filament_exact::Identifier::construct(name.to_owned(), bounds, storage)
                    .map_err(AdmissionFailure::from)?,
            };
            return Ok(Some((
                frame.anchor().clone(),
                package.abstraction_binds_operation(key),
            )));
        }
        let owner = self.package_owner().ok_or_else(fault)?;
        let package = owner.package();
        let bindings = fsl_package_read::analysis_view::AnalysisView::abstraction_bindings(package)
            .map_err(|fsl_package_read::AbstractionBindingRefusal::MalformedNode(_)| fault())?;
        for node in &package.package().resolved_graph().nodes {
            let Some((context, operation_name)) =
                package.operation_anchor(&node.node_id, bounds, storage)?
            else {
                continue;
            };
            if operation_name != name {
                continue;
            }
            let operation = package
                .protocol_operation(&node.node_id, bounds, storage)
                .map_err(|failure| {
                    if let Some(stop) = crate::value::selection_stop(&failure) {
                        return AdmissionFailure::Stopped(stop);
                    }
                    match failure {
                        fsl_package_read::BareSelectionFailure::Slot(
                            fsl_package_read::SlotSelectionFailure::Fault(original),
                        ) => AdmissionFailure::Fault(original),
                        fsl_package_read::BareSelectionFailure::Identity(_)
                        | fsl_package_read::BareSelectionFailure::Equality(_)
                        | fsl_package_read::BareSelectionFailure::NativeJoin(_)
                        | fsl_package_read::BareSelectionFailure::Slot(_)
                        | fsl_package_read::BareSelectionFailure::AmbiguousClaimName { .. }
                        | fsl_package_read::BareSelectionFailure::Unsupported(_)
                        | fsl_package_read::BareSelectionFailure::FunctionParameterType {
                            ..
                        }
                        | fsl_package_read::BareSelectionFailure::FunctionResultType { .. } => {
                            fault()
                        }
                    }
                })?;
            if &operation.declaring == declaring {
                let anchor = package
                    .node_key(&node.node_id, bounds, storage)?
                    .ok_or_else(fault)?;
                return Ok(Some((anchor, bindings.binds_frame(context, name))));
            }
        }
        Ok(None)
    }

    /// Resolve an admitted contract population domain to its original declaration.
    /// `None` when the member type, selected model or original ordinal is absent.
    #[implements("FR-940-AC-28")]
    pub fn contract_population(
        &self,
        member_type: &CheckedNodeId,
        ordinal: u64,
    ) -> Option<filament_checked::key::DeclarationKey> {
        let owner = self.package_owner()?;
        let member = owner.package().object_declaration_key(member_type)?;
        let tables =
            fsl_semantics::model::state::selected_declaration_tables(owner.refinement_model());
        let population = tables
            .iter()
            .filter(|table| table.selection.identity == member.package)
            .flat_map(|table| table.population_domains())
            .find(|(position, _, _)| u64::try_from(*position).ok() == Some(ordinal))
            .map(|(_, population, _)| population.key.clone());
        population
    }

    /// The checked-source owner while this input's model/type authority and
    /// evaluator still borrow its genuine tables. This checks authority for
    /// reference conversion; it does not admit a byte package or a snapshot.
    #[implements("FR-940-AC-61")]
    pub fn reference_source_owner(&self) -> Option<&'a CheckedPackage> {
        self.source.filter(|source| {
            let graph = source.checked();
            let scope = graph.scope();
            self.admitted.is_none()
                && self.package_owner.is_none()
                && self.enum_members.is_none()
                && std::ptr::eq(self.types, scope.types())
                && std::ptr::eq(self.variant_types, scope.variant_types())
                && std::ptr::eq(self.enums, scope.enums())
                && std::ptr::eq(self.operations, scope.operations())
                && std::ptr::eq(self.model_selections, graph.model_selections())
                && std::ptr::eq(self.source_packages, source.source_packages())
                && std::ptr::eq(self.timed_models, graph.timed_models())
                && std::ptr::eq(self.task_sets, std::slice::from_ref(graph.task_sets()))
                && std::ptr::eq(self.time_sources, graph.time_sources())
                && self
                    .clock_declarations
                    .is_some_and(|table| std::ptr::eq(table, source.clock_declaration_table()))
                && std::ptr::addr_eq(self.evaluator, *source as &dyn ModelEvaluator)
        })
    }

    /// The admitted package of the package route (FR-940); `None` on the
    /// source route.
    pub fn admitted_package(&self) -> Option<&'a filament_contract_model::CheckedPackageV2> {
        self.admitted
    }

    /// The bare owner of this input, only while all execution tables and the
    /// evaluator still belong to that owner. Modified or mixed inputs refuse.
    pub fn package_owner(&self) -> Option<&'a PackageModelInput<'a>> {
        self.package_owner.filter(|owner| owner.owns_input(self))
    }
}

/// Retain the original timed construct and guard at the model-input boundary.
#[implements("FR-940-AC-80")]
#[implements("FR-940-AC-67")]
#[implements("FR-940-AC-77")]
fn pending_timed_model(failure: fsl_package_read::BareTimedModelFailure) -> PendingPackageForm {
    match failure {
        fsl_package_read::BareTimedModelFailure::SourceInput(original) => (*original).into(),
        fsl_package_read::BareTimedModelFailure::Stopped(original) => {
            PendingPackageForm::Preparation(Box::new(original.into()))
        }
        fsl_package_read::BareTimedModelFailure::Selection(failure) => {
            PendingPackageForm::World(failure)
        }
        fsl_package_read::BareTimedModelFailure::Operation(failure) => {
            PendingPackageForm::Probabilistic(failure)
        }
        fsl_package_read::BareTimedModelFailure::GuardFamilies(node) => PendingPackageForm::Form {
            form: UnreadModelForm::TimedGuardFamilies,
            node,
        },
        fsl_package_read::BareTimedModelFailure::Unread(node) => PendingPackageForm::Form {
            form: UnreadModelForm::TimedModel,
            node,
        },
        fsl_package_read::BareTimedModelFailure::MultiplePreconditions { node, count } => {
            PendingPackageForm::MultipleTimedPreconditions { node, count }
        }
        fsl_package_read::BareTimedModelFailure::MultiplePostconditions { node, count } => {
            PendingPackageForm::MultipleTimedPostconditions { node, count }
        }
    }
}

/// Why the package route built no model-check input (FR-940).
#[derive(Debug, thiserror::Error)]
pub enum PendingPackageForm {
    /// A caller bound, deadline or cancellation stopped package-form reading.
    #[error("package-form reading stopped: {0:?}")]
    Stopped(StopRecord),
    /// Native allocation for package-form reading failed.
    #[error("package-form reading allocation failed for {requested_bytes} bytes")]
    Allocation { requested_bytes: usize },
    /// A non-stop kernel refusal interrupted package-form reading.
    #[error("package-form reading fault: {0}")]
    Fault(filament_semantic_value::catalog::CatalogCode),
    /// The original selected package plan term refused projection.
    #[error(transparent)]
    PlanProjection(fsl_package_read::bare_synthesis::PlanSynthesisReadFailure),
    /// The retained input was rebound away from its original invocation.
    #[error("the package input does not retain its original invocation binding")]
    InvalidBinding,
    /// An imported clause could not join its admitted consuming-use locations.
    #[error(transparent)]
    ImportedUse(Box<fsl_package_read::occurrence_source::UseSourceRefusal>),
    /// The admitted task premises could not join their selected model input.
    #[error("the package's task premises are not readable: {0}")]
    Task(Box<fsl_package_read::TaskInputRefusal>),
    /// The original invocation or canonical input codec stopped preparation.
    #[error(transparent)]
    Preparation(Box<fsl_package_read::input_preparation::InputPreparationFailure>),
    /// The original admitted timed projection failed its declared shape.
    #[error(transparent)]
    TimedProjection(fsl_package_read::TimedModelError),
    /// The package holds `node`, a form the package route does not read
    /// yet. No input that leaves the node out is built.
    #[error("the package route does not read the {} form of node {node:?} yet", form.name())]
    Form {
        /// The form.
        form: UnreadModelForm,
        /// The first node of that form, in the package's node order.
        node: CheckedNodeId,
    },
    /// The timed model joins an operation to multiple precondition clauses,
    /// a package form the dense timed reader does not support.
    #[error("the timed model has multiple matching preconditions at {node:?} ({count})")]
    MultipleTimedPreconditions {
        /// The operation anchor whose precondition join was ambiguous.
        node: CheckedNodeId,
        /// Number of matching precondition clauses.
        count: usize,
    },
    /// The timed model joins an operation to multiple postcondition clauses,
    /// a package form the dense timed reader does not support.
    #[error("the timed model has multiple matching postconditions at {node:?} ({count})")]
    MultipleTimedPostconditions {
        /// The operation anchor whose postcondition join was ambiguous.
        node: CheckedNodeId,
        /// Number of matching postcondition clauses.
        count: usize,
    },
    /// The package's declarations could not be read from its nodes and
    /// identity rows.
    #[error("the package's declarations are not readable: {0:?}")]
    World(Box<fsl_package_read::BareSelectionFailure>),
    /// The supplied domain packages the package selects do not re-admit
    /// against its types (FR-106).
    #[error("the selected domain packages do not admit: {0:?}")]
    Model(fsl_semantics::model::observation::AdmissionFailure),
    /// The selected domain packages declare an operation assembly does not
    /// type (FR-120 "Operations").
    #[error("the selected domain packages' operations are not typed: {0:?}")]
    Operations(fsl_semantics::source::AssemblyRefusal),
    /// The package's source-object rows do not describe source packages the
    /// `probabilistic` nodes join to (FSL FR-740 "Source objects"), at the
    /// row's node.
    #[error("the package's source objects are not readable: {0}")]
    SourceModel(Box<fsl_package_read::source_model_read::SourceModelFault>),
    /// The package's `probabilistic` nodes do not read (FSL FR-740).
    #[error("the package's probabilistic nodes are not readable: {0}")]
    ProbabilisticNodes(fsl_package_read::probabilistic_read::ProbabilisticReadFault),
    /// The clause function of a `reward` node does not project: its types or
    /// equality are not readable from the package, or no function is at the
    /// node.
    #[error("the package's reward does not project: {0:?}")]
    Reward(Box<fsl_package_read::BareSelectionFailure>),
    /// The package's random parameters and workloads do not rebuild against
    /// the selected domain packages (FSL FR-740).
    #[error("the package's probabilistic model does not rebuild: {0}")]
    Probabilistic(fsl_semantics::source::PackageProbabilisticRefusal),
}

impl PendingPackageForm {
    /// Recover an original kernel stop so route callers can attach their
    /// execution context's portable stop record.
    pub fn into_stop(self) -> Result<StopRecord, Self> {
        match self {
            Self::Stopped(stop) => Ok(stop),
            Self::Preparation(original) => match *original {
                fsl_package_read::input_preparation::InputPreparationFailure::Stop(stop)
                | fsl_package_read::input_preparation::InputPreparationFailure::Graph(
                    fsl_package_base::wire_id::NativeWireGraphError::Funding(stop),
                )
                | fsl_package_read::input_preparation::InputPreparationFailure::Codec(
                    fsl_package_base::wire_id::WireGraphPreparationError::Stopped(stop),
                )
                | fsl_package_read::input_preparation::InputPreparationFailure::Graph(
                    fsl_package_base::wire_id::NativeWireGraphError::Preparation(
                        fsl_package_base::wire_id::WireGraphPreparationError::Stopped(stop),
                    ),
                ) => package_stop_result(stop).map_err(pending_package_failure),
                other => Err(Self::Preparation(Box::new(other))),
            },
            Self::Model(fsl_semantics::model::observation::AdmissionFailure::Stopped(stop)) => {
                package_stop_result(stop).map_err(pending_package_failure)
            }
            Self::Model(fsl_semantics::model::observation::AdmissionFailure::Recorded(record)) => {
                Ok(record)
            }
            Self::SourceModel(original) => match *original {
                fsl_package_read::source_model_read::SourceModelFault::Stopped(stop) => {
                    package_stop_result(stop).map_err(pending_package_failure)
                }
                other => Err(Self::SourceModel(Box::new(other))),
            },
            Self::World(original) => match original.into_stop() {
                Ok(stop) => package_stop_result(stop).map_err(pending_package_failure),
                Err(original) => Err(Self::World(Box::new(original))),
            },
            Self::Task(original) => match original.into_stop() {
                Ok(stop) => package_stop_result(stop).map_err(pending_package_failure),
                Err(original) => Err(Self::Task(Box::new(original))),
            },
            Self::ProbabilisticNodes(
                fsl_package_read::probabilistic_read::ProbabilisticReadFault::Stopped(stop),
            ) => package_stop_result(stop).map_err(pending_package_failure),
            Self::Probabilistic(fsl_semantics::source::PackageProbabilisticRefusal::Stopped(
                stop,
            )) => package_stop_result(stop).map_err(pending_package_failure),
            Self::Reward(original) => match original.into_stop() {
                Ok(stop) => package_stop_result(stop).map_err(pending_package_failure),
                Err(original) => Err(Self::Reward(Box::new(original))),
            },
            other => Err(other),
        }
    }
}

impl From<fsl_package_read::input_preparation::InputPreparationFailure> for PendingPackageForm {
    fn from(original: fsl_package_read::input_preparation::InputPreparationFailure) -> Self {
        Self::Preparation(Box::new(original))
    }
}

impl From<StopRecord> for PendingPackageForm {
    fn from(stop: StopRecord) -> Self {
        Self::Stopped(stop)
    }
}

impl From<Stop> for PendingPackageForm {
    fn from(stop: Stop) -> Self {
        match crate::simulation::ExpansionFailure::from_stop(stop) {
            crate::simulation::ExpansionFailure::Stopped(record) => Self::Stopped(record),
            crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Self::Allocation { requested_bytes }
            }
            failure @ (crate::simulation::ExpansionFailure::Fault(_)
            | crate::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                Self::Fault(failure.catalog_code())
            }
        }
    }
}

/// Why the package route built no package form of a temporal clause (FR-940).
#[derive(Debug, thiserror::Error)]
pub enum PendingClauseForm {
    /// A caller bound, deadline or cancellation stopped clause reading.
    #[error("clause reading stopped: {0:?}")]
    Stopped(StopRecord),
    /// Native allocation for clause reading failed.
    #[error("clause reading allocation failed for {requested_bytes} bytes")]
    Allocation { requested_bytes: usize },
    /// A non-stop kernel refusal interrupted clause reading.
    #[error("clause reading fault: {0}")]
    Fault(filament_semantic_value::catalog::CatalogCode),
    /// Exact clause-use projection retains its original native or source refusal.
    #[error(transparent)]
    Use(fsl_package_read::BareClauseFormRefusal),
    /// The package clause requires the original bounded reference execution.
    #[error("the package's reference execution is unavailable")]
    ReferenceExecutionUnavailable,
    /// The clause's facts were not read from the package.
    #[error("the package form of the clause was not read: {0:?}")]
    Read(fsl_package_read::BareClauseRefusal),
    /// The facts read do not rebuild the clause.
    #[error("the package form of the clause was not built: {0}")]
    Build(fsl_semantics::source::PackageClauseRefusal),
}

fn package_stop_result(stop: Stop) -> Result<StopRecord, crate::simulation::ExpansionFailure> {
    match crate::simulation::ExpansionFailure::from_stop(stop) {
        crate::simulation::ExpansionFailure::Stopped(record) => Ok(record),
        failure => Err(failure),
    }
}

fn pending_package_failure(failure: crate::simulation::ExpansionFailure) -> PendingPackageForm {
    match failure {
        crate::simulation::ExpansionFailure::Stopped(record) => PendingPackageForm::Stopped(record),
        crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
            PendingPackageForm::Allocation { requested_bytes }
        }
        failure @ (crate::simulation::ExpansionFailure::Fault(_)
        | crate::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
            PendingPackageForm::Fault(failure.catalog_code())
        }
    }
}

fn pending_clause_failure(failure: crate::simulation::ExpansionFailure) -> PendingClauseForm {
    match failure {
        crate::simulation::ExpansionFailure::Stopped(record) => PendingClauseForm::Stopped(record),
        crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
            PendingClauseForm::Allocation { requested_bytes }
        }
        failure @ (crate::simulation::ExpansionFailure::Fault(_)
        | crate::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
            PendingClauseForm::Fault(failure.catalog_code())
        }
    }
}

impl From<StopRecord> for PendingClauseForm {
    fn from(stop: StopRecord) -> Self {
        Self::Stopped(stop)
    }
}

impl From<Stop> for PendingClauseForm {
    fn from(stop: Stop) -> Self {
        match crate::simulation::ExpansionFailure::from_stop(stop) {
            crate::simulation::ExpansionFailure::Stopped(record) => Self::Stopped(record),
            crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Self::Allocation { requested_bytes }
            }
            failure @ (crate::simulation::ExpansionFailure::Fault(_)
            | crate::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                Self::Fault(failure.catalog_code())
            }
        }
    }
}

impl From<fsl_package_read::BareClauseRefusal> for PendingClauseForm {
    #[implements("FR-940-AC-82")]
    fn from(error: fsl_package_read::BareClauseRefusal) -> Self {
        Self::Read(error)
    }
}

impl PendingClauseForm {
    /// Take the original caller stop while preserving semantic clause
    /// refusals.
    pub fn into_stop(self) -> Result<StopRecord, Self> {
        match self {
            Self::Stopped(stop) => Ok(stop),
            Self::Read(fsl_package_read::BareClauseRefusal::Stopped(stop)) => {
                package_stop_result(stop).map_err(pending_clause_failure)
            }
            Self::Read(fsl_package_read::BareClauseRefusal::Selection(original)) => {
                match original.into_stop() {
                    Ok(stop) => package_stop_result(stop).map_err(pending_clause_failure),
                    Err(original) => Err(Self::Read(
                        fsl_package_read::BareClauseRefusal::Selection(original),
                    )),
                }
            }
            Self::Build(fsl_semantics::source::PackageClauseRefusal::Domains(
                fsl_semantics::family::ClassifyFailure::Stopped(stop),
            )) => package_stop_result(stop).map_err(pending_clause_failure),
            Self::Build(fsl_semantics::source::PackageClauseRefusal::Stopped(stop)) => {
                package_stop_result(stop).map_err(pending_clause_failure)
            }
            other => Err(other),
        }
    }

    /// The fact the clause carries that its package form does not read yet,
    /// with the node that carries it, when that is why no form was built
    /// (FR-940): a fairness set, an interval, an aggregate atom, a shared
    /// formula node, a profile other than the infinite-trace one or a
    /// capture.
    pub fn pending_fact(&self) -> Option<(&'static str, &filament_contract_model::CheckedNodeId)> {
        match self {
            Self::Read(fsl_package_read::BareClauseRefusal::Pending { fact, node }) => {
                Some((fact, node))
            }
            Self::Read(
                fsl_package_read::BareClauseRefusal::Selection(_)
                | fsl_package_read::BareClauseRefusal::Stopped(_),
            )
            | Self::Build(_)
            | Self::Use(_)
            | Self::Stopped(_)
            | Self::Allocation { .. }
            | Self::Fault(_)
            | Self::ReferenceExecutionUnavailable => None,
        }
    }
}

/// What the package route reads to rebuild a package's probabilistic model: the
/// declarations, the selected domain packages' model and operations, and the
/// model itself.
struct ProbabilisticParts<'p> {
    world: fsl_package_read::BareWorld,
    model: StateModel,
    model_selections: Vec<DomainPackageRef>,
    source_packages: Vec<DomainPackage>,
    operations: OperationTable,
    probabilistic: SourceProbabilisticModel,
    nodes: fsl_semantics::source::PackageProbabilistic,
    unavailable_sources: UnavailableSourceModels<'p>,
    unit_names: std::collections::BTreeMap<String, filament_exact::UnitId>,
    clock_declarations:
        Option<fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable>,
}

struct ProbabilisticPackageInputs<'p, 'i> {
    package: &'p BarePackage<'p>,
    packages: &'i fsl_semantics::model::intake::ModelPackageInput,
}

impl<'p> ProbabilisticParts<'p> {
    /// With `source_objects`, the unit's own object types are declared in the
    /// type environment and their rebuilt source packages are selected beside
    /// the domain packages (FSL FR-740 "Source objects").
    #[implements(
        "FR-940-AC-61",
        "FR-1044-AC-16",
        "FR-106-AC-72",
        "FR-940-AC-67",
        "FR-940-AC-77"
    )]
    fn read(
        inputs: ProbabilisticPackageInputs<'p, '_>,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        source_objects: bool,
        retain_unavailable_sources: bool,
        owner: &InputBudget<'_>,
        keys: Option<&fsl_package_base::wire_id::WireGraph>,
    ) -> Result<Self, PendingPackageForm> {
        let ProbabilisticPackageInputs { package, packages } = inputs;
        let (bounds, storage) = match owner {
            InputBudget::Bounded(bounds, storage) => (*bounds, *storage),
        };
        let mut world = if source_objects {
            package.world_with_source_objects(bounds, storage)
        } else {
            package.world(bounds, storage)
        }
        .map_err(|original| PendingPackageForm::World(Box::new(original)))?;
        let model_selections =
            fsl_package_read::analysis_view::AnalysisView::model_selections(package);
        let (source, unavailable_sources) = UnavailableSourceModels::read_bounded(
            package,
            source_objects,
            retain_unavailable_sources,
            bounds,
            storage,
            keys,
        )?;
        let mut selections = model_selections.clone();
        selections.extend(
            source
                .packages
                .iter()
                .map(|source| source.model_selection.clone()),
        );
        let clock_table = clock_table_of(package.clock_declaration_table(bounds, storage))?;
        let model_inputs = ModelSelections::new(&selections, &source.packages);
        let model_inputs = match clock_table.as_ref() {
            Some(table) => model_inputs.with_clock_declaration_table(table),
            None => model_inputs,
        };
        let mut model = StateModel::prepare_normalized_models(
            model_inputs,
            packages,
            normalization,
            bounds,
            storage,
        )
        .and_then(|owners| {
            let types = world
                .types()
                .checked_copy(bounds, storage)
                .map_err(AdmissionFailure::from)?;
            fsl_package_read::bare::state_model_with_population_domains(
                model_inputs,
                types,
                &owners,
            )
        })
        .map_err(PendingPackageForm::Model)?;
        let declared = package
            .supply()
            .and_then(|supply| supply.equality)
            .map_or(&[][..], |equality| equality.source_units());
        let units = world.types().units();
        let unit_names = units
            .ids()
            .filter(|id| declared.iter().any(|row| row.unit_id == *id))
            .filter_map(|id| {
                let filament_semantic_value::quantity::QuantityUnit::Declared(unit) =
                    units.get(id.clone())?
                else {
                    return None;
                };
                match units
                    .nominal_node(&unit.key())?
                    .declaration
                    .qualified_declaration
                    .as_slice()
                {
                    [name] => Some((name.clone(), id)),
                    _ => None,
                }
            })
            .collect();
        let operations = world
            .read_state_object_types_bounded(&mut model, &unit_names, bounds, storage)
            .map_err(|failure| match failure {
                fsl_package_read::BareStateObjectFailure::Native(failure) => {
                    PendingPackageForm::World(Box::new(
                        fsl_package_read::BareSelectionFailure::NativeJoin(Box::new(failure)),
                    ))
                }
                fsl_package_read::BareStateObjectFailure::Stopped(stop) => stop.into(),
                fsl_package_read::BareStateObjectFailure::Admission(failure) => {
                    PendingPackageForm::Model(failure)
                }
                fsl_package_read::BareStateObjectFailure::Assembly(refusal) => {
                    PendingPackageForm::Operations(refusal)
                }
            })?;
        let mut nodes = package
            .probabilistic(bounds, storage)
            .map_err(PendingPackageForm::ProbabilisticNodes)?;
        if let Some(unread) = source.unread_named(&nodes) {
            return Err(PendingPackageForm::SourceModel(Box::new(
                fsl_package_read::source_model_read::SourceModelFault::UnreadParameter {
                    operation: format!("{}::{}", unread.object, unread.operation),
                    parameter: unread.parameter.clone(),
                    node: unread.node.clone(),
                },
            )));
        }
        unavailable_sources.retain_available_bounded(&mut nodes, bounds, storage)?;
        let (probabilistic, _) =
            package_probabilistic_model(&model, &operations, &nodes, Vec::new(), bounds, storage)
                .map_err(PendingPackageForm::Probabilistic)?;
        Ok(Self {
            world,
            model,
            model_selections: selections,
            source_packages: source.packages,
            operations,
            probabilistic,
            nodes,
            unavailable_sources,
            unit_names,
            clock_declarations: clock_table,
        })
    }
}

/// A copy of a time source kind, its tick period copied under `bounds`.
fn copy_time_source(
    source: &filament_checked::model::temporal::TimeSourceKind,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_checked::model::temporal::TimeSourceKind, crate::simulation::ExpansionFailure>
{
    use filament_checked::model::temporal::TimeSourceKind;
    Ok(match source {
        TimeSourceKind::Dense => TimeSourceKind::Dense,
        TimeSourceKind::Tick { operation, period } => TimeSourceKind::Tick {
            operation: operation.clone(),
            period: period
                .checked_copy(bounds, storage)
                .map_err(crate::simulation::ExpansionFailure::from_stop)?,
        },
    })
}

/// The package's clock declaration table, or `None` when the package does not
/// represent one (`missing-type-representation`). Every other refusal or fault
/// is the real cause and propagates unchanged.
#[implements("FR-106-AC-72")]
fn clock_table_of(
    table: Result<
        fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
        fsl_semantics::model::observation::AdmissionFailure,
    >,
) -> Result<
    Option<fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable>,
    PendingPackageForm,
> {
    match table {
        Ok(table) => Ok(Some(table)),
        Err(fsl_semantics::model::observation::AdmissionFailure::Refused(record))
            if record.catalog.code() == "unknown_required_feature"
                && record.catalog.cause() == "unsupported-feature"
                && record.fields.get("reason").map(String::as_str)
                    == Some("missing-type-representation") =>
        {
            Ok(None)
        }
        Err(failure) => Err(PendingPackageForm::Model(failure)),
    }
}

#[cfg(test)]
mod clock_table_tests {
    use super::*;
    use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};

    fn refused(code: &'static str, cause: &'static str, reason: Option<&str>) -> AdmissionFailure {
        AdmissionFailure::Refused(Box::new(AdmissionRecord {
            catalog: filament_semantic_value::catalog::CatalogCode::new(code, cause),
            fields: reason
                .map(|reason| ("reason", reason.to_owned()))
                .into_iter()
                .collect(),
            path: Vec::new(),
            kernel: None,
        }))
    }

    /// FR-106-AC-72: only the unmet type representation means "no table"; a
    /// conflicting declaration or a fault reaches the caller with its cause.
    #[ix_trace_rs::trace("FR-106-AC-72")]
    #[test]
    fn only_the_missing_representation_is_no_clock_table() {
        assert!(matches!(
            clock_table_of(Err(refused(
                "unknown_required_feature",
                "unsupported-feature",
                Some("missing-type-representation")
            ))),
            Ok(None)
        ));
        let conflicting = refused("conflicting_declaration", "duplicate-declaration", None);
        assert!(matches!(
            clock_table_of(Err(conflicting)),
            Err(PendingPackageForm::Model(AdmissionFailure::Refused(record)))
                if record.catalog.code() == "conflicting_declaration"
        ));
        let other_unsupported = refused(
            "unknown_required_feature",
            "unsupported-feature",
            Some("clock-owner-population-authority"),
        );
        assert!(matches!(
            clock_table_of(Err(other_unsupported)),
            Err(PendingPackageForm::Model(AdmissionFailure::Refused(_)))
        ));
        let fault = AdmissionFailure::Fault(InternalFault::new("clock-table", "fault"));
        assert!(matches!(
            clock_table_of(Err(fault)),
            Err(PendingPackageForm::Model(AdmissionFailure::Fault(_)))
        ));
    }
}

/// The rewards of a package's `reward` nodes, each projected once, in the
/// order of [`CheckedProbabilisticModel::read_rewards`] (FR-187).
pub struct PackageRewards {
    world: fsl_package_read::BareWorld,
    projected: Vec<crate::value::ProjectedReward>,
}

impl PackageRewards {
    fn of(
        package: &BarePackage<'_>,
        world: fsl_package_read::BareWorld,
        model: &SourceProbabilisticModel,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, PendingPackageForm> {
        let projected = model
            .read_rewards()
            .iter()
            .map(|reward| {
                crate::value::ProjectedReward::of(package, reward, bounds, storage)
                    .map_err(|original| PendingPackageForm::Reward(Box::new(original)))
            })
            .collect::<Result<_, _>>()?;
        Ok(Self { world, projected })
    }

    /// How many rewards are projected.
    pub(crate) fn len(&self) -> usize {
        self.projected.len()
    }

    /// The projection of the reward at `index` of the model's read rewards.
    pub(crate) fn reward(&self, index: usize) -> Option<&crate::value::ProjectedReward> {
        self.projected.get(index)
    }

    /// The package's declarations the rewards evaluate against.
    pub(crate) fn world(&self) -> &fsl_package_read::BareWorld {
        &self.world
    }
}

/// Borrowed original task premises selected under the invocation's preparation budget.
pub type TaskProductSelection<'a> = (
    &'a filament_checked::model::task::CheckedTaskSets,
    &'a filament_checked::model::task::CheckedScheduleClaim,
    &'a filament_checked::model::task::CheckedTaskSet,
    &'a filament_checked::model::task::CheckedRelease,
);

/// Inputs for one package route that admits refinements before publishing the model.
struct TraceInputRequest<'package, 'request> {
    #[cfg(test)]
    dense_observer: Option<&'request mut dense_limits_tests::Observer<'request>>,
    package: &'package BarePackage<'package>,
    packages: &'request fsl_semantics::model::intake::ModelPackageInput,
    normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
    timed_trace: bool,
    source_objects: bool,
    retain_unavailable_sources: bool,
    owner: InputBudget<'request>,
    refinements: Option<&'request [fsl_package_read::refinement_view::RefinementView<'package>]>,
    selected_tasks: Option<&'request [(&'request CheckedNodeId, u64)]>,
    held_keys: Option<&'package fsl_package_base::wire_id::WireGraph>,
    ordinary_item_scope: bool,
}

enum InputBudget<'a> {
    Bounded(&'a Bounds, &'a StorageBudget),
}

/// The reader protocol parameters retained per value world: the world's
/// index, the occurrence they were read for, and the parameters.
type ValueParameterFacts = Vec<(
    usize,
    OccurrenceKey,
    std::sync::Arc<[fsl_package_read::reader_protocol_projection::ReaderProtocolParameter]>,
)>;

/// A temporal clause's encoded reference literals by effective id, and the
/// literal keys they cover.
pub(crate) type TemporalReferenceLiterals = (
    Vec<(EffectiveId, Vec<u8>)>,
    BTreeSet<super::reference_bindings::ReferenceLiteralKey>,
);

/// The package route's model-check input, built once from a
/// [`BarePackage`]'s admitted nodes (FR-940): it owns the tables it read and
/// lends them as a [`ModelCheckInput`].
pub struct PackageModelInput<'p> {
    package: &'p BarePackage<'p>,
    imported_clauses: Vec<fsl_package_read::BareImportedOperationClause>,
    world: std::sync::Arc<fsl_package_read::BareWorld>,
    value_worlds: std::sync::Mutex<Vec<std::sync::Arc<fsl_package_read::BareWorld>>>,
    value_parameters: std::sync::Mutex<ValueParameterFacts>,
    pub(in crate::simulation::model) model_test_preparation:
        std::sync::Mutex<super::model_based_test::preparation::PreparationCache>,
    model: StateModel,
    model_selections: Vec<DomainPackageRef>,
    /// The packages of the source selections among them, which no caller supplies.
    source_packages: Vec<DomainPackage>,
    operations: OperationTable,
    source_probabilistic: SourceProbabilisticModel,
    probability_facts: fsl_semantics::source::ProbabilisticModelFacts,
    rewards: PackageRewards,
    terminals: Vec<fsl_package_read::BareTerminal>,
    state_clauses: Vec<StateClauseEntry>,
    timed_models: Vec<CheckedTimedModel>,
    clock_size_places: Vec<NodeKey>,
    timed_keys: std::borrow::Cow<'p, fsl_package_base::wire_id::WireGraph>,
    dependency_keys: std::sync::Mutex<Vec<(usize, fsl_package_base::wire_id::WireGraph)>>,
    task_sets: Vec<filament_checked::model::task::CheckedTaskSets>,
    task_input_identities: Vec<(&'p CheckedNodeId, u64)>,
    task_input_refusals: Vec<((&'p CheckedNodeId, u64), fsl_package_read::TaskInputRefusal)>,
    unavailable_sources: UnavailableSourceModels<'p>,
    time_sources: Vec<CheckedTimeSourceRef>,
    /// The package's original clock declaration table, when it reads one.
    clock_declarations:
        Option<fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable>,
    reference_budget: Option<ReferenceBudget>,
    original_reference_budget: Option<ReferenceBudget>,
    reference_rebound: bool,
    /// The expansions the claims of one package run keep for each other.
    claim_expansions: Option<super::claim_expansions::ClaimExpansions<'p>>,
}

impl<'p> PackageModelInput<'p> {
    /// Prepare an original declaration key through the retained canonical graph.
    ///
    /// # Errors
    /// Retains the original caller stop and native structural codec failure.
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    #[implements("FR-752-AC-26")]
    #[implements("FR-1051-AC-43")]
    pub fn prepare_node_key(
        &self,
        declaring: &BarePackage<'_>,
        declaration: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<NodeKey, PendingPackageForm> {
        if !std::ptr::eq(declaring, self.package) {
            if !self.original_binding_valid() {
                return Err(PendingPackageForm::InvalidBinding);
            }
            return self.prepare_dependency_node_key(declaring, declaration, bounds, storage);
        }
        if self.reference_budget.is_some() && !self.original_binding_valid() {
            return Err(PendingPackageForm::InvalidBinding);
        }
        let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
            bounds,
            storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        self.prepare_local_node_key(declaration, &mut preparation)
            .map_err(PendingPackageForm::from)
    }

    /// Resolve an admitted local node under the caller's borrowed preparation
    /// context, returning a native stop without allocating a model refusal.
    pub fn prepare_local_node_key(
        &self,
        declaration: &CheckedNodeId,
        preparation: &mut fsl_package_read::input_preparation::InputPreparation<'_>,
    ) -> Result<NodeKey, fsl_package_read::input_preparation::InputPreparationFailure> {
        self.timed_keys
            .try_key_native(declaration, preparation)
            .map_err(fsl_package_read::input_preparation::InputPreparationFailure::from)
    }

    /// Read a probability form with the retained projection and original context.
    ///
    /// # Errors
    /// Retains original selection, pending fact, native allowance and cancellation.
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub fn probability_claim_form(
        &self,
        claim: &OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        fsl_semantics::source::PackageProbabilityClaimForm,
        fsl_package_read::ProbabilityReadFailure,
    > {
        Self::with_probability_preparation(bounds, storage, |preparation| {
            self.package.probability_claim_form(
                claim,
                self.unavailable_sources.timed_model_nodes(),
                &self.timed_keys,
                preparation,
            )
        })
    }

    /// Classify package policy on the original input without rebuilding a form.
    ///
    /// # Errors
    /// Preserves the original native stop, authenticated selection and policy.
    #[implements("FR-254-AC-16", "FR-254-AC-17", "FR-940-AC-67")]
    pub fn probability_claim_policy(
        &self,
        claim: &OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), fsl_package_read::ProbabilityReadFailure> {
        Self::with_probability_preparation(bounds, storage, |preparation| {
            self.package.probability_claim_policy(
                claim,
                self.unavailable_sources.timed_model_nodes(),
                &self.timed_keys,
                preparation,
            )
        })
    }

    #[implements("FR-940-AC-67")]
    fn with_probability_preparation<R>(
        bounds: &Bounds,
        storage: &StorageBudget,
        read: impl FnOnce(
            &mut fsl_package_read::input_preparation::InputPreparation<'_>,
        ) -> Result<R, fsl_package_read::ProbabilityReadFailure>,
    ) -> Result<R, fsl_package_read::ProbabilityReadFailure> {
        let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
            bounds,
            storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        read(&mut preparation)
    }

    /// The exact consuming occurrences whose admitted native task conversion refused.
    pub fn task_input_refusals(
        &self,
    ) -> &[((&CheckedNodeId, u64), fsl_package_read::TaskInputRefusal)] {
        &self.task_input_refusals
    }

    /// Whether this exact task occurrence already carries its original source fault.
    #[implements("FR-940-AC-76", "FR-940-AC-77", "FR-940-AC-67")]
    pub fn task_source_unavailable(
        &self,
        declaration: &CheckedNodeId,
        ordinal: u64,
        preparation: &mut fsl_package_read::input_preparation::InputPreparation<'_>,
    ) -> Result<bool, PendingPackageForm> {
        self.unavailable_sources
            .task_refusal(declaration, ordinal, preparation)
            .map(|fault| fault.is_some())
            .map_err(PendingPackageForm::from)
    }

    /// Carry the original invocation's resources into package runtimes.
    #[must_use]
    #[implements("FR-752-AC-26")]
    pub fn with_reference_budget(
        mut self,
        budget: std::sync::Arc<ReferenceExecution>,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Self {
        let binding = (budget, identity);
        match &self.original_reference_budget {
            None => self.original_reference_budget = Some(binding.clone()),
            Some(original)
                if std::sync::Arc::ptr_eq(&original.0, &binding.0) && original.1 == binding.1 => {}
            Some(_) => self.reference_rebound = true,
        }
        self.reference_budget = Some(binding);
        self
    }

    /// Let every input read from this owner share the expansions of a package
    /// run over `packages` and `snapshots`: see
    /// [`super::ModelSystem::sharing_expansions`].
    #[must_use]
    #[implements("FR-126-AC-36")]
    pub fn with_claim_expansions(
        mut self,
        packages: &'p fsl_semantics::model::intake::ModelPackageInput,
        snapshots: &'p fsl_semantics::model::observation::DocumentProvision,
    ) -> Self {
        self.claim_expansions = Some(super::claim_expansions::ClaimExpansions::new(
            packages, snapshots,
        ));
        self
    }

    #[implements("FR-752-AC-26")]
    pub(in crate::simulation::model) fn original_binding_valid(&self) -> bool {
        !self.reference_rebound
            && self
                .original_reference_budget
                .as_ref()
                .zip(self.reference_budget.as_ref())
                .is_some_and(|(original, actual)| {
                    std::sync::Arc::ptr_eq(&original.0, &actual.0) && original.1 == actual.1
                })
    }

    /// Borrow the actual preparation allowance after checking its original binding.
    pub fn original_preparation_budget(&self) -> Option<&ReferenceBudget> {
        self.reference_budget
            .as_ref()
            .filter(|_| self.original_binding_valid())
    }

    /// Borrow the world constructed by this input's original admission.
    /// No declaration, type environment or budget is rebuilt for mapping rows.
    pub fn refinement_world(&self) -> &fsl_package_read::BareWorld {
        &self.world
    }

    /// Retain the original immutable package world as the model's real type
    /// environment owner.
    #[implements("FR-533-AC-6")]
    pub fn refinement_world_owner(&self) -> &std::sync::Arc<fsl_package_read::BareWorld> {
        &self.world
    }

    /// Borrow the normalized model retained by the original input admission.
    pub fn refinement_model(&self) -> &StateModel {
        &self.model
    }

    /// The package route's input over `package`, whose supply was attached
    /// (FR-517 handoff identity rows, FR-531), with the domain package
    /// documents `packages` bound to its model selections (FR-850
    /// "Admission"). Its operation table is the one S3's assembly declares for
    /// those packages (through `fsl-package`), so a
    /// step applies the operations and effects the source route applies.
    ///
    /// Its random parameters and workloads are the ones the package's
    /// `probabilistic` nodes carry, rebuilt as S3 records them against the
    /// selected domain packages (FSL FR-740), and its rewards are the ones
    /// its `reward` nodes carry, evaluated through their clause functions. It
    /// Source-object fields, populations and operation effects come from their
    /// authenticated carried rows. Task premises and probability claims are
    /// projected from their admitted owning declarations. A time source with a source-owned
    /// base Time dimension, a non-affine unit whose source-owned conversion
    /// chain resolves to that dimension is read with its clock-place table,
    /// tick operation, admitted guards, resets, invariants and urgencies.
    /// Unsupported predicate or collection-selector forms retain a typed refusal.
    ///
    /// # Errors
    ///
    /// [`PendingPackageForm::Form`] at the first node, in the package's node
    /// order, of a form the package route does not read yet;
    /// [`PendingPackageForm::World`] when the declarations are not readable
    /// from the nodes and identity rows;
    /// [`PendingPackageForm::Model`] when the supplied packages do not re-admit
    /// against the package's types; [`PendingPackageForm::Operations`] when
    /// their operations are not typed. Unit names are reconstructed from
    /// authenticated source-unit witness rows and admitted nominal declarations
    /// with single-segment names. Units outside that reconstruction are not
    /// supplied by this bridge; an operation that cannot be typed still refuses
    /// rather than being left out.
    #[implements("FR-1044-AC-16", "FR-1051-AC-43")]
    pub fn of_bounded(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_trace_input_for_refinements(TraceInputRequest {
            #[cfg(test)]
            dense_observer: None,
            package,
            packages,
            normalization,
            timed_trace: false,
            source_objects: false,
            retain_unavailable_sources: false,
            owner: InputBudget::Bounded(bounds, storage),
            refinements: None,
            selected_tasks: None,
            held_keys: None,
            ordinary_item_scope: false,
        })
    }

    /// Reconstruct the package model under the caller's execution and storage
    /// owners, and require checked state-machine and process object attributes.
    pub fn of_state_objects_bounded(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_bounded(package, packages, normalization, bounds, storage)?
            .with_model_object_attributes()
    }

    #[implements("FR-940-AC-66", "FR-940-AC-67")]
    fn with_model_object_attributes(self) -> Result<Self, PendingPackageForm> {
        self.world
            .require_model_object_attributes(&self.model)
            .map_err(|failure| match failure {
                fsl_package_read::BareStateObjectFailure::Admission(failure) => {
                    PendingPackageForm::Model(failure)
                }
                fsl_package_read::BareStateObjectFailure::Assembly(refusal) => {
                    PendingPackageForm::Operations(refusal)
                }
                fsl_package_read::BareStateObjectFailure::Native(failure) => {
                    PendingPackageForm::World(Box::new(
                        fsl_package_read::BareSelectionFailure::NativeJoin(Box::new(failure)),
                    ))
                }
                fsl_package_read::BareStateObjectFailure::Stopped(stop) => stop.into(),
            })?;
        Ok(self)
    }

    /// Prepare shared item inputs while retaining unavailable optional source
    /// models for their own consuming-item settlements. Each available model
    /// is normalized once under the bounds and storage owner of the invocation.
    ///
    /// # Errors
    /// As [`Self::of_bounded`]; unavailable optional source-model facts instead remain
    /// accessible through [`Self::source_model_refusal_for_occurrence`].
    #[implements("FR-940-AC-77", "FR-940-AC-67", "FR-940-AC-76")]
    pub fn of_item_inputs_cancellable(
        package: &'p BarePackage<'p>,
        refinements: Option<&[fsl_package_read::refinement_view::RefinementView<'p>]>,
        selected_tasks: &[(&CheckedNodeId, u64)],
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, PendingPackageForm> {
        Self::item_inputs_with_keys(
            package,
            refinements,
            selected_tasks,
            packages,
            normalization,
            bounds,
            storage,
            None,
            true,
        )
    }

    /// Prepare ordinary siblings using the exact graph already funded by the
    /// invocation's hybrid selection, when it has one. Whole-package
    /// observations still require the complete package input form.
    #[doc(hidden)]
    #[allow(
        clippy::too_many_arguments,
        reason = "The shared constructor receives the original item and graph owners."
    )]
    pub fn of_item_inputs_with_hybrid_graph(
        package: &'p BarePackage<'p>,
        refinements: Option<&[fsl_package_read::refinement_view::RefinementView<'p>]>,
        selected_tasks: &[(&CheckedNodeId, u64)],
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
        hybrid: &'p fsl_package_read::PackageHybridReader<'_>,
        whole_package_observation: bool,
    ) -> Result<Self, PendingPackageForm> {
        Self::item_inputs_with_keys(
            package,
            refinements,
            selected_tasks,
            packages,
            normalization,
            bounds,
            storage,
            hybrid.wire_for(package),
            !whole_package_observation,
        )
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "The shared constructor receives the original item and graph owners."
    )]
    fn item_inputs_with_keys(
        package: &'p BarePackage<'p>,
        refinements: Option<&[fsl_package_read::refinement_view::RefinementView<'p>]>,
        selected_tasks: &[(&CheckedNodeId, u64)],
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
        held_keys: Option<&'p fsl_package_base::wire_id::WireGraph>,
        ordinary_item_scope: bool,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_trace_input_for_refinements(TraceInputRequest {
            #[cfg(test)]
            dense_observer: None,
            package,
            packages,
            normalization,
            timed_trace: false,
            source_objects: false,
            retain_unavailable_sources: true,
            owner: InputBudget::Bounded(bounds, storage),
            refinements,
            selected_tasks: Some(selected_tasks),
            held_keys,
            ordinary_item_scope,
        })?
        .with_model_object_attributes()
    }

    /// Build the existing model input for selected admitted protocol refinements.
    /// Only their authenticated, redundant Boolean transition rows may join
    /// the original model-operation clauses; ordinary intake remains strict.
    #[implements("FR-630-AC-13", "FR-940-AC-39")]
    pub fn of_protocol_refinements_cancellable(
        package: &'p BarePackage<'p>,
        refinements: &[fsl_package_read::refinement_view::RefinementView<'p>],
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, PendingPackageForm> {
        let input = Self::of_trace_input_for_refinements(TraceInputRequest {
            #[cfg(test)]
            dense_observer: None,
            package,
            packages,
            normalization,
            timed_trace: false,
            source_objects: false,
            retain_unavailable_sources: false,
            owner: InputBudget::Bounded(bounds, storage),
            refinements: Some(refinements),
            selected_tasks: None,
            held_keys: None,
            ordinary_item_scope: false,
        })?;
        input.with_model_object_attributes()
    }

    /// Build a probabilistic model-check input over source-object rows and
    /// their uniquely joined FR-496 operation effects.
    ///
    /// # Errors
    /// The same typed package-form errors as [`Self::of_bounded`], including a named
    /// source-model refusal when an operation has no unique effect row.
    #[implements("FR-940-AC-39")]
    pub fn of_source_objects(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_trace_input(
            package,
            packages,
            normalization,
            false,
            true,
            bounds,
            storage,
        )
    }

    /// Build the model world for supplied timed observations, without simulating time.
    /// Timed roots remain read through their admitted model-time joins by trace authentication.
    ///
    /// # Errors
    ///
    /// Refuses the same unsupported forms as [`Self::of_bounded`], except timed model roots.
    pub fn of_timed_trace(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_trace_input(
            package,
            packages,
            normalization,
            true,
            false,
            bounds,
            storage,
        )
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-1044-AC-16", "FR-106-AC-72")]
    fn of_trace_input(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        timed_trace: bool,
        source_objects: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_trace_input_for_refinements(TraceInputRequest {
            #[cfg(test)]
            dense_observer: None,
            package,
            packages,
            normalization,
            timed_trace,
            source_objects,
            retain_unavailable_sources: false,
            owner: InputBudget::Bounded(bounds, storage),
            refinements: None,
            selected_tasks: None,
            held_keys: None,
            ordinary_item_scope: false,
        })
    }

    #[implements("FR-630-AC-13", "FR-940-AC-39", "FR-940-AC-76", "FR-940-AC-67")]
    #[implements("FR-940-AC-77")]
    #[implements("FR-940-AC-80", "FR-940-AC-85")]
    fn of_trace_input_for_refinements(
        request: TraceInputRequest<'p, '_>,
    ) -> Result<Self, PendingPackageForm> {
        let TraceInputRequest {
            #[cfg(test)]
            dense_observer,
            package,
            packages,
            normalization,
            timed_trace,
            mut source_objects,
            retain_unavailable_sources,
            owner,
            refinements,
            selected_tasks,
            held_keys,
            ordinary_item_scope,
        } = request;
        let (bounds, storage) = match &owner {
            InputBudget::Bounded(bounds, storage) => (*bounds, *storage),
        };
        source_objects |= package
            .supply()
            .is_some_and(|supply| !supply.identities.source_objects().is_empty());
        // Timed nodes are validated in full below before a simulation input
        // is published. Supplied trace stamps keep their existing route.
        let unread = if let Some(refinements) = refinements {
            package
                .first_unread_protocol_refinement_form_bounded(
                    refinements,
                    None,
                    bounds,
                    storage,
                    ordinary_item_scope,
                )
                .map_err(imported::package_form)?
        } else if ordinary_item_scope {
            package.first_unread_item_observation_form(source_objects)
        } else if source_objects {
            package.first_unread_source_object_form()
        } else {
            package.first_unread_timed_trace_form()
        };
        if let Some((form, node)) = unread {
            return Err(PendingPackageForm::Form {
                form,
                node: node.clone(),
            });
        }
        let timed_keys = match held_keys {
            Some(keys) => std::borrow::Cow::Borrowed(keys),
            None => {
                std::borrow::Cow::Owned(package_preparation::timed_keys(package, bounds, storage)?)
            }
        };
        let ProbabilisticParts {
            mut world,
            mut model,
            model_selections,
            source_packages,
            operations,
            probabilistic: _,
            nodes: probabilistic_nodes,
            mut unavailable_sources,
            unit_names,
            clock_declarations,
        } = ProbabilisticParts::read(
            ProbabilisticPackageInputs { package, packages },
            normalization,
            source_objects,
            retain_unavailable_sources,
            &owner,
            Some(&timed_keys),
        )?;
        if let Some(refinements) = refinements {
            if let Some((form, node)) = package
                .first_unread_protocol_refinement_form_bounded(
                    refinements,
                    Some((&model, &world, &timed_keys)),
                    bounds,
                    storage,
                    ordinary_item_scope,
                )
                .map_err(imported::package_form)?
            {
                return Err(PendingPackageForm::Form {
                    form,
                    node: node.clone(),
                });
            }
        }
        {
            let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
                bounds,
                storage,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "timed-model-input",
                },
            );
            unavailable_sources
                .prepare_timed_models(&mut preparation)
                .map_err(|error| match error {
                    fsl_package_read::TimedModelReadFailure::Shape(original) => {
                        PendingPackageForm::TimedProjection(original)
                    }
                    fsl_package_read::TimedModelReadFailure::Stopped(original) => {
                        PendingPackageForm::Preparation(Box::new(original.into()))
                    }
                    fsl_package_read::TimedModelReadFailure::Preparation(original) => {
                        PendingPackageForm::Preparation(Box::new(original))
                    }
                })?;
            preparation
                .reserve_bytes(0)
                .map_err(fsl_package_read::input_preparation::InputPreparationFailure::from)?;
        }
        let claim_forms = package_preparation::probability_claim_forms(
            package,
            unavailable_sources.timed_model_nodes(),
            &timed_keys,
            bounds,
            storage,
        )?;
        let (source_probabilistic, probability_facts) = package_probabilistic_model(
            &model,
            &operations,
            &probabilistic_nodes,
            claim_forms,
            bounds,
            storage,
        )
        .map_err(PendingPackageForm::Probabilistic)?;
        let (timed_models, time_sources, clock_size_places) = if timed_trace {
            (Vec::new(), Vec::new(), Vec::new())
        } else {
            let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
                bounds,
                storage,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "timed-model-input",
                },
            );
            unavailable_sources
                .direct_dense_tables(&model, &operations, &timed_keys, &mut preparation)
                .map_err(pending_timed_model)
                .map(|(tables, sources, clock_size_places)| {
                    (
                        tables.into_iter().map(|(model, _facts)| model).collect(),
                        sources,
                        clock_size_places,
                    )
                })?
        };
        #[cfg(test)]
        match &owner {
            InputBudget::Bounded(bounds, storage) => dense_data::restore(
                &mut world,
                &mut model,
                &time_sources,
                &unit_names,
                bounds,
                storage,
                dense_observer,
            )?,
        }
        #[cfg(not(test))]
        dense_data::restore_bounded(
            &mut world,
            &mut model,
            &time_sources,
            &unit_names,
            bounds,
            storage,
        )?;
        let time_sources = time_sources
            .iter()
            .map(|source| {
                source
                    .checked_ref(bounds, storage)
                    .map_err(crate::simulation::ExpansionFailure::from_stop)
                    .map_err(pending_package_failure)
            })
            .collect::<Result<Vec<_>, PendingPackageForm>>()?;
        let rewards = PackageRewards::of(
            package,
            world.clone(),
            &source_probabilistic,
            bounds,
            storage,
        )?;
        let retain_task_input_refusals = selected_tasks.is_some();
        let all_tasks;
        let selected_tasks = if let Some(selected) = selected_tasks {
            selected
        } else {
            let mut context = fsl_package_read::input_preparation::InputPreparation::new(
                bounds,
                storage,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "task-product-selection",
                },
            );
            let mut selected = Vec::new();
            for claim in package.package().schedulability_claims() {
                context
                    .poll()
                    .map_err(fsl_package_read::input_preparation::InputPreparationFailure::from)?;
                if unavailable_sources
                    .task_refusal(
                        claim.declaration(),
                        claim.occurrence().ordinal,
                        &mut context,
                    )?
                    .is_none()
                {
                    context.reserve_bytes(0).map_err(
                        fsl_package_read::input_preparation::InputPreparationFailure::from,
                    )?;
                    selected.push((claim.declaration(), claim.occurrence().ordinal));
                }
            }
            all_tasks = selected;
            &all_tasks
        };
        let (task_sets, task_input_refusals, task_input_identities) = package
            .task_product_inputs_with_keys_bounded(
                &model,
                &operations,
                selected_tasks,
                &timed_keys,
                bounds,
                storage,
            )
            .map_err(|failure| match failure {
                fsl_package_read::TaskInputRefusal::Preparation(original) => {
                    PendingPackageForm::Preparation(Box::new(original.into()))
                }
                fsl_package_read::TaskInputRefusal::Graph(original) => {
                    PendingPackageForm::Preparation(Box::new(original.into()))
                }
                fsl_package_read::TaskInputRefusal::Codec(original) => {
                    PendingPackageForm::Preparation(Box::new(original.into()))
                }
                original => PendingPackageForm::Task(Box::new(original)),
            })?;
        let task_input_refusals = if retain_task_input_refusals {
            task_input_refusals
        } else {
            if let Some((_, original)) = task_input_refusals.into_iter().next() {
                return Err(PendingPackageForm::Task(Box::new(original)));
            }
            Vec::new()
        };
        // FR-940: the state clauses by their `claim_names` rows (FSpec
        // FR-322), in source order, as the source route lists them.
        let state_clauses = imported::state_clauses(package, &model, &timed_keys, bounds, storage)?
            .into_iter()
            .map(|declaration| StateClauseEntry {
                name: declaration.name,
                identity: declaration.identity,
                claim: declaration.claim,
                context: declaration.context,
                operation: declaration
                    .operation
                    .map(|operation| (operation.declaring, operation.operation)),
                observation: declaration.observation,
                invariant: declaration.invariant,
            })
            .collect();
        // FR-411, FR-940: the `terminal` declarations by their admitted rows.
        let terminals = package
            .terminal_declarations_in(&world, bounds, storage)
            .map_err(|original| PendingPackageForm::World(Box::new(original)))?;
        let imported_clauses =
            imported::prepare(package, &model, &world, &timed_keys, bounds, storage)?;
        Ok(Self {
            package,
            imported_clauses,
            world: std::sync::Arc::new(world),
            model,
            model_selections,
            source_packages,
            operations,
            source_probabilistic,
            probability_facts,
            rewards,
            state_clauses,
            terminals,
            timed_models,
            clock_size_places,
            timed_keys,
            dependency_keys: std::sync::Mutex::new(Vec::new()),
            task_sets,
            task_input_refusals,
            task_input_identities,
            unavailable_sources,
            time_sources,
            reference_budget: None,
            original_reference_budget: None,
            reference_rebound: false,
            claim_expansions: None,
            clock_declarations,
            value_worlds: std::sync::Mutex::new(Vec::new()),
            value_parameters: std::sync::Mutex::new(Vec::new()),
            model_test_preparation: std::sync::Mutex::new(Default::default()),
        })
    }

    /// FSL FR-740 "Source objects": the probabilistic declarations of `package`
    /// when its random parameters and workloads sit on source object types.
    /// The source packages are projected from the
    /// package's source-object rows ([`BarePackage::source_model`]), one per
    /// declaring unit, and the `probabilistic` nodes join to them as S3's
    /// records do, retaining the carried fields, populations and effect frames.
    /// The ordinary model-check input uses this same declaration reader through
    /// [`Self::of_bounded`]; this entry returns only its probabilistic declarations.
    ///
    /// # Errors
    ///
    /// [`PendingPackageForm::Form`] at the first node of a form the package
    /// route does not read yet (a source object is not one);
    /// [`PendingPackageForm::SourceModel`], at the row's node, when the rows
    /// do not describe source packages or a `probabilistic` node names an
    /// operation one of whose parameter types the rows do not let a reader
    /// rebuild; otherwise as [`Self::of_bounded`].
    pub fn source_object_probabilistic_model(
        package: &BarePackage<'_>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SourceProbabilisticModel, PendingPackageForm> {
        if let Some((form, node)) = package.first_unread_node_form() {
            return Err(PendingPackageForm::Form {
                form,
                node: node.clone(),
            });
        }
        let owner = InputBudget::Bounded(bounds, storage);
        Ok(ProbabilisticParts::read(
            ProbabilisticPackageInputs { package, packages },
            normalization,
            true,
            false,
            &owner,
            None,
        )?
        .probabilistic)
    }

    /// FR-940: the package form of the temporal clause declared at the
    /// `claim` occurrence `claim`, the model checker's clause on the package route: read from
    /// the package's nodes ([`BarePackage::temporal_clause_run_form`], each operator's
    /// step interval read) with the
    /// population domains of the supplied domain packages, and rebuilt as S3
    /// builds it within S3's domain `position_limit`; timed profiles use
    /// `filament_checked::model::temporal::CheckedTemporalClause::of_package_model_time_form`.
    ///
    /// # Errors
    ///
    /// [`PendingClauseForm`] for a clause the package does not select or
    /// whose package form reads a fact the form does not read yet. A clause
    /// under a profile other than infinite-trace or timed is refused
    /// [`fsl_package_read::BareClauseRefusal::Pending`] at the clause node
    /// (`profile`) before any engine runs.
    pub fn temporal_clause(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        position_limit: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<CheckedTemporalClause, PendingClauseForm> {
        self.temporal_clause_with_source(claim, position_limit, bounds, storage)
            .map(|(clause, _)| clause)
    }

    /// Rebuild a package temporal clause as its FSL source record and the
    /// paired provider evaluator value.
    #[implements("FR-234-AC-1", "FR-337-AC-11", "FR-337-AC-14", "FR-940-AC-6")]
    #[implements("FSpec-FR-322-AC-666")]
    pub fn temporal_clause_with_source(
        &self,
        claim: &OccurrenceKey,
        position_limit: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<fsl_semantics::source::ClauseCheck, PendingClauseForm> {
        let clause = claim.node();
        if self.reference_budget.is_none()
            && self
                .package
                .temporal_clause_profile(clause, bounds, storage)
                .map_err(PendingClauseForm::Read)?
                == filament_checked::model::temporal::TemporalProfile::Timed
        {
            return Err(PendingClauseForm::ReferenceExecutionUnavailable);
        }
        let mut form = if self.reference_budget.is_some() {
            self.package
                .temporal_clause_run_form_for_use(claim, bounds, storage)
                .map_err(PendingClauseForm::Use)?
        } else {
            self.package
                .temporal_clause_run_form(claim, bounds, storage)
                .map_err(PendingClauseForm::Read)?
        };
        let pending = |fact| -> Result<PendingClauseForm, PendingClauseForm> {
            let node = self
                .package
                .temporal_clause_node(clause, bounds, storage)
                .map_err(PendingClauseForm::Read)?;
            Ok(PendingClauseForm::Read(
                fsl_package_read::BareClauseRefusal::Pending {
                    fact,
                    node: node.clone(),
                },
            ))
        };
        if !matches!(
            form.profile,
            filament_checked::model::temporal::TemporalProfile::InfiniteTrace
                | filament_checked::model::temporal::TemporalProfile::Timed
        ) {
            return Err(pending("profile")?);
        }
        if let ValueType::Reference(object) = &form.over.1 {
            form.populations = self
                .model
                .overlapping_populations(object, bounds, storage)?;
        }
        let source = match form.profile {
            filament_checked::model::temporal::TemporalProfile::Timed => {
                let mut selected = None;
                if let ValueType::Reference(object) = &form.over.1 {
                    for source in &self.time_sources {
                        let context = self.model.direct_dense_model_context(
                            source.model_node(),
                            bounds,
                            storage,
                        )?;
                        if context.as_ref() == Some(object) {
                            selected = Some(source);
                            break;
                        }
                    }
                }
                let Some(source) = selected else {
                    return Err(pending("model-time")?);
                };
                fsl_semantics::source::package_model_time_clause(
                    form,
                    self.model.type_environment(),
                    position_limit,
                    fsl_semantics::source::model_time_binding(
                        source.model().to_owned(),
                        copy_time_source(source.source(), bounds, storage)
                            .map_err(pending_clause_failure)?,
                        source.unit().to_owned(),
                    ),
                    bounds,
                    storage,
                )
            }
            _ => fsl_semantics::source::package_clause(
                form,
                self.model.type_environment(),
                position_limit,
                bounds,
                storage,
            ),
        }
        .map_err(PendingClauseForm::Build)?;
        Ok(source)
    }

    /// [`Self::temporal_clause`] for a run that reads the clause over a trace
    /// or a model's behaviours rather than checking it: every profile
    /// and the clause's step intervals are read, since the evaluator reads
    /// each from the clause itself. Capture initializers are projected from
    /// the package and evaluated with the values their activation already
    /// fixed.
    ///
    /// # Errors
    ///
    /// [`PendingClauseForm`] as [`Self::temporal_clause`], less the profile and
    /// interval facts.
    pub fn temporal_run_clause(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        position_limit: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<CheckedTemporalClause, PendingClauseForm> {
        self.temporal_run_clause_with_source(claim, position_limit, bounds, storage)
            .map(|(clause, _)| clause)
    }

    /// [`Self::temporal_run_clause`] paired with its source-side clause data.
    /// The replay boundary uses the source value for profiles and provenance,
    /// while evaluator calls use the provider projection.
    #[implements("FR-940-AC-39")]
    pub fn temporal_run_clause_with_source(
        &self,
        claim: &OccurrenceKey,
        position_limit: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<fsl_semantics::source::ClauseCheck, PendingClauseForm> {
        self.temporal_run_clause_for_owner(self.package, claim, position_limit, bounds, storage)
    }

    #[implements("FR-940-AC-39", "FR-752-AC-26")]
    pub(in crate::simulation::model) fn temporal_run_clause_for_owner(
        &self,
        declaring: &BarePackage<'_>,
        claim: &OccurrenceKey,
        position_limit: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<fsl_semantics::source::ClauseCheck, PendingClauseForm> {
        let mut form = if self.reference_budget.is_some() {
            declaring
                .temporal_clause_run_form_for_use(claim, bounds, storage)
                .map_err(PendingClauseForm::Use)?
        } else {
            declaring
                .temporal_clause_run_form(claim, bounds, storage)
                .map_err(PendingClauseForm::Read)?
        };
        if let ValueType::Reference(object) = &form.over.1 {
            form.populations = self
                .model
                .overlapping_populations(object, bounds, storage)?;
        }
        let source = fsl_semantics::source::package_run_clause(
            form,
            self.world.types(),
            position_limit,
            bounds,
            storage,
        )
        .map_err(PendingClauseForm::Build)?;
        Ok(source)
    }

    /// FR-940: the hyper clause declared at the `claim` occurrence `claim`,
    /// read from the package's nodes ([`BarePackage::hyper_clause_form`]) with
    /// the populations of the supplied domain packages that overlap each
    /// object parameter's type, and rebuilt as S3 builds it
    /// (`filament_checked::model::hyper::CheckedHyperClause::of_package_form`) within S3's domain
    /// `position_limit`.
    ///
    /// # Errors
    ///
    /// [`PendingClauseForm`] for a clause the package does not select or
    /// whose facts do not rebuild it.
    #[implements("FR-172-AC-10", "FR-940-AC-82")]
    pub fn hyper_clause(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        position_limit: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<filament_checked::model::hyper::CheckedHyperClause, PendingClauseForm> {
        self.rebuild_hyper_clause(claim, position_limit, bounds, storage)
            .map(|(clause, _facts)| clause)
    }

    /// Rebuild a package hyper clause as a paired provider evaluator value
    /// and FSL-owned source metadata record.
    #[implements("FR-940-AC-82")]
    pub fn hyper_clause_with_source(
        &self,
        claim: &OccurrenceKey,
        position_limit: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        (
            filament_checked::model::hyper::CheckedHyperClause,
            fsl_semantics::source::HyperClauseMetadata,
        ),
        PendingClauseForm,
    > {
        let (clause, facts) = self.rebuild_hyper_clause(claim, position_limit, bounds, storage)?;
        let source = fsl_semantics::source::hyper_clause_metadata(&clause, &facts, claim.node());
        Ok((clause, source))
    }

    #[implements("FR-940-AC-82", "FR-940-AC-84")]
    fn rebuild_hyper_clause(
        &self,
        claim: &OccurrenceKey,
        position_limit: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        (
            filament_checked::model::hyper::CheckedHyperClause,
            fsl_semantics::source::HyperClauseFacts,
        ),
        PendingClauseForm,
    > {
        let mut form = self.selected_hyper_form(claim, bounds, storage)?;
        fsl_semantics::source::PackageHyperForm::bind_populations(
            &mut form,
            &self.model,
            bounds,
            storage,
        )?;
        fsl_semantics::source::package_hyper_clause(
            form,
            self.world.types(),
            position_limit,
            bounds,
            storage,
        )
        .map_err(PendingClauseForm::Build)
    }

    /// Inspect the admitted form and its raw copy group before S3 classification.
    #[cfg(feature = "test-support")]
    pub fn hyper_clause_form(
        &self,
        claim: &OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<fsl_semantics::source::PackageHyperForm, PendingClauseForm> {
        self.selected_hyper_form(claim, bounds, storage)
    }

    #[implements("FR-940-AC-82", "FR-940-AC-84")]
    fn selected_hyper_form(
        &self,
        claim: &OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<fsl_semantics::source::PackageHyperForm, PendingClauseForm> {
        // Strict admission checks visibility, which includes inherited names.
        // The fairness key must name the declaring owner itself.
        fsl_package_read::BarePackage::hyper_clause_form_with_model(
            self.package,
            claim,
            bounds,
            storage,
            (&self.model, self.world.types(), &self.operations),
            || PendingClauseForm::Build(fsl_semantics::source::PackageClauseRefusal::Shape),
            |owner, name, charge| -> Result<(), PendingClauseForm> {
                charge(1, 0)?;
                let mut matches = 0_usize;
                for row in self.operations.declared_by(owner) {
                    charge(1 + row.name().len().min(name.len()), 0)?;
                    if row.name() == name {
                        matches += 1;
                    }
                }
                if matches != 1 {
                    return Err(PendingClauseForm::Build(
                        fsl_semantics::source::PackageClauseRefusal::Shape,
                    ));
                }
                Ok(())
            },
        )
    }

    /// FR-940 "Package form of a state-graph claim": the state-graph claim
    /// declared at the `claim` occurrence `claim`, read from the package's
    /// nodes ([`BarePackage::state_graph_claim_form`]) and rebuilt as S3
    /// builds it (`CheckedStateGraphClaim::of_package_form`) within S3's
    /// domain `position_limit`. Its predicates are evaluated through the
    /// evaluator port ([`ModelEvaluator::evaluate_state_graph_predicate`]).
    ///
    /// # Errors
    ///
    /// [`PendingClauseForm`] for a claim the package does not select or
    /// whose facts do not rebuild it.
    pub fn state_graph_claim(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        position_limit: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<filament_checked::model::state_graph::CheckedStateGraphClaim, PendingClauseForm>
    {
        let form = if self.time_sources.is_empty() {
            self.package.state_graph_claim_form(claim, bounds, storage)
        } else {
            self.package
                .direct_dense_state_graph_form(claim, bounds, storage)
        }
        .map_err(PendingClauseForm::Read)?;
        fsl_semantics::source::package_state_graph_claim(
            form,
            self.world.types(),
            position_limit,
            bounds,
            storage,
        )
        .map(|(claim, _facts)| claim)
        .map_err(PendingClauseForm::Build)
    }

    /// The state clause declared at the `claim` occurrence `claim` of the
    /// node `clause`, as its `claim_names` row names it (FR-940).
    pub fn state_clause(
        &self,
        clause: &NodeKey,
        claim: &filament_exact::Origin,
    ) -> Option<&StateClauseEntry> {
        self.state_clauses
            .iter()
            .find(|entry| entry.identity == *clause && entry.claim == *claim)
    }

    /// Every state clause declaration, in source order (FR-940).
    pub fn state_clauses(&self) -> &[StateClauseEntry] {
        &self.state_clauses
    }

    /// The state clause whose node key is `clause`, declared at its own
    /// `claim_names` row (FR-940).
    pub fn state_clause_at(&self, clause: &NodeKey) -> Option<&StateClauseEntry> {
        self.state_clauses
            .iter()
            .find(|entry| entry.identity == *clause)
    }

    /// FR-104 "Requirements", FR-940: the domain kinds of the
    /// `operation-contract` record of the `invariant` state clause `entry`,
    /// as S3 classifies them: the domains of its `self` parameter's type
    /// within `position_limit`, then its context's population. `None` when
    /// no single population of the selected domain packages covers the
    /// context, so the record's other populations (those its body walks or
    /// names) would decide the extent, and for a type that does not
    /// classify.
    pub fn invariant_domain_kinds(
        &self,
        entry: &StateClauseEntry,
        position_limit: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Vec<fsl_foundation::bound::DomainKind>>, crate::simulation::ExpansionFailure>
    {
        let receiver = ValueType::Reference(entry.context.clone());
        let extent = match fsl_semantics::family::classify_extent(
            &[(entry.identity.clone(), &receiver)],
            self.world.types(),
            position_limit,
            bounds,
            storage,
        ) {
            Ok(extent) => extent,
            Err(fsl_semantics::family::ClassifyFailure::Stopped(stop)) => {
                return Err(crate::simulation::ExpansionFailure::from_stop(stop));
            }
            Err(_) => return Ok(None),
        };
        let mut kinds: Vec<fsl_foundation::bound::DomainKind> = match extent {
            fsl_semantics::family::ClaimExtent::Bounded => Vec::new(),
            fsl_semantics::family::ClaimExtent::Unbounded(domains) => {
                domains.iter().map(|(_, kind)| kind).collect()
            }
        };
        // A domain package population declares no maximum, and the
        // package route reads no authored bound, as for a temporal clause's
        // populations.
        if !matches!(
            self.model
                .covering_population(&entry.context, bounds, storage)
                .map_err(crate::simulation::ExpansionFailure::from_stop)?,
            Ok(Some(_))
        ) {
            return Ok(None);
        }
        kinds.push(fsl_foundation::bound::DomainKind::Population);
        Ok(Some(kinds))
    }

    /// The package this input was built from.
    pub fn package(&self) -> &'p BarePackage<'p> {
        self.package
    }

    #[implements("FR-940-AC-61")]
    fn owns_input(&self, input: &ModelCheckInput<'_>) -> bool {
        input.source.is_none()
            && input.source_read.is_none()
            && input
                .admitted
                .is_some_and(|package| std::ptr::eq(package, self.package.package()))
            && std::ptr::eq(input.types, self.world.types())
            && input.variant_types.is_empty()
            && input.enums.is_empty()
            && input
                .enum_members
                .is_some_and(|members| std::ptr::eq(members, self.world.enum_members()))
            && std::ptr::eq(input.operations, &self.operations)
            && std::ptr::eq(input.model_selections, self.model_selections.as_slice())
            && input
                .normalized_models
                .as_ref()
                .zip(self.model.shared_normalized_models())
                .is_some_and(|(actual, owned)| std::sync::Arc::ptr_eq(actual, owned))
            && std::ptr::eq(input.source_packages, self.source_packages.as_slice())
            && std::ptr::eq(input.timed_models, self.timed_models.as_slice())
            && std::ptr::eq(
                input.package_clock_size_places,
                self.clock_size_places.as_slice(),
            )
            && std::ptr::eq(input.task_sets, self.task_sets.as_slice())
            && input.clock_declarations.map(std::ptr::from_ref)
                == self.clock_declarations.as_ref().map(std::ptr::from_ref)
            && std::ptr::eq(input.time_sources, self.time_sources.as_slice())
            && std::ptr::eq(input.probabilistic, &self.source_probabilistic)
            && input
                .read_rewards
                .is_some_and(|rewards| std::ptr::eq(rewards, &self.rewards))
            && std::ptr::addr_eq(input.evaluator, self.package as &dyn ModelEvaluator)
            && input.state_clauses == self.state_clauses
            && input.terminals.as_ref().is_ok_and(|terminals| {
                terminals.len() == self.terminals.len()
                    && terminals
                        .iter()
                        .zip(&self.terminals)
                        .all(|(actual, owned)| {
                            actual.model.identity() == owned.model
                                && actual.model.ordinal() == owned.ordinal
                                && actual.node == owned.node
                                && match (&actual.declaration, &owned.declaration) {
                                    (
                                        ModelTerminalDeclaration::Any,
                                        fsl_package_read::BareTerminalDeclaration::Any,
                                    ) => true,
                                    (
                                        ModelTerminalDeclaration::When(TerminalWhen::Package(
                                            actual,
                                        )),
                                        fsl_package_read::BareTerminalDeclaration::When(owned),
                                    ) => std::ptr::eq(*actual, &**owned),
                                    _ => false,
                                }
                        })
            })
    }

    /// The input this package lends.
    #[implements("FR-940-AC-61", "FR-106-AC-72")]
    pub fn input(&self) -> ModelCheckInput<'_> {
        ModelCheckInput {
            types: self.world.types(),
            variant_types: &[],
            enums: &[],
            enum_members: Some(self.world.enum_members()),
            operations: &self.operations,
            model_selections: &self.model_selections,
            source_packages: &self.source_packages,
            timed_models: &self.timed_models,
            package_clock_size_places: &self.clock_size_places,
            task_sets: &self.task_sets,
            clock_declarations: self.clock_declarations.as_ref(),
            time_sources: &self.time_sources,
            probabilistic: &self.source_probabilistic,
            source_probabilistic: Some(&self.source_probabilistic),
            state_clauses: self.state_clauses.clone(),
            terminals: Ok(self
                .terminals
                .iter()
                .map(|terminal| ModelTerminal {
                    model: super::TerminalModel::new(
                        terminal.model.clone(),
                        terminal.model.clone(),
                    )
                    .with_ordinal(terminal.ordinal),
                    node: terminal.node.clone(),
                    declaration: match &terminal.declaration {
                        fsl_package_read::BareTerminalDeclaration::Any => {
                            ModelTerminalDeclaration::Any
                        }
                        fsl_package_read::BareTerminalDeclaration::When(predicate) => {
                            ModelTerminalDeclaration::When(TerminalWhen::Package(predicate))
                        }
                    },
                })
                .collect()),
            read_rewards: Some(&self.rewards),
            evaluator: self.package,
            native_kernel_compiler: None,
            native_probe: None,
            independent_evidence: true,
            source: None,
            admitted: Some(self.package.package()),
            source_read: None,
            normalized_models: self.model.shared_normalized_models().cloned(),
            reference_budget: self.reference_budget.clone(),
            package_owner: Some(self),
            cache: fsl_foundation::cache::default_cache_owner(),
            session_limits: filament_eval::SessionLimits::default(),
            claim_expansions: self.claim_expansions.clone(),
            #[cfg(feature = "engine-probe")]
            work_observer: None,
        }
    }
}

mod sealed {
    /// Private to this module: no other type implements the evaluator.
    pub trait Sealed {}
    impl Sealed for fsl_package_base::CheckedPackage {}
    impl Sealed for fsl_package_read::BarePackage<'_> {}
}

/// The fault a source checked form handed to the package route's evaluator
/// raises: a package-route input holds no source form, so none reaches it.
pub(super) const SOURCE_FORM: InternalFault =
    InternalFault::new("FR-940", "source-form-on-package-route");

/// The fault a package-route form handed to the source package's evaluator
/// raises: a source-route input holds no package form, so none reaches it.
const PACKAGE_FORM: InternalFault = InternalFault::new("FR-940", "package-form-on-source-route");

/// The evaluator of a package's checked forms a model check reads through
/// its [`ModelCheckInput`] (FR-531, FR-940).
///
/// The trait is sealed: the source package and the bare package are its only
/// implementors. A method that takes a source checked form (a body, a row, a
/// predicate) is reached on the source route only, because the package
/// route's input holds no such form; the package route answers it with an
/// internal fault. A method keyed by a name or node evaluates on either
/// route, the package route through [`CheckedPackageEvaluation`] over the
/// package's forms.
pub trait ModelEvaluator: sealed::Sealed + Sync {
    /// Whether this evaluator reads from the exact admitted package instance.
    fn matches_package_instance(&self, package: &filament_contract_model::CheckedPackageV2)
        -> bool;

    /// Build exact shared-read classes for the checked `holds` nodes of one
    /// package temporal clause. Formula position remains the class for every
    /// non-`holds` node and every distinct checked condition.
    fn temporal_atom_classes(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
        claim: Option<&OccurrenceKey>,
        ctx: &mut EvalContext<'_>,
    ) -> crate::temporal::AtomClasses;

    /// Check the exact temporal clause's authored bounds against one live observation.
    ///
    /// # Errors
    /// The selected package clause has no admitted identity or bound inventory.
    fn temporal_population_refusal(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
        claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
        count_for: &dyn Fn(&str, &str) -> Option<u64>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<filament_exact::Refusal>, AdmissionFailure>;

    /// Read an aggregate consuming component through the existing expression evaluator.
    /// An absent optional filter is `None`.
    ///
    /// # Errors
    /// The original expression call, exact-use or native allowance refusal.
    #[allow(clippy::too_many_arguments)]
    fn evaluate_aggregate_component(
        &self,
        clause: &NodeKey,
        slot: &filament_contract_model::CheckedUseLocationSlot,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        context: Option<&OccurrenceKey>,
    ) -> Result<Option<Evaluation>, crate::value::TemporalUseFailure>;
    /// Evaluate an exact eventuality's predicate at its authenticated claim
    /// occurrence, reading a source body or an admitted package projection.
    ///
    /// # Errors
    ///
    ///
    /// An unresolved claim or an inconsistent predicate projection.
    fn evaluate_probability_predicate(
        &self,
        input: ProbabilityPredicateInput<'_, '_>,
    ) -> Result<Evaluation, InternalFault>;

    /// The actual admitted package form of a state-graph occurrence, when
    /// this evaluator owns package forms. Used to authenticate a certificate's
    /// claim against its root and declaration metadata before evaluating it.
    ///
    /// # Errors
    /// The caller's stop while reading the form.
    fn package_state_graph_form(
        &self,
        _claim: &filament_semantic_value::provenance::OccurrenceKey,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<
        Option<fsl_semantics::source::PackageStateGraphForm>,
        crate::simulation::ExpansionFailure,
    > {
        Ok(None)
    }
    /// FR-940: evaluate one HP-1 tuple at its admitted claim occurrence.
    ///
    /// # Errors
    ///
    /// A form not owned by this evaluator or an inconsistent checked tuple.
    fn evaluate_model_relation(
        &self,
        relation: &super::ModelRelationDescriptor,
        tuple: super::ModelRelationTuple<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::value::ModelRelationEvaluation, InternalFault>;

    /// FR-107: one state clause, by name, over its admitted observations.
    ///
    /// # Errors
    ///
    /// As [`CheckedPackageEvaluation::evaluate_clause`].
    fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        session: filament_eval::SessionLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseEvaluation, CallFailure>;

    /// FR-107 "Clause sets": the state clauses of one invocation, object or
    /// state, each evaluated under the route's context.
    ///
    /// # Errors
    ///
    /// As [`CheckedPackageEvaluation::evaluate_clause_set`].
    fn evaluate_clause_set(
        &self,
        clauses: &[(QualifiedName, &AdmittedObservations)],
        types: &filament_semantic_value::declaration::TypeEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseSetEvaluation, CallFailure>;

    /// FR-940: the `holds` atom `atom` of a temporal clause, keyed by the
    /// clause node and the atom's formula position, over `objects`. Both
    /// routes evaluate it: the source route from its checked graph, the
    /// package route through the atom's package form.
    ///
    /// # Errors
    ///
    /// As [`CheckedPackageEvaluation::evaluate_holds`].
    fn evaluate_holds(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate one capture initializer from an admitted package clause,
    /// with `over` and its earlier capture values bound.
    fn evaluate_package_capture(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        let _ = (clause, index, over, captures, objects, ctx);
        Err(CallFailure::Fault(InternalFault::new(
            "FR-940",
            "package-capture-on-source-route",
        )))
    }

    /// Evaluate a package capture at a model activation, retaining absent-key
    /// provenance, reference bindings and the consuming claim's original ledger.
    #[allow(clippy::too_many_arguments)]
    fn evaluate_model_capture(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &super::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
        consuming: Option<&OccurrenceKey>,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = (
            clause,
            index,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            ctx,
            consuming,
        );
        Err(CallFailure::Fault(SOURCE_FORM).into())
    }

    /// Evaluate a model behaviour's holds condition with FR-107 model-read accounting.
    /// With `absent_population`, `over` is the real instance key of a population
    /// holding no conforming object: only a read through it is undefined (FR-125).
    #[allow(clippy::too_many_arguments)] // each value is an explicit evaluation input
    fn evaluate_model_holds(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// FR-940: the `when` guard of the temporal clause `clause`, keyed by
    /// its node, over `objects`, on either route.
    ///
    /// # Errors
    ///
    /// As [`CheckedPackageEvaluation::evaluate_guard`].
    fn evaluate_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate a model behaviour's activation guard with FR-107 model-read accounting.
    /// `absent_population` marks both the over and trigger binders absent;
    /// lookup provenance can still read their real key (FR-125).
    fn evaluate_model_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_holds_for_use(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = claim;
        self.evaluate_holds(atom, over, captures, objects, ctx)
            .map_err(crate::value::TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_package_capture_for_use(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = claim;
        self.evaluate_package_capture(clause, index, over, captures, objects, ctx)
            .map_err(crate::value::TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_holds_for_use(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = claim;
        self.evaluate_model_holds(
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            types,
            ctx,
        )
        .map_err(crate::value::TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = claim;
        self.evaluate_guard(clause, over, objects, ctx)
            .map_err(crate::value::TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = claim;
        self.evaluate_model_guard(
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            ctx,
        )
        .map_err(crate::value::TemporalUseFailure::Call)
    }

    /// Reference literals reachable from the clause's projected conditions and guard.
    /// An unread condition retains its evaluator refusal when evaluated.
    fn temporal_reference_literals(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<TemporalReferenceLiterals, StopRecord>;

    /// FR-940: `invocation` against the operation frame `frame`, keyed by
    /// its node, on either route. The package route reads the frame's
    /// declared effect from `operations`, the input's operation table.
    ///
    /// # Errors
    ///
    /// As [`CheckedPackageEvaluation::evaluate_frame`].
    fn evaluate_frame(
        &self,
        frame: &NodeKey,
        invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
        operations: &OperationTable,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::value::FrameEvaluation, CallFailure>;

    /// FR-230 "Collection-valued writes".
    ///
    /// # Errors
    ///
    /// As [`CheckedPackageEvaluation::evaluate_collection_write`].
    fn evaluate_collection_write(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        field: &str,
        written: &CheckedClockWritten,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<WrittenCollection>, CallFailure>;

    /// FR-120 "Directly solved assignments", FR-851 "Eligible conjuncts":
    /// the equation and bound conjuncts of the postcondition `clause` over
    /// `observations`, each conjunct's `e` evaluated once under
    /// `ctx`. Both routes read the clause's checked form.
    ///
    /// # Errors
    ///
    /// As [`CheckedPackageEvaluation::evaluate_clause`].
    ///
    fn evaluate_post_targets(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        admitted: &dyn Fn(&PostField) -> bool,
        row_read: Option<(&TypeEnvironment, &crate::value::RowFieldRead<'_>)>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<PostTargets, CallFailure>;

    /// FR-487 "Evaluating an atom".
    ///
    /// # Errors
    ///
    /// As [`CheckedPackageEvaluation::evaluate_hyper_holds`].
    fn evaluate_hyper_holds(
        &self,
        clause: &CheckedHyperClause,
        atom: FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// Bind this clause's authenticated reference literals to a component.
    ///
    /// # Errors
    /// Refuses an unsupported package literal form or failed subject admission.
    fn hyper_reference_bindings(
        &self,
        clause: &CheckedHyperClause,
        system: &super::ModelSystem<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<super::ReferenceBindings, super::LettersRefusal>;

    /// Literal identities whose bindings must agree across components.
    /// Optionally retains each package atom's trace components from the
    /// same projection for closed tuple evaluation.
    ///
    /// # Errors
    /// Refuses package literal forms without an authenticated binding projection.
    fn hyper_reference_literals(
        &self,
        clause: &CheckedHyperClause,
        package_components: Option<&mut BTreeMap<usize, Vec<usize>>>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<(EffectiveId, Vec<u8>)>, super::LettersRefusal>;

    /// Evaluate a hyper atom with the component's admitted reference bindings.
    ///
    /// # Errors
    /// Preserves the clause evaluator's admission and internal failures.
    fn evaluate_bound_hyper_holds(
        &self,
        clause: &CheckedHyperClause,
        atom: FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        bindings: &[&super::ReferenceBindings],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate one authenticated match conjunct.
    ///
    /// # Errors
    /// Preserves the selected route's step predicate refusal.
    fn evaluate_hyper_match(
        &self,
        clause: &CheckedHyperClause,
        part: crate::hyper::MatchPart,
        conjunct: usize,
        labels: &[crate::hyper::StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// [`crate::value::evaluate_state_predicate_with`].
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    fn evaluate_state_predicate(
        &self,
        predicate: &dyn StatePredicate,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, AdmissionFailure>;

    /// [`crate::value::evaluate_state_predicate_at_absent_key`].
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    fn evaluate_state_predicate_at_absent_key(
        &self,
        predicate: &dyn StatePredicate,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// FR-940 "Package form of a state-graph claim": the predicate of
    /// `role` of the state-graph claim declared at `claim`, with its `over`
    /// parameter bound to `over` (`None` for a claim with no `over`) and
    /// the slots after it to `further`, at the state whose objects are
    /// `current`. Both routes evaluate it: the source route its checked
    /// body, the package route the predicate node's reader projection, so a
    /// predicate has one value on both.
    ///
    /// # Errors
    ///
    /// An internal fault when the claim has no written predicate of `role`.
    #[expect(
        clippy::too_many_arguments,
        reason = "these are distinct evaluator inputs; a wrapper would duplicate the shared interface"
    )]
    fn evaluate_state_graph_predicate(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: filament_checked::model::state_graph::PredicateRole,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// FR-156, FR-940 "Package form of a state-graph claim": the symbolic
    /// locations the predicate of `role` of the claim at `claim` reads, as the
    /// partial-order reduction takes them; none for the constant `true`.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation refuses a form with no
    /// footprint rule.
    fn state_graph_reads(
        &self,
        model: &StateModel,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: filament_checked::model::state_graph::PredicateRole,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BodyReads, FootprintDerivationError>;

    /// [`Self::evaluate_state_graph_predicate`] for an instance whose key
    /// holds no object conforming to the `over` parameter's type, as
    /// [`crate::value::evaluate_state_predicate_at_absent_key`] reads it.
    ///
    /// # Errors
    ///
    /// As [`Self::evaluate_state_graph_predicate`].
    #[expect(
        clippy::too_many_arguments,
        reason = "these are distinct evaluator inputs; a wrapper would duplicate the shared interface"
    )]
    fn evaluate_state_graph_predicate_at_absent_key(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: filament_checked::model::state_graph::PredicateRole,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// [`crate::value::evaluate_activation_guard`].
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    fn evaluate_activation_guard(
        &self,
        guard: &dyn StatePredicate,
        current: &ObjectEnvironment,
        bound: ObjectReference,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// [`crate::value::evaluate_activation_guard_at_absent_key`].
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    fn evaluate_activation_guard_at_absent_key(
        &self,
        guard: &dyn StatePredicate,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// [`crate::value::evaluate_capture`].
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    fn evaluate_capture(
        &self,
        capture: &dyn StatePredicate,
        current: &ObjectEnvironment,
        bindings: Vec<Value>,
        absent: Option<(Vec<usize>, String)>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// [`crate::value::evaluate_terminal_predicate`].
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    fn evaluate_terminal_predicate(
        &self,
        predicate: TerminalWhen<'_>,
        current: &ObjectEnvironment,
        self_object: Option<ObjectReference>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// [`crate::value::evaluate_refinement_row`].
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    fn evaluate_refinement_row(
        &self,
        row: &CheckedRow,
        current: &ObjectEnvironment,
        bindings: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// [`crate::value::evaluate_history_update`].
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    fn evaluate_history_update(
        &self,
        row: &CheckedRow,
        states: (&ObjectEnvironment, &ObjectEnvironment),
        bindings: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// [`crate::value::evaluate_protocol_slot`].
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    fn evaluate_protocol_slot(
        &self,
        body: &CheckedBody,
        frame: Vec<Option<Value>>,
        current: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// Evaluate the same source slot while retaining its original native
    /// result, explicit origins and diagnostic stop.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_protocol_slot_diagnostic(
        &self,
        _body: &CheckedBody,
        _frame: fsl_foundation::diagnostic::ProtocolFrame<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        _current: &ObjectEnvironment,
        _invocation: (
            &mut EvalContext<'_>,
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        _owner: &fsl_foundation::budget::DiagnosticBudget,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        InternalFault,
    > {
        Err(SOURCE_FORM)
    }

    /// Evaluate a source slot with the caller's authenticated diagnostic
    /// point products and retain their original native result.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_protocol_slot_with_points_diagnostic(
        &self,
        _body: &CheckedBody,
        _frame: fsl_foundation::diagnostic::ProtocolFrame<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        _current: &ObjectEnvironment,
        _invocation: (
            &mut EvalContext<'_>,
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        _owner: &fsl_foundation::budget::DiagnosticBudget,
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        fsl_foundation::diagnostic::DiagnosticFrameError,
    > {
        points.clear_invocation();
        Err(fsl_foundation::diagnostic::DiagnosticFrameError::Fault(
            SOURCE_FORM,
        ))
    }

    /// FR-940: evaluate a package protocol slot from its admitted node
    /// descriptor and internally generated package binders. This trusted
    /// model-engine entry retains unavailable population origins as absent;
    /// it does not mint authority for them. External FR-390 supplies use
    /// `CheckedPackageEvaluation` and its complete-provenance admission.
    /// This is separate from the source `CheckedBody` path so package
    /// execution never synthesizes one.
    fn evaluate_package_protocol_slot(
        &self,
        _slot: &ProtocolSlot,
        _supply: &ProtocolSupply<'_>,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        Err(CallFailure::Fault(SOURCE_FORM))
    }

    /// Select a typed checker premise, outside the ordinary protocol-slot table.
    fn package_protocol_proof(
        &self,
        _repeat: &CheckedNodeId,
        _kind: fsl_package_read::ProtocolProofKind,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<fsl_package_read::BareProtocolProof, fsl_package_read::BareSelectionFailure> {
        Err(fsl_package_read::BareSelectionFailure::Slot(
            fsl_package_read::SlotSelectionFailure::Fault(SOURCE_FORM),
        ))
    }

    /// Evaluate an admitted checker premise without reconstructing a source body.
    fn evaluate_package_protocol_proof(
        &self,
        _proof: &fsl_package_read::BareProtocolProof,
        _supply: &ProtocolSupply<'_>,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        Err(CallFailure::Fault(SOURCE_FORM))
    }

    /// [`crate::value::evaluate_join_predicate`].
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    fn evaluate_join_predicate(
        &self,
        function: &NodeKey,
        arguments: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// Evaluate a pure join with the caller's authenticated diagnostic point
    /// products and retain its original native result.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_join_predicate_with_points_diagnostic(
        &self,
        _function: &NodeKey,
        _arguments: Vec<Value>,
        _invocation: (
            &mut EvalContext<'_>,
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        _owner: &fsl_foundation::budget::DiagnosticBudget,
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        fsl_foundation::diagnostic::DiagnosticFrameError,
    > {
        points.clear_invocation();
        Err(fsl_foundation::diagnostic::DiagnosticFrameError::Fault(
            SOURCE_FORM,
        ))
    }

    /// [`crate::value::evaluate_reward`].
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    fn evaluate_reward(
        &self,
        reward: &CheckedReward,
        arguments: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;

    /// The checked state clause `name`, for a reading of its body.
    fn state_clause(&self, name: &str) -> Option<&CheckedStateClause>;

    /// Where the body of the state clause `name` is, on either route.
    fn state_clause_location(
        &self,
        name: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<filament_semantic_value::location::ExpressionLocation>, StopRecord>;

    /// The checked protocol `name`.
    fn protocol(&self, name: &str) -> Option<&CheckedProtocol>;

    /// FR-940: the package-native protocol structure read through the
    /// admitted package view. This is available on the bytes route without
    /// rebuilding a source `CheckedProtocol`.
    fn package_protocol(
        &self,
        _name: &str,
    ) -> Option<fsl_package_read::protocol_view::ProtocolExecutionView<'_>> {
        None
    }

    /// FR-940: form a package protocol-slot descriptor from its admitted
    /// structural identity. `None` means this evaluator has no package-side
    /// identity row for `node`.
    fn package_protocol_slot(
        &self,
        _node: &CheckedNodeId,
        _member: &str,
        _index: Option<usize>,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Option<ProtocolSlot>, crate::simulation::ExpansionFailure> {
        Ok(None)
    }

    /// FR-390: the exact binder identities read by an admitted package
    /// protocol slot, in its evaluator-defined order.
    fn package_protocol_slot_binders(
        &self,
        _slot: &ProtocolSlot,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Option<Vec<NodeKey>>, StopRecord> {
        Ok(None)
    }

    /// MA-1 reads of an admitted protocol constraint, retaining its compact
    /// binder frame and the identity of the actual `over` receiver.
    ///
    /// # Errors
    /// The original package projection or footprint refusal.
    fn package_protocol_node_reads(
        &self,
        _model: &StateModel,
        _name: &str,
        _slot: &ProtocolSlot,
        _over: Option<&NodeKey>,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<BodyReads, ProtocolNodeReadError> {
        Err(fsl_package_read::BareSelectionFailure::Slot(
            fsl_package_read::SlotSelectionFailure::Fault(PACKAGE_FORM),
        )
        .into())
    }

    /// Derive package protocol-node reads with the original diagnostic
    /// budget. Selection and native derivation refusals remain distinct.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-226-AC-13")]
    fn package_protocol_node_reads_diagnostic(
        &self,
        _model: &StateModel,
        _name: &str,
        _world: &fsl_package_read::BareWorld,
        _slot: &fsl_package_read::BareSlot,
        _projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
        _over: &NodeKey,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
    ) -> Result<
        Result<BodyReads, fsl_semantics::model::footprint::FootprintDerivationError>,
        InternalFault,
    > {
        Err(PACKAGE_FORM)
    }

    /// FR-216-AC-6: an admitted protocol predicate's model reads over
    /// every declaring-universe object, without specializing an over receiver.
    fn package_protocol_slot_reads(
        &self,
        _model: &StateModel,
        _name: &str,
        _slot: &ProtocolSlot,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<BodyReads, ProtocolNodeReadError> {
        Err(ProtocolNodeReadError::Footprint(NO_SOURCE_FOOTPRINT.into()))
    }

    /// FR-531: the exact identity row for one admitted package node.
    fn package_node_key(
        &self,
        _node: &CheckedNodeId,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Option<NodeKey>, crate::simulation::ExpansionFailure> {
        Ok(None)
    }

    /// FR-531: the declaring type and operation selected by a package
    /// protocol attempt's admitted operation anchor.
    fn package_protocol_operation(
        &self,
        _anchor: &CheckedNodeId,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Option<(EffectiveId, String)>, StopRecord> {
        Ok(None)
    }

    /// FR-531: the exact object type selected by a package protocol role.
    fn package_protocol_role_model(
        &self,
        _model: &CheckedNodeId,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Option<EffectiveId>, StopRecord> {
        Ok(None)
    }

    /// FR-531: the admitted value type of a package protocol binder.
    ///
    /// # Errors
    ///
    /// The original package selection or projection refusal.
    fn package_protocol_parameter_type(
        &self,
        _binder: &CheckedNodeId,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<ValueType, fsl_package_read::BareSelectionFailure> {
        Err(fsl_package_read::BareSelectionFailure::Slot(
            fsl_package_read::SlotSelectionFailure::Fault(PACKAGE_FORM),
        ))
    }

    /// The admitted activation record type whose finite domain is checked by
    /// the protocol constructor.
    ///
    /// # Errors
    /// Retains the package type-selection refusal.
    #[implements("FR-1048-AC-5")]
    fn package_protocol_activation_record_type(
        &self,
        binder: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ValueType, fsl_package_read::BareSelectionFailure> {
        self.package_protocol_parameter_type(binder, bounds, storage)
    }

    /// The admitted node keys of the protocol `name`.
    fn protocol_node_keys(&self, name: &str) -> Option<&CheckedProtocolNodeKeys>;

    /// FSpec FR-331: the ordinal of the own field `name` of `owner` among
    /// its own fields in name order.
    fn own_field_ordinal(&self, owner: &EffectiveId, name: &str) -> Option<usize>;

    /// FSpec FR-383: the footprint of `operation`, reading only the clauses
    /// `select` admits.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    #[allow(
        clippy::too_many_arguments,
        reason = "the footprint derivation takes the operation, its receiver identities, arguments, literals and selector"
    )]
    fn selected_footprint(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        declaring: EffectiveId,
        operation: &OperationDeclaration,
        arguments: &[(String, EffectiveId)],
        reference_literals: &ReferenceLiterals,
        select: &dyn Fn(NodeKey) -> bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SymbolicFootprint, FootprintDerivationError>;

    /// ADR-027 FT-1: [`Self::selected_footprint`] for an attempt whose
    /// clauses hold a form with no footprint rule.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    #[allow(
        clippy::too_many_arguments,
        reason = "the footprint derivation takes the operation, its receiver identities, arguments, literals and selector"
    )]
    fn attempt_footprint_fallback(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        declaring: EffectiveId,
        operation: &OperationDeclaration,
        arguments: &[(String, EffectiveId)],
        reference_literals: &ReferenceLiterals,
        select: &dyn Fn(NodeKey) -> bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SymbolicFootprint, FootprintDerivationError>;

    /// FSpec FR-383: the footprint of `operation` over every clause.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    fn footprint(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        operation: (EffectiveId, &OperationDeclaration),
        arguments: &[(String, EffectiveId)],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SymbolicFootprint, FootprintDerivationError>;

    /// FR-156 "Visibility": the reads of the state constraint `name`, `None`
    /// for a name the package declares no state clause under.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    fn constraint_reads(
        &self,
        model: &StateModel,
        name: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Option<Result<BodyReads, FootprintDerivationError>>;

    /// FR-156 "Atom footprints" over the package route: the reads of the
    /// `holds` atom at use `position` of the temporal clause `clause`,
    /// read from the package's own nodes. The source route reads its atoms
    /// from checked bodies and refuses this.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    fn holds_reads(
        &self,
        model: &StateModel,
        clause: &NodeKey,
        position: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BodyReads, FootprintDerivationError>;

    /// FR-337 over the package route: the reads of the `when` guard of the
    /// `on each` activation of the temporal clause `clause`, over `binders`,
    /// `None` for a clause with no guard.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    fn activation_guard_reads(
        &self,
        model: &StateModel,
        clause: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<BodyReads>, FootprintDerivationError>;

    /// FR-337-AC-14: the reads of one package capture initializer, with
    /// over, trigger and earlier capture object reads using the over receiver.
    fn capture_reads(
        &self,
        _model: &StateModel,
        _clause: &NodeKey,
        _index: usize,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<BodyReads, FootprintDerivationError> {
        Err(NO_SOURCE_FOOTPRINT.into())
    }

    /// The captures an admitted clause's holds conditions read, ascending.
    fn package_captured_reads(
        &self,
        _clause: &CheckedTemporalClause,
        _key: &NodeKey,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Vec<usize>, FootprintDerivationError> {
        Err(NO_SOURCE_FOOTPRINT.into())
    }

    /// ADR-027 FT-3: the reads of a protocol expression.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    fn slot_reads(
        &self,
        model: &StateModel,
        name: &str,
        parameters: &[(String, ValueType)],
        body: CheckedNode<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError>;

    /// ADR-025 MA-1: the reads of a protocol node's constraint.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    fn node_reads(
        &self,
        model: &StateModel,
        name: &str,
        parameters: &[(String, ValueType)],
        body: CheckedNode<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError>;

    /// FR-156 "Atom footprints": the reads of a `holds` atom's condition.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    fn atom_reads(
        &self,
        model: &StateModel,
        over: &(String, ValueType),
        condition: CheckedNode<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError>;

    /// FR-337: the reads of an activation guard or capture.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    fn guard_reads(
        &self,
        model: &StateModel,
        binders: &[(&str, &ValueType)],
        condition: CheckedNode<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError>;
}

impl ModelEvaluator for CheckedPackage {
    fn matches_package_instance(
        &self,
        _package: &filament_contract_model::CheckedPackageV2,
    ) -> bool {
        false
    }

    fn temporal_atom_classes(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
        claim: Option<&OccurrenceKey>,
        ctx: &mut EvalContext<'_>,
    ) -> crate::temporal::AtomClasses {
        let node = self.checked().temporal_clauses().iter().find(|node| {
            node.identity() == key
                && claim.is_none_or(|claim| claim.node() == key && node.claim() == claim.origin())
        });
        match node {
            Some(node) if node.clause().name() == clause.name() => {
                crate::temporal::checked_atom_classes_from_ids(
                    clause.formula().nodes(),
                    node.formula_nodes().iter(),
                    ctx,
                )
            }
            _ => crate::temporal::AtomClasses {
                values: Vec::new(),
                lease: None,
                stop: Some(crate::temporal::LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "package-source-clause-identity-matches",
                ))),
            },
        }
    }

    fn temporal_population_refusal(
        &self,
        _clause: &CheckedTemporalClause,
        key: &NodeKey,
        claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
        count_for: &dyn Fn(&str, &str) -> Option<u64>,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Option<filament_exact::Refusal>, AdmissionFailure> {
        let domains = claim
            .filter(|claim| claim.node() == key)
            .and_then(|claim| self.temporal_clause_populations(key, claim.origin()))
            .into_iter()
            .flatten();
        crate::value::temporal_population_refusal(domains, count_for)
            .map_err(AdmissionFailure::Fault)
    }

    #[implements("FR-531-AC-76")]
    fn evaluate_aggregate_component(
        &self,
        clause: &NodeKey,
        slot: &filament_contract_model::CheckedUseLocationSlot,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        context: Option<&OccurrenceKey>,
    ) -> Result<Option<Evaluation>, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_aggregate_component(
            self, clause, slot, over, captures, objects, ctx, context,
        )
    }
    fn evaluate_probability_predicate(
        &self,
        input: ProbabilityPredicateInput<'_, '_>,
    ) -> Result<Evaluation, InternalFault> {
        let ProbabilityPredicateInput {
            claim,
            objects,
            over,
            ctx,
            ..
        } = input;
        let found = self
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|found| found.occurrence() == Some(claim))
            .ok_or_else(|| InternalFault::new("FR-940", "probability-claim-resolves"))?;
        let filament_checked::model::probabilistic::ProbForm::Reach {
            target: filament_checked::model::probabilistic::ReachTarget::Eventually(predicate),
            ..
        } = found.form()
        else {
            return Err(PACKAGE_FORM);
        };
        crate::value::evaluate_state_predicate(self, predicate, objects, over, ctx)
    }

    fn evaluate_model_relation(
        &self,
        relation: &super::ModelRelationDescriptor,
        tuple: super::ModelRelationTuple<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::value::ModelRelationEvaluation, InternalFault> {
        super::relation_input::evaluate_source(self, relation, tuple, ctx)
    }

    #[implements("FR-940-AC-78")]
    fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        session: filament_eval::SessionLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseEvaluation, CallFailure> {
        crate::value::evaluate_source_clause_with_observation(
            self,
            clause,
            observations,
            Some(types),
            session,
            ctx,
            None,
        )
    }

    #[implements("FR-940-AC-78")]
    fn evaluate_clause_set(
        &self,
        clauses: &[(QualifiedName, &AdmittedObservations)],
        types: &filament_semantic_value::declaration::TypeEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseSetEvaluation, CallFailure> {
        crate::value::evaluate_clause_set(self, clauses, types, ctx)
    }

    fn evaluate_holds(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_holds(self, atom, over, captures, objects, ctx)
    }

    #[allow(clippy::too_many_arguments)] // each value is an explicit evaluation input
    fn evaluate_model_holds(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_model_holds(
            self,
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            ctx,
        )
    }

    fn evaluate_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_guard(self, clause, over, objects, ctx)
    }

    fn evaluate_model_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_model_guard(
            self,
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            ctx,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_holds_for_use(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_holds_for_use(
            self, atom, over, captures, objects, ctx, claim,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_package_capture_for_use(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_package_capture_for_use(
            self, clause, index, over, captures, objects, ctx, claim,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_holds_for_use(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_model_holds_for_use(
            self,
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            ctx,
            claim,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_guard_for_use(self, clause, over, objects, ctx, claim)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_model_guard_for_use(
            self,
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            ctx,
            claim,
        )
    }

    #[implements("FR-337-AC-11")]
    fn temporal_reference_literals(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<TemporalReferenceLiterals, StopRecord> {
        let mut literals = BTreeSet::new();
        if let Some(node) = self
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.identity() == key)
        {
            for (index, formula) in clause.formula().nodes().iter().enumerate() {
                if matches!(
                    formula,
                    filament_checked::model::temporal::FormulaNode::Holds
                ) {
                    if let Some((condition, _)) = node
                        .conditions()
                        .get(&index)
                        .map(|(body, slots)| (body.root(), *slots))
                    {
                        super::reference_bindings::collect_literals(
                            self.checked(),
                            condition,
                            &mut literals,
                        );
                    }
                }
            }
            if let Some((guard, _)) = node.guard() {
                super::reference_bindings::collect_literals(
                    self.checked(),
                    guard.root(),
                    &mut literals,
                );
            }
        }
        Ok((
            literals
                .into_iter()
                .map(|literal| (literal.object_type, literal.identity))
                .collect(),
            BTreeSet::new(),
        ))
    }

    fn evaluate_frame(
        &self,
        frame: &NodeKey,
        invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
        _operations: &OperationTable,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::value::FrameEvaluation, CallFailure> {
        // The source route reads the declared effect from its checked frame.
        CheckedPackageEvaluation::evaluate_frame(self, frame.clone(), invocation, ctx)
    }

    fn evaluate_collection_write(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        field: &str,
        written: &CheckedClockWritten,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<WrittenCollection>, CallFailure> {
        CheckedPackageEvaluation::evaluate_collection_write(
            self,
            clause,
            observations,
            field,
            written,
            ctx,
        )
    }

    fn evaluate_post_targets(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        admitted: &dyn Fn(&PostField) -> bool,
        row_read: Option<(&TypeEnvironment, &crate::value::RowFieldRead<'_>)>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<PostTargets, CallFailure> {
        crate::value::source_post_targets(self, clause, observations, admitted, row_read, ctx)
    }

    fn evaluate_hyper_holds(
        &self,
        clause: &CheckedHyperClause,
        atom: FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_hyper_holds(self, clause, atom, slots, components, ctx)
    }

    fn hyper_reference_bindings(
        &self,
        clause: &CheckedHyperClause,
        system: &super::ModelSystem<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<super::ReferenceBindings, super::LettersRefusal> {
        super::ReferenceBindings::with_hyper_clause(
            &system.reference_bindings,
            self.checked(),
            clause,
            &system.model,
            system.types,
            &system.populations,
            &system.universes,
            &system.initial_base,
            bounds,
            storage,
        )
        .map_err(super::LettersRefusal::ReferenceBindingsAdmission)
    }

    fn hyper_reference_literals(
        &self,
        clause: &CheckedHyperClause,
        _package_components: Option<&mut BTreeMap<usize, Vec<usize>>>,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Vec<(EffectiveId, Vec<u8>)>, super::LettersRefusal> {
        Ok(
            super::hyper_letters::reference_literals(self.checked(), clause)
                .into_iter()
                .map(|literal| (literal.object_type, literal.identity))
                .collect(),
        )
    }

    fn evaluate_bound_hyper_holds(
        &self,
        clause: &CheckedHyperClause,
        atom: FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        bindings: &[&super::ReferenceBindings],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        crate::value::evaluate_hyper_holds_with_component_bindings(
            self, clause, atom, slots, components, bindings, ctx,
        )
    }

    fn evaluate_hyper_match(
        &self,
        clause: &CheckedHyperClause,
        part: crate::hyper::MatchPart,
        conjunct: usize,
        labels: &[crate::hyper::StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_step_predicate(self, clause, part, conjunct, labels, ctx)
    }

    fn evaluate_state_predicate(
        &self,
        predicate: &dyn StatePredicate,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, AdmissionFailure> {
        crate::value::evaluate_state_predicate_with(self, predicate, current, over, further, ctx)
            .map_err(AdmissionFailure::Fault)
    }

    fn evaluate_state_predicate_at_absent_key(
        &self,
        predicate: &dyn StatePredicate,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_state_predicate_at_absent_key(
            self, predicate, current, key, binding, ctx,
        )
    }

    fn state_graph_reads(
        &self,
        model: &StateModel,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: filament_checked::model::state_graph::PredicateRole,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BodyReads, FootprintDerivationError> {
        let body =
            source_predicate(self, claim, role).map_err(|_| FootprintRefusal::Unresolved {
                what: "state-graph predicate",
            })?;
        let reads = derive_atom_reads(
            self,
            model,
            &(String::new(), ValueType::Boolean),
            body.body(),
            bounds,
            storage,
        )?;
        Ok(BodyReads {
            reads,
            literals: reference_literals_of(body.body()),
        })
    }

    fn evaluate_state_graph_predicate(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: filament_checked::model::state_graph::PredicateRole,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        let body = source_predicate(self, claim, role)?;
        crate::value::evaluate_state_predicate_with(self, body, current, over, further, ctx)
    }

    fn evaluate_state_graph_predicate_at_absent_key(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: filament_checked::model::state_graph::PredicateRole,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        let body = source_predicate(self, claim, role)?;
        crate::value::evaluate_state_predicate_at_absent_key(self, body, current, key, binding, ctx)
    }

    fn evaluate_activation_guard(
        &self,
        guard: &dyn StatePredicate,
        current: &ObjectEnvironment,
        bound: ObjectReference,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_activation_guard(self, guard, current, bound, ctx)
    }

    fn evaluate_activation_guard_at_absent_key(
        &self,
        guard: &dyn StatePredicate,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_activation_guard_at_absent_key(
            self, guard, current, key, binding, ctx,
        )
    }

    fn evaluate_capture(
        &self,
        capture: &dyn StatePredicate,
        current: &ObjectEnvironment,
        bindings: Vec<Value>,
        absent: Option<(Vec<usize>, String)>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_capture(self, capture, current, bindings, absent, ctx)
    }

    fn evaluate_terminal_predicate(
        &self,
        predicate: TerminalWhen<'_>,
        current: &ObjectEnvironment,
        self_object: Option<ObjectReference>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        match predicate {
            TerminalWhen::Source(predicate) => {
                let evaluator_predicate = predicate;
                crate::value::evaluate_terminal_predicate(
                    self,
                    evaluator_predicate,
                    current,
                    self_object,
                    ctx,
                )
            }
            TerminalWhen::Package(_) => Err(PACKAGE_FORM),
        }
    }

    fn evaluate_refinement_row(
        &self,
        row: &CheckedRow,
        current: &ObjectEnvironment,
        bindings: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_refinement_row(self, row, current, bindings, ctx)
    }

    fn evaluate_history_update(
        &self,
        row: &CheckedRow,
        states: (&ObjectEnvironment, &ObjectEnvironment),
        bindings: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_history_update(self, row, states, bindings, ctx)
    }

    fn evaluate_protocol_slot(
        &self,
        body: &CheckedBody,
        frame: Vec<Option<Value>>,
        current: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_protocol_slot(self, body, frame, current, ctx)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_protocol_slot_diagnostic(
        &self,
        body: &CheckedBody,
        frame: fsl_foundation::diagnostic::ProtocolFrame<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        current: &ObjectEnvironment,
        (ctx, session, identity): (
            &mut EvalContext<'_>,
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        owner: &fsl_foundation::budget::DiagnosticBudget,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        InternalFault,
    > {
        crate::value::evaluate_protocol_slot_diagnostic(
            self,
            body,
            frame,
            current,
            (ctx, session, identity),
            owner,
        )
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_protocol_slot_with_points_diagnostic(
        &self,
        body: &CheckedBody,
        frame: fsl_foundation::diagnostic::ProtocolFrame<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        current: &ObjectEnvironment,
        invocation: (
            &mut EvalContext<'_>,
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        owner: &fsl_foundation::budget::DiagnosticBudget,
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        fsl_foundation::diagnostic::DiagnosticFrameError,
    > {
        crate::value::evaluate_protocol_slot_with_points_diagnostic(
            self, body, frame, current, invocation, owner, points,
        )
    }

    fn evaluate_join_predicate(
        &self,
        function: &NodeKey,
        arguments: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_join_predicate(self, function, arguments, ctx)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_join_predicate_with_points_diagnostic(
        &self,
        function: &NodeKey,
        arguments: Vec<Value>,
        invocation: (
            &mut EvalContext<'_>,
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        owner: &fsl_foundation::budget::DiagnosticBudget,
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        fsl_foundation::diagnostic::DiagnosticFrameError,
    > {
        crate::value::evaluate_join_predicate_with_points_diagnostic(
            self, function, arguments, invocation, owner, points,
        )
    }

    fn evaluate_reward(
        &self,
        reward: &CheckedReward,
        arguments: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_reward(self, reward, arguments, ctx)
    }

    fn state_clause(&self, name: &str) -> Option<&CheckedStateClause> {
        self.checked().state_clause(name)
    }

    fn state_clause_location(
        &self,
        name: &str,
        _: &Bounds,
        _: &StorageBudget,
    ) -> Result<Option<filament_semantic_value::location::ExpressionLocation>, StopRecord> {
        Ok(self
            .checked()
            .state_clause(name)
            .map(|clause| clause.body().root().location().clone()))
    }

    fn protocol(&self, name: &str) -> Option<&CheckedProtocol> {
        self.checked().protocol(name)
    }

    fn protocol_node_keys(&self, name: &str) -> Option<&CheckedProtocolNodeKeys> {
        self.checked().protocol_node_keys(name)
    }

    fn own_field_ordinal(&self, owner: &EffectiveId, name: &str) -> Option<usize> {
        self.checked().own_field_ordinal(owner, name)
    }

    fn selected_footprint(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        declaring: EffectiveId,
        operation: &OperationDeclaration,
        arguments: &[(String, EffectiveId)],
        reference_literals: &ReferenceLiterals,
        select: &dyn Fn(NodeKey) -> bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SymbolicFootprint, FootprintDerivationError> {
        derive_selected_footprint_with_reference_literals(
            self,
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
            reference_literals,
            select,
            bounds,
            storage,
        )
    }

    fn attempt_footprint_fallback(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        declaring: EffectiveId,
        operation: &OperationDeclaration,
        arguments: &[(String, EffectiveId)],
        reference_literals: &ReferenceLiterals,
        select: &dyn Fn(NodeKey) -> bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SymbolicFootprint, FootprintDerivationError> {
        derive_attempt_footprint_fallback_with_reference_literals(
            self,
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
            reference_literals,
            select,
            bounds,
            storage,
        )
    }

    fn footprint(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        (declaring, operation): (EffectiveId, &OperationDeclaration),
        arguments: &[(String, EffectiveId)],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SymbolicFootprint, FootprintDerivationError> {
        derive_footprint(
            self,
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
            bounds,
            storage,
        )
    }

    fn constraint_reads(
        &self,
        model: &StateModel,
        name: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Option<Result<BodyReads, FootprintDerivationError>> {
        let clause = self.state_clause(name)?;
        Some(
            derive_constraint_reads(self, model, clause, bounds, storage).map(|reads| BodyReads {
                reads,
                literals: reference_literals_of(clause.body().root()),
            }),
        )
    }

    fn holds_reads(
        &self,
        _model: &StateModel,
        _clause: &NodeKey,
        _position: usize,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<BodyReads, FootprintDerivationError> {
        Err(SOURCE_ROUTE_FOOTPRINT.into())
    }

    fn activation_guard_reads(
        &self,
        _model: &StateModel,
        _clause: &NodeKey,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Option<BodyReads>, FootprintDerivationError> {
        Err(SOURCE_ROUTE_FOOTPRINT.into())
    }

    fn slot_reads(
        &self,
        model: &StateModel,
        name: &str,
        parameters: &[(String, ValueType)],
        body: CheckedNode<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        derive_slot_reads(self, model, name, parameters, body, bounds, storage)
    }

    fn node_reads(
        &self,
        model: &StateModel,
        name: &str,
        parameters: &[(String, ValueType)],
        body: CheckedNode<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        derive_node_reads(self, model, name, parameters, body, bounds, storage)
    }

    fn atom_reads(
        &self,
        model: &StateModel,
        over: &(String, ValueType),
        condition: CheckedNode<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        derive_atom_reads(self, model, over, condition, bounds, storage)
    }

    fn guard_reads(
        &self,
        model: &StateModel,
        binders: &[(&str, &ValueType)],
        condition: CheckedNode<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        derive_guard_reads(self, model, binders, condition, bounds, storage)
    }
}

/// A package read's refusal as a footprint refusal at `what`; a stop stays a stop.
fn selection_footprint(
    failure: fsl_package_read::BareSelectionFailure,
    what: &'static str,
) -> FootprintDerivationError {
    crate::value::selection_stop(&failure).map_or_else(
        || FootprintRefusal::Unresolved { what }.into(),
        FootprintDerivationError::from,
    )
}

/// A projection that read, `None` for one that refused; a stop is returned.
fn selected<T>(
    read: Result<T, fsl_package_read::BareSelectionFailure>,
) -> Result<Option<T>, StopRecord> {
    match read {
        Ok(term) => Ok(Some(term)),
        Err(failure) => match crate::value::selection_stop(&failure)
            .map(crate::simulation::ExpansionFailure::from_stop)
        {
            Some(crate::simulation::ExpansionFailure::Stopped(record)) => Err(record),
            _ => Ok(None),
        },
    }
}

/// The refusal a package-route derivation raises on the source route, whose
/// input holds checked bodies and no package nodes.
const SOURCE_ROUTE_FOOTPRINT: FootprintRefusal = FootprintRefusal::Unresolved {
    what: "package form on the source route",
};

/// The refusal a footprint derivation over a source checked body raises on
/// the package route, whose input holds no such body.
const NO_SOURCE_FOOTPRINT: FootprintRefusal = FootprintRefusal::Unresolved {
    what: "source checked form on the package route",
};

type HyperLiteralRestrictions = (
    Vec<(EffectiveId, Vec<u8>)>,
    BTreeSet<super::reference_bindings::ReferenceLiteralKey>,
);

#[implements("FR-487-AC-13", "FR-1000-AC-10", "FR-940-AC-17")]
fn package_hyper_literal_restrictions(
    package: &BarePackage<'_>,
    clause: &CheckedHyperClause,
    mut package_components: Option<&mut BTreeMap<usize, Vec<usize>>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<HyperLiteralRestrictions, super::LettersRefusal> {
    let claim = clause
        .occurrence()
        .ok_or(super::LettersRefusal::HyperClauseOccurrenceMissing)?;
    let claim = OccurrenceKey::new(claim.node().clone(), claim.origin().clone());
    let mut literals = BTreeSet::new();
    let mut barred = BTreeSet::new();
    for (index, formula) in clause.formula().nodes().iter().enumerate() {
        if !matches!(
            formula,
            filament_checked::model::temporal::FormulaNode::Holds
        ) {
            continue;
        }
        let term = package
            .project_hyper_holds(&claim, index, bounds, storage)
            .map_err(super::LettersRefusal::PackageHyperReferenceProjection)?;
        if let Some(components) = package_components.as_deref_mut() {
            let reads: BTreeSet<_> = term.component_reads().values().copied().collect();
            components.insert(index, reads.into_iter().collect());
        }
        let mut index = 0;
        while let Some(kind) = term.projection().kind(index) {
            if let filament_checked::node::NodeKind::ReferenceLiteral {
                object_type,
                identity,
            } = kind
            {
                literals.insert((object_type.clone(), identity.clone()));
                if !term
                    .projection()
                    .location(index)
                    .is_some_and(|location| term.component_reads().contains_key(location))
                {
                    barred.insert(super::reference_bindings::ReferenceLiteralKey {
                        object_type: object_type.clone(),
                        identity: identity.clone(),
                    });
                }
            }
            index += 1;
        }
    }
    Ok((literals.into_iter().collect(), barred))
}

#[implements("FR-337-AC-11")]
fn collect_bare_temporal_literals(
    term: &fsl_package_read::BareClauseTerm,
    literals: &mut BTreeSet<(EffectiveId, Vec<u8>)>,
) {
    let projection = term.projection();
    let mut index = 0;
    while let Some(kind) = projection.kind(index) {
        if let filament_checked::node::NodeKind::ReferenceLiteral {
            object_type,
            identity,
        } = kind
        {
            literals.insert((object_type.clone(), identity.clone()));
        }
        index += 1;
    }
}

impl ModelEvaluator for BarePackage<'_> {
    fn matches_package_instance(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
    ) -> bool {
        std::ptr::eq(self.package(), package)
    }

    fn temporal_atom_classes(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
        claim: Option<&OccurrenceKey>,
        ctx: &mut EvalContext<'_>,
    ) -> crate::temporal::AtomClasses {
        if claim.is_some_and(|claim| claim.node() != key) {
            return crate::temporal::AtomClasses {
                values: Vec::new(),
                lease: None,
                stop: Some(crate::temporal::LetterStop::Fault(InternalFault::new(
                    "temporal.observed",
                    "package-claim-names-temporal-node",
                ))),
            };
        }
        let node = match self.temporal_clause_node(key, ctx.bounds(), ctx.builder()) {
            Ok(node) => node,
            Err(fsl_package_read::BareClauseRefusal::Stopped(stop)) => {
                let stop = match crate::temporal::portable(ctx, stop) {
                    Ok(record) => crate::temporal::LetterStop::Incomplete(record),
                    Err(filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::Allocation { requested_bytes },
                    )) => crate::temporal::LetterStop::Encoding(
                        fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                            requested: requested_bytes,
                        },
                    ),
                    Err(_) => crate::temporal::LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "package-temporal-node-stop",
                    )),
                };
                return crate::temporal::AtomClasses {
                    values: Vec::new(),
                    lease: None,
                    stop: Some(stop),
                };
            }
            Err(_) => {
                return crate::temporal::AtomClasses {
                    values: Vec::new(),
                    lease: None,
                    stop: Some(crate::temporal::LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "package-temporal-node-admitted",
                    ))),
                };
            }
        };
        let subject = match fsl_package_read::checked_views::temporal_subject(
            self.package(),
            node,
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok(Ok(subject)) => subject,
            Ok(Err(_)) => {
                return crate::temporal::AtomClasses {
                    values: Vec::new(),
                    lease: None,
                    stop: Some(crate::temporal::LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "package-temporal-subject-view-admitted",
                    ))),
                };
            }
            Err(stop) => {
                let stop = match crate::temporal::portable(ctx, stop) {
                    Ok(record) => crate::temporal::LetterStop::Incomplete(record),
                    Err(filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::Allocation { requested_bytes },
                    )) => crate::temporal::LetterStop::Encoding(
                        fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                            requested: requested_bytes,
                        },
                    ),
                    Err(_) => crate::temporal::LetterStop::Fault(InternalFault::new(
                        "temporal.observed",
                        "package-temporal-subject-view-stop",
                    )),
                };
                return crate::temporal::AtomClasses {
                    values: Vec::new(),
                    lease: None,
                    stop: Some(stop),
                };
            }
        };
        crate::temporal::checked_atom_classes_from_checked_ids(
            clause.formula().nodes(),
            subject.predicate_leaf_refs().iter().copied(),
            ctx,
        )
    }

    fn temporal_population_refusal(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
        claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
        count_for: &dyn Fn(&str, &str) -> Option<u64>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<filament_exact::Refusal>, AdmissionFailure> {
        use filament_contract_model::{CheckedOccurrence, CheckedOccurrenceRole};
        let declaration = self
            .temporal_clause_node(key, bounds, storage)
            .map_err(|refusal| match refusal {
                fsl_package_read::BareClauseRefusal::Stopped(stop) => AdmissionFailure::from(stop),
                _ => AdmissionFailure::Fault(InternalFault::new(
                    "temporal.population",
                    "clause-has-an-admitted-node",
                )),
            })?;
        let Some(row) = self
            .package()
            .temporal_clause_names()
            .into_iter()
            .flatten()
            .find(|row| {
                &row.declaration == declaration
                    && row.name.as_ref() == clause.name()
                    && claim.is_none_or(|claim| {
                        claim.node() == key
                            && claim.origin().role().as_str() == "claim"
                            && claim.origin().ordinal() == row.occurrence
                    })
            })
        else {
            // FR-402 temporal wrappers have no standalone claim in this table.
            return Ok(None);
        };
        let occurrence = CheckedOccurrence {
            role: CheckedOccurrenceRole::Claim,
            ordinal: row.occurrence,
        };
        let inventory = self
            .package()
            .clause_population_bounds(declaration, &occurrence)
            .ok_or_else(|| {
                AdmissionFailure::Fault(InternalFault::new(
                    "temporal.population",
                    "clause-has-an-admitted-bound-inventory",
                ))
            })?;
        crate::value::temporal_population_refusal(
            inventory.map(|bound| (bound.model, bound.population, bound.maximum)),
            count_for,
        )
        .map_err(AdmissionFailure::Fault)
    }

    #[implements("FR-531-AC-76")]
    fn evaluate_aggregate_component(
        &self,
        clause: &NodeKey,
        slot: &filament_contract_model::CheckedUseLocationSlot,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        context: Option<&OccurrenceKey>,
    ) -> Result<Option<Evaluation>, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_aggregate_component(
            self, clause, slot, over, captures, objects, ctx, context,
        )
    }
    #[implements("FR-940-AC-39")]
    fn evaluate_probability_predicate(
        &self,
        input: ProbabilityPredicateInput<'_, '_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_bare_probability_predicate(self, input)
    }

    fn package_state_graph_form(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        Option<fsl_semantics::source::PackageStateGraphForm>,
        crate::simulation::ExpansionFailure,
    > {
        match self.state_graph_claim_form(claim, bounds, storage) {
            Ok(form) => Ok(Some(form)),
            Err(fsl_package_read::BareClauseRefusal::Stopped(stop)) => {
                Err(crate::simulation::ExpansionFailure::from_stop(stop))
            }
            Err(fsl_package_read::BareClauseRefusal::Selection(failure)) => {
                crate::value::selection_stop(&failure)
                    .map(crate::simulation::ExpansionFailure::from_stop)
                    .map_or(Ok(None), Err)
            }
            Err(fsl_package_read::BareClauseRefusal::Pending { .. }) => Ok(None),
        }
    }

    fn evaluate_model_relation(
        &self,
        relation: &super::ModelRelationDescriptor,
        tuple: super::ModelRelationTuple<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::value::ModelRelationEvaluation, InternalFault> {
        crate::value::evaluate_model_relation_tuple(self, relation, tuple, ctx)
    }

    #[implements("FR-940-AC-39", "FR-940-AC-78")]
    fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        session: filament_eval::SessionLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseEvaluation, CallFailure> {
        crate::value::evaluate_bare_state_clause_with_session(
            self,
            clause,
            observations,
            types,
            session,
            ctx,
        )
    }

    #[implements("FR-940-AC-39", "FR-940-AC-78")]
    fn evaluate_clause_set(
        &self,
        clauses: &[(QualifiedName, &AdmittedObservations)],
        types: &filament_semantic_value::declaration::TypeEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseSetEvaluation, CallFailure> {
        crate::value::evaluate_clause_set(self, clauses, types, ctx)
    }

    fn evaluate_holds(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_holds(self, atom, over, captures, objects, ctx)
    }

    fn evaluate_package_capture(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_package_capture(
            self, clause, index, over, captures, objects, ctx,
        )
    }

    #[allow(clippy::too_many_arguments)] // each value is an explicit evaluation input
    fn evaluate_model_holds(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        crate::value::evaluate_bare_model_holds_with_types(
            self,
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            types,
            ctx,
        )
    }

    fn evaluate_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_guard(self, clause, over, objects, ctx)
    }

    fn evaluate_model_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_model_guard(
            self,
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            ctx,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_holds_for_use(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_holds_for_use(
            self, atom, over, captures, objects, ctx, claim,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_package_capture_for_use(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_package_capture_for_use(
            self, clause, index, over, captures, objects, ctx, claim,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_holds_for_use(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        crate::value::evaluate_bare_model_holds_for_use_with_types(
            self,
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            types,
            ctx,
            claim,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_guard_for_use(self, clause, over, objects, ctx, claim)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_model_guard_for_use(
            self,
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            ctx,
            claim,
        )
    }

    #[implements("FR-337-AC-11")]
    fn temporal_reference_literals(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<TemporalReferenceLiterals, StopRecord> {
        let mut literals = BTreeSet::new();
        let mut collect = |term: &fsl_package_read::BareClauseTerm| {
            collect_bare_temporal_literals(term, &mut literals);
        };
        for (index, formula) in clause.formula().nodes().iter().enumerate() {
            if matches!(
                formula,
                filament_checked::model::temporal::FormulaNode::Holds
            ) {
                if let Some(term) = selected(self.project_holds(key, index, bounds, storage))? {
                    collect(&term);
                }
            }
        }
        if let Some(Some(term)) = selected(self.project_guard(key, bounds, storage))? {
            collect(&term);
        }
        for index in 0..clause.captures().len() {
            if let Some(term) = selected(self.project_capture(key, index, bounds, storage))? {
                collect(&term);
            }
        }
        // Temporal clause terms have no component selector; unlike hyper
        // atoms, none of these roots is barred by the package projection.
        Ok((literals.into_iter().collect(), BTreeSet::new()))
    }

    fn evaluate_frame(
        &self,
        frame: &NodeKey,
        invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
        operations: &OperationTable,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::value::FrameEvaluation, CallFailure> {
        crate::bare::evaluate_frame(self, operations, frame, invocation, ctx)
    }

    fn evaluate_collection_write(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        field: &str,
        written: &CheckedClockWritten,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<WrittenCollection>, CallFailure> {
        CheckedPackageEvaluation::evaluate_collection_write(
            self,
            clause,
            observations,
            field,
            written,
            ctx,
        )
    }

    fn evaluate_post_targets(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        admitted: &dyn Fn(&PostField) -> bool,
        row_read: Option<(&TypeEnvironment, &crate::value::RowFieldRead<'_>)>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<PostTargets, CallFailure> {
        crate::value::bare_post_targets(self, clause, observations, admitted, row_read, ctx)
    }

    fn evaluate_hyper_holds(
        &self,
        clause: &CheckedHyperClause,
        atom: FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_hyper_holds(self, clause, atom, slots, components, ctx)
    }

    #[implements("FR-487-AC-13", "FR-940-AC-72")]
    fn hyper_reference_bindings(
        &self,
        clause: &CheckedHyperClause,
        system: &super::ModelSystem<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<super::ReferenceBindings, super::LettersRefusal> {
        let (mut literals, mut barred) =
            package_hyper_literal_restrictions(self, clause, None, bounds, storage)?;
        literals.retain(|(object_type, _)| system.model.type_key(object_type.clone()).is_some());
        barred.retain(|literal| system.model.type_key(literal.object_type.clone()).is_some());
        super::ReferenceBindings::with_literals(
            &system.reference_bindings,
            literals,
            barred,
            super::reference_bindings::ReferenceLiteralContext {
                model: &system.model,
                types: system.types,
                populations: &system.populations,
                universes: &system.universes,
                initial: &system.initial_base,
            },
            bounds,
            storage,
        )
        .map_err(super::LettersRefusal::ReferenceBindingsAdmission)
    }

    #[implements("FR-487-AC-13", "FR-940-AC-72")]
    fn hyper_reference_literals(
        &self,
        clause: &CheckedHyperClause,
        package_components: Option<&mut BTreeMap<usize, Vec<usize>>>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<(EffectiveId, Vec<u8>)>, super::LettersRefusal> {
        package_hyper_literal_restrictions(self, clause, package_components, bounds, storage)
            .map(|(literals, _)| literals)
    }

    #[implements("FR-487-AC-13", "FR-940-AC-72")]
    fn evaluate_bound_hyper_holds(
        &self,
        clause: &CheckedHyperClause,
        atom: FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        bindings: &[&super::ReferenceBindings],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        crate::value::evaluate_bare_hyper_holds_with_component_bindings(
            self, clause, atom, slots, components, bindings, ctx,
        )
    }

    fn evaluate_hyper_match(
        &self,
        clause: &CheckedHyperClause,
        part: crate::hyper::MatchPart,
        conjunct: usize,
        labels: &[crate::hyper::StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_step_predicate(self, clause, part, conjunct, labels, ctx)
    }

    #[implements("FR-940-AC-39")]
    fn evaluate_state_predicate(
        &self,
        predicate: &dyn StatePredicate,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, AdmissionFailure> {
        let fault = |invariant| AdmissionFailure::Fault(InternalFault::new("FR-940", invariant));
        let expression = predicate
            .package_expression()
            .ok_or_else(|| fault("package-timed-predicate-is-present"))?;
        let projected = self
            .project_timed_predicate(expression, ctx.bounds(), ctx.builder())
            .map_err(|failure| {
                crate::value::selection_stop(&failure).map_or_else(
                    || fault("timed-predicate-projection-is-admitted"),
                    AdmissionFailure::Stopped,
                )
            })?;
        let world = self.world(ctx.bounds(), ctx.builder()).map_err(|failure| {
            crate::value::selection_stop(&failure).map_or_else(
                || fault("timed-predicate-world-is-admitted"),
                AdmissionFailure::Stopped,
            )
        })?;
        if projected
            .projection()
            .has_unrepresented_types(types, ctx.bounds(), ctx.builder())?
        {
            return Err(fault("timed-predicate-types-have-runtime-representations"));
        }
        let mut bindings = Vec::new();
        bindings.resize_with(projected.projection().frame_slots(), || None);
        let values = over
            .filter(|_| projected.parameters().len() == further.len() + 1)
            .map(Value::Reference)
            .into_iter()
            .chain(further)
            .collect::<Vec<_>>();
        if values.len() != projected.parameters().len() {
            return Err(fault("timed-predicate-binding-count-matches-package-slots"));
        }
        for ((_, slot), value) in projected.parameters().iter().zip(values) {
            let Some(target) = bindings.get_mut(*slot) else {
                return Err(fault("timed-predicate-binder-slot-is-in-projection"));
            };
            *target = Some(value);
        }
        let bindings = bindings
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| fault("timed-predicate-projection-has-contiguous-slots"))?;
        crate::value::evaluate_bare_refinement_row_with_types(
            &world,
            types,
            projected.projection(),
            current,
            bindings,
            ctx,
        )
        .map_err(AdmissionFailure::Fault)
    }

    fn evaluate_state_predicate_at_absent_key(
        &self,
        _predicate: &dyn StatePredicate,
        _current: &ObjectEnvironment,
        _key: ObjectReference,
        _binding: String,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn state_graph_reads(
        &self,
        model: &StateModel,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: filament_checked::model::state_graph::PredicateRole,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BodyReads, FootprintDerivationError> {
        let unresolved = |failure| selection_footprint(failure, "state-graph predicate");
        let predicate = self
            .project_state_graph_predicate(claim, role, bounds, storage)
            .map_err(unresolved)?;
        let world = self.world(bounds, storage).map_err(unresolved)?;
        let over = predicate
            .parameters()
            .first()
            .map(|(_, slot)| *slot)
            .into_iter()
            .collect::<Vec<_>>();
        crate::value::package_term_reads(
            predicate.projection(),
            world.types(),
            model,
            &over,
            bounds,
            storage,
        )
    }

    #[implements("FR-940-AC-39")]
    fn evaluate_state_graph_predicate(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: filament_checked::model::state_graph::PredicateRole,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        let over = over.map_or(
            crate::value::StateGraphOver::None,
            crate::value::StateGraphOver::Bound,
        );
        crate::value::evaluate_bare_state_graph_predicate(
            self, types, claim, role, current, over, further, ctx,
        )
    }

    fn evaluate_state_graph_predicate_at_absent_key(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: filament_checked::model::state_graph::PredicateRole,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_bare_state_graph_predicate(
            self,
            types,
            claim,
            role,
            current,
            crate::value::StateGraphOver::Absent { key, binding },
            Vec::new(),
            ctx,
        )
    }

    fn evaluate_activation_guard(
        &self,
        _guard: &dyn StatePredicate,
        _current: &ObjectEnvironment,
        _bound: ObjectReference,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_activation_guard_at_absent_key(
        &self,
        _guard: &dyn StatePredicate,
        _current: &ObjectEnvironment,
        _key: ObjectReference,
        _binding: String,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_capture(
        &self,
        _capture: &dyn StatePredicate,
        _current: &ObjectEnvironment,
        _bindings: Vec<Value>,
        _absent: Option<(Vec<usize>, String)>,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_terminal_predicate(
        &self,
        predicate: TerminalWhen<'_>,
        current: &ObjectEnvironment,
        self_object: Option<ObjectReference>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        match predicate {
            TerminalWhen::Package(predicate) => crate::value::evaluate_bare_terminal_predicate(
                self,
                predicate,
                current,
                self_object,
                ctx,
            ),
            TerminalWhen::Source(_) => Err(SOURCE_FORM),
        }
    }

    fn evaluate_refinement_row(
        &self,
        _row: &CheckedRow,
        _current: &ObjectEnvironment,
        _bindings: Vec<Value>,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_history_update(
        &self,
        _row: &CheckedRow,
        _states: (&ObjectEnvironment, &ObjectEnvironment),
        _bindings: Vec<Value>,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_protocol_slot(
        &self,
        _body: &CheckedBody,
        _frame: Vec<Option<Value>>,
        _current: &ObjectEnvironment,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_package_protocol_slot(
        &self,
        slot: &ProtocolSlot,
        supply: &ProtocolSupply<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        // This engine path supplies its own generated binder values; public
        // CheckedPackageEvaluation ports retain mandatory FR-390 origins.
        crate::value::evaluate_generated_package_protocol_slot(self, slot, supply, ctx)
    }

    #[implements("FR-1048-AC-4")]
    fn package_protocol_proof(
        &self,
        repeat: &CheckedNodeId,
        kind: fsl_package_read::ProtocolProofKind,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<fsl_package_read::BareProtocolProof, fsl_package_read::BareSelectionFailure> {
        let key = self
            .node_key(repeat, bounds, storage)
            .map_err(|stop| {
                fsl_package_read::BareSelectionFailure::Slot(
                    fsl_package_read::SlotSelectionFailure::Stopped(stop),
                )
            })?
            .ok_or_else(|| {
                fsl_package_read::BareSelectionFailure::Slot(
                    fsl_package_read::SlotSelectionFailure::Fault(PACKAGE_FORM),
                )
            })?;
        self.select_protocol_proof(&key, kind, bounds, storage)
    }

    #[implements("FR-1048-AC-4")]
    fn evaluate_package_protocol_proof(
        &self,
        proof: &fsl_package_read::BareProtocolProof,
        supply: &ProtocolSupply<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        crate::value::evaluate_generated_package_protocol_proof(self, proof, supply, ctx)
    }

    #[implements("FR-895-AC-36")]
    fn evaluate_join_predicate(
        &self,
        function: &NodeKey,
        arguments: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_bare_join_predicate(self, function, arguments, ctx)
    }

    fn evaluate_reward(
        &self,
        _reward: &CheckedReward,
        _arguments: Vec<Value>,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn state_clause(&self, _name: &str) -> Option<&CheckedStateClause> {
        None
    }

    fn state_clause_location(
        &self,
        name: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<filament_semantic_value::location::ExpressionLocation>, StopRecord> {
        let Some(declarations) = selected(self.state_clause_declarations(bounds, storage))? else {
            return Ok(None);
        };
        let Some(declaration) = declarations
            .into_iter()
            .find(|declaration| declaration.name == name)
        else {
            return Ok(None);
        };
        let Some(clause) = selected(self.project_state_clause(
            &declaration.identity,
            &declaration.name,
            bounds,
            storage,
        ))?
        else {
            return Ok(None);
        };
        let projection = clause.projection();
        Ok(projection.location(projection.root()).cloned())
    }

    fn protocol(&self, _name: &str) -> Option<&CheckedProtocol> {
        None
    }

    fn package_protocol(
        &self,
        name: &str,
    ) -> Option<fsl_package_read::protocol_view::ProtocolExecutionView<'_>> {
        fsl_package_read::analysis_view::AnalysisView::protocol_execution_named(self, name)
            .ok()
            .flatten()
    }

    fn package_protocol_slot(
        &self,
        node: &CheckedNodeId,
        member: &str,
        index: Option<usize>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ProtocolSlot>, crate::simulation::ExpansionFailure> {
        let Some(node) = self
            .node_key(node, bounds, storage)
            .map_err(crate::simulation::ExpansionFailure::from_stop)?
        else {
            return Ok(None);
        };
        Ok(Some(ProtocolSlot {
            node,
            member: member.to_owned(),
            index,
        }))
    }

    fn package_protocol_slot_binders(
        &self,
        slot: &ProtocolSlot,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Vec<NodeKey>>, StopRecord> {
        let Some(chosen) = selected(self.select_protocol_slot(
            &fsl_package_read::ProtocolSlotDescriptor::new(
                slot.node.clone(),
                slot.member.clone(),
                slot.index,
            ),
            bounds,
            storage,
        ))?
        else {
            return Ok(None);
        };
        Ok(Some(
            chosen
                .sources()
                .iter()
                .map(|source| source.binder().to_owned())
                .collect(),
        ))
    }

    #[implements("FR-1048-AC-5")]
    fn package_protocol_node_reads(
        &self,
        model: &StateModel,
        name: &str,
        slot: &ProtocolSlot,
        over: Option<&NodeKey>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BodyReads, ProtocolNodeReadError> {
        let selected = self.select_protocol_slot(
            &fsl_package_read::ProtocolSlotDescriptor::new(
                slot.node.clone(),
                slot.member.clone(),
                slot.index,
            ),
            bounds,
            storage,
        )?;
        let projection = self.project_protocol_slot(&selected, bounds, storage)?;
        let parameters = selected
            .sources()
            .iter()
            .map(|source| {
                Ok((
                    source.name().to_owned(),
                    source
                        .value_type()
                        .checked_copy(bounds, storage)
                        .map_err(crate::simulation::ExpansionFailure::from_stop)?,
                ))
            })
            .collect::<Result<Vec<_>, crate::simulation::ExpansionFailure>>()?;
        let receivers = selected
            .sources()
            .iter()
            .filter(|source| Some(source.binder()) == over)
            .map(fsl_package_read::BareSource::index)
            .collect::<Vec<_>>();
        let world = self.world(bounds, storage)?;
        crate::value::package_node_reads(
            &projection,
            world.types(),
            model,
            name,
            (&parameters, &receivers),
            bounds,
            storage,
        )
        .map_err(ProtocolNodeReadError::Footprint)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-226-AC-13")]
    fn package_protocol_node_reads_diagnostic(
        &self,
        model: &StateModel,
        name: &str,
        world: &fsl_package_read::BareWorld,
        slot: &fsl_package_read::BareSlot,
        projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
        over: &NodeKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        Result<BodyReads, fsl_semantics::model::footprint::FootprintDerivationError>,
        InternalFault,
    > {
        use fsl_semantics::model::footprint::FootprintDerivationError;

        if !world.belongs_to(self) {
            return Err(InternalFault::new(
                "FR-533",
                "native-footprint-world-is-owned-by-admitted-package",
            ));
        }
        let allocation = |requested_bytes| FootprintDerivationError::Allocation { requested_bytes };
        let prepare = || -> Result<_, FootprintDerivationError> {
            let sources = slot.sources();
            // One parameter and at most one receiver per source, reserved
            // before either list grows and held until the reads are derived.
            let entry = std::mem::size_of::<(&str, &ValueType)>() + std::mem::size_of::<usize>();
            let bytes = sources.len().saturating_mul(entry);
            let _held = storage
                .reserve(filament_exact::length_amount(bytes))
                .map_err(FootprintDerivationError::from)?;
            let mut parameters = Vec::new();
            let mut receivers = Vec::new();
            parameters
                .try_reserve_exact(sources.len())
                .and_then(|()| receivers.try_reserve_exact(sources.len()))
                .map_err(|_| allocation(bytes))?;
            for source in sources {
                bounds.poll().map_err(FootprintDerivationError::from)?;
                parameters.push((source.name(), source.value_type()));
                if source.binder() == over {
                    receivers.push(source.index());
                }
            }
            crate::value::package_node_reads_diagnostic(
                projection,
                world.types(),
                model,
                name,
                (&parameters, &receivers),
                bounds,
                storage,
            )
        };
        Ok(prepare())
    }

    #[implements("FR-216-AC-6")]
    fn package_protocol_slot_reads(
        &self,
        model: &StateModel,
        name: &str,
        slot: &ProtocolSlot,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BodyReads, ProtocolNodeReadError> {
        let selected = self.select_protocol_slot(
            &fsl_package_read::ProtocolSlotDescriptor::new(
                slot.node.clone(),
                slot.member.clone(),
                slot.index,
            ),
            bounds,
            storage,
        )?;
        let projection = self.project_protocol_slot(&selected, bounds, storage)?;
        let parameters = selected
            .sources()
            .iter()
            .map(|source| {
                Ok((
                    source.name().to_owned(),
                    source
                        .value_type()
                        .checked_copy(bounds, storage)
                        .map_err(crate::simulation::ExpansionFailure::from_stop)?,
                ))
            })
            .collect::<Result<Vec<_>, crate::simulation::ExpansionFailure>>()?;
        let world = self.world(bounds, storage)?;
        crate::value::package_slot_reads(
            &projection,
            world.types(),
            model,
            name,
            &parameters,
            bounds,
            storage,
        )
        .map_err(ProtocolNodeReadError::Footprint)
    }

    fn package_node_key(
        &self,
        node: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<NodeKey>, crate::simulation::ExpansionFailure> {
        self.node_key(node, bounds, storage)
            .map_err(crate::simulation::ExpansionFailure::from_stop)
    }

    fn package_protocol_operation(
        &self,
        anchor: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<(EffectiveId, String)>, StopRecord> {
        Ok(selected(self.protocol_operation(anchor, bounds, storage))?
            .map(|operation| (operation.declaring, operation.operation)))
    }

    fn package_protocol_role_model(
        &self,
        model: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<EffectiveId>, StopRecord> {
        selected(self.protocol_role_model(model, bounds, storage))
    }

    fn package_protocol_parameter_type(
        &self,
        binder: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ValueType, fsl_package_read::BareSelectionFailure> {
        self.protocol_parameter_type(binder, bounds, storage)
    }

    #[implements("FR-1048-AC-5")]
    fn package_protocol_activation_record_type(
        &self,
        binder: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ValueType, fsl_package_read::BareSelectionFailure> {
        self.protocol_activation_record_type(binder, bounds, storage)
    }

    fn protocol_node_keys(&self, _name: &str) -> Option<&CheckedProtocolNodeKeys> {
        None
    }

    fn own_field_ordinal(&self, _owner: &EffectiveId, _name: &str) -> Option<usize> {
        None
    }

    fn selected_footprint(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        declaring: EffectiveId,
        operation: &OperationDeclaration,
        arguments: &[(String, EffectiveId)],
        reference_literals: &ReferenceLiterals,
        select: &dyn Fn(NodeKey) -> bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SymbolicFootprint, FootprintDerivationError> {
        package_footprint(
            self,
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
            reference_literals,
            select,
            bounds,
            storage,
        )
    }

    fn attempt_footprint_fallback(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        declaring: EffectiveId,
        operation: &OperationDeclaration,
        arguments: &[(String, EffectiveId)],
        reference_literals: &ReferenceLiterals,
        select: &dyn Fn(NodeKey) -> bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SymbolicFootprint, FootprintDerivationError> {
        package_footprint(
            self,
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
            reference_literals,
            select,
            bounds,
            storage,
        )
    }

    fn footprint(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        (declaring, operation): (EffectiveId, &OperationDeclaration),
        arguments: &[(String, EffectiveId)],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SymbolicFootprint, FootprintDerivationError> {
        package_footprint(
            self,
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
            &ReferenceLiterals::new(),
            &|_| true,
            bounds,
            storage,
        )
    }

    fn constraint_reads(
        &self,
        model: &StateModel,
        name: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Option<Result<BodyReads, FootprintDerivationError>> {
        let declarations = match self.state_clause_declarations(bounds, storage) {
            Ok(declarations) => declarations,
            Err(failure) => return Some(Err(selection_refusal(name, failure))),
        };
        let declaration = declarations
            .into_iter()
            .find(|declaration| declaration.name == name)?;
        Some(
            projected_clause(self, declaration, bounds, storage).and_then(|clause| {
                let world = self
                    .world(bounds, storage)
                    .map_err(|failure| selection_footprint(failure, "package world"))?;
                crate::value::package_constraint_reads(
                    world.types(),
                    model,
                    &clause,
                    bounds,
                    storage,
                )
            }),
        )
    }

    #[implements("FR-337-AC-11")]
    #[allow(clippy::too_many_arguments)]
    fn evaluate_model_capture(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &super::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
        consuming: Option<&OccurrenceKey>,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        crate::value::evaluate_bare_model_capture(
            self,
            clause,
            index,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            ctx,
            consuming,
        )
    }

    #[implements("FR-337-AC-14")]
    fn capture_reads(
        &self,
        model: &StateModel,
        clause: &NodeKey,
        index: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BodyReads, FootprintDerivationError> {
        let term = self
            .project_capture(clause, index, bounds, storage)
            .map_err(|failure| selection_refusal("capture", failure))?;
        let world = self
            .world(bounds, storage)
            .map_err(|failure| selection_footprint(failure, "package world"))?;
        let receivers = receiver_slots(term.binders(), |_| true);
        crate::value::package_guard_reads(
            term.projection(),
            world.types(),
            model,
            &receivers,
            bounds,
            storage,
        )
    }

    #[implements("FR-337-AC-12")]
    fn package_captured_reads(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<usize>, FootprintDerivationError> {
        let mut reads = std::collections::BTreeSet::new();
        for (position, node) in clause.formula().nodes().iter().enumerate() {
            if !matches!(node, filament_checked::model::temporal::FormulaNode::Holds) {
                continue;
            }
            let term = self
                .project_holds(key, position, bounds, storage)
                .map_err(|failure| selection_refusal("holds", failure))?;
            for (_, binder) in term.binders() {
                if let ClauseBinder::Capture(index) = binder {
                    reads.insert(*index);
                }
            }
        }
        Ok(reads.into_iter().collect())
    }

    fn holds_reads(
        &self,
        model: &StateModel,
        clause: &NodeKey,
        position: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BodyReads, FootprintDerivationError> {
        let term = self
            .project_holds(clause, position, bounds, storage)
            .map_err(|failure| selection_refusal("holds", failure))?;
        let world = self
            .world(bounds, storage)
            .map_err(|failure| selection_footprint(failure, "package world"))?;
        let over = receiver_slots(term.binders(), |binder| binder == ClauseBinder::Over);
        crate::value::package_term_reads(
            term.projection(),
            world.types(),
            model,
            &over,
            bounds,
            storage,
        )
    }

    fn activation_guard_reads(
        &self,
        model: &StateModel,
        clause: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<BodyReads>, FootprintDerivationError> {
        let Some(term) = self
            .project_guard(clause, bounds, storage)
            .map_err(|failure| selection_refusal("guard", failure))?
        else {
            return Ok(None);
        };
        let world = self
            .world(bounds, storage)
            .map_err(|failure| selection_footprint(failure, "package world"))?;
        let receivers = receiver_slots(term.binders(), |binder| {
            matches!(binder, ClauseBinder::Over | ClauseBinder::Trigger)
        });
        crate::value::package_guard_reads(
            term.projection(),
            world.types(),
            model,
            &receivers,
            bounds,
            storage,
        )
        .map(Some)
    }

    fn slot_reads(
        &self,
        _model: &StateModel,
        _name: &str,
        _parameters: &[(String, ValueType)],
        _body: CheckedNode<'_>,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        Err(NO_SOURCE_FOOTPRINT.into())
    }

    fn node_reads(
        &self,
        _model: &StateModel,
        _name: &str,
        _parameters: &[(String, ValueType)],
        _body: CheckedNode<'_>,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        Err(NO_SOURCE_FOOTPRINT.into())
    }

    fn atom_reads(
        &self,
        _model: &StateModel,
        _over: &(String, ValueType),
        _condition: CheckedNode<'_>,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        Err(NO_SOURCE_FOOTPRINT.into())
    }

    fn guard_reads(
        &self,
        _model: &StateModel,
        _binders: &[(&str, &ValueType)],
        _condition: CheckedNode<'_>,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError> {
        Err(NO_SOURCE_FOOTPRINT.into())
    }
}

/// The local slots of a projected clause term whose binder `reads_as_receiver`
/// selects. A package term gives frame slots only to the binders it reads, so
/// the receiver is found by the binder, never by a fixed slot.
fn receiver_slots(
    binders: &[(usize, ClauseBinder)],
    reads_as_receiver: impl Fn(ClauseBinder) -> bool,
) -> Vec<usize> {
    binders
        .iter()
        .filter(|(_, binder)| reads_as_receiver(*binder))
        .map(|(slot, _)| *slot)
        .collect()
}

/// A package-route footprint refusal for a fact the package does not hold.
fn unresolved_package(what: &'static str) -> FootprintRefusal {
    FootprintRefusal::Unresolved { what }
}

/// The refusal of a package node that does not project: a form with no
/// footprint rule is unsupported as the source route reports it; any other
/// selection failure leaves the node unresolved. A stop stays a stop.
fn selection_refusal(
    clause: &str,
    failure: fsl_package_read::BareSelectionFailure,
) -> FootprintDerivationError {
    if let Some(stop) = crate::value::selection_stop(&failure) {
        return FootprintDerivationError::from(stop);
    }
    match failure {
        fsl_package_read::BareSelectionFailure::Unsupported(_) => {
            FootprintRefusal::UnsupportedForm {
                clause: clause.to_owned(),
                form: "package expression form",
            }
            .into()
        }
        _ => unresolved_package("package node").into(),
    }
}

/// `declaration`'s body projected from the package's nodes.
fn projected_clause(
    package: &BarePackage<'_>,
    declaration: fsl_package_read::BareStateClauseDeclaration,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<crate::value::ProjectedClause, FootprintDerivationError> {
    let clause = package
        .project_state_clause(&declaration.identity, &declaration.name, bounds, storage)
        .map_err(|failure| selection_refusal(&declaration.name, failure))?;
    Ok(crate::value::ProjectedClause {
        declaration,
        clause,
    })
}

/// FR-155 "Derivation" over the package route: the footprint of `operation`
/// from the state clauses the package names for it, `select` admitting each
/// by its node key, by the derivation the source route runs.
#[allow(
    clippy::too_many_arguments,
    reason = "the footprint derivation takes the operation, its receiver identities, arguments, literals and selector"
)]
fn package_footprint(
    package: &BarePackage<'_>,
    model: &StateModel,
    receiver_type: EffectiveId,
    declaring: EffectiveId,
    operation: &OperationDeclaration,
    arguments: &[(String, EffectiveId)],
    reference_literals: &ReferenceLiterals,
    select: &dyn Fn(NodeKey) -> bool,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<SymbolicFootprint, FootprintDerivationError> {
    let world = package
        .world(bounds, storage)
        .map_err(|failure| selection_footprint(failure, "package world"))?;
    let mut clauses = Vec::new();
    for declaration in package
        .state_clause_declarations(bounds, storage)
        .map_err(|failure| selection_footprint(failure, "state clause declarations"))?
    {
        let anchored = declaration.operation.as_ref().is_some_and(|owner| {
            owner.declaring == declaring && owner.operation == operation.name()
        });
        if anchored && select(declaration.identity.clone()) {
            clauses.push(projected_clause(package, declaration, bounds, storage)?);
        }
    }
    crate::value::package_operation_footprint(
        (world.types(), model),
        &clauses,
        reference_literals,
        fsl_semantics::model::footprint::PackageOperation {
            receiver_type,
            declaring,
            operation,
            arguments,
        },
        select,
        bounds,
        storage,
    )
}

/// The checked predicate of `role` of the source package's state-graph claim
/// at `claim`: a written one, which the port evaluates.
fn source_predicate<'p>(
    package: &'p CheckedPackage,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    role: filament_checked::model::state_graph::PredicateRole,
) -> Result<&'p filament_checked::model::state_graph::CheckedPredicateBody, InternalFault> {
    let fault = |cause: &'static str| InternalFault::new("FR-940", cause);
    let claim = package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|held| held.occurrence() == Some(claim))
        .ok_or_else(|| fault("state-graph-claim-is-in-the-package"))?;
    let (from, target) = claim.form().node_predicates();
    let predicate = match role {
        PredicateRole::From => from,
        PredicateRole::Target => Some(target),
    };
    predicate
        .and_then(|predicate| predicate.predicate_body())
        .ok_or_else(|| fault("state-graph-predicate-is-written"))
}

include!("input_tests.rs");
