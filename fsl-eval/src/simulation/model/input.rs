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
//! ([`PackageModelInput::of`], FR-940); it never builds a `CheckedGraph`, and
//! a node whose package form is not read yet refuses the input with a typed
//! [`PendingPackageForm`] rather than being left out.

use std::collections::BTreeSet;

use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::probabilistic::CheckedProbabilisticModel;
use filament_checked::model::refinement::CheckedRow;
use filament_checked::model::temporal::{CheckedTemporalClause, FormulaNodeId};
use filament_eval::{CallFailure, Evaluation};
use filament_exact::{EffectiveId, Meter, NodeKey, ObjectReference, Value, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package::{
    BarePackage, CheckedNodeId, CheckedPackage, ClauseBinder, PackageTerminalDeclaration,
    TerminalResolveRefusal, UnreadModelForm,
};
use fsl_semantics::model::clause_observation::Observation;
use fsl_semantics::model::domain_package::DomainPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{AdmittedObservations, ModelSelections};
use fsl_semantics::model::operation::{OperationDeclaration, OperationTable};
use fsl_semantics::model::state::StateModel;
use fsl_semantics::source::footprint::{
    derive_atom_reads, derive_attempt_footprint_fallback_with_reference_literals,
    derive_constraint_reads, derive_footprint, derive_guard_reads, derive_node_reads,
    derive_selected_footprint_with_reference_literals, derive_slot_reads, reference_literals_of,
    FootprintRefusal, ReferenceLiterals, SymbolicFootprint, SymbolicLocation,
};
use fsl_semantics::source::{CheckedBody, CheckedNode, CheckedProtocolNodeKeys};
use fsl_semantics::StatePredicate;
// Remaining evaluator families are migrated in their own batches; their FSL
// source adapters stay checker-owned until those projections are wired.
use fsl_semantics::source::{
    CheckedProbabilisticModel as SourceProbabilisticModel, CheckedProtocol, CheckedStateClause,
    CheckedTerminalPredicate, EnumBinding, ModelTimeSource, PredicateRole, Reward, TimedModel,
    VariantTypeDeclaration, Written,
};
use ix_trace_rs::implements;

use crate::value::{
    CheckedPackageEvaluation, ClauseEvaluation, ClauseSetEvaluation, PostTargets, ProtocolSlot,
    ProtocolSlotEvaluation, ProtocolSupply, QualifiedName, WrittenCollection,
};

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
    Selection(Box<fsl_package::BareSelectionFailure>),
    /// A projected expression has no footprint rule.
    #[error(transparent)]
    Footprint(#[from] FootprintRefusal),
}

impl From<fsl_package::BareSelectionFailure> for ProtocolNodeReadError {
    fn from(failure: fsl_package::BareSelectionFailure) -> Self {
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
    Package(&'a fsl_package::BareTerminalPredicate),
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
    pub variant_types: &'a [VariantTypeDeclaration],
    /// The package's enumerations, which a value's canonical form names.
    pub enums: &'a [EnumBinding],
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
    pub timed_models: &'a [TimedModel],
    /// The authenticated declaration table of the clock places, which a
    /// `Reference<Clock>` identity is validated and enumerated against;
    /// `None` when the route supplies no table.
    pub clock_declarations:
        Option<&'a fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable>,
    /// The model time sources (FR-230).
    pub time_sources: &'a [ModelTimeSource],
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
    /// The source package the tables were read from; `None` on the package
    /// route.
    pub source: Option<&'a CheckedPackage>,
    /// The admitted package the tables were read from on the package route;
    /// `None` on the source route (FR-940).
    pub admitted: Option<&'a fsl_package::CheckedPackageV2>,
    /// On the source route, the run's strict read of [`Self::source`]'s own
    /// emission, which a root lookup borrows; `None` where the run holds no
    /// such read.
    pub source_read: Option<fsl_package::SourceRead<'a>>,
    normalized_models: Option<std::sync::Arc<Vec<fsl_semantics::model::intake::NormalizedModel>>>,
    reference_budget: Option<ReferenceBudget>,
    /// Retain the constructor's owner so replay can reject mixed public tables.
    package_owner: Option<&'a PackageModelInput<'a>>,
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
    Package(Box<fsl_package::protocol_view::ProtocolExecutionView<'a>>),
}

/// The original invocation's native-join ledger and identity ceiling.
/// Cloning its shared handle does not clone or reset the ledger.
pub type ReferenceBudget = (
    std::sync::Arc<std::sync::Mutex<fsl_package::NativeJoinBudget>>,
    filament_semantic_value::identity_limits::IdentityLimits,
);

impl<'a> ModelCheckInput<'a> {
    /// The original checked identity of a selectable current-state constraint.
    pub fn constraint_node(&self, name: &str) -> Option<NodeKey> {
        self.state_clauses
            .iter()
            .find(|clause| clause.name == name && !clause.invariant && clause.operation.is_none())
            .map(|clause| clause.identity.clone())
    }

    /// Carry the invocation's original native-join ledger and identity ceiling
    /// to every runtime cloned from this input. Resource metadata grants no
    /// declaration or evaluator authority.
    #[must_use]
    pub fn with_reference_budget(
        mut self,
        budget: std::sync::Arc<std::sync::Mutex<fsl_package::NativeJoinBudget>>,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Self {
        self.reference_budget = Some((budget, identity));
        self
    }

    /// The same original ledger and identity policy supplied by the operation.
    pub fn reference_budget(
        &self,
    ) -> Option<(
        &std::sync::Arc<std::sync::Mutex<fsl_package::NativeJoinBudget>>,
        filament_semantic_value::identity_limits::IdentityLimits,
    )> {
        self.reference_budget
            .as_ref()
            .map(|(budget, identity)| (budget, *identity))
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
    pub fn source(package: &'a CheckedPackage) -> Self {
        let graph = package.graph();
        let scope = graph.scope();
        Self {
            types: scope.types(),
            variant_types: scope.variant_types(),
            enums: scope.enums(),
            enum_members: None,
            operations: scope.operations(),
            model_selections: graph.model_selections(),
            source_packages: graph.source_packages(),
            timed_models: graph.timed_models(),
            clock_declarations: Some(graph.clock_declaration_table()),
            time_sources: graph.time_sources(),
            probabilistic: graph.evaluator_probabilistic_model(),
            source_probabilistic: Some(graph.probabilistic_model()),
            state_clauses: graph
                .state_clauses()
                .iter()
                .map(|clause| StateClauseEntry {
                    name: clause.name().to_owned(),
                    identity: clause.identity(),
                    claim: clause.claim().clone(),
                    context: clause.context(),
                    operation: clause.operation().map(|operation| {
                        (
                            operation.declaring.clone(),
                            operation.declaration.name().to_owned(),
                        )
                    }),
                    observation: clause.observation(),
                    invariant: clause.kind()
                        == filament_semantic_value::temporal::StateClauseKind::Invariant,
                })
                .collect(),
            terminals: fsl_package::resolve_terminals(package).map(|terminals| {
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
            source: Some(package),
            admitted: None,
            source_read: None,
            normalized_models: None,
            reference_budget: None,
            package_owner: None,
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
    pub fn terminal_keys(&self) -> fsl_semantics::source::TerminalKeys {
        fsl_semantics::source::TerminalKeys::of(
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
                    fsl_package::protocol_view::clause_activation_trigger(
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
        let selections = ModelSelections::new(self.model_selections, self.source_packages)
            .with_clock_places(self.timed_models);
        match self.clock_declarations {
            Some(table) => selections.with_clock_declaration_table(table),
            None => selections,
        }
    }

    /// Prepare once before cloning an input for scoped systems or probability
    /// workers. A source input needs no prebuilt owner or strict emission.
    ///
    /// # Errors
    /// Preserves the ordinary normalization and original owner-meter refusal.
    #[implements("FR-940-AC-61")]
    pub fn prepare_normalized_models(
        &mut self,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    ) -> Result<(), fsl_semantics::model::observation::AdmissionFailure> {
        if self.normalized_models.is_none() {
            self.normalized_models = Some(StateModel::prepare_normalized_models(
                self.model_inputs(),
                packages,
                limits,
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
    pub fn timed_model(&self, model: &str) -> Option<&'a TimedModel> {
        let mut found = self
            .timed_models
            .iter()
            .filter(|timed| timed.model() == model);
        let only = found.next()?;
        found.next().is_none().then_some(only)
    }

    /// The timed model of the model alias `model` on the package
    /// `package`.
    pub fn timed_model_in(&self, model: &str, package: &str) -> Option<&'a TimedModel> {
        self.timed_models
            .iter()
            .find(|timed| timed.model() == model && timed.model_node().package() == package)
    }

    /// The source package, for an engine that has no package form yet
    /// (the SMT encoding); `None` on the package route.
    pub fn source_package(&self) -> Option<&'a CheckedPackage> {
        self.source
    }

    /// The checked-source owner while this input's model/type authority and
    /// evaluator still borrow its genuine tables. This checks authority for
    /// reference conversion; it does not admit a byte package or a snapshot.
    #[implements("FR-940-AC-61")]
    pub fn reference_source_owner(&self) -> Option<&'a CheckedPackage> {
        self.source.filter(|source| {
            let graph = source.graph();
            let scope = graph.scope();
            self.admitted.is_none()
                && self.package_owner.is_none()
                && self.enum_members.is_none()
                && std::ptr::eq(self.types, scope.types())
                && std::ptr::eq(self.variant_types, scope.variant_types())
                && std::ptr::eq(self.enums, scope.enums())
                && std::ptr::eq(self.operations, scope.operations())
                && std::ptr::eq(self.model_selections, graph.model_selections())
                && std::ptr::eq(self.source_packages, graph.source_packages())
                && std::ptr::eq(self.timed_models, graph.timed_models())
                && std::ptr::eq(self.time_sources, graph.time_sources())
                && self
                    .clock_declarations
                    .is_some_and(|table| std::ptr::eq(table, graph.clock_declaration_table()))
                && std::ptr::addr_eq(self.evaluator, *source as &dyn ModelEvaluator)
        })
    }

    /// The admitted package of the package route (FR-940); `None` on the
    /// source route.
    pub fn admitted_package(&self) -> Option<&'a fsl_package::CheckedPackageV2> {
        self.admitted
    }

    /// The bare owner of this input, only while all execution tables and the
    /// evaluator still belong to that owner. Modified or mixed inputs refuse.
    pub fn package_owner(&self) -> Option<&'a PackageModelInput<'a>> {
        self.package_owner.filter(|owner| owner.owns_input(self))
    }
}

/// Why the package route built no model-check input (FR-940).
#[derive(Debug, thiserror::Error)]
pub enum PendingPackageForm {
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
    World(fsl_package::BareSelectionFailure),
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
    SourceModel(fsl_package::SourceModelFault),
    /// The package's `probabilistic` nodes do not read (FSL FR-740).
    #[error("the package's probabilistic nodes are not readable: {0}")]
    ProbabilisticNodes(fsl_package::ProbabilisticReadFault),
    /// The clause function of a `reward` node does not project: its types or
    /// equality are not readable from the package, or no function is at the
    /// node.
    #[error("the package's reward does not project: {0:?}")]
    Reward(fsl_package::BareSelectionFailure),
    /// The package's random parameters and workloads do not rebuild against
    /// the selected domain packages (FSL FR-740).
    #[error("the package's probabilistic model does not rebuild: {0}")]
    Probabilistic(fsl_semantics::source::PackageProbabilisticRefusal),
}

/// Why the package route built no package form of a temporal clause (FR-940).
#[derive(Debug, thiserror::Error)]
pub enum PendingClauseForm {
    /// Exact clause-use projection retains its original native or source refusal.
    #[error(transparent)]
    Use(fsl_package::BareClauseFormRefusal),
    /// The original invocation ledger is absent or cannot be borrowed after poisoning.
    #[error("the original native join budget is unavailable")]
    BudgetUnavailable,
    /// The clause's facts were not read from the package.
    #[error("the package form of the clause was not read: {0:?}")]
    Read(fsl_package::BareClauseRefusal),
    /// The facts read do not rebuild the clause.
    #[error("the package form of the clause was not built: {0}")]
    Build(fsl_semantics::source::PackageClauseRefusal),
}

impl PendingClauseForm {
    /// The fact the clause carries that its package form does not read yet,
    /// with the node that carries it, when that is why no form was built
    /// (FR-940): a fairness set, an interval, an aggregate atom, a shared
    /// formula node, a profile other than the infinite-trace one or a
    /// capture.
    pub fn pending_fact(&self) -> Option<(&'static str, &fsl_package::CheckedNodeId)> {
        match self {
            Self::Read(fsl_package::BareClauseRefusal::Pending { fact, node }) => {
                Some((fact, node))
            }
            Self::Read(fsl_package::BareClauseRefusal::Selection(_))
            | Self::Build(_)
            | Self::Use(_)
            | Self::BudgetUnavailable => None,
        }
    }
}

/// What the package route reads to rebuild a package's probabilistic model: the
/// declarations, the selected domain packages' model and operations, and the
/// model itself.
struct ProbabilisticParts {
    world: fsl_package::BareWorld,
    model: StateModel,
    model_selections: Vec<DomainPackageRef>,
    operations: OperationTable,
    probabilistic: SourceProbabilisticModel,
    unit_names: std::collections::BTreeMap<String, filament_exact::UnitId>,
    clock_declarations:
        Option<fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable>,
}

impl ProbabilisticParts {
    /// With `source_objects`, the unit's own object types are declared in the
    /// type environment and their rebuilt source packages are selected beside
    /// the domain packages (FSL FR-740 "Source objects").
    #[implements("FR-940-AC-61", "FR-1044-AC-16", "FR-106-AC-72")]
    fn read(
        package: &BarePackage<'_>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        cancel: &filament_exact::Cancel,
        source_objects: bool,
        mut native_budget: Option<&mut fsl_package::NativeJoinBudget>,
    ) -> Result<Self, PendingPackageForm> {
        let mut world = if let Some(budget) = native_budget.as_deref_mut() {
            if source_objects {
                package.world_with_source_objects_and_native_budget(budget)
            } else {
                package.world_with_native_budget(budget)
            }
        } else if source_objects {
            package.world_with_source_objects()
        } else {
            package.world()
        }
        .map_err(PendingPackageForm::World)?;
        let model_selections = fsl_package::AnalysisView::model_selections(package);
        let source = if source_objects {
            package
                .source_model()
                .map_err(PendingPackageForm::SourceModel)?
        } else {
            fsl_package::SourceModel::default()
        };
        let mut selections = model_selections.clone();
        selections.extend(
            source
                .packages
                .iter()
                .map(|source| source.model_selection.clone()),
        );
        let clock_table = clock_table_of(package.clock_declaration_table())?;
        let model_inputs = ModelSelections::new(&selections, &source.packages);
        let model_inputs = match clock_table.as_ref() {
            Some(table) => model_inputs.with_clock_declaration_table(table),
            None => model_inputs,
        };
        let mut model =
            StateModel::new_retaining(model_inputs, world.types(), packages, normalization)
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
        world
            .read_state_object_types(&mut model, &unit_names, cancel, native_budget)
            .map_err(|failure| match failure {
                fsl_package::BareStateObjectFailure::Native(failure) => PendingPackageForm::World(
                    fsl_package::BareSelectionFailure::NativeJoin(failure),
                ),
                fsl_package::BareStateObjectFailure::Types(
                    fsl_semantics::model::state::StateObjectTypesFailure::Admission(failure),
                ) => PendingPackageForm::Model(failure),
                fsl_package::BareStateObjectFailure::Types(
                    fsl_semantics::model::state::StateObjectTypesFailure::Assembly(refusal),
                ) => PendingPackageForm::Operations(refusal),
            })?;
        let operations = model
            .operation_table(&unit_names)
            .map_err(PendingPackageForm::Operations)?;
        let nodes = package
            .probabilistic()
            .map_err(PendingPackageForm::ProbabilisticNodes)?;
        // A probabilistic node is rebuilt only over an operation whose
        // parameter types the rows spell readably.
        if let Some(unread) = source.unread_named(&nodes) {
            return Err(PendingPackageForm::SourceModel(
                fsl_package::SourceModelFault::UnreadParameter {
                    operation: format!("{}::{}", unread.object, unread.operation),
                    parameter: unread.parameter.clone(),
                    node: unread.node.clone(),
                },
            ));
        }
        let probabilistic = model
            .probabilistic_model(&operations, &nodes)
            .map_err(PendingPackageForm::Probabilistic)?;
        Ok(Self {
            world,
            model,
            model_selections,
            operations,
            probabilistic,
            unit_names,
            clock_declarations: clock_table,
        })
    }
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
    world: fsl_package::BareWorld,
    projected: Vec<crate::value::ProjectedReward>,
}

impl PackageRewards {
    fn of(
        package: &BarePackage<'_>,
        world: fsl_package::BareWorld,
        model: &SourceProbabilisticModel,
    ) -> Result<Self, PendingPackageForm> {
        let projected = model
            .read_rewards()
            .iter()
            .map(|reward| {
                crate::value::ProjectedReward::of(package, reward)
                    .map_err(PendingPackageForm::Reward)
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
    pub(crate) fn world(&self) -> &fsl_package::BareWorld {
        &self.world
    }
}

/// The package route's model-check input, built once from a
/// [`BarePackage`]'s admitted nodes (FR-940): it owns the tables it read and
/// lends them as a [`ModelCheckInput`].
pub struct PackageModelInput<'p> {
    package: &'p BarePackage<'p>,
    world: std::sync::Arc<fsl_package::BareWorld>,
    model: StateModel,
    model_selections: Vec<DomainPackageRef>,
    operations: OperationTable,
    probabilistic: CheckedProbabilisticModel,
    source_probabilistic: SourceProbabilisticModel,
    rewards: PackageRewards,
    terminals: Vec<fsl_package::BareTerminal>,
    state_clauses: Vec<StateClauseEntry>,
    timed_models: Vec<TimedModel>,
    time_sources: Vec<ModelTimeSource>,
    /// The package's original clock declaration table, when it reads one.
    clock_declarations:
        Option<fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable>,
    reference_budget: Option<ReferenceBudget>,
}

impl<'p> PackageModelInput<'p> {
    /// Carry the already consumed invocation ledger into package runtimes.
    #[must_use]
    pub fn with_reference_budget(
        mut self,
        budget: std::sync::Arc<std::sync::Mutex<fsl_package::NativeJoinBudget>>,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Self {
        self.reference_budget = Some((budget, identity));
        self
    }
    /// Borrow the world constructed by this input's original admission.
    /// No declaration, type environment or budget is rebuilt for mapping rows.
    pub fn refinement_world(&self) -> &fsl_package::BareWorld {
        &self.world
    }

    /// Retain the original immutable package world as the model's real type
    /// environment owner.
    #[implements("FR-533-AC-6")]
    pub fn refinement_world_owner(&self) -> &std::sync::Arc<fsl_package::BareWorld> {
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
    /// those packages ([`fsl_semantics::check::model_operation_table`]), so a
    /// step applies the operations and effects the source route applies.
    ///
    /// Its random parameters and workloads are the ones the package's
    /// `probabilistic` nodes carry, rebuilt as S3 records them against the
    /// selected domain packages (FSL FR-740), and its rewards are the ones
    /// its `reward` nodes carry, evaluated through their clause functions. It
    /// carries no claim of the model. A dense time source with a source-owned
    /// base Time dimension, a non-affine unit whose source-owned conversion
    /// chain resolves to that dimension, and direct clock fields outside
    /// collection slots is read into delay tables; other timed forms refuse
    /// the input.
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
    pub fn of(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_trace_input(
            package,
            packages,
            normalization,
            &filament_exact::Cancel::new(),
            false,
            false,
            None,
        )
    }

    /// [`Self::of`] under the request's own `cancel`: the state-machine and
    /// process object types are declared against the model's retained
    /// allowance, stop when `cancel` trips, and are charged to `native_budget`
    /// when the caller holds an invocation ledger.
    ///
    /// # Errors
    ///
    /// As [`Self::of`].
    #[implements("FR-940-AC-67")]
    pub fn of_cancellable(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        cancel: &filament_exact::Cancel,
        native_budget: Option<&mut fsl_package::NativeJoinBudget>,
    ) -> Result<Self, PendingPackageForm> {
        let input = Self::of_trace_input(
            package,
            packages,
            normalization,
            cancel,
            false,
            false,
            native_budget,
        )?;
        // A value-invariant run reads every object type's attributes.
        input
            .model
            .require_object_attributes()
            .map_err(|failure| match failure {
                fsl_semantics::model::state::StateObjectTypesFailure::Admission(failure) => {
                    PendingPackageForm::Model(failure)
                }
                fsl_semantics::model::state::StateObjectTypesFailure::Assembly(refusal) => {
                    PendingPackageForm::Operations(refusal)
                }
            })?;
        Ok(input)
    }

    /// [`Self::of`] using the invocation's cumulative native ledger for the
    /// package world's actual type-environment work.
    #[implements("FR-1044-AC-16")]
    pub fn of_with_native_budget(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_trace_input(
            package,
            packages,
            normalization,
            &filament_exact::Cancel::new(),
            false,
            false,
            Some(budget),
        )
    }

    /// Build the existing model input for selected admitted protocol refinements.
    /// Only their authenticated, redundant Boolean transition rows may join
    /// the original model-operation clauses; ordinary intake remains strict.
    #[implements("FR-630-AC-13")]
    pub fn of_protocol_refinements_cancellable(
        package: &'p BarePackage<'p>,
        refinements: &[fsl_package::RefinementView<'p>],
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        cancel: &filament_exact::Cancel,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Self, PendingPackageForm> {
        let input = Self::of_trace_input_for_refinements(
            package,
            packages,
            normalization,
            cancel,
            false,
            false,
            Some(native_budget),
            Some(refinements),
        )?;
        input
            .model
            .require_object_attributes()
            .map_err(|failure| match failure {
                fsl_semantics::model::state::StateObjectTypesFailure::Admission(failure) => {
                    PendingPackageForm::Model(failure)
                }
                fsl_semantics::model::state::StateObjectTypesFailure::Assembly(refusal) => {
                    PendingPackageForm::Operations(refusal)
                }
            })?;
        Ok(input)
    }

    /// Build a probabilistic model-check input over source-object rows and
    /// their uniquely joined FR-496 operation effects.
    ///
    /// # Errors
    /// The same typed package-form errors as [`Self::of`], including a named
    /// source-model refusal when an operation has no unique effect row.
    #[implements("FR-940-AC-39")]
    pub fn of_source_objects(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_trace_input(
            package,
            packages,
            normalization,
            &filament_exact::Cancel::new(),
            false,
            true,
            None,
        )
    }

    /// [`Self::of_source_objects`] using the invocation's cumulative native
    /// ledger for the package world's actual type-environment work.
    #[implements("FR-1044-AC-16")]
    pub fn of_source_objects_with_native_budget(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_trace_input(
            package,
            packages,
            normalization,
            &filament_exact::Cancel::new(),
            false,
            true,
            Some(budget),
        )
    }

    /// Build the model world for supplied timed observations, without simulating time.
    /// Timed roots remain read through their admitted model-time joins by trace authentication.
    ///
    /// # Errors
    ///
    /// Refuses the same unsupported forms as [`Self::of`], except timed model roots.
    pub fn of_timed_trace(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_trace_input(
            package,
            packages,
            normalization,
            &filament_exact::Cancel::new(),
            true,
            false,
            None,
        )
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-1044-AC-16", "FR-106-AC-72")]
    fn of_trace_input(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        cancel: &filament_exact::Cancel,
        timed_trace: bool,
        source_objects: bool,
        native_budget: Option<&mut fsl_package::NativeJoinBudget>,
    ) -> Result<Self, PendingPackageForm> {
        Self::of_trace_input_for_refinements(
            package,
            packages,
            normalization,
            cancel,
            timed_trace,
            source_objects,
            native_budget,
            None,
        )
    }

    #[implements("FR-630-AC-13")]
    fn of_trace_input_for_refinements(
        package: &'p BarePackage<'p>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
        cancel: &filament_exact::Cancel,
        timed_trace: bool,
        source_objects: bool,
        mut native_budget: Option<&mut fsl_package::NativeJoinBudget>,
        refinements: Option<&[fsl_package::RefinementView<'p>]>,
    ) -> Result<Self, PendingPackageForm> {
        // Timed nodes are validated in full below before a simulation input
        // is published. Supplied trace stamps keep their existing route.
        let unread = if let Some(refinements) = refinements {
            let budget = native_budget.as_deref_mut().ok_or_else(|| {
                PendingPackageForm::World(fsl_package::BareSelectionFailure::Slot(
                    fsl_package::SlotSelectionFailure::Fault(InternalFault::new(
                        "protocol-refinement-input",
                        "the-original-native-budget-is-retained",
                    )),
                ))
            })?;
            package
                .first_unread_protocol_refinement_form(refinements, None, budget)
                .map_err(PendingPackageForm::World)?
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
        let ProbabilisticParts {
            mut world,
            mut model,
            model_selections,
            operations,
            probabilistic: mut source_probabilistic,
            unit_names,
            clock_declarations,
        } = ProbabilisticParts::read(
            package,
            packages,
            normalization,
            cancel,
            source_objects,
            native_budget.as_deref_mut(),
        )?;
        if let Some(refinements) = refinements {
            let budget = native_budget.as_deref_mut().ok_or_else(|| {
                PendingPackageForm::World(fsl_package::BareSelectionFailure::Slot(
                    fsl_package::SlotSelectionFailure::Fault(InternalFault::new(
                        "protocol-refinement-input",
                        "the-original-native-budget-is-retained",
                    )),
                ))
            })?;
            if let Some((form, node)) = package
                .first_unread_protocol_refinement_form(refinements, Some(&model), budget)
                .map_err(PendingPackageForm::World)?
            {
                return Err(PendingPackageForm::Form {
                    form,
                    node: node.clone(),
                });
            }
        }
        for row in package.package().claim_names().unwrap_or_default() {
            if !package.package().resolved_graph().nodes.iter().any(|node| {
                node.node_id == row.declaration
                    && node.semantic_form.as_ref() == "probabilistic_claim"
            }) {
                continue;
            }
            let node = package.node_key(&row.declaration).ok_or_else(|| {
                PendingPackageForm::ProbabilisticNodes(fsl_package::ProbabilisticReadFault(
                    "claim-node-has-a-structural-key",
                ))
            })?;
            let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
                node,
                filament_exact::Origin::new(
                    filament_exact::Role::new("claim"),
                    row.occurrence.ordinal,
                ),
            );
            match package.probability_claim_form(&occurrence) {
                Ok(form) => source_probabilistic.push_package_claim(form),
                Err(fsl_package::BareClauseRefusal::Pending { .. }) => {}
                Err(fsl_package::BareClauseRefusal::Selection(failure)) => {
                    return Err(PendingPackageForm::World(failure));
                }
            }
        }
        let (timed_models, time_sources) = if timed_trace {
            (Vec::new(), Vec::new())
        } else {
            package
                .direct_dense_tables(&model)
                .map_err(|failure| match failure {
                    fsl_package::BareTimedModelFailure::Unread(node) => PendingPackageForm::Form {
                        form: UnreadModelForm::TimedModel,
                        node,
                    },
                    fsl_package::BareTimedModelFailure::MultiplePreconditions { node, count } => {
                        PendingPackageForm::MultipleTimedPreconditions { node, count }
                    }
                    fsl_package::BareTimedModelFailure::MultiplePostconditions { node, count } => {
                        PendingPackageForm::MultipleTimedPostconditions { node, count }
                    }
                })?
        };
        world
            .read_dense_model_data(&mut model, &time_sources, &unit_names)
            .map_err(PendingPackageForm::Operations)?;
        let rewards = PackageRewards::of(package, world.clone(), &source_probabilistic)?;
        let probabilistic = fsl_semantics::evaluator::probabilistic_model(&source_probabilistic);
        // FR-940: the state clauses by their `claim_names` rows (FSpec
        // FR-322), in source order, as the source route lists them.
        let state_clauses = package
            .state_clause_declarations()
            .map_err(PendingPackageForm::World)?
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
            .terminal_declarations()
            .map_err(PendingPackageForm::World)?;
        Ok(Self {
            package,
            world: std::sync::Arc::new(world),
            model,
            model_selections,
            operations,
            probabilistic,
            source_probabilistic,
            rewards,
            state_clauses,
            terminals,
            timed_models,
            time_sources,
            reference_budget: None,
            clock_declarations,
        })
    }

    /// FSL FR-740 "Source objects": the probabilistic model of `package` when
    /// its random parameters and workloads sit on source object types, which
    /// [`Self::of`] refuses. The source packages are rebuilt from the
    /// package's source-object rows ([`BarePackage::source_model`]), one per
    /// declaring unit, and the `probabilistic` nodes join to them as S3's
    /// records do. The rebuilt packages hold the types, supertypes,
    /// operations and parameters of those objects, and no field, population
    /// or effect frame: they serve this join only, so no model-check input
    /// is built from them.
    ///
    /// # Errors
    ///
    /// [`PendingPackageForm::Form`] at the first node of a form the package
    /// route does not read yet (a source object is not one);
    /// [`PendingPackageForm::SourceModel`], at the row's node, when the rows
    /// do not describe source packages or a `probabilistic` node names an
    /// operation one of whose parameter types the rows do not let a reader
    /// rebuild; otherwise as [`Self::of`].
    pub fn source_object_probabilistic_model(
        package: &BarePackage<'_>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
    ) -> Result<SourceProbabilisticModel, PendingPackageForm> {
        if let Some((form, node)) = package.first_unread_node_form() {
            return Err(PendingPackageForm::Form {
                form,
                node: node.clone(),
            });
        }
        Ok(ProbabilisticParts::read(
            package,
            packages,
            normalization,
            &filament_exact::Cancel::new(),
            true,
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
    /// [`fsl_semantics::source::CheckedTemporalClause::of_package_model_time_form`].
    ///
    /// # Errors
    ///
    /// [`PendingClauseForm`] for a clause the package does not select or
    /// whose package form reads a fact the form does not read yet. A clause
    /// under a profile other than infinite-trace or timed is refused
    /// [`fsl_package::BareClauseRefusal::Pending`] at the clause node
    /// (`profile`) before any engine runs.
    pub fn temporal_clause(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        position_limit: u64,
    ) -> Result<CheckedTemporalClause, PendingClauseForm> {
        self.temporal_clause_with_source(claim, position_limit)
            .map(|(_, evaluator)| evaluator)
    }

    /// Rebuild a package temporal clause as its FSL source record and the
    /// paired provider evaluator value.
    #[implements("FR-234-AC-1", "FR-337-AC-11", "FR-337-AC-14", "FR-940-AC-6")]
    #[implements("FSpec-FR-322-AC-666")]
    pub fn temporal_clause_with_source(
        &self,
        claim: &OccurrenceKey,
        position_limit: u64,
    ) -> Result<
        (
            fsl_semantics::source::CheckedTemporalClause,
            CheckedTemporalClause,
        ),
        PendingClauseForm,
    > {
        let clause = claim.node();
        if self.reference_budget.is_none()
            && self
                .package
                .temporal_clause_profile(clause)
                .map_err(PendingClauseForm::Read)?
                == fsl_semantics::source::TemporalProfile::Timed
        {
            return Err(PendingClauseForm::BudgetUnavailable);
        }
        let mut form = if let Some((shared, _)) = self.reference_budget.as_ref() {
            let mut budget = shared
                .lock()
                .map_err(|_| PendingClauseForm::BudgetUnavailable)?;
            self.package
                .temporal_clause_run_form_for_use(claim, &mut budget)
                .map_err(PendingClauseForm::Use)?
        } else {
            self.package
                .temporal_clause_run_form(claim)
                .map_err(PendingClauseForm::Read)?
        };
        let pending = |fact| -> Result<PendingClauseForm, PendingClauseForm> {
            let node = self
                .package
                .temporal_clause_node(clause)
                .map_err(PendingClauseForm::Read)?;
            Ok(PendingClauseForm::Read(
                fsl_package::BareClauseRefusal::Pending {
                    fact,
                    node: node.clone(),
                },
            ))
        };
        if !matches!(
            form.profile,
            fsl_semantics::source::TemporalProfile::InfiniteTrace
                | fsl_semantics::source::TemporalProfile::Timed
        ) {
            return Err(pending("profile")?);
        }
        if let ValueType::Reference(object) = &form.over.1 {
            form.populations = self.model.overlapping_populations(object.clone());
        }
        let source = match form.profile {
            fsl_semantics::source::TemporalProfile::Timed => {
                let Some(source) = self.time_sources.iter().find(|source| {
                    matches!(&form.over.1, ValueType::Reference(object)
                        if self.model.direct_dense_model_context(&source.model_node).as_ref() == Some(object))
                }) else {
                    return Err(pending("model-time")?);
                };
                fsl_semantics::source::CheckedTemporalClause::of_package_model_time_form(
                    form,
                    self.model.type_environment(),
                    position_limit,
                    fsl_semantics::source::ModelTimeBinding {
                        model: source.model.clone(),
                        source: source.source.clone(),
                        unit: source.unit.clone(),
                    },
                )
            }
            _ => fsl_semantics::source::CheckedTemporalClause::of_package_form(
                form,
                self.model.type_environment(),
                position_limit,
            ),
        }
        .map_err(PendingClauseForm::Build)?;
        let evaluator = source.evaluator_view();
        Ok((source, evaluator))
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
    ) -> Result<CheckedTemporalClause, PendingClauseForm> {
        self.temporal_run_clause_with_source(claim, position_limit)
            .map(|(_, evaluator)| evaluator)
    }

    /// [`Self::temporal_run_clause`] paired with its source-side clause data.
    /// The replay boundary uses the source value for profiles and provenance,
    /// while evaluator calls use the provider projection.
    #[implements("FR-940-AC-39")]
    pub fn temporal_run_clause_with_source(
        &self,
        claim: &OccurrenceKey,
        position_limit: u64,
    ) -> Result<
        (
            fsl_semantics::source::CheckedTemporalClause,
            CheckedTemporalClause,
        ),
        PendingClauseForm,
    > {
        let mut form = if let Some((shared, _)) = self.reference_budget.as_ref() {
            let mut budget = shared
                .lock()
                .map_err(|_| PendingClauseForm::BudgetUnavailable)?;
            self.package
                .temporal_clause_run_form_for_use(claim, &mut budget)
                .map_err(PendingClauseForm::Use)?
        } else {
            self.package
                .temporal_clause_run_form(claim)
                .map_err(PendingClauseForm::Read)?
        };
        if let ValueType::Reference(object) = &form.over.1 {
            form.populations = self.model.overlapping_populations(object.clone());
        }
        let source = fsl_semantics::source::CheckedTemporalClause::of_package_run_form(
            form,
            self.world.types(),
            position_limit,
        )
        .map_err(PendingClauseForm::Build)?;
        let evaluator = source.evaluator_view();
        Ok((source, evaluator))
    }

    /// FR-940: the hyper clause declared at the `claim` occurrence `claim`,
    /// read from the package's nodes ([`BarePackage::hyper_clause_form`]) with
    /// the populations of the supplied domain packages that overlap each
    /// object parameter's type, and rebuilt as S3 builds it
    /// ([`fsl_semantics::source::CheckedHyperClause::of_package_form`]) within S3's domain
    /// `position_limit`.
    ///
    /// # Errors
    ///
    /// [`PendingClauseForm`] for a clause the package does not select or
    /// whose facts do not rebuild it.
    #[implements("FR-172-AC-10")]
    pub fn hyper_clause(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        position_limit: u64,
    ) -> Result<filament_checked::model::hyper::CheckedHyperClause, PendingClauseForm> {
        let mut form = self
            .package
            .hyper_clause_form(claim)
            .map_err(PendingClauseForm::Read)?;
        form.bind_populations(&self.model);
        fsl_semantics::source::CheckedHyperClause::of_package_form(
            form,
            self.world.types(),
            position_limit,
        )
        .map(|clause| clause.evaluator_view())
        .map_err(PendingClauseForm::Build)
    }

    /// Rebuild a package hyper clause as a paired provider evaluator value
    /// and FSL-owned source metadata record.
    pub fn hyper_clause_with_source(
        &self,
        claim: &OccurrenceKey,
        position_limit: u64,
    ) -> Result<
        (
            fsl_semantics::source::CheckedHyperClause,
            filament_checked::model::hyper::CheckedHyperClause,
            fsl_semantics::source::HyperClauseMetadata,
        ),
        PendingClauseForm,
    > {
        let mut form = self
            .package
            .hyper_clause_form(claim)
            .map_err(PendingClauseForm::Read)?;
        form.bind_populations(&self.model);
        let clause = fsl_semantics::source::CheckedHyperClause::of_package_form(
            form,
            self.world.types(),
            position_limit,
        )
        .map_err(PendingClauseForm::Build)?;
        let source = fsl_semantics::source::hyper_clause_metadata(&clause, claim.node());
        let evaluator_clause = clause.evaluator_view();
        Ok((clause, evaluator_clause, source))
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
    ) -> Result<fsl_semantics::source::CheckedStateGraphClaim, PendingClauseForm> {
        let form = if self.time_sources.is_empty() {
            self.package.state_graph_claim_form(claim)
        } else {
            self.package.direct_dense_state_graph_form(claim)
        }
        .map_err(PendingClauseForm::Read)?;
        fsl_semantics::source::CheckedStateGraphClaim::of_package_form(
            form,
            self.world.types(),
            position_limit,
        )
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
    ) -> Option<Vec<fsl_foundation::bound::DomainKind>> {
        let receiver = ValueType::Reference(entry.context.clone());
        let mut kinds: Vec<fsl_foundation::bound::DomainKind> =
            match fsl_semantics::family::classify_extent(
                &[(entry.identity.clone(), &receiver)],
                self.world.types(),
                position_limit,
            )
            .ok()?
            {
                fsl_semantics::family::ClaimExtent::Bounded => Vec::new(),
                fsl_semantics::family::ClaimExtent::Unbounded(domains) => {
                    domains.iter().map(|(_, kind)| kind).collect()
                }
            };
        // A domain package population declares no maximum, and the
        // package route reads no authored bound, as for a temporal clause's
        // populations ([`StateModel::overlapping_populations`]).
        self.model
            .covering_population(entry.context.clone())
            .ok()??;
        kinds.push(fsl_foundation::bound::DomainKind::Population);
        Some(kinds)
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
            && input.source_packages.is_empty()
            && std::ptr::eq(input.timed_models, self.timed_models.as_slice())
            && input.clock_declarations.map(std::ptr::from_ref)
                == self.clock_declarations.as_ref().map(std::ptr::from_ref)
            && std::ptr::eq(input.time_sources, self.time_sources.as_slice())
            && std::ptr::eq(input.probabilistic, &self.probabilistic)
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
                                        fsl_package::BareTerminalDeclaration::Any,
                                    ) => true,
                                    (
                                        ModelTerminalDeclaration::When(TerminalWhen::Package(
                                            actual,
                                        )),
                                        fsl_package::BareTerminalDeclaration::When(owned),
                                    ) => std::ptr::eq(*actual, owned),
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
            source_packages: &[],
            timed_models: &self.timed_models,
            clock_declarations: self.clock_declarations.as_ref(),
            time_sources: &self.time_sources,
            probabilistic: &self.probabilistic,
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
                        fsl_package::BareTerminalDeclaration::Any => ModelTerminalDeclaration::Any,
                        fsl_package::BareTerminalDeclaration::When(predicate) => {
                            ModelTerminalDeclaration::When(TerminalWhen::Package(predicate))
                        }
                    },
                })
                .collect()),
            read_rewards: Some(&self.rewards),
            evaluator: self.package,
            source: None,
            admitted: Some(self.package.package()),
            source_read: None,
            normalized_models: self.model.shared_normalized_models().cloned(),
            reference_budget: self.reference_budget.clone(),
            package_owner: Some(self),
            #[cfg(feature = "engine-probe")]
            work_observer: None,
        }
    }
}

mod sealed {
    /// Private to this module: no other type implements the evaluator.
    pub trait Sealed {}
    impl Sealed for fsl_package::CheckedPackage {}
    impl Sealed for fsl_package::BarePackage<'_> {}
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
    /// Read an aggregate consuming component through the existing expression evaluator.
    /// An absent optional filter is `None`.
    ///
    /// # Errors
    /// The original expression call, exact-use or native allowance refusal.
    #[allow(clippy::too_many_arguments)]
    fn evaluate_aggregate_component(
        &self,
        clause: &NodeKey,
        slot: &fsl_package::CheckedUseLocationSlot,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        context: Option<(
            &filament_semantic_value::provenance::OccurrenceKey,
            &mut fsl_package::NativeJoinBudget,
        )>,
    ) -> Result<Option<Evaluation>, crate::value::TemporalUseFailure>;
    /// Evaluate an exact eventuality's predicate at its authenticated claim
    /// occurrence, reading a source body or an admitted package projection.
    ///
    /// # Errors
    ///
    /// An unresolved claim or an inconsistent predicate projection.
    fn evaluate_probability_predicate(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        predicate: &NodeKey,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        objects: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault>;

    /// The actual admitted package form of a state-graph occurrence, when
    /// this evaluator owns package forms. Used to authenticate a certificate's
    /// claim against its root and declaration metadata before evaluating it.
    fn package_state_graph_form(
        &self,
        _claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Option<fsl_semantics::source::PackageStateGraphForm> {
        None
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
        meter: &mut Meter,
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
        meter: &mut Meter,
    ) -> Result<ClauseEvaluation, CallFailure>;

    /// FR-107 "Clause sets": the state clauses of one invocation, object or
    /// state, each with an ordinary fresh meter supplied by the owning run.
    ///
    /// # Errors
    ///
    /// As [`CheckedPackageEvaluation::evaluate_clause_set`].
    fn evaluate_clause_set(
        &self,
        clauses: &[(QualifiedName, &AdmittedObservations)],
        types: &filament_semantic_value::declaration::TypeEnvironment,
        fresh_meter: &mut dyn FnMut() -> Meter,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let _ = (clause, index, over, captures, objects, meter);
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
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &super::ReferenceBindings,
        meter: &mut Meter,
        consuming: Option<(&OccurrenceKey, &mut fsl_package::NativeJoinBudget)>,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = (
            clause,
            index,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            meter,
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
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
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
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate a model behaviour's activation guard with FR-107 model-read accounting.
    /// `absent_population` marks both the over and trigger binders absent;
    /// lookup provenance can still read their real key (FR-125).
    fn evaluate_model_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&str>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = (claim, native_budget);
        self.evaluate_holds(atom, over, captures, objects, meter)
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = (claim, native_budget);
        self.evaluate_package_capture(clause, index, over, captures, objects, meter)
            .map_err(crate::value::TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_holds_for_use(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = (claim, native_budget);
        self.evaluate_model_holds(
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            types,
            meter,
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = (claim, native_budget);
        self.evaluate_guard(clause, over, objects, meter)
            .map_err(crate::value::TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&str>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        let _ = (claim, native_budget);
        self.evaluate_model_guard(
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            meter,
        )
        .map_err(crate::value::TemporalUseFailure::Call)
    }

    /// Reference literals reachable from the clause's projected conditions and guard.
    /// An unread condition retains its evaluator refusal when evaluated.
    fn temporal_reference_literals(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
    ) -> (
        Vec<(EffectiveId, Vec<u8>)>,
        BTreeSet<super::reference_bindings::ReferenceLiteralKey>,
    );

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
        meter: &mut Meter,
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
        written: &Written,
        meter: &mut Meter,
    ) -> Result<Option<WrittenCollection>, CallFailure>;

    /// FR-120 "Directly solved assignments", FR-851 "Eligible conjuncts":
    /// the equation and bound conjuncts of the postcondition `clause` over
    /// `observations`, each conjunct's `e` evaluated once with a fresh meter
    /// from `meter`. Both routes read the clause's checked form.
    ///
    /// # Errors
    ///
    /// As [`CheckedPackageEvaluation::evaluate_clause`].
    fn evaluate_post_targets(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        meter: &mut dyn FnMut(&mut dyn FnMut(&mut Meter)),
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
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure>;

    /// Bind this clause's authenticated reference literals to a component.
    ///
    /// # Errors
    /// Refuses an unsupported package literal form or failed subject admission.
    fn hyper_reference_bindings(
        &self,
        clause: &CheckedHyperClause,
        system: &super::ModelSystem<'_>,
    ) -> Result<super::ReferenceBindings, super::LettersRefusal>;

    /// Literal identities whose bindings must agree across components.
    ///
    /// # Errors
    /// Refuses package literal forms without an authenticated binding projection.
    fn hyper_reference_literals(
        &self,
        clause: &CheckedHyperClause,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault>;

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
        meter: &mut Meter,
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
        role: fsl_semantics::source::PredicateRole,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        meter: &mut Meter,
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
        role: fsl_semantics::source::PredicateRole,
    ) -> Result<BodyReads, FootprintRefusal>;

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
        role: fsl_semantics::source::PredicateRole,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        meter: &mut Meter,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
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
        _session: filament_eval::SessionLimits,
        _identity: filament_semantic_value::identity_limits::IdentityLimits,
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
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        _owner: &fsl_foundation::budget::DiagnosticBudget,
        points: (
            &crate::value::PreparedDiagnosticPoints<'_>,
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ),
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        fsl_foundation::diagnostic::DiagnosticFrameError,
    > {
        points.0.clear_invocation();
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
        _meter: &mut Meter,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        Err(CallFailure::Fault(SOURCE_FORM))
    }

    /// Select a typed checker premise, outside the ordinary protocol-slot table.
    fn package_protocol_proof(
        &self,
        _repeat: &CheckedNodeId,
        _kind: fsl_package::ProtocolProofKind,
    ) -> Result<fsl_package::BareProtocolProof, fsl_package::BareSelectionFailure> {
        Err(fsl_package::BareSelectionFailure::Slot(
            fsl_package::SlotSelectionFailure::Fault(SOURCE_FORM),
        ))
    }

    /// Evaluate an admitted checker premise without reconstructing a source body.
    fn evaluate_package_protocol_proof(
        &self,
        _proof: &fsl_package::BareProtocolProof,
        _supply: &ProtocolSupply<'_>,
        _meter: &mut Meter,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        Err(CallFailure::Fault(SOURCE_FORM))
    }

    /// Admit a simulated state as this package evaluator's current protocol
    /// observation, retaining the bare package's admission authority.
    fn package_protocol_observation(
        &self,
        _model: &DomainPackageRef,
        _packages: &fsl_semantics::model::intake::ModelPackageInput,
        _limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
        _state: &fsl_semantics::model::state::ModelState,
        _identity: fsl_semantics::model::observation::DocumentRef,
    ) -> Result<
        filament_semantic_value::admission::ObservationAdmission<
            fsl_package::AdmittedProtocolObservation<'static>,
        >,
        InternalFault,
    > {
        Err(SOURCE_FORM)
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
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault>;

    /// Evaluate a pure join with the caller's authenticated diagnostic point
    /// products and retain its original native result.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_join_predicate_with_points_diagnostic(
        &self,
        _function: &NodeKey,
        _arguments: Vec<Value>,
        _invocation: (
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        _owner: &fsl_foundation::budget::DiagnosticBudget,
        points: (
            &crate::value::PreparedDiagnosticPoints<'_>,
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ),
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        fsl_foundation::diagnostic::DiagnosticFrameError,
    > {
        points.0.clear_invocation();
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
        reward: &Reward,
        arguments: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault>;

    /// The checked state clause `name`, for a reading of its body.
    fn state_clause(&self, name: &str) -> Option<&CheckedStateClause>;

    /// Where the body of the state clause `name` is, on either route.
    fn state_clause_location(
        &self,
        name: &str,
    ) -> Option<filament_semantic_value::location::ExpressionLocation>;

    /// The checked protocol `name`.
    fn protocol(&self, name: &str) -> Option<&CheckedProtocol>;

    /// FR-940: the package-native protocol structure read through the
    /// admitted package view. This is available on the bytes route without
    /// rebuilding a source `CheckedProtocol`.
    fn package_protocol(
        &self,
        _name: &str,
    ) -> Option<fsl_package::protocol_view::ProtocolExecutionView<'_>> {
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
    ) -> Option<ProtocolSlot> {
        None
    }

    /// FR-390: the exact binder identities read by an admitted package
    /// protocol slot, in its evaluator-defined order.
    fn package_protocol_slot_binders(&self, _slot: &ProtocolSlot) -> Option<Vec<NodeKey>> {
        None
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
    ) -> Result<BodyReads, ProtocolNodeReadError> {
        Err(
            fsl_package::BareSelectionFailure::Slot(fsl_package::SlotSelectionFailure::Fault(
                PACKAGE_FORM,
            ))
            .into(),
        )
    }

    /// Derive package protocol-node reads with the original diagnostic
    /// budget. Selection and native derivation refusals remain distinct.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-226-AC-13")]
    fn package_protocol_node_reads_diagnostic(
        &self,
        _model: &StateModel,
        _name: &str,
        _world: &fsl_package::BareWorld,
        _slot: &fsl_package::BareSlot,
        _projection: &fsl_package::ReaderProtocolProjection,
        _over: &NodeKey,
        _budget: &mut dyn fsl_semantics::source::footprint::FootprintBudget,
    ) -> Result<
        Result<BodyReads, fsl_semantics::source::footprint::FootprintDerivationError>,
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
    ) -> Result<BodyReads, ProtocolNodeReadError> {
        Err(ProtocolNodeReadError::Footprint(NO_SOURCE_FOOTPRINT))
    }

    /// FR-531: the exact identity row for one admitted package node.
    fn package_node_key(&self, _node: &CheckedNodeId) -> Option<NodeKey> {
        None
    }

    /// FR-531: the declaring type and operation selected by a package
    /// protocol attempt's admitted operation anchor.
    fn package_protocol_operation(&self, _anchor: &CheckedNodeId) -> Option<(EffectiveId, String)> {
        None
    }

    /// FR-531: the exact object type selected by a package protocol role.
    fn package_protocol_role_model(&self, _model: &CheckedNodeId) -> Option<EffectiveId> {
        None
    }

    /// FR-531: the admitted value type of a package protocol binder.
    ///
    /// # Errors
    ///
    /// The original package selection or projection refusal.
    fn package_protocol_parameter_type(
        &self,
        _binder: &CheckedNodeId,
    ) -> Result<ValueType, fsl_package::BareSelectionFailure> {
        Err(fsl_package::BareSelectionFailure::Slot(
            fsl_package::SlotSelectionFailure::Fault(PACKAGE_FORM),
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
    ) -> Result<ValueType, fsl_package::BareSelectionFailure> {
        self.package_protocol_parameter_type(binder)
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
    ) -> Result<SymbolicFootprint, FootprintRefusal>;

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
    ) -> Result<SymbolicFootprint, FootprintRefusal>;

    /// FSpec FR-383: the footprint of `operation` over every clause.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    fn footprint(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        declaring: EffectiveId,
        operation: &OperationDeclaration,
        arguments: &[(String, EffectiveId)],
    ) -> Result<SymbolicFootprint, FootprintRefusal>;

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
    ) -> Option<Result<BodyReads, FootprintRefusal>>;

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
    ) -> Result<BodyReads, FootprintRefusal>;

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
    ) -> Result<Option<BodyReads>, FootprintRefusal>;

    /// FR-337-AC-14: the reads of one package capture initializer, with
    /// over, trigger and earlier capture object reads using the over receiver.
    fn capture_reads(
        &self,
        _model: &StateModel,
        _clause: &NodeKey,
        _index: usize,
    ) -> Result<BodyReads, FootprintRefusal> {
        Err(NO_SOURCE_FOOTPRINT)
    }

    /// The captures an admitted clause's holds conditions read, ascending.
    fn package_captured_reads(
        &self,
        _clause: &CheckedTemporalClause,
        _key: &NodeKey,
    ) -> Result<Vec<usize>, FootprintRefusal> {
        Err(NO_SOURCE_FOOTPRINT)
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
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal>;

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
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal>;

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
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal>;

    /// FR-337: the reads of an activation guard or capture.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation reports it.
    fn guard_reads(
        &self,
        model: &StateModel,
        binders: &[(String, ValueType)],
        condition: CheckedNode<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal>;
}

impl ModelEvaluator for CheckedPackage {
    #[implements("FR-531-AC-76")]
    fn evaluate_aggregate_component(
        &self,
        clause: &NodeKey,
        slot: &fsl_package::CheckedUseLocationSlot,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        context: Option<(
            &filament_semantic_value::provenance::OccurrenceKey,
            &mut fsl_package::NativeJoinBudget,
        )>,
    ) -> Result<Option<Evaluation>, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_aggregate_component(
            self, clause, slot, over, captures, objects, meter, context,
        )
    }
    fn evaluate_probability_predicate(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        _predicate: &NodeKey,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        objects: &ObjectEnvironment,
        over: Option<ObjectReference>,
        _further: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        let found = self
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|found| found.occurrence() == Some(claim))
            .ok_or_else(|| InternalFault::new("FR-940", "probability-claim-resolves"))?;
        let fsl_semantics::source::ProbForm::Reach {
            target: fsl_semantics::source::ReachTarget::Eventually(predicate),
            ..
        } = &found.form
        else {
            return Err(PACKAGE_FORM);
        };
        crate::value::evaluate_state_predicate(self, predicate, objects, over, meter)
    }

    fn evaluate_model_relation(
        &self,
        relation: &super::ModelRelationDescriptor,
        tuple: super::ModelRelationTuple<'_>,
        meter: &mut Meter,
    ) -> Result<crate::value::ModelRelationEvaluation, InternalFault> {
        super::relation_input::evaluate_source(self, relation, tuple, meter)
    }

    fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
    ) -> Result<ClauseEvaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_clause(self, clause, observations, meter)
    }

    fn evaluate_clause_set(
        &self,
        clauses: &[(QualifiedName, &AdmittedObservations)],
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        fresh_meter: &mut dyn FnMut() -> Meter,
    ) -> Result<ClauseSetEvaluation, CallFailure> {
        crate::value::evaluate_clause_set(self, clauses, self.graph().scope().types(), fresh_meter)
    }

    fn evaluate_holds(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_holds(self, atom, over, captures, objects, meter)
    }

    #[allow(clippy::too_many_arguments)] // each value is an explicit evaluation input
    fn evaluate_model_holds(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_model_holds(
            self,
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            meter,
        )
    }

    fn evaluate_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_guard(self, clause, over, objects, meter)
    }

    fn evaluate_model_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&str>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_model_guard(
            self,
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            meter,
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_holds_for_use(
            self,
            atom,
            over,
            captures,
            objects,
            meter,
            claim,
            native_budget,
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_package_capture_for_use(
            self,
            clause,
            index,
            over,
            captures,
            objects,
            meter,
            claim,
            native_budget,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_holds_for_use(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_model_holds_for_use(
            self,
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            meter,
            claim,
            native_budget,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_guard_for_use(
            self,
            clause,
            over,
            objects,
            meter,
            claim,
            native_budget,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&str>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_model_guard_for_use(
            self,
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            meter,
            claim,
            native_budget,
        )
    }

    #[implements("FR-337-AC-11")]
    fn temporal_reference_literals(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
    ) -> (
        Vec<(EffectiveId, Vec<u8>)>,
        BTreeSet<super::reference_bindings::ReferenceLiteralKey>,
    ) {
        let mut literals = BTreeSet::new();
        if let Some(node) = self
            .graph()
            .temporal_clauses()
            .iter()
            .find(|node| node.identity() == *key)
        {
            for (index, formula) in clause.formula().nodes().iter().enumerate() {
                if matches!(
                    formula,
                    filament_checked::model::temporal::FormulaNode::Holds
                ) {
                    if let Some((condition, _)) =
                        fsl_semantics::source::temporal_condition(node, index)
                    {
                        super::reference_bindings::collect_literals(
                            self.graph(),
                            condition,
                            &mut literals,
                        );
                    }
                }
            }
            if let Some((guard, _)) = node.guard() {
                super::reference_bindings::collect_literals(self.graph(), guard, &mut literals);
            }
        }
        (
            literals
                .into_iter()
                .map(|literal| (literal.object_type, literal.identity))
                .collect(),
            BTreeSet::new(),
        )
    }

    fn evaluate_frame(
        &self,
        frame: &NodeKey,
        invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
        _operations: &OperationTable,
        meter: &mut Meter,
    ) -> Result<crate::value::FrameEvaluation, CallFailure> {
        // The source route reads the declared effect from its checked frame.
        CheckedPackageEvaluation::evaluate_frame(self, frame.clone(), invocation, meter)
    }

    fn evaluate_collection_write(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        field: &str,
        written: &Written,
        meter: &mut Meter,
    ) -> Result<Option<WrittenCollection>, CallFailure> {
        CheckedPackageEvaluation::evaluate_collection_write(
            self,
            clause,
            observations,
            field,
            written,
            meter,
        )
    }

    fn evaluate_post_targets(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        meter: &mut dyn FnMut(&mut dyn FnMut(&mut Meter)),
    ) -> Result<PostTargets, CallFailure> {
        crate::value::source_post_targets(self, clause, observations, meter)
    }

    fn evaluate_hyper_holds(
        &self,
        clause: &CheckedHyperClause,
        atom: FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_hyper_holds(self, clause, atom, slots, components, meter)
    }

    fn hyper_reference_bindings(
        &self,
        clause: &CheckedHyperClause,
        system: &super::ModelSystem<'_>,
    ) -> Result<super::ReferenceBindings, super::LettersRefusal> {
        super::ReferenceBindings::with_hyper_clause(
            &system.reference_bindings,
            self.graph(),
            clause,
            &system.model,
            system.types,
            &system.populations,
            &system.universes,
            &system.initial_base,
        )
        .map_err(super::LettersRefusal::ReferenceBindingsAdmission)
    }

    fn hyper_reference_literals(
        &self,
        clause: &CheckedHyperClause,
    ) -> Result<Vec<(EffectiveId, Vec<u8>)>, super::LettersRefusal> {
        Ok(
            super::hyper_letters::reference_literals(self.graph(), clause)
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
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        crate::value::evaluate_hyper_holds_with_component_bindings(
            self, clause, atom, slots, components, bindings, meter,
        )
    }

    fn evaluate_hyper_match(
        &self,
        clause: &CheckedHyperClause,
        part: crate::hyper::MatchPart,
        conjunct: usize,
        labels: &[crate::hyper::StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_step_predicate(
            self, clause, part, conjunct, labels, meter,
        )
    }

    fn evaluate_state_predicate(
        &self,
        predicate: &dyn StatePredicate,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_state_predicate_with(self, predicate, current, over, further, meter)
    }

    fn evaluate_state_predicate_at_absent_key(
        &self,
        predicate: &dyn StatePredicate,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_state_predicate_at_absent_key(
            self, predicate, current, key, binding, meter,
        )
    }

    fn state_graph_reads(
        &self,
        model: &StateModel,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: fsl_semantics::source::PredicateRole,
    ) -> Result<BodyReads, FootprintRefusal> {
        let body =
            source_predicate(self, claim, role).map_err(|_| FootprintRefusal::Unresolved {
                what: "state-graph predicate",
            })?;
        let reads = derive_atom_reads(
            self.graph(),
            model,
            &(String::new(), ValueType::Boolean),
            body.body(),
        )?;
        Ok(BodyReads {
            reads,
            literals: reference_literals_of(body.body()),
        })
    }

    fn evaluate_state_graph_predicate(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: fsl_semantics::source::PredicateRole,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        let body = source_predicate(self, claim, role)?;
        crate::value::evaluate_state_predicate_with(self, body, current, over, further, meter)
    }

    fn evaluate_state_graph_predicate_at_absent_key(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: fsl_semantics::source::PredicateRole,
        _types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        let body = source_predicate(self, claim, role)?;
        crate::value::evaluate_state_predicate_at_absent_key(
            self, body, current, key, binding, meter,
        )
    }

    fn evaluate_activation_guard(
        &self,
        guard: &dyn StatePredicate,
        current: &ObjectEnvironment,
        bound: ObjectReference,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_activation_guard(self, guard, current, bound, meter)
    }

    fn evaluate_activation_guard_at_absent_key(
        &self,
        guard: &dyn StatePredicate,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_activation_guard_at_absent_key(
            self, guard, current, key, binding, meter,
        )
    }

    fn evaluate_capture(
        &self,
        capture: &dyn StatePredicate,
        current: &ObjectEnvironment,
        bindings: Vec<Value>,
        absent: Option<(Vec<usize>, String)>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_capture(self, capture, current, bindings, absent, meter)
    }

    fn evaluate_terminal_predicate(
        &self,
        predicate: TerminalWhen<'_>,
        current: &ObjectEnvironment,
        self_object: Option<ObjectReference>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        match predicate {
            TerminalWhen::Source(predicate) => {
                let evaluator_predicate = predicate.evaluator_view();
                crate::value::evaluate_terminal_predicate(
                    self,
                    &evaluator_predicate,
                    current,
                    self_object,
                    meter,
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
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_refinement_row(self, row, current, bindings, meter)
    }

    fn evaluate_history_update(
        &self,
        row: &CheckedRow,
        states: (&ObjectEnvironment, &ObjectEnvironment),
        bindings: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_history_update(self, row, states, bindings, meter)
    }

    fn evaluate_protocol_slot(
        &self,
        body: &CheckedBody,
        frame: Vec<Option<Value>>,
        current: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_protocol_slot(self, body, frame, current, meter)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_protocol_slot_diagnostic(
        &self,
        body: &CheckedBody,
        frame: fsl_foundation::diagnostic::ProtocolFrame<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        current: &ObjectEnvironment,
        session: filament_eval::SessionLimits,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        owner: &fsl_foundation::budget::DiagnosticBudget,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        InternalFault,
    > {
        crate::value::evaluate_protocol_slot_diagnostic(
            self, body, frame, current, session, identity, owner,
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
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        owner: &fsl_foundation::budget::DiagnosticBudget,
        points: (
            &crate::value::PreparedDiagnosticPoints<'_>,
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ),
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
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_join_predicate(self, function, arguments, meter)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_join_predicate_with_points_diagnostic(
        &self,
        function: &NodeKey,
        arguments: Vec<Value>,
        invocation: (
            filament_eval::SessionLimits,
            filament_semantic_value::identity_limits::IdentityLimits,
        ),
        owner: &fsl_foundation::budget::DiagnosticBudget,
        points: (
            &crate::value::PreparedDiagnosticPoints<'_>,
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ),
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
        reward: &Reward,
        arguments: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_reward(self, reward, arguments, meter)
    }

    fn state_clause(&self, name: &str) -> Option<&CheckedStateClause> {
        self.graph().state_clause(name)
    }

    fn state_clause_location(
        &self,
        name: &str,
    ) -> Option<filament_semantic_value::location::ExpressionLocation> {
        self.graph()
            .state_clause(name)
            .map(|clause| clause.body().location().clone())
    }

    fn protocol(&self, name: &str) -> Option<&CheckedProtocol> {
        self.graph().protocol(name)
    }

    fn protocol_node_keys(&self, name: &str) -> Option<&CheckedProtocolNodeKeys> {
        self.graph().protocol_node_keys(name)
    }

    fn own_field_ordinal(&self, owner: &EffectiveId, name: &str) -> Option<usize> {
        self.graph().own_field_ordinal(owner, name)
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
    ) -> Result<SymbolicFootprint, FootprintRefusal> {
        derive_selected_footprint_with_reference_literals(
            self.graph(),
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
            reference_literals,
            select,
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
    ) -> Result<SymbolicFootprint, FootprintRefusal> {
        derive_attempt_footprint_fallback_with_reference_literals(
            self.graph(),
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
            reference_literals,
            select,
        )
    }

    fn footprint(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        declaring: EffectiveId,
        operation: &OperationDeclaration,
        arguments: &[(String, EffectiveId)],
    ) -> Result<SymbolicFootprint, FootprintRefusal> {
        derive_footprint(
            self.graph(),
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
        )
    }

    fn constraint_reads(
        &self,
        model: &StateModel,
        name: &str,
    ) -> Option<Result<BodyReads, FootprintRefusal>> {
        let clause = self.state_clause(name)?;
        Some(
            derive_constraint_reads(self.graph(), model, clause).map(|reads| BodyReads {
                reads,
                literals: reference_literals_of(clause.body()),
            }),
        )
    }

    fn holds_reads(
        &self,
        _model: &StateModel,
        _clause: &NodeKey,
        _position: usize,
    ) -> Result<BodyReads, FootprintRefusal> {
        Err(SOURCE_ROUTE_FOOTPRINT)
    }

    fn activation_guard_reads(
        &self,
        _model: &StateModel,
        _clause: &NodeKey,
    ) -> Result<Option<BodyReads>, FootprintRefusal> {
        Err(SOURCE_ROUTE_FOOTPRINT)
    }

    fn slot_reads(
        &self,
        model: &StateModel,
        name: &str,
        parameters: &[(String, ValueType)],
        body: CheckedNode<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        derive_slot_reads(self.graph(), model, name, parameters, body)
    }

    fn node_reads(
        &self,
        model: &StateModel,
        name: &str,
        parameters: &[(String, ValueType)],
        body: CheckedNode<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        derive_node_reads(self.graph(), model, name, parameters, body)
    }

    fn atom_reads(
        &self,
        model: &StateModel,
        over: &(String, ValueType),
        condition: CheckedNode<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        derive_atom_reads(self.graph(), model, over, condition)
    }

    fn guard_reads(
        &self,
        model: &StateModel,
        binders: &[(String, ValueType)],
        condition: CheckedNode<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        derive_guard_reads(self.graph(), model, binders, condition)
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

#[implements("FR-487-AC-13", "FR-1000-AC-10")]
fn package_hyper_literal_restrictions(
    package: &BarePackage<'_>,
    clause: &CheckedHyperClause,
) -> Result<
    (
        Vec<(EffectiveId, Vec<u8>)>,
        BTreeSet<super::reference_bindings::ReferenceLiteralKey>,
    ),
    super::LettersRefusal,
> {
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
            .project_hyper_holds(&claim, index)
            .map_err(super::LettersRefusal::PackageHyperReferenceProjection)?;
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
    term: &fsl_package::BareClauseTerm,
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
    #[implements("FR-531-AC-76")]
    fn evaluate_aggregate_component(
        &self,
        clause: &NodeKey,
        slot: &fsl_package::CheckedUseLocationSlot,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        context: Option<(
            &filament_semantic_value::provenance::OccurrenceKey,
            &mut fsl_package::NativeJoinBudget,
        )>,
    ) -> Result<Option<Evaluation>, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_aggregate_component(
            self, clause, slot, over, captures, objects, meter, context,
        )
    }
    #[implements("FR-940-AC-39")]
    fn evaluate_probability_predicate(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        predicate: &NodeKey,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        objects: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_bare_probability_predicate(
            self, types, claim, predicate, objects, over, further, meter,
        )
    }

    fn package_state_graph_form(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Option<fsl_semantics::source::PackageStateGraphForm> {
        self.state_graph_claim_form(claim).ok()
    }

    fn evaluate_model_relation(
        &self,
        relation: &super::ModelRelationDescriptor,
        tuple: super::ModelRelationTuple<'_>,
        meter: &mut Meter,
    ) -> Result<crate::value::ModelRelationEvaluation, InternalFault> {
        crate::value::evaluate_model_relation_tuple(self, relation, tuple, meter)
    }

    fn package_protocol_observation(
        &self,
        model: &DomainPackageRef,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
        state: &fsl_semantics::model::state::ModelState,
        identity: fsl_semantics::model::observation::DocumentRef,
    ) -> Result<
        filament_semantic_value::admission::ObservationAdmission<
            fsl_package::AdmittedProtocolObservation<'static>,
        >,
        InternalFault,
    > {
        Ok(self.admit_protocol_state(model, packages, limits, state, identity))
    }

    #[implements("FR-940-AC-39")]
    fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
    ) -> Result<ClauseEvaluation, CallFailure> {
        crate::value::evaluate_bare_state_clause_with_types(
            self,
            clause,
            observations,
            types,
            meter,
        )
    }

    #[implements("FR-940-AC-39")]
    fn evaluate_clause_set(
        &self,
        clauses: &[(QualifiedName, &AdmittedObservations)],
        types: &filament_semantic_value::declaration::TypeEnvironment,
        fresh_meter: &mut dyn FnMut() -> Meter,
    ) -> Result<ClauseSetEvaluation, CallFailure> {
        crate::value::evaluate_clause_set(self, clauses, types, fresh_meter)
    }

    fn evaluate_holds(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_holds(self, atom, over, captures, objects, meter)
    }

    fn evaluate_package_capture(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_package_capture(
            self, clause, index, over, captures, objects, meter,
        )
    }

    #[allow(clippy::too_many_arguments)] // each value is an explicit evaluation input
    fn evaluate_model_holds(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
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
            meter,
        )
    }

    fn evaluate_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_guard(self, clause, over, objects, meter)
    }

    fn evaluate_model_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&str>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_model_guard(
            self,
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            meter,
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_holds_for_use(
            self,
            atom,
            over,
            captures,
            objects,
            meter,
            claim,
            native_budget,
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_package_capture_for_use(
            self,
            clause,
            index,
            over,
            captures,
            objects,
            meter,
            claim,
            native_budget,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_holds_for_use(
        &self,
        atom: &crate::value::HoldsAtom,
        over: Value,
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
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
            meter,
            claim,
            native_budget,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_guard_for_use(
            self,
            clause,
            over,
            objects,
            meter,
            claim,
            native_budget,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&str>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, crate::value::TemporalUseFailure> {
        CheckedPackageEvaluation::evaluate_model_guard_for_use(
            self,
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            meter,
            claim,
            native_budget,
        )
    }

    #[implements("FR-337-AC-11")]
    fn temporal_reference_literals(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
    ) -> (
        Vec<(EffectiveId, Vec<u8>)>,
        BTreeSet<super::reference_bindings::ReferenceLiteralKey>,
    ) {
        let mut literals = BTreeSet::new();
        let mut collect = |term: &fsl_package::BareClauseTerm| {
            collect_bare_temporal_literals(term, &mut literals);
        };
        for (index, formula) in clause.formula().nodes().iter().enumerate() {
            if matches!(
                formula,
                filament_checked::model::temporal::FormulaNode::Holds
            ) {
                if let Ok(term) = self.project_holds(key, index) {
                    collect(&term);
                }
            }
        }
        if let Ok(Some(term)) = self.project_guard(key) {
            collect(&term);
        }
        for index in 0..clause.captures().len() {
            if let Ok(term) = self.project_capture(key, index) {
                collect(&term);
            }
        }
        // Temporal clause terms have no component selector; unlike hyper
        // atoms, none of these roots is barred by the package projection.
        (literals.into_iter().collect(), BTreeSet::new())
    }

    fn evaluate_frame(
        &self,
        frame: &NodeKey,
        invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
        operations: &OperationTable,
        _meter: &mut Meter,
    ) -> Result<crate::value::FrameEvaluation, CallFailure> {
        crate::bare::evaluate_frame(self, operations, frame, invocation)
    }

    fn evaluate_collection_write(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        field: &str,
        written: &Written,
        meter: &mut Meter,
    ) -> Result<Option<WrittenCollection>, CallFailure> {
        CheckedPackageEvaluation::evaluate_collection_write(
            self,
            clause,
            observations,
            field,
            written,
            meter,
        )
    }

    fn evaluate_post_targets(
        &self,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        meter: &mut dyn FnMut(&mut dyn FnMut(&mut Meter)),
    ) -> Result<PostTargets, CallFailure> {
        crate::value::bare_post_targets(self, clause, observations, meter)
    }

    fn evaluate_hyper_holds(
        &self,
        clause: &CheckedHyperClause,
        atom: FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_hyper_holds(self, clause, atom, slots, components, meter)
    }

    #[implements("FR-487-AC-13", "FR-940-AC-72")]
    fn hyper_reference_bindings(
        &self,
        clause: &CheckedHyperClause,
        system: &super::ModelSystem<'_>,
    ) -> Result<super::ReferenceBindings, super::LettersRefusal> {
        let (mut literals, mut barred) = package_hyper_literal_restrictions(self, clause)?;
        literals.retain(|(object_type, _)| system.model.type_key(object_type.clone()).is_some());
        barred.retain(|literal| system.model.type_key(literal.object_type.clone()).is_some());
        super::ReferenceBindings::with_literals(
            &system.reference_bindings,
            literals,
            barred,
            &system.model,
            system.types,
            &system.populations,
            &system.universes,
            &system.initial_base,
        )
        .map_err(super::LettersRefusal::ReferenceBindingsAdmission)
    }

    #[implements("FR-487-AC-13", "FR-940-AC-72")]
    fn hyper_reference_literals(
        &self,
        clause: &CheckedHyperClause,
    ) -> Result<Vec<(EffectiveId, Vec<u8>)>, super::LettersRefusal> {
        package_hyper_literal_restrictions(self, clause).map(|(literals, _)| literals)
    }

    #[implements("FR-487-AC-13", "FR-940-AC-72")]
    fn evaluate_bound_hyper_holds(
        &self,
        clause: &CheckedHyperClause,
        atom: FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        bindings: &[&super::ReferenceBindings],
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        crate::value::evaluate_bare_hyper_holds_with_component_bindings(
            self, clause, atom, slots, components, bindings, meter,
        )
    }

    fn evaluate_hyper_match(
        &self,
        clause: &CheckedHyperClause,
        part: crate::hyper::MatchPart,
        conjunct: usize,
        labels: &[crate::hyper::StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        CheckedPackageEvaluation::evaluate_step_predicate(
            self, clause, part, conjunct, labels, meter,
        )
    }

    #[implements("FR-940-AC-39")]
    fn evaluate_state_predicate(
        &self,
        predicate: &dyn StatePredicate,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        let expression = predicate
            .package_expression()
            .ok_or_else(|| InternalFault::new("FR-940", "package-timed-predicate-is-present"))?;
        let projected = self
            .project_timed_predicate(expression)
            .map_err(|_| InternalFault::new("FR-940", "timed-predicate-projection-is-admitted"))?;
        let world = self
            .world()
            .map_err(|_| InternalFault::new("FR-940", "timed-predicate-world-is-admitted"))?;
        if projected.projection().has_unrepresented_types(types) {
            return Err(InternalFault::new(
                "FR-940",
                "timed-predicate-types-have-runtime-representations",
            ));
        }
        let mut bindings = vec![None; projected.projection().frame_slots()];
        let values = over
            .map(Value::Reference)
            .into_iter()
            .chain(further)
            .collect::<Vec<_>>();
        if values.len() != projected.parameters().len() {
            return Err(InternalFault::new(
                "FR-940",
                "timed-predicate-binding-count-matches-package-slots",
            ));
        }
        for ((_, slot), value) in projected.parameters().iter().zip(values) {
            let Some(target) = bindings.get_mut(*slot) else {
                return Err(InternalFault::new(
                    "FR-940",
                    "timed-predicate-binder-slot-is-in-projection",
                ));
            };
            *target = Some(value);
        }
        let bindings = bindings
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| {
                InternalFault::new("FR-940", "timed-predicate-projection-has-contiguous-slots")
            })?;
        crate::value::evaluate_bare_refinement_row_with_types(
            &world,
            types,
            projected.projection(),
            current,
            bindings,
            meter,
        )
    }

    fn evaluate_state_predicate_at_absent_key(
        &self,
        _predicate: &dyn StatePredicate,
        _current: &ObjectEnvironment,
        _key: ObjectReference,
        _binding: String,
        _meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn state_graph_reads(
        &self,
        model: &StateModel,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: fsl_semantics::source::PredicateRole,
    ) -> Result<BodyReads, FootprintRefusal> {
        let unresolved = || FootprintRefusal::Unresolved {
            what: "state-graph predicate",
        };
        let predicate = self
            .project_state_graph_predicate(claim, role)
            .map_err(|_| unresolved())?;
        let world = self.world().map_err(|_| unresolved())?;
        let over = predicate
            .parameters()
            .first()
            .map(|(_, slot)| *slot)
            .into_iter()
            .collect::<Vec<_>>();
        crate::value::package_term_reads(predicate.projection(), world.types(), model, &over)
    }

    #[implements("FR-940-AC-39")]
    fn evaluate_state_graph_predicate(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: fsl_semantics::source::PredicateRole,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        over: Option<ObjectReference>,
        further: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        let over = over.map_or(
            crate::value::StateGraphOver::None,
            crate::value::StateGraphOver::Bound,
        );
        crate::value::evaluate_bare_state_graph_predicate(
            self, types, claim, role, current, over, further, meter,
        )
    }

    fn evaluate_state_graph_predicate_at_absent_key(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        role: fsl_semantics::source::PredicateRole,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        current: &ObjectEnvironment,
        key: ObjectReference,
        binding: String,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        crate::value::evaluate_bare_state_graph_predicate(
            self,
            types,
            claim,
            role,
            current,
            crate::value::StateGraphOver::Absent { key, binding },
            Vec::new(),
            meter,
        )
    }

    fn evaluate_activation_guard(
        &self,
        _guard: &dyn StatePredicate,
        _current: &ObjectEnvironment,
        _bound: ObjectReference,
        _meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_activation_guard_at_absent_key(
        &self,
        _guard: &dyn StatePredicate,
        _current: &ObjectEnvironment,
        _key: ObjectReference,
        _binding: String,
        _meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_capture(
        &self,
        _capture: &dyn StatePredicate,
        _current: &ObjectEnvironment,
        _bindings: Vec<Value>,
        _absent: Option<(Vec<usize>, String)>,
        _meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_terminal_predicate(
        &self,
        predicate: TerminalWhen<'_>,
        current: &ObjectEnvironment,
        self_object: Option<ObjectReference>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        match predicate {
            TerminalWhen::Package(predicate) => crate::value::evaluate_bare_terminal_predicate(
                self,
                predicate,
                current,
                self_object,
                meter,
            ),
            TerminalWhen::Source(_) => Err(SOURCE_FORM),
        }
    }

    fn evaluate_refinement_row(
        &self,
        _row: &CheckedRow,
        _current: &ObjectEnvironment,
        _bindings: Vec<Value>,
        _meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_history_update(
        &self,
        _row: &CheckedRow,
        _states: (&ObjectEnvironment, &ObjectEnvironment),
        _bindings: Vec<Value>,
        _meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_protocol_slot(
        &self,
        _body: &CheckedBody,
        _frame: Vec<Option<Value>>,
        _current: &ObjectEnvironment,
        _meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_package_protocol_slot(
        &self,
        slot: &ProtocolSlot,
        supply: &ProtocolSupply<'_>,
        meter: &mut Meter,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        // This engine path supplies its own generated binder values; public
        // CheckedPackageEvaluation ports retain mandatory FR-390 origins.
        crate::value::evaluate_generated_package_protocol_slot(self, slot, supply, meter)
    }

    #[implements("FR-1048-AC-4")]
    fn package_protocol_proof(
        &self,
        repeat: &CheckedNodeId,
        kind: fsl_package::ProtocolProofKind,
    ) -> Result<fsl_package::BareProtocolProof, fsl_package::BareSelectionFailure> {
        let key = self.node_key(repeat).ok_or_else(|| {
            fsl_package::BareSelectionFailure::Slot(fsl_package::SlotSelectionFailure::Fault(
                PACKAGE_FORM,
            ))
        })?;
        self.select_protocol_proof(&key, kind)
    }

    #[implements("FR-1048-AC-4")]
    fn evaluate_package_protocol_proof(
        &self,
        proof: &fsl_package::BareProtocolProof,
        supply: &ProtocolSupply<'_>,
        meter: &mut Meter,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        crate::value::evaluate_generated_package_protocol_proof(self, proof, supply, meter)
    }

    fn evaluate_join_predicate(
        &self,
        _function: &NodeKey,
        _arguments: Vec<Value>,
        _meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn evaluate_reward(
        &self,
        _reward: &Reward,
        _arguments: Vec<Value>,
        _meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        Err(SOURCE_FORM)
    }

    fn state_clause(&self, _name: &str) -> Option<&CheckedStateClause> {
        None
    }

    fn state_clause_location(
        &self,
        name: &str,
    ) -> Option<filament_semantic_value::location::ExpressionLocation> {
        let declaration = self
            .state_clause_declarations()
            .ok()?
            .into_iter()
            .find(|declaration| declaration.name == name)?;
        let clause = self
            .project_state_clause(&declaration.identity, &declaration.name)
            .ok()?;
        let projection = clause.projection();
        projection.location(projection.root()).cloned()
    }

    fn protocol(&self, _name: &str) -> Option<&CheckedProtocol> {
        None
    }

    fn package_protocol(
        &self,
        name: &str,
    ) -> Option<fsl_package::protocol_view::ProtocolExecutionView<'_>> {
        fsl_package::AnalysisView::protocol_execution_named(self, name)
            .ok()
            .flatten()
    }

    fn package_protocol_slot(
        &self,
        node: &CheckedNodeId,
        member: &str,
        index: Option<usize>,
    ) -> Option<ProtocolSlot> {
        Some(ProtocolSlot {
            node: self.node_key(node)?,
            member: member.to_owned(),
            index,
        })
    }

    fn package_protocol_slot_binders(&self, slot: &ProtocolSlot) -> Option<Vec<NodeKey>> {
        let selected = self
            .select_protocol_slot(&fsl_package::ProtocolSlotDescriptor::new(
                slot.node.clone(),
                slot.member.clone(),
                slot.index,
            ))
            .ok()?;
        Some(
            selected
                .sources()
                .iter()
                .map(|source| source.binder().clone())
                .collect(),
        )
    }

    #[implements("FR-1048-AC-5")]
    fn package_protocol_node_reads(
        &self,
        model: &StateModel,
        name: &str,
        slot: &ProtocolSlot,
        over: Option<&NodeKey>,
    ) -> Result<BodyReads, ProtocolNodeReadError> {
        let selected = self.select_protocol_slot(&fsl_package::ProtocolSlotDescriptor::new(
            slot.node.clone(),
            slot.member.clone(),
            slot.index,
        ))?;
        let projection = self.project_protocol_slot(&selected)?;
        let parameters = selected
            .sources()
            .iter()
            .map(|source| (source.name().to_owned(), source.value_type().clone()))
            .collect::<Vec<_>>();
        let receivers = selected
            .sources()
            .iter()
            .filter(|source| Some(source.binder()) == over)
            .map(fsl_package::BareSource::index)
            .collect::<Vec<_>>();
        let world = self.world()?;
        crate::value::package_node_reads(
            &projection,
            world.types(),
            model,
            name,
            &parameters,
            &receivers,
        )
        .map_err(ProtocolNodeReadError::Footprint)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-226-AC-13")]
    fn package_protocol_node_reads_diagnostic(
        &self,
        model: &StateModel,
        name: &str,
        world: &fsl_package::BareWorld,
        slot: &fsl_package::BareSlot,
        projection: &fsl_package::ReaderProtocolProjection,
        over: &NodeKey,
        budget: &mut dyn fsl_semantics::source::footprint::FootprintBudget,
    ) -> Result<
        Result<BodyReads, fsl_semantics::source::footprint::FootprintDerivationError>,
        InternalFault,
    > {
        use fsl_semantics::source::footprint::FootprintDerivationError;

        if budget.reserve(8).is_err() {
            return Ok(Err(FootprintDerivationError::Denied));
        }
        if !world.belongs_to(self) {
            return Err(InternalFault::new(
                "FR-533",
                "native-footprint-world-is-owned-by-admitted-package",
            ));
        }

        let mut prepare = || -> Result<_, FootprintDerivationError> {
            let mut parameters = Vec::new();
            let mut receivers = Vec::new();
            for source in slot.sources() {
                budget
                    .work(1)
                    .map_err(|_| FootprintDerivationError::Denied)?;
                budget
                    .reserve(std::mem::size_of::<(&str, &ValueType)>())
                    .map_err(|_| FootprintDerivationError::Denied)?;
                let requested = parameters
                    .len()
                    .checked_add(1)
                    .and_then(|length| {
                        length.checked_mul(std::mem::size_of::<(&str, &ValueType)>())
                    })
                    .ok_or(FootprintDerivationError::SizeOverflow)?;
                parameters
                    .try_reserve_exact(1)
                    .map_err(|_| FootprintDerivationError::Allocation { requested })?;
                parameters.push((source.name(), source.value_type()));
                budget
                    .admit_node_comparisons(source.binder(), over, 1)
                    .map_err(|_| FootprintDerivationError::Denied)?;
                if source.binder() == over {
                    budget
                        .reserve(std::mem::size_of::<usize>())
                        .map_err(|_| FootprintDerivationError::Denied)?;
                    let requested = receivers
                        .len()
                        .checked_add(1)
                        .and_then(|length| length.checked_mul(std::mem::size_of::<usize>()))
                        .ok_or(FootprintDerivationError::SizeOverflow)?;
                    receivers
                        .try_reserve_exact(1)
                        .map_err(|_| FootprintDerivationError::Allocation { requested })?;
                    receivers.push(source.index());
                }
            }
            crate::value::package_node_reads_diagnostic(
                projection,
                world.types(),
                model,
                name,
                &parameters,
                &receivers,
                budget,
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
    ) -> Result<BodyReads, ProtocolNodeReadError> {
        let selected = self.select_protocol_slot(&fsl_package::ProtocolSlotDescriptor::new(
            slot.node.clone(),
            slot.member.clone(),
            slot.index,
        ))?;
        let projection = self.project_protocol_slot(&selected)?;
        let parameters = selected
            .sources()
            .iter()
            .map(|source| (source.name().to_owned(), source.value_type().clone()))
            .collect::<Vec<_>>();
        let world = self.world()?;
        crate::value::package_slot_reads(&projection, world.types(), model, name, &parameters)
            .map_err(ProtocolNodeReadError::Footprint)
    }

    fn package_node_key(&self, node: &CheckedNodeId) -> Option<NodeKey> {
        self.node_key(node)
    }

    fn package_protocol_operation(&self, anchor: &CheckedNodeId) -> Option<(EffectiveId, String)> {
        self.protocol_operation(anchor)
            .ok()
            .map(|operation| (operation.declaring, operation.operation))
    }

    fn package_protocol_role_model(&self, model: &CheckedNodeId) -> Option<EffectiveId> {
        self.protocol_role_model(model).ok()
    }

    fn package_protocol_parameter_type(
        &self,
        binder: &CheckedNodeId,
    ) -> Result<ValueType, fsl_package::BareSelectionFailure> {
        self.protocol_parameter_type(binder)
    }

    #[implements("FR-1048-AC-5")]
    fn package_protocol_activation_record_type(
        &self,
        binder: &CheckedNodeId,
    ) -> Result<ValueType, fsl_package::BareSelectionFailure> {
        self.protocol_activation_record_type(binder)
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
    ) -> Result<SymbolicFootprint, FootprintRefusal> {
        package_footprint(
            self,
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
            reference_literals,
            select,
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
    ) -> Result<SymbolicFootprint, FootprintRefusal> {
        package_footprint(
            self,
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
            reference_literals,
            select,
        )
    }

    fn footprint(
        &self,
        model: &StateModel,
        receiver_type: EffectiveId,
        declaring: EffectiveId,
        operation: &OperationDeclaration,
        arguments: &[(String, EffectiveId)],
    ) -> Result<SymbolicFootprint, FootprintRefusal> {
        package_footprint(
            self,
            model,
            receiver_type,
            declaring,
            operation,
            arguments,
            &ReferenceLiterals::new(),
            &|_| true,
        )
    }

    fn constraint_reads(
        &self,
        model: &StateModel,
        name: &str,
    ) -> Option<Result<BodyReads, FootprintRefusal>> {
        let declarations = match self.state_clause_declarations() {
            Ok(declarations) => declarations,
            Err(failure) => return Some(Err(selection_refusal(name, failure))),
        };
        let declaration = declarations
            .into_iter()
            .find(|declaration| declaration.name == name)?;
        Some(projected_clause(self, declaration).and_then(|clause| {
            let world = self
                .world()
                .map_err(|_| unresolved_package("package world"))?;
            crate::value::package_constraint_reads(world.types(), model, &clause)
        }))
    }

    #[implements("FR-337-AC-11")]
    #[allow(clippy::too_many_arguments)]
    fn evaluate_model_capture(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &super::ReferenceBindings,
        meter: &mut Meter,
        consuming: Option<(&OccurrenceKey, &mut fsl_package::NativeJoinBudget)>,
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
            meter,
            consuming,
        )
    }

    #[implements("FR-337-AC-14")]
    fn capture_reads(
        &self,
        model: &StateModel,
        clause: &NodeKey,
        index: usize,
    ) -> Result<BodyReads, FootprintRefusal> {
        let term = self
            .project_capture(clause, index)
            .map_err(|failure| selection_refusal("capture", failure))?;
        let world = self
            .world()
            .map_err(|_| unresolved_package("package world"))?;
        let receivers = receiver_slots(term.binders(), |_| true);
        crate::value::package_guard_reads(term.projection(), world.types(), model, &receivers)
    }

    #[implements("FR-337-AC-12")]
    fn package_captured_reads(
        &self,
        clause: &CheckedTemporalClause,
        key: &NodeKey,
    ) -> Result<Vec<usize>, FootprintRefusal> {
        let mut reads = std::collections::BTreeSet::new();
        for (position, node) in clause.formula().nodes().iter().enumerate() {
            if !matches!(node, filament_checked::model::temporal::FormulaNode::Holds) {
                continue;
            }
            let term = self
                .project_holds(key, position)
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
    ) -> Result<BodyReads, FootprintRefusal> {
        let term = self
            .project_holds(clause, position)
            .map_err(|failure| selection_refusal("holds", failure))?;
        let world = self
            .world()
            .map_err(|_| unresolved_package("package world"))?;
        let over = receiver_slots(term.binders(), |binder| binder == ClauseBinder::Over);
        crate::value::package_term_reads(term.projection(), world.types(), model, &over)
    }

    fn activation_guard_reads(
        &self,
        model: &StateModel,
        clause: &NodeKey,
    ) -> Result<Option<BodyReads>, FootprintRefusal> {
        let Some(term) = self
            .project_guard(clause)
            .map_err(|failure| selection_refusal("guard", failure))?
        else {
            return Ok(None);
        };
        let world = self
            .world()
            .map_err(|_| unresolved_package("package world"))?;
        let receivers = receiver_slots(term.binders(), |binder| {
            matches!(binder, ClauseBinder::Over | ClauseBinder::Trigger)
        });
        crate::value::package_guard_reads(term.projection(), world.types(), model, &receivers)
            .map(Some)
    }

    fn slot_reads(
        &self,
        _model: &StateModel,
        _name: &str,
        _parameters: &[(String, ValueType)],
        _body: CheckedNode<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        Err(NO_SOURCE_FOOTPRINT)
    }

    fn node_reads(
        &self,
        _model: &StateModel,
        _name: &str,
        _parameters: &[(String, ValueType)],
        _body: CheckedNode<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        Err(NO_SOURCE_FOOTPRINT)
    }

    fn atom_reads(
        &self,
        _model: &StateModel,
        _over: &(String, ValueType),
        _condition: CheckedNode<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        Err(NO_SOURCE_FOOTPRINT)
    }

    fn guard_reads(
        &self,
        _model: &StateModel,
        _binders: &[(String, ValueType)],
        _condition: CheckedNode<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        Err(NO_SOURCE_FOOTPRINT)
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
/// selection failure leaves the node unresolved.
fn selection_refusal(clause: &str, failure: fsl_package::BareSelectionFailure) -> FootprintRefusal {
    match failure {
        fsl_package::BareSelectionFailure::Unsupported(_) => FootprintRefusal::UnsupportedForm {
            clause: clause.to_owned(),
            form: "package expression form",
        },
        _ => unresolved_package("package node"),
    }
}

/// `declaration`'s body projected from the package's nodes.
fn projected_clause(
    package: &BarePackage<'_>,
    declaration: fsl_package::BareStateClauseDeclaration,
) -> Result<crate::value::ProjectedClause, FootprintRefusal> {
    let clause = package
        .project_state_clause(&declaration.identity, &declaration.name)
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
) -> Result<SymbolicFootprint, FootprintRefusal> {
    let world = package
        .world()
        .map_err(|_| unresolved_package("package world"))?;
    let mut clauses = Vec::new();
    for declaration in package
        .state_clause_declarations()
        .map_err(|_| unresolved_package("state clause declarations"))?
    {
        let anchored = declaration.operation.as_ref().is_some_and(|owner| {
            owner.declaring == declaring && owner.operation == operation.name()
        });
        if anchored && select(declaration.identity.clone()) {
            clauses.push(projected_clause(package, declaration)?);
        }
    }
    crate::value::package_operation_footprint(
        world.types(),
        model,
        &clauses,
        reference_literals,
        fsl_semantics::source::footprint::PackageOperation {
            receiver_type,
            declaring,
            operation,
            arguments,
        },
        select,
    )
}

/// The checked predicate of `role` of the source package's state-graph claim
/// at `claim`: a written one, which the port evaluates.
fn source_predicate<'p>(
    package: &'p CheckedPackage,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    role: fsl_semantics::source::PredicateRole,
) -> Result<&'p fsl_semantics::source::CheckedPredicateBody, InternalFault> {
    use fsl_semantics::source::{CheckedStatePredicate, StateGraphForm};
    let fault = |cause: &'static str| InternalFault::new("FR-940", cause);
    let claim = package
        .graph()
        .state_graph_claims()
        .iter()
        .find(|held| held.occurrence() == Some(claim))
        .ok_or_else(|| fault("state-graph-claim-is-in-the-package"))?;
    let (from, target) = match claim.form() {
        StateGraphForm::Possible { target } => (None, target),
        StateGraphForm::AlwaysPossible { from, target } => (Some(from), target),
        StateGraphForm::UniquePath { from, to } => (Some(from), to),
    };
    let predicate = match role {
        PredicateRole::From => from,
        PredicateRole::Target => Some(target),
    };
    match predicate {
        Some(CheckedStatePredicate::Checked(body)) => Ok(body),
        _ => Err(fault("state-graph-predicate-is-written")),
    }
}

#[cfg(test)]
mod tests {
    use super::{receiver_slots, ClauseBinder};
    use ix_trace_rs::trace;

    fn owner_fixture(
        profiles: &str,
        extra: &str,
    ) -> (
        fsl_package::CheckedPackage,
        fsl_semantics::model::intake::ModelPackageInput,
    ) {
        use filament_semantic_value::checking::{CheckMode, CheckingLimits};
        use fsl_semantics::model::accounting::ModelNormalizationLimits;
        let parser = fsl_cst::ParserContext::new();
        let packages = fsl_model_intake::package_input([include_bytes!(
            "../../../../examples/config-version/model.semantic-ir.json"
        )
        .as_slice()])
        .unwrap();
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\n{profiles}\nmodel M = \"example/config-version\";\n{extra}\ninvariant Valid using v on M::ConfigVersion at current {{ self.versionNumber >= 0 }}\n"
        );
        let parsed = fsl_cst::parse(
            &parser,
            fsl_foundation::SourceIdentity::new("test", "owner-retention"),
            "owner-retention.native",
            text.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .unwrap();
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).unwrap();
        let models = fsl_semantics::model::intake::admit_unit(
            &unit.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
        )
        .unwrap();
        let graph = fsl_semantics::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "owner-retention".to_owned(),
            unit,
            models,
            Vec::new(),
        )
        .unwrap()
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .unwrap();
        (fsl_package::CheckedPackage::link(graph), packages)
    }

    #[trace("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    #[test]
    fn actual_claim_context_keeps_equal_declarations_and_raw_formula_uses_distinct() {
        use crate::value::{CheckedPackageEvaluation, HoldsAtom};
        use filament_exact::{Meter, Origin, Role, Value};
        use filament_semantic_value::provenance::OccurrenceKey;
        let extra = "record Sample { ok: Boolean; }\n\
            temporal First using ep over (s: Sample) clock \"events\" on origin { holds(1 + 1 = 2) and holds(1 + 1 = 2) }\n\
            temporal Second using ep over (s: Sample) clock \"events\" on origin { holds(1 + 1 = 2) and holds(1 + 1 = 2) }\n";
        let (checked, _) = owner_fixture(
            "profile ep = \"filament.temporal.event-position.false-extension/v1\";",
            extra,
        );
        let clauses = checked.graph().temporal_clauses();
        assert_eq!(clauses.len(), 2);
        assert_eq!(clauses[0].identity(), clauses[1].identity());
        assert_ne!(clauses[0].claim(), clauses[1].claim());
        let filament_exact::ValueType::Composite(declaration) = &clauses[0].clause().over().1
        else {
            panic!("the actual checked over parameter names Sample");
        };
        let over = checked
            .graph()
            .evaluator_scope()
            .types()
            .record(
                declaration.clone(),
                vec![(
                    "ok",
                    filament_exact::FieldValue::Present(Value::Boolean(false)),
                )],
            )
            .expect("the original type owner admits the Sample fixture");
        let objects = fsl_semantics::model::object_environment::ObjectEnvironment::default();
        let mut joins = fsl_package::NativeJoinBudget::new(0, 0);
        let accounting = filament_exact::ScalarLimits {
            integer_bits: 1_000_000,
            decimal_digits: 1_000_000,
            scale_expansion: 1_000_000,
            text_input_bytes: 1_000_000,
            text_scalars: 1_000_000,
            normalized_scalars: 1_000_000,
            unit_edges: 1_000_000,
            value_occurrences: 1_000_000,
            work_units: 1_000_000,
            result_units: 1_000_000,
            projection_bytes: 1_000_000,
        };
        let mut locations = Vec::new();
        for clause in clauses {
            let claim = OccurrenceKey::new(clause.identity(), clause.claim().clone());
            for position in [1, 2] {
                let atom = HoldsAtom {
                    clause: clause.identity(),
                    position,
                };
                let mut meter = Meter::new(accounting);
                let evaluation = checked
                    .evaluate_holds_for_use(
                        &atom,
                        over.clone(),
                        &[],
                        &objects,
                        &mut meter,
                        &claim,
                        &mut joins,
                    )
                    .expect("the authentic source owner supplies its original body");
                assert!(matches!(
                    evaluation.outcome,
                    filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                        Value::Boolean(true)
                    ))
                ));
                // Completed evaluations carry no failure locus. Exercise the
                // same use's first unpaid primitive to observe its real site.
                let mut stopped_meter = Meter::new(filament_exact::ScalarLimits {
                    work_units: 0,
                    ..accounting
                });
                let stopped = checked
                    .evaluate_holds_for_use(
                        &atom,
                        over.clone(),
                        &[],
                        &objects,
                        &mut stopped_meter,
                        &claim,
                        &mut joins,
                    )
                    .expect("the source callback retains its original accounting stop");
                assert!(matches!(
                    stopped.outcome,
                    filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Incomplete(_))
                ));
                locations.push(
                    stopped.location.expect(
                        "the first unpaid written primitive retains its actual source site",
                    ),
                );
            }
        }
        for (index, location) in locations.iter().enumerate() {
            assert!(
                !locations[..index].contains(location),
                "equal declarations and uses retain their own source location"
            );
        }
        let wrong = OccurrenceKey::new(
            clauses[1].identity(),
            Origin::new(Role::new("claim"), u64::MAX),
        );
        let atom = HoldsAtom {
            clause: clauses[1].identity(),
            position: 2,
        };
        let mut meter = Meter::new(accounting);
        assert!(
            matches!(
                checked.evaluate_holds_for_use(
                    &atom,
                    over.clone(),
                    &[],
                    &objects,
                    &mut meter,
                    &wrong,
                    &mut joins,
                ),
                Err(crate::value::TemporalUseFailure::Call(_))
            ),
            "a foreign occurrence never falls back to the first equal declaration"
        );
    }

    fn owner_request<'a>(
        input: super::ModelCheckInput<'a>,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    ) -> super::super::ModelSimulationRequest<'a> {
        use fsl_semantics::model::observation::DocumentRef;
        super::super::ModelSimulationRequest {
            input,
            packages,
            normalization: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            snapshots,
            initial: vec![DocumentRef {
                authority: "test".into(),
                identity: "initial".into(),
            }],
            universes: vec![super::super::PopulationUniverse {
                population: filament_checked::key::DeclarationKey {
                    package: "example/config-version".into(),
                    node: "ix://example/config-version/config_history".into(),
                },
                keys: vec!["雪🙂ab".into(), "created".into()],
            }],
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: super::super::ExpansionLimits {
                max_candidates: 10000,
            },
            meter: filament_exact::ScalarLimits {
                integer_bits: 1_000_000,
                decimal_digits: 1_000_000,
                scale_expansion: 1_000_000,
                text_input_bytes: 1_000_000,
                text_scalars: 1_000_000,
                normalized_scalars: 1_000_000,
                unit_edges: 1_000_000,
                value_occurrences: 1_000_000,
                work_units: 1_000_000,
                result_units: 1_000_000,
                projection_bytes: 1_000_000,
            },
            emit: fsl_package::EmitLimits::new(16_777_216),
        }
    }

    fn owner_snapshots() -> fsl_semantics::model::observation::DocumentProvision {
        use fsl_semantics::model::observation::DocumentRef;
        let document = serde_json::json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "initial"},
            "observation": "current", "anchor": {"kind": "initialization", "name": "start"},
            "model": {"identity": "example/config-version"},
            "populations": [{"population": "ix://example/config-version/config_history", "complete": true,
                "objects": [{"key": "雪🙂ab", "type": "ix://example/config-version/ConfigVersion",
                    "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}}]}]
        });
        std::collections::BTreeMap::from([(
            DocumentRef {
                authority: "test".into(),
                identity: "initial".into(),
            },
            serde_json::to_vec(&document).unwrap(),
        )])
    }

    fn assert_runtime_catalog_owner(
        system: &super::super::ModelSystem<'_>,
        catalog: &fsl_package::ReferenceCatalog<'_>,
    ) {
        use fsl_semantics::model::accounting::{NormalizationChargePoint, NormalizationLimitKind};
        let owners = system.reference_normalized_models();
        assert!(std::ptr::eq(owners, catalog.snapshot_models().unwrap()));
        assert!(!catalog.declarations().is_empty());
        for declaration in catalog.declarations() {
            let owner = declaration.normalization_owner().unwrap();
            assert!(owners.iter().any(|actual| std::ptr::eq(actual, owner)));
            let (effective, universe) = system
                .reference_model()
                .reference_components(declaration.key())
                .unwrap();
            assert!(std::ptr::eq(effective, declaration.effective()));
            assert!(std::ptr::eq(universe, declaration.universe()));
            let before = owner.consumed(NormalizationLimitKind::WorkUnits);
            declaration
                .normalization_owner()
                .unwrap()
                .charge_reference_work(NormalizationChargePoint::ReferenceResult, 3)
                .unwrap();
            assert_eq!(
                owner.consumed(NormalizationLimitKind::WorkUnits),
                before + 3
            );
        }
    }

    #[trace("FR-940-AC-61")]
    #[test]
    fn source_and_admitted_runtime_catalogs_retain_original_preparation_owners() {
        use super::super::ModelSystem;
        use super::{ModelCheckInput, PackageModelInput};
        let (checked, packages) = owner_fixture("", "");
        let snapshots = owner_snapshots();
        let input = ModelCheckInput::source(&checked);
        assert!(input.normalized_models().is_none());
        assert!(input.source_read.is_none());
        let source = ModelSystem::new(owner_request(input, &packages, &snapshots)).unwrap();
        assert!(source.input().reference_source_owner().is_some());
        let mut joins = fsl_package::NativeJoinBudget::new(10_000_000, 10_000_000);
        let source_catalog = fsl_package::ReferenceCatalog::from_checked_model(
            &checked,
            source.reference_model(),
            &mut joins,
        )
        .unwrap();
        assert_runtime_catalog_owner(&source, &source_catalog);
        assert!(source_catalog.package().is_none());

        let emission = fsl_package::emit(
            &checked,
            &fsl_package::EmitRequest::new(fsl_package::EmitLimits::new(16_777_216)),
        )
        .unwrap();
        let read = fsl_package::read_evaluation_emission(
            &checked,
            &emission,
            fsl_semantics::library::LibraryName::new(checked.graph().package_name().to_owned())
                .unwrap(),
            &packages,
            fsl_package::V2ReadLimits::bounded(16_777_216),
            fsl_package::EmitLimits::new(16_777_216),
            fsl_package::SourceWitnessSupplier::new(&emission),
        )
        .unwrap();
        let identities = emission.identity_rows(read.admitted(), &mut joins).unwrap();
        let equality = emission
            .equality_witness(read.admitted(), &mut joins)
            .unwrap();
        let identity_bytes = identities.to_bytes(read.admitted()).unwrap();
        let equality_bytes = equality.to_bytes(read.admitted()).unwrap();
        let identities =
            fsl_package::ReadIdentityRows::read(&identity_bytes, read.admitted(), &mut joins)
                .unwrap();
        let equality =
            fsl_package::ReadEqualityRows::read(&equality_bytes, read.admitted()).unwrap();
        let bare = fsl_package::BarePackage::new(read.admitted())
            .with_canonical_bytes(read.canonical_bytes())
            .with_supply(
                fsl_package::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut joins,
            )
            .unwrap();
        let prepared = PackageModelInput::of(
            &bare,
            &packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        )
        .unwrap();
        let input = prepared.input();
        assert!(input.package_owner().is_some());
        let owners = input.normalized_models().unwrap().clone();
        assert!(std::sync::Arc::ptr_eq(
            &owners,
            prepared
                .refinement_model()
                .shared_normalized_models()
                .unwrap()
        ));
        let admitted = ModelSystem::new(owner_request(input, &packages, &snapshots)).unwrap();
        assert!(std::sync::Arc::ptr_eq(
            &owners,
            admitted.input().normalized_models().unwrap()
        ));
        let admitted_catalog = fsl_package::ReferenceCatalog::from_admitted_model(
            read.admitted(),
            admitted.reference_model(),
            &mut joins,
        )
        .unwrap();
        assert_runtime_catalog_owner(&admitted, &admitted_catalog);
        assert!(std::ptr::eq(
            admitted_catalog.package().unwrap(),
            read.admitted()
        ));
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        assert_eq!(
            source
                .state_key(
                    &source
                        .initial_states()
                        .expect("the fixture native initial domain constructs")[0],
                    identity
                )
                .unwrap(),
            admitted
                .state_key(
                    &admitted
                        .initial_states()
                        .expect("the fixture native initial domain constructs")[0],
                    identity
                )
                .unwrap()
        );
        assert!(source
            .invariant_findings_at(
                &source
                    .initial_states()
                    .expect("the fixture native initial domain constructs")[0]
            )
            .unwrap()
            .is_empty());
        assert!(admitted
            .invariant_findings_at(
                &admitted
                    .initial_states()
                    .expect("the fixture native initial domain constructs")[0]
            )
            .unwrap()
            .is_empty());
        let mut mixed = prepared.input();
        mixed.types = source.input().types;
        assert!(mixed.package_owner().is_none());
        let mut mixed = source.input().clone();
        mixed.types = admitted.input().types;
        assert!(mixed.reference_source_owner().is_none());
        let mut mixed = prepared.input();
        mixed.normalized_models = source.input().normalized_models().cloned();
        assert!(mixed.package_owner().is_none());
    }

    #[trace("FR-940-AC-61", "FR-621-AC-31")]
    #[test]
    fn source_runtime_owner_and_available_invariant_survive_graph_only_emission() {
        let extra = "record Sample { ok: Boolean; }\ntemporal Unused using ep over (s: Sample) clock \"events\" on origin { always[0, 1] holds(s.ok) }\n";
        let (checked, packages) = owner_fixture(
            "profile ep = \"filament.temporal.event-position.false-extension/v1\";",
            extra,
        );
        let fsl_package::AnalysisEmission::GraphOnly { graph, refusal } = fsl_package::emit(
            &checked,
            &fsl_package::EmitRequest {
                temporal_selections: Some(&[]),
                ..fsl_package::EmitRequest::new(fsl_package::EmitLimits::new(16_777_216))
            }
            .analysis(),
        ) else {
            panic!("only the unrelated temporal clock selection is unavailable")
        };
        assert_eq!(graph.unavailable().len(), 1);
        let original_nodes = graph.graph().keys().to_vec();
        let snapshots = owner_snapshots();
        let system = super::super::ModelSystem::new(owner_request(
            super::ModelCheckInput::source(&checked),
            &packages,
            &snapshots,
        ))
        .unwrap();
        let mut joins = fsl_package::NativeJoinBudget::new(10_000_000, 10_000_000);
        let catalog = fsl_package::ReferenceCatalog::from_checked_model(
            &checked,
            system.reference_model(),
            &mut joins,
        )
        .unwrap();
        assert_runtime_catalog_owner(&system, &catalog);
        assert!(system.input().source_read.is_none());
        assert!(system
            .invariant_findings_at(
                &system
                    .initial_states()
                    .expect("the fixture native initial domain constructs")[0]
            )
            .unwrap()
            .is_empty());
        assert_eq!(graph.graph().keys(), original_nodes);
        assert_eq!(graph.unavailable().values().next().unwrap(), &refusal);
    }

    #[trace("FR-940-AC-61")]
    #[test]
    fn shared_prepared_owners_and_probability_work_do_not_authenticate_another_runtime_observation()
    {
        use super::super::ModelSystem;
        let (checked, packages) = owner_fixture("", "");
        let snapshots = owner_snapshots();
        let mut input = super::ModelCheckInput::source(&checked);
        input
            .prepare_normalized_models(
                &packages,
                fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            )
            .unwrap();
        let owners = input.normalized_models().unwrap().clone();
        let request = owner_request(input, &packages, &snapshots);
        let scope = filament_exact::WorkScope::new(request.meter);
        let cancel = filament_exact::Cancel::new();
        let first =
            ModelSystem::new_probability_worker(request.clone(), scope.clone(), &cancel).unwrap();
        let second = ModelSystem::new_probability_worker(request, scope, &cancel).unwrap();
        assert!(std::sync::Arc::ptr_eq(
            &owners,
            first.input().normalized_models().unwrap()
        ));
        assert!(std::sync::Arc::ptr_eq(
            &owners,
            second.input().normalized_models().unwrap()
        ));
        let observed = first
            .observe(
                first
                    .initial_states()
                    .expect("the fixture native initial domain constructs")[0]
                    .state(),
            )
            .unwrap();
        assert!(std::ptr::eq(
            first.observation_environment(&observed).unwrap(),
            observed.environment()
        ));
        assert!(second.observation_environment(&observed).is_none());
        first.share_evaluation_meter(first.meter_limits());
        assert!(first.observation_environment(&observed).is_some());
        assert!(second.observation_environment(&observed).is_none());
    }

    #[trace("FR-940-AC-61")]
    #[test]
    fn prepared_source_runtime_keeps_implicit_source_package_and_checked_clock_data() {
        let extra = "dimension Time; unit ms : Time = rational(1, 1); time Call dense unit ms;\nobject Call { x: Clock; }\n";
        let (checked, packages) =
            owner_fixture("profile t = \"filament.temporal.complete/v1\";", extra);
        let mut input = super::ModelCheckInput::source(&checked);
        assert!(!input.source_packages.is_empty());
        assert!(!input.timed_models.is_empty());
        input
            .prepare_normalized_models(
                &packages,
                fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            )
            .unwrap();
        let owners = input.normalized_models().unwrap();
        let source_package = &checked.graph().source_packages()[0];
        let source_owner = owners
            .iter()
            .find(|owner| owner.view().model_selection() == &source_package.model_selection)
            .unwrap();
        let scoped = fsl_semantics::model::state::StateModel::from_prepared_models(
            &[] as &[filament_checked::model::domain_package::DomainPackageRef],
            input.types,
            owners,
        )
        .unwrap();
        assert!(std::sync::Arc::ptr_eq(
            owners,
            scoped.shared_normalized_models().unwrap()
        ));
        assert!(scoped
            .object_type_identities_for_package(&source_package.model_selection.identity)
            .is_some());
        assert!(scoped
            .object_type_identities_for_package("example/config-version")
            .is_none());
        assert!(source_owner
            .view()
            .type_identities()
            .keys()
            .any(|key| key.node.ends_with("/Call")));
        assert!(std::ptr::eq(
            input.clock_declarations.unwrap(),
            checked.graph().clock_declaration_table()
        ));
        assert!(input.reference_source_owner().is_some());
    }

    /// FR-940-AC-11, FR-156: a package term gives frame slots to the binders
    /// it reads and the next slots to the variables it introduces, so the
    /// receiver is the slot of the `over` binder (and, for a guard, of the
    /// trigger binder), whatever number that is.
    #[trace("TC-3034", "FR-940-AC-11")]
    #[test]
    fn the_receiver_slots_follow_the_binder_a_term_reads() {
        let binders = [(0, ClauseBinder::Trigger), (1, ClauseBinder::Capture(0))];
        assert_eq!(
            receiver_slots(&binders, |b| b == ClauseBinder::Over),
            Vec::<usize>::new()
        );
        assert_eq!(
            receiver_slots(&binders, |b| matches!(
                b,
                ClauseBinder::Over | ClauseBinder::Trigger
            )),
            [0]
        );
        let binders = [(2, ClauseBinder::Over), (3, ClauseBinder::Trigger)];
        assert_eq!(receiver_slots(&binders, |b| b == ClauseBinder::Over), [2]);
        assert_eq!(
            receiver_slots(&binders, |b| matches!(
                b,
                ClauseBinder::Over | ClauseBinder::Trigger
            )),
            [2, 3]
        );
    }
}
