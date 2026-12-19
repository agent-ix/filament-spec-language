// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-027 TS-6, PX-2: what the model checker, its closure checker and replay
//! read of a subject's transition system beside FR-101's
//! [`TransitionSystem`]. [`crate::simulation::model::ModelSystem`] and
//! [`crate::simulation::protocol::ProtocolSystem`] implement it, so one
//! engine checks a model subject and a protocol subject.

use filament_semantic_value::identity_limits::IdentityLimits;
use ix_trace_rs::implements;
use std::borrow::Cow;

use crate::fairness::{Constraint, Identity, Strength};
use crate::simulation::expansion::{Expansion, ExpansionStop};
use crate::simulation::explore::TransitionSystem;
use crate::simulation::key::StateKey;
use fsl_foundation::diagnostic::EncodingRefusal;
use crate::simulation::model::{
    BoundModelSystem, BoundScalarEvaluator, ModelFinding, ModelSimState, ModelSystem,
    TerminalClass,
};
use crate::simulation::protocol::{
    AccessRecord, BlockedThread, DataRace, ProtocolFairness, ProtocolFairnessError,
    ProtocolLoopProofViolation, ProtocolTransition,
};
use filament_checked::model::protocol::CheckedProtocolFairness;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity};
use filament_semantic_value::model_transition::ModelTransition;

/// What a method bound left of a state unexpanded: a store the memory bound
/// cut (ADR-025 MB-3), or an `activate` step the instance bound did not
/// expand (ADR-027 AE-4). Either makes the state limited.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Cut {
    /// The memory bound left a store of the state unexpanded.
    pub memory: bool,
    /// A send offered to a full protocol channel was left unexpanded.
    pub messages: bool,
    /// The state has `max_live_instances` live instances and an `activate`
    /// step enabled.
    pub instances: bool,
    /// The steps a bound cut, each named by a representative identity of its
    /// thread and node: a step disabled only by a bound reads as enabled to
    /// fairness, so a bound never makes an unfair lasso fair (ADR-025 MF-4).
    pub steps: Vec<ProtocolTransition>,
}

/// An expansion, and what a method bound left of its state unexpanded.
pub type Bounded<T, S> = (Expansion<T, S, ModelFinding>, Cut);

/// A subject's transition identity, and the fairness set member a clause
/// over the subject carries: an operation constraint for a model subject
/// (FR-123), a protocol member with its target and origin for a protocol
/// subject (FR-212).
pub trait SubjectTransition: Clone + Eq + std::fmt::Debug {
    /// One member of a fairness set over the subject.
    type Fairness: Clone + Eq + std::fmt::Debug;

    /// The decisive position of a formula lasso for this subject. Most
    /// liveness counterexamples are decided at the loop origin (position 0);
    /// task-derived deadline-miss lassos decide at their recorded miss step.
    fn formula_lasso_trace_position(_prefix: &[Self]) -> Option<u64> {
        Some(0)
    }

    /// The shared-location access the step makes, when it makes one under a
    /// weak memory model (ADR-025 DR-3).
    fn access(&self) -> Option<&AccessRecord> {
        None
    }

    /// The data race the step completes, when it completes one (ADR-025
    /// DR-4).
    fn race(&self) -> Option<&DataRace> {
        None
    }
}

impl SubjectTransition for ModelTransition {
    type Fairness = FairnessConstraint;
}

impl SubjectTransition for ProtocolTransition {
    type Fairness = ProtocolFairness;

    fn access(&self) -> Option<&AccessRecord> {
        ProtocolTransition::access(self)
    }

    fn race(&self) -> Option<&DataRace> {
        ProtocolTransition::race(self)
    }
}

/// Why a clause's fairness set could not be resolved to the kernels'
/// constraints over a graph's transitions (FR-339).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ConstraintError {
    /// Canonical numbering stopped under the operation identity allowance.
    #[error(transparent)]
    Encoding(#[from] EncodingRefusal),
    /// A fairness constraint names an operation the subject does not declare.
    #[error("the fairness constraint on `{name}` names an operation the subject does not declare")]
    UnknownOperation {
        /// The operation's resolved name.
        name: String,
    },
    /// The protocol subject's fairness set did not build.
    #[error(transparent)]
    Protocol(#[from] ProtocolFairnessError),
    /// A transition the graph holds has no identity number.
    #[error("a transition of the graph has no identity number")]
    Unnumbered,
}

/// A canonical protocol edge lifted to its concrete transition and target
/// state; `None` when the subject's edges are already concrete.
pub(super) type LiftedEdge<T, S> = Option<(T, S)>;

/// Number a transition, retaining canonical encoding failures separately
/// from a transition absent from the recorded graph.
pub type TransitionNumbering<'a, T> = dyn Fn(&T) -> Result<Option<Identity>, EncodingRefusal> + 'a;

/// A refusal encountered while admitting initial states for a check.
#[derive(Debug, thiserror::Error)]
pub enum InitialStateRefusal {
    /// The next distinct root would exceed the state budget.
    #[error("initial states exceed max_states {0}")]
    OverBudget(usize),
    /// An initial root has no canonical encoding.
    #[error(transparent)]
    Encoding(#[from] EncodingRefusal),
    /// Canonicalizing a root stopped.
    #[error("initial-state canonicalization stopped: {0:?}")]
    Expansion(ExpansionStop),
    /// The original refusal from settling the root.
    #[error(transparent)]
    Construction(crate::simulation::protocol::ProtocolRefusal),
}

type InitialRoot<S> = Option<Result<S, InitialStateRefusal>>;

/// A subject's transition system as EN-1 and replay read it.
pub trait SubjectSystem:
    TransitionSystem<Finding = ModelFinding, State: Clone, TransitionId: SubjectTransition>
{
    /// Model initial states generated by this subject during its current run.
    #[cfg(feature = "test-support")]
    #[implements("FR-126-AC-26")]
    fn generated_model_initial_states(&self) -> u64 {
        0
    }

    /// Protocol initial states constructed by this subject during its current run.
    #[cfg(feature = "test-support")]
    #[implements("FR-126-AC-26")]
    fn constructed_protocol_initial_states(&self) -> u64 {
        0
    }

    /// The initial states in declaration order for exploration. Protocols
    /// check root identity against `max_states` before settling a distinct
    /// root. The caller also checks the budget on the resulting state keys.
    fn initial_for_check(
        &self,
        _max_states: usize,
    ) -> impl Iterator<Item = Result<Self::State, InitialStateRefusal>> + '_ {
        self.initial_iter()
            .map(|state| state.map_err(|error| InitialStateRefusal::Construction(error.into())))
    }

    /// [`Self::initial_for_check`] under the symmetry policy this check uses
    /// when it keys roots. Subjects without a specialized initial recipe use
    /// the ordinary iterator.
    fn initial_for_check_with_symmetry<'a>(
        &'a self,
        max_states: usize,
        _symmetry: &'a crate::simulation::SymmetryGroup,
    ) -> impl Iterator<Item = Result<Self::State, InitialStateRefusal>> + 'a {
        self.initial_for_check(max_states)
    }

    /// Generate initial roots with the operation's canonical identity allowance.
    fn initial_for_check_with_identity<'a>(
        &'a self,
        max_states: usize,
        symmetry: &'a crate::simulation::SymmetryGroup,
        _identity: IdentityLimits,
    ) -> impl Iterator<Item = Result<Self::State, InitialStateRefusal>> + 'a {
        self.initial_for_check_with_symmetry(max_states, symmetry)
    }

    /// Generate initial roots under the search's symmetry and identity policy.
    /// A bounded caller reports the number of distinct roots already admitted
    /// by its spill index before asking for each next recipe. An unbounded
    /// caller passes None and lets the generator maintain a resident index.
    #[implements("FR-126-AC-26", "FR-126-AC-34")]
    fn initial_for_search<'a>(
        &'a self,
        max_states: usize,
        symmetry: Option<&'a crate::simulation::SymmetryGroup>,
        identity: Option<IdentityLimits>,
        _observed_distinct: Option<&'a std::cell::Cell<usize>>,
    ) -> Box<dyn Iterator<Item = Result<Self::State, InitialStateRefusal>> + 'a> {
        match (symmetry, identity) {
            (Some(group), Some(identity)) => {
                Box::new(self.initial_for_check_with_identity(max_states, group, identity))
            }
            (Some(group), None) => {
                Box::new(self.initial_for_check_with_symmetry(max_states, group))
            }
            (None, _) => Box::new(self.initial_for_check(max_states)),
        }
    }

    /// Pull one root with access to the original admitted payloads. Protocols
    /// use them to reuse a settled root before executing start a second time.
    #[implements("FR-126-AC-26", "FR-126-AC-34")]
    fn bounded_initials<'a, P: 'a>(
        &'a self,
        max_states: usize,
        group: &'a crate::simulation::SymmetryGroup,
        identity: IdentityLimits,
        observed_distinct: &'a std::cell::Cell<usize>,
        _state_of: impl Fn(&P) -> &Self::State + 'a,
    ) -> impl FnMut(&[(usize, P)]) -> InitialRoot<Self::State> + 'a {
        let mut roots = self.initial_for_search(
            max_states,
            Some(group),
            Some(identity),
            Some(observed_distinct),
        );
        move |_: &[(usize, P)]| roots.next()
    }

    /// A target-specific loop-proof violation encoded in `state`, if this
    /// subject is an FR-730 proof-product run.
    fn loop_proof_violation<'s>(
        &self,
        _state: &'s Self::State,
    ) -> Option<&'s ProtocolLoopProofViolation> {
        None
    }

    /// FR-101's complete RFC 8785 canonical state-key bytes for `state`.
    ///
    /// # Errors
    ///
    /// [`EncodingRefusal`] when the key has no RFC 8785 encoding.
    fn state_key(
        &self,
        state: &Self::State,
    ) -> Result<(Vec<u8>, crate::simulation::StateKey), EncodingRefusal>;

    /// FR-101's canonical state key for internal simulation ordering.
    fn canonical_state_key(&self, state: &Self::State) -> Result<StateKey, EncodingRefusal>;

    /// The key used only for closing a loop. Protocols canonicalise delivery
    /// labels outside the checked item's read set; step post-states stay concrete.
    fn loop_state_key(&self, state: &Self::State) -> Result<StateKey, EncodingRefusal> {
        self.canonical_state_key(state)
    }

    /// The operation-bound key for loop closure, preserving a subject's quotient.
    fn loop_state_key_with_identity(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
    ) -> Result<StateKey, EncodingRefusal> {
        self.encoded_state_key(state, identity)
    }

    /// Lift a canonical protocol edge from a concrete source. `None` means
    /// this subject has no delivery-label quotient and the edge is concrete.
    ///
    /// # Errors
    /// Stops when expansion fails or the edge has no concrete counterpart.
    fn concrete_cycle_step(
        &self,
        _source: &Self::State,
        _transition: &Self::TransitionId,
        _target: &Self::State,
    ) -> Result<LiftedEdge<Self::TransitionId, Self::State>, ExpansionStop> {
        Ok(None)
    }

    /// Lift an edge under the selected operation identity allowance.
    fn concrete_cycle_step_with_identity(
        &self,
        source: &Self::State,
        transition: &Self::TransitionId,
        target: &Self::State,
        _identity: IdentityLimits,
    ) -> Result<
        LiftedEdge<Self::TransitionId, Self::State>,
        crate::simulation::model::ModelKeyExpansionError,
    > {
        self.concrete_cycle_step(source, transition, target)
            .map_err(Into::into)
    }

    /// FR-101's canonical bytes of `transition`, which order successors.
    ///
    /// # Errors
    ///
    /// [`EncodingRefusal`] when the identity has no RFC 8785 encoding.
    fn transition_key(&self, transition: &Self::TransitionId) -> Result<Vec<u8>, EncodingRefusal>;

    /// FR-124 and ADR-027 PD-1, PD-2, AE-4: the class of `state`, whose
    /// bounded expansion is `expansion` and `cut`. A state left with an
    /// `activate` step unexpanded (`cut.instances`) is never terminal, and
    /// under `activation on each` a state whose every step is an `activate`
    /// is classed as one with no step.
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] when a `terminal when` predicate's evaluation
    /// stops.
    fn terminal_class(
        &self,
        state: &Self::State,
        expansion: &Expansion<Self::TransitionId, Self::State, ModelFinding>,
        cut: Cut,
    ) -> Result<TerminalClass, ExpansionStop>;

    /// Whether `transition` counts for interval distance (ADR-027 PB-3):
    /// every step of a model subject does, ADR-018's reading.
    fn counts_step(&self, _transition: &Self::TransitionId) -> bool {
        true
    }

    /// FR-339: the kernels' resolved constraints of a TP-4 clause's
    /// `authored` fairness over `transitions`, the transitions of the checked
    /// graph (its edge labels and every state's enabled set), ascending by
    /// their FR-101 canonical bytes and numbered by `identity`. A model
    /// subject resolves FR-123's constraints in the clause's order (a `whole`
    /// constraint covers every transition of its operation, an `each`
    /// constraint is one constraint per such transition, in `transitions`'
    /// order). A protocol subject resolves its fairness set (FR-212) with the
    /// clause's `authored_targets`, the checked protocol-node targets of its
    /// `fair` members; a model subject has none and ignores them.
    ///
    /// # Errors
    ///
    /// [`ConstraintError`] when a constraint names an operation the subject
    /// does not declare, the protocol's fairness set does not build, or
    /// `identity` numbers a transition not in `transitions`.
    fn clause_constraints(
        &self,
        authored: &[FairnessConstraint],
        authored_targets: &[CheckedProtocolFairness],
        transitions: &[Self::TransitionId],
        identity: &TransitionNumbering<'_, Self::TransitionId>,
    ) -> Result<Vec<Constraint>, ConstraintError>;

    /// The model state a temporal atom reads at `state` (ADR-027 PB-2, SE-1
    /// g): the state itself for a model subject.
    fn atom_state<'s>(&self, state: &'s Self::State) -> Cow<'s, ModelSimState>;

    /// The protocol step a temporal atom reads at the position `transition`
    /// reaches, `None` for the initial position (FSpec FR-828 "Values at a
    /// position"). A model subject has no protocol step and gives `None`, so a
    /// step identity read at its positions stays refused.
    fn step_position(
        &self,
        _transition: Option<&Self::TransitionId>,
    ) -> Option<fsl_semantics::model::object_environment::StepPosition> {
        None
    }

    /// ADR-027 PD-4: the waiting threads of `state`, a deadlock
    /// counterexample's last state, reached by the steps `prefix`, from
    /// which a `Displaced` cause is read; none for a model subject.
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] when an evaluation stops.
    fn blocked(
        &self,
        state: &Self::State,
        prefix: &[&Self::TransitionId],
    ) -> Result<Vec<BlockedThread>, ExpansionStop>;

    /// The expansion of `state`, and what a method bound left of it
    /// unexpanded (ADR-025 MB-3, ADR-027 AE-4); never anything for a subject
    /// with no method bound.
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] as [`TransitionSystem::successors`] returns it.
    fn successors_bounded(
        &self,
        state: &Self::State,
    ) -> Result<Bounded<Self::TransitionId, Self::State>, ExpansionStop> {
        Ok((self.successors(state)?, Cut::default()))
    }

    /// Expand under the selected operation identity allowance.
    fn successors_bounded_with_identity(
        &self,
        state: &Self::State,
        _identity: IdentityLimits,
    ) -> Result<
        Bounded<Self::TransitionId, Self::State>,
        crate::simulation::model::ModelKeyExpansionError,
    > {
        self.successors_bounded(state).map_err(Into::into)
    }

    /// Explain a blocked state without resetting its identity allowance.
    fn blocked_with_identity(
        &self,
        state: &Self::State,
        prefix: &[&Self::TransitionId],
        _identity: IdentityLimits,
    ) -> Result<Vec<BlockedThread>, crate::simulation::model::ModelKeyExpansionError> {
        self.blocked(state, prefix).map_err(Into::into)
    }

    /// Produce a reported transition under the selected identity allowance.
    fn reported_with_identity(
        &self,
        transition: Self::TransitionId,
        post: &Self::State,
        _identity: IdentityLimits,
    ) -> Result<Self::TransitionId, crate::simulation::model::ModelKeyExpansionError> {
        self.reported(transition, post).map_err(Into::into)
    }

    /// `transition` as a counterexample step reports it, `post` its
    /// post-state: a protocol step over a weak `parallel` carries the
    /// post-state's memory component (ADR-025 MK-1); every other step is
    /// its identity. Called only for the steps a counterexample or a replay
    /// reports, never for every explored successor.
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] when the component has no canonical form.
    fn reported(
        &self,
        transition: Self::TransitionId,
        _post: &Self::State,
    ) -> Result<Self::TransitionId, ExpansionStop> {
        Ok(transition)
    }
}

impl SubjectSystem for ModelSystem<'_> {
    #[cfg(feature = "test-support")]
    #[implements("FR-126-AC-26")]
    fn generated_model_initial_states(&self) -> u64 {
        self.generated_initial_count()
    }

    fn initial_for_check(
        &self,
        max_states: usize,
    ) -> impl Iterator<Item = Result<Self::State, InitialStateRefusal>> + '_ {
        self.generated_initial_for_check(max_states, None)
    }

    fn initial_for_check_with_symmetry<'a>(
        &'a self,
        max_states: usize,
        symmetry: &'a crate::simulation::SymmetryGroup,
    ) -> impl Iterator<Item = Result<Self::State, InitialStateRefusal>> + 'a {
        self.generated_initial_for_check(max_states, Some(symmetry))
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7", "FR-126-AC-26")]
    fn initial_for_check_with_identity<'a>(
        &'a self,
        max_states: usize,
        symmetry: &'a crate::simulation::SymmetryGroup,
        identity: IdentityLimits,
    ) -> impl Iterator<Item = Result<Self::State, InitialStateRefusal>> + 'a {
        self.generated_initial_for_check_with_identity(max_states, Some(symmetry), identity)
    }

    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-259-AC-6", "FR-259-AC-7")]
    fn initial_for_search<'a>(
        &'a self,
        max_states: usize,
        symmetry: Option<&'a crate::simulation::SymmetryGroup>,
        identity: Option<IdentityLimits>,
        observed_distinct: Option<&'a std::cell::Cell<usize>>,
    ) -> Box<dyn Iterator<Item = Result<Self::State, InitialStateRefusal>> + 'a> {
        self.generated_initial_for_search(
            max_states,
            symmetry,
            identity.unwrap_or_default(),
            observed_distinct,
        )
    }

    fn state_key(
        &self,
        state: &ModelSimState,
    ) -> Result<(Vec<u8>, crate::simulation::StateKey), EncodingRefusal> {
        ModelSystem::state_key(self, state, self.identity_limits())
    }

    fn canonical_state_key(&self, state: &ModelSimState) -> Result<StateKey, EncodingRefusal> {
        ModelSystem::canonical_state_key(self, state)
    }

    fn transition_key(&self, transition: &Self::TransitionId) -> Result<Vec<u8>, EncodingRefusal> {
        ModelSystem::transition_key(self, transition)
    }

    fn terminal_class(
        &self,
        state: &ModelSimState,
        expansion: &Expansion<Self::TransitionId, ModelSimState, ModelFinding>,
        _cut: Cut,
    ) -> Result<TerminalClass, ExpansionStop> {
        ModelSystem::terminal_class(self, state, !expansion.successors.is_empty())
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn clause_constraints(
        &self,
        authored: &[FairnessConstraint],
        _authored_targets: &[CheckedProtocolFairness],
        transitions: &[ModelTransition],
        identity: &dyn Fn(&ModelTransition) -> Result<Option<Identity>, EncodingRefusal>,
    ) -> Result<Vec<Constraint>, ConstraintError> {
        let mut constraints = Vec::new();
        for constraint in authored {
            let strength = Strength::from(constraint.kind());
            let operation = constraint.operation();
            let text = self
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or_else(|| ConstraintError::UnknownOperation {
                    name: operation.name().to_owned(),
                })?;
            let covered = transitions
                .iter()
                .filter(|transition| transition.operation() == text);
            match constraint.granularity() {
                FairnessGranularity::Whole => {
                    let members = covered
                        .map(identity)
                        .collect::<Result<Option<Vec<_>>, _>>()?
                        .ok_or(ConstraintError::Unnumbered)?;
                    constraints.push(Constraint::new(strength, members));
                }
                FairnessGranularity::Each => {
                    for transition in covered {
                        let number = identity(transition)?.ok_or(ConstraintError::Unnumbered)?;
                        constraints.push(Constraint::new(strength, [number]));
                    }
                }
            }
        }
        Ok(constraints)
    }

    fn atom_state<'s>(&self, state: &'s ModelSimState) -> Cow<'s, ModelSimState> {
        Cow::Borrowed(state)
    }

    fn blocked(
        &self,
        _state: &ModelSimState,
        _prefix: &[&Self::TransitionId],
    ) -> Result<Vec<BlockedThread>, ExpansionStop> {
        Ok(Vec::new())
    }
}

impl<Binding: BoundScalarEvaluator> SubjectSystem for BoundModelSystem<'_, Binding> {
    #[cfg(feature = "test-support")]
    #[implements("FR-126-AC-26")]
    fn generated_model_initial_states(&self) -> u64 {
        self.model_system().generated_initial_count()
    }

    fn initial_for_check(
        &self,
        max_states: usize,
    ) -> impl Iterator<Item = Result<Self::State, InitialStateRefusal>> + '_ {
        self.model_system().generated_initial_for_check(max_states, None)
    }

    fn initial_for_check_with_symmetry<'a>(
        &'a self,
        max_states: usize,
        symmetry: &'a crate::simulation::SymmetryGroup,
    ) -> impl Iterator<Item = Result<Self::State, InitialStateRefusal>> + 'a {
        self.model_system()
            .generated_initial_for_check(max_states, Some(symmetry))
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7", "FR-126-AC-26")]
    fn initial_for_check_with_identity<'a>(
        &'a self,
        max_states: usize,
        symmetry: &'a crate::simulation::SymmetryGroup,
        identity: IdentityLimits,
    ) -> impl Iterator<Item = Result<Self::State, InitialStateRefusal>> + 'a {
        self.model_system()
            .generated_initial_for_check_with_identity(max_states, Some(symmetry), identity)
    }

    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-259-AC-6", "FR-259-AC-7")]
    fn initial_for_search<'a>(
        &'a self,
        max_states: usize,
        symmetry: Option<&'a crate::simulation::SymmetryGroup>,
        identity: Option<IdentityLimits>,
        observed_distinct: Option<&'a std::cell::Cell<usize>>,
    ) -> Box<dyn Iterator<Item = Result<Self::State, InitialStateRefusal>> + 'a> {
        self.model_system().generated_initial_for_search(
            max_states,
            symmetry,
            identity.unwrap_or_default(),
            observed_distinct,
        )
    }

    fn state_key(
        &self,
        state: &ModelSimState,
    ) -> Result<(Vec<u8>, crate::simulation::StateKey), EncodingRefusal> {
        SubjectSystem::state_key(self.model_system(), state)
    }

    fn canonical_state_key(&self, state: &ModelSimState) -> Result<StateKey, EncodingRefusal> {
        SubjectSystem::canonical_state_key(self.model_system(), state)
    }

    fn transition_key(&self, transition: &Self::TransitionId) -> Result<Vec<u8>, EncodingRefusal> {
        SubjectSystem::transition_key(self.model_system(), transition)
    }

    fn terminal_class(
        &self,
        state: &ModelSimState,
        expansion: &Expansion<Self::TransitionId, ModelSimState, ModelFinding>,
        cut: Cut,
    ) -> Result<TerminalClass, ExpansionStop> {
        SubjectSystem::terminal_class(self.model_system(), state, expansion, cut)
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn clause_constraints(
        &self,
        authored: &[FairnessConstraint],
        authored_targets: &[CheckedProtocolFairness],
        transitions: &[Self::TransitionId],
        identity: &TransitionNumbering<'_, Self::TransitionId>,
    ) -> Result<Vec<Constraint>, ConstraintError> {
        SubjectSystem::clause_constraints(
            self.model_system(),
            authored,
            authored_targets,
            transitions,
            identity,
        )
    }

    fn atom_state<'s>(&self, state: &'s Self::State) -> Cow<'s, ModelSimState> {
        SubjectSystem::atom_state(self.model_system(), state)
    }

    fn blocked(
        &self,
        state: &Self::State,
        prefix: &[&Self::TransitionId],
    ) -> Result<Vec<BlockedThread>, ExpansionStop> {
        SubjectSystem::blocked(self.model_system(), state, prefix)
    }
}
