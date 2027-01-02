Warning: truncated output (original token count: 102039)
Total output lines: 10410

// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120: [`ModelSystem`], the FR-101 [`TransitionSystem`] of a checked
//! package's state family, and the entries that explore and sample it.
//!
//! A model state is one closed population state. Its successors are every
//! enabled application of an operation (receiver, then one value per declared
//! parameter) times every post-state inside the operation's frame whose
//! postcondition holds. Candidates are generated lazily, one at a time, and
//! counted against [`ExpansionLimits::max_candidates`]. Every effect a model
//! describes is data: a [`StepEffect`] holds the creations, deletions and field
//! changes of one step, and nothing outside the returned values changes.
//!
//! A random parameter (FR-185) ranges over its support, and FR-187's
//! [`ModelSystem::actions`] and [`ModelSystem::weighted_steps`] give the
//! probabilistic structure of a state's successors.

mod action;
mod admission_failure;
pub use action::{BoundActionRef, BoundOperationClause};
mod application;
pub(super) use admission_failure::fault;
use admission_failure::refused;
mod behaviours;
mod claim_expansions;
mod claim_preparation;
#[cfg(feature = "test-support")]
pub use claim_expansions::{take_expansion_counts, ExpansionCounts};
pub use claim_expansions::{CheckerExpansions, ExpansionReader};
#[cfg(feature = "test-support")]
pub use claim_preparation::{take_preparation_counts, PreparationCounts};
mod clock_domain;
mod clock_size;
pub use clock_domain::ClockDomainRefusal;
mod cells;
mod constraint;
mod contract;
mod contract_state;
pub use contract_state::{
    population_name, respell_references, ContractExecutionParts, ContractExecutionSource,
    ContractRootObservation, ContractStateError, ObjectShape, PopulationShape, ReadLink,
    ReadStateRecord, StateRecordShape,
};
mod contracts;
#[cfg(feature = "test-support")]
pub use contracts::operation_clause_probe;
mod diagnostic_frames;
mod finite_replay;
pub use finite_replay::FiniteReplayAdmissionError;
mod domain;
pub use domain::{finite_record_domain, FiniteRecordDomain};
mod finite_domains;
pub use finite_domains::{
    FiniteActionRef, FiniteChoiceDomainsRef, FiniteDomainRanks, FiniteDomainRef,
    FiniteDomainUnavailable, FiniteDomainsRef, FinitePopulationRef, FiniteTypeRef,
    FiniteValueDomain, FiniteValueRanks,
};
pub(crate) mod encode;
pub use encode::bounded::{NativeKeyProjection, NativePostKeyOutcome};
#[cfg(test)]
mod environment_owner_tests;
mod footprints;
#[cfg(test)]
mod origin_custody_tests;
pub(crate) use footprints::universe::UniverseError;
mod guard;
pub use guard::{guard_stop, GuardSite, GuardStop};
mod frames;
pub use frames::CandidateValues;
mod borrowed_relation;
mod initial_domain;
mod input;
pub use borrowed_relation::{
    compiled_rows, AdmittedRoot, BorrowedPredicateError, BorrowedPredicateReader, BorrowedRelation,
    BoundAtomReader, BoundPredicateReader, BoundProductStep, CanonicalKeyProjection,
    CompletedDelivery, SelectedInvariantFinding,
};
pub(super) use borrowed_relation::{FixedStageWorkspace, FrameArmWorkspace, StagedStep};
mod native_expansion;
mod native_scalar;
pub mod predicate_kernel;
pub use native_scalar::{
    FusedPrepareError, NativeScalarAction, NativeScalarPlan, NativeScalarPositionExecutor,
    NativeScalarPositionOutcome,
};
mod native_export;
pub mod native_ir;
mod native_stored_range;
pub use native_expansion::{
    NativeCandidateAdvance, NativeCandidateAdvanceAllowance, NativeCandidateOriginDelta,
    NativeCandidateOriginWrite, NativeExpansionCandidate, NativeExpansionCandidateDisposition,
    NativeExpansionCursor, NativeExpansionError, NativeExpansionOrdinal, NativeExpansionPage,
    NativeExpansionPageEvent, NativeExpansionPageState, NativeExpansionPageVisitor,
    NativeExpansionParent, NativeExpansionProviderStop, NativeExpansionRangeError,
    NativeExpansionRangeSession, NativeExpansionRangeStop, NativeExpansionRangeSummary,
    NativeExpansionSession, NativeExpansionSessionPage, NativeExpansionSessionStart,
    NativeExpansionStop, NativeExpansionVisitor, NativeKernelProviderFailure, NativeParentFindings,
    NativeParentPreflight, NativeParentPreflightResult, NativeTransitionDescriptor,
    NativeTransitionKeyError, NativeTransitionKeyOutcome,
};
pub use native_stored_range::{
    ModelRowArena, ModelRowError, ModelRowId, NativeAdoptionError, NativeCandidateId,
    NativeCandidateOriginDeltaPage, NativeCandidateOriginDeltaPageError,
    NativeStoredParentOriginCustody, NativeStoredParentOriginError, NativeStoredParentRange,
    NativeStoredParentRangeBuildError, NativeStoredParentRow, NativeStoredParentSession,
    NativeStoredParentSessionPage, NativeStoredParentSessionStart, NativeStoredParentStartError,
};
mod nested_shape;
mod plan_native;
mod prepared_walk;
pub use prepared_walk::{sample_model_runs_with_walk_backend, SampledWalkError, SampledWalkResult};
/// Native timestamp constraints over the caller's exact zone representation.
pub mod plan_zone;
mod relation_input;
pub use input::{
    BodyReads, ModelCheckInput, ModelEvaluator, ModelTerminal, ModelTerminalDeclaration,
    NativeExecutionProbe, PackageModelInput, PackageRewards, PendingClauseForm, PendingPackageForm,
    PreparedTimedSource, ProbabilityPredicateInput, ProtocolDefinition, ProtocolNodeReadError,
    ReferenceBudget, ReferenceExecution, StateClauseEntry, TaskProductSelection, TerminalWhen,
};
pub use relation_input::{ModelRelationDescriptor, ModelRelationTuple};
#[cfg(feature = "engine-probe")]
pub mod probe;
mod retained;
mod sim_state;
pub use sim_state::ModelSimState;
mod outcome;
pub use outcome::{
    admitted_refutation, admitted_start, claim_start, states_non_zeno, TimedVacuity, WindowLock,
    WindowLockValue, LOCKED_RUN_TERMINAL, LOCKED_WINDOW_MEASURE,
};
mod operation_coverage;
mod packed;
mod product_packed;
pub use super::runtime_contract::RowUpdate;
#[cfg(feature = "test-support")]
pub use super::test_probe::Packing;
pub use operation_coverage::{
    model_operation_coverage, ModelCancelSource, ModelEnabledAt, ModelOperation,
    ModelOperationCase, ModelOperationCoverage, ModelOperationCoverageEntry,
    ModelOperationCoverageLimit, ModelOperationCoverageLimits, ModelOperationCoverageReason,
    ModelOperationCoverageReasonKind, ModelOperationCoverageStatus,
    ModelOperationCoverageSummaryStatus, ModelStoppedBy,
};
use packed::CanonicalModelSnapshot;
pub use packed::{
    PackedBitOrder, PackedByteOrder, PackedFieldView, PackedLayout, PackedLayoutEncodeError,
    PackedLayoutView, PackedModelSnapshot, PackedModelState, PackedObjectView, PackedPadding,
    PackedValueCode, PackedVariantView, PackedWordOrder,
};
#[cfg(feature = "test-support")]
pub use product_packed::test_support::{
    begin_product_observation, observe_product_boundaries, record_product_boundary,
    ProductObservation, ProductRouteBoundary,
};
pub use product_packed::PackedProductDirectory;
mod model_based_test;
pub use model_based_test::{
    assess_bounded_model_coverage, run_guided_model_suite, run_guided_model_suite_with_timings,
    run_guided_model_suite_with_walk_backend, BoundedCoverageClosure, BoundedCoverageError,
    BoundedCoverageLimits, BoundedCoverageReport, BoundedCoverageStop, ConcreteModelEdge,
    ConcreteModelPair, CoverageReplayPath, GuidedCoverageCase, GuidedModelSuite,
    GuidedSuiteRequest, GuidedSuiteStop, GuidedSuiteTimings, GuidedWalkProbeFailure,
    GuidedWalkProbeLimits, GuidedWalkProbeReport,
};
pub use model_based_test::{
    model_based_test_types_need_value_bits, read_clause, read_prepared_plan_clause,
    read_prepared_tick_plan_clause, run_model_based_state_invariant,
    run_model_based_state_invariant_with_value_bits, run_model_based_test,
    run_model_based_test_in_model, run_model_based_test_with_evidence_mode,
    run_model_based_test_with_guided, run_model_based_test_with_system,
    run_model_based_test_with_value_bits, ClauseReading, ModelBasedAssignedValue,
    ModelBasedCaseProvenance, ModelBasedContractEvidence, ModelBasedCounterexample,
    ModelBasedCoverage, ModelBasedFirstValueBoundCut, ModelBasedPartitionCoverage,
    ModelBasedProvenance, ModelBasedRetainedDisposition, ModelBasedRunLimits,
    ModelBasedSizeBoundedRoot, ModelBasedTestCause, ModelBasedTestChecks, ModelBasedTestCounts,
    ModelBasedTestDefect, ModelBasedTestDiscardCount, ModelBasedTestDiscardReason,
    ModelBasedTestError, ModelBasedTestEvidence, ModelBasedTestInput, ModelBasedTestRecord,
    ModelBasedTestRefusal, ModelBasedTestRequest, ModelBasedTestResult, ModelBasedTestSubject,
    ModelBasedTestValueBits, ModelBasedTraceEvidence, ModelBasedUndefined, ModelBasedValueBoundCut,
    ModelBasedValueBoundCuts, NativeAdmission, RootAdmission, MAX_CASES_COUNT,
};
mod key_budget;
pub use encode::bounded::ModelKeyEncoder;
mod letters;
pub use behaviours::{model_behaviours, BehaviourState, BehavioursEnd};
pub(crate) use key_budget::{
    own_clause_outcome, own_declaration, own_effective, own_reference, own_semantic_incomplete,
    own_transition, own_value, OwnershipScope,
};
pub use key_budget::{
    ModelKeyError, ModelKeyExpansionError, RowExpansionFailure, RowKeyExpansionError,
};

/// Retain canonical key bytes under the route's storage bound.
/// The input `Vec` was admitted by its producer; this function reserves the
/// two shared allocations made by `StateKey::from_canonical_bytes` for the
/// duration of the construction.
///
/// # Errors
/// Returns the storage stop of the route's builder budget or its cancellation.
#[implements("FR-120-AC-42")]
pub fn from_canonical_bytes_with_budget(
    bytes: Vec<u8>,
    ctx: &EvalContext<'_>,
) -> Result<crate::simulation::StateKey, ModelKeyError> {
    use std::alloc::Layout;
    use std::sync::atomic::AtomicUsize;

    let shared_layout = |payload: Layout| {
        Layout::new::<[AtomicUsize; 2]>()
            .extend(payload)
            .map(|(layout, _)| layout.pad_to_align().size())
            .map_err(|_| ModelKeyError::SizeOverflow)
    };
    ctx.bounds().poll().map_err(ModelKeyError::from)?;
    let byte_layout = Layout::array::<u8>(bytes.len()).map_err(|_| ModelKeyError::SizeOverflow)?;
    let shared_bytes = shared_layout(byte_layout)?;
    let storage_layout = crate::simulation::StateKey::storage_layout();
    let shared_storage = shared_layout(storage_layout)?;
    let reserve = |amount: usize| {
        let amount = u64::try_from(amount).map_err(|_| ModelKeyError::SizeOverflow)?;
        ctx.builder().reserve(amount).map_err(ModelKeyError::from)
    };
    let _bytes_lease = reserve(shared_bytes)?;
    ctx.bounds().poll().map_err(ModelKeyError::from)?;
    let _storage_lease = reserve(shared_storage)?;
    ctx.bounds().poll().map_err(ModelKeyError::from)?;
    Ok(crate::simulation::StateKey::from_canonical_bytes(bytes))
}

pub(crate) mod probabilistic;
mod reference_bindings;
mod restore;
pub use restore::{
    ModelRestoreError, ProbabilisticKeyBudgetAdapter, ProbabilisticRestoreBudgetAdapter,
};
mod predicate;
mod refine;
mod state_predicate;
mod symbolic;
mod symmetry;
mod task_automaton;
mod task_key;
mod task_product;
mod terminal;
mod timed;
mod walk;
pub(crate) use walk::{
    DiagnosticOutcome, DiagnosticRecommendation, DiagnosticValueAdmission, DiagnosticValueBuild,
    DiagnosticValueConstructor,
};

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::context::EvalContext;
use crate::semantic_incomplete::SemanticIncomplete;
use filament_canonical::Limits as CanonicalLimits;
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;
use filament_checked::model::observation::Observation;
use filament_checked::model::operation::OperationDeclaration;
use filament_checked::model::operation::OperationKey;
use filament_exact::{
    Bounds, ClockPlaceReference, EffectiveId, Integer, IntegerArithmetic, IntegerInterval, NodeKey,
    ObjectReference, Refusal, Stop, StorageBox, StorageBudget, Undefined, UniverseId, Value,
    ValueType,
};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::selection::DefinitionRef;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, ProofBound};
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::stop_record::StopRecord;
use fsl_package_base::internal::output_admission_limits;
use fsl_package_base::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{
    AdmissionFailure, AdmissionRecord, AnchorKind, DocumentRef, ObservationLimits, SelectedAnchor,
};
use fsl_semantics::model::state::{StateField, StateModel};

use crate::model_subject::ModelInstance;
use crate::simulation::expansion::{Expansion, ExpansionFailure, ExpansionLimit, StateFindings};
use crate::simulation::explore::{
    explore_request, Exploration, ExplorationLimits, InitialStream, Plain, TransitionSystem,
};
use crate::simulation::footprint::{Footprint, Location};
use crate::simulation::not_simulated::NotSimulated;
use crate::simulation::order::{expand, sorted_initial, Expanded, InitialState};
use crate::simulation::protocol::WeakAccessShape;
use crate::simulation::reduction::{
    ConstraintValue, OfferedReductions, Permutation, SymmetryGroup,
};
use crate::simulation::sample::{
    sample_request, sample_request_from_initial_domain_prevalidated_using,
    sample_request_from_initial_domain_using, sample_request_observed_using,
    sample_request_prevalidated_using, sample_request_prevalidated_with_initial_using,
    sample_request_until, sample_request_using, ObservedSample, ObserverDecision,
    SampleObservation, SampleRequest,
};
use crate::simulation::trace::{
    ReplayError, SampleProvenance, SimulationTraceStep, StopReason, Trace,
};
use fsl_foundation::QualifiedName;

/// The keys [`ModelSystem::selects_instance`] has selected, and what its
/// caller charges for the work.
trait SelectedKeys<'k> {
    type Stop;
    /// Called before each initial state is inspected.
    fn inspect_state(&mut self) -> Result<(), Self::Stop>;
    fn states<'state>(
        &mut self,
        states: &'state [ModelSimState],
    ) -> Result<std::slice::Iter<'state, ModelSimState>, Self::Stop> {
        Ok(states.iter())
    }
    fn next_state<'state>(
        &mut self,
        states: &mut std::slice::Iter<'state, ModelSimState>,
    ) -> Result<Option<&'state ModelSimState>, Self::Stop> {
        let state = states.next();
        if state.is_some() {
            self.inspect_state()?;
        }
        Ok(state)
    }
    /// The same initial-state member lookup. A caller-funded metadata
    /// visitor overrides this hook before its native key comparisons.
    fn contains(
        &mut self,
        state: &fsl_semantics::model::state::ModelState,
        population: &DeclarationKey,
        key: &str,
    ) -> Result<bool, Self::Stop> {
        Ok(state
            .populations
            .get(population)
            .is_some_and(|objects| objects.contains_key(key)))
    }
    /// Record `key`; `false` when it was already recorded.
    fn select(&mut self, key: &'k str) -> Result<bool, Self::Stop>;
}

impl<'k> SelectedKeys<'k> for BTreeSet<&'k str> {
    type Stop = std::convert::Infallible;
    fn inspect_state(&mut self) -> Result<(), Self::Stop> {
        Ok(())
    }
    fn select(&mut self, key: &'k str) -> Result<bool, Self::Stop> {
        Ok(self.insert(key))
    }
}

/// The selected keys of a bounded listing: cancellation is polled at each
/// inspection and byte comparison, and capacity is reserved before it grows.
struct BoundedKeys<'k, 'b, 'm> {
    budget: &'b fsl_eval_kernel::policy_budget::Budget<'m, crate::automaton::PolicyStateError>,
    keys: Vec<&'k str>,
}

impl<'k> SelectedKeys<'k> for BoundedKeys<'k, '_, '_> {
    type Stop = crate::automaton::PolicyStateError;
    fn inspect_state(&mut self) -> Result<(), Self::Stop> {
        self.budget.work(1)
    }
    fn select(&mut self, key: &'k str) -> Result<bool, Self::Stop> {
        for seen in &self.keys {
            if self.budget.compare_bytes(seen.as_bytes(), key.as_bytes())?
                == std::cmp::Ordering::Equal
            {
                return Ok(false);
            }
        }
        self.budget.growth(&mut self.keys, 1)?;
        self.keys.push(key);
        Ok(true)
    }
}

pub use application::OperationRef;
pub(crate) use application::{
    DiagnosticOperationInputs, DiagnosticValueInputs, FirstApplication, Observed,
    ObservedIdentities,
};
pub use cells::Cell;
pub use contract::{
    BoundApplication, ContractClause, ContractClauseKind, DeclaredStates, DeclaredStatesRefusal,
    OperationCases, OperationStep, PreconditionCase, UndecidedContract,
};
pub use contracts::{verdict, ClauseEvaluationVerdict};
use encode::declaration_text;
pub use encode::{
    admit_json_payload_ownership, canonical_json, declaration_identity_text, encode_reference,
    package_value_json, parse_reference, reference_canonical_text, run_declaration_name,
    run_value_bytes, typed_value_json, typed_value_json_with_enum_members, value_json,
    write_run_value, ModelKey, RunValueContext,
};
pub(crate) use footprints::DiagnosticFootprintError;
pub use footprints::{FootprintError, FootprintViolation, WithinStop};
pub use frames::judge::{
    operation_identity_text, AbstractApplication, Judged, Judgement, Rejection, ResolvedStep,
};
pub use reference_bindings::ReferenceBinding;
pub use reference_bindings::ReferenceBindings;
pub use reference_bindings::ReferenceLiteralKey;
pub use walk::{rows_of, Row as ModelRow};
mod hyper_letters;
pub use fsl_eval_kernel::PlaceConstraint;
pub use hyper_letters::CheckedHyperLetters;
pub use letters::{
    ClauseLetters, ClauseSource, DecisiveObservation, LettersPreparationError, LettersRefusal,
    PreparedClauseLetters,
};
pub use predicate::DirectRowPredicate;
pub use probabilistic::{
    draw_weights, same_rewards, same_values, Action, Draw, NotMarkov, ScheduledIdentity,
    TransitionId, UndecidedSuccessor, Unsteppable, WeightedStep,
};
pub use refine::{AdmittedInitials, GeneratedInitial, RowReading, StateObservation};
pub use state_predicate::PredicateReading;
pub use symbolic::{
    CheckedPossibleRelation, ParameterValues, ResultValues, SymbolicObject, SymbolicOperation,
    SymbolicSubject,
};
pub use task_automaton::{
    delay_valuation, AutomatonClock, AutomatonDiagonal, BoundedSubtraction, CertificationRefusal,
    ClockAtom, ClockCarry, ClockReset, ClockRole, EdgeKind, Guard, JobPhase, LiveJob, LiveJobKey,
    LocationInfo, LocationKey, Overflow, Successors, TaskAutomaton, TaskAutomatonRefusal,
    TaskControl, TaskEdge, TaskLocation, TaskTemplate,
};
pub use task_key::{
    write_task_control, TaskKeyControl, TaskKeyIdentityRefusal, TaskKeyJob, TaskKeyPending,
};
pub use task_product::{
    AllowancePhase, CriticalityMode, TaskProductClock, TaskProductClockKind,
    TaskProductDerivedStep, TaskProductJob, TaskProductModeSwitch, TaskProductMoveRefusal,
    TaskProductPlan, TaskProductPlanRefusal, TaskProductRelease, TaskProductReplayRefusal,
    TaskProductSourceStep, TaskProductState, TaskProductStateKeyRefusal, TaskProductSystem,
    TaskProductTask, TaskProductTrace, TaskProductTraceStep,
};
pub use terminal::{TerminalClass, TerminalModel};
pub use timed::admission::{
    en5_admission, en5_route, region_built, workload_mean_time, Admission, AdmissionRow, ClaimForm,
    DelayClass, FreeSubject, ReadFrom, RegionCause, RouteChoice, RouteConditions, SearchItem,
    EN1_DIGITAL, EN5_DIGITAL, STRICT_GRID_WALK,
};
pub use timed::{
    advance_native_plan_frontier, advance_timed, native_plan_regions, native_weighted_draw_regions,
    sample_timed, sample_timed_from, sample_timed_race, step_rewards, timed_race_outcomes,
    weighted_plan_regions, AtOrigin, BehaviourLetters, BehaviourReading, ClockPlace,
    ClockValuation, DelayInterval, DelaySet, DelaySpan, GuardedStep, GuardedSteps, MoveRefusal,
    NativeWeightedPlanHistory, NativeWeightedPlanScenario, PlanRegionFailure, ScheduledWindow,
    TaskArrivalKind, TaskReleaseBinding, TaskTimingRow, TimeLock, TimedAdvance, TimedBehaviour,
    TimedPosition, TimedRace, TimedRaceDraw, TimedRaceStep, TimedRaceStop, TimedReading,
    TimedSample, TimedSampleStop, TimedSchedulerChoice, TimedSite, TimedState, TimedStop,
    TimedSubjectRefusal, TimedSystem, TimedTerminalClass, UndecidedReading, WindowStart,
    DEFAULT_MAX_CLOCKS,
};
pub(crate) use timed::{quiescent_end, tick_actions, tie_groups, workload_weight};
pub(crate) use walk::{Applied, CandidateCount};

/// A non-empty, canonically ordered set of admitted claim instances.
///
/// Constructed by [`ModelSystem::claim_instances`] so a checker cannot pass
/// an empty instance list to an exploration engine.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClaimInstances(Vec<ModelInstance>);

impl ClaimInstances {
    /// The first instance in canonical order.
    pub fn first(&self) -> &ModelInstance {
        // The private field is only constructed after checking non-emptiness.
        &self.0[0]
    }

    /// All instances in canonical order.
    pub fn as_slice(&self) -> &[ModelInstance] {
        &self.0
    }
}

/// FR-125 "Instancing": why a claim over a simulable subject has no instance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EmptyClaim {
    /// The subject has no initial state.
    NoInitialState,
    /// No initial record admits a key in the overlapping populations.
    NoInstance,
}

/// The `over` instances of a claim for a route that settles the empty case
/// itself, at the point its own order of outcomes puts it (FR-125-AC-13).
///
/// The empty case is a typed [`EmptyClaim`], not an empty list: a route that
/// reads [`Self::instances`] still sees the empty slice, and one that settles
/// reads [`Self::empty`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClaimBindings {
    /// At least one instance, in the canonical order.
    Instances(ClaimInstances),
    /// No instance, and why.
    Empty(EmptyClaim),
}

impl ClaimBindings {
    /// The instances in canonical order; none for an empty claim.
    pub fn instances(&self) -> &[ModelInstance] {
        match self {
            Self::Instances(instances) => instances.as_slice(),
            Self::Empty(_) => &[],
        }
    }

    /// The instances in canonical order; none for an empty claim.
    pub fn into_instances(self) -> Vec<ModelInstance> {
        match self {
            Self::Instances(instances) => instances.0,
            Self::Empty(_) => Vec::new(),
        }
    }

    /// Why the claim has no instance, or `None` when it has one.
    pub fn empty(&self) -> Option<EmptyClaim> {
        match self {
            Self::Instances(_) => None,
            Self::Empty(empty) => Some(*empty),
        }
    }
}

/// Why a claim has no non-empty admitted instance set.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum NoClaimInstances {
    /// The model could not be simulated or its extent could not be classified.
    #[error("the model cannot be simulated: {0}")]
    NotSimulated(#[from] NotSimulated),
    /// The subject has no initial state.
    #[error("the subject has no initial state")]
    NoInitialState,
    /// No initial record admits a key in the overlapping populations.
    #[error("the claim has no admitted instance")]
    NoInstance,
}

/// `resource_exhausted`/`insufficient-next-charge`: a named candidate or
/// evaluation resource bound was exceeded (FR-120 "Post-states", "Contract clauses").
pub(crate) const EXHAUSTED: CatalogCode =
    CatalogCode::new("resource_exhausted", "insufficient-next-charge");
/// `runtime_invariant`/`established-invariant-broken`: the simulator built an
/// input itself, so a refusal of it is a broken internal invariant.
pub(crate) const BROKEN: CatalogCode =
    CatalogCode::new("runtime_invariant", "established-invariant-broken");

/// One simulated population and its finite key set (FR-120 "Inputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PopulationUniverse {
    /// The population's declaration key.
    pub population: DeclarationKey,
    /// The object keys the population may hold.
    pub keys: Vec<String>,
}

/// Select the model identities a subject reads through its population
/// universes, with the simulator's fallback to all selections when no
/// identity or every identity is covered.
#[implements("FR-124-AC-12")]
pub fn selected_model_identities(
    model_selections: &[DomainPackageRef],
    universes: &[PopulationUniverse],
) -> Vec<DomainPackageRef> {
    let covered: BTreeSet<&str> = universes
        .iter()
        .map(|universe| universe.population.package.as_str())
        .collect();
    let read: Vec<_> = model_selections
        .iter()
        .filter(|selection| covered.contains(selection.identity.as_str()))
        .cloned()
        .collect();
    if read.is_empty() || read.len() == model_selections.len() {
        model_selections.to_vec()
    } else {
        read
    }
}

#[cfg(test)]
mod selected_model_identities_tests {
    use super::{selected_model_identities, PopulationUniverse};
    use filament_checked::{key::DeclarationKey, model::domain_package::DomainPackageRef};
    use ix_trace_rs::trace;

    fn selection(identity: &str) -> DomainPackageRef {
        DomainPackageRef {
            identity: identity.to_owned(),
        }
    }

    fn universe(identity: &str) -> PopulationUniverse {
        PopulationUniverse {
            population: DeclarationKey {
                package: identity.to_owned(),
                node: format!("ix://{identity}/population"),
            },
            keys: Vec::new(),
        }
    }

    #[trace("FR-124-AC-12")]
    #[test]
    fn selection_falls_back_for_empty_and_all_universes_but_narrows_partial() {
        let selections = [selection("model-a"), selection("model-b")];

        assert_eq!(
            selected_model_identities(&selections, &[]),
            selections,
            "empty universe selection falls back to all models"
        );
        assert_eq!(
            selected_model_identities(&selections, &[universe("model-a"), universe("model-b")]),
            selections,
            "covering every model also falls back to all models"
        );
        assert_eq!(
            selected_model_identities(&selections, &[universe("model-b")]),
            [selection("model-b")],
            "a partial universe selects only the model it reads"
        );
    }
}

/// The work one expansion may do (FR-120 "Post-states").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExpansionLimits {
    /// The most candidates, and (candidate, result) pairs, one expansion
    /// generates before it stops with `resource_exhausted`.
    pub max_candidates: u64,
}

/// The resolved limits a model subject's system runs under (FR-255
/// "Resolved limit views"): FR-106's normalization and document limits, the
/// per-expansion candidate bound, the value limits and the emission
/// ceiling. Every request that runs a model subject carries this one view.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SubjectRunLimits {
    /// The normalization limits FR-106 admission takes.
    pub normalization: ModelNormalizationLimits,
    /// FR-106's document limits.
    pub observation: ObservationLimits,
    /// The per-expansion candidate bound.
    pub expansion: ExpansionLimits,
    /// The ceiling on the canonical bytes of each package emission the
    /// subject's analysis makes (`emit.output_bytes`, FR-264 Behavior 5).
    pub emit: fsl_package_base::EmitLimits,
}

/// Everything [`ModelSystem::new`] reads (FR-120 "Inputs").
#[derive(Clone)]
pub struct ModelSimulationRequest<'a> {
    /// What the check reads of the S4 package (FR-531, FR-940).
    pub input: ModelCheckInput<'a>,
    /// FR-056's package input: domain package bytes by the identity each declares.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// An FR-106 snapshot provision.
    pub snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    /// The initial states: documents of `snapshots`.
    pub initial: Vec<DocumentRef>,
    /// For each simulated population, its finite key set.
    pub universes: Vec<PopulationUniverse>,
    /// The limits the subject's model system runs under.
    pub limits: SubjectRunLimits,
}

impl<'a> ModelSimulationRequest<'a> {
    /// The source package the request is over, for an engine with no
    /// package form yet; `None` on the package route.
    pub fn source_package(&self) -> Option<&'a CheckedPackage> {
        self.input.source_package()
    }

    /// The admitted package the request is over on the package route
    /// (FR-940); `None` on the source route.
    pub fn admitted_package(&self) -> Option<&'a filament_contract_model::CheckedPackageV2> {
        self.input.admitted_package()
    }
}

/// Provenance of a model state, separate from its canonical search identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelStateProvenance {
    /// A state admitted from an actual anchored observation or declared pre-state.
    Anchored {
        /// The admitted observation's anchor.
        anchor: SelectedAnchor,
        /// The actual step that produced it, absent for an admitted pre-state.
        effect: Option<StepEffect>,
    },
    /// A checked state restored from its canonical key. It carries no anchor
    /// and cannot stand for an initial observation or native witness provenance.
    RestoredFromKey {
        /// A subsequent real step, when this restored state was expanded.
        effect: Option<StepEffect>,
    },
}

/// One field a step changed (FR-120 "Effects as data"), each value in
/// FR-181's typed canonical form; `None` is an absent `?` field.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FieldChange {
    /// The object whose field changed.
    pub object: ObjectReference,
    /// The field's declared name.
    pub field: String,
    /// The field's canonical text before the step.
    pub pre: Option<String>,
    /// The field's canonical text after the step.
    pub post: Option<String>,
}

/// The effect of one step, as data (FR-120 "Effects as data"): objects in
/// ascending reference-key order and fields in declaration order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StepEffect {
    /// The objects the step created.
    pub created: Vec<ObjectReference>,
    /// The objects the step deleted.
    pub deleted: Vec<ObjectReference>,
    /// The fields the step changed on surviving objects.
    pub changed: Vec<FieldChange>,
    /// The canonical text of the transition's result, or `None`.
    pub result: Option<String>,
    /// The receiver's clock collections the step wrote whole (FR-230
    /// "Collection-valued writes"), each with the provenance of every slot
    /// of its post-state value.
    pub written: Vec<WrittenSlots>,
}

/// A labelled model transition whose result participates in canonical edge order.
/// Distinct results remain distinct when they reach the same model state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelRelationTransition {
    /// The operation, receiver and arguments.
    pub transition: ModelTransition,
    /// The observed result in the existing typed canonical value spelling.
    pub result: Option<String>,
}

impl filament_canonical::Encode for ModelRelationTransition {
    fn encode_into<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        filament_canonical::Encode::encode_into(&self.transition, writer)?;
        writer.bool(self.result.is_some())?;
        if let Some(result) = &self.result {
            writer.string(result)?;
        }
        writer.end_array()
    }
}

/// A clock collection a step wrote whole, and where each of its post-state
/// slots comes from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WrittenSlots {
    /// The receiver's collection field.
    pub field: String,
    /// One provenance for each slot of the post-state value, in slot order.
    pub provenance: StorageBox<Vec<crate::value::Provenance>>,
}

/// How a clause evaluation that decided no Boolean ended (FR-120 "Contract
/// clauses"), kept as data so a finding is `Clone + Eq`.
#[derive(Debug)]
pub enum ClauseOutcome {
    /// An original native allocation failed at this evaluation's available
    /// checked location, without reaching a configured limit.
    Allocation {
        /// Bytes physically requested by the original native allocator.
        requested: usize,
        /// The evaluation's original point, absent when its reader has none.
        location: Option<filament_semantic_value::location::ExpressionLocation>,
    },
    /// A kernel evaluation was undefined.
    KernelUndefined(Undefined),
    /// A kernel evaluation was refused.
    KernelRefused(Refusal),
    /// The family's evaluation-time result was undefined, for this reason.
    FamilyUndefined(filament_semantic_value::catalog::UndefinedReason),
    /// The family's evaluation-time result was a refusal with this code.
    FamilyRefused(CatalogCode),
    /// The family reported a semantic incomplete cause, distinct from a
    /// kernel stop.
    FamilyIncomplete(Box<SemanticIncomplete>),
    /// The kernel stopped the evaluation: a value limit, a live storage bound
    /// or cancellation.
    KernelStopped(fsl_foundation::stop_record::StopRecord),
    /// The clause completed a value that is no Boolean.
    NotBoolean,
    /// The evaluation stopped before deciding, with this cause: a broken
    /// evaluation call (`runtime_invariant`/`established-invariant-broken`)
    /// or the run's cancellation (`cancelled`/`caller-cancelled`). Only a
    /// state evaluated for its invariant findings alone reports it (FR-634
    /// "Invariant findings"); an expansion stops instead.
    Stopped(CatalogCode),
}

impl ClauseOutcome {
    /// Preserve a kernel stop in the shared canonical record, retaining the
    /// native allocation request in its dedicated clause outcome.
    pub(crate) fn from_kernel_stop(
        stop: Stop,
        location: Option<filament_semantic_value::location::ExpressionLocation>,
    ) -> Self {
        match ExpansionFailure::from_stop(stop) {
            ExpansionFailure::Stopped(mut record) => {
                record.location = None;
                Self::KernelStopped(record)
            }
            ExpansionFailure::Allocation { requested_bytes } => Self::Allocation {
                requested: requested_bytes,
                location,
            },
            failure @ (ExpansionFailure::Fault(_)
            | ExpansionFailure::NativePredicateProvider(_)) => {
                Self::Stopped(failure.catalog_code())
            }
        }
    }

    /// Snapshot a family-owned incomplete cause into the shared clause result.
    #[implements("FR-090-AC-27")]
    pub(crate) fn from_incomplete_cause(
        cause: Box<dyn filament_semantic_value::incomplete::IncompleteCoded>,
    ) -> Self {
        Self::FamilyIncomplete(Box::new(crate::semantic_incomplete::snapshot(cause)))
    }

    /// Map a semantic family incomplete into a route-specific result.
    ///
    /// This exhaustive match is the shared classification point for routes
    /// that preserve semantic incomplete causes. A new clause-outcome variant
    /// must be classified here before any route can compile again.
    #[implements("FR-090-AC-27")]
    pub fn into_family_incomplete<T>(self, map: impl FnOnce(SemanticIncomplete) -> T) -> Option<T> {
        match self {
            Self::FamilyIncomplete(cause) => Some(map(*cause)),
            Self::KernelUndefined(_)
            | Self::KernelRefused(_)
            | Self::FamilyUndefined(_)
            | Self::FamilyRefused(_)
            | Self::Allocation { .. }
            | Self::KernelStopped(_)
            | Self::NotBoolean
            | Self::Stopped(_) => None,
        }
    }

    /// Retain native allocator metadata before the ordinary verdict adapter
    /// reduces a family's other refusals to their catalog pair.
    #[implements("FR-1040-AC-13", "FR-262-AC-14")]
    pub fn family_refusal(
        cause: &(impl filament_semantic_value::catalog::CatalogCoded + ?Sized),
        location: Option<&filament_semantic_value::location::ExpressionLocation>,
    ) -> Self {
        if cause.catalog_code() != fsl_foundation::diagnostic::ALLOCATION_FAILED {
            return Self::FamilyRefused(cause.catalog_code());
        }
        let Some(fields) = cause.catalog_fields() else {
            return Self::Stopped(BROKEN);
        };
        let Some(spelling) = fields.get("requested") else {
            return Self::Stopped(BROKEN);
        };
        let Ok(requested) = spelling.parse::<usize>() else {
            return Self::Stopped(BROKEN);
        };
        Self::Allocation {
            requested,
            location: location.cloned(),
        }
    }

    /// Preserve a native physical failure at ordinary expansion boundaries.
    #[implements("FR-1040-AC-13", "FR-262-AC-14")]
    pub fn allocation_stop(&self) -> Option<ExpansionFailure> {
        match self {
            Self::Allocation { requested, .. } => Some(ExpansionFailure::allocation(*requested)),
            _ => None,
        }
    }
    /// `resource_exhausted`/`insufficient-next-charge` for an evaluation a
    /// value limit or storage bound stopped; `None` otherwise, a cancellation
    /// included.
    pub fn incomplete_code(&self) -> Option<CatalogCode> {
        matches!(
            self,
            Self::KernelStopped(record)
                if matches!(record.cause,
                    fsl_foundation::stop_record::StopCause::ValueLimit
                    | fsl_foundation::stop_record::StopCause::LiveFrames
                    | fsl_foundation::stop_record::StopCause::StorageLimit)
        )
        .then_some(EXHAUSTED)
    }

    /// The undefined value's cause (ADR-018 UE-2) for an undefined
    /// evaluation; `None` for every other outcome.
    pub fn undefined_cause(&self) -> Option<crate::temporal::UndefinedCause> {
        match self {
            Self::KernelUndefined(undefined) => {
                Some(crate::temporal::UndefinedCause::Kernel(undefined.clone()))
            }
            Self::FamilyUndefined(reason) => Some(crate::temporal::UndefinedCause::Family(
                filament_semantic_value::catalog::UndefinedRecord {
                    reason: *reason,
                    fields: BTreeMap::new(),
                },
            )),
            Self::Allocation { .. }
            | Self::KernelRefused(_)
            | Self::FamilyRefused(_)
            | Self::FamilyIncomplete(_)
            | Self::KernelStopped(_)
            | Self::NotBoolean
            | Self::Stopped(_) => None,
        }
    }
}

/// A contract conjunction an expansion evaluated undefined (ADR-018 UE-6):
/// the clause, the transition when it is that transition's guard, and the
/// cause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndefinedContract {
    /// The `pre` or `post` clause's name.
    pub clause: String,
    /// The guarded transition, for a precondition; `None` for a
    /// postcondition.
    pub guard_of: Option<ModelTransition>,
    /// The undefined value's cause.
    pub cause: crate::temporal::UndefinedCause,
}

impl ModelFinding {
    /// This finding as an undefined contract conjunction, when it is one.
    pub fn undefined_contract(&self) -> Option<UndefinedContract> {
        let Self::ContractUndetermined {
            transition,
            candidate,
            clause,
            evaluation,
        } = self
        else {
            return None;
        };
        Some(UndefinedContract {
            clause: clause.clone(),
            guard_of: candidate.is_none().then(|| transition.clone()),
            cause: evaluation.undefined_cause()?,
        })
    }

    /// This finding as a protocol expression evaluated undefined (ADR-027
    /// TS-4, FSpec FR-426 "Undefined protocol expressions"), when it is one:
    /// the node's static declaration path and the cause.
    pub fn undefined_protocol_expression(
        &self,
    ) -> Option<(String, crate::temporal::UndefinedCause)> {
        let Self::ProtocolExpressionUndetermined { node, evaluation } = self else {
            return None;
        };
        Some((node.clone(), evaluation.undefined_cause()?))
    }

    /// Whether this finding is a contract conjunction or a protocol
    /// expression that was refused, so the successor relation is not
    /// exactly known (ADR-018 V-6).
    #[implements("FR-187-AC-8")]
    pub fn is_refused_contract(&self) -> bool {
        self.refused_evaluation().is_some()
    }

    /// The original refused contract or protocol evaluation, including its
    /// scalar accounting or family refusal cause; undefined is separate.
    #[implements("FR-187-AC-8", "FR-921-AC-29")]
    pub fn refused_evaluation(&self) -> Option<&ClauseOutcome> {
        match self {
            Self::ContractUndetermined { evaluation, .. }
                if evaluation.undefined_cause().is_none() =>
            {
                Some(evaluation)
            }
            Self::ProtocolExpressionUndetermined { evaluation, .. }
                if evaluation.undefined_cause().is_none() =>
            {
                Some(evaluation)
            }
            _ => None,
        }
    }

    /// Retain the original refused source, without copying its typed payload.
    #[implements("FR-187-AC-8", "FR-921-AC-29")]
    pub fn retained_refused_evaluation(&self) -> Option<std::sync::Arc<ClauseOutcome>> {
        let outcome = match self {
            Self::ContractUndetermined { evaluation, .. } => evaluation.shared(),
            Self::ProtocolExpressionUndetermined { evaluation, .. } => evaluation,
            _ => return None,
        };
        if matches!(
            outcome.as_ref(),
            ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_)
        ) {
            None
        } else {
            Some(std::sync::Arc::clone(outcome))
        }
    }
}

/// What a state or a successor set found (FR-120 "Contract clauses",
/// "Invariants"); FR-101 records these for expanded states.
#[derive(Clone, Debug)]
pub enum ModelFinding {
    /// EN-1 found one or more weak-memory access shapes at this reachable
    /// protocol state (FR-220, ADR-025 MA-4).
    WeakAccessShape(Box<WeakAccessShape>),
    /// EN-1 deferred a local ordered access until reachable-state
    /// classification completes (FR-220).
    WeakAccessDeferred {
        /// The names this attempt transition accesses while classified local.
        names: Vec<Location>,
        /// The local-ordering mismatch to report if no name is shared.
        shape: Box<WeakAccessShape>,
    },
    /// EN-1 classified this name shared in a reachable state (FR-220).
    WeakAccessShared {
        /// The canonical model location shared by enabled footprints.
        location: Location,
    },
    /// An invariant was false for an object of the state.
    InvariantViolated {
        /// The clause's name.
        clause: String,
        /// The object it was false for.
        self_object: ObjectReference,
        /// The state's anchor.
        anchor: SelectedAnchor,
    },
    /// An invariant could not be decided for an object of the state.
    InvariantUndetermined {
        /// The clause's name.
        clause: String,
        /// The object it could not be decided for.
        self_object: ObjectReference,
        /// The state's anchor.
        anchor: SelectedAnchor,
        /// Why it was not decided.
        evaluation: std::sync::Arc<ClauseOutcome>,
    },
    /// A protocol step's constraint could not be decided (ADR-027 TS-4).
    ProtocolExpressionUndetermined {
        /// The node's static declaration path.
        node: String,
        /// Why it was not decided.
        evaluation: std::sync::Arc<ClauseOutcome>,
    },
    /// A `pre` or `post` clause of an application could not be decided.
    ContractUndetermined {
        /// The application the clause belongs to.
        transition: ModelTransition,
        /// The candidate's canonical state key for a postcondition; `None` for a
        /// precondition.
        candidate: Option<crate::simulation::StateKey>,
        /// The clause's name.
        clause: String,
        /// Why it was not decided.
        evaluation: SharedClauseOutcome,
    },
}

/// Result of checking the state premises for one supplied implementation
/// invocation. An undecided premise retains its original typed evaluation
/// outcome so a replay caller cannot report it as a completed mismatch.
#[derive(Debug)]
pub enum ContractEntryOutcome {
    /// Every required entry premise holds.
    Holds,
    /// A completed premise is false or the root violates a declared bound.
    DoesNotHold,
    /// A premise was evaluated but did not decide.
    Undecided(std::sync::Arc<ClauseOutcome>),
}

/// A funded comparison could not completely verify model findings.
#[derive(Debug)]
pub enum ModelFindingCompareFailure {
    /// The request's output owner cannot be acquired after a previous panic.
    OutputOwnerUnavailable,
    /// Owner-controlled semantic-incomplete projection refused.
    SemanticIncomplete(fsl_foundation::runtime_value_path::SemanticIncompleteCompareFailure),
}

fn model_findings_equal_admitted(
    actual: &[ModelFinding],
    recorded: &[ModelFinding],
    bounds: &Bounds,
    storage: &StorageBudget,
    owner: &mut OutputAdmission,
) -> Result<bool, ModelFindingCompareFailure> {
    if actual.len() != recorded.len() {
        return Ok(false);
    }
    for (actual, recorded) in actual.iter().zip(recorded) {
        let equal = match (actual, recorded) {
            (ModelFinding::WeakAccessShape(a), ModelFinding::WeakAccessShape(b)) => a == b,
            (
                ModelFinding::WeakAccessDeferred {
                    names: an,
                    shape: as_,
                },
                ModelFinding::WeakAccessDeferred {
                    names: bn,
                    shape: bs,
                },
            ) => an == bn && as_ == bs,
            (
                ModelFinding::WeakAccessShared { location: a },
                ModelFinding::WeakAccessShared { location: b },
            ) => a == b,
            (
                ModelFinding::InvariantViolated {
                    clause: ac,
                    self_object: ao,
                    anchor: aa,
                },
                ModelFinding::InvariantViolated {
                    clause: bc,
                    self_object: bo,
                    anchor: ba,
                },
            ) => ac == bc && ao == bo && aa == ba,
            (
                ModelFinding::InvariantUndetermined {
                    clause: ac,
                    self_object: ao,
                    anchor: aa,
                    evaluation: ae,
                },
                ModelFinding::InvariantUndetermined {
                    clause: bc,
                    self_object: bo,
                    anchor: ba,
                    evaluation: be,
                },
            ) => {
                ac == bc
                    && ao == bo
                    && aa == ba
                    && clause_outcomes_equal(ae, be, bounds, storage, owner)?
            }
            (
                ModelFinding::ProtocolExpressionUndetermined {
                    node: an,
                    evaluation: ae,
                },
                ModelFinding::ProtocolExpressionUndetermined {
                    node: bn,
                    evaluation: be,
                },
            ) => an == bn && clause_outcomes_equal(ae, be, bounds, storage, owner)?,
            (
                ModelFinding::ContractUndetermined {
                    transition: at,
                    candidate: ak,
                    clause: ac,
                    evaluation: ae,
                },
                ModelFinding::ContractUndetermined {
                    transition: bt,
                    candidate: bk,
                    clause: bc,
                    evaluation: be,
                },
            ) => {
                at == bt
                    && ak == bk
                    && ac == bc
                    && clause_outcomes_equal(ae, be, bounds, storage, owner)?
            }
            _ => false,
        };
        if !equal {
            return Ok(false);
        }
    }
    Ok(true)
}

#[implements("FSpec-FR-331-AC-87")]
fn model_findings_equal_for_request(
    actual: &[ModelFinding],
    recorded: &[ModelFinding],
    output_admission: &std::sync::Mutex<OutputAdmission>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, ModelFindingCompareFailure> {
    let mut owner = output_admission
        .lock()
        .map_err(|_| ModelFindingCompareFailure::OutputOwnerUnavailable)?;
    model_findings_equal_admitted(actual, recorded, bounds, storage, &mut owner)
}

#[implements("FSpec-FR-331-AC-87")]
fn model_traces_equal_for_request(
    actual: &ModelTrace,
    recorded: &ModelTrace,
    output_admission: &std::sync::Mutex<OutputAdmission>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, ModelFindingCompareFailure> {
    let mut owner = output_admission
        .lock()
        .map_err(|_| ModelFindingCompareFailure::OutputOwnerUnavailable)?;
    if actual.effects != recorded.effects
        || actual.attempted != recorded.attempted
        || actual.boundary_partitions != recorded.boundary_partitions
        || actual.trace.initial != recorded.trace.initial
        || actual.trace.steps != recorded.trace.steps
        || actual.trace.provenance != recorded.trace.provenance
        || actual.trace.findings.len() != recorded.trace.findings.len()
    {
        return Ok(false);
    }
    for (actual, recorded) in actual.trace.findings.iter().zip(&recorded.trace.findings) {
        if actual.state != recorded.state
            || actual.depth != recorded.depth
            || !model_findings_equal_admitted(
                &actual.findings,
                &recorded.findings,
                bounds,
                storage,
                &mut owner,
            )?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn clause_outcomes_equal(
    actual: &ClauseOutcome,
    recorded: &ClauseOutcome,
    bounds: &Bounds,
    storage: &StorageBudget,
    owner: &mut OutputAdmission,
) -> Result<bool, ModelFindingCompareFailure> {
    Ok(match (actual, recorded) {
        (
            ClauseOutcome::Allocation {
                requested: ar,
                location: al,
            },
            ClauseOutcome::Allocation {
                requested: br,
                location: bl,
            },
        ) => ar == br && al == bl,
        (ClauseOutcome::KernelUndefined(a), ClauseOutcome::KernelUndefined(b)) => a == b,
        (ClauseOutcome::KernelRefused(a), ClauseOutcome::KernelRefused(b)) => a == b,
        (ClauseOutcome::FamilyUndefined(a), ClauseOutcome::FamilyUndefined(b)) => a == b,
        (ClauseOutcome::FamilyRefused(a), ClauseOutcome::FamilyRefused(b)) => a == b,
        (ClauseOutcome::FamilyIncomplete(a), ClauseOutcome::FamilyIncomplete(b)) => {
            fsl_foundation::runtime_value_path::semantic_incomplete_equal(
                a, b, bounds, storage, owner,
            )
            .map_err(ModelFindingCompareFailure::SemanticIncomplete)?
        }
        (ClauseOutcome::KernelStopped(a), ClauseOutcome::KernelStopped(b)) => a == b,
        (ClauseOutcome::NotBoolean, ClauseOutcome::NotBoolean) => true,
        (ClauseOutcome::Stopped(a), ClauseOutcome::Stopped(b)) => a == b,
        _ => false,
    })
}

/// Shared ownership of a typed clause outcome that applies to several
/// candidate findings.
///
/// The table owns the original `ClauseOutcome` once; each candidate finding
/// retains a small handle into the same table.
#[derive(Clone, Debug)]
pub struct SharedClauseOutcome {
    owner: ClauseOutcomeOwner,
}

#[derive(Clone, Debug)]
enum ClauseOutcomeOwner {
    Conjunction {
        entries: std::sync::Arc<Vec<(String, std::sync::Arc<ClauseOutcome>)>>,
        index: usize,
    },
    Reading(std::sync::Arc<ClauseOutcome>),
}

impl SharedClauseOutcome {
    /// Retain an already shared outcome as one named conjunction entry.
    #[implements("FR-187-AC-8", "FR-921-AC-29")]
    pub fn from_shared(clause: String, outcome: std::sync::Arc<ClauseOutcome>) -> Self {
        Self::from_owner(std::sync::Arc::new(vec![(clause, outcome)]), 0)
    }

    /// Keep an already shared native timed reading without a new table.
    #[implements("FR-090-AC-27", "FR-1012-AC-19")]
    pub fn from_reading(original: std::sync::Arc<ClauseOutcome>) -> Self {
        Self {
            owner: ClauseOutcomeOwner::Reading(original),
        }
    }

    #[implements("FR-090-AC-27", "FR-1012-AC-19")]
    fn shared(&self) -> &std::sync::Arc<ClauseOutcome> {
        match &self.owner {
            ClauseOutcomeOwner::Conjunction { entries, index } => &entries[*index].1,
            ClauseOutcomeOwner::Reading(outcome) => outcome,
        }
    }

    pub(crate) fn from_owner(
        owner: std::sync::Arc<Vec<(String, std::sync::Arc<ClauseOutcome>)>>,
        index: usize,
    ) -> Self {
        Self {
            owner: ClauseOutcomeOwner::Conjunction {
                entries: owner,
                index,
            },
        }
    }
    #[cfg(test)]
    pub(crate) fn single(clause: String, outcome: ClauseOutcome) -> Self {
        Self::from_shared(clause, std::sync::Arc::new(outcome))
    }
}

impl std::ops::Deref for SharedClauseOutcome {
    type Target = ClauseOutcome;

    fn deref(&self) -> &Self::Target {
        self.shared().as_ref()
    }
}

/// A sampled trace and the effect of each of its steps (FR-120 "Outputs").
#[derive(Clone, Debug)]
pub struct ModelTrace {
    initial_context: TraceInitial,
    /// FR-181's transition identities, canonical state keys and findings.
    pub trace: Trace<ModelTransition, ModelFinding>,
    /// One native effect per step, from the sampled or replayed successor.
    pub effects: Vec<StepEffect>,
    /// A partition invocation that was checked but deliberately not applied.
    pub attempted: Option<ModelTransition>,
    /// Boundary partitions for finite integer domains, in declaration order.
    pub boundary_partitions: Vec<ModelBoundaryPartition>,
}

// Operational context stays private: a sampled root is not another wire input.
#[derive(Clone, Default)]
struct TraceInitial {
    root: Option<std::sync::Arc<ModelSimState>>,
    draw: Option<(DefinitionRef, u64, u64)>,
    max_states: Option<usize>,
}

impl std::fmt::Debug for TraceInitial {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TraceInitial")
            .field("draw", &self.draw)
            .field("max_states", &self.max_states)
            .finish_non_exhaustive()
    }
}

#[implements("FR-752-AC-22")]
fn trace_view<'s, 'a>(
    system: &'s ModelSystem<'a>,
    trace: &Trace<ModelTransition, ModelFinding>,
    context: &TraceInitial,
    omitted: Option<NodeKey>,
    ctx: &EvalContext<'_>,
) -> Result<ModelRunView<'s, 'a>, ModelShrinkError> {
    let mut view = ModelRunView::new(system, omitted);
    if let Some(root) = &context.root {
        let draw = trace
            .provenance
            .as_ref()
            .map(|p| (p.sampler.clone(), p.seed, p.trace));
        let (_, key) = system
            .state_key(root, identity_limits(), ctx)
            .map_err(|e| ModelShrinkError::NotSimulated(e.into()))?;
        let prescribed = match &context.draw {
            Some((_, seed, trace_index)) if system.initial_domain => initial_domain::draw(
                system,
                crate::simulation::ChoicePoint {
                    seed: *seed,
                    trace: *trace_index,
                    step: 0,
                    choice: 0,
                },
                ctx,
            )
            .map_err(|stop| {
                ModelShrinkError::NotSimulated(NotSimulated::native_construction(stop))
            })?
            .map(|state| system.state_key(&state, identity_limits(), ctx))
            .transpose()
            .map_err(|e| ModelShrinkError::NotSimulated(e.into()))?
            .is_some_and(|(_, prescribed)| prescribed == key),
            Some(_) => false,
            None => true,
        };
        if key != trace.initial || draw != context.draw || !prescribed {
            return Err(ModelShrinkError::Replay(ReplayError::UnknownInitial {
                expected: trace.initial.clone(),
            }));
        }
        view.initial_override = Some(root.as_ref().clone());
    }
    Ok(view)
}

#[implements("FR-752-AC-22", "FSpec-FR-331-AC-87")]
fn replay_model_trace(
    view: &ModelRunView<'_, '_>,
    trace: &Trace<ModelTransition, ModelFinding>,
    ctx: &mut EvalContext<'_>,
) -> Result<
    (),
    crate::simulation::trace::ReplayWithError<ModelTransition, ModelFindingCompareFailure>,
> {
    let bounds = ctx.bounds();
    let storage = ctx.builder().clone();
    crate::simulation::trace::replay_with(
        view,
        trace,
        identity_limits(),
        |actual, recorded| {
            model_findings_equal_for_request(
                actual,
                recorded,
                &view.system.output_admission,
                bounds,
                &storage,
            )
        },
        ctx,
    )
}

/// FSpec FR-190 "Partitions": the name of a generated partition.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ModelBoundaryKind {
    /// The empty text value when the declared minimum length is zero.
    Empty,
    /// A text of length one when that length is admitted.
    Singleton,
    /// A normalization witness retained by the declared text profile.
    Normalization,
    /// The least value of a size-bounded domain.
    SizeLeast,
    /// A size-one value in the pinned size order.
    SizeUnit,
    /// The least member of a size-bounded domain in canonical value order.
    SizeExtremeLow,
    /// The greatest member of a size-bounded domain in canonical value order.
    SizeExtremeHigh,
    /// The representable value immediately below the inclusive lower bound.
    LowerRefusal,
    /// The inclusive lower bound; of a text, the least content at the least
    /// length.
    LowerEndpoint,
    /// The inclusive upper bound; of a text, the least content at the greatest
    /// length.
    UpperEndpoint,
    /// The representable value immediately above the inclusive upper bound.
    UpperRefusal,
}

/// A generated endpoint or adjacent refusal value for one model input domain.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelBoundaryPartition {
    /// The model declaration node that owns this domain.
    pub node: NodeKey,
    /// The path from the declaration node to this input domain.
    pub path: Vec<u32>,
    /// The declared inclusive integer domain.
    pub domain: StorageBox<IntegerInterval>,
    /// The boundary represented by `value`.
    pub kind: ModelBoundaryKind,
    /// The generated endpoint or adjacent refusal value.
    pub value: StorageBox<Integer>,
    /// The generated text value for a Text partition; `value` then records
    /// its selected-profile length.
    pub text_value: Option<String>,
    /// The comparison and length profile for a Text partition.
    pub text_profile: Option<filament_exact::TextProfile>,
    /// How this partition was accounted for in a completed model-based run.
    pub status: Option<ModelPartitionStatus>,
}

/// The case-level disposition of one generated root partition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelPartitionStatus {
    /// An evaluated passing or failing case held this value at the root.
    Covered {
        /// The first zero-based generated case that covered the partition.
        first_case: u64,
    },
    /// Native admission refused the partition value as required.
    Refused {
        /// The zero-based generated case whose admission refused the value.
        first_case: u64,
    },
    /// No case could establish coverage for this partition.
    Uncovered {
        /// The reason coverage could not be established.
        reason: ModelPartitionUncoveredReason,
        /// The limits that bounded the reachability claim.
        bounds: Vec<String>,
    },
}

/// Why a model-based run could not generate or evaluate a root partition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelPartitionUncoveredReason {
    /// No enabled state accepts the operation argument in the bounded graph.
    PreconditionFalse,
    /// Reachability proved no state contains the field value.
    Unreachable,
    /// No state within the requested bound contains the field value.
    UnreachableWithinBound,
    /// A state exists, but the partition did not receive a generated case.
    NotGenerated,
    /// Reachability stopped at the named exploration limit.
    Undetermined {
        /// The FR-331 cause that stopped exploration.
        stopped_by: ModelStoppedBy,
    },
}

/// Why [`sample_model`] returned no trace.
#[derive(Debug, thiserror::Error)]
pub enum ModelSampleError {
    /// The request was refused before sampling (FR-101).
    #[error(transparent)]
    NotSimulated(#[from] NotSimulated),
    /// The sampled trace does not replay against the system that sampled it.
    #[error(transparent)]
    Replay(ReplayError<ModelTransition>),
    /// Finding comparison exceeded or was refused by the replay request owner.
    #[error("replay finding comparison refused: {0:?}")]
    FindingComparison(ModelFindingCompareFailure),
}

/// Why [`shrink_model_trace`] could not retain a failing prefix.
#[derive(Debug, thiserror::Error)]
pub enum ModelShrinkError {
    /// The supplied trace did not reproduce the caller's failure oracle.
    #[error("the supplied trace does not reproduce the failure")]
    NotCounterexample,
    /// An accepted candidate did not replay against the model that generated it.
    #[error(transparent)]
    Replay(ReplayError<ModelTransition>),
    /// Finding comparison exceeded or was refused by the replay request owner.
    #[error("replay finding comparison refused: {0:?}")]
    FindingComparison(ModelFindingCompareFailure),
    /// The trace's identities could not be encoded during replay.
    #[error(transparent)]
    NotSimulated(NotSimulated),
}

/// One operation of an object type's effective view, with the texts and keys
/// that name it.
struct Application<'a> {
    clauses: action::BoundClauses<'a>,
    key: DeclarationKey,
    name: String,
    declaring: EffectiveId,
    declaration: &'a OperationDeclaration,
    text: String,
}

/// A checked state clause, resolved for evaluation.
struct ClauseInfo {
    source_index: usize,
    name: String,
    qualified: QualifiedName,
    identity: NodeKey,
    context: EffectiveId,
    operation: Option<(EffectiveId, String)>,
    row_reference_bindings: std::sync::OnceLock<ReferenceBindings>,
}

/// The package's state clauses by kind, each in ascending name order.
#[derive(Default)]
struct Clauses {
    invariants: Vec<ClauseInfo>,
    invariant_receivers: predicate::InvariantReceivers,
    preconditions: Vec<ClauseInfo>,
    /// Borrowed by both footprint routes without allocating in the diagnostic walk.
    precondition_ids: Arc<BTreeSet<NodeKey>>,
    postconditions: Vec<ClauseInfo>,
}

/// One boundary of the native relation's ordered, gated invocation walk.
/// The evaluation context is available when the visitor is called.
#[implements("FR-262-AC-14")]
pub enum NativeCandidateEvent<'a> {
    /// Gate one logical operation/receiver/argument invocation before its
    /// preconditions or runtime post-state relation are evaluated.
    Begin(&'a ModelTransition),
    /// One valid runtime outcome, sorted by (typed result, canonical state key), before search admission.
    Completed {
        /// The exact invocation identity.
        transition: &'a ModelTransition,
        /// The admitted runtime receiver, retaining its full reference identity.
        receiver: &'a ObjectReference,
        /// The admitted runtime arguments, in parameter declaration order.
        arguments: &'a [filament_exact::Value],
        /// The runtime post-state, not yet admitted by the search.
        state: &'a ModelSimState,
        /// Present exactly when this invocation has several outcomes; zero based.
        outcome: Option<u64>,
    },
    /// The invocation has no valid runtime outcome.
    Disabled(&'a ModelTransition),
    /// A native contract could not be decided; this is not semantic false.
    Undetermined {
        /// The invocation being evaluated.
        transition: &'a ModelTransition,
        /// The name of the contract clause that was not decided.
        clause: &'a str,
        /// A shared handle to the original outcome in its conjunction table.
        outcome: SharedClauseOutcome,
    },
}

/// The caller's decision at one native candidate boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeCandidateControl {
    /// Continue this invocation and its outcomes.
    Continue,
    /// Skip this invocation without evaluating it (native replay selection).
    Skip,
    /// Stop the walk immediately, retaining the caller's already processed prefix.
    Stop,
}

/// Whether the ordered walk exhausted its finite invocation space.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeCandidateVisit {
    /// Every invocation was visited.
    Complete,
    /// The caller stopped at a boundary.
    Stopped,
}

/// The original refusal of either candidate interpretation or invocation identity.
#[derive(Debug, thiserror::Error)]
pub enum NativeCandidateError {
    /// An ordinary expansion refusal keeps its native reason.
    #[error("native candidate expansion failed: {0:?}")]
    Expansion(ExpansionFailure),
    /// The caller's original identity projection or funding stopped.
    #[error(transparent)]
    Identity(#[from] crate::automaton::PolicyStateError),
    /// Original package clause preparation refused before the result was read.
    #[error(transparent)]
    Preparation(#[from] PendingPackageForm),
    /// The kernel stopped the operation contract: a value limit, a storage
    /// bound or cancellation.
    #[error("native operation contract stopped: {0:?}")]
    ContractStopped(fsl_foundation::stop_record::StopRecord),
    /// The native candidate walk encountered the original caller cancellation.
    #[error("native candidate evaluation was cancelled")]
    Cancelled(filament_exact::CancelCause),
}

impl From<ExpansionFailure> for NativeCandidateError {
    fn from(original: ExpansionFailure) -> Self {
        Self::Expansion(original)
    }
}

/// A probability system's structural admission failure or original scalar
/// stop while checking the rewards against its run allowance (FR-120).
#[derive(Debug, thiserror::Error)]
pub enum ProbabilityAdmissionFailure {
    /// Original native construction stopped before a reward value existed.
    #[error("native probability construction stopped: {0:?}")]
    NativeConstruction(ExpansionFailure),
    /// The ordinary structural or reward-sign admission failure.
    #[error("model admission failed: {0:?}")]
    Admission(AdmissionFailure),
    /// The kernel's stop while admitting a reward.
    #[error("probability reward evaluation stopped: {0:?}")]
    Evaluation(fsl_foundation::stop_record::StopRecord),
}

impl From<AdmissionFailure> for ProbabilityAdmissionFailure {
    fn from(failure: AdmissionFailure) -> Self {
        Self::Admission(failure)
    }
}

type ClockCandidateCache = std::sync::Mutex<
    BTreeMap<
        Option<domain::ClockSelectorMaxima>,
        Result<std::sync::Arc<Vec<ClockPlaceReference>>, ClockDomainRefusal>,
    >,
>;

#[derive(Clone, Copy, Eq, PartialEq)]
enum InitialSet {
    Snapshots,
    Domain,
}

enum MemberDomainView {
    Declared,
    ModelBasedTest,
    Classified,
}

#[derive(Default)]
struct TransitionKeys {
    entries: BTreeMap<ModelTransition, std::sync::Arc<[u8]>>,
    /// The bytes the interned transition keys reserved from the cache budget,
    /// released when the cache is dropped or reset.
    retained: Option<filament_exact::StorageLease>,
}

/// The exact original model owner of this native execution. The package arm
/// retains the Bare factory's observation authority with its admitted model.
enum AdmittedModel {
    Source(StateModel),
    // The admitted standalone copy has no source graph authority. A layout
    // can retain its declarations without making another copy of the types.
    Standalone(Arc<StateModel>),
    Package(fsl_package_read::PreparedProtocolModel),
}

impl std::ops::Deref for AdmittedModel {
    type Target = StateModel;

    #[implements("FR-226-AC-9", "FR-533-AC-5", "FR-533-AC-6")]
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Source(model) => model,
            Self::Standalone(model) => model,
            Self::Package(prepared) => prepared.model(),
        }
    }
}

/// The CPU-compiled provider for one completely admitted finite model.
///
/// The provider owns candidate enumeration and packed writes. It does not own
/// EN-1 admission, seen-set arbitration, accounting, frontier settlement, or
/// replay. Implementations must return provider failures separately from
/// semantic expansion stops.
pub trait NativeSuccessorKernel: Send + Sync {
    /// Exact checked IR allocation shared by the installed kernel's events.
    /// A provider without this binding cannot export trusted packed children.
    fn prepared_model(&self) -> Option<&Arc<native_ir::NativeModelIr>> {
        None
    }

    /// Prepare checked action positions for a validated single-word row.
    fn scalar_plan<'a>(
        &'a self,
        _system: &ModelSystem<'_>,
        _root: u64,
        _ctx: &EvalContext<'_>,
    ) -> Result<Option<Box<dyn NativeScalarPlan + 'a>>, ModelKeyExpansionError> {
        Ok(None)
    }

    /// Specialize checked position execution for a fixed-stride byte row.
    fn fixed_position_plan<'a>(
        &'a self,
        _system: &ModelSystem<'_>,
        _root: &[u8],
        _ctx: &EvalContext<'_>,
    ) -> Result<Option<Box<dyn NativeScalarPlan + 'a>>, ModelKeyExpansionError> {
        Ok(None)
    }

    /// Evaluate the model's ordered state invariants for one packed parent,
    /// before any operation candidate is enumerated.
    fn invariant_outcomes<'a>(
        &'a self,
        _system: &ModelSystem<'_>,
        _parent: NativeExpansionParent<'_>,
        _ctx: &mut EvalContext<'_>,
    ) -> Option<Result<NativeParentFindings<'a>, NativeExpansionError>> {
        None
    }

    /// Conservative output and scratch bounds for invariant materialization.
    /// The caller checks these before requesting the allocated outcome vector.
    fn invariant_outcome_bounds(&self) -> Option<(u64, u64)> {
        None
    }

    /// Conservative scratch required to retain a cursor for one packed parent,
    /// including its provider-owned parent backing and boxed cursor allocation.
    fn candidate_cursor_setup_scratch_bytes(&self, _parent_bytes: u64) -> Option<u64> {
        None
    }

    /// Visit accepted packed successors in one parent's canonical order.
    /// The visitor completes before the provider evaluates a later candidate.
    /// `None` means the provider has no live streaming capability.
    fn expand_live(
        &self,
        _system: &ModelSystem<'_>,
        _parent: NativeExpansionParent<'_>,
        _ctx: &mut EvalContext<'_>,
        _visit: &mut NativeExpansionVisitor<'_>,
    ) -> Option<Result<u64, NativeExpansionError>> {
        None
    }

    /// The live consumer only requires successful rows. Providers may
    /// solve the relation directly while preserving canonical successor order.
    fn expand_successors(
        &self,
        system: &ModelSystem<'_>,
        parent: NativeExpansionParent<'_>,
        ctx: &mut EvalContext<'_>,
        visit: &mut NativeExpansionVisitor<'_>,
    ) -> Option<Result<u64, NativeExpansionError>> {
        self.expand_live(system, parent, ctx, visit)
    }

    /// Start a retained candidate walk for one packed parent. The returned
    /// cursor owns the provider traversal state and the exclusive route
    /// context borrow, so each call to `next_candidate` continues without
    /// replaying or recharging earlier rows.
    fn candidate_cursor<'a>(
        &'a self,
        _system: &'a ModelSystem<'_>,
        _parent: NativeExpansionParent<'_>,
        _ctx: &'a mut EvalContext<'_>,
    ) -> Option<Result<Box<dyn NativeCandidateCursor + 'a>, NativeExpansionError>> {
        None
    }

    /// Start a retained candidate walk with an optional checked phase observer.
    /// The observer sees each precondition or postcondition row immediately
    /// before CPU evaluation; CPU enumeration, charging, frame writes, and
    /// semantic disposition remain authoritative.
    fn candidate_cursor_with_observer<'a>(
        &'a self,
        _system: &'a ModelSystem<'_>,
        _parent: NativeExpansionParent<'_>,
        _ctx: &'a mut EvalContext<'_>,
        _parent_ordinal: native_ir::NativeParentOrdinal,
        _global_base: native_ir::NativeRowOrdinal,
        _observer: &'a mut dyn native_ir::NativeCandidatePhaseObserver,
    ) -> Option<Result<Box<dyn NativeCandidateCursor + 'a>, NativeExpansionError>> {
        None
    }

    /// Whether this provider implements the retained candidate cursor.
    /// Providers that only implement the synchronous visitor keep their
    /// existing `None` capability result for range APIs.
    fn supports_candidate_cursor(&self) -> bool {
        false
    }
}

/// Retained CPU-owned cursor over one parent's canonical charged candidate
/// stream. The cursor stops at semantic/provider failures with their original
/// local ordinal; callers may request the next row repeatedly without
/// restarting enumeration.
pub trait NativeCandidateCursor {
    /// Advance the retained walk by at most one charged event.
    fn next_candidate(&mut self) -> Result<Option<NativeExpansionCandidate>, NativeExpansionError>;

    /// Advance under conservative provider bounds. When a discovered candidate
    /// is charged before a budget pause, the provider retains that exact
    /// candidate state and must not charge or advance it again on resume.
    fn advance_bounded(
        &mut self,
        allowance: NativeCandidateAdvanceAllowance,
    ) -> Result<NativeCandidateAdvance, NativeExpansionError>;
}

/// Safe compiler boundary for the complete checked native-model profile.
pub trait NativeKernelCompiler: Send + Sync + std::fmt::Debug {
    /// Compile individual checked predicates over the existing C1 row layout.
    fn compile_predicates(
        &self,
        _batch: Arc<predicate_kernel::NativePredicateBatch>,
        _meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Option<predicate_kernel::NativeCompiledPredicates>, NativeKernelCompileError> {
        Ok(None)
    }

    /// Compile and retain this exact admitted IR allocation for emitted events.
    fn compile(
        &self,
        ir: Arc<native_ir::NativeModelIr>,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Arc<dyn NativeSuccessorKernel>, NativeKernelCompileError>;
}

/// Caller-owned work and code-output accounting for native preparation.
pub trait NativeKernelPreparationMeter {
    /// Charge one bounded preparation visit.
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped>;

    /// Charge exact generated executable and immutable-table bytes before retaining them.
    fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped>;

    /// Check cancellation for a cached projection owned by this caller without
    /// charging its already-admitted projection work or bytes again.
    /// Meters that cannot separate cancellation from work accounting should
    /// keep the default, which charges one visit.
    fn check_reuse(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        self.visit()
    }

    /// Capability for an original preparation owner whose already-charged
    /// immutable verifier projection may be reused without charging twice.
    /// Meters for unrelated or fresh budgets should return `None`.
    fn reuse_capability(&self) -> Option<NativeKernelPreparationCapability> {
        None
    }
}

/// Explicit identity for one caller-owned preparation budget.
///
/// A meter may return a clone of this token on later requests that remain
/// within the same original budget. Creating a new token denotes a different
/// owner even when the meter's numeric limits are identical.
#[derive(Clone, Debug)]
pub struct NativeKernelPreparationCapability(Arc<()>);

impl NativeKernelPreparationCapability {
    /// Create a new owner capability. Retain and clone it for the lifetime of
    /// the original preparation owner; do not mint a replacement for a fresh
    /// budget.
    #[must_use]
    pub fn new() -> Self {
        Self(Arc::new(()))
    }

    /// Whether two capabilities identify the same original preparation owner.
    #[must_use]
    pub fn same_owner(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

/// Preparation reached a caller-owned bound or cancellation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeKernelPreparationStopped;

/// Native provider compilation failure, distinct from a preparation stop.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeKernelCompileError {
    /// Predicate code is already installed for this relation and its original limits.
    AlreadyPrepared,
    /// The host execution target could not be initialized.
    Target,
    /// The complete admitted IR could not be represented consistently.
    MalformedIr,
    /// The provider backend could not declare, define, or finalize code.
    Backend,
    /// Caller-owned preparation limits stopped compilation.
    PreparationStopped,
}

/// Failure while exporting and compiling the exact model owned by one system.
#[derive(Debug)]
pub enum NativeModelPreparationError {
    /// No native compiler was injected into the admitted model input.
    CompilerUnavailable,
    /// A native provider was already installed on this system.
    AlreadyPrepared,
    /// The checked model export stopped or refused with its exact typed cause.
    Export(native_ir::NativeIrExportError<NativeKernelPreparationStopped>),
    /// The admitted IR could not be compiled by the selected provider.
    Compile(NativeKernelCompileError),
}

/// Physical cursor position for one native expansion.
pub struct NativeCandidateMeter {
    position: u64,
    limit: u64,
}

impl NativeCandidateMeter {
    /// Per-expansion semantic search bound.
    pub fn limit(&self) -> u64 {
        self.limit
    }

    /// Advance the cursor. Amortize cancellation checks during long walks.
    pub fn advance(&mut self, ctx: &EvalContext<'_>) -> Result<(), ExpansionFailure> {
        if s…62039 tokens truncated…   continue;
            }
            let ordinal = system
                .populations
                .iter()
                .filter(|other| other.key.package == population.key.package)
                .position(|other| other.key == population.key);
            let member = population
                .member_types
                .first()
                .and_then(|key| system.model.type_identity(key));
            if let (Some(ordinal), Some(member)) = (ordinal, member) {
                let mut canonical = None;
                for domain in system
                    .model
                    .overlapping_populations(&member, bounds, storage)?
                {
                    let Some(key) = system
                        .model
                        .population_domain_key(&domain, bounds, storage)?
                    else {
                        continue;
                    };
                    if matches!(
                        &key,
                        DomainKey::Population { ordinal: actual, .. }
                            if usize::try_from(*actual).ok() == Some(ordinal)
                    ) {
                        canonical = Some(key);
                        break;
                    }
                }
                if let Some(key) = canonical {
                    let node = fsl_semantics::model::key::population_node_key(
                        &population.key,
                        bounds,
                        storage,
                    )?;
                    domains.remove(&DomainKey::Node {
                        node,
                        path: Vec::new(),
                    });
                    domains.insert(key, DomainKind::Population);
                }
            }
        }
        ClaimExtent::from_domains(domains)
    } else {
        extent
    };
    let domains = match extent {
        ClaimExtent::Bounded => None,
        ClaimExtent::Unbounded(domains) => Some(domains),
    };
    let clock_references = clock_reference_domains(system, &roots, selectors, ctx)?;
    if domains.is_none() && clock_references.is_empty() {
        Ok(())
    } else {
        Err(NotSimulated::RequiresBound(
            crate::simulation::RequiresBound {
                domains,
                capacities: Vec::new(),
                clock_references,
            },
        ))
    }
}

/// Clock selector requirements under already classified, actual subject roots.
/// A caller's one generic classification owns its resource ceiling and errors.
pub(super) fn clock_reference_domains(
    system: &ModelSystem<'_>,
    roots: &[(NodeKey, Vec<u32>, ValueType)],
    selectors: Option<&domain::ClockSelectorMaxima>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<crate::simulation::ClockReferenceDomain>, ModelKeyExpansionError> {
    use filament_semantic_value::bound::DomainKey;
    // Use original member types: finite composite roots may have been reduced
    // to Boolean by the ordinary classifier, while still carrying references.
    let generated = system.generation_domains(ctx)?;
    let mut clock_references = Vec::new();
    for (node, base, classified_type) in roots {
        let value_type = generated
            .iter()
            .find(|(actual, path, _)| actual == node && path == base)
            .map_or(classified_type, |(_, _, original)| original);
        for path in domain::clock_reference_paths(value_type, system.types, ctx)? {
            let mut member_path = base.clone();
            member_path.extend(path);
            if system.input.clock_declarations.is_none() {
                // No declaration table: no owner population authority validates
                // a place identity, so the domain is refused as unbounded for
                // every declared place (an empty slot names the missing authority).
                for timed in system.input.timed_models {
                    for template in timed.place_nodes() {
                        clock_references.push(crate::simulation::ClockReferenceDomain {
                            member: DomainKey::Node {
                                node: node.clone(),
                                path: member_path.clone(),
                            },
                            clock: template.clone(),
                            slot: Vec::new(),
                        });
                    }
                }
                continue;
            }
            for timed in system.input.timed_models {
                for (clock, template) in timed.clocks().iter().zip(timed.place_nodes()) {
                    if selectors.is_some_and(|maxima| maxima.contains_key(template))
                        || clock.slots().any(|shape| shape.is_map())
                    {
                        continue;
                    }
                    for (at, step) in clock.path().iter().enumerate() {
                        if !matches!(step, filament_checked::model::timed::ClockPlaceStep::Slot(shape) if (*shape).max().is_none())
                        {
                            continue;
                        }
                        let Ok(at) = u32::try_from(at) else {
                            continue;
                        };
                        let slot = vec![at];
                        clock_references.push(crate::simulation::ClockReferenceDomain {
                            member: DomainKey::Node {
                                node: node.clone(),
                                path: member_path.clone(),
                            },
                            clock: template.clone(),
                            slot,
                        });
                    }
                }
            }
        }
    }
    clock_references.sort();
    clock_references.dedup();
    Ok(clock_references)
}

/// FR-101's `explore_request` over `system`, its [`ModelSystem::domains`] and
/// the package's `TypeEnvironment` (FR-120 "Outputs").
///
/// # Errors
///
/// [`NotSimulated`] as `explore_request` returns it, before any state is
/// expanded when a root is unbounded.
pub fn explore_model(
    system: &ModelSystem<'_>,
    position_limit: u64,
    limits: ExplorationLimits,
    poll: impl FnMut() -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<Exploration<ModelFinding>, NotSimulated> {
    check_model_bounds(system, position_limit, ctx)?;
    let domains = system.rooted_domains(ctx)?;
    let roots: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect();
    explore_request(
        system,
        &roots,
        system.types,
        position_limit,
        limits,
        identity_limits(),
        None,
        poll,
        ctx,
    )
}

/// FR-101's `sample_request` over `system`, followed by `replay` of the
/// sampled trace against it, which yields one [`StepEffect`] per step.
///
/// # Errors
///
/// [`ModelSampleError::NotSimulated`] as `sample_request` returns it;
/// [`ModelSampleError::Replay`] when the trace does not replay against the
/// system that sampled it.
#[allow(
    clippy::result_large_err,
    reason = "FR-120 pins ModelSampleError::Replay(ReplayError<ModelTransition>)"
)]
pub fn sample_model(
    system: &ModelSystem<'_>,
    position_limit: u64,
    sampler: &DefinitionRef,
    seed: u64,
    trace: u64,
    max_steps: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTrace, ModelSampleError> {
    sample_model_with_omitted_clause(
        system,
        position_limit,
        sampler,
        (seed, trace),
        max_steps,
        None,
        ctx,
    )
}

#[implements("FR-752-AC-12")]
#[implements("FR-752-AC-22")]
pub(super) fn sample_model_with_omitted_clause(
    system: &ModelSystem<'_>,
    position_limit: u64,
    sampler: &DefinitionRef,
    (seed, trace): (u64, u64),
    max_steps: usize,
    omitted_clause: Option<NodeKey>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTrace, ModelSampleError> {
    let (view, trace) = draw_model_sample(
        system,
        position_limit,
        sampler,
        (seed, trace),
        max_steps,
        omitted_clause.clone(),
        ctx,
    )?;
    finish_drawn_model_sample(system, view, trace, omitted_clause, ctx)
}

#[implements("FR-1074-AC-4")]
pub(super) fn finish_drawn_model_sample(
    system: &ModelSystem<'_>,
    view: ModelRunView<'_, '_>,
    trace: Trace<ModelTransition, ModelFinding>,
    omitted_clause: Option<NodeKey>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTrace, ModelSampleError> {
    finish_drawn_model_sample_timed(system, view, trace, omitted_clause, ctx, false)
        .map(|(trace, _)| trace)
}

pub(super) struct ModelSampleTimings {
    pub(super) replay: std::time::Duration,
    pub(super) effects: std::time::Duration,
}

#[implements("FR-1074-AC-4")]
pub(super) fn finish_drawn_model_sample_timed(
    system: &ModelSystem<'_>,
    view: ModelRunView<'_, '_>,
    trace: Trace<ModelTransition, ModelFinding>,
    omitted_clause: Option<NodeKey>,
    ctx: &mut EvalContext<'_>,
    measure_timings: bool,
) -> Result<(ModelTrace, ModelSampleTimings), ModelSampleError> {
    let started = measure_timings.then(std::time::Instant::now);
    replay_model_trace(&view, &trace, &mut *ctx).map_err(|error| match error {
        crate::simulation::trace::ReplayWithError::Replay(ReplayError::Initial(refusal)) => {
            ModelSampleError::NotSimulated(refusal)
        }
        crate::simulation::trace::ReplayWithError::Replay(ReplayError::KeyEncoding(refusal)) => {
            ModelSampleError::NotSimulated(NotSimulated::KeyEncoding(refusal))
        }
        crate::simulation::trace::ReplayWithError::Replay(error) => ModelSampleError::Replay(error),
        crate::simulation::trace::ReplayWithError::FindingComparison(error) => {
            ModelSampleError::FindingComparison(error)
        }
    })?;
    let replay = started.map_or(std::time::Duration::ZERO, |started| started.elapsed());
    let started = measure_timings.then(std::time::Instant::now);
    let effects = effects_of_with_omitted_clause(
        system,
        &trace,
        omitted_clause.as_ref(),
        view.initial_override.as_ref(),
        ctx,
    )?;
    let effect_evaluation = started.map_or(std::time::Duration::ZERO, |started| started.elapsed());
    let boundary_partitions = system
        .boundary_partitions(ctx)
        .map_err(NotSimulated::from)?;
    let initial_context = TraceInitial {
        root: view.initial_override.clone().map(std::sync::Arc::new),
        draw: trace
            .provenance
            .as_ref()
            .filter(|_| view.initial_override.is_some())
            .map(|p| (p.sampler.clone(), p.seed, p.trace)),
        max_states: None,
    };
    Ok((
        ModelTrace {
            initial_context,
            trace,
            effects,
            attempted: None,
            boundary_partitions,
        },
        ModelSampleTimings {
            replay,
            effects: effect_evaluation,
        },
    ))
}

pub(super) type DrawnModelSample<'s, 'a> =
    (ModelRunView<'s, 'a>, Trace<ModelTransition, ModelFinding>);

#[implements("FR-1074-AC-1", "FR-1074-AC-3")]
fn draw_model_sample<'s, 'a>(
    system: &'s ModelSystem<'a>,
    position_limit: u64,
    sampler: &DefinitionRef,
    (seed, trace): (u64, u64),
    max_steps: usize,
    omitted_clause: Option<NodeKey>,
    ctx: &mut EvalContext<'_>,
) -> Result<DrawnModelSample<'s, 'a>, ModelSampleError> {
    draw_model_sample_with_memo(
        system,
        position_limit,
        sampler,
        (seed, trace),
        max_steps,
        omitted_clause,
        None,
        ctx,
    )
}

#[implements("FR-1074-AC-4")]
pub(super) fn draw_model_sample_with_memo<'s, 'a>(
    system: &'s ModelSystem<'a>,
    position_limit: u64,
    sampler: &DefinitionRef,
    (seed, trace): (u64, u64),
    max_steps: usize,
    omitted_clause: Option<NodeKey>,
    memo: Option<&WalkMemo>,
    ctx: &mut EvalContext<'_>,
) -> Result<DrawnModelSample<'s, 'a>, ModelSampleError> {
    check_model_bounds(system, position_limit, ctx)?;
    let domains = system.rooted_domains(ctx).map_err(NotSimulated::from)?;
    let roots: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect();
    draw_model_sample_with_roots_and_memo(
        system,
        position_limit,
        sampler,
        (seed, trace),
        max_steps,
        omitted_clause,
        memo,
        &roots,
        None,
        None,
        ctx,
    )
}

#[implements("FR-101-AC-9")]
pub(super) fn prepare_model_initial_states(
    system: &ModelSystem<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<InitialState<ModelSimState>>, ModelSampleError> {
    let view = ModelRunView::new(system, None);
    sorted_initial(&view, identity_limits(), ctx).map_err(ModelSampleError::from)
}

/// Draw a walk with request-local rooted domains already prepared by the caller.
/// Guided suites share the same root state across every candidate, so rebuilding
/// those domains for each candidate adds repeated model evaluation to selection.
#[implements("FR-101-AC-4", "FR-101-AC-10")]
pub(super) fn draw_model_sample_with_roots_and_memo<'s, 'a>(
    system: &'s ModelSystem<'a>,
    position_limit: u64,
    sampler: &DefinitionRef,
    (seed, trace): (u64, u64),
    max_steps: usize,
    omitted_clause: Option<NodeKey>,
    memo: Option<&WalkMemo>,
    roots: &[(NodeKey, Vec<u32>, &ValueType)],
    prepared_initial: Option<&[InitialState<ModelSimState>]>,
    mut drawn_states: Option<&mut Vec<ModelSimState>>,
    ctx: &mut EvalContext<'_>,
) -> Result<DrawnModelSample<'s, 'a>, ModelSampleError> {
    let mut view = ModelRunView::new(system, omitted_clause);
    if system.initial_domain {
        if !crate::simulation::sample::is_pinned_sampler(sampler) {
            return Err(NotSimulated::GeneratorMismatch {
                supplied: sampler.clone(),
            }
            .into());
        }
        view.initial_override = Some(
            initial_domain::draw(
                system,
                crate::simulation::ChoicePoint {
                    seed,
                    trace,
                    step: 0,
                    choice: 0,
                },
                ctx,
            )
            .map_err(NotSimulated::native_construction)?
            .ok_or(NotSimulated::EmptyInitial)?,
        );
    }
    let request = SampleRequest {
        domains: roots,
        types: system.types,
        position_limit,
        sampler,
        seed,
        trace,
        max_steps,
        identity: identity_limits(),
    };
    let trace = match (system.initial_domain, memo, prepared_initial) {
        (true, Some(memo), _) => sample_request_from_initial_domain_prevalidated_using(
            &view,
            request,
            |state, key, ctx| memo.ordered_expansion(system, state, key, ctx),
            &mut *ctx,
        ),
        (true, None, _) => {
            crate::simulation::sample::sample_request_from_initial_domain(&view, request, &mut *ctx)
        }
        (false, Some(memo), Some(initial)) => sample_request_prevalidated_with_initial_using(
            &view,
            request,
            initial,
            |state, key, ctx| memo.ordered_expansion(system, state, key, ctx),
            |state| {
                if let Some(states) = drawn_states.as_deref_mut() {
                    states.push(state.clone());
                }
            },
            &mut *ctx,
        ),
        (false, Some(memo), None) => sample_request_prevalidated_using(
            &view,
            request,
            |_, _| false,
            |state, key, ctx| memo.ordered_expansion(system, state, key, ctx),
            &mut *ctx,
        ),
        (false, None, _) => sample_request(
            &view,
            &roots,
            system.types,
            position_limit,
            sampler,
            seed,
            trace,
            max_steps,
            identity_limits(),
            &mut *ctx,
        ),
    }?;
    Ok((view, trace))
}

/// Shrink a model trace through single-invocation deletion and immediate
/// decreases in canonical invocation order while preserving a caller's
/// native failure oracle.
///
/// Each candidate is reconstructed from enabled model transitions and
/// replayed against `system` before `fails` is called. Deletion strictly
/// reduces the trace length; invocation decreases use canonical transition
/// identity bytes as a deterministic finite order. The result is 1-minimal
/// under those one-step reductions. The oracle should evaluate the same claim
/// and disposition against the candidate trace using the native evaluator.
///
/// # Errors
///
/// [`ModelShrinkError::NotCounterexample`] when the supplied trace does not
/// satisfy `fails`; replay and model-bound failures retain their typed cause.
#[implements("FR-752-AC-22")]
pub fn shrink_model_trace(
    system: &ModelSystem<'_>,
    trace: &ModelTrace,
    fails: impl FnMut(&ModelTrace, &mut EvalContext<'_>) -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTrace, ModelShrinkError> {
    shrink_model_trace_with_omitted_clause(system, trace, None, fails, ctx)
}

#[implements("FR-752-AC-22")]
pub(super) fn shrink_model_trace_with_omitted_clause(
    system: &ModelSystem<'_>,
    trace: &ModelTrace,
    omitted_clause: Option<NodeKey>,
    mut fails: impl FnMut(&ModelTrace, &mut EvalContext<'_>) -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTrace, ModelShrinkError> {
    let view = trace_view(
        system,
        &trace.trace,
        &trace.initial_context,
        omitted_clause.clone(),
        &*ctx,
    )?;
    replay_model_trace(&view, &trace.trace, &mut *ctx).map_err(|error| match error {
        crate::simulation::trace::ReplayWithError::Replay(ReplayError::Initial(refusal)) => {
            ModelShrinkError::NotSimulated(refusal)
        }
        crate::simulation::trace::ReplayWithError::Replay(ReplayError::KeyEncoding(refusal)) => {
            ModelShrinkError::NotSimulated(NotSimulated::KeyEncoding(refusal))
        }
        crate::simulation::trace::ReplayWithError::Replay(other) => ModelShrinkError::Replay(other),
        crate::simulation::trace::ReplayWithError::FindingComparison(error) => {
            ModelShrinkError::FindingComparison(error)
        }
    })?;
    if !fails(trace, &mut *ctx) {
        return Err(ModelShrinkError::NotCounterexample);
    }

    let mut smallest = trace.clone();
    loop {
        let (replayed, states) = rebuild_model_trace(
            system,
            &smallest.trace.initial,
            &smallest.trace.steps,
            smallest.trace.provenance.as_ref(),
            omitted_clause.as_ref(),
            &smallest.initial_context,
            &mut *ctx,
        )?
        .ok_or(ModelShrinkError::NotCounterexample)?;
        let mut accepted = None;

        // First try deleting each invocation, from left to right. Rebuilding
        // the candidate recomputes state keys and findings at every position.
        for index in 0..replayed.trace.steps.len() {
            let mut steps = replayed.trace.steps.clone();
            steps.remove(index);
            let Some((candidate, _)) = rebuild_model_trace(
                system,
                &replayed.trace.initial,
                &steps,
                replayed.trace.provenance.as_ref(),
                omitted_clause.as_ref(),
                &replayed.initial_context,
                &mut *ctx,
            )?
            else {
                continue;
            };
            if fails(&candidate, &mut *ctx) {
                accepted = Some(candidate);
                break;
            }
        }
        if let Some(candidate) = accepted {
            smallest = candidate;
            continue;
        }

        // Then try the immediate lower enabled invocation with the same
        // operation and receiver at each position. Invocation order is the
        // canonical transition-identity byte order used by simulation.
        for (index, current) in replayed.trace.steps.iter().enumerate() {
            let current_key = view
                .transition_key(&current.transition)
                .map_err(|refusal| {
                    ModelShrinkError::NotSimulated(NotSimulated::KeyEncoding(refusal))
                })?;
            let expansion =
                expand(&view, &states[index], identity_limits(), &mut *ctx).map_err(|refusal| {
                    ModelShrinkError::NotSimulated(NotSimulated::KeyEncoding(refusal))
                })?;
            let Expanded::Successors { successors, .. } = expansion else {
                continue;
            };
            let mut predecessor: Option<(Vec<u8>, ModelTransition)> = None;
            for successor in successors {
                let transition = successor.transition;
                if transition.operation() != current.transition.operation()
                    || transition.receiver() != current.transition.receiver()
                {
                    continue;
                }
                let key = view.transition_key(&transition).map_err(|refusal| {
                    ModelShrinkError::NotSimulated(NotSimulated::KeyEncoding(refusal))
                })?;
                let is_closer = match predecessor.as_ref() {
                    Some((previous, _)) => key.as_slice() > previous.as_slice(),
                    None => true,
                };
                if key.as_slice() < current_key.as_slice() && is_closer {
                    predecessor = Some((key, transition));
                }
            }
            let Some((_, transition)) = predecessor else {
                continue;
            };
            let mut steps = replayed.trace.steps.clone();
            steps[index] = SimulationTraceStep {
                transition,
                ordinal: 0,
                key: current.key.clone(),
            };
            let Some((candidate, _)) = rebuild_model_trace(
                system,
                &replayed.trace.initial,
                &steps,
                replayed.trace.provenance.as_ref(),
                omitted_clause.as_ref(),
                &replayed.initial_context,
                &mut *ctx,
            )?
            else {
                continue;
            };
            if fails(&candidate, &mut *ctx) {
                accepted = Some(candidate);
                break;
            }
        }
        if let Some(candidate) = accepted {
            smallest = candidate;
        } else {
            return Ok(replayed);
        }
    }
}

/// Rebuild a candidate from enabled transitions, recomputing canonical keys,
/// findings, effects and its terminal reason. An unavailable transition makes
/// the candidate invalid rather than an error in the shrink run.
#[implements("FR-752-AC-22")]
fn rebuild_model_trace(
    system: &ModelSystem<'_>,
    initial_key: &crate::simulation::StateKey,
    requested: &[SimulationTraceStep<ModelTransition>],
    provenance: Option<&SampleProvenance>,
    omitted_clause: Option<&NodeKey>,
    context: &TraceInitial,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<(ModelTrace, Vec<ModelSimState>)>, ModelShrinkError> {
    let header = Trace {
        initial: initial_key.clone(),
        steps: Vec::new(),
        findings: Vec::new(),
        provenance: provenance.cloned(),
    };
    let mut view = trace_view(system, &header, context, omitted_clause.cloned(), &*ctx)?;
    let mut current = if let Some(root) = view.initial_override.clone() {
        Some(root)
    } else {
        sorted_initial(&view, identity_limits(), &mut *ctx)
            .map_err(ModelShrinkError::NotSimulated)?
            .into_iter()
            .find(|initial| initial.key == *initial_key)
            .map(|initial| initial.state)
    };
    let Some(mut current) = current.take() else {
        return Err(ModelShrinkError::Replay(ReplayError::UnknownInitial {
            expected: initial_key.clone(),
        }));
    };

    view.initial_override = Some(current.clone());
    let mut steps = Vec::with_capacity(requested.len());
    let mut findings = Vec::new();
    let mut states = Vec::with_capacity(requested.len() + 1);
    states.push(current.clone());
    let mut stopped = None;

    for index in 0..=requested.len() {
        let (successors, at_state) = match expand(&view, &current, identity_limits(), &mut *ctx)
            .map_err(|refusal| ModelShrinkError::NotSimulated(NotSimulated::KeyEncoding(refusal)))?
        {
            Expanded::Successors {
                successors,
                findings,
            } => (successors, findings),
            Expanded::Stopped(stop) => {
                if index < requested.len() {
                    return Ok(None);
                }
                // When reading the state's findings stops too, that stop is
                // the one the shrunk trace reports.
                let state_findings = match view.findings_at_stop(&current, &mut *ctx) {
                    Ok(state_findings) => state_findings,
                    Err(later @ ExpansionFailure::Allocation { .. }) => {
                        return Err(ModelShrinkError::NotSimulated(
                            NotSimulated::native_construction(later),
                        ));
                    }
                    Err(later) => {
                        stopped = Some(StopReason::Stopped(later.catalog_code()));
                        break;
                    }
                };
                if let Ok(state_findings) =
                    fsl_foundation::NonEmptyVec::try_from_vec(state_findings)
                {
                    let (_, state_key) = system
                        .state_key(
                            &current,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            ctx,
                        )
                        .map_err(|error| ModelShrinkError::NotSimulated(error.into()))?;
                    findings.push(StateFindings {
                        state: state_key,
                        depth: index,
                        findings: state_findings,
                    });
                }
                stopped = Some(StopReason::Stopped(stop.catalog_code()));
                break;
            }
        };
        if let Ok(at_state) = fsl_foundation::NonEmptyVec::try_from_vec(at_state) {
            let (_, state_key) = system
                .state_key(
                    &current,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    ctx,
                )
                .map_err(|error| ModelShrinkError::NotSimulated(error.into()))?;
            findings.push(StateFindings {
                state: state_key,
                depth: index,
                findings: at_state,
            });
        }
        if index == requested.len() {
            stopped = Some(if successors.is_empty() {
                StopReason::NoSuccessors
            } else {
                StopReason::StepLimit
            });
            break;
        }

        let wanted = &requested[index];
        let Some(chosen) = successors
            .into_iter()
            .filter(|successor| successor.transition == wanted.transition)
            .nth(wanted.ordinal)
        else {
            return Ok(None);
        };
        steps.push(SimulationTraceStep {
            transition: wanted.transition.clone(),
            ordinal: wanted.ordinal,
            key: chosen.key,
        });
        current = chosen.state;
        states.push(current.clone());
    }

    let mut provenance = provenance.cloned();
    if let Some(provenance) = provenance.as_mut() {
        provenance.stopped = stopped.unwrap_or(StopReason::StepLimit);
    }
    let trace = Trace {
        initial: initial_key.clone(),
        steps,
        findings,
        provenance,
    };
    replay_model_trace(&view, &trace, &mut *ctx).map_err(|error| match error {
        crate::simulation::trace::ReplayWithError::Replay(ReplayError::Initial(refusal)) => {
            ModelShrinkError::NotSimulated(refusal)
        }
        crate::simulation::trace::ReplayWithError::Replay(ReplayError::KeyEncoding(refusal)) => {
            ModelShrinkError::NotSimulated(NotSimulated::KeyEncoding(refusal))
        }
        crate::simulation::trace::ReplayWithError::Replay(other) => ModelShrinkError::Replay(other),
        crate::simulation::trace::ReplayWithError::FindingComparison(error) => {
            ModelShrinkError::FindingComparison(error)
        }
    })?;
    let effects = effects_of_with_omitted_clause(
        system,
        &trace,
        omitted_clause,
        view.initial_override.as_ref(),
        ctx,
    )
    .map_err(|error| match error {
        ModelSampleError::NotSimulated(cause) => ModelShrinkError::NotSimulated(cause),
        ModelSampleError::Replay(cause) => ModelShrinkError::Replay(cause),
        ModelSampleError::FindingComparison(cause) => ModelShrinkError::FindingComparison(cause),
    })?;
    let boundary_partitions = system
        .boundary_partitions(ctx)
        .map_err(|error| ModelShrinkError::NotSimulated(error.into()))?;
    Ok(Some((
        ModelTrace {
            initial_context: context.clone(),
            trace,
            effects,
            attempted: None,
            boundary_partitions,
        },
        states,
    )))
}

/// FSL FR-634's enumeration over `system`: [`enumerate_request`] over its
/// [`ModelSystem::domains`] and the package's `TypeEnvironment`, keeping
/// the discovery tree under the bounds and builder storage of `ctx`.
///
/// # Errors
///
/// [`NotSimulated`] as `explore_model` returns it.
///
/// [`enumerate_request`]: crate::simulation::enumerate_request
pub fn enumerate_model(
    system: &ModelSystem<'_>,
    position_limit: u64,
    bounds: crate::simulation::EnumerationBounds,
    poll: impl FnMut() -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<crate::simulation::Enumeration<ModelTransition, ModelFinding>, NotSimulated> {
    let domains = system.rooted_domains(ctx)?;
    let roots: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect();
    crate::simulation::enumerate_request(
        system,
        crate::simulation::EnumerationRequest {
            domains: &roots,
            types: system.types,
            position_limit,
            bounds,
            identity: identity_limits(),
        },
        poll,
        ctx,
    )
}

/// The sampled runs of one FSL FR-634 `sample` item: what to draw.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SampledRuns {
    /// The run's seed.
    pub seed: u64,
    /// How many traces to draw, trace indices `0` to `samples - 1`.
    pub samples: u64,
    /// The most steps one trace takes.
    pub max_steps: usize,
}

/// What [`sample_model_runs`] drew: the traces in trace-index order, the
/// coverage they visited, and the FR-109 refusal that stopped the run, if
/// the expansion stopped before every requested trace was drawn in full.
pub struct SampledDraw {
    /// The traces drawn, the last one cut short when `stopped` is set.
    pub traces: Vec<Trace<ModelTransition, ModelFinding>>,
    /// What the traces visited.
    pub coverage: crate::simulation::Coverage,
    /// The kernel's stop, when it ended the run.
    pub stopped: Option<Stop>,
    /// For each trace, the budget its final stopped expansion ran out of;
    /// `None` for a trace that no expansion stopped or whose stop names none.
    pub stop_limits: Vec<Option<ExpansionLimit>>,
}

/// FSL FR-634's sampled runs over `system`: `runs.samples` traces drawn by
/// `sampler` (the `filament.simulation.sampler/v1` generator) under
/// `runs.seed`, in trace-index order, with the coverage they visited.
///
/// Every state a trace reaches polls the bounds of `ctx` before the sampler
/// draws from it: a stop ends the trace there and the run, and
/// [`SampledDraw::stopped`] carries it. `poll` is called once per trace;
/// returning `true` stops before that trace.
///
/// # Errors
///
/// [`NotSimulated`] as `sample_request` returns it.
pub fn sample_model_runs(
    system: &ModelSystem<'_>,
    position_limit: u64,
    sampler: &DefinitionRef,
    runs: SampledRuns,
    poll: impl FnMut() -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<SampledDraw, NotSimulated> {
    sample_model_runs_observed(system, position_limit, sampler, runs, poll, (), ctx)
}

type ModelSampleObservation<'a> =
    SampleObservation<'a, ModelSimState, ModelTransition, ModelFinding>;

trait SampledRunObserver {
    fn start_trace(&mut self, _trace: u64, _ctx: &EvalContext<'_>) {}
    fn visit(&mut self, _trace: u64, _observation: &ModelSampleObservation<'_>) {}
}

impl SampledRunObserver for () {}

#[implements("FR-634-AC-11", "FR-634-AC-12")]
fn sample_model_runs_observed(
    system: &ModelSystem<'_>,
    position_limit: u64,
    sampler: &DefinitionRef,
    runs: SampledRuns,
    poll: impl FnMut() -> bool,
    observer: impl SampledRunObserver,
    ctx: &mut EvalContext<'_>,
) -> Result<SampledDraw, NotSimulated> {
    let memo = WalkMemo::new();
    #[cfg(feature = "test-support")]
    let memo = (!super::sampled_model_runs_are_uncached()).then_some(&memo);
    #[cfg(not(feature = "test-support"))]
    let memo = Some(&memo);
    sample_model_runs_observed_with_memo(
        system,
        position_limit,
        sampler,
        runs,
        poll,
        observer,
        memo,
        ctx,
    )
}

/// The sampler has already admitted each edge in canonical order. ModelTransition
/// equality agrees with canonical byte equality, including the receiver and all
/// arguments. The ordinal selects a post-state, but does not label the edge.
#[implements("FR-634-AC-5", "FR-634-AC-11")]
fn drawn_coverage(
    traces: &[Trace<ModelTransition, ModelFinding>],
    choices: usize,
    bounds: &Bounds,
) -> Option<crate::simulation::Coverage> {
    let mut states = crate::simulation::IdentitySet::default();
    let mut edges = crate::simulation::IdentitySet::default();
    for trace in traces {
        let mut at = &trace.initial;
        states.insert(at);
        for step in &trace.steps {
            bounds.poll().ok()?;
            states.insert(&step.key);
            edges.insert((at, &step.transition, &step.key));
            at = &step.key;
        }
    }
    bounds.poll().ok()?;
    Some(crate::simulation::Coverage {
        states: states.len(),
        transitions: edges.len(),
        choices,
    })
}

fn sample_model_runs_observed_with_memo(
    system: &ModelSystem<'_>,
    position_limit: u64,
    sampler: &DefinitionRef,
    runs: SampledRuns,
    mut poll: impl FnMut() -> bool,
    mut observer: impl SampledRunObserver,
    memo: Option<&WalkMemo>,
    ctx: &mut EvalContext<'_>,
) -> Result<SampledDraw, NotSimulated> {
    check_model_bounds(system, position_limit, ctx)?;
    let bounds = ctx.bounds();
    let domains = system.rooted_domains(ctx)?;
    let roots: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect();
    let mut traces = Vec::new();
    let mut stop_limits = Vec::new();
    let mut stopped = None;
    let mut choices = memo.map(|_| crate::simulation::StateKeySet::default());
    for trace in 0..runs.samples {
        if poll() {
            break;
        }
        observer.start_trace(trace, ctx);
        let mut stop_limit = None;
        let drawn = crate::simulation::sample::sample_request_using_observed(
            system,
            SampleRequest {
                domains: &roots,
                types: system.types,
                position_limit,
                sampler,
                seed: runs.seed,
                trace,
                max_steps: runs.max_steps,
                identity: identity_limits(),
            },
            |_, _| match bounds.poll() {
                Ok(()) => false,
                Err(stop) => {
                    stopped = Some(stop);
                    true
                }
            },
            |state, key, ctx| match memo {
                Some(memo) => memo.ordered_expansion(system, state, key, ctx),
                None => expand(system, state, identity_limits(), ctx).map(std::sync::Arc::new),
            },
            |observation, _| {
                observer.visit(trace, observation);
                use crate::simulation::sample::SampleExpansion;
                match &observation.expansion {
                    SampleExpansion::Complete { successors, .. } => {
                        // FR-101 coalesces equal (transition, post-key) pairs
                        // before observation, including at the step horizon.
                        if let Some(keys) = &mut choices {
                            if successors.iter().nth(1).is_some() {
                                keys.insert(observation.key.clone());
                            }
                        }
                    }
                    SampleExpansion::Stopped(stop) => {
                        stop_limit = stop.limit();
                        choices = None;
                    }
                }
                crate::simulation::sample::ObserverDecision::Continue
            },
            &mut *ctx,
        )?;
        stop_limits.push(stop_limit);
        traces.push(drawn);
        if stopped.is_some() {
            break;
        }
    }
    // An interrupted prefix may end before its last expansion. Preserve the
    // reference walk's stop, partial coverage and native construction errors.
    let observed = choices
        .filter(|_| stopped.is_none() && !traces.is_empty())
        .and_then(|keys| drawn_coverage(&traces, keys.len(), bounds));
    let coverage = match (observed, memo) {
        (Some(coverage), _) => coverage,
        (None, Some(memo)) => crate::simulation::discovery::sampled_coverage_using(
            system,
            &traces,
            identity_limits(),
            ctx,
            |state, key, ctx| memo.ordered_expansion(system, state, key, ctx),
        )?,
        (None, None) => {
            crate::simulation::sampled_coverage(system, &traces, identity_limits(), ctx)?
        }
    };
    Ok(SampledDraw {
        traces,
        coverage,
        stopped,
        stop_limits,
    })
}

impl<T: SampledRunObserver> SampledRunObserver for &mut T {
    fn start_trace(&mut self, trace: u64, ctx: &EvalContext<'_>) {
        (**self).start_trace(trace, ctx);
    }

    fn visit(&mut self, trace: u64, observation: &ModelSampleObservation<'_>) {
        (**self).visit(trace, observation);
    }
}

/// The expansions of one run's sampled walks, kept so that a state the walks
/// reach again is expanded once. A reusable entry is tied to its canonical
/// key and the provenance its expansion reads. The memo is request-local:
/// its owner must keep it with one subject and evaluation context, and drop
/// it at the end of that request.
pub struct WalkMemo {
    expansions: std::cell::RefCell<
        BTreeMap<crate::simulation::StateKey, AnchoredExpansions<SharedModelExpansion>>,
    >,
    ordered: std::cell::RefCell<
        std::collections::BTreeMap<crate::simulation::StateKey, Vec<OrderedMemoEntry>>,
    >,
    /// The byte bound of the retained ordered expansions.
    cache: filament_exact::StorageBudget,
    cache_bound: u64,
    saturated: std::cell::Cell<bool>,
    counters: std::cell::Cell<WalkMemoCounters>,
    scope: std::cell::Cell<Option<(usize, usize)>>,
    scalar_coverage: bool,
}

type AnchoredExpansions<E> = Vec<(Option<SelectedAnchor>, E)>;

type ModelExpansion = Expansion<ModelTransition, ModelSimState, ModelFinding>;
type SharedModelExpansion = std::sync::Arc<ModelExpansion>;
type OrderedModelExpansion = std::sync::Arc<Expanded<ModelTransition, ModelSimState, ModelFinding>>;
type OriginCustodyIdentity = Option<(
    fsl_semantics::model::object_environment::ReferenceOriginIndices,
    Option<std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>>,
)>;

fn ordered_findings_are_cacheable(findings: &[ModelFinding]) -> bool {
    findings
        .iter()
        .all(|finding| matches!(finding, ModelFinding::InvariantViolated { .. }))
}

struct OrderedMemoEntry {
    anchor: Option<SelectedAnchor>,
    provenance: ModelStateProvenance,
    origin_custody: OriginCustodyIdentity,
    expanded: OrderedModelExpansion,
    _lease: filament_exact::StorageLease,
}

#[derive(Clone, Copy, Default)]
struct WalkMemoCounters {
    hits: u64,
    misses: u64,
    refused_admissions: u64,
}

/// Ordered-expansion cache activity for one sampled request.
#[cfg(any(test, feature = "test-support"))]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct WalkMemoStats {
    /// Complete expansions reused by a request-local cache hit.
    pub hits: u64,
    /// Expansion lookups that had to use the native evaluator.
    pub misses: u64,
    /// Complete expansions declined because they exceed or fill the cache.
    pub refused_admissions: u64,
}

/// The bytes a [`WalkMemo`] retains by default.
const WALK_MEMO_BYTES: u64 = 64 * 1024 * 1024;

impl Default for WalkMemo {
    fn default() -> Self {
        Self::with_bound(WALK_MEMO_BYTES)
    }
}

impl WalkMemo {
    /// An empty memo.
    pub fn new() -> Self {
        Self::default()
    }

    /// An empty memo that retains at most `bytes` of ordered expansions.
    pub fn with_bound(bytes: u64) -> Self {
        Self {
            expansions: std::cell::RefCell::default(),
            ordered: std::cell::RefCell::default(),
            cache: filament_exact::StorageBudget::new(filament_exact::StorageClass::Cache, bytes),
            cache_bound: bytes,
            saturated: std::cell::Cell::new(false),
            counters: std::cell::Cell::default(),
            scope: std::cell::Cell::new(None),
            scalar_coverage: false,
        }
    }

    /// Only for coverage requests admitted by the explicit scalar profile.
    fn for_scalar_coverage() -> Self {
        Self {
            scalar_coverage: true,
            ..Self::default()
        }
    }

    fn bind_scope(&self, system: &ModelSystem<'_>, ctx: &EvalContext<'_>) {
        let scope = (
            std::ptr::from_ref(system) as usize,
            std::ptr::from_ref(ctx) as usize,
        );
        if self.scope.get().is_some_and(|held| held != scope) {
            self.expansions.borrow_mut().clear();
            self.ordered.borrow_mut().clear();
        }
        self.scope.set(Some(scope));
    }

    fn same_payload(&self, entry: &OrderedMemoEntry, state: &ModelSimState) -> bool {
        // The admitted untimed scalar walk expands the current fields and
        // produces each successor's own effect. The incoming effect does
        // not affect that expansion. The incoming anchor labels any
        // findings, so a row carrying findings still needs the same anchor.
        let same_scalar_input = self.scalar_coverage
            && match (entry.anchor.as_ref(), state.anchor()) {
                (Some(held), Some(actual)) => {
                    held == actual
                        || matches!(
                            entry.expanded.as_ref(),
                            Expanded::Successors { findings, .. } if findings.is_empty()
                        )
                }
                _ => false,
            };
        if !same_scalar_input
            && (entry.anchor.as_ref() != state.anchor() || &entry.provenance != state.provenance())
        {
            return false;
        }
        match (state.origin_custody(), entry.origin_custody.as_ref()) {
            (None, None) => true,
            (Some((indices, writes)), Some((held_indices, held_writes))) => {
                (indices.shares_storage_with(held_indices)
                    || (self.scalar_coverage
                        && indices.same_empty_origin_assignments(held_indices)))
                    && match (writes, held_writes.as_ref()) {
                        (None, None) => true,
                        (Some(writes), Some(held)) => std::sync::Arc::ptr_eq(writes, held),
                        _ => false,
                    }
            }
            _ => false,
        }
    }

    /// Ordered cache hits and misses for this memo.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub(crate) fn ordered_cache_stats(&self) -> WalkMemoStats {
        let counters = self.counters.get();
        WalkMemoStats {
            hits: counters.hits,
            misses: counters.misses,
            refused_admissions: counters.refused_admissions,
        }
    }

    fn reserve_ordered(&self, bytes: u64) -> Option<filament_exact::StorageLease> {
        if self.saturated.get() || bytes > self.cache_bound {
            let mut counters = self.counters.get();
            counters.refused_admissions = counters.refused_admissions.saturating_add(1);
            self.counters.set(counters);
            return None;
        }
        match self.cache.reserve(bytes) {
            Ok(lease) => Some(lease),
            Err(_) => {
                self.saturated.set(true);
                let mut counters = self.counters.get();
                counters.refused_admissions = counters.refused_admissions.saturating_add(1);
                self.counters.set(counters);
                None
            }
        }
    }

    /// `system`'s expansion of `state`, computed once per state key and
    /// anchor.
    ///
    /// # Errors
    ///
    /// [`ExpansionFailure`] as `system` returns it; a stop is not kept.
    #[implements("FR-101-AC-2")]
    pub fn successors(
        &self,
        system: &ModelSystem<'_>,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        std::sync::Arc<Expansion<ModelTransition, ModelSimState, ModelFinding>>,
        ExpansionFailure,
    > {
        self.bind_scope(system, ctx);
        let key = match system.canonical_state_key_ref(state, ctx) {
            Ok(key) => key,
            Err(crate::simulation::StateKeyError::Encoding(_)) => {
                return system.successors(state, ctx).map(std::sync::Arc::new);
            }
            Err(crate::simulation::StateKeyError::Stopped(stop)) => {
                return Err(ExpansionFailure::Stopped(stop));
            }
            Err(crate::simulation::StateKeyError::NotAStop(stop)) => {
                return Err(ExpansionFailure::from_stop(stop.0));
            }
        };
        if let Some(anchors) = self.expansions.borrow().get(key) {
            if let Some((_, found)) = anchors
                .iter()
                .find(|(anchor, _)| anchor.as_ref() == state.anchor())
            {
                return Ok(found.clone());
            }
        }
        let expanded = std::sync::Arc::new(system.successors(state, ctx)?);
        self.expansions
            .borrow_mut()
            .entry(key.clone())
            .or_default()
            .push((state.anchor().cloned(), expanded.clone()));
        Ok(expanded)
    }

    #[implements("FR-166-AC-1", "FR-634-AC-11", "FR-634-AC-12")]
    fn ordered_expansion(
        &self,
        system: &ModelSystem<'_>,
        state: &ModelSimState,
        key: &crate::simulation::StateKey,
        ctx: &mut EvalContext<'_>,
    ) -> Result<OrderedModelExpansion, fsl_foundation::diagnostic::EncodingRefusal> {
        if let Err(stop) = ctx.bounds().poll() {
            return Ok(std::sync::Arc::new(Expanded::Stopped(
                ExpansionFailure::from_stop(stop),
            )));
        }
        self.cached_ordered_expansion(system, state, key, ctx)
    }

    #[implements("FR-166-AC-1")]
    fn cached_ordered_expansion(
        &self,
        system: &ModelSystem<'_>,
        state: &ModelSimState,
        key: &crate::simulation::StateKey,
        ctx: &mut EvalContext<'_>,
    ) -> Result<OrderedModelExpansion, fsl_foundation::diagnostic::EncodingRefusal> {
        self.bind_scope(system, ctx);
        let hit = {
            let ordered = self.ordered.borrow();
            ordered.get(key).and_then(|entries| {
                entries
                    .iter()
                    .find(|entry| self.same_payload(entry, state))
                    .map(|entry| entry.expanded.clone())
            })
        };
        if let Some(expanded) = hit {
            let mut counters = self.counters.get();
            counters.hits = counters.hits.saturating_add(1);
            self.counters.set(counters);
            return Ok(expanded);
        }
        let mut counters = self.counters.get();
        counters.misses = counters.misses.saturating_add(1);
        self.counters.set(counters);
        let anchor = state.anchor();
        let provenance = state.provenance();
        let expanded = expand(system, state, identity_limits(), ctx)?;
        let Expanded::Successors {
            successors,
            findings,
        } = &expanded
        else {
            return Ok(std::sync::Arc::new(expanded));
        };
        // Refusals, undefined evaluations and incomplete readings are never
        // stable memo values. A violated invariant is a state-and-anchor fact.
        if !ordered_findings_are_cacheable(findings) {
            return Ok(std::sync::Arc::new(expanded));
        }
        if self.saturated.get() {
            let mut counters = self.counters.get();
            counters.refused_admissions = counters.refused_admissions.saturating_add(1);
            self.counters.set(counters);
            return Ok(std::sync::Arc::new(expanded));
        }
        let mut units = std::mem::size_of::<OrderedMemoEntry>()
            .saturating_add(std::mem::size_of::<Vec<OrderedMemoEntry>>())
            .saturating_add(key.as_bytes().len())
            .saturating_add(std::mem::size_of::<crate::simulation::StateKey>())
            .saturating_add(std::mem::size_of::<ModelStateProvenance>())
            .saturating_add(std::mem::size_of::<OriginCustodyIdentity>());
        let Some(state_bytes) = state
            .retained_bytes(ctx.bounds(), ctx.builder())
            .ok()
            .flatten()
        else {
            return Ok(std::sync::Arc::new(expanded));
        };
        units = units.saturating_add(state_bytes);
        let provenance_bytes = match provenance {
            ModelStateProvenance::Anchored { anchor, effect } => {
                let effect_bytes = match effect {
                    Some(effect) => match crate::simulation::model::retained::effect(
                        effect,
                        ctx.bounds(),
                        ctx.builder(),
                    ) {
                        Ok(bytes) => bytes,
                        Err(_) => return Ok(std::sync::Arc::new(expanded)),
                    },
                    None => 0,
                };
                anchor.name.capacity().saturating_add(effect_bytes)
            }
            ModelStateProvenance::RestoredFromKey { effect } => match effect {
                Some(effect) => match crate::simulation::model::retained::effect(
                    effect,
                    ctx.bounds(),
                    ctx.builder(),
                ) {
                    Ok(bytes) => bytes,
                    Err(_) => return Ok(std::sync::Arc::new(expanded)),
                },
                None => 0,
            },
        };
        units = units.saturating_add(provenance_bytes);
        units = units.saturating_add(successors.capacity().saturating_mul(std::mem::size_of::<
            crate::simulation::order::OrderedSuccessor<ModelTransition, ModelSimState>,
        >()));
        units = units.saturating_add(
            findings
                .capacity()
                .saturating_mul(std::mem::size_of::<ModelFinding>()),
        );
        for successor in successors {
            let Some(successor_bytes) = successor
                .state
                .retained_bytes(ctx.bounds(), ctx.builder())
                .ok()
                .flatten()
            else {
                return Ok(std::sync::Arc::new(expanded));
            };
            units = units
                .saturating_add(successor_bytes)
                .saturating_add(successor.key.as_bytes().len())
                .saturating_add(crate::simulation::model::retained::transition(
                    &successor.transition,
                ));
        }
        for finding in findings {
            if let ModelFinding::InvariantViolated {
                clause,
                self_object,
                anchor,
            } = finding
            {
                let Ok(reference_bytes) = crate::simulation::model::retained::reference(
                    self_object,
                    ctx.bounds(),
                    ctx.builder(),
                ) else {
                    return Ok(std::sync::Arc::new(expanded));
                };
                units = units
                    .saturating_add(clause.capacity())
                    .saturating_add(anchor.name.capacity())
                    .saturating_add(reference_bytes);
            }
        }
        let lease = u64::try_from(units)
            .ok()
            .and_then(|units| self.reserve_ordered(units));
        let expanded = std::sync::Arc::new(expanded);
        if let Some(lease) = lease {
            self.ordered
                .borrow_mut()
                .entry(key.clone())
                .or_default()
                .push(OrderedMemoEntry {
                    anchor: anchor.cloned(),
                    provenance: provenance.clone(),
                    origin_custody: state
                        .origin_custody()
                        .map(|(indices, writes)| (indices.clone(), writes.cloned())),
                    expanded: expanded.clone(),
                    _lease: lease,
                });
        }
        Ok(expanded)
    }
}

/// The seeded model walk's limits and draw identity. A memo is scoped to
/// this run's subject and predicate context.
pub struct ModelWalkSettings<'a> {
    /// The requires-bound position ceiling.
    pub position_limit: u64,
    /// The pinned sampler definition.
    pub sampler: &'a DefinitionRef,
    /// The run's seed.
    pub seed: u64,
    /// This walk's trace index.
    pub trace: u64,
    /// The greatest number of transitions drawn.
    pub max_steps: usize,
}

/// [`sample_model_walk`] with the already encoded state key at each visited
/// position and bounded reuse of canonical ordered expansions.
///
/// # Errors
/// The same admission and encoding refusals as [`sample_model_walk`].
pub fn sample_model_walk_keyed(
    system: &ModelSystem<'_>,
    initial: usize,
    settings: ModelWalkSettings<'_>,
    memo: &WalkMemo,
    end: impl FnMut(&ModelSimState, &crate::simulation::StateKey) -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<Trace<ModelTransition, ModelFinding>, NotSimulated> {
    let start = system
        .generated_initial_at(initial, ctx)
        .map_err(NotSimulated::native_construction)?
        .ok_or(NotSimulated::EmptyInitial)?;
    let view = OneInitial { system, start };
    check_model_bounds(system, settings.position_limit, ctx)?;
    let domains = system.rooted_domains(ctx)?;
    let roots: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect();
    crate::simulation::sample::sample_request_using(
        &view,
        SampleRequest {
            domains: &roots,
            types: system.types,
            position_limit: settings.position_limit,
            sampler: settings.sampler,
            seed: settings.seed,
            trace: settings.trace,
            max_steps: settings.max_steps,
            identity: identity_limits(),
        },
        end,
        |state, key, ctx| memo.ordered_expansion(system, state, key, ctx),
        ctx,
    )
}

/// FR-166's incremental model walk with memoized canonical expansions. The
/// observer sees every visited state after its expansion and before the next
/// successor is selected, and reads it under the walk's `ctx`, passed to each
/// call.
pub fn sample_model_walk_observed_keyed(
    system: &ModelSystem<'_>,
    initial: &ModelSimState,
    settings: ModelWalkSettings<'_>,
    memo: &WalkMemo,
    observer: impl FnMut(
        &SampleObservation<'_, ModelSimState, ModelTransition, ModelFinding>,
        &mut EvalContext<'_>,
    ) -> ObserverDecision,
    ctx: &mut EvalContext<'_>,
) -> Result<ObservedSample<ModelTransition, ModelFinding>, NotSimulated> {
    let view = OneInitial {
        system,
        start: initial.clone(),
    };
    check_model_bounds(system, settings.position_limit, ctx)?;
    let domains = system.rooted_domains(ctx)?;
    let roots: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect();
    sample_request_observed_using(
        &view,
        SampleRequest {
            domains: &roots,
            types: system.types,
            position_limit: settings.position_limit,
            sampler: settings.sampler,
            seed: settings.seed,
            trace: settings.trace,
            max_steps: settings.max_steps,
            identity: identity_limits(),
        },
        |state, key, ctx| memo.ordered_expansion(system, state, key, ctx),
        observer,
        ctx,
    )
}

/// `system` with one initial state.
struct OneInitial<'s, 'a> {
    system: &'s ModelSystem<'a>,
    start: ModelSimState,
}

impl TransitionSystem for OneInitial<'_, '_> {
    type State = ModelSimState;
    type TransitionId = ModelTransition;
    type Key = ModelKey;
    type Finding = ModelFinding;

    type InitialError = std::convert::Infallible;

    fn same_successor_payload(&self, left: &ModelSimState, right: &ModelSimState) -> bool {
        self.system.same_successor_payload(left, right)
    }

    fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
        Plain(std::iter::once(Ok(self.start.clone())))
    }

    fn key(&self, state: &Self::State) -> Self::Key {
        self.system.key(state)
    }

    #[implements("FR-101-AC-2")]
    fn encoded_state_key(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, crate::simulation::StateKeyError> {
        self.system.encoded_state_key(state, identity, ctx)
    }

    #[implements("FR-101-AC-1")]
    fn encoded_transition_key(
        &self,
        transition: &Self::TransitionId,
        identity: IdentityLimits,
    ) -> Result<Vec<u8>, fsl_foundation::diagnostic::EncodingRefusal> {
        self.system.encoded_transition_key(transition, identity)
    }

    fn successors(
        &self,
        state: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure> {
        self.system.successors(state, ctx)
    }
}

/// FR-166: FR-101's sampled trace over the view of `system` whose only
/// initial state is the subject's initial state `initial` (its index in the
/// subject's initial list), ending at the first state where `end` holds
/// ([`sample_request_until`]). `end` reads each state the walk visits, in
/// order, position 0 included.
///
/// # Errors
///
/// [`NotSimulated`] as `sample_request` returns it;
/// [`NotSimulated::EmptyInitial`] when `initial` is not an index of the
/// subject's initial states.
#[allow(
    clippy::too_many_arguments,
    reason = "FR-101's sample request members plus the walk's initial state and end condition"
)]
#[implements("FR-166-AC-1")]
pub fn sample_model_walk(
    system: &ModelSystem<'_>,
    initial: usize,
    position_limit: u64,
    sampler: &DefinitionRef,
    seed: u64,
    trace: u64,
    max_steps: usize,
    memo: Option<&WalkMemo>,
    mut end: impl FnMut(&ModelSimState) -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<Trace<ModelTransition, ModelFinding>, NotSimulated> {
    let start = system
        .generated_initial_at(initial, ctx)
        .map_err(NotSimulated::native_construction)?
        .ok_or(NotSimulated::EmptyInitial)?;
    let view = OneInitial { system, start };
    check_model_bounds(system, position_limit, ctx)?;
    let domains = system.rooted_domains(ctx)?;
    let roots: Vec<(NodeKey, Vec<u32>, &ValueType)> = domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect();
    let request = SampleRequest {
        domains: &roots,
        types: system.types,
        position_limit,
        sampler,
        seed,
        trace,
        max_steps,
        identity: identity_limits(),
    };
    match memo {
        Some(memo) => crate::simulation::sample::sample_request_using(
            &view,
            request,
            |state, _| end(state),
            |state, key, ctx| memo.cached_ordered_expansion(system, state, key, ctx),
            ctx,
        ),
        None => sample_request_until(&view, request, end, ctx),
    }
}

/// The effect of each step of a trace that replayed: the state each step's
/// transition and canonical key select carries the effect of the step that
/// reached
/// it.
#[allow(
    clippy::result_large_err,
    reason = "FR-120 pins ModelSampleError::Replay(ReplayError<ModelTransition>)"
)]
#[implements("FR-752-AC-12")]
fn effects_of_with_omitted_clause(
    system: &ModelSystem<'_>,
    trace: &Trace<ModelTransition, ModelFinding>,
    omitted_clause: Option<&NodeKey>,
    initial: Option<&ModelSimState>,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<StepEffect>, ModelSampleError> {
    let mut view = ModelRunView::new(system, omitted_clause.cloned());
    view.initial_override = initial.cloned();
    let identity = identity_limits();
    let encoding = |error| ModelSampleError::NotSimulated(NotSimulated::KeyEncoding(error));
    let mut current = sorted_initial(&view, identity, &mut *ctx)
        .map_err(ModelSampleError::NotSimulated)?
        .into_iter()
        .find(|item| item.key == trace.initial)
        .map(|item| item.state)
        .ok_or(ModelSampleError::Replay(ReplayError::UnknownInitial {
            expected: trace.initial.clone(),
        }))?;
    let mut effects = Vec::with_capacity(trace.steps.len());
    for (index, step) in trace.steps.iter().enumerate() {
        let missing = || {
            ModelSampleError::Replay(ReplayError::MissingTransition {
                step: index,
                transition: step.transition.clone(),
            })
        };
        let Expanded::Successors { successors, .. } =
            expand(&view, &current, identity, &mut *ctx).map_err(encoding)?
        else {
            return Err(missing());
        };
        let matched = successors
            .into_iter()
            .filter(|successor| successor.transition == step.transition)
            .nth(step.ordinal)
            .ok_or_else(missing)?;
        effects.push(matched.state.reached_by().cloned().ok_or_else(missing)?);
        current = matched.state;
    }
    Ok(effects)
}

/// The `{handler, <operation text>}` anchor of a state a transition reached.
fn handler_anchor(operation: &str) -> SelectedAnchor {
    SelectedAnchor {
        kind: AnchorKind::Handler,
        name: operation.to_owned(),
    }
}

/// One integer operation under the route's bounds and builder storage.
fn integer_arithmetic(
    operation: IntegerArithmetic<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Integer, Stop> {
    crate::value::stop::into_stop(filament_exact::evaluate_integer_arithmetic(
        operation,
        None,
        ctx.bounds(),
    ))
}

/// A synthesized state's observation document reference. The state key is
/// retained by the enclosing finding, so the source label is stable and
/// carries no duplicate content identity.
#[implements("FR-101-AC-2")]
fn state_document() -> DocumentRef {
    DocumentRef {
        authority: String::from("filament"),
        identity: String::from("filament.simulation.state"),
    }
}

/// One range of the initial set: the member `field` of every object of type
/// `type_key` takes each of `values`, every combination over the objects;
/// none when `values` is empty.
struct InitialStage {
    type_key: DeclarationKey,
    field: DeclarationKey,
    values: domain::Domain,
}

/// A finite input domain admitted against the candidate ceiling.
pub(super) struct BoundedDomain {
    domain: domain::Domain,
    cardinality: u128,
}

impl BoundedDomain {
    #[cfg(test)]
    pub(super) fn empty_for_test() -> Self {
        Self {
            domain: domain::Domain::Listed(Vec::new()),
            cardinality: 0,
        }
    }

    pub(super) fn single(value: filament_exact::Value) -> Self {
        Self {
            domain: domain::Domain::Listed(vec![value]),
            cardinality: 1,
        }
    }

    /// Borrow ONLY the native datum retained by single(). This does not
    /// evaluate nth(), copy a datum, enumerate a type or reconstruct origins.
    #[implements("FR-125-AC-9")]
    pub(super) fn stored_single(&self) -> Option<&filament_exact::Value> {
        if self.cardinality != 1 {
            return None;
        }
        let domain::Domain::Listed(values) = &self.domain else {
            return None;
        };
        let [value] = values.as_slice() else {
            return None;
        };
        Some(value)
    }

    pub(super) fn len(&self) -> u128 {
        self.cardinality
    }

    /// The value at `index` in rank order, built under `ctx`; `Ok(None)`
    /// at or past [`Self::len`].
    ///
    /// # Errors
    /// The stop of building the value under `ctx`.
    pub(super) fn nth(
        &self,
        index: u128,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<filament_exact::Value>, ModelKeyExpansionError> {
        if index >= self.cardinality {
            return Ok(None);
        }
        self.domain.nth(index, ctx)
    }
}

/// The ranges of the clock-collection counts `counts` on each object of the
/// count's type: every count from `min` to `max`, none when `min` exceeds
/// `max`, or `min` alone with no maximum (the timed subject ranges it
/// further).
#[implements("FR-230-AC-78")]
fn clock_count_stages(
    counts: &[ClockCount],
    size_places: &[clock_size::SelectedPlace<'_>],
    types: &filament_semantic_value::declaration::TypeEnvironment,
    joint: bool,
    ctx: &EvalContext<'_>,
) -> Result<Vec<InitialStage>, ModelKeyExpansionError> {
    let mut stages = Vec::new();
    for (type_key, field, min, max) in counts {
        if clock_size::selected_map(size_places, &field.key) {
            continue;
        }
        // A nested subject emits all count choices jointly. Optional clock
        // bits remain independent data in the original initial-state domain.
        let bit_sequence = matches!(
            &*field.value_type,
            ValueType::Collection(ty) if ty.element() == &ValueType::Boolean
        );
        if joint && !bit_sequence {
            continue;
        }
        // A `Sequence<Option<Clock>>`'s bits: every sequence of `min` to
        // `max` bits, each element's initial presence ranging over both.
        let bits = if matches!(&*field.value_type, ValueType::Collection(_)) {
            domain::Domain::of(
                &field.value_type,
                &[],
                types,
                &domain::RecordOrders::new(),
                ctx,
            )?
        } else {
            None
        };
        let values = bits.unwrap_or_else(|| domain::Domain::Int {
            lower: filament_exact::Integer::from(*min),
            len: (u128::from(max.unwrap_or(*min)) + 1).saturating_sub(u128::from(*min)),
        });
        stages.push(InitialStage {
            type_key: type_key.clone(),
            field: field.key.clone(),
            values,
        });
    }
    Ok(stages)
}

/// A copy of the initial base `state`, its retained storage admitted under
/// the bounds of `ctx`.
#[implements("FR-126-AC-26")]
fn copied_base(
    state: &ModelSimState,
    ctx: &EvalContext<'_>,
) -> Result<ModelSimState, ExpansionFailure> {
    timed::initial_nested::funded(ctx, |policy| {
        key_budget::admit_state_clone(state, Some(policy))?;
        Ok(state.clone())
    })
}

/// Every state of `base` under every combination of `stages`, in `stages`
/// order: each stage's combinations of a state follow it in place. Each
/// state is built when pulled, under the caller's context.
pub(super) struct Generated<'s> {
    base: std::slice::Iter<'s, ModelSimState>,
    stages: &'s [InitialStage],
    current: Option<Staged<'s>>,
    #[cfg(feature = "test-support")]
    generated_initial: &'s std::sync::atomic::AtomicU64,
}

impl Generated<'_> {
    /// The next generated state under the bounds of `ctx`; a stop ends them.
    #[implements("FR-126-AC-26")]
    pub(super) fn next_with(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<ModelSimState, ExpansionFailure>> {
        let next = self.pull(ctx);
        if !matches!(next, Ok(Some(_))) {
            self.current = None;
            self.base = [].iter();
        }
        next.transpose()
    }

    fn pull(&mut self, ctx: &EvalContext<'_>) -> Result<Option<ModelSimState>, ExpansionFailure> {
        loop {
            if let Some(staged) = self.current.as_mut() {
                if let Some(state) = staged.next_with(ctx)? {
                    #[cfg(feature = "test-support")]
                    let _ = self.generated_initial.try_update(
                        std::sync::atomic::Ordering::Relaxed,
                        std::sync::atomic::Ordering::Relaxed,
                        |count| Some(count.saturating_add(1)),
                    );
                    return Ok(Some(state));
                }
                self.current = None;
            }
            let Some(state) = self.base.next() else {
                return Ok(None);
            };
            self.current = Some(Staged::new(copied_base(state, ctx)?, self.stages));
        }
    }
}

#[implements("FR-126-AC-26")]
fn generated<'s>(
    base: &'s [ModelSimState],
    stages: &'s [InitialStage],
    #[cfg(feature = "test-support")] generated_initial: &'s std::sync::atomic::AtomicU64,
) -> Generated<'s> {
    Generated {
        base: base.iter(),
        stages,
        current: None,
        #[cfg(feature = "test-support")]
        generated_initial,
    }
}

/// One state under every combination of `stages`, depth first: the first
/// stage's combinations vary slowest. One open stage range per stage entered
/// sits on a heap stack whose capacity is reserved before it grows, so
/// pulling or dropping it uses a fixed native stack however many stages
/// there are.
struct Staged<'s> {
    stages: &'s [InitialStage],
    /// `levels[i]` yields the states after stage `i` of the state it opened
    /// from.
    levels: Vec<initial_domain::ranged::Ordinary<'s>>,
    /// The state itself, when there is no stage to range.
    unstaged: Option<ModelSimState>,
}

impl<'s> Staged<'s> {
    fn new(state: ModelSimState, stages: &'s [InitialStage]) -> Self {
        match stages.first() {
            None => Self {
                stages,
                levels: Vec::new(),
                unstaged: Some(state),
            },
            Some(stage) => Self {
                stages,
                levels: vec![initial_domain::ranged::ordinary(state, stage)],
                unstaged: None,
            },
        }
    }

    #[implements("FR-126-AC-26", "FR-226-AC-9")]
    fn next_with(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ModelSimState>, ExpansionFailure> {
        if let Some(state) = self.unstaged.take() {
            return Ok(Some(state));
        }
        loop {
            let entered = self.levels.len();
            let Some(level) = self.levels.last_mut() else {
                return Ok(None);
            };
            let Some(state) = level.next_with(ctx).transpose()? else {
                self.levels.pop();
                continue;
            };
            match self.stages.get(entered) {
                Some(stage) => {
                    timed::initial_nested::funded(ctx, |policy| {
                        key_budget::reserve(Some(policy), &mut self.levels, 1)
                    })?;
                    self.levels
                        .push(initial_domain::ranged::ordinary(state, stage));
                }
                None => return Ok(Some(state)),
            }
        }
    }
}

include!("model_tests.rs");

#[cfg(test)]
mod staged_tests {
    use super::*;
    use fsl_semantics::model::state::{ModelState, StateObject};
    use ix_trace_rs::trace;

    /// The recursive nesting [`Staged`] replaced.
    fn through(
        state: ModelSimState,
        stages: &[InitialStage],
        ctx: &EvalContext<'_>,
        out: &mut Vec<ModelSimState>,
    ) {
        match stages.split_first() {
            None => out.push(state),
            Some((stage, rest)) => {
                let mut level = initial_domain::ranged::ordinary(state, stage);
                while let Some(next) = level.next_with(ctx) {
                    through(next.expect("a stage value"), rest, ctx, out);
                }
            }
        }
    }

    /// Every state `staged` yields, in order.
    fn drained(mut staged: Staged<'_>, ctx: &EvalContext<'_>) -> Vec<ModelSimState> {
        let mut states = Vec::new();
        while let Some(state) = staged.next_with(ctx).expect("no stop") {
            states.push(state);
        }
        states
    }

    fn key(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "fixture".to_owned(),
            node: node.to_owned(),
        }
    }

    /// A state with `objects` objects of the types `A` and `B`, alternately.
    fn base(objects: usize) -> ModelSimState {
        let objects = (0..objects)
            .map(|index| {
                (
                    std::sync::Arc::<str>::from(format!("o{index}")),
                    std::sync::Arc::new(StateObject {
                        type_identity: key(if index % 2 == 0 { "A" } else { "B" }),
                        fields: BTreeMap::new(),
                    }),
                )
            })
            .collect();
        ModelSimState::anchored(
            ModelState {
                populations: BTreeMap::from([(key("things"), std::sync::Arc::new(objects))]),
                extents: Vec::new(),
            },
            SelectedAnchor {
                kind: AnchorKind::Initialization,
                name: String::new(),
            },
        )
    }

    /// Each object's fields, in state order, to compare two sequences of
    /// states.
    fn shown(state: &ModelSimState) -> String {
        format!("{:?}", state.state().populations)
    }

    /// Stages on the types `A`, `B` and an absent type `C`, over Booleans,
    /// an integer range of 3 and an empty range.
    fn stage(choice: usize, at: usize) -> InitialStage {
        let (type_key, values) = match choice % 4 {
            0 => ("A", domain::Domain::Boolean),
            1 => (
                "B",
                domain::Domain::Int {
                    lower: filament_exact::Integer::from(0_i64),
                    len: 3,
                },
            ),
            2 => ("C", domain::Domain::Boolean),
            _ => (
                "A",
                domain::Domain::Int {
                    lower: filament_exact::Integer::from(0_i64),
                    len: 0,
                },
            ),
        };
        InitialStage {
            type_key: key(type_key),
            field: key(&format!("f{at}")),
            values,
        }
    }

    /// Every state, in order, equals the nested iterators' on stage lists
    /// of up to 4 stages (empty ranges, absent holders and no stage
    /// included).
    #[trace("FR-126-AC-26", "TC-902")]
    #[test]
    fn staged_states_match_the_nested_iterators() {
        let mut seen = 0;
        for objects in 0..3 {
            for count in 0..=4 {
                for choices in 0..4_usize.pow(u32::try_from(count).expect("small")) {
                    let stages: Vec<InitialStage> = (0..count)
                        .map(|at| {
                            stage(choices / 4_usize.pow(u32::try_from(at).expect("small")), at)
                        })
                        .collect();
                    let (expected, actual) = crate::simulation::test_route::with_ctx(|ctx| {
                        let mut nested = Vec::new();
                        through(base(objects), &stages, ctx, &mut nested);
                        let staged = drained(Staged::new(base(objects), &stages), ctx);
                        (
                            nested.iter().map(shown).collect::<Vec<String>>(),
                            staged.iter().map(shown).collect::<Vec<String>>(),
                        )
                    });
                    assert_eq!(actual, expected);
                    seen += actual.len();
                }
            }
        }
        assert!(seen > 1000, "the stages produce states: {seen}");
    }

    /// With 100,000 stages, the first state is pulled, the iterator then
    /// ends, and a second one is dropped after one pull, on a 512 KiB stack.
    #[trace("FR-126-AC-26", "TC-902")]
    #[test]
    fn staged_states_take_100000_stages_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let stages: Vec<InitialStage> = (0..100_000).map(|at| stage(2, at)).collect();
                crate::simulation::test_route::with_ctx(|ctx| {
                    let mut states = Staged::new(base(1), &stages);
                    assert!(states.next_with(ctx).expect("no stop").is_some());
                    assert!(states.next_with(ctx).expect("no stop").is_none());
                    let mut dropped = Staged::new(base(1), &stages);
                    assert!(dropped.next_with(ctx).expect("no stop").is_some());
                    drop(dropped);
                });
            })
            .expect("the thread starts")
            .join()
            .expect("no stack overflow on a 512 KiB stack");
    }
}

#[cfg(test)]
mod key_purpose_tests;

/// Copy `state` under `route`'s bounds and builder storage.
fn clone_state_in<'a>(
    state: &ModelSimState,
    identity: IdentityLimits,
    route: &impl key_budget::KeyRoute<'a>,
) -> Result<ModelSimState, ModelKeyError> {
    let scope = key_budget::KeyScope::new(identity, route);
    let result = key_budget::admit_state_clone(state, Some(&scope)).map(|()| state.clone());
    scope.finish_key(result)
}

/// Copy `transition` under `route`'s bounds and builder storage.
fn clone_transition_in<'a>(
    transition: &filament_semantic_value::model_transition::ModelTransition,
    identity: IdentityLimits,
    route: &impl key_budget::KeyRoute<'a>,
) -> Result<filament_semantic_value::model_transition::ModelTransition, ModelKeyError> {
    let scope = key_budget::KeyScope::new(identity, route);
    let result =
        key_budget::admit_transition_clone(transition, Some(&scope)).map(|()| transition.clone());
    scope.finish_key(result)
}
